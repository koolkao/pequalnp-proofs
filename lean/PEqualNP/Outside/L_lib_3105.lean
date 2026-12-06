import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3105_aux

open PEqualNP.MetaComplexity

variable {β : Type} [DecidableEq β]

def op (g x y : Bool) := if g then x && y else x || y

theorem neutralL (g x : Bool) : op g g x = x := by cases g <;> rfl
theorem neutralR (g x : Bool) : op g x g = x := by cases g <;> cases x <;> rfl
theorem absorbL (g c x : Bool) (h : c ≠ g) : op g c x = c := by cases g <;> cases c <;> simp_all [op]
theorem absorbR (g c x : Bool) (h : c ≠ g) : op g x c = c := by cases g <;> cases c <;> simp_all [op]
theorem opTarget (g x y : Bool) : op g x y = g ↔ x = g ∧ y = g := by decide +revert

def wt (U : Finset β) (f : Finset β → Bool) (c : Bool) := (U.powerset.filter (fun s => f s = c)).card

def depends (U : Finset β) (f : Finset β → Bool) :=
  ∀ s t : Finset β, (∀ j ∈ U, j ∈ s ↔ j ∈ t) → f s = f t

theorem restrictEq {U : Finset β} {f : Finset β → Bool} (hf : depends U f) (s : Finset β) :
    f s = f (s ∩ U) := hf _ _ fun j hj => by simp [hj]

theorem splitCount (A B : Finset β) (dis : Disjoint A B) (P Q : Finset β → Prop)
    [DecidablePred P] [DecidablePred Q] :
    ((A ∪ B).powerset.filter (fun s => P (s ∩ A) ∧ Q (s ∩ B))).card =
      (A.powerset.filter P).card * (B.powerset.filter Q).card := by
  classical
  rw [← Finset.card_product]
  have recover (s : Finset β) (hs : s ⊆ A ∪ B) : s ∩ A ∪ s ∩ B = s := by
    rw [← Finset.inter_union_distrib_left,Finset.inter_eq_left.mpr hs]
  apply Finset.card_bij (fun s _ => (s ∩ A,s ∩ B))
  · intro s hs
    obtain ⟨_,hp,hq⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,hp⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,hq⟩⟩
  · intro s hs t ht eq
    rw [← recover s (Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1),
        ← recover t (Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1)]
    exact congrArg₂ (· ∪ ·) (congrArg Prod.fst eq) (congrArg Prod.snd eq)
  · rintro ⟨s,t⟩ h
    obtain ⟨hs,ht⟩ := Finset.mem_product.mp h
    obtain ⟨hs,hp⟩ := Finset.mem_filter.mp hs
    obtain ⟨ht,hq⟩ := Finset.mem_filter.mp ht
    have sa := Finset.mem_powerset.mp hs
    have tb := Finset.mem_powerset.mp ht
    have ea : (s ∪ t) ∩ A = s := by
      rw [Finset.union_inter_distrib_right,Finset.inter_eq_left.mpr sa,
        Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left tb dis.symm),Finset.union_empty]
    have eb : (s ∪ t) ∩ B = t := by
      rw [Finset.union_inter_distrib_right,Finset.inter_eq_left.mpr tb,
        Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left sa dis),Finset.empty_union]
    exact ⟨s ∪ t,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.union_subset_union sa tb),
      by simpa only [ea] using hp,by simpa only [eb] using hq⟩,Prod.ext ea eb⟩

omit [DecidableEq β] in
theorem bothOdd {U : Finset β} (hu : U.Nonempty) (f : Finset β → Bool) (g : Bool)
    (h : Odd (wt U f g)) : ∀ c, Odd (wt U f c) := by
  intro c
  by_cases eq : c = g
  · simpa [eq] using h
  · have opp (s : Finset β) : (¬ f s = g) ↔ f s = c := by
      revert eq
      generalize f s = a
      cases a <;> cases g <;> cases c <;> decide
    have ct := Finset.card_filter_add_card_filter_not (s := U.powerset) (fun s => f s = g)
    simp only [opp,Finset.card_powerset] at ct
    change wt U f g + wt U f c = _ at ct
    obtain ⟨u,e⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hu.card_pos)
    rw [e,pow_succ] at ct
    rw [Nat.odd_iff] at h ⊢
    omega

def combine (g : Bool) (V W : Finset β) (C D : Finset β → Finset β → Bool)
    (U : Finset β) (s : Finset β) :=
  if Disjoint U V then D U s else if Disjoint U W then C U s else op g (C (U ∩ V) s) (D (U ∩ W) s)

def valid (V : Finset β) (C : Finset β → Finset β → Bool) (f : Finset β → Bool) :=
  (∃ c, ∀ s, f s = c) ∨
    ∃ U ⊆ V, U.Nonempty ∧ f = C U ∧ depends U f ∧ ∀ c, Odd (wt U f c)

omit [DecidableEq β] in
theorem overlap {U V W : Finset β} (hu : U.Nonempty) (hv : U ⊆ V) (hw : U ⊆ W) : ¬Disjoint V W := by
  obtain ⟨j,hj⟩ := hu
  exact fun h => Finset.disjoint_left.mp h (hv hj) (hw hj)

theorem combineValid {V W : Finset β} (g : Bool) (hd : Disjoint V W)
    {C D : Finset β → Finset β → Bool} {f h : Finset β → Bool}
    (hf : valid V C f) (hh : valid W D h) :
    valid (V ∪ W) (combine g V W C D) (fun s => op g (f s) (h s)) := by
  classical
  rcases hf with ⟨c,hc⟩ | ⟨U,hU,hu,ef,df,of'⟩
  · by_cases eq : c = g
    · subst c
      simp only [hc,neutralL]
      rcases hh with ch | ⟨T,hT,ht,eh,dh,oh⟩
      · exact Or.inl ch
      · refine Or.inr ⟨T,hT.trans Finset.subset_union_right,ht,?_,dh,oh⟩
        funext s
        simpa [combine,Finset.disjoint_of_subset_left hT hd.symm] using congrFun eh s
    · exact Or.inl ⟨c,fun s => by dsimp only; rw [hc,absorbL _ _ _ eq]⟩
  · rcases hh with ⟨c,hc⟩ | ⟨T,hT,ht,eh,dh,oh⟩
    · by_cases eq : c = g
      · subst c
        simp only [hc,neutralR]
        refine Or.inr ⟨U,hU.trans Finset.subset_union_left,hu,?_,df,of'⟩
        funext s
        simpa [combine,overlap hu (Finset.Subset.refl U) hU,Finset.disjoint_of_subset_left hU hd] using congrFun ef s
      · exact Or.inl ⟨c,fun s => by dsimp only; rw [hc,absorbR _ _ _ eq]⟩
    · have dT := Finset.disjoint_of_subset_left hT hd.symm
      have dU := Finset.disjoint_of_subset_left hU hd
      have dUT := Finset.disjoint_of_subset_right hT dU
      have ev : (U ∪ T) ∩ V = U := by
        rw [Finset.union_inter_distrib_right,Finset.inter_eq_left.mpr hU,Finset.disjoint_iff_inter_eq_empty.mp dT,Finset.union_empty]
      have ew : (U ∪ T) ∩ W = T := by
        rw [Finset.union_inter_distrib_right,Finset.inter_eq_left.mpr hT,Finset.disjoint_iff_inter_eq_empty.mp dU,Finset.empty_union]
      have ne := hu.mono (Finset.subset_union_left (s₂ := T))
      refine Or.inr ⟨U ∪ T,Finset.union_subset_union hU hT,ne,?_,?_,?_⟩
      · funext s
        simp [combine,overlap hu Finset.subset_union_left hU,overlap ht Finset.subset_union_right hT,ev,ew,ef,eh]
      · intro s t hag
        exact congrArg₂ (op g) (df s t (fun j hj => hag j (Finset.mem_union_left _ hj)))
          (dh s t (fun j hj => hag j (Finset.mem_union_right _ hj)))
      · apply bothOdd ne _ g
        have eq : wt (U ∪ T) (fun s => op g (f s) (h s)) g = wt U f g * wt T h g := by
          unfold wt
          rw [← splitCount U T dUT (fun s => f s = g) (fun s => h s = g)]
          congr 1
          apply Finset.filter_congr
          intro s _
          simp only [opTarget,← restrictEq df,← restrictEq dh]
        rw [eq]
        exact (of' g).mul (oh g)

def ids {n : ℕ} : DMFormula n → List (Fin n)
  | .lit i _ => [i]
  | .and F G | .or F G => ids F ++ ids G

def keys {n : ℕ} (tag : Fin n → Option β) (F : DMFormula n) := (ids F).filterMap tag

def inp {n : ℕ} (tag : Fin n → Option β) (x : Fin n → Bool) (s : Finset β) (i : Fin n) :=
  (tag i).elim (x i) (fun j => decide (j ∈ s))

def mask {n : ℕ} (tag : Fin n → Option β) : DMFormula n → Finset β → Finset β → Bool
  | .lit i b, _, s => let x := (tag i).elim false (fun j => decide (j ∈ s)); if b then x else !x
  | .and F G, U, s => combine true (keys tag F).toFinset (keys tag G).toFinset (mask tag F) (mask tag G) U s
  | .or F G, U, s => combine false (keys tag F).toFinset (keys tag G).toFinset (mask tag F) (mask tag G) U s

theorem litWt (j : β) (b : Bool) :
    ∀ c, Odd (wt {j} (fun s : Finset β => if b then decide (j ∈ s) else !decide (j ∈ s)) c) := by
  classical
  have pow : ({j} : Finset β).powerset = {∅,{j}} := by
    ext s
    simp [Finset.subset_singleton_iff]
  intro c
  cases b <;> cases c <;> simp [wt,pow,Finset.filter_insert,Finset.filter_singleton]

theorem nodupParts {a b : List β} (h : (a ++ b).Nodup) :
    a.Nodup ∧ b.Nodup ∧ Disjoint a.toFinset b.toFinset := by
  obtain ⟨ha,hb,hdis⟩ := List.nodup_append.mp h
  exact ⟨ha,hb,Finset.disjoint_left.mpr fun _ hi hj => hdis _ (List.mem_toFinset.mp hi) _ (List.mem_toFinset.mp hj) rfl⟩

theorem treeValid {n : ℕ} (tag : Fin n → Option β) (x : Fin n → Bool) (F : DMFormula n)
    (hn : (keys tag F).Nodup) : valid (keys tag F).toFinset (mask tag F) (fun s => F.eval (inp tag x s)) := by
  induction F with
  | lit i b =>
    cases e : tag i with
    | none =>
      exact Or.inl ⟨if b then x i else !x i,fun s => by simp [DMFormula.eval,inp,e]⟩
    | some j =>
      refine Or.inr ⟨{j},by simp [keys,ids,e],Finset.singleton_nonempty _,?_,?_,?_⟩
      · funext s; simp [DMFormula.eval,inp,mask,e]
      · intro s t he
        have hj := he j (Finset.mem_singleton_self j)
        simp [DMFormula.eval,inp,e,hj]
      · simpa [DMFormula.eval,inp,e] using litWt j b
  | and F G ih jh =>
    have eq : keys tag (.and F G) = keys tag F ++ keys tag G := by simp [keys,ids]
    obtain ⟨ha,hb,hd⟩ := nodupParts (eq ▸ hn)
    have em : mask tag (.and F G) = combine true (keys tag F).toFinset (keys tag G).toFinset (mask tag F) (mask tag G) := by funext U s; rw [mask]
    simpa only [eq,List.toFinset_append,em,DMFormula.eval,op,Bool.false_eq_true,ite_true,ite_false] using combineValid true hd (ih ha) (jh hb)
  | or F G ih jh =>
    have eq : keys tag (.or F G) = keys tag F ++ keys tag G := by simp [keys,ids]
    obtain ⟨ha,hb,hd⟩ := nodupParts (eq ▸ hn)
    have em : mask tag (.or F G) = combine false (keys tag F).toFinset (keys tag G).toFinset (mask tag F) (mask tag G) := by funext U s; rw [mask]
    simpa only [eq,List.toFinset_append,em,DMFormula.eval,op,Bool.false_eq_true,ite_true,ite_false] using combineValid false hd (ih ha) (jh hb)

variable [Fintype β]

theorem fullWeight {U : Finset β} {f : Finset β → Bool} (df : depends U f) :
    wt Finset.univ f true = wt U f true * 2^(Fintype.card β-U.card) := by
  classical
  have h := splitCount U Uᶜ disjoint_compl_right (fun s => f s = true) (fun _ => True)
  simpa only [Finset.union_compl,← restrictEq df,and_true,Finset.filter_true,
    Finset.card_powerset,Finset.card_compl,wt] using h

theorem exponent {a d v : ℕ} (ha : Odd a) (h : 2^v ∣ a*2^d) (hn : ¬ 2^(v+1) ∣ a*2^d) : v = d := by
  by_cases e : v < d
  · exact False.elim (hn (dvd_trans ((Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).2 e) (Nat.dvd_mul_left _ _)))
  · by_contra ne
    have hlt : d+1 ≤ v := by omega
    have hh := dvd_trans ((Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).2 hlt) h
    rw [pow_succ,mul_comm a] at hh
    exact ha.not_two_dvd_nat (Nat.dvd_of_mul_dvd_mul_left (by positivity) hh)

theorem bounded {α : Type} (S : Finset α) (f : α → Finset β → Bool) (V : Finset β)
    (C : Finset β → Finset β → Bool) (hin : Set.InjOn f ↑S)
    (good : ∀ a ∈ S, valid V C (f a)) (v : ℕ) (hv : v < Fintype.card β) :
    (S.filter fun a => 2^v ∣ wt Finset.univ (f a) true ∧ ¬2^(v+1) ∣ wt Finset.univ (f a) true).card ≤
      (Fintype.card β).choose v := by
  classical
  let R := S.filter fun a => 2^v ∣ wt Finset.univ (f a) true ∧ ¬2^(v+1) ∣ wt Finset.univ (f a) true
  have get (a : R) : ∃ U : Finset β, Uᶜ.card = v ∧ f a.val = C U := by
    obtain ⟨ha,lo,hi⟩ := Finset.mem_filter.mp a.property
    rcases good _ ha with ⟨c,hc⟩ | ⟨U,_,_,eq,df,od⟩
    · exfalso
      apply hi
      cases c
      · simp [wt,hc]
      · simpa [wt,hc] using (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).2 (show v+1 ≤ Fintype.card β from hv)
    · rw [fullWeight df] at hi lo
      exact ⟨U,by rw [Finset.card_compl]; exact (exponent (od true) lo hi).symm,eq⟩
  choose U hu he using get
  let g : R → ↥((Finset.univ : Finset β).powersetCard v) := fun a =>
    ⟨(U a)ᶜ,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hu a⟩⟩
  have inj : Function.Injective g := by
    intro a b eq
    have ee : U a = U b := compl_injective (congrArg Subtype.val eq)
    apply Subtype.ext
    exact hin (Finset.mem_filter.mp a.property).1 (Finset.mem_filter.mp b.property).1 (by rw [he a,he b,ee])
  simpa only [Fintype.card_coe,Finset.card_powersetCard,Finset.card_univ] using Fintype.card_le_of_injective g inj

def boolSet : (β → Bool) ≃ Finset β where
  toFun y := Finset.univ.filter fun j => y j = true
  invFun s j := decide (j ∈ s)
  left_inv y := by funext j; simp
  right_inv s := by ext j; simp

omit [DecidableEq β] in
theorem eqWeight {Y : Type} [Fintype Y] (e : Y ≃ Finset β) (f : Y → Bool) :
    (Finset.univ.filter fun y => f y = true).card = wt Finset.univ (fun s => f (e.symm s)) true := by
  classical
  simp only [wt,Finset.powerset_univ]
  apply Finset.card_bij (fun y _ => e y)
  · intro y hy
    simpa using hy
  · intro x _ y _ h; exact e.injective h
  · intro s hs
    exact ⟨e.symm s,by simpa using hs,e.apply_symm_apply _⟩

section Gates

variable {Ω : Type} {N : ℕ}

def gateStep (K : Set (Set Ω)) (g : Set Ω × Set Ω × Bool) := K ∪ {u |
  g.1 ∈ K ∧ g.2.1 ∈ K ∧ u = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)}

noncomputable def reading (e : Set Ω ≃ Fin N) (z : Ω) (i : Fin N) : Bool := by
  classical
  exact decide (z ∈ e.symm i)

def gateForm (c : Bool) (F G : DMFormula N) := if c then F.and G else F.or G

theorem replacement {α : Type} [DecidableEq α] (D : Finset α) (t : α) (ht : t ∈ D)
    (a b : α) (f : α → ℕ) (eq : D.card+1 ≤ (insert a (insert b (D.erase t))).card) :
    (∑ u ∈ D, if u = t then f a + f b else f u) = ∑ u ∈ insert a (insert b (D.erase t)), f u := by
  classical
  have hp := Finset.card_pos.mpr (show D.Nonempty from ⟨t,ht⟩)
  have he := Finset.card_erase_of_mem ht
  have bb := Finset.card_insert_le b (D.erase t)
  have a' : a ∉ insert b (D.erase t) := by
    intro h
    rw [Finset.insert_eq_of_mem h] at eq
    omega
  have b' : b ∉ D.erase t := by
    intro h
    rw [Finset.insert_eq_of_mem h] at eq
    have := Finset.card_insert_le a (D.erase t)
    omega
  rw [Finset.sum_insert a',Finset.sum_insert b']
  conv_lhs => rw [← Finset.insert_erase ht,Finset.sum_insert (Finset.notMem_erase t D)]
  simp only [ite_true]
  have ee : (∑ u ∈ D.erase t, if u = t then f a + f b else f u) = ∑ u ∈ D.erase t, f u :=
    Finset.sum_congr rfl fun u hu => ite_eq_right (Finset.ne_of_mem_erase hu)
  rw [ee]
  omega

theorem unfoldGates (e : Set Ω ≃ Fin N) (free : Set (Set Ω))
    (gs : List (Set Ω × Set Ω × Bool)) (D : Finset (Set Ω))
    (hd : ∀ u ∈ D, u ∈ gs.foldl gateStep free) :
    ∃ (U : Finset (Fin N)) (F : Set Ω → DMFormula N),
      (∀ i ∈ U, e.symm i ∈ free) ∧ U.card ≤ gs.length+D.card ∧
      (∀ u ∈ D, (ids (F u)).toFinset ⊆ U ∧ ∀ z, (F u).eval (reading e z) = true ↔ z ∈ u) ∧
      (gs.length+D.card ≤ U.card → (∑ u ∈ D, (F u).leaves) ≤ U.card) := by
  classical
  induction gs using List.reverseRecOn generalizing D with
  | nil =>
    refine ⟨D.image e,fun u => .lit (e u) true,?_,?_,?_,?_⟩
    · intro i hi
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hi
      simpa using hd u hu
    · simp [Finset.card_image_of_injective _ e.injective]
    · intro u hu
      exact ⟨by simp [ids,hu],fun z => by simp [DMFormula.eval,reading]⟩
    · simp [DMFormula.leaves,Finset.card_image_of_injective _ e.injective]
  | append_singleton gs g ih =>
    rcases g with ⟨a,b,c⟩
    let K := gs.foldl gateStep free
    have step (u : Set Ω) (hu : u ∈ D) : u ∈ K ∨
        a ∈ K ∧ b ∈ K ∧ u = (if c then a ∩ b else a ∪ b) := by
      simpa only [List.foldl_append,List.foldl_cons,List.foldl_nil,gateStep,Set.mem_union,Set.mem_ofPred_eq,K] using hd u hu
    simp only [List.length_append,List.length_singleton] at *
    by_cases allOld : ∀ u ∈ D, u ∈ K
    · obtain ⟨U,F,hU,le,eval,_⟩ := ih D allOld
      exact ⟨U,F,hU,by omega,eval,fun h => by omega⟩
    · obtain ⟨t,ht,hnew⟩ : ∃ t ∈ D, t ∉ K := by simpa using allOld
      obtain ⟨ha,hb,et⟩ := (step t ht).resolve_left hnew
      let D' := insert a (insert b (D.erase t))
      have ha' : a ∈ D' := Finset.mem_insert_self ..
      have hb' : b ∈ D' := Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
      have old (u : Set Ω) (hu : u ∈ D) (ne : u ≠ t) : u ∈ D' :=
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨ne,hu⟩))
      have sub : ∀ u ∈ D', u ∈ K := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | h
        · exact ha
        rcases Finset.mem_insert.mp h with rfl | h
        · exact hb
        obtain ⟨ne,mem⟩ := Finset.mem_erase.mp h
        exact (step u mem).resolve_right (fun g => ne (g.2.2.trans et.symm))
      have le' : D'.card ≤ D.card+1 := by
        have := Finset.card_insert_le a (insert b (D.erase t))
        have := Finset.card_insert_le b (D.erase t)
        have := Finset.card_pos.mpr (show D.Nonempty from ⟨t,ht⟩)
        have := Finset.card_erase_of_mem ht
        dsimp [D']
        omega
      obtain ⟨U,F,hU,le,eval,cost⟩ := ih D' sub
      let G := fun u => if u = t then gateForm c (F a) (F b) else F u
      refine ⟨U,G,hU,by omega,?_,?_⟩
      · intro u hu
        by_cases eq : u = t
        · subst u
          have xa := eval a ha'
          have xb := eval b hb'
          constructor
          · cases c <;> simp [G,gateForm,ids,Finset.union_subset_iff,xa.1,xb.1]
          · intro z
            cases c <;> simp [G,gateForm,DMFormula.eval,et,xa.2 z,xb.2 z]
        · simpa [G,eq] using eval u (old u hu eq)
      · intro tight
        have eg (u : Set Ω) : (G u).leaves = if u = t then (F a).leaves + (F b).leaves else (F u).leaves := by
          by_cases h : u = t <;> cases c <;> simp [G,gateForm,DMFormula.leaves,h]
        simp_rw [eg]
        rw [replacement D t ht a b (fun u => (F u).leaves) (by change D.card+1 ≤ D'.card; omega)]
        exact cost (by omega)

end Gates
theorem agree {n : ℕ} (F : DMFormula n) (a b : Fin n → Bool)
    (h : ∀ i ∈ ids F, a i = b i) : F.eval a = F.eval b := by
  induction F with
  | lit i c => simp [DMFormula.eval,h i (by simp [ids])]
  | and A B ha hb | or A B ha hb =>
    simp only [DMFormula.eval, ha (fun i hi => h i (List.mem_append_left _ hi)),
      hb (fun i hi => h i (List.mem_append_right _ hi))]

theorem lengthIds {n : ℕ} (F : DMFormula n) : (ids F).length = F.leaves := by
  induction F <;> simp_all [ids,DMFormula.leaves]

theorem nodupOfLe {α : Type} [DecidableEq α] (l : List α) (h : l.length ≤ l.toFinset.card) : l.Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases ha : a ∈ l
    · have hc := List.toFinset_card_le l
      simp [ha] at h
      omega
    · simp [ha,Finset.card_insert_of_notMem] at h
      exact List.nodup_cons.mpr ⟨ha,ih h⟩

theorem filterLengths {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter fun i => !p i).length = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => cases h : p x <;> simp [h] <;> omega

def excess {X Y : Type} [Fintype X] [Fintype Y] (b : ℕ) (R : X → Y → Bool) :=
  ∃ v : ℕ, v < b ∧ b.choose v < (Finset.univ.filter fun x =>
    2^v ∣ (Finset.univ.filter fun y => R x y = true).card ∧
    ¬ 2^(v+1) ∣ (Finset.univ.filter fun y => R x y = true).card).card

theorem sideBound {X Y : Type} [Fintype X] [Fintype Y] {b n : ℕ} (cy : Fintype.card Y = 2^b)
    (R : X → Y → Bool) (row : Function.Injective R) (col : Function.Injective (fun y x => R x y))
    (F : DMFormula n) (dir : Fin n → Bool) (P : X → Fin n → Bool) (Q : Y → Fin n → Bool)
    (rep : ∀ x y, F.eval (fun i => if dir i then Q y i else P x i) = R x y) :
    b ≤ ((ids F).filter dir).toFinset.card ∧
      (excess b R → b < ((ids F).filter dir).length) := by
  classical
  let W := ((ids F).filter dir).toFinset
  let sig := fun (y : Y) (j : W) => Q y j.val
  have si : Function.Injective sig := by
    intro y z eq
    apply col
    funext x
    change R x y = R x z
    rw [← rep x y,← rep x z]
    apply agree
    intro i hi
    by_cases d : dir i = true
    · simpa [d,sig] using congrFun eq (⟨i,by simp [W,hi,d]⟩ : W)
    · simp [d]
  have le : b ≤ W.card := by
    have c := Fintype.card_le_of_injective _ si
    simpa [cy,Nat.pow_le_pow_iff_right (by decide : 1 < 2)] using c
  refine ⟨le,?_⟩
  rintro ⟨v,hv,hbad⟩
  by_contra! low
  have cardW : W.card = b := by
    have up : W.card ≤ ((ids F).filter dir).length := List.toFinset_card_le _
    omega
  let equiv := Equiv.ofBijective sig ((Fintype.bijective_iff_injective_and_card sig).2 ⟨si,by simp [cy,cardW]⟩)
  let e : Y ≃ Finset W := equiv.trans boolSet
  let tag := fun i : Fin n => if hi : i ∈ W then some (⟨i,hi⟩ : W) else none
  have mem (i : Fin n) (h : i ∈ ids F) : i ∈ W ↔ dir i = true := by simp [W,h]
  have sz (l : List (Fin n)) (hl : ∀ i ∈ l, i ∈ ids F) :
      (l.filterMap tag).length = (l.filter dir).length := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      have hm := mem i (hl i (List.mem_cons_self ..))
      have he := ih (fun j hj => hl j (List.mem_cons_of_mem _ hj))
      by_cases d : dir i = true <;> simp [tag,hm,d,he]
  have full : (keys tag F).toFinset = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro j
    obtain ⟨hids,_⟩ := List.mem_filter.mp (List.mem_toFinset.mp j.property)
    exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨j.val,hids,by simp [tag,j.property]⟩)
  have nd : (keys tag F).Nodup := nodupOfLe _ (by
    rw [full,Finset.card_univ,Fintype.card_coe,cardW]
    exact (sz (ids F) (fun _ h => h)).trans_le low)
  let f := fun x s => R x (e.symm s)
  have encoded (s : Finset W) (j : W) : Q (e.symm s) j.val = decide (j ∈ s) := by
    change equiv (equiv.symm (boolSet.symm s)) j = _
    rw [equiv.apply_symm_apply]
    rfl
  have good (x : X) : valid (keys tag F).toFinset (mask tag F) (f x) := by
    have eq : f x = fun s => F.eval (inp tag (P x) s) := by
      funext s
      change R x (e.symm s) = _
      rw [← rep]
      apply agree
      intro i hi
      by_cases hw : i ∈ W
      · simpa [inp,tag,hw,(mem i hi).1 hw] using encoded s ⟨i,hw⟩
      · have d := mt (mem i hi).2 hw
        simp [inp,tag,hw,d]
    rw [eq]
    exact treeValid tag (P x) F nd
  have inj : Set.InjOn f ↑(Finset.univ : Finset X) := by
    intro x _ y _ eq
    apply row
    funext z
    simpa [f] using congrFun eq (e z)
  have bw := bounded Finset.univ f _ _ inj (fun x _ => good x) v (by simpa [cardW] using hv)
  have ew (x : X) : (Finset.univ.filter fun y => R x y = true).card = wt Finset.univ (f x) true := eqWeight e _
  simp only [← ew,Fintype.card_coe,cardW] at bw
  omega

theorem costs {X Y : Type} [Fintype X] [Fintype Y] {a b n : ℕ}
    (cx : Fintype.card X = 2^a) (cy : Fintype.card Y = 2^b)
    (R : X → Y → Bool) (row : Function.Injective R) (col : Function.Injective (fun y x => R x y))
    (F : DMFormula n) (dir : Fin n → Bool) (P : X → Fin n → Bool) (Q : Y → Fin n → Bool)
    (rep : ∀ x y, F.eval (fun i => if dir i then Q y i else P x i) = R x y) :
    a+b ≤ (ids F).toFinset.card ∧
      ((excess b R ∨ excess a (fun y x => R x y)) → a+b < F.leaves) ∧
      ((excess b R ∧ excess a (fun y x => R x y)) → a+b+2 ≤ F.leaves) := by
  classical
  let rev := fun i => !dir i
  obtain ⟨rb,rh⟩ := sideBound cy R row col F dir P Q rep
  obtain ⟨lb,lh⟩ := sideBound cx (fun y x => R x y) col row F rev Q P (by
    intro y x
    rw [← rep x y]
    apply agree
    intro i _
    cases e : dir i <;> simp [rev,e])
  have sum := Finset.card_filter_add_card_filter_not (s := (ids F).toFinset) (fun i => dir i = true)
  have sum' : ((ids F).filter dir).toFinset.card + ((ids F).filter rev).toFinset.card = (ids F).toFinset.card := by
    simpa [List.toFinset_filter,rev] using sum
  have rle := List.toFinset_card_le ((ids F).filter dir)
  have lle := List.toFinset_card_le ((ids F).filter rev)
  have len : ((ids F).filter dir).length + ((ids F).filter rev).length = F.leaves :=
    (filterLengths ..).trans (lengthIds F)
  exact ⟨by omega,fun h => h.elim (fun e => by have := rh e; omega) (fun e => by have := lh e; omega),
    fun ⟨h,g⟩ => by have := rh h; have := lh g; omega⟩

end PEqualNP.Outside.L_lib_3105_aux

theorem PEqualNP.Outside.L_lib_3105 :
∀ a b : ℕ, 0 < a → 0 < b →
  let X := Fin (2^a)
  let Y := Fin (2^b)
  ∀ R : X → Y → Bool, Function.Injective R → Function.Injective (fun y x => R x y) →
    let rd := fun x => (Finset.univ.filter fun y => R x y = true).card
    let cd := fun y => (Finset.univ.filter fun x => R x y = true).card
    let br := ∃ v : ℕ, v < b ∧ Nat.choose b v <
      (Finset.univ.filter fun x => 2^v ∣ rd x ∧ ¬ (2^(v+1) ∣ rd x)).card
    let bc := ∃ v : ℕ, v < a ∧ Nat.choose a v <
      (Finset.univ.filter fun y => 2^v ∣ cd y ∧ ¬ (2^(v+1) ∣ cd y)).card
    let T := Set (X × Y)
    let free : Set T := {u | (∃ P : Set X, u = {p | p.1 ∈ P}) ∨
                              (∃ Q : Set Y, u = {p | p.2 ∈ Q})}
    let step := fun (K : Set T) (g : T × T × Bool) => K ∪ {u |
      g.1 ∈ K ∧ g.2.1 ∈ K ∧ u = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)}
    ((br ∨ bc) → ∀ gs : List (T × T × Bool),
      {p : X × Y | R p.1 p.2 = true} ∈ gs.foldl step free → a+b ≤ gs.length) ∧
    (br ∧ bc → ∀ h l : ℕ, ∀ P : Fin h → X → Bool, ∀ Q : Fin l → Y → Bool,
      ∀ F : PEqualNP.MetaComplexity.DMFormula (h+l),
        (∀ x y, F.eval (Fin.addCases (fun i => P i x) (fun j => Q j y)) = R x y) →
        a+b+2 ≤ F.leaves) := by
  classical
  intro a b ha hb X Y R row col rd cd br bc T free step
  have cx : Fintype.card X = 2^a := Fintype.card_fin _
  have cy : Fintype.card Y = 2^b := Fintype.card_fin _
  constructor
  · intro bad gs hgs
    let target : T := {p | R p.1 p.2 = true}
    let e := Fintype.equivFin T
    obtain ⟨U,F,hU,le,sem,tight⟩ := L_lib_3105_aux.unfoldGates e free gs {target} (by
      intro u hu
      have eq := Finset.mem_singleton.mp hu
      exact eq ▸ hgs)
    obtain ⟨ids,he⟩ := sem target (Finset.mem_singleton_self _)
    have unary (i : Fin (Fintype.card T)) : ∃ (d : Bool) (P : Set X) (Q : Set Y),
        i ∈ U → ∀ x y, L_lib_3105_aux.reading e (x,y) i = if d then decide (y ∈ Q) else decide (x ∈ P) := by
      by_cases hi : i ∈ U
      · rcases hU i hi with ⟨P,ep⟩ | ⟨Q,eq⟩
        · exact ⟨false,P,∅,fun _ x y => by simp [L_lib_3105_aux.reading,ep]⟩
        · exact ⟨true,∅,Q,fun _ x y => by simp [L_lib_3105_aux.reading,eq]⟩
      · exact ⟨false,∅,∅,fun h => False.elim (hi h)⟩
    choose dir P Q hv using unary
    obtain ⟨lb,gap,_⟩ := L_lib_3105_aux.costs cx cy R row col (F target) dir
      (fun x i => decide (x ∈ P i)) (fun y i => decide (y ∈ Q i)) (by
        intro x y
        have eq := L_lib_3105_aux.agree (F target) (fun i => if dir i then decide (y ∈ Q i) else decide (x ∈ P i))
          (L_lib_3105_aux.reading e (x,y)) (fun i hi => (hv i (ids (List.mem_toFinset.mpr hi)) x y).symm)
        rw [eq]
        exact Bool.eq_iff_iff.mpr (he (x,y)))
    have hi := Finset.card_le_card ids
    have large := gap bad
    simp only [Finset.card_singleton,Finset.sum_singleton] at le tight
    by_contra! small
    have upper := tight (by omega)
    omega
  · intro bad h l P Q F hF
    let dir : Fin (h+l) → Bool := Fin.addCases (fun _ => false) (fun _ => true)
    let left := fun x => (Fin.addCases (fun i => P i x) (fun _ : Fin l => false) : Fin (h+l) → Bool)
    let right := fun y => (Fin.addCases (fun _ : Fin h => false) (fun j => Q j y) : Fin (h+l) → Bool)
    apply (L_lib_3105_aux.costs cx cy R row col F dir left right _).2.2 bad
    intro x y
    rw [← hF x y]
    apply L_lib_3105_aux.agree
    intro i _
    induction i using Fin.addCases <;> simp [dir,left,right]
