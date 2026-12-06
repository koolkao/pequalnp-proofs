import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3104_aux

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

def tagR (r b : ℕ) : Fin (r+b) → Option (Fin b) := Fin.addCases (fun _ => none) some

theorem hitsCount {r b : ℕ} (F : DMFormula (r+b)) (j : Fin b) :
    (keys (tagR r b) F).count j = DMFormula.rec (motive := fun _ => ℕ)
      (fun (i : Fin (r+b)) _ => if i.val = r+j.val then 1 else 0)
      (fun _ _ => Nat.add) (fun _ _ => Nat.add) F := by
  induction F with
  | lit i c =>
    induction i using Fin.addCases with
    | left i =>
      have ne : i.val ≠ r+j.val := by omega
      simp [keys,ids,tagR,ne]
    | right i =>
      simp [keys,ids,List.filterMap_cons,tagR,List.count_singleton,Fin.ext_iff]
  | and A B ha hb | or A B ha hb =>
    simp only [keys,ids,List.filterMap_append,List.count_append] at ha hb ⊢
    rw [ha,hb]
    rfl

end PEqualNP.Outside.L_lib_3104_aux

theorem PEqualNP.Outside.L_lib_3104 :
∀ r b : ℕ, ∀ F : PEqualNP.MetaComplexity.DMFormula (r+b),
  let hits := fun (j : Fin b) =>
    PEqualNP.MetaComplexity.DMFormula.rec (motive := fun _ => ℕ)
      (fun i _ => if i.val = r+j.val then 1 else 0)
      (fun _ _ => Nat.add) (fun _ _ => Nat.add) F
  let res := fun (a : Fin r → Bool) (y : Fin b → Bool) =>
    F.eval (Fin.addCases a y)
  let fs := Finset.univ.image res
  let wt := fun (f : (Fin b → Bool) → Bool) =>
    (Finset.univ.filter fun y => f y = true).card
  (∀ j, hits j = 1) → ∀ v : ℕ, v < b →
    (fs.filter fun f => 2^v ∣ wt f ∧ ¬ (2^(v+1) ∣ wt f)).card ≤ Nat.choose b v := by
  classical
  intro r b F hits res fs wt h v hv
  let e := @L_lib_3104_aux.boolSet (Fin b) _ _
  let f := fun (g : (Fin b → Bool) → Bool) (s : Finset (Fin b)) => g (e.symm s)
  let tag := L_lib_3104_aux.tagR r b
  have nodup : (L_lib_3104_aux.keys tag F).Nodup := List.nodup_iff_count_le_one.mpr fun j => by
    rw [L_lib_3104_aux.hitsCount]
    exact (h j).le
  have valid (g) (hg : g ∈ fs) : L_lib_3104_aux.valid (L_lib_3104_aux.keys tag F).toFinset
      (L_lib_3104_aux.mask tag F) (f g) := by
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hg
    let x : Fin (r+b) → Bool := Fin.addCases a (fun _ : Fin b => false)
    have eq (s : Finset (Fin b)) : L_lib_3104_aux.inp tag x s = Fin.addCases a (e.symm s) := by
      funext i
      induction i using Fin.addCases <;> simp [L_lib_3104_aux.inp,tag,L_lib_3104_aux.tagR,x,e,L_lib_3104_aux.boolSet]
    have := L_lib_3104_aux.treeValid tag x F nodup
    simpa only [eq] using this
  have inj : Set.InjOn f ↑fs := by
    intro g _ g' _ eq
    funext y
    simpa [f] using congrFun eq (e y)
  have bound := L_lib_3104_aux.bounded fs f _ _ inj valid v (by simpa using hv)
  have eq (g) : wt g = L_lib_3104_aux.wt Finset.univ (f g) true := L_lib_3104_aux.eqWeight e g
  simpa only [← eq,Fintype.card_fin] using bound
