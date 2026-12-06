import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3038_aux

theorem split_support {l : ℕ} (T : Finset (Fin l → Bool)) :
    ∃ S : Finset (Fin l), S.card ≤ T.card - 1 ∧
      ∀ u ∈ T, ∀ v ∈ T, (∀ i ∈ S, u i = v i) → u = v := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp⟩
  | @insert a T ha ih =>
    obtain ⟨S, hs, hinj⟩ := ih
    by_cases hc : ∃ b ∈ T, ∀ i ∈ S, a i = b i
    · obtain ⟨b, hb, hab⟩ := hc
      have hne : a ≠ b := fun h => ha (h ▸ hb)
      obtain ⟨j, hj⟩ : ∃ j, a j ≠ b j := by
        by_contra! h
        exact hne (funext h)
      have unique : ∀ v ∈ T, (∀ i ∈ S, a i = v i) → b = v := by
        intro v hv h
        exact hinj b hb v hv (fun i hi => (hab i hi).symm.trans (h i hi))
      have sep : ∀ v ∈ T, ¬ (∀ i ∈ insert j S, a i = v i) := by
        intro v hv h
        have e := unique v hv (fun i hi => h i (Finset.mem_insert_of_mem hi))
        exact hj (e ▸ h j (by simp))
      refine ⟨insert j S, ?_, ?_⟩
      · have := Finset.card_insert_le j S
        have := Finset.card_pos.mpr ⟨b,hb⟩
        rw [Finset.card_insert_of_notMem ha]
        omega
      · intro u hu v hv h
        rcases Finset.mem_insert.mp hu with rfl | huT <;>
          rcases Finset.mem_insert.mp hv with rfl | hvT
        · rfl
        · exact (sep _ hvT h).elim
        · exact (sep _ huT (fun i hi => (h i hi).symm)).elim
        · exact hinj _ huT _ hvT (fun i hi => h i (Finset.mem_insert_of_mem hi))
    · refine ⟨S, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem ha]
        omega
      · intro u hu v hv h
        rcases Finset.mem_insert.mp hu with rfl | huT <;>
          rcases Finset.mem_insert.mp hv with rfl | hvT
        · rfl
        · exact (hc ⟨_,hvT,h⟩).elim
        · exact (hc ⟨_,huT,fun i hi => (h i hi).symm⟩).elim
        · exact hinj _ huT _ hvT h

def Indep {V : Type} (G : SimpleGraph V) (I : Finset V) : Prop :=
  ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v

theorem common_bound {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (T : Finset V) (q : ℕ) (bd : ∀ I ⊆ T, Indep G I → I.card ≤ q)
    (A : V → Finset V) (hA : ∀ v ∈ T, A v ⊆ T ∧ Indep G (A v) ∧
      (A v).card = q ∧ v ∉ A v)
    (I : Finset V) (hI : I ⊆ T) (hi : Indep G I) (hq : I.card = q) :
    2*q ≤ T.card := by
  have step (Z : Finset V) (hz : Z ⊆ T) :
      ∃ C U : Finset V, C ⊆ U ∧ U ⊆ T ∧ Disjoint C Z ∧
        (∀ u ∈ C, ∀ v ∈ U, ¬ G.Adj u v) ∧ 2*q ≤ C.card + U.card := by
    induction Z using Finset.induction_on with
    | empty => exact ⟨I, I, fun _ h => h, hI, by simp, hi, by omega⟩
    | @insert z Z _ ih =>
      obtain ⟨C,U,hcu,hut,hd,hcross,hsize⟩ := ih (fun i h => hz (Finset.mem_insert_of_mem h))
      obtain ⟨hat,hind,hcard,hout⟩ := hA z (hz (by simp))
      let B := (C \ A z) ∪ (U ∩ A z)
      have hb : B ⊆ T := by
        intro i h
        rcases Finset.mem_union.mp h with h | h
        · exact hut (hcu (Finset.mem_sdiff.mp h).1)
        · exact hut (Finset.mem_inter.mp h).1
      have hib : Indep G B := by
        intro i h j h'
        rcases Finset.mem_union.mp h with h | h <;>
          rcases Finset.mem_union.mp h' with h' | h'
        · exact hcross _ (Finset.mem_sdiff.mp h).1 _ (hcu (Finset.mem_sdiff.mp h').1)
        · exact hcross _ (Finset.mem_sdiff.mp h).1 _ (Finset.mem_inter.mp h').1
        · exact fun he => hcross _ (Finset.mem_sdiff.mp h').1 _ (Finset.mem_inter.mp h).1 he.symm
        · exact hind _ (Finset.mem_inter.mp h).2 _ (Finset.mem_inter.mp h').2
      have hsmall := bd B hb hib
      have hdis : Disjoint (C \ A z) (U ∩ A z) := by
        exact Finset.disjoint_left.mpr (fun _ h h' => (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp h').2)
      change ((C \ A z) ∪ (U ∩ A z)).card ≤ q at hsmall
      rw [Finset.card_union_of_disjoint hdis] at hsmall
      refine ⟨C ∩ A z, U ∪ A z, ?_, Finset.union_subset hut hat, ?_, ?_, ?_⟩
      · exact fun _ h => Finset.mem_union_left _ (hcu (Finset.mem_inter.mp h).1)
      · apply Finset.disjoint_left.mpr
        intro i h h'
        rcases Finset.mem_insert.mp h' with rfl | h'
        · exact hout (Finset.mem_inter.mp h).2
        · exact Finset.disjoint_left.mp hd (Finset.mem_inter.mp h).1 h'
      · intro i h j h'
        rcases Finset.mem_union.mp h' with h' | h'
        · exact hcross _ (Finset.mem_inter.mp h).1 _ h'
        · exact hind _ (Finset.mem_inter.mp h).2 _ h'
      · have := Finset.card_union_add_card_inter U (A z)
        have := Finset.card_sdiff_add_card_inter C (A z)
        omega
  obtain ⟨C,U,hcu,hut,hd,_,hb⟩ := step T (fun _ h => h)
  have he : C = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
    (fun x hx => Finset.disjoint_left.mp hd hx (hut (hcu hx)))
  have := Finset.card_le_card hut
  simp [he] at hb
  omega

def Covers {V : Type} (G : SimpleGraph V) (T D : Finset V) : Prop :=
  ∀ u ∈ T, ∀ v ∈ T, G.Adj u v → u ∈ D ∨ v ∈ D

theorem obstruction {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    (fail : ¬ ∃ D : Finset V, D.card ≤ k ∧ Covers G Finset.univ D) :
    ∃ T : Finset V, T.card ≤ 2*k+2 ∧ ¬ ∃ D : Finset V, D.card ≤ k ∧ Covers G T D := by
  classical
  let bad := fun T : Finset V => ¬ ∃ D : Finset V, D.card ≤ k ∧ Covers G T D
  have ex : ∃ n, ∃ T : Finset V, T.card = n ∧ bad T := ⟨_,_,rfl,fail⟩
  obtain ⟨T, ht, hbad⟩ := Nat.find_spec ex
  refine ⟨T, ?_, hbad⟩
  by_contra! hbig
  let q := T.card - 1 - k
  have hq : q+1+k = T.card := by dsimp [q]; omega
  have bd : ∀ I ⊆ T, Indep G I → I.card ≤ q := by
    intro I hi hI
    by_contra! h
    apply hbad
    refine ⟨T \ I, ?_, ?_⟩
    · rw [Finset.card_sdiff_of_subset hi]
      omega
    · intro u hu v hv he
      by_cases hm : u ∈ I
      · exact Or.inr (Finset.mem_sdiff.mpr ⟨hv, fun hh => hI _ hm _ hh he⟩)
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨hu,hm⟩)
  have each (v : V) (hv : v ∈ T) : ∃ I : Finset V, I ⊆ T ∧ Indep G I ∧ I.card = q ∧ v ∉ I := by
    have hlt : (T.erase v).card < Nat.find ex := ht ▸ Finset.card_erase_lt_of_mem hv
    have hn := Nat.find_min ex hlt
    have hg : ¬ bad (T.erase v) := fun h => hn ⟨_,rfl,h⟩
    unfold bad at hg
    push Not at hg
    obtain ⟨D, hd, hc⟩ := hg
    let I := T.erase v \ D
    have hi : I ⊆ T := fun i h => Finset.mem_of_mem_erase (Finset.mem_sdiff.mp h).1
    have hI : Indep G I := by
      intro a ha b hb he
      exact (hc _ (Finset.mem_sdiff.mp ha).1 _ (Finset.mem_sdiff.mp hb).1 he).elim
        (Finset.mem_sdiff.mp ha).2 (Finset.mem_sdiff.mp hb).2
    refine ⟨I,hi,hI,le_antisymm (bd I hi hI) ?_, fun h => Finset.notMem_erase _ _ (Finset.mem_sdiff.mp h).1⟩
    have := Finset.card_sdiff_add_card_inter (T.erase v) D
    have := Finset.card_le_card (Finset.inter_subset_right : T.erase v ∩ D ⊆ D)
    have := Finset.card_erase_add_one hv
    dsimp [I]
    omega
  have each' (v : V) : ∃ I : Finset V, v ∈ T → I ⊆ T ∧ Indep G I ∧ I.card = q ∧ v ∉ I := by
    by_cases hv : v ∈ T
    · obtain ⟨I,hh⟩ := each v hv
      exact ⟨I, fun _ => hh⟩
    · exact ⟨∅,fun h => (hv h).elim⟩
  choose A hA using each'
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  obtain ⟨I,h1,h2,h3,_⟩ := each v hv
  have := common_bound G T q bd A hA I h1 h2 h3
  omega



open scoped Classical

theorem double_decay (b g d : ℕ) (h : b ≤ d*g) (hd : 0 < d) :
    2*b^d ≤ (b+g)^d := by
  by_cases hz : b = 0
  · simp [hz, Nat.ne_of_gt hd]
  have aux (n : ℕ) : (b+n*g)*b^n ≤ b*(b+g)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hh := Nat.mul_le_mul_right (b+g) ih
      simp only [pow_succ]
      calc
        _ ≤ (b+n*g)*b^n*(b+g) := by
          rw [Nat.succ_mul]
          nlinarith only [Nat.zero_le (n*g*b^n*g)]
        _ ≤ _ := by simpa [Nat.mul_assoc] using hh
  have hh := aux d
  have hl := Nat.mul_le_mul_right (b^d) h
  have hc : b*(2*b^d) ≤ b*(b+g)^d := by nlinarith only [hh,hl]
  exact Nat.le_of_mul_le_mul_left hc (by omega)

theorem good_count {X : Type} [Fintype X] (t : ℕ) (T : Finset X) (ht : T.card = t) :
    t.factorial*t^(Fintype.card X-t) ≤
      (Finset.univ.filter (fun f : X → Fin t => Set.InjOn f (T : Set X))).card := by
  classical
  let e : T ≃ Fin t := Fintype.equivFinOfCardEq (by simpa)
  let Q := {x : X // x ∉ T}
  let extn (u : Equiv.Perm (Fin t) × (Q → Fin t)) (x : X) :=
    if h : x ∈ T then u.1 (e ⟨x,h⟩) else u.2 ⟨x,h⟩
  let good := Finset.univ.filter (fun f : X → Fin t => Set.InjOn f (T : Set X))
  have lands (u : Equiv.Perm (Fin t) × (Q → Fin t)) : extn u ∈ good := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro a ha b hb h
    change a ∈ T at ha
    change b ∈ T at hb
    simp only [extn, dite_eq_left ha, dite_eq_left hb] at h
    exact congrArg Subtype.val (e.injective (u.1.injective h))
  have hi : Function.Injective extn := by
    intro u v huv
    apply Prod.ext
    · apply Equiv.ext
      intro i
      obtain ⟨x,rfl⟩ := e.surjective i
      simpa [extn,x.property] using congrFun huv x.val
    · funext x
      simpa [extn,x.property] using congrFun huv x.val
  have hh := Fintype.card_le_of_injective (fun u => (⟨extn u, lands u⟩ : good))
    (fun _ _ h => hi (congrArg Subtype.val h))
  rw [Fintype.card_coe] at hh
  simpa [Fintype.card_prod,Fintype.card_perm,Fintype.card_fun,Q,Fintype.card_subtype_compl,ht,good] using hh

theorem factorial_bound (t : ℕ) : t^t ≤ 4^t * t.factorial := by
  calc
    _ ≤ (2*t+1-t)^t := Nat.pow_le_pow_left (by omega) _
    _ ≤ (2*t).descFactorial t := Nat.pow_sub_le_descFactorial _ _
    _ = t.factorial * (2*t).choose t := Nat.descFactorial_eq_factorial_mul_choose _ _
    _ ≤ t.factorial * 2^(2*t) := Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)
    _ = _ := by rw [pow_mul]; ac_rfl

theorem small_hash {X : Type} [Fintype X] (t : ℕ) (ht : 0 < t)
    (hx : Fintype.card X ≤ 2^t) :
    ∃ H : Finset (X → Fin t), H.card ≤ 16^t ∧
      ∀ T : Finset X, T.card ≤ t → ∃ f ∈ H, Set.InjOn f (T : Set X) := by
  classical
  let M := Fintype.card X
  by_cases hM : M < t
  · let f (x : X) : Fin t := (Fintype.equivFin X x).castLE hM.le
    have hi : Function.Injective f := fun _ _ h => (Fintype.equivFin X).injective
      (Fin.ext (congrArg (fun i : Fin t => i.val) h))
    exact ⟨{f}, by rw [Finset.card_singleton]; exact Nat.one_le_iff_ne_zero.mpr (by positivity), fun T _ => ⟨f,by simp,hi.injOn⟩⟩
  have hMt : t ≤ M := by omega
  let a := t^M
  let g := t.factorial * t^(M-t)
  let b := a-g
  let d := 4^t
  let e := t*t+1
  let r := d*e
  let tests := (Finset.univ : Finset X).powersetCard t
  obtain ⟨T₀,_,hT₀⟩ := Finset.exists_superset_card_eq (s := (∅ : Finset X)) (n := t) (by simp) hMt
  have hga : g ≤ a := by
    have hh := (good_count t T₀ hT₀).trans (Finset.card_le_univ _)
    simpa [g,a,M,Fintype.card_fun] using hh
  have hsum : b+g = a := Nat.sub_add_cancel hga
  have hag : a ≤ d*g := by
    have hh := Nat.mul_le_mul_right (t^(M-t)) (factorial_bound t)
    rwa [← pow_add, Nat.add_sub_of_le hMt, Nat.mul_assoc] at hh
  have half := double_decay b g d (by omega) (pow_pos (by decide) _)
  rw [hsum] at half
  have decay : 2^e * b^r ≤ a^r := by
    simpa [r,pow_mul,mul_pow] using Nat.pow_le_pow_left half e
  have htest : tests.card ≤ 2^(t*t) := by
    rw [Finset.card_powersetCard,Finset.card_univ]
    exact (Nat.choose_le_pow _ _).trans (by simpa [pow_mul] using Nat.pow_le_pow_left hx t)
  let bad (T : Finset X) := Finset.univ.filter (fun f : X → Fin t => ¬Set.InjOn f (T : Set X))
  let fam (T : Finset X) := Finset.univ.image
    (fun F : Fin r → bad T => fun i => (F i).val)
  have hb (T) (hT : T ∈ tests) : (fam T).card ≤ b^r := by
    have h1 := good_count t T (Finset.mem_powersetCard.mp hT).2
    have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (X → Fin t)))
      (fun f => Set.InjOn f (T : Set X))
    have heq : (Finset.univ : Finset (X → Fin t)).card = a := by simp [a,M]
    rw [heq] at h2
    have hle : (bad T).card ≤ b := by
      dsimp only [bad,b,g,a,M] at *
      omega
    exact (Finset.card_image_le).trans (by simpa [Fintype.card_fun] using Nat.pow_le_pow_left hle r)
  have htotal : (tests.biUnion fam).card < (Finset.univ : Finset (Fin r → X → Fin t)).card := by
    have h1 := (Finset.card_biUnion_le (s := tests) (t := fam)).trans
      (Finset.sum_le_card_nsmul tests (fun T => (fam T).card) (b^r) hb)
    have h2 := Nat.mul_le_mul_right (b^r) htest
    have hpos : 0 < a^r := pow_pos (pow_pos ht _) _
    change 2^(t*t+1)*b^r ≤ a^r at decay
    rw [pow_succ] at decay
    simp only [Finset.card_univ,Fintype.card_fun,Fintype.card_fin]
    change _ < a^r
    simp only [nsmul_eq_mul] at h1
    nlinarith only [h1,h2,decay,hpos]
  obtain ⟨F,_,hF⟩ := Finset.exists_mem_notMem_of_card_lt_card htotal
  refine ⟨Finset.univ.image F, Finset.card_image_le.trans ?_, ?_⟩
  · simp only [Finset.card_univ,Fintype.card_fin]
    have ht2 : t+1 ≤ 2^t := Nat.lt_two_pow_self
    have hh := Nat.mul_le_mul ht2 ht2
    have he : e ≤ 4^t := by
      change t*t+1 ≤ _
      calc
        _ ≤ (t+1)*(t+1) := by nlinarith
        _ ≤ 2^t*2^t := hh
        _ = _ := by rw [← mul_pow]; norm_num
    calc
      r ≤ 4^t*4^t := Nat.mul_le_mul_left _ he
      _ = _ := by rw [← mul_pow]; norm_num
  · intro T hT
    obtain ⟨U,htu,hu⟩ := Finset.exists_superset_card_eq hT hMt
    have hgood : ∃ i, Set.InjOn (F i) (U : Set X) := by
      by_contra! h
      apply hF
      apply Finset.mem_biUnion.mpr
      refine ⟨U,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hu⟩,?_⟩
      exact Finset.mem_image.mpr ⟨fun i => ⟨F i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h i⟩⟩,
        Finset.mem_univ _,rfl⟩
    obtain ⟨i,hi⟩ := hgood
    exact ⟨F i,Finset.mem_image_of_mem _ (Finset.mem_univ i),hi.mono htu⟩


theorem color_family :
∀ l k : ℕ, ∃ H : Finset ((Fin l → Bool) → Fin (2*k+2)),
  H.card ≤ 2^(l+8*(k+1)) ∧
  (∀ f ∈ H, ∃ S : Finset (Fin l), S.card ≤ 2*k+1 ∧
    ∀ u v : Fin l → Bool, (∀ i ∈ S, u i = v i) → f u = f v) ∧
  ∀ G : SimpleGraph (Fin l → Bool),
    ((∃ A : Finset (Fin l → Bool), A.card ≤ k ∧
       ∀ u v, G.Adj u v → u ∈ A ∨ v ∈ A) ↔
     ∀ f ∈ H, ∃ D : Finset (Fin (2*k+2)), D.card ≤ k ∧
       ∀ u v, G.Adj u v → f u ∈ D ∨ f v ∈ D) := by
  classical
  intro l k
  let t := 2*k+2
  let P := (Finset.univ : Finset (Finset (Fin l))).filter (fun S => S.card ≤ 2*k+1)
  let proj (S : P) (x : Fin l → Bool) (i : (S.val : Finset (Fin l))) := x i.val
  have loc (S : P) := PEqualNP.Outside.L_lib_3038_aux.small_hash (X := ↥S.val → Bool) t
    (by dsimp [t]; omega) (by
      simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe]
      exact Nat.pow_le_pow_right (by decide) (by have := (Finset.mem_filter.mp S.property).2; dsimp [t]; omega))
  choose J hJ hsep using loc
  let block (S : P) := (J S).image (fun f => f ∘ proj S)
  let H := Finset.univ.biUnion block
  refine ⟨H, ?_, ?_, ?_⟩
  · have h1 := (Finset.card_biUnion_le (s := Finset.univ) (t := block)).trans
      (Finset.sum_le_card_nsmul Finset.univ (fun S => (block S).card) (16^t)
        (fun S _ => Finset.card_image_le.trans (hJ S)))
    have hp : P.card ≤ 2^l := by simpa using Finset.card_le_univ P
    simp only [Finset.card_univ,Fintype.card_coe,nsmul_eq_mul] at h1
    apply h1.trans
    calc
      _ ≤ 2^l*16^t := Nat.mul_le_mul_right _ hp
      _ = 2^(l+8*(k+1)) := by
        rw [pow_add (2 : ℕ) l (8*(k+1))]
        apply congrArg (fun z : ℕ => 2^l*z)
        change (2^4)^t = _
        rw [← pow_mul]
        apply congrArg (fun z : ℕ => 2^z)
        dsimp [t]
        omega
  · intro f hf
    obtain ⟨S,_,hs⟩ := Finset.mem_biUnion.mp hf
    obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hs
    refine ⟨S.val,(Finset.mem_filter.mp S.property).2,?_⟩
    intro u v h
    exact congrArg g (funext fun j => h j.val j.property)
  · intro G
    constructor
    · rintro ⟨A,ha,hcov⟩ f _
      refine ⟨A.image f, Finset.card_image_le.trans ha, ?_⟩
      intro u v he
      exact (hcov u v he).imp (Finset.mem_image_of_mem _) (Finset.mem_image_of_mem _)
    · intro h
      by_contra hf
      have fail : ¬ ∃ D : Finset (Fin l → Bool), D.card ≤ k ∧ PEqualNP.Outside.L_lib_3038_aux.Covers G Finset.univ D := by
        rintro ⟨D,hd,hc⟩
        exact hf ⟨D,hd,fun u v => hc u (Finset.mem_univ _) v (Finset.mem_univ _)⟩
      obtain ⟨T,ht,hbad⟩ := PEqualNP.Outside.L_lib_3038_aux.obstruction G k fail
      obtain ⟨S,hs,hs'⟩ := PEqualNP.Outside.L_lib_3038_aux.split_support T
      let s : P := ⟨S,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩⟩
      obtain ⟨g,hg,hi⟩ := hsep s (T.image (proj s)) (Finset.card_image_le.trans ht)
      let f := g ∘ proj s
      have hinj : Set.InjOn f (T : Set (Fin l → Bool)) := by
        intro u hu v hv he
        have hh := hi (Finset.mem_image_of_mem (proj s) hu) (Finset.mem_image_of_mem (proj s) hv) he
        exact hs' u hu v hv (fun i hmem => congrFun hh ⟨i,hmem⟩)
      have hmem : f ∈ H := Finset.mem_biUnion.mpr ⟨s,Finset.mem_univ _,Finset.mem_image_of_mem _ hg⟩
      obtain ⟨D,hd,hc⟩ := h f hmem
      let A := T.filter (fun u => f u ∈ D)
      apply hbad
      refine ⟨A,?_,?_⟩
      · apply (Finset.card_le_card_of_injOn f (t := D) (fun u hu => (Finset.mem_filter.mp hu).2)
          (hinj.mono (Finset.filter_subset _ T))).trans hd
      · intro u hu v hv he
        exact (hc _ _ he).imp (fun hh => Finset.mem_filter.mpr ⟨hu,hh⟩)
          (fun hh => Finset.mem_filter.mpr ⟨hv,hh⟩)

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover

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

def Valid (N : ℕ) (A : List Gate) : Prop :=
  (∀ g ∈ A, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) ∧
  ∀ j (hj : j < A.length), ∀ i ∈ A[j].inputs, i < N+j

def Live (N : ℕ) (A : List Gate) (w : ℕ) (P : List Bool → Prop) : Prop :=
  w < N+A.length ∧ ∀ x : List Bool, x.length = N → ((W A x).getD w false = true ↔ P x)

theorem persist {N A w P} (h : Live N A w P) (B : List Gate) : Live N (A++B) w P := by
  refine ⟨by have := h.1; simp; omega, ?_⟩
  intro x hx
  rw [W_getD_prefix _ _ _ _ (hx ▸ h.1)]
  exact h.2 x hx

theorem narrow {N A w P Q} (h : Live N A w P) (he : ∀ x, P x ↔ Q x) : Live N A w Q :=
  ⟨h.1,fun x hx => (h.2 x hx).trans (he x)⟩

def pair (u v : ℕ) : Gate := ⟨.and,[u,v]⟩

theorem valid_pair {N A u v} (ha : Valid N A) (hu : u < N+A.length) (hv : v < N+A.length) :
    Valid N (A++[pair u v]) := by
  constructor
  · intro g hg
    rcases List.mem_append.mp hg with h | h
    · exact ha.1 _ h
    · obtain rfl : g = pair u v := by simpa using h
      simp [pair]
  · intro j hj i hi
    by_cases hj' : j < A.length
    · rw [List.getElem_append_left hj'] at hi
      exact ha.2 j hj' i hi
    · have he : j = A.length := by simp at hj; omega
      subst j
      simp [pair] at hi
      rcases hi with rfl | rfl <;> assumption

theorem live_pair {N A u v P Q} (hu : Live N A u P) (hv : Live N A v Q) :
    Live N (A++[pair u v]) (N+A.length) (fun x => P x ∧ Q x) := by
  refine ⟨by simp,?_⟩
  intro x hx
  rw [← hx, W_last]
  simpa [pair,GateOp.eval] using and_congr (hu.2 x hx) (hv.2 x hx)

theorem bank {N : ℕ} {A : List Gate} (ha : Valid N A) (m : ℕ)
    (u v : Fin m → ℕ) (P Q : Fin m → List Bool → Prop)
    (hu : ∀ i, Live N A (u i) (P i)) (hv : ∀ i, Live N A (v i) (Q i)) :
    ∃ B : List Gate, ∃ w : Fin m → ℕ, B.length = m ∧ Valid N (A++B) ∧
      ∀ i, Live N (A++B) (w i) (fun x => P i x ∧ Q i x) := by
  induction m with
  | zero => exact ⟨[],Fin.elim0,rfl,by simpa using ha,fun i => i.elim0⟩
  | succ m ih =>
    obtain ⟨B,w,hlen,hb,hw⟩ := ih (fun i => u i.castSucc) (fun i => v i.castSucc)
      (fun i => P i.castSucc) (fun i => Q i.castSucc)
      (fun i => hu i.castSucc) (fun i => hv i.castSucc)
    let j := Fin.last m
    let g := pair (u j) (v j)
    have hu' := persist (hu j) B
    have hv' := persist (hv j) B
    refine ⟨B++[g],Fin.lastCases (N+(A++B).length) w,by simp [hlen],?_,?_⟩
    · rw [← List.append_assoc]
      exact valid_pair hb hu'.1 hv'.1
    · intro i
      rw [← List.append_assoc]
      refine Fin.lastCases ?_ (fun z => ?_) i
      · simpa [j,g] using live_pair hu' hv'
      · simpa using persist (hw z) [g]

def drop {n : ℕ} (S : Finset (Fin (n+1))) : Finset (Fin n) :=
  Finset.univ.filter (fun i => i.succ ∈ S)

theorem drop_card {n : ℕ} (S : Finset (Fin (n+1))) :
    (drop S).card ≤ (S.erase 0).card := by
  rw [← Finset.card_map (Fin.succEmb n) (s := drop S)]
  apply Finset.card_le_card
  intro i hi
  obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
  exact Finset.mem_erase.mpr ⟨Fin.succ_ne_zero _,(Finset.mem_filter.mp hj).2⟩

def idx {n : ℕ} (v : Bool) (i : Fin (2^n)) : Fin (2^(n+1)) :=
  ⟨2*i.val+v.toNat, by have := i.isLt; rw [pow_succ]; cases v <;> simp <;> omega⟩

def Matches {n : ℕ} (i : Fin (2^n)) (S : Finset (Fin n)) (b : Fin n → Bool) : Prop :=
  ∀ j ∈ S, i.val.testBit j.val = b j

def Want {n : ℕ} (P : Fin (2^n) → List Bool → Prop) (S : Finset (Fin n)) (b : Fin n → Bool)
    (x : List Bool) := ∀ i, Matches i S b → P i x


theorem idx_all {n : ℕ} (j : Fin (2^(n+1))) : ∃ v i, idx v i = j := by
  have hj : j.val < 2^n * 2 := lt_of_lt_of_eq j.isLt (pow_succ _ _)
  refine ⟨j.val.testBit 0,⟨j.val/2,by omega⟩,Fin.ext ?_⟩
  simpa [idx, Nat.bit_val, Nat.shiftRight_eq_div_pow] using Nat.bit_testBit_zero_shiftRight_one j.val

theorem matches_idx {n : ℕ} (v : Bool) (i : Fin (2^n)) (S : Finset (Fin (n+1))) (b) :
    Matches (idx v i) S b ↔ (0 ∈ S → v = b 0) ∧ Matches i (drop S) (fun j => b j.succ) := by
  have h0 : (idx v i).val.testBit 0 = v := by simpa [idx,Nat.bit_val] using Nat.testBit_bit_zero v i.val
  have h1 (j : Fin n) : (idx v i).val.testBit j.succ.val = i.val.testBit j.val := by
    simpa [idx,Nat.bit_val] using Nat.testBit_bit_succ j.val v i.val
  constructor
  · intro h
    exact ⟨fun hh => h0 ▸ h 0 hh, fun j hj => (h1 j).symm.trans (h j.succ (Finset.mem_filter.mp hj).2)⟩
  · rintro ⟨hv,hm⟩ j
    refine Fin.cases ?_ (fun i => ?_) j
    · intro hj
      exact h0.trans (hv hj)
    · intro hi
      exact (h1 i).trans (hm i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩))

theorem free_iff {n : ℕ} (P : Fin (2^(n+1)) → List Bool → Prop) (S b x) (hs : 0 ∉ S) :
    Want (fun i y => P (idx false i) y ∧ P (idx true i) y) (drop S) (fun j => b j.succ) x ↔
    Want P S b x := by
  constructor
  · intro h j hj
    obtain ⟨v,i,rfl⟩ := idx_all j
    have hh := h i ((matches_idx v i S b).mp hj).2
    cases v
    · exact hh.1
    · exact hh.2
  · intro h i hi
    exact ⟨h _ ((matches_idx _ _ _ _).mpr ⟨fun hh => (hs hh).elim,hi⟩),
      h _ ((matches_idx _ _ _ _).mpr ⟨fun hh => (hs hh).elim,hi⟩)⟩

theorem fixed_iff {n : ℕ} (P : Fin (2^(n+1)) → List Bool → Prop) (S b x) (hs : 0 ∈ S) :
    Want (fun i => P (idx (b 0) i)) (drop S) (fun j => b j.succ) x ↔ Want P S b x := by
  constructor
  · intro h j hj
    obtain ⟨v,i,rfl⟩ := idx_all j
    obtain ⟨hv,hi⟩ := (matches_idx v i S b).mp hj
    rw [hv hs]
    exact h _ hi
  · intro h i hi
    exact h _ ((matches_idx _ _ _ _).mpr ⟨fun _ => rfl,hi⟩)

def Can (n p : ℕ) : Prop :=
  ∀ (N : ℕ) (A : List Gate), Valid N A →
  ∀ (w : Fin (2^n) → ℕ) (P : Fin (2^n) → List Bool → Prop), (∀ i, Live N A (w i) (P i)) →
    ∃ B : List Gate, ∃ out : Finset (Fin n) → (Fin n → Bool) → ℕ,
      B.length ≤ 2^n * (2^(p+1)-1) ∧ Valid N (A++B) ∧
      ∀ S b, S.card ≤ p → Live N (A++B) (out S b) (Want P S b)

theorem strict {n} (ih : ∀ p, Can n p) (p N : ℕ) (A : List Gate) (ha : Valid N A)
    (w : Fin (2^n) → ℕ) (P : Fin (2^n) → List Bool → Prop) (hw : ∀ i, Live N A (w i) (P i)) :
    ∃ B : List Gate, ∃ out : Finset (Fin n) → (Fin n → Bool) → ℕ,
      B.length ≤ 2^n * (2^p-1) ∧ Valid N (A++B) ∧
      ∀ S b, S.card < p → Live N (A++B) (out S b) (Want P S b) := by
  cases p with
  | zero => exact ⟨[],fun _ _ => 0,by simp,by simpa using ha,by simp⟩
  | succ p => simpa only [Nat.lt_succ_iff] using ih p N A ha w P hw


theorem build (n : ℕ) : ∀ p, Can n p := by
  induction n with
  | zero =>
    intro p N A ha w P hw
    let o : Fin (2^0) := ⟨0,by decide⟩
    refine ⟨[],fun _ _ => w o,by simp,by simpa using ha,?_⟩
    intro S b _
    rw [List.append_nil]
    apply narrow (hw o)
    intro x
    constructor
    · intro hh i _
      have hi : i = o := Fin.ext (by have := i.isLt; change i.val = 0; simp at this; omega)
      simpa [hi] using hh
    · intro h
      exact h o (fun i => i.elim0)
  | succ n ih =>
    intro p N A ha w P hw
    obtain ⟨B,off,hB,vB,lB⟩ := strict ih p N A ha (fun i => w (idx false i))
      (fun i => P (idx false i)) (fun i => hw _)
    obtain ⟨C,on,hC,vC,lC⟩ := strict ih p N (A++B) vB (fun i => w (idx true i))
      (fun i => P (idx true i)) (fun i => persist (hw _) B)
    obtain ⟨D,z,hD,vD,lD⟩ := bank vC (2^n) (fun i => w (idx false i)) (fun i => w (idx true i))
      (fun i => P (idx false i)) (fun i => P (idx true i))
      (fun i => persist (persist (hw _) B) C) (fun i => persist (persist (hw _) B) C)
    obtain ⟨E,free,hE,vE,lE⟩ := ih p N _ vD z _ lD
    let out (S : Finset (Fin (n+1))) (b : Fin (n+1) → Bool) :=
      if 0 ∈ S then (if b 0 then on else off) (drop S) (fun i => b i.succ)
      else free (drop S) (fun i => b i.succ)
    refine ⟨B++C++D++E,out,?_,by simpa only [List.append_assoc] using vE,?_⟩
    · simp only [List.length_append,hD,pow_succ (2 : ℕ) n]
      have hp : 2^(p+1)-1 = 2*(2^p-1)+1 := by
        rw [pow_succ]
        have := Nat.two_pow_pos p
        omega
      rw [hp] at hE ⊢
      nlinarith only [hB,hC,hE]
    · intro S b hs
      have hd := drop_card S
      by_cases h0 : 0 ∈ S
      · have hlt : (drop S).card < p := by have := Finset.card_erase_add_one h0; omega
        have hi := fixed_iff P S b
        cases hbit : b 0 with
        | false =>
          have h := persist (persist (persist (lB (drop S) (fun i => b i.succ) hlt) C) D) E
          apply narrow (by simpa only [out,ite_eq_left h0,hbit,Bool.false_eq_true,ite_false,List.append_assoc] using h)
          intro x
          simpa only [hbit] using hi x h0
        | true =>
          have h := persist (persist (lC (drop S) (fun i => b i.succ) hlt) D) E
          apply narrow (by simpa only [out,ite_eq_left h0,hbit,ite_true,List.append_assoc] using h)
          intro x
          simpa only [hbit] using hi x h0
      · have hd' : (drop S).card ≤ p := hd.trans ((Finset.card_le_card (Finset.erase_subset _ _)).trans hs)
        have h := lE (drop S) (fun i => b i.succ) hd'
        apply narrow (by simpa only [out,ite_eq_right h0,List.append_assoc] using h)
        exact fun x => free_iff P S b x h0


def Computes (N : ℕ) (A : List Gate) (cost : ℕ) (P : List Bool → Prop) :=
  ∀ D : List Gate, Valid N (A++D) → ∃ E : List Gate, ∃ w : ℕ, E.length ≤ cost ∧
    Valid N ((A++D)++E) ∧ Live N ((A++D)++E) w P

theorem from_live {N A w P} (h : Live N A w P) : Computes N A 0 P := by
  intro D hd
  exact ⟨[],w,by simp,by simpa using hd,by simpa using persist h D⟩

theorem conv_comp {N A c d P Q} (h : Computes N A c P) (hc : c ≤ d) (hp : ∀ x, P x ↔ Q x) :
    Computes N A d Q := by
  intro D hd
  obtain ⟨E,w,he,hv,hw⟩ := h D hd
  exact ⟨E,w,he.trans hc,hv,narrow hw hp⟩

def group {I : Type} (all : Bool) (T : Finset I) (P : I → List Bool → Prop) (x : List Bool) :=
  if all then ∀ i ∈ T, P i x else ∃ i ∈ T, P i x

def gate (all : Bool) (L : List ℕ) : Gate := ⟨if all then .and else .or,L⟩

theorem valid_gate {N A} (ha : Valid N A) (all : Bool) (L : List ℕ) (hl : L.length ≤ 2)
    (hi : ∀ i ∈ L, i < N + A.length) : Valid N (A ++ [gate all L]) := by
  constructor
  · intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact ha.1 _ hg
    · obtain rfl : g = gate all L := by simpa using hg
      exact ⟨by cases all <;> simp [gate],hl⟩
  · intro j hj i h
    by_cases hj' : j < A.length
    · rw [List.getElem_append_left hj'] at h
      exact ha.2 _ hj' _ h
    · have he : j = A.length := by simp at hj; omega
      subst j
      apply hi i
      simpa [gate] using h

theorem combine {I : Type} [DecidableEq I] (N : ℕ) (A : List Gate) (all : Bool) (T : Finset I)
    (P : I → List Bool → Prop) (c : ℕ) (hh : ∀ i ∈ T, Computes N A c (P i)) :
    Computes N A (1+T.card*(c+1)) (group all T P) := by
  induction T using Finset.induction_on with
  | empty =>
    intro D hd
    let g := gate all []
    refine ⟨[g],N+(A++D).length,by simp,valid_gate hd _ _ (by simp) (by simp),⟨by simp,?_⟩⟩
    intro x hx
    rw [← hx,W_last]
    cases all <;> simp [g,gate,GateOp.eval,group]
  | @insert u T hu ih =>
    intro D hd
    obtain ⟨B,w,hb,vb,wb⟩ := ih (fun i hi => hh i (Finset.mem_insert_of_mem hi)) D hd
    obtain ⟨C,z,hc,vc,wc⟩ := hh u (by simp) (D++B) (by simpa [List.append_assoc] using vb)
    let base := (A++(D++B))++C
    have hw : Live N base w (group all T P) := by simpa [base,List.append_assoc] using persist wb C
    let g := gate all [z,w]
    have vg : Valid N (base++[g]) := valid_gate vc all _ (by simp)
      (by intro i h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl|rfl; exact wc.1; exact hw.1)
    refine ⟨B++C++[g],N+base.length,?_,by simpa only [List.append_assoc,base] using vg,?_⟩
    · simp only [List.length_append,List.length_singleton,Finset.card_insert_of_notMem hu,Nat.add_mul]
      omega
    · have live : Live N (base++[g]) (N+base.length) (group all (insert u T) P) := by
        refine ⟨by simp,?_⟩
        intro x hx
        rw [← hx,W_last]
        have h1 := wc.2 x hx
        have h2 := hw.2 x hx
        change (W base x).getD z false = true ↔ P u x at h1
        cases all <;> simp [g,gate,GateOp.eval,group] at h1 h2 ⊢
        · exact or_congr h1 h2
        · exact and_congr h1 h2
      simpa only [base,List.append_assoc] using live

def bits {n : ℕ} (i : Fin (2^n)) (j : Fin n) := i.val.testBit j.val

theorem bits_bij (n : ℕ) : Function.Bijective (@bits n) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,by simp⟩
  intro a b he
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < n
  · exact congrFun he ⟨j,hj⟩
  · have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt hj)
    rw [Nat.testBit_eq_false_of_lt (a.isLt.trans_le hh),Nat.testBit_eq_false_of_lt (b.isLt.trans_le hh)]

def mask {l : ℕ} (S : Finset (Fin l)) :=
  S.map (Fin.castAddEmb l) ∪ S.map (Fin.natAddEmb l)

def restrict {l : ℕ} (S : Finset (Fin l)) (u : Fin l → Bool) (i : S) := u i.val

def extbits {l : ℕ} (S : Finset (Fin l)) (a : S → Bool) (i : Fin l) :=
  if h : i ∈ S then a ⟨i,h⟩ else false

theorem query_cube {l : ℕ} (Q : (Fin l → Bool) → (Fin l → Bool) → List Bool → Prop)
    (S : Finset (Fin l)) (a b : S → Bool) (x : List Bool) :
    Want (fun i => Q (fun j => bits i (Fin.castAdd l j)) (fun j => bits i (Fin.natAdd l j)))
      (mask S) (Fin.append (extbits S a) (extbits S b)) x ↔
      ∀ u v, restrict S u = a → restrict S v = b → Q u v x := by
  have key (i : Fin (2^(l+l))) :
      Matches i (mask S) (Fin.append (extbits S a) (extbits S b)) ↔
        restrict S (fun j => bits i (Fin.castAdd l j)) = a ∧
        restrict S (fun j => bits i (Fin.natAdd l j)) = b := by
    constructor
    · intro h
      constructor <;> funext j
      · have hh := h (Fin.castAdd l j.val) (Finset.mem_union_left _ (Finset.mem_map_of_mem _ j.property))
        simpa [bits,restrict,extbits,j.property] using hh
      · have hh := h (Fin.natAdd l j.val) (Finset.mem_union_right _ (Finset.mem_map_of_mem _ j.property))
        rw [Fin.append_right] at hh
        simpa [bits,restrict,extbits,j.property] using hh
    · rintro ⟨h1,h2⟩ j hj
      rcases Finset.mem_union.mp hj with hm | hm
      · obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hm
        simpa [bits,restrict,extbits,hz] using congrFun h1 ⟨z,hz⟩
      · obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hm
        change _ = Fin.append _ _ (Fin.natAdd l z)
        rw [Fin.append_right]
        simpa [bits,restrict,extbits,hz] using congrFun h2 ⟨z,hz⟩
  constructor
  · intro h u v hu hv
    obtain ⟨i,hi⟩ := (bits_bij (l+l)).surjective (Fin.append u v)
    have he1 : (fun j => bits i (Fin.castAdd l j)) = u := by simp [hi]
    have he2 : (fun j => bits i (Fin.natAdd l j)) = v := by simp only [hi, Fin.append_right]
    have hh := h i ((key i).mpr (by rw [he1,he2]; exact ⟨hu,hv⟩))
    simpa only [he1,he2] using hh
  · intro h i hm
    exact h _ _ ((key i).mp hm).1 ((key i).mp hm).2


def Probes {l k : ℕ} (H : Finset ((Fin l → Bool) → Fin (2*k+2)))
    (Q : (Fin l → Bool) → (Fin l → Bool) → List Bool → Prop) (x : List Bool) :=
  ∀ f ∈ H, ∃ D : Finset (Fin (2*k+2)), D.card ≤ k ∧
    ∀ u v, f u ∉ D → f v ∉ D → Q u v x

theorem probe_comp {l k N A} (H : Finset ((Fin l → Bool) → Fin (2*k+2)))
    (Q : (Fin l → Bool) → (Fin l → Bool) → List Bool → Prop)
    (loc : ∀ f ∈ H, ∃ S : Finset (Fin l), S.card ≤ 2*k+1 ∧
      ∀ u v : Fin l → Bool, (∀ i ∈ S, u i = v i) → f u = f v)
    (banked : ∀ (S : Finset (Fin l)), S.card ≤ 2*k+1 → ∀ a b : S → Bool, Computes N A 0
      (fun x => ∀ u v, restrict S u = a → restrict S v = b → Q u v x)) :
    Computes N A (1+H.card*(2+2^(2*k+2)*(2+2^(2*(2*k+1))))) (Probes H Q) := by
  classical
  let Ds := (Finset.univ : Finset (Finset (Fin (2*k+2)))).filter (fun D => D.card ≤ k)
  let P (f : (Fin l → Bool) → Fin (2*k+2)) (D : Finset (Fin (2*k+2))) (x : List Bool) :=
    ∀ u v, f u ∉ D → f v ∉ D → Q u v x
  have per f (hf : f ∈ H) (D : Finset (Fin (2*k+2))) :
      Computes N A (1+2^(2*(2*k+1))) (P f D) := by
    obtain ⟨S,hs,hh⟩ := loc f hf
    have ec (u : Fin l → Bool) : f (extbits S (restrict S u)) = f u := by
      exact hh _ _ (fun i hi => by simp [extbits,restrict,hi])
    let T := (Finset.univ : Finset ((S → Bool) × (S → Bool))).filter
      (fun ab => f (extbits S ab.1) ∉ D ∧ f (extbits S ab.2) ∉ D)
    let R (ab : (S → Bool) × (S → Bool)) (x : List Bool) :=
      ∀ u v, restrict S u = ab.1 → restrict S v = ab.2 → Q u v x
    have hcard : T.card ≤ 2^(2*(2*k+1)) := by
      apply (Finset.card_le_univ T).trans
      simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe]
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    apply conv_comp (combine N A true T R 0 (fun i _ => banked S hs i.1 i.2)) (by omega)
    intro x
    change (if true then _ else _) ↔ _
    simp only [ite_true]
    constructor
    · intro h u v hu hv
      apply h (restrict S u,restrict S v) _ u v rfl rfl
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa only [ec] using And.intro hu hv⟩
    · intro h ab hab u v hu hv
      obtain ⟨h1,h2⟩ := (Finset.mem_filter.mp hab).2
      rw [← hu,ec] at h1
      rw [← hv,ec] at h2
      exact h u v h1 h2
  have hD : Ds.card ≤ 2^(2*k+2) := by simpa using Finset.card_le_univ Ds
  have mid f (hf : f ∈ H) : Computes N A (1+2^(2*k+2)*(2+2^(2*(2*k+1)))) (group false Ds (P f)) := by
    apply conv_comp (combine N A false Ds (P f) _ (fun i _ => per f hf i)) _ (fun _ => Iff.rfl)
    have := Nat.mul_le_mul_right (2+2^(2*(2*k+1))) hD
    nlinarith only [this]
  apply conv_comp (combine N A true H (fun f => group false Ds (P f)) _ mid) _ ?_
  · exact le_of_eq (by ring)
  · intro x
    simp [group,Probes,Ds,P]


def Entry {m l : ℕ} (e : Fin m → (Fin l → Bool)) (u v : Fin l → Bool) (x : List Bool) :=
  ∀ i j, e i = u → e j = v → i < j → x.getD (i.val*m+j.val) false = true

theorem board_rule {m l k} (hk : k ≤ m) (e : Fin m → Fin l → Bool) (he : Function.Injective e)
    (H : Finset ((Fin l → Bool) → Fin (2*k+2)))
    (test : ∀ G : SimpleGraph (Fin l → Bool),
      ((∃ A : Finset (Fin l → Bool), A.card ≤ k ∧
        ∀ u v, G.Adj u v → u ∈ A ∨ v ∈ A) ↔
      ∀ f ∈ H, ∃ D : Finset (Fin (2*k+2)), D.card ≤ k ∧
        ∀ u v, G.Adj u v → f u ∈ D ∨ f v ∈ D)) (x : List Bool) :
    Probes H (Entry e) x ↔ ∃ A : Finset (Fin m), A.card = m-k ∧
      ∀ i ∈ A, ∀ j ∈ A, i < j → x.getD (i.val*m+j.val) false = true := by
  classical
  let G : SimpleGraph (Fin l → Bool) := {
    Adj := fun u v => ¬Entry e u v x ∨ ¬Entry e v u x
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun u h => by
      have h1 : Entry e u u x := by
        intro i j hi hj hlt
        exact (hlt.ne (he (hi.trans hj.symm))).elim
      exact h.elim (fun h => h h1) (fun h => h h1)⟩ }
  have enc : Probes H (Entry e) x ↔ ∀ f ∈ H, ∃ D : Finset (Fin (2*k+2)), D.card ≤ k ∧
      ∀ u v, G.Adj u v → f u ∈ D ∨ f v ∈ D := by
    constructor
    · intro h f hf
      obtain ⟨D,hd,hh⟩ := h f hf
      refine ⟨D,hd,?_⟩
      intro u v ha
      by_contra! hn
      exact ha.elim (fun h => h (hh u v hn.1 hn.2)) (fun h => h (hh v u hn.2 hn.1))
    · intro h f hf
      obtain ⟨D,hd,hh⟩ := h f hf
      refine ⟨D,hd,?_⟩
      intro u v hu hv
      by_contra hn
      exact (hh u v (Or.inl hn)).elim hu hv
  rw [enc,← test G]
  constructor
  · rintro ⟨D,hd,hh⟩
    let Z := Finset.univ.filter (fun i => e i ∈ D)
    have hz : Z.card ≤ D.card := Finset.card_le_card_of_injOn e
      (fun i hi => (Finset.mem_filter.mp hi).2) he.injOn
    have hc : m-k ≤ Zᶜ.card := by simp only [Finset.card_compl,Fintype.card_fin]; omega
    obtain ⟨A,ha,hs⟩ := Finset.exists_subset_card_eq hc
    refine ⟨A,hs,?_⟩
    intro i hi j hj hlt
    have out (a) (hh' : a ∈ A) : e a ∉ D := fun h =>
      Finset.mem_compl.mp (ha hh') (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    by_contra h
    have hadj : G.Adj (e i) (e j) := Or.inl (fun h' => h (h' i j rfl rfl hlt))
    exact (hh _ _ hadj).elim (out _ hi) (out _ hj)
  · rintro ⟨A,ha,hh⟩
    refine ⟨Aᶜ.image e,(Finset.card_image_le (s := Aᶜ) (f := e)).trans (by rw [Finset.card_compl,Fintype.card_fin,ha]; omega),?_⟩
    intro u v huv
    by_contra! h
    have key (a b : Fin l → Bool) (ha : a ∉ Aᶜ.image e) (hb : b ∉ Aᶜ.image e) : Entry e a b x := by
      intro i j hi hj hlt
      subst a
      subst b
      apply hh i _ j _ hlt
      · by_contra h'
        exact ha (Finset.mem_image_of_mem _ (Finset.mem_compl.mpr h'))
      · by_contra h'
        exact hb (Finset.mem_image_of_mem _ (Finset.mem_compl.mpr h'))
    exact huv.elim (fun h' => h' (key _ _ h.1 h.2)) (fun h' => h' (key _ _ h.2 h.1))

theorem initial {m l : ℕ} (e : Fin m → Fin l → Bool) (he : Function.Injective e) :
    ∃ w : (Fin l → Bool) → (Fin l → Bool) → ℕ,
      ∀ u v, Live (m*m) [gate true []] (w u v) (Entry e u v) := by
  classical
  have each (u v : Fin l → Bool) : ∃ w, Live (m*m) [gate true []] w (Entry e u v) := by
    by_cases hex : ∃ i j, e i = u ∧ e j = v ∧ i < j
    · obtain ⟨i,j,rfl,rfl,hij⟩ := hex
      have hlt : i.val*m+j.val < m*m := by
        have hb := Nat.mul_le_mul_right m (show i.val+1 ≤ m from i.isLt)
        have := j.isLt
        rw [Nat.succ_mul] at hb
        omega
      refine ⟨i.val*m+j.val,by simp; omega,?_⟩
      intro x hx
      rw [W_input _ _ _ (by omega)]
      constructor
      · intro h a b ha hb _
        simpa [he ha,he hb] using h
      · intro h
        exact h i j rfl rfl hij
    · refine ⟨m*m,by simp,?_⟩
      intro x hx
      have h : (W [gate true []] x).getD (m*m) false = true := by
        simp [W,gate,GateOp.eval,hx]
      simp only [h,true_iff]
      exact fun i j hi hj hij => (hex ⟨i,j,hi,hj,hij⟩).elim
  choose w hw using each
  exact ⟨w,hw⟩

theorem board_size (m l k h a b : ℕ) (hl : 2^l ≤ 2*(m+1))
    (hh : h ≤ 2^(l+8*(k+1))) (ha : a ≤ 2^(l+l)*(2^(2*(2*k+1)+1)-1))
    (hb : b ≤ 1+h*(2+2^(2*k+2)*(2+2^(2*(2*k+1))))) :
    1+a+b ≤ 2^(32*(k+1))*(m+1)^2 := by
  let M := m+1
  let K := 2^(k+1)
  have hK : 2 ≤ K := by dsimp [K]; rw [pow_succ]; have := Nat.two_pow_pos k; omega
  have kpow (v : ℕ) : K^v = 2^(v*(k+1)) := by dsimp [K]; rw [← pow_mul,Nat.mul_comm]
  have e1 : 2^(2*k+2) = K^2 := by rw [kpow]; congr 1
  have e2 : 2^(2*(2*k+1)) ≤ K^4 := by rw [kpow]; apply Nat.pow_le_pow_right (by decide); omega
  have e3 : 2^(2*(2*k+1)+1)-1 ≤ K^4 := by
    apply (Nat.sub_le _ _).trans
    rw [kpow]; apply Nat.pow_le_pow_right (by decide); omega
  have hm : h ≤ 2*M*K^8 := by
    rw [pow_add,← kpow] at hh
    exact hh.trans (Nat.mul_le_mul_right _ hl)
  have ham : a ≤ (2*M)^2*K^4 := by
    rw [pow_add] at ha
    apply ha.trans (Nat.mul_le_mul _ e3)
    simpa [pow_two] using Nat.mul_le_mul hl hl
  have k4 : 2 ≤ K^4 := (by decide : 2 ≤ 2^4).trans (Nat.pow_le_pow_left hK 4)
  have k6 : 2 ≤ K^6 := (by decide : 2 ≤ 2^6).trans (Nat.pow_le_pow_left hK 6)
  have inner : 2+2^(2*k+2)*(2+2^(2*(2*k+1))) ≤ 4*K^6 := by
    rw [e1]
    have hh := Nat.mul_le_mul_left (K^2) (show 2+2^(2*(2*k+1)) ≤ 2*K^4 by omega)
    nlinarith only [hh,k6]
  have hbm := hb.trans (Nat.add_le_add_left (Nat.mul_le_mul hm inner) 1)
  have kk : K^4 ≤ K^14 := Nat.pow_le_pow_right (by omega) (by decide)
  have k14 : 1 ≤ K^14 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have mm : 1 ≤ M := Nat.succ_pos _
  have mm' : M ≤ M^2 := by nlinarith only [Nat.mul_le_mul_left M mm]
  have aa := Nat.mul_le_mul_left ((2*M)^2) kk
  have bb := Nat.mul_le_mul_right (K^14) mm'
  have cc : 1 ≤ M^2*K^14 := Nat.mul_pos (pow_pos (show M > 0 by omega) _) (by omega)
  have s : 1+a+b ≤ 16*(M^2*K^14) := by nlinarith only [ham,hbm,aa,bb,cc]
  have k18 : 16 ≤ K^18 := (by decide : 16 ≤ 2^18).trans (Nat.pow_le_pow_left hK 18)
  apply s.trans
  calc
    _ ≤ K^18*(M^2*K^14) := Nat.mul_le_mul_right _ k18
    _ = K^32*M^2 := by ring
    _ = _ := by rw [kpow]

theorem board_list {m : ℕ} (x : Fin m → Fin m → Bool) :
    (List.finRange m).flatMap (fun i => List.ofFn (x i)) =
      List.ofFn (fun z : Fin (m*m) => x (finProdFinEquiv.symm z).1 (finProdFinEquiv.symm z).2) := by
  rw [List.ofFn_mul]
  simp only [List.ofFn_eq_map, List.flatMap_def]
  congr 1
  apply List.map_congr_left
  intro i _
  apply List.map_congr_left
  intro j _
  have h (w : Fin (m*m)) (hw : w.val = i.val*m+j.val) : w = finProdFinEquiv (i,j) := by
    apply Fin.ext
    change w.val = j.val + m*i.val
    rw [hw,Nat.mul_comm,Nat.add_comm]
  have hj : i.val*m+j.val < m*m := by simpa [Nat.add_comm,Nat.mul_comm] using (finProdFinEquiv (i,j)).isLt
  rw [h ⟨_,hj⟩ rfl,Equiv.symm_apply_apply]

theorem construct :
∀ m k : ℕ, k ≤ m →
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (m*m) C ∧
    C.output < m*m + C.size ∧
    C.size ≤ 2^(32*(k+1)) * (m+1)^2 ∧
    ∀ x : Fin m → Fin m → Bool,
      (C.eval ((List.finRange m).flatMap (fun i => List.ofFn (x i))) = true ↔
        ∃ A : Finset (Fin m), A.card = m-k ∧
          ∀ i ∈ A, ∀ j ∈ A, i < j → x i j = true) := by
  classical
  intro m k hk
  let l := Nat.log 2 (m+1) + 1
  have ml : m ≤ 2^l := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (m+1)).le.trans' (by omega)
  have hl : 2^l ≤ 2*(m+1) := by
    dsimp [l]
    rw [pow_succ]
    have hh : 2^Nat.log 2 (m+1) ≤ m+1 := Nat.pow_log_le_self 2 (by omega)
    omega
  let e (i : Fin m) := bits (Fin.castLE ml i)
  have he : Function.Injective e := by
    intro i j h
    exact Fin.ext (congrArg (fun z : Fin (2^l) => z.val) ((bits_bij l).injective h))
  obtain ⟨H,hH,hS,hG⟩ := color_family l k
  let A := [gate true []]
  have vA : Valid (m*m) A := valid_gate (A := []) ⟨by simp,by simp⟩ true [] (by simp) (by simp)
  obtain ⟨w,hw⟩ := initial e he
  let row (i : Fin (2^(l+l))) (j : Fin l) := bits i (Fin.castAdd l j)
  let col (i : Fin (2^(l+l))) (j : Fin l) := bits i (Fin.natAdd l j)
  obtain ⟨B,out,hB,vB,lB⟩ := build (l+l) (2*(2*k+1)) (m*m) A vA
    (fun i => w (row i) (col i)) (fun i => Entry e (row i) (col i))
    (fun i => hw _ _)
  have banked (S : Finset (Fin l)) (hs : S.card ≤ 2*k+1) (a b : S → Bool) :
      Computes (m*m) (A++B) 0 (fun x => ∀ u v, restrict S u = a → restrict S v = b → Entry e u v x) := by
    have hc : (mask S).card ≤ 2*(2*k+1) := by
      have hh := Finset.card_union_le (S.map (Fin.castAddEmb l)) (S.map (Fin.natAddEmb l))
      simp only [Finset.card_map] at hh
      dsimp only [mask]
      omega
    exact from_live (narrow (lB (mask S) (Fin.append (extbits S a) (extbits S b)) hc)
      (query_cube (Entry e) S a b))
  obtain ⟨D,o,hD,vD,lD⟩ := probe_comp H (Entry e) hS banked [] (by simpa using vB)
  simp only [List.append_nil] at vD lD
  let C : Circuit := ⟨(A++B)++D,o⟩
  refine ⟨C,vD.1,?_,lD.1,?_,?_⟩
  · intro j hj i hi
    apply vD.2 j hj i
    simpa only [gateAt,C,List.getD_eq_getElem _ _ hj] using hi
  · have hh := board_size m l k H.card B.length D.length hl hH hB hD
    simpa [C,Circuit.size,A,List.length_append,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh
  · intro x
    let data := (List.finRange m).flatMap (fun i => List.ofFn (x i))
    have hd : data.length = m*m := by simp [data,board_list]
    have hget (i j : Fin m) : data.getD (i.val*m+j.val) false = x i j := by
      let z := finProdFinEquiv (i,j)
      have hzv : i.val*m+j.val = z.val := by change _ = j.val + m*i.val; ring
      rw [hzv]
      have hz : z.val < data.length := lt_of_lt_of_eq z.isLt hd.symm
      rw [List.getD_eq_getElem _ _ hz]
      simp only [data,board_list,List.getElem_ofFn]
      change x (finProdFinEquiv.symm z).1 (finProdFinEquiv.symm z).2 = _
      simp [z]
    have hh := (lD.2 data hd).trans (board_rule hk e he H hG data)
    change ((W ((A++B)++D) data).getD o false = true ↔ _)
    simpa only [hget] using hh

end PEqualNP.Outside.L_lib_3038_aux

theorem PEqualNP.Outside.L_lib_3038 :
∀ m k : ℕ, k ≤ m →
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (m*m) C ∧
    C.output < m*m + C.size ∧
    C.size ≤ 2^(32*(k+1)) * (m+1)^2 ∧
    ∀ x : Fin m → Fin m → Bool,
      (C.eval ((List.finRange m).flatMap (fun i => List.ofFn (x i))) = true ↔
        ∃ A : Finset (Fin m), A.card = m-k ∧
          ∀ i ∈ A, ∀ j ∈ A, i < j → x i j = true) := by
  exact PEqualNP.Outside.L_lib_3038_aux.construct
