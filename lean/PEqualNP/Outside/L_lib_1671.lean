import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1671_aux

abbrev Row (n : Nat) := Finset (Fin n)
abbrev Perm (n : Nat) := Equiv.Perm (Fin n)

variable {n : Nat} {E : Fin n → Fin n → Prop}

def valid (E : Fin n → Fin n → Prop) (D : Row n) (π : Perm n) :=
  ∀ i, (i ∈ D → E i (π i)) ∧ (i ∉ D → π i = i)

noncomputable def imgs (E : Fin n → Fin n → Prop) (D S : Row n) : Finset (Row n) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  exact (Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
    ∀ i, (i ∈ D → E i (π i)) ∧ (i ∉ D → π i = i))).image (fun π => S.image (fun i => π i))

theorem mem_imgs {D S Y : Row n} :
    Y ∈ imgs E D S ↔ ∃ π, valid E D π ∧ S.image (fun i => π i) = Y := by
  classical
  simp [imgs,valid]
  congr!

theorem extend (diag : ∀ i, E i i) {D U : Row n} (inc : D ⊆ U) {π : Perm n}
    (p : valid E D π) : valid E U π := by
  intro i
  constructor
  · intro _
    by_cases hi : i ∈ D
    · exact (p i).1 hi
    · rw [(p i).2 hi]
      exact diag _
  · exact fun hu => (p i).2 (fun hi => hu (inc hi))

theorem stays {D : Row n} {π : Perm n} (p : valid E D π) {i} (hi : i ∈ D) : π i ∈ D := by
  by_contra hh
  exact hh ((π.injective ((p (π i)).2 hh)).symm ▸ hi)

theorem invmem {D : Row n} {π : Perm n} (p : ∀ i ∈ D, π i ∈ D) (i) :
    π i ∈ D ↔ i ∈ D := by
  classical
  have eqi : D.image (fun i => π i) = D := by
    apply Finset.eq_of_subset_of_card_le
    · simpa [Finset.image_subset_iff] using p
    · rw [Finset.card_image_of_injective _ π.injective]
  constructor
  · intro hi
    rw [← eqi] at hi
    obtain ⟨j,hj,e⟩ := Finset.mem_image.mp hi
    exact π.injective e ▸ hj
  · exact p i

theorem restrict_perm {D U : Row n} {π : Perm n} (hD : D ⊆ U) (p : valid E U π)
    (h : ∀ i ∈ D, π i ∈ D) :
    ∃ σ : Perm n, valid E D σ ∧ (∀ i ∈ D, σ i = π i) := by
  classical
  let f (i : Fin n) := if i ∈ D then π i else i
  have inj : Function.Injective f := by
    intro a b hab
    dsimp [f] at hab
    split_ifs at hab with ha hb hb
    · exact π.injective hab
    · exact (hb (hab ▸ h a ha)).elim
    · exact (ha (hab.symm ▸ h b hb)).elim
    · exact hab
  refine ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).mp inj),?_,?_⟩
  · intro i
    change (i ∈ D → E i (f i)) ∧ (i ∉ D → f i = i)
    exact ⟨fun hi => by simpa [f,hi] using (p i).1 (hD hi),fun hi => by simp [f,hi]⟩
  · intro i hi
    exact ite_eq_left hi

theorem on_side {A B : Row n} {v : Fin n} (hvA : v ∈ A) (_hvB : v ∈ B)
    (sep : ∀ i ∈ A, ∀ j ∈ B, i ≠ v → j ≠ v → ¬ E i j)
    {π : Perm n} (p : valid E (A ∪ B) π) {i} (hi : i ∈ A) (hv : i ≠ v) : π i ∈ A := by
  have hu : i ∈ A ∪ B := Finset.mem_union_left _ hi
  rcases Finset.mem_union.mp (stays p hu) with ha | hb
  · exact ha
  · by_cases heq : π i = v
    · simpa [heq] using hvA
    · exact (sep _ hi _ hb hv heq ((p i).1 hu)).elim

theorem on_all {A B : Row n} {v : Fin n} (hvA : v ∈ A) (hvB : v ∈ B)
    (sep : ∀ i ∈ A, ∀ j ∈ B, i ≠ v → j ≠ v → ¬ E i j)
    {π : Perm n} (p : valid E (A ∪ B) π) (hπ : π v ∈ A) : ∀ i ∈ A, π i ∈ A := by
  intro i hi
  by_cases hv : i = v
  · simpa [hv] using hπ
  · exact on_side hvA hvB sep p hi hv

theorem localize (diag : ∀ i, E i i) {A B : Row n} {v : Fin n} (cross : A ∩ B = {v})
    (sep : ∀ i ∈ A, ∀ j ∈ B, i ≠ v → j ≠ v → ¬ E i j ∧ ¬ E j i)
    {π : Perm n} (p : valid E (A ∪ B) π) :
    ∃ σ : Perm n, valid E A σ ∧ (∀ i ∈ A, i ≠ v → σ i = π i) ∧ (π v ∈ A → σ v = π v) := by
  classical
  have ⟨va,vb⟩ := Finset.mem_inter.mp (show v ∈ A ∩ B by simp [cross])
  have sl i hi j hj e f := (sep i hi j hj e f).1
  have sr j hj i hi f e := (sep i hi j hj e f).2
  by_cases pv : π v ∈ A
  · obtain ⟨σ,hσ,eq⟩ := restrict_perm Finset.subset_union_left p (on_all va vb sl p pv)
    exact ⟨σ,hσ,fun i hi _ => eq i hi,fun _ => eq v va⟩
  · have pb : π v ∈ B := (Finset.mem_union.mp (stays p (Finset.mem_union_left B va))).resolve_left pv
    have back := invmem (on_all vb va sr (by simpa [Finset.union_comm B A] using p) pb)
    have inv : ∀ i ∈ A.erase v, π i ∈ A.erase v := by
      intro i hi
      obtain ⟨ne,ha⟩ := Finset.mem_erase.mp hi
      refine Finset.mem_erase.mpr ⟨?_,on_side va vb sl p ha ne⟩
      intro e
      have hib := (back i).mp (e ▸ vb)
      have : i ∈ A ∩ B := Finset.mem_inter.mpr ⟨ha,hib⟩
      simp [cross,ne] at this
    obtain ⟨σ,hσ,eq⟩ := restrict_perm (Finset.Subset.trans (Finset.erase_subset _ _) Finset.subset_union_left) p inv
    exact ⟨σ,extend diag (Finset.erase_subset _ _) hσ,fun i hi ne => eq i (Finset.mem_erase.mpr ⟨ne,hi⟩),fun e => (pv e).elim⟩

theorem sub_no_v (diag : ∀ i, E i i) {A B S : Row n} {v : Fin n} (cross : A ∩ B = {v})
    (sep : ∀ i ∈ A, ∀ j ∈ B, i ≠ v → j ≠ v → ¬ E i j ∧ ¬ E j i)
    (hs : S ⊆ A) (hv : v ∉ S) : imgs E (A ∪ B) S ⊆ imgs E A S := by
  intro X hX
  obtain ⟨π,p,rfl⟩ := mem_imgs.mp hX
  obtain ⟨σ,q,e,_⟩ := localize diag cross sep p
  exact mem_imgs.mpr ⟨σ,q,Finset.image_congr (fun i hi => e i (hs hi) (fun h => hv (h ▸ hi)))⟩

theorem singleton_sum (diag : ∀ i, E i i) {A B : Row n} {v : Fin n} (cross : A ∩ B = {v})
    (sep : ∀ i ∈ A, ∀ j ∈ B, i ≠ v → j ≠ v → ¬ E i j ∧ ¬ E j i) :
    (imgs E (A ∪ B) {v}).card + 1 = (imgs E A {v}).card + (imgs E B {v}).card := by
  classical
  have ⟨va,vb⟩ := Finset.mem_inter.mp (show v ∈ A ∩ B by simp [cross])
  have sym i hi j hj e f := (sep j hj i hi f e).symm
  have e1 : imgs E (A ∪ B) {v} = imgs E A {v} ∪ imgs E B {v} := by
    ext X
    simp only [Finset.mem_union,mem_imgs,Finset.image_singleton]
    constructor
    · rintro ⟨π,p,rfl⟩
      rcases Finset.mem_union.mp (stays p (Finset.mem_union_left B va)) with ha | hb
      · obtain ⟨σ,q,_,e⟩ := localize diag cross sep p
        exact Or.inl ⟨σ,q,by rw [e ha]⟩
      · obtain ⟨σ,q,_,e⟩ := localize diag (by simpa [Finset.inter_comm B A] using cross) sym
            (π := π) (by simpa [Finset.union_comm B A] using p)
        exact Or.inr ⟨σ,q,by rw [e hb]⟩
    · rintro (⟨π,p,e⟩ | ⟨π,p,e⟩)
      · exact ⟨π,extend diag Finset.subset_union_left p,e⟩
      · exact ⟨π,extend diag Finset.subset_union_right p,e⟩
  have e2 : imgs E A {v} ∩ imgs E B {v} = {{v}} := by
    ext X
    simp only [Finset.mem_inter,mem_imgs,Finset.image_singleton,Finset.mem_singleton]
    constructor
    · rintro ⟨⟨π,p,rfl⟩,σ,q,es⟩
      have e : σ v = π v := Finset.singleton_inj.mp es
      have h : π v ∈ A ∩ B := Finset.mem_inter.mpr ⟨stays p va,e ▸ stays q vb⟩
      simpa [cross] using h
    · rintro rfl
      have ok (U : Row n) : valid E U (Equiv.refl _) := fun i => ⟨fun _ => diag i,fun _ => rfl⟩
      exact ⟨⟨_,ok _,rfl⟩,⟨_,ok _,rfl⟩⟩
  rw [e1]
  simpa only [e2,Finset.card_singleton] using Finset.card_union_add_card_inter (imgs E A {v}) (imgs E B {v})

theorem project_le (diag : ∀ i, E i i) {A U S : Row n} (inc : A ⊆ U) :
    (imgs E A (S ∩ A)).card ≤ (imgs E U S).card := by
  classical
  apply le_trans _ (Finset.card_image_le (s := imgs E U S) (f := fun X => X ∩ A))
  apply Finset.card_le_card
  intro X hx
  obtain ⟨π,p,rfl⟩ := mem_imgs.mp hx
  refine Finset.mem_image.mpr ⟨_,mem_imgs.mpr ⟨π,extend diag inc p,rfl⟩,?_⟩
  have hh := invmem (fun _ hi => stays p hi)
  ext j
  simp only [Finset.mem_inter,Finset.mem_image]
  constructor
  · rintro ⟨⟨i,hi,rfl⟩,ha⟩
    exact ⟨i,⟨hi,(hh i).mp ha⟩,rfl⟩
  · rintro ⟨i,⟨hi,ha⟩,rfl⟩
    exact ⟨⟨i,hi,rfl⟩,stays p ha⟩

theorem comp_le (D S : Row n) : (imgs E D (D \ S)).card ≤ (imgs E D S).card := by
  classical
  apply le_trans _ (Finset.card_image_le (s := imgs E D S) (f := fun X => D \ X))
  apply Finset.card_le_card
  intro X hX
  obtain ⟨π,p,rfl⟩ := mem_imgs.mp hX
  refine Finset.mem_image.mpr ⟨_,mem_imgs.mpr ⟨π,p,rfl⟩,?_⟩
  have inv : D.image (fun i => π i) = D := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.image_subset_iff.mpr fun _ hi => stays p hi
    · rw [Finset.card_image_of_injective _ π.injective]
  rw [Finset.image_sdiff _ _ π.injective,inv]

def Built (ok : Row n → Prop) (S : Row n) : Prop :=
  ∀ C : Row n → Prop, (∀ i, ok {i} → C {i}) →
    (∀ L R, Disjoint L R → ok (L ∪ R) → C L → C R → C (L ∪ R)) → C S

theorem leaf {ok : Row n → Prop} {i} (h : ok {i}) : Built ok {i} := fun _ l _ => l i h

theorem join {ok : Row n → Prop} {L R : Row n} (h : Disjoint L R) (u : ok (L ∪ R))
    (l : Built ok L) (r : Built ok R) : Built ok (L ∪ R) :=
  fun C f g => g L R h u (l C f g) (r C f g)

theorem rootok {ok : Row n → Prop} {S : Row n} (b : Built ok S) : ok S :=
  b ok (fun _ h => h) (fun _ _ _ h _ _ => h)

theorem leafok {ok : Row n → Prop} {S : Row n} (b : Built ok S) :
    ∀ i ∈ S, ok {i} := by
  apply b
  · intro j h i hi
    simpa [Finset.mem_singleton.mp hi] using h
  · intro L R _ _ l r i hi
    exact (Finset.mem_union.mp hi).elim (l i) (r i)

def Witness (ok : Row n → Prop) (D : Row n) : Prop :=
  ∃ T : Finset (Row n), D ∈ T ∧
      (∀ S ∈ T, S.Nonempty ∧ ok S) ∧
      ∀ S ∈ T, 2 ≤ S.card → ∃ L ∈ T, ∃ R ∈ T, Disjoint L R ∧ L ∪ R = S

theorem tree_iff (ok : Row n → Prop) (D : Row n) : Witness ok D ↔ Built ok D := by
  classical
  constructor
  · rintro ⟨T,hd,hn,hs⟩
    suffices H : ∀ S ∈ T, Built ok S from H _ hd
    intro S
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      intro hm
      have ⟨ne,acc⟩ := hn S hm
      by_cases hh : 2 ≤ S.card
      · obtain ⟨L,hl,R,hr,d,rfl⟩ := hs S hm hh
        have sz := Finset.card_union_of_disjoint d
        have ltL := Finset.card_pos.mpr (hn L hl).1
        have ltR := Finset.card_pos.mpr (hn R hr).1
        apply join d acc
        · exact ih L (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left,fun e => by
              have := congrArg Finset.card e; omega⟩) hl
        · exact ih R (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_right,fun e => by
              have := congrArg Finset.card e; omega⟩) hr
      · have := Finset.card_pos.mpr ne
        obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (show S.card = 1 by omega)
        exact leaf acc
  · intro b
    apply b
    · intro i h
      refine ⟨{{i}},by simp,?_,?_⟩
      · simpa using And.intro (Finset.singleton_nonempty i) h
      · simp
    · intro L R dj okU wl wr
      obtain ⟨TL,hl,al,sl⟩ := wl
      obtain ⟨TR,hr,ar,sr⟩ := wr
      let T := insert (L ∪ R) (TL ∪ TR)
      have il : TL ⊆ T := fun _ h => Finset.mem_insert_of_mem (Finset.mem_union_left _ h)
      have ir : TR ⊆ T := fun _ h => Finset.mem_insert_of_mem (Finset.mem_union_right _ h)
      refine ⟨T,Finset.mem_insert_self ..,?_,?_⟩
      · intro S hm
        rcases Finset.mem_insert.mp hm with rfl | hm
        · exact ⟨(al L hl).1.mono Finset.subset_union_left,okU⟩
        · exact (Finset.mem_union.mp hm).elim (al S) (ar S)
      · intro S hm hc
        rcases Finset.mem_insert.mp hm with rfl | hm
        · exact ⟨L,il hl,R,ir hr,dj,rfl⟩
        · rcases Finset.mem_union.mp hm with h | h
          · obtain ⟨a,ha,b,hb,e,f⟩ := sl _ h hc
            exact ⟨a,il ha,b,il hb,e,f⟩
          · obtain ⟨a,ha,b,hb,e,f⟩ := sr _ h hc
            exact ⟨a,ir ha,b,ir hb,e,f⟩

def Maybe (ok : Row n → Prop) (S : Row n) := S = ∅ ∨ Built ok S

theorem maybe_join {ok : Row n → Prop} {L R : Row n} (l : Maybe ok L) (r : Maybe ok R)
    (d : Disjoint L R) (u : ok (L ∪ R)) : Maybe ok (L ∪ R) := by
  rcases l with rfl | l
  · simpa using r
  rcases r with rfl | r
  · exact Or.inr (by simpa using l)
  · exact Or.inr (join d u l r)

def okAt (E : Fin n → Fin n → Prop) (D : Row n) (K : Nat) (S : Row n) :=
  S ⊆ D ∧ (imgs E D S).card ≤ K

theorem project_tree (diag : ∀ i, E i i) {A U : Row n} {K : Nat} (inc : A ⊆ U)
    (a : A.Nonempty) (tree : Built (okAt E U K) U) : Built (okAt E A K) A := by
  have proj := fun S (h : okAt E U K S) =>
    And.intro (Finset.inter_subset_right (s₁ := S) (s₂ := A)) ((project_le diag inc).trans h.2)
  have aux : Maybe (okAt E A K) (U ∩ A) := by
    apply tree (fun S => Maybe (okAt E A K) (S ∩ A))
    · intro i h
      by_cases hi : i ∈ A
      · have eqs : ({i} : Row n) ∩ A = {i} := Finset.inter_eq_left.mpr (by simpa)
        rw [eqs]
        exact Or.inr (leaf (by have hh := proj {i} h; rwa [eqs] at hh))
      · exact Or.inl (by ext j; simp; aesop)
    · intro L R d h l r
      rw [Finset.union_inter_distrib_right]
      apply maybe_join l r (d.mono Finset.inter_subset_left Finset.inter_subset_left)
      simpa only [okAt,Finset.union_inter_distrib_right] using proj _ h
  rw [Finset.inter_eq_right.mpr inc] at aux
  exact aux.resolve_left a.ne_empty

theorem reroot {D : Row n} {v : Fin n} {old new : Row n → Prop}
    (sub : ∀ S, old S → S ⊆ D)
    (keep : ∀ S, old S → v ∉ S → new S)
    (flip : ∀ S, old S → v ∈ S → new (D \ S))
    (hv : v ∈ D) (tree : Built old D) : Maybe new (D \ {v}) := by
  let Q (S : Row n) := old S ∧ (v ∉ S → Built new S) ∧
    (v ∈ S → Maybe new (D \ S) → Maybe new (D \ {v}))
  have descend (L R : Row n) (dj : Disjoint L R) (ql : Q L) (qr : Q R)
      (h : v ∈ L) (rest : Maybe new (D \ (L ∪ R))) : Maybe new (D \ {v}) := by
    have rv : v ∉ R := Finset.disjoint_left.mp dj h
    apply ql.2.2 h
    have e : D \ (L ∪ R) ∪ R = D \ L := by
      ext i
      simp only [Finset.mem_union,Finset.mem_sdiff]
      have a := sub R qr.1 (x := i)
      have b : i ∈ L → i ∉ R := fun hi => Finset.disjoint_left.mp dj hi
      tauto
    rw [← e]
    apply maybe_join rest (Or.inr (qr.2.1 rv))
    · apply Finset.disjoint_left.mpr
      intro i hi hr
      exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_right _ hr)
    · rw [e]
      exact flip L ql.1 h
  have q : Q D := by
    apply tree
    · intro i h
      refine ⟨h,fun hn => leaf (keep _ h hn),?_⟩
      intro hm rest
      simpa [Finset.mem_singleton.mp hm] using rest
    · intro L R dj h ql qr
      refine ⟨h,?_,?_⟩
      · intro hn
        exact join dj (keep _ h hn) (ql.2.1 (fun hl => hn (Finset.mem_union_left _ hl)))
          (qr.2.1 (fun hr => hn (Finset.mem_union_right _ hr)))
      · intro hm rest
        rcases Finset.mem_union.mp hm with hL | hR
        · exact descend L R dj ql qr hL rest
        · exact descend R L dj.symm qr ql hR (by simpa [Finset.union_comm R L] using rest)
  exact q.2.2 hv (Or.inl (by simp))

theorem peeled (diag : ∀ i, E i i) {A B : Row n} {v : Fin n} {K : Nat} (cross : A ∩ B = {v})
    (sep : ∀ i ∈ A, ∀ j ∈ B, i ≠ v → j ≠ v → ¬ E i j ∧ ¬ E j i)
    (t : Built (okAt E A K) A) : Maybe (okAt E (A ∪ B) K) (A \ {v}) := by
  have ⟨va,_⟩ := Finset.mem_inter.mp (show v ∈ A ∩ B by simp [cross])
  have lift (S : Row n) (ss : S ⊆ A) (hh : (imgs E A S).card ≤ K) (nv : v ∉ S) :
      okAt E (A ∪ B) K S :=
    ⟨ss.trans Finset.subset_union_left,(Finset.card_le_card (sub_no_v diag cross sep ss nv)).trans hh⟩
  apply reroot (old := okAt E A K) (fun _ hh => hh.1) _ _ va t
  · exact fun S h => lift S h.1 h.2
  · exact fun S h hv => lift _ Finset.sdiff_subset ((comp_le A S).trans h.2) (by simp [hv])

theorem combine (diag : ∀ i, E i i) {A B : Row n} {v : Fin n} {K : Nat} (cross : A ∩ B = {v})
    (sep : ∀ i ∈ A, ∀ j ∈ B, i ≠ v → j ≠ v → ¬ E i j ∧ ¬ E j i)
    (ta : Built (okAt E A K) A) (tb : Built (okAt E B K) B)
    (budget : (imgs E (A ∪ B) {v}).card ≤ K) : Built (okAt E (A ∪ B) K) (A ∪ B) := by
  classical
  have ⟨va,vb⟩ := Finset.mem_inter.mp (show v ∈ A ∩ B by simp [cross])
  have vu : v ∈ A ∪ B := Finset.mem_union_left B va
  have sym i hi j hj e f := (sep j hj i hi f e).symm
  let ok := okAt E (A ∪ B) K
  have pa := peeled diag cross sep ta
  have pb : Maybe ok (B \ {v}) := by
    simpa only [Finset.union_comm B A,ok] using
      peeled diag (show B ∩ A = {v} by rwa [Finset.inter_comm]) sym tb
  have vtree : Built ok {v} := leaf ⟨by simpa using vu,budget⟩
  have dis : Disjoint (A \ {v}) B := by
    apply Finset.disjoint_left.mpr
    intro i hi hb
    have hh := Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hi).1,hb⟩
    rw [cross] at hh
    exact (Finset.mem_sdiff.mp hi).2 hh
  have eb : B \ {v} ∪ {v} = B := Finset.sdiff_union_of_subset (by simpa)
  have eu : A \ {v} ∪ B = A ∪ B := by rw [Finset.sdiff_singleton_eq_erase,Finset.erase_union_of_mem vb]
  have eb' : (A ∪ B) \ (A \ {v}) = B := by
    rw [← eu]
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
    have hd : i ∈ A → i ≠ v → i ∉ B := fun hi hn hb =>
      Finset.disjoint_left.mp dis (Finset.mem_sdiff.mpr ⟨hi,by simpa using hn⟩) hb
    tauto
  have wa := (leafok ta v va).2
  have wb : ok B := by
    refine ⟨Finset.subset_union_right,?_⟩
    have hx := (comp_le (E := E) (A ∪ B) (A \ {v})).trans ((Finset.card_le_card (sub_no_v diag cross sep Finset.sdiff_subset
      (show v ∉ A \ {v} by simp))).trans ((comp_le _ _).trans wa))
    rwa [eb'] at hx
  have bt : Maybe ok B := by
    have w : ok (B \ {v} ∪ {v}) := by rwa [eb]
    have hh := maybe_join pb (Or.inr vtree) (by simp) w
    rwa [eb] at hh
  have wu : ok (A ∪ B) := by
    refine ⟨fun _ h => h,?_⟩
    have : (imgs E (A ∪ B) (A ∪ B)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro X hx Y hy
      have fixed {Z} (hz : Z ∈ imgs E (A ∪ B) (A ∪ B)) : Z = A ∪ B := by
        obtain ⟨π,p,rfl⟩ := mem_imgs.mp hz
        apply Finset.eq_of_subset_of_card_le
        · exact Finset.image_subset_iff.mpr fun _ hi => stays p hi
        · rw [Finset.card_image_of_injective _ π.injective]
      rw [fixed hx,fixed hy]
    have hn : (imgs E (A ∪ B) {v}).Nonempty :=
      ⟨_,mem_imgs.mpr ⟨Equiv.refl _,fun i => ⟨fun _ => diag i,fun _ => rfl⟩,rfl⟩⟩
    have := Finset.card_pos.mpr hn
    omega
  have wh : ok (A \ {v} ∪ B) := by rwa [eu]
  have bu := maybe_join pa bt dis wh
  rw [eu] at bu
  exact bu.resolve_left (Finset.nonempty_iff_ne_empty.mp ⟨v,vu⟩)

theorem assembled (diag : ∀ i, E i i) {A B : Row n} {v : Fin n} (cross : A ∩ B = {v})
    (sep : ∀ i ∈ A, ∀ j ∈ B, i ≠ v → j ≠ v → ¬ E i j ∧ ¬ E j i) :
    (imgs E (A ∪ B) {v}).card + 1 = (imgs E A {v}).card + (imgs E B {v}).card ∧
      ∀ K, Witness (okAt E (A ∪ B) K) (A ∪ B) ↔ Witness (okAt E A K) A ∧
        Witness (okAt E B K) B ∧ (imgs E A {v}).card + (imgs E B {v}).card ≤ K + 1 := by
    have eqs := singleton_sum diag cross sep
    refine ⟨eqs,?_⟩
    intro K
    simp only [tree_iff]
    have ⟨va,vb⟩ := Finset.mem_inter.mp (show v ∈ A ∩ B by simp [cross])
    constructor
    · intro tree
      refine ⟨project_tree diag Finset.subset_union_left ⟨v,va⟩ tree,
        project_tree diag Finset.subset_union_right ⟨v,vb⟩ tree,?_⟩
      have := (leafok tree v (Finset.mem_union_left B va)).2
      omega
    · rintro ⟨ta,tb,h⟩
      exact combine diag cross sep ta tb (by omega)

end PEqualNP.Outside.L_lib_1671_aux

set_option maxHeartbeats 600000 in
theorem PEqualNP.Outside.L_lib_1671 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n : Nat) (E : Fin n → Fin n → Prop), (∀ i, E i i) →
  let RowSet := Finset (Fin n)
  let states := fun (D S : RowSet) =>
    ((Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
      ∀ i, (i ∈ D → E i (π i)) ∧ (i ∉ D → π i = i))).image
      (fun π => S.image (fun i => π i))).card
  let fits := fun (D : RowSet) (K : Nat) =>
    ∃ T : Finset RowSet, D ∈ T ∧
      (∀ S ∈ T, S.Nonempty ∧ S ⊆ D ∧ states D S ≤ K) ∧
      ∀ S ∈ T, 2 ≤ S.card → ∃ L ∈ T, ∃ R ∈ T,
        Disjoint L R ∧ L ∪ R = S
  ∀ (A B : RowSet) (v : Fin n), A ∩ B = {v} →
    (∀ i ∈ A, ∀ j ∈ B, i ≠ v → j ≠ v → ¬ E i j ∧ ¬ E j i) →
    states (A ∪ B) {v} + 1 = states A {v} + states B {v} ∧
    ∀ K : Nat, fits (A ∪ B) K ↔
      fits A K ∧ fits B K ∧ states A {v} + states B {v} ≤ K + 1 := by
  open PEqualNP.Outside.L_lib_1671_aux in
    classical
    dsimp only
    intro n E diag A B v cross sep
    have hc : A ∩ B = {v} := by convert! cross using 1; congr!
    have result := assembled diag hc sep
    unfold Witness okAt imgs at result
    convert! result using 0; congr!
