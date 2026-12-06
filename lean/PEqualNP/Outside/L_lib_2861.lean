import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2861_aux

abbrev C := Fin 3

theorem third (a b : C) : ∃ c : C, c ≠ a ∧ c ≠ b := by revert a b; decide

theorem same (a b c d : C) (ab : a ≠ b) (ca : c ≠ a) (cb : c ≠ b) (da : d ≠ a) (db : d ≠ b) : c = d := by
  revert a b c d
  decide

theorem triple (a : C) : ∃ b c : C, a ≠ b ∧ a ≠ c ∧ b ≠ c := by revert a; decide

def hom {I : Type} (f : (I → C) → C) := ∀ x y, (∀ i, x i ≠ y i) → f x ≠ f y

theorem project (n : Nat) (f : (Fin n → C) → C) (hf : hom f) :
    ∃ i : Fin n, ∃ σ : C → C, Function.Injective σ ∧ ∀ x, f x = σ (x i) := by
  classical
  induction n with
  | zero =>
    exact False.elim (hf (fun _ => 0) (fun _ => 0) (fun i => i.elim0) rfl)
  | succ n ih =>
    let row (y : Fin n → C) (a : C) := f (Fin.cons a y)
    have edge (y z : Fin n → C) (h : ∀ i, y i ≠ z i) (a b : C) (ab : a ≠ b) : row y a ≠ row z b :=
      hf _ _ (Fin.cases ab h)
    have follow (y z : Fin n → C) (h : ∀ i, y i ≠ z i) (inj : Function.Injective (row y)) :
        row z = row y := by
      funext a
      obtain ⟨b,hb⟩ := Finite.surjective_of_injective inj (row z a)
      by_contra ne
      have ba : b ≠ a := fun hh => ne (hb.symm.trans (congrArg (row y) hh))
      exact edge y z h b a ba hb
    by_cases hgood : ∃ y, Function.Injective (row y)
    · obtain ⟨y,hy⟩ := hgood
      refine ⟨0,row y,hy,?_⟩
      intro x
      let z := Fin.tail x
      choose mid h₁ h₂ using fun i => third (y i) (z i)
      have eq₁ := follow y mid (fun i => (h₁ i).symm) hy
      have eq₂ := follow mid z h₂ (eq₁ ▸ hy)
      have ee := congrFun (eq₂.trans eq₁) (x 0)
      simpa [row,z] using ee
    · have const (y : Fin n → C) (a : C) : row y a = row y 0 := by
        have hn : ¬ Function.Injective (row y) := fun h => hgood ⟨y,h⟩
        obtain ⟨i,j,hij,ij⟩ : ∃ i j, row y i = row y j ∧ i ≠ j := by
          simpa only [Function.Injective,not_forall,exists_prop] using hn
        have all (k : C) : row y k = row y i := by
          by_contra hk
          have ki : k ≠ i := fun h => hk (h ▸ rfl)
          have kj : k ≠ j := fun h => hk (h ▸ hij.symm)
          choose z t yz yt zt using fun b => triple (y b)
          have u := same (row y i) (row y k) (row z i) (row t j) (Ne.symm hk)
            (by rw [hij]; exact (edge y z yz j i ij.symm).symm)
            (edge y z yz k i ki).symm (edge y t yt i j ij).symm (edge y t yt k j kj).symm
          exact edge z t zt i j ij u
        exact (all a).trans (all 0).symm
      have hrow : hom (fun y => row y 0) := by
        intro y z h
        change row y 0 ≠ row z 0
        rw [← const z 1]
        exact edge y z h 0 1 (by decide)
      obtain ⟨i,σ,inj,hs⟩ := ih _ hrow
      refine ⟨i.succ,σ,inj,fun x => ?_⟩
      have hh := (const (Fin.tail x) (x 0)).trans (hs (Fin.tail x))
      simpa [row,Fin.tail] using hh

theorem project_finite {I : Type} [Fintype I] (f : (I → C) → C) (hf : hom f) :
    ∃ i : I, ∃ σ : C → C, Function.Injective σ ∧ ∀ x, f x = σ (x i) := by
  classical
  let e := Fintype.equivFin I
  obtain ⟨j,σ,hi,h⟩ := project _ (fun x => f (x ∘ e)) (fun x y hn => hf _ _ (fun i => hn (e i)))
  exact ⟨e.symm j,σ,hi,fun x => by simpa [Function.comp_def] using h (x ∘ e.symm)⟩

def fits {X W : Type} [DecidableEq X] {h : Nat} (mark : (C ⊕ W) ↪ Fin h)
    (F : Finset (Finset (X ⊕ Fin h))) (col : X ⊕ Fin h → C) :=
  (∀ a : C, col (.inr (mark (.inl a))) = a) ∧ ∀ a b, {a,b} ∈ F → col a ≠ col b

theorem model {X W I : Type} [Fintype X] [Fintype W] [Fintype I] [DecidableEq X]
    (term : X → I → C) (wit : W → I → C) :
    ∃ h : Nat, ∃ mark : (C ⊕ W) ↪ Fin h, ∃ F : Finset (Finset (X ⊕ Fin h)),
    (∀ e ∈ F, e.card = 2) ∧ (∀ a b : X, {Sum.inl a,Sum.inl b} ∉ F) ∧
    (∀ a b : C, a ≠ b → {Sum.inr (mark (.inl a)),Sum.inr (mark (.inl b))} ∈ F) ∧
    (∀ i : I, ∃ col, fits mark F col ∧ (∀ x, col (.inl x) = term x i) ∧
      ∀ w, col (.inr (mark (.inr w))) = wit w i) ∧
    (∀ col, fits mark F col → ∃ i : I, (∀ x, col (.inl x) = term x i) ∧
      ∀ w, col (.inr (mark (.inr w))) = wit w i) := by
  classical
  let U := (C ⊕ W) ⊕ (I → C)
  let h := Fintype.card U
  let e : U ≃ Fin h := Fintype.equivFin U
  let mark : (C ⊕ W) ↪ Fin h := Function.Embedding.inl.trans e.toEmbedding
  let base (z : I → C) : X ⊕ Fin h := .inr (e (.inr z))
  let hidden : U → I → C := Sum.elim (Sum.elim (fun c _ => c) wit) id
  let vec : X ⊕ Fin h → I → C := Sum.elim term (hidden ∘ e.symm)
  have vb (z : I → C) : vec (base z) = z := by simp [vec,base,hidden]
  have vp (a : C) : vec (.inr (mark (.inl a))) = fun _ => a := by simp [vec,mark,hidden]
  have vw (w : W) : vec (.inr (mark (.inr w))) = wit w := by simp [vec,mark,hidden]
  let R (a b : X ⊕ Fin h) := a ≠ b ∧ (a.isRight = true ∨ b.isRight = true) ∧ ∀ i, vec a i ≠ vec b i
  have swap {a b} (hr : R a b) : R b a := ⟨hr.1.symm,hr.2.1.symm,fun i => (hr.2.2 i).symm⟩
  let F := Finset.univ.filter (fun E : Finset (X ⊕ Fin h) => ∃ a b, R a b ∧ E = {a,b})
  have pair (a b : X ⊕ Fin h) : {a,b} ∈ F ↔ R a b := by
    simp only [F,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨x,y,hr,he⟩
      have h (z) := Finset.ext_iff.mp he z
      simp only [Finset.mem_insert,Finset.mem_singleton] at h
      have ha := (h a).mp (Or.inl rfl)
      have hb := (h b).mp (Or.inr rfl)
      have hx := (h x).mpr (Or.inl rfl)
      have hy := (h y).mpr (Or.inr rfl)
      have alt : (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all
      rcases alt with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hr
      · exact swap hr
    · intro hr
      exact ⟨a,b,hr,rfl⟩
  refine ⟨h,mark,F,?_,?_,?_,?_,?_⟩
  · intro E hE
    obtain ⟨a,b,hr,rfl⟩ := (Finset.mem_filter.mp hE).2
    exact Finset.card_pair hr.1
  · intro a b hh
    simpa using ((pair _ _).mp hh).2.1
  · intro a b hab
    apply (pair _ _).mpr
    exact ⟨fun hh => hab (Sum.inl.inj (mark.injective (Sum.inr.inj hh))),Or.inl rfl,by simpa only [vp] using fun _ : I => hab⟩
  · intro i
    exact ⟨fun x => vec x i,⟨fun a => congrFun (vp a) i,fun a b hab => ((pair a b).mp hab).2.2 i⟩,
      fun _ => rfl,fun w => congrFun (vw w) i⟩
  · intro col hc
    have proper {a b} (hr : R a b) := hc.2 a b ((pair a b).mpr hr)
    have ni : Nonempty I := by
      by_contra empty
      let z : I → C := fun _ => 0
      let c := col (base z)
      have hn : base z ≠ Sum.inr (mark (.inl c)) := by simp [base,mark]
      have hh := proper (a := base z) (b := .inr (mark (.inl c))) ⟨hn,Or.inl rfl,fun i => False.elim (empty ⟨i⟩)⟩
      exact hh (hc.1 c).symm
    obtain ⟨j⟩ := ni
    have edge (x : X ⊕ Fin h) (z : I → C) (hz : ∀ i, vec x i ≠ z i) : col x ≠ col (base z) := by
      apply proper
      rw [show R x (base z) ↔ x ≠ base z ∧ (x.isRight = true ∨ (base z).isRight = true) ∧ ∀ i, vec x i ≠ vec (base z) i from Iff.rfl,vb]
      exact ⟨fun h => hz j (congrFun ((congrArg vec h).trans (vb z)) j),Or.inr rfl,hz⟩
    obtain ⟨i,σ,inj,hσ⟩ := project_finite (fun z => col (base z)) (fun x y h => edge _ y (by rwa [vb]))
    have eval (x : X ⊕ Fin h) : col x = σ (vec x i) := by
      choose y z hxy hxz hyz using fun k => triple (vec x k)
      have h₁ := edge x y hxy
      have h₂ := edge x z hxz
      rw [hσ y] at h₁
      rw [hσ z] at h₂
      exact same _ _ _ _ (inj.ne (hyz i)) h₁ h₂ (inj.ne (hxy i)) (inj.ne (hxz i))
    have fixed (a : C) : σ a = a := by
      have hh := eval (.inr (mark (.inl a)))
      rw [vp,hc.1] at hh
      exact hh.symm
    exact ⟨i,fun x => (eval (.inl x)).trans (fixed _),fun w => by rw [eval,vw,fixed]⟩

def mask {v r : Nat} (l u : Fin r → Fin v) (a : Fin v → C) :=
  Finset.univ.filter (fun i => a (l i) = a (u i))

theorem minimum {r : Nat} (P : Finset (Fin r) → Prop) (X : Finset (Fin r)) (hX : P X) :
    ∃ Y ⊆ X, P Y ∧ ∀ Z, Z ⊂ Y → ¬P Z := by
  classical
  let family := X.powerset.filter P
  have hx : X ∈ family := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by rfl),hX⟩
  obtain ⟨Y,hY,hmin⟩ := Finset.exists_min_image family Finset.card ⟨X,hx⟩
  obtain ⟨hy,hy'⟩ := Finset.mem_filter.mp hY
  refine ⟨Y,Finset.mem_powerset.mp hy,hy',?_⟩
  intro Z hz hp
  have hz' := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hz.subset.trans (Finset.mem_powerset.mp hy)),hp⟩
  exact (Nat.not_le_of_lt (Finset.card_lt_card hz)) (hmin Z hz')

theorem main :
∀ v r w : ℕ, ∀ l u : Fin r → Fin v,
  (∀ i, l i < u i) → Function.Injective (fun i => (l i, u i)) →
  ∀ H : Finset (Fin r) → Finset (Fin w) → Prop,
    (∃ h : ℕ, ∃ mark : (Fin 3 ⊕ Fin w) ↪ Fin h,
      ∃ F : Finset (Finset (Fin v ⊕ Fin h)),
        (∀ e ∈ F, e.card = 2) ∧
        (∀ i, {Sum.inl (l i), Sum.inl (u i)} ∉ F) ∧
        (∀ a b : Fin 3, a ≠ b →
          {Sum.inr (mark (Sum.inl a)), Sum.inr (mark (Sum.inl b))} ∈ F) ∧
        ∀ X : Finset (Fin r), ∀ W : Finset (Fin w),
          (∃ col : Fin v ⊕ Fin h → Fin 3,
            (∀ a : Fin 3, col (Sum.inr (mark (Sum.inl a))) = a) ∧
            (∀ a b, {a,b} ∈ F → col a ≠ col b) ∧
            (∀ i, i ∉ X → col (Sum.inl (l i)) ≠ col (Sum.inl (u i))) ∧
            (∀ j, col (Sum.inr (mark (Sum.inr j))) = (if j ∈ W then 1 else 0))) ↔ H X W) ↔
    (∀ X X' : Finset (Fin r), ∀ W : Finset (Fin w), X ⊆ X' → H X W → H X' W) ∧
    (∀ X : Finset (Fin r), ∀ W : Finset (Fin w), H X W →
      (∀ Y : Finset (Fin r), Y ⊂ X → ¬ H Y W) →
      ∃ a : Fin v → Fin 3, ∀ i, a (l i) = a (u i) ↔ i ∈ X) := by
  classical
  intro v r w l u _ _ H
  constructor
  · rintro ⟨h,mark,F,_,_,_,hh⟩
    constructor
    · intro X X' W hs hx
      obtain ⟨col,hp,he,hn,hw⟩ := (hh X W).mpr hx
      exact (hh X' W).mp ⟨col,hp,he,fun i hi => hn i (fun h => hi (hs h)),hw⟩
    · intro X W hx hmin
      obtain ⟨col,hp,he,hn,hw⟩ := (hh X W).mpr hx
      let a (z : Fin v) := col (.inl z)
      let Y := mask l u a
      have memY (i : Fin r) : i ∈ Y ↔ a (l i) = a (u i) := by simp [Y,mask]
      have hy : Y ⊆ X := by
        intro i hi
        by_contra h
        exact hn i h ((memY i).mp hi)
      have acc := (hh Y W).mp ⟨col,hp,he,fun i h e => h ((memY i).mpr e),hw⟩
      have eq : Y = X := by
        by_contra h
        exact hmin Y (Finset.ssubset_iff_subset_ne.mpr ⟨hy,h⟩) acc
      exact ⟨a,fun i => by rw [← eq]; exact (memY i).symm⟩
  · rintro ⟨mono,minimal⟩
    let I := {z : (Fin v → C) × Finset (Fin w) // H (mask l u z.1) z.2}
    let a (x : Fin v) (i : I) := i.val.1 x
    let bit (W : Finset (Fin w)) (j : Fin w) : C := if j ∈ W then 1 else 0
    let b (j : Fin w) (i : I) := bit i.val.2 j
    obtain ⟨h,mark,F,hsize,hn,hpin,gen,rec⟩ := model a b
    refine ⟨h,mark,F,hsize,fun i => hn _ _,hpin,?_⟩
    intro X W
    constructor
    · rintro ⟨col,hp,he,hx,hw⟩
      obtain ⟨i,ha,hb⟩ := rec col ⟨hp,he⟩
      have eqW : i.val.2 = W := by
        ext j
        have hj := (hb j).symm.trans (hw j)
        change (if j ∈ i.val.2 then (1 : C) else 0) = (if j ∈ W then 1 else 0) at hj
        by_cases hi : j ∈ i.val.2 <;> by_cases hjw : j ∈ W <;> simp [hi,hjw] at hj ⊢
      have hs : mask l u i.val.1 ⊆ X := by
        intro j hj
        by_contra no
        apply hx j no
        rw [ha,ha]
        exact (Finset.mem_filter.mp hj).2
      exact eqW ▸ mono _ _ _ hs i.property
    · intro hx
      obtain ⟨Y,hy,hY,hm⟩ := minimum (fun Z => H Z W) X hx
      obtain ⟨z,hz⟩ := minimal Y W hY hm
      have eq : mask l u z = Y := by ext i; simp [mask,hz]
      let i : I := ⟨(z,W),by simpa only [eq] using hY⟩
      obtain ⟨col,⟨hp,he⟩,ha,hb⟩ := gen i
      refine ⟨col,hp,he,?_,hb⟩
      intro j h eq'
      apply h
      apply hy
      apply (hz j).mp
      simpa only [ha] using eq'

end PEqualNP.Outside.L_lib_2861_aux

theorem PEqualNP.Outside.L_lib_2861 :
∀ v r w : ℕ, ∀ l u : Fin r → Fin v,
  (∀ i, l i < u i) → Function.Injective (fun i => (l i, u i)) →
  ∀ H : Finset (Fin r) → Finset (Fin w) → Prop,
    (∃ h : ℕ, ∃ mark : (Fin 3 ⊕ Fin w) ↪ Fin h,
      ∃ F : Finset (Finset (Fin v ⊕ Fin h)),
        (∀ e ∈ F, e.card = 2) ∧
        (∀ i, {Sum.inl (l i), Sum.inl (u i)} ∉ F) ∧
        (∀ a b : Fin 3, a ≠ b →
          {Sum.inr (mark (Sum.inl a)), Sum.inr (mark (Sum.inl b))} ∈ F) ∧
        ∀ X : Finset (Fin r), ∀ W : Finset (Fin w),
          (∃ col : Fin v ⊕ Fin h → Fin 3,
            (∀ a : Fin 3, col (Sum.inr (mark (Sum.inl a))) = a) ∧
            (∀ a b, {a,b} ∈ F → col a ≠ col b) ∧
            (∀ i, i ∉ X → col (Sum.inl (l i)) ≠ col (Sum.inl (u i))) ∧
            (∀ j, col (Sum.inr (mark (Sum.inr j))) = (if j ∈ W then 1 else 0))) ↔ H X W) ↔
    (∀ X X' : Finset (Fin r), ∀ W : Finset (Fin w), X ⊆ X' → H X W → H X' W) ∧
    (∀ X : Finset (Fin r), ∀ W : Finset (Fin w), H X W →
      (∀ Y : Finset (Fin r), Y ⊂ X → ¬ H Y W) →
      ∃ a : Fin v → Fin 3, ∀ i, a (l i) = a (u i) ↔ i ∈ X) := by
  exact PEqualNP.Outside.L_lib_2861_aux.main
