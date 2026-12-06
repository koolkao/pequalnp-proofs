import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3241_aux

abbrev Arc (V : Type) := {p : V × V // p.1 ≠ p.2}

theorem edgeCount (n : ℕ) : Fintype.card (Arc (Fin n)) = n*n-n := by
  rw [Fintype.card_subtype_compl (fun e : Fin n × Fin n => e.1 = e.2)]
  let eqv : {e : Fin n × Fin n // e.1 = e.2} ≃ Fin n :=
    ⟨fun e => e.val.1,fun i => ⟨(i,i),rfl⟩,fun ⟨⟨_,_⟩,h⟩ => by cases h; rfl,fun _ => rfl⟩
  simp [Fintype.card_congr eqv]

theorem sample {V : Type} [DecidableEq V] (D : Finset V) (w : V → ℕ) (k : ℕ)
    (hk : k ≤ D.card) : ∃ B ⊆ D, B.card = k ∧
    k*(∑ i ∈ D, w i) ≤ D.card*(∑ i ∈ B, w i) := by
  induction D using Finset.strongInduction with
  | H D ih =>
    by_cases he : k = D.card
    · exact ⟨D, Finset.Subset.rfl, he.symm, by rw [he]⟩
    have hne : D.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a,ha,hm⟩ := Finset.exists_min_image D w hne
    have hcard := Finset.card_erase_of_mem ha
    obtain ⟨B,hB,hkB,hw⟩ := ih (D.erase a) (Finset.erase_ssubset ha) (by omega)
    have hs := Finset.sum_erase_add _ w ha
    have hl := Finset.card_nsmul_le_sum B w (w a) (fun x hx => hm x (Finset.erase_subset _ _ (hB hx)))
    rw [hkB, nsmul_eq_mul] at hl
    have hc : (D.erase a).card + 1 = D.card := by omega
    exact ⟨B,hB.trans (Finset.erase_subset _ _),hkB,by rw [← hs,← hc,Nat.mul_add,Nat.add_mul,one_mul]; exact Nat.add_le_add hw hl⟩

theorem deleteCost {n : ℕ} (R : Finset (Fin n × Fin n)) (H : Finset (Fin n)) :
    R.card ≤ (R.filter (fun e => e.1 ∉ H ∧ e.2 ∉ H)).card + 2*n*H.card := by
  classical
  let B := (H ×ˢ Finset.univ) ∪ (Finset.univ ×ˢ H)
  have hs : R ⊆ R.filter (fun e => e.1 ∉ H ∧ e.2 ∉ H) ∪ B := by
    intro e he
    by_cases h : e.1 ∈ H <;> by_cases h' : e.2 ∈ H <;> simp [B,he,h,h']
  have h1 := Finset.card_le_card hs
  have h2 := Finset.card_union_le (R.filter (fun e => e.1 ∉ H ∧ e.2 ∉ H)) B
  have h3 := Finset.card_union_le (H ×ˢ (Finset.univ : Finset (Fin n))) (Finset.univ ×ˢ H)
  change B.card ≤ _ at h3
  simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin] at h3
  nlinarith

theorem square {n k : ℕ} (hn : 128*k+3 ≤ n) (hsmall : 131 ≤ n)
    (R : Finset (Fin n × Fin n)) (hR : n*n-n ≤ 3*R.card)
    (T : Finset (Fin n)) (hT : T.card ≤ 3) :
    ∃ A B : Finset (Fin n), A.card = k ∧ B.card = k ∧
      A ⊆ Tᶜ ∧ B ⊆ Tᶜ ∧ Disjoint A B ∧
      k*k ≤ 4*(R.filter (fun e => e.1 ∈ A ∧ e.2 ∈ B)).card := by
  classical
  let U := R.filter (fun e => e.1 ∉ T ∧ e.2 ∉ T)
  have hd := deleteCost R T
  change R.card ≤ U.card + _ at hd
  have huc : Tᶜ.card ≤ n := by simp [Finset.card_compl]
  have hlarge : k ≤ Tᶜ.card := by simp [Finset.card_compl]; omega
  obtain ⟨A,hA,ha,hs⟩ := sample Tᶜ (fun a => (U.filter (fun e => e.1 = a)).card) k hlarge
  let L := U.filter (fun e => e.1 ∈ A)
  rw [Finset.sum_card_fiberwise_eq_card_filter, Finset.sum_card_fiberwise_eq_card_filter] at hs
  have hall : U.filter (fun e => e.1 ∈ Tᶜ) = U := by
    apply Finset.filter_true_of_mem
    intro e he
    exact Finset.mem_compl.mpr (Finset.mem_filter.mp he).2.1
  rw [hall] at hs
  change k*U.card ≤ Tᶜ.card*L.card at hs
  have hL := hs.trans (Nat.mul_le_mul_right L.card huc)
  let D := Tᶜ \ A
  have hcD : k ≤ D.card := by
    dsimp [D]
    rw [Finset.card_sdiff_of_subset hA,Finset.card_compl,Fintype.card_fin,ha]
    omega
  obtain ⟨B,hB,hb,hsB⟩ := sample D (fun b => (L.filter (fun e => e.2 = b)).card) k hcD
  rw [Finset.sum_card_fiberwise_eq_card_filter, Finset.sum_card_fiberwise_eq_card_filter] at hsB
  let C := L.filter (fun e => e.2 ∈ D)
  let E := R.filter (fun e => e.1 ∈ A ∧ e.2 ∈ B)
  have hdis : Disjoint A B := Finset.disjoint_left.mpr (fun x hx hy => (Finset.mem_sdiff.mp (hB hy)).2 hx)
  refine ⟨A,B,ha,hb,hA,hB.trans (Finset.sdiff_subset),hdis,?_⟩
  have hBC : L.filter (fun e => e.2 ∈ B) ⊆ E := by
    intro e he
    obtain ⟨hl,hb'⟩ := Finset.mem_filter.mp he
    obtain ⟨hu,ha'⟩ := Finset.mem_filter.mp hl
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, ha',hb'⟩
  have hdD : D.card ≤ n := (Finset.card_le_card Finset.sdiff_subset).trans huc
  have hE : k*C.card ≤ n*E.card := hsB.trans (Nat.mul_le_mul hdD (Finset.card_le_card hBC))
  have hcover : L ⊆ C ∪ A ×ˢ A := by
    intro e he
    obtain ⟨hu,ha'⟩ := Finset.mem_filter.mp he
    by_cases he' : e.2 ∈ A
    · exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨ha',he'⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he,Finset.mem_sdiff.mpr
        ⟨Finset.mem_compl.mpr (Finset.mem_filter.mp hu).2.2,he'⟩⟩)
  have hLC := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  rw [Finset.card_product,ha] at hLC
  have ht := Nat.mul_le_mul_left (2*n) hT
  have hn2 : n ≤ n*n := Nat.le_mul_self n
  have hdens : n*n + 12*n*k ≤ 4*U.card := by
    have hnk := Nat.mul_le_mul_left n hn
    have hns := Nat.mul_le_mul_left n hsmall
    have heq : n*n-n+n = n*n := Nat.sub_add_cancel hn2
    nlinarith
  change k*k ≤ 4*E.card
  have h1 := Nat.mul_le_mul_left k hdens
  have h2 := Nat.mul_le_mul_left n hLC
  have h3 : k*n*n ≤ 4*n*C.card := by nlinarith
  have h4 := Nat.mul_le_mul_left k h3
  have h5 := Nat.mul_le_mul_left n hE
  by_contra! hh
  have := Nat.mul_lt_mul_of_pos_left hh (show 0 < n*n by positivity)
  nlinarith

theorem matching {n : ℕ} (B : Finset (Fin n × Fin n)) (hB : n*n-n ≤ 3*B.card)
    (hloop : ∀ e ∈ B, e.1 ≠ e.2) (k : ℕ) (H : Finset (Fin n)) (hc : 8*(H.card+2*k)+1 ≤ n) :
    ∃ f : Fin k → Bool → Fin n, (∀ i, (f i false,f i true) ∈ B) ∧
      (∀ i b, f i b ∉ H) ∧ ∀ i j b c, f i b = f j c → i = j ∧ b = c := by
  classical
  induction k generalizing H with
  | zero => exact ⟨Fin.elim0,by intro i; exact i.elim0,by intro i; exact i.elim0,by intro i; exact i.elim0⟩
  | succ k ih =>
    have hpos : (B.filter (fun e => e.1 ∉ H ∧ e.2 ∉ H)).Nonempty := by
      apply Finset.card_pos.mp
      have hdel := deleteCost B H
      have h1 := Nat.mul_le_mul_left n hc
      have h2 := Nat.sub_add_cancel (Nat.le_mul_self n)
      by_contra! hn
      nlinarith
    obtain ⟨⟨a,b⟩,hab⟩ := hpos
    obtain ⟨hab,ha,hb⟩ := Finset.mem_filter.mp hab
    have hne := hloop (a,b) hab
    let D := insert a (insert b H)
    have hcD : D.card ≤ H.card+2 :=
      (Finset.card_insert_le ..).trans (by have := Finset.card_insert_le b H; omega)
    obtain ⟨f,hf,hout,hinj⟩ := ih D (by omega)
    let v (c : Bool) := if c then b else a
    let g : Fin (k+1) → Bool → Fin n := Fin.cases v f
    refine ⟨g,?_,?_,?_⟩
    · intro i
      exact Fin.cases hab hf i
    · intro i
      refine Fin.cases ?_ ?_ i
      · intro c
        cases c <;> assumption
      · intro j c hj
        exact hout j c (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hj))
    · have hsep (i : Fin k) (c d : Bool) : v c ≠ f i d := by
        intro h
        apply hout i d
        rw [← h]
        cases c <;> simp [D,v]
      intro i j
      induction i using Fin.cases <;> induction j using Fin.cases
      · intro c d
        cases c <;> cases d <;> simp [g,v,hne,Ne.symm hne]
      · intro c d he
        exact False.elim (hsep _ _ _ he)
      · intro c d he
        exact False.elim (hsep _ _ _ he.symm)
      · intro c d he
        obtain ⟨hi,hb⟩ := hinj _ _ _ _ he
        exact ⟨congrArg Fin.succ hi,hb⟩

abbrev Tag (L R : Type) := Fin 3 ⊕ ((L ⊕ R) ⊕ ((L ⊕ R) × Bool))

def term {L R : Type} (i : Fin 3) : Tag L R := .inl i
def mid {L R : Type} (i : L ⊕ R) : Tag L R := .inr (.inl i)
def tip {L R : Type} (i : L ⊕ R) (b : Bool) : Tag L R := .inr (.inr (i,b))

theorem sumInj {L R V : Type} {f : L → V} {g : R → V} (hf : Function.Injective f)
    (hg : Function.Injective g) (hd : ∀ i j, f i ≠ g j) : Function.Injective (Sum.elim f g) := by
  rintro (i|i) (j|j) h
  · exact congrArg Sum.inl (hf h)
  · exact (hd _ _ h).elim
  · exact (hd _ _ h.symm).elim
  · exact congrArg Sum.inr (hg h)

theorem layout {n : ℕ} (s t u : Fin n) (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u)
    (A B : Finset (Fin n)) (hA : A ⊆ ({s,t,u} : Finset _)ᶜ)
    (hB : B ⊆ ({s,t,u} : Finset _)ᶜ) (hd : Disjoint A B)
    (blue : Finset (Fin n × Fin n)) (hc : n*n-n ≤ 3*blue.card)
    (hnl : ∀ e ∈ blue, e.1 ≠ e.2) (hn : 8*(3+3*(A.card+B.card))+1 ≤ n) :
    ∃ f : Tag (↥A) (↥B) ↪ Fin n,
      f (term 0) = s ∧ f (term 1) = t ∧ f (term 2) = u ∧
      (∀ a : ↥A, f (mid (.inl a)) = a.val) ∧ (∀ b : ↥B, f (mid (.inr b)) = b.val) ∧
      ∀ i, (f (tip i false), f (tip i true)) ∈ blue := by
  classical
  let T : Finset (Fin n) := {s,t,u}
  let H := T ∪ (A ∪ B)
  have hT : T.card ≤ 3 := by simp [T,hst,hsu,htu]
  have hH : H.card ≤ 3+(A.card+B.card) :=
    (Finset.card_union_le ..).trans (Nat.add_le_add hT (Finset.card_union_le ..))
  let e := Fintype.equivFin (↥A ⊕ ↥B)
  have he : Fintype.card (↥A ⊕ ↥B) = A.card+B.card := by simp
  obtain ⟨g,hg,hout,hgI⟩ := matching blue hc hnl (Fintype.card (↥A ⊕ ↥B)) H (by rw [he]; omega)
  let l : Fin 3 → Fin n := ![s,t,u]
  let m : ↥A ⊕ ↥B → Fin n := Sum.elim Subtype.val Subtype.val
  let v (p : (↥A ⊕ ↥B) × Bool) := g (e p.1) p.2
  have hl (i : Fin 3) : l i ∈ T := by fin_cases i <;> simp [l,T]
  have hlI : Function.Injective l := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [l, Ne.symm hst, Ne.symm hsu, Ne.symm htu]
  have hmI : Function.Injective m := sumInj Subtype.val_injective Subtype.val_injective
    (fun a b heq => Finset.disjoint_left.mp hd a.property (heq ▸ b.property))
  have hvI : Function.Injective v := by
    intro i j hh
    obtain ⟨h1,h2⟩ := hgI _ _ _ _ hh
    exact Prod.ext (e.injective h1) h2
  have hm (j : ↥A ⊕ ↥B) : m j ∈ A ∪ B := by
    cases j with
    | inl j => exact Finset.mem_union_left _ j.property
    | inr j => exact Finset.mem_union_right _ j.property
  have hmt (j : ↥A ⊕ ↥B) : m j ∉ T := by
    cases j with
    | inl j => exact Finset.mem_compl.mp (hA j.property)
    | inr j => exact Finset.mem_compl.mp (hB j.property)
  have hv (j : (↥A ⊕ ↥B) × Bool) : v j ∉ H := hout _ _
  let f := Sum.elim l (Sum.elim m v)
  have hI : Function.Injective f := by
    apply sumInj hlI (sumInj hmI hvI (fun i j h => hv j (h ▸ Finset.mem_union_right _ (hm i))))
    intro i j hh
    cases j with
    | inl j => change l i = m j at hh; exact hmt j (hh ▸ hl i)
    | inr j => change l i = v j at hh; exact hv j (hh ▸ Finset.mem_union_left _ (hl i))
  exact ⟨⟨f,hI⟩,rfl,rfl,rfl,fun _ => rfl,fun _ => rfl,fun i => hg (e i)⟩

abbrev Key (L R : Type) := (Fin 3 × L) ⊕ ((Fin 3 × R) ⊕ ((L × R) ⊕ Unit))
variable {L R V : Type}

abbrev leftE (k : Fin 3) (i : L) : Key L R := .inl (k,i)
abbrev rightE (k : Fin 3) (j : R) : Key L R := .inr (.inl (k,j))
abbrev jump (i : L) (j : R) : Key L R := .inr (.inr (.inl (i,j)))
abbrev direct : Key L R := .inr (.inr (.inr ()))

def ends : Key L R → Tag L R × Tag L R
  | .inl (k,i) => ![(term 0,tip (.inl i) false), (tip (.inl i) false,tip (.inl i) true),
      (tip (.inl i) true,mid (.inl i))] k
  | .inr (.inl (k,j)) => ![(mid (.inr j),tip (.inr j) false), (tip (.inr j) false,tip (.inr j) true),
      (tip (.inr j) true,term 1)] k
  | .inr (.inr (.inl (i,j))) => (mid (.inl i),mid (.inr j))
  | .inr (.inr (.inr _)) => (term 0,term 2)

def level : Tag L R → Fin 8
  | .inl i => if i = 0 then 0 else 7
  | .inr (.inl (.inl _)) => 3
  | .inr (.inl (.inr _)) => 4
  | .inr (.inr (.inl _, b)) => if b then 2 else 1
  | .inr (.inr (.inr _, b)) => if b then 6 else 5

theorem rises (e : Key L R) : level (ends e).1 < level (ends e).2 := by
  rcases e with ⟨k,i⟩ | ⟨k,j⟩ | ⟨i,j⟩ | u
  · fin_cases k <;> exact of_decide_eq_true rfl
  · fin_cases k <;> exact of_decide_eq_true rfl
  · exact of_decide_eq_true rfl
  · exact of_decide_eq_true rfl

def edge (f : Tag L R ↪ V) (e : Key L R) : Arc V :=
  ⟨(f (ends e).1, f (ends e).2), fun h => (rises e).ne (congrArg level (f.injective h))⟩

def allowed (i : L) (Q : R → Prop) (D : L → R → Prop) : Key L R → Prop
  | .inl (k,j) => k = 1 → j = i
  | .inr (.inl (k,j)) => k = 1 → Q j
  | .inr (.inr (.inl (j,b))) => D j b
  | .inr (.inr (.inr _)) => True

def seen (i : L) (Q : R → Prop) (D : L → R → Prop) : Tag L R → Prop
  | .inl k => k = 1 → ∃ j, D i j ∧ Q j
  | .inr (.inl (.inl j)) => j = i
  | .inr (.inl (.inr j)) => D i j
  | .inr (.inr (.inl j, b)) => b = true → j = i
  | .inr (.inr (.inr j, b)) => D i j ∧ (b = true → Q j)

theorem stepSeen {i : L} {Q : R → Prop} {D : L → R → Prop} (e : Key L R) :
    allowed i Q D e → seen i Q D (ends e).1 → seen i Q D (ends e).2 := by
  rcases e with ⟨k,j⟩ | ⟨k,j⟩ | ⟨j,b⟩ | u
  · fin_cases k <;> simp [allowed,seen,ends,term,tip,mid]
  · fin_cases k <;> simp [allowed,seen,ends,term,tip,mid] <;> aesop
  · simp [allowed,seen,ends,mid]
    rintro h rfl
    exact h
  · simp [seen,ends,term]

def arc (H : Finset (Arc V)) (a b : V) := ∃ e ∈ H, e.val = (a,b)

noncomputable def layer (f : Tag L R ↪ V) (a : V) : Fin 8 :=
  level (Function.invFun f a)

theorem inc [DecidableEq V] (f : Tag L R ↪ V) (H : Finset (Key L R)) :
    ∀ a b, arc (H.image (edge f)) a b → layer f a < layer f b := by
  rintro a b ⟨_,he,hab⟩
  obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp he
  cases hab
  simpa [layer,edge,Function.leftInverse_invFun f.injective _] using rises e

theorem necessary [DecidableEq V] (f : Tag L R ↪ V) (H : Finset (Key L R))
    {i : L} {Q : R → Prop} {D : L → R → Prop} (h : ∀ e ∈ H, allowed i Q D e)
    (hr : Relation.ReflTransGen (arc (H.image (edge f))) (f (term 0)) (f (term 1))) :
    ∃ j, D i j ∧ Q j := by
  let v := Function.invFun f
  have hv (j : Tag L R) : v (f j) = j := Function.leftInverse_invFun f.injective j
  have step {a b} (he : arc (H.image (edge f)) a b) :
      seen i Q D (v a) → seen i Q D (v b) := by
    obtain ⟨e,he,hab⟩ := he
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp he
    cases hab
    simpa only [edge,hv] using stepSeen k (h k hk)
  have run {b} (hh : Relation.ReflTransGen (arc (H.image (edge f))) (f (term 0)) b) :
      seen i Q D (v b) := by
    induction hh with
    | refl => rw [hv]; simp [term, seen]
    | tail _ he ih => exact step he ih
  have result := run hr
  rw [hv] at result
  exact result rfl

theorem hasStep [DecidableEq V] (f : Tag L R ↪ V) {H : Finset (Key L R)}
    (e : Key L R) (he : e ∈ H) : arc (H.image (edge f)) (f (ends e).1) (f (ends e).2) :=
  ⟨edge f e, Finset.mem_image_of_mem _ he, rfl⟩

theorem pathU [DecidableEq V] (f : Tag L R ↪ V) {H : Finset (Key L R)} (he : direct ∈ H) :
    Relation.ReflTransGen (arc (H.image (edge f))) (f (term 0)) (f (term 2)) :=
  .single (hasStep f direct he)

theorem enough [DecidableEq V] (f : Tag L R ↪ V) {H : Finset (Key L R)} (i : L) (j : R)
    (hl : ∀ k, leftE k i ∈ H) (hm : jump i j ∈ H) (hr : ∀ k, rightE k j ∈ H) :
    Relation.ReflTransGen (arc (H.image (edge f))) (f (term 0)) (f (term 1)) := by
  have h0 := hasStep f _ (hl 0)
  have h1 := hasStep f _ (hl 1)
  have h2 := hasStep f _ (hl 2)
  have h3 := hasStep f _ hm
  have h4 := hasStep f _ (hr 0)
  have h5 := hasStep f _ (hr 1)
  have h6 := hasStep f _ (hr 2)
  exact ((((((Relation.ReflTransGen.single h0).tail h1).tail h2).tail h3).tail h4).tail h5).tail h6

variable [DecidableEq L] [DecidableEq R] [DecidableEq V]

def wires (i : L) (j : R) : Finset (Key L R) :=
  {leftE 0 i, leftE 2 i, rightE 0 j, rightE 2 j}

def supply (i : L) (j : R) := insert (jump i j) (wires i j)
def gates (i : L) (j : R) := insert (leftE 1 i) (insert (rightE 1 j) (wires i j))

theorem wireCard (i : L) (j : R) : (wires i j).card = 4 := by simp [wires,leftE,rightE]
theorem supplyCard (i : L) (j : R) : (supply i j).card ≤ 5 := by
  exact (Finset.card_insert_le ..).trans (by rw [wireCard])
theorem gateCard (i : L) (j : R) : (gates i j).card ≤ 6 := by
  have h := Finset.card_insert_le (rightE 1 j) (wires i j)
  have hh := Finset.card_insert_le (leftE 1 i) (insert (rightE 1 j) (wires i j))
  rw [wireCard] at h
  change (gates i j).card ≤ _ at hh
  omega

set_option maxHeartbeats 1200000 in
theorem membership {q : ℕ} (f : Tag L R ↪ V) (a : Fin q → L) (b : Fin q → R)
    (unique : ∀ i j, a i = a j → b i = b j → i = j) (red : Finset (Arc V))
    (hJ : ∀ i, edge f (jump (a i) (b i)) ∈ red)
    (hL : ∀ i, edge f (leftE 1 (a i)) ∉ red)
    (hR : ∀ i, edge f (rightE 1 (b i)) ∉ red) :
    ∃ (send : Finset (Fin q) → Finset (Arc V)) (ask : Fin q → Finset (Arc V)),
      (∀ X Y, send (X ∪ Y) = send X ∪ send Y) ∧
      (∀ X, send X ⊆ red ∧ (send X).card ≤ 5*X.card+1) ∧
      (∀ i, Disjoint red (ask i) ∧ (ask i).card ≤ 7) ∧
      ∀ X i, let H := send X ∪ ask i
             H.card ≤ 5*X.card+7 ∧ (∀ x y, arc H x y → layer f x < layer f y) ∧
               Relation.ReflTransGen (arc H) (f (term 0)) (f (term 2)) ∧
               (Relation.ReflTransGen (arc H) (f (term 0)) (f (term 1)) ↔ i ∈ X) := by
  classical
  let pay (e : Key L R) := edge f e ∈ red
  let P (X : Finset (Fin q)) := X.biUnion (fun i => supply (a i) (b i))
  let S (X : Finset (Fin q)) := (insert direct (P X)).filter pay
  let T (i : Fin q) := (insert direct (gates (a i) (b i))).filter (fun e => ¬ pay e)
  have hc X : (P X).card ≤ X.card*5 :=
    Finset.card_biUnion_le_card_mul _ _ _ (fun i _ => supplyCard (a i) (b i))
  refine ⟨fun X => (S X).image (edge f),fun i => (T i).image (edge f),?_,?_,?_,?_⟩
  · intro X Y
    rw [← Finset.image_union]
    simp only [S,P,Finset.union_biUnion, Finset.insert_union_distrib,Finset.filter_union]
  · intro X
    constructor
    · rintro e he
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp he
      exact (Finset.mem_filter.mp hk).2
    · have h := (Finset.card_image_le (s := S X) (f := edge f)).trans
          ((Finset.card_filter_le ..).trans (Finset.card_insert_le direct (P X)))
      have := hc X
      change ((S X).image (edge f)).card ≤ _
      omega
  · intro i
    constructor
    · apply Finset.disjoint_left.mpr
      intro e he he'
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp he'
      exact (Finset.mem_filter.mp hk).2 he
    · exact Finset.card_image_le.trans ((Finset.card_filter_le ..).trans
        ((Finset.card_insert_le ..).trans (Nat.add_le_add_right (gateCard ..) 1)))
  · intro X i
    dsimp only
    rw [← Finset.image_union]
    let H := S X ∪ T i
    have dir : direct ∈ H := by by_cases h : pay direct <;> simp [H,S,T,h]
    have common (hi : i ∈ X) {e} (he : e ∈ wires (a i) (b i)) : e ∈ H := by
      by_cases h : pay e
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem
          (Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_insert_of_mem he⟩),h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem he)),h⟩)
    have hsub : H ⊆ insert direct (P X ∪ gates (a i) (b i)) := by
      intro e he
      rcases Finset.mem_union.mp he with he|he <;> have hh := (Finset.mem_filter.mp he).1 <;>
        rcases Finset.mem_insert.mp hh with rfl|h <;> first | exact Finset.mem_insert_self .. | exact Finset.mem_insert_of_mem (Finset.mem_union_left _ h) | exact Finset.mem_insert_of_mem (Finset.mem_union_right _ h)
    have hbound := (Finset.card_le_card hsub).trans (Finset.card_insert_le ..)
    have hu := Finset.card_union_le (P X) (gates (a i) (b i))
    have hg := gateCard (a i) (b i)
    have hx := hc X
    refine ⟨Finset.card_image_le.trans (by change H.card ≤ _; omega),inc f H,pathU f dir,?_,?_⟩
    · intro hp
      let D (l : L) (r : R) := ∃ j ∈ X, a j = l ∧ b j = r
      have hal (e : Key L R) (he : e ∈ H) : allowed (a i) (fun j => j = b i) D e := by
        rcases Finset.mem_union.mp he with hs|ht
        · rcases Finset.mem_insert.mp (Finset.mem_filter.mp hs).1 with rfl|hh
          · trivial
          obtain ⟨j,hj,he⟩ := Finset.mem_biUnion.mp hh
          simp only [supply,wires,Finset.mem_insert,Finset.mem_singleton] at he
          rcases he with rfl|rfl|rfl|rfl|rfl
          · exact ⟨j,hj,rfl,rfl⟩
          all_goals simp [allowed]
        · have hh := (Finset.mem_filter.mp ht).1
          simp only [gates,wires,Finset.mem_insert,Finset.mem_singleton] at hh
          rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [allowed]
      obtain ⟨j,⟨v,hv,ha,hb⟩,hj⟩ := necessary f H hal hp
      exact unique v i ha (hb.trans hj) ▸ hv
    · intro hi
      apply enough f (a i) (b i)
      · intro k
        fin_cases k
        · exact common hi (by simp [wires])
        · apply Finset.mem_union_right
          exact Finset.mem_filter.mpr ⟨by simp [gates],hL i⟩
        · exact common hi (by simp [wires])
      · apply Finset.mem_union_left
        exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
          ⟨i,hi,Finset.mem_insert_self ..⟩),hJ i⟩
      · intro k
        fin_cases k
        · exact common hi (by simp [wires])
        · apply Finset.mem_union_right
          exact Finset.mem_filter.mpr ⟨by simp [gates],hR i⟩
        · exact common hi (by simp [wires])

end PEqualNP.Outside.L_lib_3241_aux

theorem PEqualNP.Outside.L_lib_3241 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n : Nat) (s t u : Fin n), 131 ≤ n → s ≠ t → s ≠ u → t ≠ u →
  let V := Fin n
  let E := {p : V × V // p.1 ≠ p.2}
  let k := (n-3)/128
  ∀ red : Finset E, Fintype.card E ≤ 3*red.card →
    Fintype.card E ≤ 3*((Finset.univ : Finset E) \ red).card →
    ∃ (q : Nat) (send : Finset (Fin q) → Finset E) (ask : Fin q → Finset E)
      (layer : V → Fin 8), k^2 ≤ 6*q ∧
      (∀ X Y, send (X ∪ Y) = send X ∪ send Y) ∧
      (∀ X, send X ⊆ red ∧ (send X).card ≤ 5*X.card+1) ∧
      (∀ i, Disjoint red (ask i) ∧ (ask i).card ≤ 7) ∧
      ∀ X i, let active := send X ∪ ask i
             let edge := fun a b : V => ∃ e ∈ active, (e : E).val = (a,b)
             active.card ≤ 5*X.card+7 ∧ (∀ a b, edge a b → layer a < layer b) ∧
               Relation.ReflTransGen edge s u ∧ (Relation.ReflTransGen edge s t ↔ i ∈ X) := by
  classical
  dsimp only
  intro n s t u hn hst hsu htu red hred hblue
  let k := (n-3)/128
  let C := (Finset.univ : Finset (L_lib_3241_aux.Arc (Fin n))) \ red
  let U := red.image Subtype.val
  let W := C.image Subtype.val
  have hu : U.card = red.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hw : W.card = C.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hr : n*n-n ≤ 3*U.card := by
    rw [hu, ← L_lib_3241_aux.edgeCount]
    convert hred using 2
  have hb : n*n-n ≤ 3*W.card := by
    rw [hw, ← L_lib_3241_aux.edgeCount]
    convert hblue using 3
    congr!
  have hk : 128*k+3 ≤ n := by dsimp [k]; omega
  obtain ⟨A,B,hA,hB,hAt,hBt,hd,hcount⟩ := L_lib_3241_aux.square hk hn U hr {s,t,u}
    (by simp [hst,hsu,htu])
  obtain ⟨f,hs,ht,hU,hl,hr',hg⟩ := L_lib_3241_aux.layout s t u hst hsu htu A B hAt hBt hd W hb
    (by intro e he; obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp he; exact j.property)
    (by rw [hA,hB]; omega)
  let cells := U.filter (fun e => e.1 ∈ A ∧ e.2 ∈ B)
  let name := (cells.equivFinOfCardEq rfl).symm
  let a (i : Fin cells.card) : ↥A := ⟨(name i).val.1,(Finset.mem_filter.mp (name i).property).2.1⟩
  let b (i : Fin cells.card) : ↥B := ⟨(name i).val.2,(Finset.mem_filter.mp (name i).property).2.2⟩
  have hinj i j (h : a i = a j) (h' : b i = b j) : i = j :=
    name.injective (Subtype.ext (Prod.ext (congrArg Subtype.val h) (congrArg Subtype.val h')))
  have hj i : L_lib_3241_aux.edge f (L_lib_3241_aux.jump (a i) (b i)) ∈ red := by
    have h := (Finset.mem_filter.mp (name i).property).1
    obtain ⟨e,he,heq⟩ := Finset.mem_image.mp h
    have eqe : L_lib_3241_aux.edge f (L_lib_3241_aux.jump (a i) (b i)) = e := by
      apply Subtype.ext
      change (f (L_lib_3241_aux.mid (.inl (a i))), f (L_lib_3241_aux.mid (.inr (b i)))) = _
      rw [hl, hr', heq]
    exact eqe ▸ he
  have hgate (j : ↥A ⊕ ↥B) (e : L_lib_3241_aux.Arc (Fin n))
      (h : e.val = (f (L_lib_3241_aux.tip j false),f (L_lib_3241_aux.tip j true))) : e ∉ red := by
    obtain ⟨d,hd,he⟩ := Finset.mem_image.mp (hg j)
    have heq : d = e := Subtype.ext (he.trans h.symm)
    exact heq ▸ (Finset.mem_sdiff.mp hd).2
  obtain ⟨send,ask,hsend,hsz,hask,hactive⟩ := L_lib_3241_aux.membership f a b hinj red hj
    (fun i => hgate (.inl (a i)) _ rfl) (fun i => hgate (.inr (b i)) _ rfl)
  refine ⟨cells.card,send,ask,L_lib_3241_aux.layer f,?_,?_,hsz,hask,?_⟩
  · change k^2 ≤ 6*cells.card
    change k*k ≤ 4*cells.card at hcount
    nlinarith
  · intro X Y
    convert hsend X Y using 2 <;> congr!
  · intro X i
    have h := hactive X i
    dsimp only at h
    rw [hs,ht,hU] at h
    unfold L_lib_3241_aux.arc at h
    convert h using 3 <;> congr!
