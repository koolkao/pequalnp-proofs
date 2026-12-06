import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3225_aux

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


def decode : Tag L R × Tag L R → Option (Key L R)
  | (.inl _, .inl _) => some direct
  | (.inl _, .inr (.inr (.inl i,_))) => some (leftE 0 i)
  | (.inr (.inr (.inl i,_)), .inr (.inr (.inl _,_))) => some (leftE 1 i)
  | (.inr (.inr (.inl i,_)), .inr (.inl (.inl _))) => some (leftE 2 i)
  | (.inr (.inl (.inl i)), .inr (.inl (.inr j))) => some (jump i j)
  | (.inr (.inl (.inr j)), .inr (.inr (.inr _,_))) => some (rightE 0 j)
  | (.inr (.inr (.inr j,_)), .inr (.inr (.inr _,_))) => some (rightE 1 j)
  | (.inr (.inr (.inr j,_)), .inl _) => some (rightE 2 j)
  | _ => none

theorem edgeInj (f : Tag L R ↪ V) : Function.Injective (edge f) := by
  have hd (e : Key L R) : decode (ends e) = some e := by
    rcases e with ⟨k,i⟩|⟨k,j⟩|⟨i,j⟩|j
    · fin_cases k <;> rfl
    · fin_cases k <;> rfl
    · rfl
    · rfl
  intro e d hh
  have he : ends e = ends d := Prod.ext
    (f.injective (congrArg (fun x : Arc V => x.val.1) hh))
    (f.injective (congrArg (fun x : Arc V => x.val.2) hh))
  exact Option.some.inj ((hd e).symm.trans ((congrArg decode he).trans (hd d)))

variable [DecidableEq L] [DecidableEq R]

def fixedL [Fintype L] [Fintype R] : Finset (Key L R) :=
  insert direct (((Finset.univ.image (leftE 0)) ∪ (Finset.univ.image (leftE 2))) ∪
    ((Finset.univ.image (rightE 0)) ∪ (Finset.univ.image (rightE 2))))

theorem fixedCount [Fintype L] [Fintype R] :
    (fixedL (L := L) (R := R)).card ≤ 2*Fintype.card L + 2*Fintype.card R + 1 := by
  unfold fixedL
  apply (Finset.card_insert_le ..).trans
  apply Nat.add_le_add_right
  apply (Finset.card_union_le ..).trans
  apply Nat.add_le_add <;> apply (Finset.card_union_le ..).trans <;>
    apply (Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans <;>
    simp [two_mul]

theorem fixedSpec [Fintype L] [Fintype R] (e : Key L R) : e ∈ fixedL ↔
    e = direct ∨ (∃ i, e = leftE 0 i ∨ e = leftE 2 i) ∨ (∃ j, e = rightE 0 j ∨ e = rightE 2 j) := by
  simp only [fixedL,Finset.mem_insert,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and]
  simp_rw [eq_comm (a := e)]
  grind

omit [DecidableEq L] [DecidableEq R] in
theorem imageDisjoint [DecidableEq V] (f : Tag L R ↪ V) {S T : Finset (Key L R)}
    (hd : Disjoint S T) : Disjoint (S.image (edge f)) (T.image (edge f)) := by
  apply Finset.disjoint_left.mpr
  intro e hs ht
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨j,hj,he⟩ := Finset.mem_image.mp ht
  exact Finset.disjoint_left.mp hd hi (edgeInj f he ▸ hj)

theorem rows {n d : ℕ} (A B : Finset (Fin n)) (hA : A.card = 16*d) (hB : B.card = 16*d)
    (R : Finset (Fin n × Fin n)) (hR : (16*d)*(16*d) ≤ 4*(R.filter
      (fun e => e.1 ∈ A ∧ e.2 ∈ B)).card) (hd : 0 < d) :
    ∃ S ⊆ A, S.card = d ∧ ∀ a ∈ S, 2*d ≤ (B.filter (fun b => (a,b) ∈ R)).card := by
  classical
  let U := R.filter (fun e => e.1 ∈ A ∧ e.2 ∈ B)
  let w (a : Fin n) := (B.filter (fun b => (a,b) ∈ R)).card
  have hf (a) : (U.filter (fun e => e.1 = a)).card ≤ w a := by
    apply Finset.card_le_card_of_injOn Prod.snd
    · rintro ⟨i,j⟩ h
      obtain ⟨hu,rfl⟩ := Finset.mem_filter.mp h
      obtain ⟨hr,_,hb⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨hb,hr⟩
    · rintro ⟨i,j⟩ hx ⟨i',j'⟩ hy he
      exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) he
  have htot : U.card ≤ ∑ a ∈ A, w a := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := A)
      (fun _ he => (Finset.mem_filter.mp he).2.1)]
    exact Finset.sum_le_sum (fun a _ => hf a)
  let G := A.filter (fun a => 2*d ≤ w a)
  have hn : d ≤ G.card := by
    by_contra! hh
    have hsum := Finset.sum_sdiff (f := w) (Finset.filter_subset (fun a => 2*d ≤ w a) A)
    change (∑ a ∈ A \ G, w a) + (∑ a ∈ G, w a) = _ at hsum
    have h1 := Finset.sum_le_card_nsmul G w B.card (fun _ _ => Finset.card_filter_le ..)
    have h2 := Finset.sum_le_card_nsmul (A \ G) w (2*d) (by
      intro a ha
      have ⟨ha,hg⟩ := Finset.mem_sdiff.mp ha
      by_contra! hh
      exact hg (Finset.mem_filter.mpr ⟨ha,hh.le⟩))
    have hg := Nat.mul_le_mul_right B.card hh.le
    have hsmall := Nat.mul_le_mul_right (2*d) (Finset.card_le_card (Finset.sdiff_subset (s := A) (t := G)))
    change (16*d)*(16*d) ≤ 4*U.card at hR
    simp only [nsmul_eq_mul,hB,hA] at h1 h2 hg hsmall
    nlinarith [Nat.mul_pos hd hd]
  obtain ⟨S,hS,hs⟩ := Finset.exists_subset_card_eq hn
  exact ⟨S,hS.trans (Finset.filter_subset ..),hs,fun a ha => (Finset.mem_filter.mp (hS ha)).2⟩

set_option maxHeartbeats 1500000 in
theorem storage [DecidableEq V] [Fintype L] [Fintype R] {d g c : ℕ} (fa : Fin d ≃ L)
    (code : Fin d → (Fin g × (Fin (c+1) → Bool)) ↪ R)
    (hcard : Fintype.card R = 16*d) (hpow : 2^c ≤ 2*d) (hd : 1 ≤ d)
    (f : Tag L R ↪ V) (red : Finset (Arc V))
    (hJ : ∀ i j w, edge f (jump (fa i) (code i (j,w))) ∈ red)
    (hL : ∀ i, edge f (leftE 1 (fa i)) ∉ red)
    (hR : ∀ j, edge f (rightE 1 j) ∉ red) :
    let I := Fin d × Fin g × Fin (c+1)
    ∃ (fixed : Finset (Arc V)) (data : (I → Bool) → Finset (Arc V)) (query : I → Finset (Arc V)),
      fixed.card ≤ 50*d+1 ∧
      (∀ x, data x ⊆ red ∧ Disjoint fixed (data x) ∧ (data x).card = d*g) ∧
      (∀ i, Disjoint red (query i) ∧ Disjoint fixed (query i) ∧ (query i).card = 1+2^c) ∧
      ∀ x i, let H := fixed ∪ data x ∪ query i
             H.card ≤ 54*d+d*g ∧ (∀ a b, arc H a b → layer f a < layer f b) ∧
               Relation.ReflTransGen (arc H) (f (term 0)) (f (term 2)) ∧
               (Relation.ReflTransGen (arc H) (f (term 0)) (f (term 1)) ↔ x i = true) := by
  classical
  let I := Fin d × Fin g × Fin (c+1)
  let pat (x : I → Bool) (i : Fin d) (j : Fin g) (k : Fin (c+1)) := x (i,j,k)
  let val (x : I → Bool) (p : Fin d × Fin g) := jump (fa p.1) (code p.1 (p.2,pat x p.1 p.2))
  let D (x : I → Bool) := Finset.univ.image (val x)
  let sel (i : I) (w : Fin c → Bool) := rightE (L := L) 1
    (code i.1 (i.2.1, i.2.2.insertNth true w))
  let Q (i : I) := insert (leftE 1 (fa i.1)) (Finset.univ.image (sel i))
  let F := fixedL (L := L) (R := R)
  have hdC x : (D x).card = d*g := by
    have hinj : Function.Injective (val x) := by
      rintro ⟨i,j⟩ ⟨i',j'⟩ he
      change jump _ _ = jump _ _ at he
      simp only [jump,Sum.inr.injEq,Sum.inl.injEq,Prod.mk.injEq] at he
      obtain ⟨hi,hv⟩ := he
      obtain rfl := fa.injective hi
      exact Prod.ext rfl (congrArg Prod.fst ((code i).injective hv))
    simp [D,Finset.card_image_of_injective _ hinj]
  have hqC i : (Q i).card = 1+2^c := by
    have hinj : Function.Injective (sel i) := by
      intro u v h
      have hh : code i.1 (i.2.1, i.2.2.insertNth true u) =
          code i.1 (i.2.1, i.2.2.insertNth true v) := by simpa [sel,rightE] using h
      have hv := congrArg Prod.snd ((code i.1).injective hh)
      funext j
      simpa using congrFun hv (i.2.2.succAbove j)
    have hn : leftE 1 (fa i.1) ∉ Finset.univ.image (sel i) := by simp [sel,leftE,rightE]
    simp [Q,hn,Finset.card_image_of_injective _ hinj,Nat.add_comm]
  have hFC := fixedCount (L := L) (R := R)
  have hCL := Fintype.card_congr fa
  simp only [Fintype.card_fin] at hCL
  change F.card ≤ _ at hFC
  rw [← hCL,hcard] at hFC
  have fixedNo (i : L) (j : R) : jump i j ∉ F := by simp [F,fixedSpec,jump,leftE,rightE,direct]
  have fixedLG (i : L) : leftE (R := R) 1 i ∉ F := by simp [F,fixedSpec,leftE,rightE,direct]
  have fixedRG (j : R) : rightE (L := L) 1 j ∉ F := by simp [F,fixedSpec,leftE,rightE,direct]
  refine ⟨F.image (edge f),fun x => (D x).image (edge f),fun i => (Q i).image (edge f),?_,?_,?_,?_⟩
  · apply Finset.card_image_le.trans
    omega
  · intro x
    refine ⟨?_,imageDisjoint f (Finset.disjoint_left.mpr ?_),?_⟩
    · intro e he
      obtain ⟨key,hkey,rfl⟩ := Finset.mem_image.mp he
      obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp hkey
      exact hJ _ _ _
    · intro e he he'
      obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp he'
      exact fixedNo _ _ he
    · rw [Finset.card_image_of_injective _ (edgeInj f),hdC]
  · intro i
    refine ⟨Finset.disjoint_left.mpr ?_,imageDisjoint f (Finset.disjoint_left.mpr ?_),?_⟩
    · intro e he he'
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp he'
      rcases Finset.mem_insert.mp hk with rfl|hm
      · exact hL _ he
      · obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hm
        exact hR _ he
    · intro e he he'
      rcases Finset.mem_insert.mp he' with rfl|hm
      · exact fixedLG _ he
      · obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hm
        exact fixedRG _ he
    · rw [Finset.card_image_of_injective _ (edgeInj f),hqC]
  · intro x i
    dsimp only
    rw [← Finset.image_union,← Finset.image_union]
    let H := F ∪ D x ∪ Q i
    have addF {e} (he : e ∈ F) : e ∈ H := Finset.mem_union_left _ (Finset.mem_union_left _ he)
    have addD {e} (he : e ∈ D x) : e ∈ H := Finset.mem_union_left _ (Finset.mem_union_right _ he)
    have addQ {e} (he : e ∈ Q i) : e ∈ H := Finset.mem_union_right _ he
    have hCard := Finset.card_union_le (F ∪ D x) (Q i)
    have hCard' := Finset.card_union_le F (D x)
    rw [hdC] at hCard'
    rw [hqC] at hCard
    refine ⟨Finset.card_image_le.trans (by omega),inc f H,pathU f (addF ((fixedSpec _).2 (Or.inl rfl))),?_,?_⟩
    · intro hpath
      let has (l : L) (r : R) := ∃ p : Fin d × Fin g, fa p.1 = l ∧ code p.1 (p.2,pat x p.1 p.2) = r
      let check (r : R) := ∃ w : Fin c → Bool, code i.1 (i.2.1,i.2.2.insertNth true w) = r
      have hal (e : Key L R) (he : e ∈ H) : allowed (fa i.1) check has e := by
        rcases Finset.mem_union.mp he with he|he
        · rcases Finset.mem_union.mp he with he|he
          · rcases (fixedSpec e).1 he with rfl|⟨j,hj⟩|⟨j,hj⟩
            · trivial
            · rcases hj with rfl|rfl <;> simp [allowed]
            · rcases hj with rfl|rfl <;> simp [allowed]
          · obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp he
            exact ⟨p,rfl,rfl⟩
        · rcases Finset.mem_insert.mp he with rfl|he
          · exact fun _ => rfl
          · obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp he
            exact fun _ => ⟨w,rfl⟩
      obtain ⟨j,⟨⟨row,col⟩,hrow,hcode⟩,⟨w,hw⟩⟩ := necessary f H hal hpath
      have hr : row = i.1 := fa.injective hrow
      subst row
      have hp := (code i.1).injective (hcode.trans hw.symm)
      have hc : col = i.2.1 := congrArg Prod.fst hp
      subst col
      have hh := congrFun (congrArg Prod.snd hp) i.2.2
      simpa [pat] using hh
    · intro hbit
      apply enough f (fa i.1) (code i.1 (i.2.1,pat x i.1 i.2.1))
      · intro k
        fin_cases k
        · exact addF ((fixedSpec _).2 (Or.inr (Or.inl ⟨_,Or.inl rfl⟩)))
        · exact addQ (Finset.mem_insert_self ..)
        · exact addF ((fixedSpec _).2 (Or.inr (Or.inl ⟨_,Or.inr rfl⟩)))
      · exact addD (Finset.mem_image_of_mem (val x) (Finset.mem_univ (i.1,i.2.1)))
      · intro k
        fin_cases k
        · exact addF ((fixedSpec _).2 (Or.inr (Or.inr ⟨_,Or.inl rfl⟩)))
        · apply addQ
          apply Finset.mem_insert_of_mem
          apply Finset.mem_image.mpr
          refine ⟨i.2.2.removeNth (pat x i.1 i.2.1),Finset.mem_univ _,?_⟩
          have hb : pat x i.1 i.2.1 i.2.2 = true := hbit
          simp [sel, ← hb]
        · exact addF ((fixedSpec _).2 (Or.inr (Or.inr ⟨_,Or.inr rfl⟩)))

end PEqualNP.Outside.L_lib_3225_aux

theorem PEqualNP.Outside.L_lib_3225 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n d g b : Nat), 1 ≤ d → 1 ≤ g → 1 ≤ b → g*2^b ≤ 2*d → 3072*d+3 ≤ n →
  let V := Fin n
  let E := {p : V × V // p.1 ≠ p.2}
  let I := Fin d × Fin g × Fin b
  ∀ (s t u : V), s ≠ t → s ≠ u → t ≠ u →
    ∀ red : Finset E, Fintype.card E ≤ 3*red.card →
      Fintype.card E ≤ 3*((Finset.univ : Finset E) \ red).card →
      ∃ (fixed : Finset E) (data : (I → Bool) → Finset E) (query : I → Finset E)
        (layer : V → Fin 8), fixed.card ≤ 50*d+1 ∧
        (∀ x, data x ⊆ red ∧ Disjoint fixed (data x) ∧ (data x).card = d*g) ∧
        (∀ i, Disjoint red (query i) ∧ Disjoint fixed (query i) ∧
          (query i).card = 1 + 2^(b-1)) ∧
        ∀ x i, let active := fixed ∪ data x ∪ query i
               let arc := fun a c : V => ∃ e ∈ active, (e : E).val = (a,c)
               active.card ≤ 54*d+d*g ∧ (∀ a c, arc a c → layer a < layer c) ∧
                 Relation.ReflTransGen arc s u ∧ (Relation.ReflTransGen arc s t ↔ x i = true) := by
  classical
  dsimp only
  intro n d g b hd hgp hb hsize hn s t u hst hsu htu red hred hblue
  cases b with
  | zero => omega
  | succ c =>
    let C := (Finset.univ : Finset (L_lib_3225_aux.Arc (Fin n))) \ red
    let U := red.image Subtype.val
    let W := C.image Subtype.val
    have hu : U.card = red.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hw : W.card = C.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hr : n*n-n ≤ 3*U.card := by
      rw [hu, ← L_lib_3225_aux.edgeCount]
      convert hred using 2
    have hblue' : n*n-n ≤ 3*W.card := by
      rw [hw, ← L_lib_3225_aux.edgeCount]
      convert hblue using 3
      congr!
    obtain ⟨A,B,hA,hB,hAt,hBt,hdis,hcount⟩ := L_lib_3225_aux.square
      (k := 16*d) (by omega) (by omega) U hr {s,t,u} (by simp [hst,hsu,htu])
    obtain ⟨S,hSA,hS,hdeg⟩ := L_lib_3225_aux.rows A B hA hB U hcount hd
    obtain ⟨f,hs,ht,hU,hl,hr',hg⟩ := L_lib_3225_aux.layout s t u hst hsu htu S B
      (hSA.trans hAt) hBt (Finset.disjoint_of_subset_left hSA hdis) W hblue'
      (by intro e he; obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp he; exact j.property)
      (by rw [hS,hB]; omega)
    let fa := (S.equivFinOfCardEq hS).symm
    let N (i : Fin d) := B.filter (fun v => ((fa i).val,v) ∈ U)
    have emb (i : Fin d) : Nonempty ((Fin g × (Fin (c+1) → Bool)) ↪ ↥(N i)) := by
      apply Function.Embedding.nonempty_iff_card_le.mpr
      simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe]
      exact hsize.trans (hdeg _ (fa i).property)
    let sel (i : Fin d) := (emb i).some
    let code (i : Fin d) : (Fin g × (Fin (c+1) → Bool)) ↪ ↥B :=
      (sel i).trans ⟨fun v => ⟨v.val,(Finset.mem_filter.mp v.property).1⟩,
        fun _ _ h => Subtype.ext (congrArg (fun v : ↥B => v.val) h)⟩
    have hj (i : Fin d) (j : Fin g) (w : Fin (c+1) → Bool) :
        L_lib_3225_aux.edge f (L_lib_3225_aux.jump (fa i) (code i (j,w))) ∈ red := by
      have h := (Finset.mem_filter.mp (sel i (j,w)).property).2
      obtain ⟨e,he,heq⟩ := Finset.mem_image.mp h
      have eqe : L_lib_3225_aux.edge f (L_lib_3225_aux.jump (fa i) (code i (j,w))) = e := by
        apply Subtype.ext
        change (f (L_lib_3225_aux.mid (.inl (fa i))), f (L_lib_3225_aux.mid (.inr (code i (j,w))))) = _
        rw [hl, hr', heq]
        rfl
      exact eqe ▸ he
    have hgate (j : ↥S ⊕ ↥B) (e : L_lib_3225_aux.Arc (Fin n))
        (h : e.val = (f (L_lib_3225_aux.tip j false),f (L_lib_3225_aux.tip j true))) : e ∉ red := by
      obtain ⟨v,hv,he⟩ := Finset.mem_image.mp (hg j)
      have heq : v = e := Subtype.ext (he.trans h.symm)
      exact heq ▸ (Finset.mem_sdiff.mp hv).2
    have hp : 2^c ≤ 2*d := by
      have := Nat.mul_le_mul_right (2^(c+1)) hgp
      rw [one_mul] at this
      rw [pow_succ] at this
      rw [pow_succ] at hsize
      omega
    obtain ⟨fix,data,query,hfix,hdata,hq,hact⟩ := L_lib_3225_aux.storage fa code
      (by simpa using hB) hp hd f red hj (fun i => hgate (.inl (fa i)) _ rfl)
      (fun j => hgate (.inr j) _ rfl)
    refine ⟨fix,data,query,L_lib_3225_aux.layer f,hfix,hdata,?_,?_⟩
    · simpa only [Nat.add_sub_cancel] using hq
    · intro x i
      have h := hact x i
      dsimp only at h
      rw [hs,ht,hU] at h
      unfold L_lib_3225_aux.arc at h
      convert h using 3 <;> congr!
