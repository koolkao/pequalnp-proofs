import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_571
private def accepts {α : Type} (F : Finset (Finset α)) (K : Finset α) :=
  ∃ S ∈ F, S ⊆ K

private noncomputable def signals {α : Type} {r : ℕ} (Fs : Fin r → Finset (Finset α)) (K : Finset α) :
    Fin r → Bool := by
  classical
  exact fun i => decide (accepts (Fs i) K)

private theorem signalsMono {α : Type} {r : ℕ} (Fs : Fin r → Finset (Finset α))
    {A B : Finset α} (hAB : A ⊆ B) : signals Fs A ≤ signals Fs B := by
  classical
  intro j
  apply Bool.le_iff_imp.mpr
  simp only [signals,decide_eq_true_eq]
  exact fun ⟨T,hT,hTA⟩ => ⟨T,hT,hTA.trans hAB⟩

private def pool {α : Type} [DecidableEq α] {r : ℕ} (Fs : Fin r → Finset (Finset α)) :=
  Finset.univ.biUnion (fun i => (Fs i).biUnion id)

private noncomputable def truncate {α : Type} [DecidableEq α] {r : ℕ} (Fs : Fin r → Finset (Finset α))
    (gate : (Fin r → Bool) → Bool) (l : ℕ) :=
  (pool Fs).powerset.filter (fun T => T.card ≤ l ∧ gate (signals Fs T) = true)

theorem gateTruncation {α : Type} [DecidableEq α] {r l : ℕ} (Fs : Fin r → Finset (Finset α))
    (gate : (Fin r → Bool) → Bool) (hm : Monotone gate) (K : Finset α) :
    (accepts (truncate Fs gate l) K → gate (signals Fs K) = true) ∧
    (gate (signals Fs K) = true → ¬ accepts (truncate Fs gate l) K →
      l < (K ∩ pool Fs).card) := by
  classical
  constructor
  · rintro ⟨T, hT, hTK⟩
    exact Bool.le_iff_imp.mp (hm (signalsMono Fs hTK)) (Finset.mem_filter.mp hT).2.2
  · intro hg hno
    by_contra! hsmall
    apply hno
    refine ⟨K ∩ pool Fs,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
      hsmall,?_⟩,Finset.inter_subset_left⟩
    rw [← hg]
    congr 1
    funext i
    apply le_antisymm (signalsMono Fs Finset.inter_subset_left i)
    apply Bool.le_iff_imp.mpr
    simp only [signals,decide_eq_true_eq]
    rintro ⟨S,hS,hSK⟩
    refine ⟨S,hS,fun a ha => Finset.mem_inter.mpr ⟨hSK ha,?_⟩⟩
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨S,hS,ha⟩⟩

theorem poolBound {α : Type} [DecidableEq α] {r d l : ℕ} (Fs : Fin r → Finset (Finset α))
    (hd : ∀ i, (Fs i).card ≤ d) (hl : ∀ i, ∀ a ∈ Fs i, a.card ≤ l) :
    (pool Fs).card ≤ r*(d*l) := by
  classical
  have h (i : Fin r) : ((Fs i).biUnion id).card ≤ d*l := calc
    _ ≤ ∑ a ∈ Fs i, a.card := Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ Fs i, l := Finset.sum_le_sum (hl i)
    _ ≤ _ := by simpa using Nat.mul_le_mul_right l (hd i)
  calc
    _ ≤ ∑ i : Fin r, ((Fs i).biUnion id).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin r, (d*l) := Finset.sum_le_sum (fun i _ => h i)
    _ = _ := by simp

private abbrev Edge (m : ℕ) := Fin m × Fin m
private abbrev Perm (m : ℕ) := Equiv.Perm (Fin m)

private def graph {m : ℕ} (σ : Perm m) : Finset (Edge m) :=
  Finset.univ.filter fun p => σ p.1 = p.2

private def extensions {m : ℕ} (S : Finset (Edge m)) : Finset (Perm m) :=
  Finset.univ.filter fun σ => S ⊆ graph σ

theorem extensionsBound {m : ℕ} (S : Finset (Edge m)) :
    (extensions S).card ≤ (m-S.card).factorial := by
  classical
  by_cases hn : (extensions S).Nonempty
  · obtain ⟨σ,hσ⟩ := hn
    let A := S.image Prod.fst
    have row {τ : Perm m} (ht : τ ∈ extensions S) {e : Edge m} (he : e ∈ S) :
        τ e.1 = e.2 := (Finset.mem_filter.mp ((Finset.mem_filter.mp ht).2 he)).2
    have hA : A.card = S.card := Finset.card_image_of_injOn (by
      intro a ha b hb eq
      exact Prod.ext eq ((row hσ ha).symm.trans ((congrArg σ eq).trans (row hσ hb))))
    let f (τ : extensions S) : Perm m := τ.val.trans σ.symm
    have fixed (τ : extensions S) (i : Fin m) (hi : i ∈ A) : f τ i = i := by
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hi
      simp only [f,Equiv.trans_apply, row τ.property he, ← row hσ he,Equiv.symm_apply_apply]
    have preserve (τ : extensions S) (i : Fin m) : f τ i ∉ A ↔ i ∉ A := by
      constructor
      · intro h hi
        exact h (by rwa [fixed τ i hi])
      · intro hi h
        have eq := (f τ).injective (fixed τ (f τ i) h)
        exact hi (eq ▸ h)
    let φ (τ : extensions S) := (f τ).subtypePerm (p := fun i => i ∉ A) (preserve τ)
    have inj : Function.Injective φ := by
      intro τ υ eq
      apply Subtype.ext
      apply Equiv.ext
      intro i
      apply σ.symm.injective
      change f τ i = f υ i
      by_cases hi : i ∈ A
      · rw [fixed τ i hi, fixed υ i hi]
      · exact congrArg Subtype.val (DFunLike.congr_fun eq ⟨i,hi⟩)
    have hc := Fintype.card_le_of_injective φ inj
    simpa only [Fintype.card_coe,Fintype.card_perm,Fintype.card_subtype_compl,Fintype.card_fin,hA]
      using hc
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

theorem intersectionBound {m : ℕ} (P : Finset (Edge m)) (k : ℕ) :
    (Finset.univ.filter (fun σ : Perm m => k ≤ (graph σ ∩ P).card)).card ≤
      P.card.choose k * (m-k).factorial := by
  classical
  have sub : Finset.univ.filter (fun σ : Perm m => k ≤ (graph σ ∩ P).card) ⊆
      (P.powersetCard k).biUnion extensions := by
    intro σ hσ
    obtain ⟨S,hS,hc⟩ := Finset.exists_subset_card_eq (Finset.mem_filter.mp hσ).2
    exact Finset.mem_biUnion.mpr ⟨S,Finset.mem_powersetCard.mpr
      ⟨hS.trans Finset.inter_subset_right,hc⟩,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,hS.trans Finset.inter_subset_left⟩⟩
  calc
    _ ≤ _ := Finset.card_le_card sub
    _ ≤ ∑ S ∈ P.powersetCard k, (extensions S).card := Finset.card_biUnion_le
    _ ≤ ∑ _S ∈ P.powersetCard k, (m-k).factorial := Finset.sum_le_sum fun S hS => by
      simpa only [(Finset.mem_powersetCard.mp hS).2] using extensionsBound S
    _ = _ := by simp

private abbrev Vertex (m : ℕ) := Fin m ⊕ Fin m
private abbrev Color (m : ℕ) := Vertex m → Bool

private def vertices {m : ℕ} (S : Finset (Edge m)) : Finset (Vertex m) :=
  (S.image (fun e => Sum.inl e.1)) ∪ (S.image (fun e => Sum.inr e.2))

private def compatible {m : ℕ} (c : Color m) (S : Finset (Edge m)) :=
  ∀ e ∈ S, c (Sum.inl e.1) = c (Sum.inr e.2)

theorem completePetal {m : ℕ} (S : Finset (Edge m)) (C : Finset (Vertex m))
    (σ : Perm m) (hs : S ⊆ graph σ) (c : Color m)
    (hc : ∀ e ∈ S, Sum.inl e.1 ∈ C → Sum.inr e.2 ∈ C → c (Sum.inl e.1) = c (Sum.inr e.2)) :
    ∃ d : Color m, compatible d S ∧ ∀ v, v ∉ vertices S \ C → d v = c v := by
  classical
  let z (i : Fin m) := if Sum.inl i ∈ C then c (Sum.inl i) else c (Sum.inr (σ i))
  let active := vertices S \ C
  let d (v : Vertex m) := if v ∈ active then Sum.elim z (fun j => z (σ.symm j)) v else c v
  refine ⟨d,?_,fun v hv => by simp only [d,active,ite_eq_right (fun h => (hv h).elim)]⟩
  intro e he
  have hv := (Finset.mem_filter.mp (hs he)).2
  change σ e.1 = e.2 at hv
  have hvs : σ.symm e.2 = e.1 := by rw [←hv,Equiv.symm_apply_apply]
  have hleft : Sum.inl e.1 ∈ vertices S :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e,he,rfl⟩)
  have hright : Sum.inr e.2 ∈ vertices S :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e,he,rfl⟩)
  by_cases hl : Sum.inl e.1 ∈ C <;> by_cases hr : Sum.inr e.2 ∈ C <;>
    simp [d,z,active,hleft,hright,hl,hr,hvs,hv]
  exact hc e he hl hr

private theorem completionCount {V : Type} [Fintype V] [DecidableEq V]
    (A : Finset (V → Bool)) (T : Finset V) (P : (V → Bool) → Prop) [DecidablePred P]
    (repair : ∀ c ∈ A, ∃ d ∈ A, P d ∧ ∀ v, v ∉ T → d v = c v) :
    A.card ≤ (A.filter P).card * 2^T.card := by
  classical
  have hm (c : A) : ∃ d : ↥(A.filter P), ∀ v, v ∉ T → d.val v = c.val v := by
    obtain ⟨d,hd,hp,hh⟩ := repair c.val c.property
    exact ⟨⟨d,Finset.mem_filter.mpr ⟨hd,hp⟩⟩,hh⟩
  let f (c : A) : ↥(A.filter P) × (T → Bool) := ((hm c).choose, fun v => c.val v)
  have hf : Function.Injective f := by
    intro c d eq
    apply Subtype.ext
    funext v
    by_cases hv : v ∈ T
    · exact congrFun (congrArg Prod.snd eq) ⟨v,hv⟩
    · have e : (hm c).choose = (hm d).choose := congrArg Prod.fst eq
      rw [← (hm c).choose_spec v hv,e,(hm d).choose_spec v hv]
  simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool] using
    Fintype.card_le_of_injective f hf

open Classical in
theorem shrinkPetal {m : ℕ} (S : Finset (Edge m)) (l : ℕ) (hsize : S.card ≤ l) (C : Finset (Vertex m))
    (σ : Perm m) (hs : S ⊆ graph σ) (A : Finset (Color m))
    (hc : ∀ c ∈ A, ∀ e ∈ S, Sum.inl e.1 ∈ C → Sum.inr e.2 ∈ C →
      c (Sum.inl e.1) = c (Sum.inr e.2))
    (stable : ∀ c ∈ A, ∀ d : Color m, (∀ v, v ∉ vertices S \ C → d v = c v) → d ∈ A) :
    (A.filter (fun c => ¬ compatible c S)).card * 2^(2*l) ≤
      A.card * (2^(2*l)-1) := by
  classical
  have h := completionCount A (vertices S \ C) (fun c => compatible c S) (by
    intro c hca
    obtain ⟨d,hd,he⟩ := completePetal S C σ hs c (hc c hca)
    exact ⟨d,stable c hca d he,hd,he⟩)
  have hvert : (vertices S \ C).card ≤ 2*l := calc
    _ ≤ (vertices S).card := Finset.card_le_card Finset.sdiff_subset
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ S.card + S.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ ≤ _ := by omega
  have hc' := h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) hvert))
  have hp := Finset.card_filter_add_card_filter_not (s := A) (fun c => compatible c S)
  have hpos : 0 < 2^(2*l) := by positivity
  have hsplit : 2^(2*l)-1+1 = 2^(2*l) := by omega
  nlinarith only [hc',congrArg (· * 2^(2*l)) hp,congrArg (A.card * ·) hsplit]

private noncomputable def failure {m : ℕ} (K : Finset (Edge m)) (F : Finset (Finset (Edge m))) :
    Finset (Color m) := by
  classical
  exact Finset.univ.filter (fun c => compatible c K ∧ ∀ S ∈ F, ¬ compatible c S)

private theorem compatibleCongr {m : ℕ} (S : Finset (Edge m)) {c d : Color m}
    (hh : ∀ v ∈ vertices S, c v = d v) : compatible c S ↔ compatible d S := by
  have eq (e : Edge m) (he : e ∈ S) :
      (c (Sum.inl e.1) = c (Sum.inr e.2)) ↔ (d (Sum.inl e.1) = d (Sum.inr e.2)) := by
    rw [hh _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e,he,rfl⟩)),
      hh _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e,he,rfl⟩))]
  exact ⟨fun h e he => (eq e he).mp (h e he), fun h e he => (eq e he).mpr (h e he)⟩

theorem flowerError {m l : ℕ} (K : Finset (Edge m)) (C : Finset (Vertex m))
    (F : Finset (Finset (Edge m))) (hk : vertices K ⊆ C)
    (hsize : ∀ S ∈ F, S.card ≤ l) (hp : ∀ S ∈ F, ∃ σ, S ⊆ graph σ)
    (hcore : ∀ S ∈ F, ∀ e ∈ S, Sum.inl e.1 ∈ C → Sum.inr e.2 ∈ C → e ∈ K)
    (hdis : ∀ S ∈ F, ∀ T ∈ F, S ≠ T → vertices S ∩ vertices T ⊆ C) :
    (failure K F).card * (2^(2*l))^F.card ≤
      (Fintype.card (Color m)) * (2^(2*l)-1)^F.card := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using Finset.card_le_univ (failure K ∅)
  | insert S F hnot ih =>
    have hin (T) (hT : T ∈ F) := Finset.mem_insert_of_mem (b := S) hT
    have hS := Finset.mem_insert_self S F
    have h0 := ih (fun T hT => hsize T (hin T hT)) (fun T hT => hp T (hin T hT))
      (fun T hT => hcore T (hin T hT)) (fun T hT U hU => hdis T (hin T hT) U (hin U hU))
    obtain ⟨σ,hσ⟩ := hp S hS
    have h1 := shrinkPetal S l (hsize S hS) C σ hσ (failure K F) (by
      intro c hc e he hL hR
      exact (Finset.mem_filter.mp hc).2.1 e (hcore S hS e he hL hR)) (by
      intro c hc d hd
      obtain ⟨hcomp,hbad⟩ := (Finset.mem_filter.mp hc).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,(compatibleCongr K ?_).mp hcomp,?_⟩
      · intro v hv
        exact (hd v (fun H => (Finset.mem_sdiff.mp H).2 (hk hv))).symm
      · intro T hT ht
        apply hbad T hT
        apply (compatibleCongr T ?_).mp ht
        intro v hv
        apply hd
        intro hA
        obtain ⟨hvS,hvC⟩ := Finset.mem_sdiff.mp hA
        exact hvC (hdis S hS T (hin T hT) (fun e => hnot (e ▸ hT)) (Finset.mem_inter.mpr ⟨hvS,hv⟩)))
    have eq : failure K (insert S F) = (failure K F).filter (fun c => ¬ compatible c S) := by
      ext c
      simp [failure,and_left_comm,and_comm]
    rw [eq,Finset.card_insert_of_notMem hnot,pow_succ,pow_succ]
    calc
      _ = ((Finset.filter _ (failure K F)).card * 2^(2*l)) * (2^(2*l))^F.card := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h1
      _ = ((failure K F).card * (2^(2*l))^F.card) * (2^(2*l)-1) := by ring
      _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (2^(2*l)-1) h0

private def evenColor {m : ℕ} (c : Color m) : Prop :=
  (∑ i : Fin m, (c (Sum.inl i)).toNat) % 2 = (∑ j : Fin m, (c (Sum.inr j)).toNat) % 2

open Classical in
theorem negativeMass {m : ℕ} (S : Finset (Edge m)) (hs : S.card < m) :
    Fintype.card (Color m) ≤
      (Finset.univ.filter (fun c : Color m => compatible c S ∧ ¬ evenColor c)).card *
        2^(2*S.card+1) := by
  classical
  have hrow : ∃ i : Fin m, i ∉ S.image Prod.fst := by
    by_contra! no
    have hc := Finset.card_image_le (s := S) (f := Prod.fst)
    rw [Finset.eq_univ_of_forall no] at hc
    simp at hc
    omega
  obtain ⟨u,hu⟩ := hrow
  let T := insert (Sum.inl u) (vertices S)
  have ht : T.card ≤ 2*S.card+1 := calc
    _ ≤ (vertices S).card+1 := Finset.card_insert_le ..
    _ ≤ _ := by
      have h1 := Finset.card_union_le (S.image (fun e => Sum.inl (β := Fin m) e.1))
        (S.image (fun e => Sum.inr (α := Fin m) e.2))
      have h2 := Finset.card_image_le (s := S) (f := fun e => Sum.inl (β := Fin m) e.1)
      have h3 := Finset.card_image_le (s := S) (f := fun e => Sum.inr (α := Fin m) e.2)
      unfold vertices
      omega
  have h := completionCount (V := Vertex m) Finset.univ T (fun c => compatible c S ∧ ¬ evenColor c) (by
    intro c _
    let b (v : Vertex m) := if v ∈ T then false else c v
    let d (v : Vertex m) := if v = Sum.inl u then true else b v
    have hb : compatible b S := by
      intro e he
      have hl : Sum.inl e.1 ∈ T := Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e,he,rfl⟩))
      have hr : Sum.inr e.2 ∈ T := Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e,he,rfl⟩))
      simp [b,hl,hr]
    by_cases hbal : evenColor b
    · refine ⟨d,Finset.mem_univ _,⟨?_,?_⟩,?_⟩
      · intro e he
        have hne : e.1 ≠ u := fun h => hu (Finset.mem_image.mpr ⟨e,he,h⟩)
        simpa [d,hne] using hb e he
      · intro hbd
        unfold evenColor at hbal
        unfold evenColor at hbd
        have hex : (∑ i : Fin m, (d (Sum.inl i)).toNat) =
            (∑ i : Fin m, (b (Sum.inl i)).toNat) + 1 := by
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ u),
              ← Finset.sum_erase_add _ (fun i => (b (Sum.inl i)).toNat) (Finset.mem_univ u)]
          have he : ∀ i ∈ (Finset.univ.erase u), (d (Sum.inl i)).toNat = (b (Sum.inl i)).toNat :=
            fun i hi => by simp [d,(Finset.mem_erase.mp hi).1]
          rw [Finset.sum_congr rfl he]
          simp [d,b,T]
        have hr : (∑ i : Fin m, (d (Sum.inr i)).toNat) = ∑ i : Fin m, (b (Sum.inr i)).toNat := by
          simp [d]
        omega
      · intro v hv
        have hne : v ≠ Sum.inl u := fun h => hv (h ▸ Finset.mem_insert_self ..)
        simp [d,b,hne,hv]
    · refine ⟨b,Finset.mem_univ _,⟨hb,hbal⟩,?_⟩
      intro v hv
      simp [b,hv])
  rw [Finset.card_univ] at h
  exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) ht))

open Classical in
private noncomputable def gateFamily {m r : ℕ} (Fs : Fin r → Finset (Finset (Edge m)))
    (gate : (Fin r → Bool) → Bool) (l : ℕ) :=
  (truncate Fs gate l).filter (fun S => ∃ σ, S ⊆ graph σ)

open Classical in
theorem positiveError {m r d l : ℕ} (Fs : Fin r → Finset (Finset (Edge m)))
    (gate : (Fin r → Bool) → Bool) (hm : Monotone gate)
    (hd : ∀ i, (Fs i).card ≤ d) (hl : ∀ i, ∀ S ∈ Fs i, S.card ≤ l) :
    (Finset.univ.filter (fun σ : Perm m => gate (signals Fs (graph σ)) = true ∧
      ¬ accepts (gateFamily Fs gate l) (graph σ))).card ≤
      (r*(d*l))^(l+1) * (m-(l+1)).factorial := by
  classical
  calc
    _ ≤ (Finset.univ.filter (fun σ : Perm m => l+1 ≤ (graph σ ∩ pool Fs).card)).card := by
      apply Finset.card_le_card
      intro σ hσ
      obtain ⟨hg,hn⟩ := (Finset.mem_filter.mp hσ).2
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,(gateTruncation Fs gate hm (graph σ)).2 hg ?_⟩
      rintro ⟨S,hS,hsub⟩
      exact hn ⟨S,Finset.mem_filter.mpr ⟨hS,σ,hsub⟩,hsub⟩
    _ ≤ _ := intersectionBound (pool Fs) (l+1)
    _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.choose_le_pow _ _).trans
      (Nat.pow_le_pow_left (poolBound Fs hd hl) _))

theorem countTerms {m r l : ℕ} (Fs : Fin r → Finset (Finset (Edge m)))
    (gate : (Fin r → Bool) → Bool) :
    (gateFamily Fs gate l).card ≤ (l+1)*(m*m+1)^l := by
  classical
  let E : Finset (Edge m) := Finset.univ
  have sub : gateFamily Fs gate l ⊆ (Finset.range (l+1)).biUnion (fun k => E.powersetCard k) := by
    intro S hS
    have hs := (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2.1
    exact Finset.mem_biUnion.mpr ⟨S.card,Finset.mem_range.mpr (by omega),
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,rfl⟩⟩
  calc
    _ ≤ _ := Finset.card_le_card sub
    _ ≤ ∑ k ∈ Finset.range (l+1), (E.powersetCard k).card := Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ Finset.range (l+1), (m*m+1)^l := by
      apply Finset.sum_le_sum
      intro k hk
      rw [Finset.card_powersetCard]
      have he : E.card = m*m := by simp [E,Edge]
      rw [he]
      exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans
        (Nat.pow_le_pow_right (by omega) (by have := Finset.mem_range.mp hk; omega)))
    _ = _ := by simp

private def flower {α : Type} [DecidableEq α] (F : Finset (Finset α)) (p : ℕ) :=
  ∃ P ⊆ F, P.card = p ∧ ∃ C : Finset α, (∀ a ∈ P, C ⊆ a) ∧
    ∀ a ∈ P, ∀ b ∈ P, a ≠ b → a ∩ b = C

private theorem large_flower {α : Type} [DecidableEq α] (l p : ℕ) (hp : 2 ≤ p)
    (F : Finset (Finset α)) (hu : ∀ a ∈ F, a.card ≤ l)
    (ha : ∀ a ∈ F, ∀ b ∈ F, a ⊆ b → a = b)
    (h : l.factorial * (p-1)^l < F.card) : flower F p := by
  classical
  induction l generalizing F with
  | zero =>
    have hh : F ⊆ {∅} := by
      intro a hA
      simpa using Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hu _ hA))
    have := Finset.card_le_card hh
    simp at this h
    omega
  | succ l ih =>
    let pool := F.powerset.filter fun (B : Finset (Finset α)) => (↑B : Set (Finset α)).PairwiseDisjoint id
    obtain ⟨B, hB, hmax⟩ := Finset.exists_max_image pool Finset.card
      (show pool.Nonempty from ⟨∅, by simp [pool]⟩)
    obtain ⟨hBF', hd⟩ := Finset.mem_filter.mp hB
    have hBF := Finset.mem_powerset.mp hBF'
    by_cases hb : p ≤ B.card
    · obtain ⟨P, hP, hPc⟩ := Finset.exists_subset_card_eq hb
      refine ⟨P, hP.trans hBF, hPc, ∅, fun _ _ => Finset.empty_subset _, ?_⟩
      intro a hA b hB hab
      exact Finset.disjoint_iff_inter_eq_empty.mp (hd (hP hA) (hP hB) hab)
    let V := B.biUnion id
    have hv : V.card ≤ (l+1)*(p-1) := calc
      V.card ≤ ∑ a ∈ B, a.card := Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ B, (l+1) := Finset.sum_le_sum (fun a hA => hu a (hBF hA))
      _ ≤ _ := by simp [Nat.mul_comm (l+1)]; omega
    have hit (a : Finset α) (hA : a ∈ F) : ∃ x ∈ V, x ∈ a := by
      by_contra! he
      have hne : a.Nonempty := by
        by_contra! hh
        have hzero : a = ∅ := by simpa using hh
        have hs : F ⊆ {a} := fun b hbf => by
          simpa using (ha a hA b hbf (by simp [hzero])).symm
        have hc := Finset.card_le_card hs
        simp only [Finset.card_singleton] at hc
        have hp' : 0 < p - 1 := by omega
        have hpw := Nat.pow_pos hp' (n := l+1)
        have hf := Nat.factorial_pos (l+1)
        nlinarith
      have dis (b : Finset α) (hbB : b ∈ B) : Disjoint a b := by
        apply Finset.disjoint_left.mpr
        intro x hxa hxb
        exact he x (Finset.mem_biUnion.mpr ⟨b,hbB,hxb⟩) hxa
      have hn : a ∉ B := by
        intro hm
        obtain ⟨x,hx⟩ := hne
        exact Finset.disjoint_left.mp (dis a hm) hx hx
      have hin : insert a B ∈ pool := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset hA hBF), ?_⟩
        intro b hbb c hcc hbc
        rcases Finset.mem_insert.mp hbb with rfl | hmem
        · rcases Finset.mem_insert.mp hcc with rfl | hcc
          · exact (hbc rfl).elim
          · exact dis c hcc
        · rcases Finset.mem_insert.mp hcc with rfl | hcc
          · exact (dis b hmem).symm
          · exact hd hmem hcc hbc
      have := hmax _ hin
      rw [Finset.card_insert_of_notMem hn] at this
      omega
    let group := fun x : α => F.filter fun a => x ∈ a
    have cover : F ⊆ V.biUnion group := by
      intro a hA
      obtain ⟨x,hx, hxa⟩ := hit a hA
      exact Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_filter.mpr ⟨hA,hxa⟩⟩
    obtain ⟨x, _, hx⟩ : ∃ x ∈ V, l.factorial * (p-1)^l < (group x).card := by
      by_contra! hh
      have hc := calc
        F.card ≤ (V.biUnion group).card := Finset.card_le_card cover
        _ ≤ ∑ x ∈ V, (group x).card := Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ V, l.factorial * (p-1)^l := Finset.sum_le_sum hh
        _ ≤ ((l+1)*(p-1)) * (l.factorial * (p-1)^l) := by simpa using Nat.mul_le_mul_right (l.factorial * (p-1)^l) hv
      rw [Nat.factorial_succ, pow_succ] at h
      nlinarith only [h, hc]
    let G := (group x).image (fun a => a.erase x)
    have hinj : Set.InjOn (fun a : Finset α => a.erase x) ↑(group x) := by
      intro a hA b hB he
      simpa [Finset.insert_erase (Finset.mem_filter.mp hA).2,
        Finset.insert_erase (Finset.mem_filter.mp hB).2] using congrArg (insert x) he
    have liftG {a : Finset α} (hm : a ∈ G) : insert x a ∈ F ∧ x ∉ a := by
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨hbf,hxb⟩ := Finset.mem_filter.mp hb
      simp [Finset.insert_erase hxb,hbf]
    have huc (a : Finset α) (hm : a ∈ G) : a.card ≤ l := by
      obtain ⟨h1,h2⟩ := liftG hm
      have := hu _ h1
      rw [Finset.card_insert_of_notMem h2] at this
      omega
    have hac (a : Finset α) (hA : a ∈ G) (b : Finset α) (hb : b ∈ G) (hs : a ⊆ b) : a = b := by
      have he := ha _ (liftG hA).1 _ (liftG hb).1 (Finset.insert_subset_insert _ hs)
      simpa [(liftG hA).2,(liftG hb).2] using congrArg (fun s : Finset α => s.erase x) he
    obtain ⟨P,hP,hPc,C,hC,hI⟩ := ih G huc hac (by rwa [Finset.card_image_of_injOn hinj])
    refine ⟨P.image (insert x), ?_, ?_, insert x C, ?_, ?_⟩
    · intro a hm
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hm
      exact (liftG (hP hb)).1
    · rw [Finset.card_image_of_injOn, hPc]
      intro a hA b hb he
      simpa [(liftG (hP hA)).2,(liftG (hP hb)).2] using congrArg (fun s : Finset α => s.erase x) he
    · intro a hm
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hm
      exact Finset.insert_subset_insert _ (hC b hb)
    · intro a hA b hb hab
      obtain ⟨a',ha',rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨b',hb',rfl⟩ := Finset.mem_image.mp hb
      rw [← hI a' ha' b' hb' (fun he => hab (he ▸ rfl))]
      ext z
      simp
      tauto


private def termCode {m : ℕ} (S : Finset (Edge m)) :=
  (vertices S).disjSum {S}

private theorem codeInj {m : ℕ} : Function.Injective (@termCode m) := by
  intro S T h
  simpa [termCode] using congrArg Finset.toRight h

private def patterns (l : ℕ) := 2 ^ ((2*l+1)^2)

private def width (l p : ℕ) := (2*l+1).factorial * (patterns l * p)^(2*l+1)

private def valid {m : ℕ} (l : ℕ) (F : Finset (Finset (Edge m))) :=
  ∀ S ∈ F, S.card ≤ l ∧ ∃ σ, S ⊆ graph σ

private theorem extractGroup {m l p : ℕ} (hp : 2 ≤ p) (F : Finset (Finset (Edge m)))
    (hv : valid l F) (hbig : width l p < F.card) :
    ∃ P ⊆ F, P.card = p ∧ ∃ K : Finset (Edge m), (∀ S ∈ P, K ⊆ S) ∧
      (failure K P).card * (2^(2*l))^p ≤ Fintype.card (Color m) * (2^(2*l)-1)^p := by
  classical
  let B := F.image termCode
  have hu (a) (ha : a ∈ B) : a.card ≤ 2*l+1 := by
    obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp ha
    have h := Finset.card_union_le (S.image (fun e => Sum.inl (β := Fin m) e.1))
      (S.image (fun e => Sum.inr (α := Fin m) e.2))
    have h1 := Finset.card_image_le (s := S) (f := fun e => Sum.inl (β := Fin m) e.1)
    have h2 := Finset.card_image_le (s := S) (f := fun e => Sum.inr (α := Fin m) e.2)
    have := (hv S hS).1
    simp only [termCode,Finset.card_disjSum,Finset.card_singleton,vertices]
    omega
  have ha (a) (ha : a ∈ B) (b) (hb : b ∈ B) (hab : a ⊆ b) : a = b := by
    obtain ⟨S,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨T,_,rfl⟩ := Finset.mem_image.mp hb
    have hm : Sum.inr S ∈ termCode T := hab (by simp [termCode])
    simpa [termCode] using congrArg termCode (show S = T by simpa [termCode] using hm)
  let q := patterns l * p + 1
  have hq : 2 ≤ q := by
    have h : 0 < patterns l := Nat.pow_pos (by decide)
    dsimp [q]
    nlinarith
  obtain ⟨D,hDB,hDc,A,hA,hI⟩ := large_flower (2*l+1) q hq B hu ha (by
    simpa [width,q,B,Finset.card_image_of_injective _ codeInj] using hbig)
  let H := F.filter fun S => termCode S ∈ D
  have hdH : H.image termCode = D := by
    ext a
    constructor
    · rintro ha
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
      exact (Finset.mem_filter.mp hb).2
    · intro hd
      obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp (hDB hd)
      exact Finset.mem_image.mpr ⟨S, Finset.mem_filter.mpr ⟨hS,hd⟩,rfl⟩
  have hHc : H.card = q := by
    rwa [←hdH,Finset.card_image_of_injective _ codeInj] at hDc
  obtain ⟨a,haD⟩ := Finset.card_pos.mp (show 0 < D.card by omega)
  let C := A.toLeft
  have hc : C.card ≤ 2*l+1 :=
    Finset.card_toLeft_le.trans ((Finset.card_le_card (hA a haD)).trans (hu a (hDB haD)))
  let E := C.toLeft ×ˢ C.toRight
  let f := fun S : Finset (Edge m) => S ∩ E
  have hE : E.powerset.card ≤ patterns l := by
    rw [Finset.card_powerset]
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    simpa [E,pow_two] using Nat.mul_le_mul (Finset.card_toLeft_le.trans hc)
      (Finset.card_toRight_le.trans hc)
  have hex : ∃ K ∈ E.powerset, p < (H.filter fun S => f S = K).card := by
    by_contra! hall
    have hsub : H ⊆ E.powerset.biUnion (fun K => H.filter fun S => f S = K) := by
      intro S hS
      exact Finset.mem_biUnion.mpr ⟨f S, Finset.mem_powerset.mpr Finset.inter_subset_right,
        Finset.mem_filter.mpr ⟨hS,rfl⟩⟩
    have hcalc := calc
      H.card ≤ _ := Finset.card_le_card hsub
      _ ≤ ∑ K ∈ E.powerset, (H.filter fun S => f S = K).card := Finset.card_biUnion_le
      _ ≤ ∑ _K ∈ E.powerset, p := Finset.sum_le_sum hall
      _ ≤ patterns l * p := by simpa using Nat.mul_le_mul_right p hE
    simp [hHc,q] at hcalc
  obtain ⟨K,hKE,hfib⟩ := hex
  obtain ⟨P,hP,hPc⟩ := Finset.exists_subset_card_eq hfib.le
  have spec (S) (hS : S ∈ P) : S ∈ F ∧ termCode S ∈ D ∧ S ∩ E = K := by
    obtain ⟨hSH,hK⟩ := Finset.mem_filter.mp (hP hS)
    exact ⟨(Finset.mem_filter.mp hSH).1,(Finset.mem_filter.mp hSH).2,hK⟩
  refine ⟨P,fun _ h => (spec _ h).1,hPc,K,fun S hS => (spec S hS).2.2 ▸ Finset.inter_subset_left,?_⟩
  rw [←hPc]
  apply flowerError K C P
  · intro v hv
    rcases Finset.mem_union.mp hv with hl | hr
    · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hl
      exact Finset.mem_toLeft.mp (Finset.mem_product.mp (Finset.mem_powerset.mp hKE he)).1
    · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hr
      exact Finset.mem_toRight.mp (Finset.mem_product.mp (Finset.mem_powerset.mp hKE he)).2
  · exact fun S hS => (hv S (spec S hS).1).1
  · exact fun S hS => (hv S (spec S hS).1).2
  · intro S hS e he h1 h2
    rw [←(spec S hS).2.2]
    exact Finset.mem_inter.mpr ⟨he,Finset.mem_product.mpr ⟨Finset.mem_toLeft.mpr h1,Finset.mem_toRight.mpr h2⟩⟩
  · intro S hS T hT hne v hmem
    apply Finset.mem_toLeft.mpr
    rw [←hI _ (spec S hS).2.1 _ (spec T hT).2.1 (fun he => hne (codeInj he))]
    simpa [termCode] using hmem

open Classical in
private noncomputable def colors {m : ℕ} (F : Finset (Finset (Edge m))) :=
  Finset.univ.filter fun c : Color m => ∃ S ∈ F, compatible c S

private theorem compress {m l p : ℕ} (hp : 2 ≤ p) (F : Finset (Finset (Edge m))) (hv : valid l F) :
    ∃ G, G.card ≤ width l p ∧ valid l G ∧ (∀ X, accepts F X → accepts G X) ∧
      (colors G \ colors F).card * (2^(2*l))^p ≤
        F.card * (Fintype.card (Color m) * (2^(2*l)-1)^p) := by
  classical
  by_cases h : F.card ≤ width l p
  · exact ⟨F,h,hv,fun _ h => h,by simp⟩
  obtain ⟨P,hPF,hPc,K,hK,herr⟩ := extractGroup hp F hv (by omega)
  let H := insert K (F \ P)
  have hlt : H.card < F.card := by
    have hc := Finset.card_insert_le K (F \ P)
    rw [Finset.card_sdiff_of_subset hPF] at hc
    have := Finset.card_le_card hPF
    dsimp [H]
    omega
  obtain ⟨S,hS⟩ := Finset.card_pos.mp (show 0 < P.card by omega)
  have hvalid : valid l H := by
    intro T hT
    rcases Finset.mem_insert.mp hT with rfl | h
    · obtain ⟨hs,σ,hσ⟩ := hv S (hPF hS)
      exact ⟨(Finset.card_le_card (hK S hS)).trans hs,σ,(hK S hS).trans hσ⟩
    · exact hv T (Finset.mem_sdiff.mp h).1
  obtain ⟨G,hG,hvG,hacc,heG⟩ := compress hp H hvalid
  refine ⟨G,hG,hvG,?_,?_⟩
  · rintro X ⟨T,hT,hTX⟩
    apply hacc
    by_cases ht : T ∈ P
    · exact ⟨K,Finset.mem_insert_self ..,(hK T ht).trans hTX⟩
    · exact ⟨T,Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hT,ht⟩),hTX⟩
  · have hsub : colors G \ colors F ⊆ (colors G \ colors H) ∪ failure K P := by
      intro c hc
      obtain ⟨hg,hf⟩ := Finset.mem_sdiff.mp hc
      by_cases hch : c ∈ colors H
      · obtain ⟨T,hT,ht⟩ := (Finset.mem_filter.mp hch).2
        have hn (T) (hT : T ∈ F) (hh : compatible c T) : False :=
          hf (Finset.mem_filter.mpr ⟨Finset.mem_univ _,T,hT,hh⟩)
        rcases Finset.mem_insert.mp hT with rfl | hT
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht,
            fun U hu => hn U (hPF hu)⟩)
        · exact (hn T (Finset.mem_sdiff.mp hT).1 ht).elim
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hg,hch⟩)
    have hh := (Finset.card_le_card hsub).trans (Finset.card_union_le ..)
    calc
      _ ≤ _ := Nat.mul_le_mul_right ((2^(2*l))^p) hh
      _ = _ := Nat.add_mul ..
      _ ≤ _ := Nat.add_le_add heG herr
      _ ≤ _ := by simpa only [Nat.succ_mul] using
          Nat.mul_le_mul_right (Fintype.card (Color m) * (2^(2*l)-1)^p) hlt
termination_by F.card

private abbrev Family (m : ℕ) := Finset (Finset (Edge m))
private abbrev Packed (m l p : ℕ) := {F : Family m // F.card ≤ width l p ∧ valid l F}

private noncomputable def colorGraph {m : ℕ} (c : Color m) :=
  Finset.univ.filter (fun e : Edge m => c (Sum.inl e.1) = c (Sum.inr e.2))

private theorem acceptColor {m : ℕ} (F : Family m) (c : Color m) :
    accepts F (colorGraph c) ↔ c ∈ colors F := by
  classical
  simp only [colors,Finset.mem_filter,Finset.mem_univ,true_and,accepts]
  exact exists_congr fun S => and_congr_right fun _ => by
    simp [Finset.subset_iff,colorGraph,compatible]

private theorem gateValid {m r l : ℕ} (Fs : Fin r → Family m) (h : (Fin r → Bool) → Bool) :
    valid l (gateFamily Fs h l) := by
  intro S hS
  exact ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2.1,(Finset.mem_filter.mp hS).2⟩

private noncomputable def gatePack {m r l p : ℕ} (hp : 2 ≤ p) (Fs : Fin r → Packed m l p)
    (h : (Fin r → Bool) → Bool) : Packed m l p :=
  let ex := compress hp _ (gateValid (l := l) (fun j => (Fs j).val) h)
  ⟨ex.choose,ex.choose_spec.1,ex.choose_spec.2.1⟩

private def loss {m r l p : ℕ} (Fs : Fin r → Packed m l p) (h : (Fin r → Bool) → Bool)
    (G : Packed m l p) (X : Finset (Edge m)) :=
  h (signals (fun j => (Fs j).val) X) = true ∧ ¬ accepts G.val X

private def gain {m r l p : ℕ} (Fs : Fin r → Packed m l p) (h : (Fin r → Bool) → Bool)
    (G : Packed m l p) (X : Finset (Edge m)) :=
  accepts G.val X ∧ h (signals (fun j => (Fs j).val) X) ≠ true

open Classical in
private theorem gateLoss {m r l p : ℕ} (hp : 2 ≤ p) (Fs : Fin r → Packed m l p)
    (h : (Fin r → Bool) → Bool) (hm : Monotone h) :
    (Finset.univ.filter (fun σ : Perm m => loss Fs h (gatePack hp Fs h) (graph σ))).card ≤
      (r*(width l p*l))^(l+1) * (m-(l+1)).factorial := by
  classical
  apply le_trans (Finset.card_le_card ?_) (positiveError (fun j => (Fs j).val) h hm
    (fun j => (Fs j).property.1) (fun j S hS => ((Fs j).property.2 S hS).1))
  intro σ hσ
  obtain ⟨ht,hn⟩ := (Finset.mem_filter.mp hσ).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht,fun ha => hn
    ((compress hp _ (gateValid (l := l) (fun j => (Fs j).val) h)).choose_spec.2.2.1 _ ha)⟩

open Classical in
private theorem gateGain {m r l p : ℕ} (hp : 2 ≤ p) (Fs : Fin r → Packed m l p)
    (h : (Fin r → Bool) → Bool) (hm : Monotone h) :
    (Finset.univ.filter (fun c : Color m => gain Fs h (gatePack hp Fs h) (colorGraph c))).card *
      (2^(2*l))^p ≤ ((l+1)*(m*m+1)^l) * (Fintype.card (Color m) * (2^(2*l)-1)^p) := by
  classical
  let A := gateFamily (fun j => (Fs j).val) h l
  have he := (compress hp A (gateValid (fun j => (Fs j).val) h)).choose_spec.2.2.2
  apply le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card ?_))
    (he.trans (Nat.mul_le_mul_right _ (countTerms ..)))
  intro c hc
  obtain ⟨ha,hn⟩ := (Finset.mem_filter.mp hc).2
  apply Finset.mem_sdiff.mpr
  refine ⟨(acceptColor _ c).mp ha,fun hc => hn ?_⟩
  obtain ⟨S,hS,hsub⟩ := (acceptColor _ c).mpr hc
  exact (gateTruncation _ h hm _).1 ⟨S,(Finset.mem_filter.mp hS).1,hsub⟩

private theorem widthPos (l p : ℕ) (hp : 2 ≤ p) : 0 < width l p := by
  have : 0 < p := by omega
  unfold width patterns
  positivity

private def emptyPack (m l p : ℕ) : Packed m l p :=
  ⟨∅,by simp,by simp [valid]⟩

private def atomPack {m l p : ℕ} (hl : 1 ≤ l) (hp : 2 ≤ p) (e : Edge m) : Packed m l p := by
  refine ⟨{{e}},by rw [Finset.card_singleton]; exact widthPos l p hp,?_⟩
  intro S hS
  obtain rfl := Finset.mem_singleton.mp hS
  refine ⟨by simpa using hl,Equiv.swap e.1 e.2,?_⟩
  simp [graph]

private theorem polySmall (A e : ℕ) : ∃ t₀ : ℕ, ∀ t ≥ t₀, A*t^e < 2^t := by
  let k := e+1
  let D := 2^k * k.factorial
  refine ⟨2*k + D*A + 1,?_⟩
  intro t ht
  have h1 : t ≤ 2*(t+1-k) := by omega
  have h2 : t^k ≤ D * 2^t := calc
    _ ≤ (2*(t+1-k))^k := Nat.pow_le_pow_left h1 _
    _ = 2^k * (t+1-k)^k := Nat.mul_pow ..
    _ ≤ 2^k * t.descFactorial k := Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial ..)
    _ ≤ _ := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      simpa only [D,Nat.mul_assoc] using Nat.mul_le_mul_left (2^k*k.factorial) (Nat.choose_le_two_pow t k)
  have hpos : 0 < t^e := Nat.pow_pos (by omega)
  have h3 := Nat.mul_lt_mul_of_pos_right (show D*A < t by omega) hpos
  apply Nat.lt_of_mul_lt_mul_left (a := D)
  calc
    _ = D*A*t^e := by ring
    _ < t*t^e := h3
    _ = t^k := by rw [show k = e+1 from rfl,pow_succ,Nat.mul_comm]
    _ ≤ _ := h2

private theorem binLower (a n : ℕ) :
    a^(n+1)+(n+1)*a^n ≤ (a+1)^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ ≤ (a^(n+1)+(n+1)*a^n)*(a+1) := by
        simp only [pow_succ]
        ring_nf
        omega
      _ ≤ (a+1)^(n+1)*(a+1) := Nat.mul_le_mul_right _ ih
      _ = _ := (pow_succ ..).symm

private theorem decay {B : ℕ} (hb : 0 < B) (z : ℕ) :
    2^z * (B-1)^(B*z) ≤ B^(B*z) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : B ≠ 0)
  have h : 2 * a^(a+1) ≤ (a+1)^(a+1) := by
    have hh := binLower a a
    rw [pow_succ a a] at *
    calc
      _ ≤ a^a*a+(a+1)*a^a := by ring_nf; omega
      _ ≤ _ := hh
  simpa only [Nat.succ_sub_one,Nat.pow_mul,Nat.mul_pow] using Nat.pow_le_pow_left h z

private def slope (C l : ℕ) := 2*C + 4*l + (3*l+5)
private def rate (C l : ℕ) := 2^(2*l) * slope C l

private theorem gainSmall {m g C l t : ℕ} (ht : 1 ≤ t) (hm : m < 2^(t+1)) (hg : g ≤ m^C) :
    let p := rate C l * t
    g * ((l+1)*(m*m+1)^l) * (2^(2*l)-1)^p * 2^(2*l+1) < (2^(2*l))^p := by
  let z := slope C l * t
  let B := 2^(2*l)
  have hdec : 2^z * (B-1)^(rate C l*t) ≤ B^(rate C l*t) := by
    simpa only [z,rate,B,Nat.mul_assoc] using decay (B := B) (by dsimp [B]; positivity) z
  have hm' : m < 2^(2*t) := hm.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have h1 : g ≤ 2^(2*t*C) := hg.trans (by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left hm'.le C)
  have h2 : (m*m+1)^l ≤ 2^(4*t*l) := by
    rw [Nat.pow_mul]
    apply Nat.pow_le_pow_left
    rw [show 4*t = 2*t+2*t by omega,pow_add]
    exact Nat.mul_lt_mul_of_lt_of_le hm' hm'.le (by positivity)
  have h3 : l+1 ≤ 2^(l+1) := Nat.lt_two_pow_self.le
  have hz : 2*t*C + ((l+1)+4*t*l) + (2*l+1) < z := by
    have := Nat.mul_le_mul_left (3*l+5) ht
    dsimp [z,slope]
    nlinarith only [this]
  have hprod : g*((l+1)*(m*m+1)^l)*2^(2*l+1) < 2^z := calc
    _ ≤ _ := Nat.mul_le_mul_right (2^(2*l+1)) (Nat.mul_le_mul h1 (Nat.mul_le_mul h3 h2))
    _ = 2^(2*t*C + ((l+1)+4*t*l) + (2*l+1)) := by simp only [pow_add,Nat.mul_assoc]
    _ < _ := Nat.pow_lt_pow_right (by decide) hz
  dsimp only
  by_cases hB : B = 1
  · have hr : 0 < rate C l * t := by
      have hs : 0 < slope C l := by unfold slope; omega
      unfold rate
      positivity
    change _ * (B-1)^_ * _ < B^_
    simp [hB,Nat.ne_of_gt hr]
  · have hb : 0 < (B-1)^(rate C l*t) := Nat.pow_pos (by
      have : 0 < B := by dsimp [B]; positivity
      omega)
    calc
      _ = (g*((l+1)*(m*m+1)^l)*2^(2*l+1))*(B-1)^(rate C l*t) := by dsimp [B]; ring
      _ < _ := Nat.mul_lt_mul_of_pos_right hprod hb
      _ ≤ _ := hdec

private theorem scaleSmall (C N l : ℕ) : ∃ t₀ : ℕ, ∀ t ≥ t₀,
    (2*(width l (rate C l*t)*l))^((l+1)*N) < 2^t := by
  let a := 2*((2*l+1).factorial*(patterns l * rate C l)^(2*l+1)*l)
  let b := (l+1)*N
  obtain ⟨t₀,ht⟩ := polySmall (a^b) ((2*l+1)*b)
  refine ⟨t₀,fun t h => ?_⟩
  have he : 2*(width l (rate C l*t)*l) = a*t^(2*l+1) := by
    simp only [width,a,← Nat.mul_assoc (patterns l) (rate C l) t,Nat.mul_pow]
    ring
  rw [he]
  simpa only [Nat.mul_pow,← Nat.pow_mul,b] using ht t h

private theorem lossSmall {m g r C N l p : ℕ} (hm : 2*(l+1) ≤ m) (hN : 2 ≤ N)
    (hg : g ≤ m^C) (hr : r^N ≤ m^(N-1)) (hl : C*N+1 ≤ l+1)
    (ha : (2*(width l p*l))^((l+1)*N) < m) :
    g * ((r*(width l p*l))^(l+1) * (m-(l+1)).factorial) < m.factorial := by
  let k := l+1
  let a := width l p*l
  have hmpos : 0 < m := by omega
  have hscale : (g*(2*(r*a))^k)^N < (m^k)^N := calc
    _ = g^N * (r^N)^k * (2*a)^(k*N) := by simp only [Nat.mul_pow,← Nat.pow_mul]; rw [Nat.mul_comm N k]; ring
    _ ≤ (m^C)^N * (m^(N-1))^k * (2*a)^(k*N) := Nat.mul_le_mul_right _
      (Nat.mul_le_mul (Nat.pow_le_pow_left hg N) (Nat.pow_le_pow_left hr k))
    _ < (m^C)^N * (m^(N-1))^k * m := Nat.mul_lt_mul_of_pos_left ha (by positivity)
    _ = m^(C*N+(N-1)*k+1) := by simp only [pow_succ,pow_add,pow_mul]
    _ ≤ _ := by
      rw [← pow_mul]
      apply Nat.pow_le_pow_right hmpos
      have he := congrArg (· * k) (Nat.sub_add_cancel (show 1 ≤ N by omega))
      dsimp [k] at *
      nlinarith only [hl,he]
  have hlt := (Nat.pow_lt_pow_iff_left (by omega : N ≠ 0)).mp hscale
  have hpre : g*(r*a)^k < (m+1-k)^k := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2^k)
    calc
      _ = g*(2*(r*a))^k := by rw [mul_pow]; ring
      _ < _ := hlt
      _ ≤ (2*(m+1-k))^k := Nat.pow_le_pow_left (by dsimp [k]; omega) _
      _ = _ := Nat.mul_pow ..
  have hfact := Nat.mul_lt_mul_of_pos_left (hpre.trans_le (Nat.pow_sub_le_descFactorial m k))
    (Nat.factorial_pos (m-k))
  rw [Nat.factorial_mul_descFactorial (show k ≤ m by dsimp [k]; omega)] at hfact
  simpa only [k,a,Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using hfact

private theorem parameters (C N : ℕ) (hN : 2 ≤ N) : ∃ m₀ : ℕ, ∀ m g r : ℕ,
    m₀ ≤ m → r^N ≤ m^(N-1) → g ≤ m^C → ∃ l p : ℕ, 1 ≤ l ∧ 2 ≤ p ∧ l < m ∧
    g * ((r*(width l p*l))^(l+1) * (m-(l+1)).factorial) < m.factorial ∧
    g * ((l+1)*(m*m+1)^l) * (2^(2*l)-1)^p * 2^(2*l+1) < (2^(2*l))^p := by
  let l := C*N+1
  obtain ⟨t₀,ht₀⟩ := scaleSmall C N l
  refine ⟨2^(t₀+1) + 2*(l+1),?_⟩
  intro m g r hm hr hg
  let t := Nat.log 2 m
  have ht : t₀+1 ≤ t := Nat.le_log_of_pow_le (by decide) (by omega)
  have hbig : 2*(l+1) ≤ m := (Nat.le_add_left _ _).trans hm
  have hlow : 2^t ≤ m := Nat.pow_log_le_self 2 (by omega)
  let p := rate C l * t
  have hs : 2 ≤ slope C l := by unfold slope; omega
  have hrate : 2 ≤ rate C l := by
    have hpow : 0 < 2^(2*l) := by positivity
    unfold rate
    nlinarith only [hs,hpow,mul_le_mul_of_nonneg_right (show 1 ≤ 2^(2*l) from hpow) (Nat.zero_le (slope C l))]
  have hp : 2 ≤ p := (show 2*1 ≤ rate C l * t from Nat.mul_le_mul hrate (by omega))
  refine ⟨l,p,by dsimp [l]; omega,hp,by omega,?_,?_⟩
  · exact lossSmall hbig hN hg hr (by dsimp [l]; omega) ((ht₀ t (by omega)).trans_le hlow)
  · exact gainSmall (by omega : 1 ≤ t) (Nat.lt_pow_succ_log_self (by decide) m) hg

private abbrev Inp (m : ℕ) := Finset (Edge m)
private abbrev Wire (m : ℕ) := Inp m → Bool

private def literal {m : ℕ} (f : Wire m) :=
  (∃ b, f = fun _ => b) ∨ ∃ e, f = fun X => decide (e ∈ X)

private def built {m : ℕ} : ℕ → Set (Wire m) → Prop
  | 0, W => ∀ f ∈ W, literal f
  | k+1, W => ∃ V : Set (Wire m), ∃ f : Fin 2 → Wire m, ∃ h : (Fin 2 → Bool) → Bool,
      built k V ∧ (∀ j, f j ∈ V) ∧ Monotone h ∧
      W ⊆ insert (fun X => h (fun j => f j X)) V

private theorem builtMono {m k : ℕ} {W : Set (Wire m)} (hw : built k W) :
    ∀ f ∈ W, Monotone f := by
  induction k generalizing W with
  | zero =>
    intro f hf
    rcases hw f hf with ⟨b,rfl⟩ | ⟨e,rfl⟩
    · exact monotone_const
    · intro X Y hXY
      exact Bool.le_iff_imp.mpr fun h => decide_eq_true (hXY (of_decide_eq_true h))
  | succ k ih =>
    obtain ⟨V,f,h,hV,hf,hm,hW⟩ := hw
    intro a ha
    rcases hW ha with rfl | ha
    · exact fun _ _ hxy => hm (fun j => ih hV _ (hf j) hxy)
    · exact ih hV a ha

private def onePack {m l p : ℕ} (hp : 2 ≤ p) : Packed m l p := by
  refine ⟨{∅},by rw [Finset.card_singleton]; exact widthPos l p hp,?_⟩
  intro S hS
  obtain rfl := Finset.mem_singleton.mp hS
  exact ⟨by simp,1,Finset.empty_subset _⟩

private def accurate {m l p : ℕ} (P : Finset (Perm m)) (N : Finset (Color m))
    (f : Wire m) (A : Packed m l p) :=
  (∀ σ ∉ P, f (graph σ) = true → accepts A.val (graph σ)) ∧
  (∀ c ∉ N, accepts A.val (colorGraph c) → f (colorGraph c) = true)

private theorem simulatePack {m l p k : ℕ} (hl : 1 ≤ l) (hp : 2 ≤ p)
    {W : Set (Wire m)} (hw : built k W) :
    ∃ P : Finset (Perm m), ∃ N : Finset (Color m),
      P.card ≤ k * ((2*(width l p*l))^(l+1) * (m-(l+1)).factorial) ∧
      N.card * (2^(2*l))^p ≤ k * (((l+1)*(m*m+1)^l) * (Fintype.card (Color m) * (2^(2*l)-1)^p)) ∧
      ∀ f ∈ W, ∃ A : Packed m l p, accurate P N f A := by
  classical
  induction k generalizing W with
  | zero =>
    refine ⟨∅,∅,by simp,by simp,?_⟩
    intro f hf
    rcases hw f hf with ⟨b,rfl⟩ | ⟨e,rfl⟩
    · cases b
      · exact ⟨emptyPack ..,by simp [accurate,accepts,emptyPack]⟩
      · exact ⟨onePack hp,by simp [accurate,accepts,onePack]⟩
    · exact ⟨atomPack hl hp e,by simp [accurate,accepts,atomPack]⟩
  | succ k ih =>
    obtain ⟨V,f,h,hV,hf,hm,hW⟩ := hw
    obtain ⟨P,N,hP,hN,hacc⟩ := ih hV
    choose F hF using fun j => hacc _ (hf j)
    let G := gatePack hp F h
    let B := Finset.univ.filter fun σ : Perm m => loss F h G (graph σ)
    let D := Finset.univ.filter fun c : Color m => gain F h G (colorGraph c)
    refine ⟨P ∪ B,N ∪ D,?_,?_,?_⟩
    · rw [Nat.succ_mul k]
      exact (Finset.card_union_le P B).trans (Nat.add_le_add hP (gateLoss hp F h hm))
    · rw [Nat.succ_mul k]
      exact (Nat.mul_le_mul_right _ (Finset.card_union_le N D)).trans (by
        rw [Nat.add_mul]
        exact Nat.add_le_add hN (gateGain hp F h hm))
    · intro a ha
      rcases hW ha with rfl | ha
      · refine ⟨G,?_,?_⟩
        · intro σ hσ hh
          by_contra hn
          apply hσ
          apply Finset.mem_union_right
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_univ _,Bool.le_iff_imp.mp (hm ?_) hh,hn⟩
          exact fun j => Bool.le_iff_imp.mpr fun hj => decide_eq_true
            ((hF j).1 σ (fun hσ' => hσ (Finset.mem_union_left _ hσ')) hj)
        · intro c hc hh
          by_contra hn
          apply hc
          apply Finset.mem_union_right
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_univ _,hh,fun ht => hn (Bool.le_iff_imp.mp (hm ?_) ht)⟩
          exact fun j => Bool.le_iff_imp.mpr fun hj => (hF j).2 c
            (fun hc' => hc (Finset.mem_union_left _ hc')) (of_decide_eq_true hj)
      · obtain ⟨A,hA⟩ := hacc _ ha
        exact ⟨A,fun σ hσ => hA.1 σ (fun q => hσ (Finset.mem_union_left _ q)),
          fun c hc => hA.2 c (fun q => hc (Finset.mem_union_left _ q))⟩

private def separates {m : ℕ} (f : Wire m) :=
  (∀ σ, f (graph σ) = true) ∧ (∀ c, ¬ evenColor c → f (colorGraph c) = false)

private theorem floorBound (C : ℕ) : ∃ M : ℕ, ∀ m ≥ M, ∀ k ≤ m^C,
    ∀ W : Set (Wire m), built k W → ∀ f ∈ W, ¬ separates f := by
  classical
  obtain ⟨M,hM⟩ := parameters C 2 (by decide)
  refine ⟨M+4,?_⟩
  intro m hm k hk W hw f hf hsep
  obtain ⟨l,p,hl,hp,hlm,hpos,hneg⟩ := hM m k 2 (by omega) (by simp; omega) hk
  obtain ⟨P,N,hP,hN,hW⟩ := simulatePack hl hp hw
  obtain ⟨A,hA⟩ := hW _ hf
  obtain ⟨σ,hσ⟩ : ∃ σ : Perm m, σ ∉ P := by
    by_contra! hn
    rw [Finset.eq_univ_of_forall hn,Finset.card_univ,Fintype.card_perm,Fintype.card_fin] at hP
    omega
  obtain ⟨S,hS,_⟩ := hA.1 σ hσ (hsep.1 σ)
  have hs := (A.property.2 S hS).1
  have sub : Finset.univ.filter (fun c : Color m => compatible c S ∧ ¬ evenColor c) ⊆ N := by
    intro c hc
    obtain ⟨hcomp,ho⟩ := (Finset.mem_filter.mp hc).2
    by_contra hn
    have hh := hA.2 c hn ⟨S,hS,fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hcomp e he⟩⟩
    rw [hsep.2 c ho] at hh
    contradiction
  have hm1 := (negativeMass S (by omega)).trans (Nat.mul_le_mul (Finset.card_le_card sub)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show 2*S.card+1 ≤ 2*l+1 by omega)))
  have hfinal := (Nat.mul_le_mul_right ((2^(2*l))^p) hm1).trans (by
    calc
      _ = (N.card * (2^(2*l))^p) * 2^(2*l+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hN)
  have hstrict := Nat.mul_lt_mul_of_pos_left hneg (Fintype.card_pos (α := Color m))
  nlinarith only [hstrict,hfinal]

open CircuitLowerBounds

private def step (w : List Bool) (g : Gate) :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private def readW {m : ℕ} (w : Inp m → List Bool) (i : ℕ) : Wire m :=
  fun X => (w X).getD i false

private def available {m : ℕ} (W : Set (Wire m)) (w : Inp m → List Bool) :=
  (fun _ => false) ∈ W ∧ ∀ i, readW w i ∈ W

private def regular (g : Gate) := (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2

private theorem extendBuilt {m k : ℕ} {W : Set (Wire m)} (hw : built k W)
    (a b : Wire m) (ha : a ∈ W) (hb : b ∈ W) (h : (Fin 2 → Bool) → Bool) (hm : Monotone h) :
    built (k+1) (insert (fun X => h (![a X,b X])) W) := by
  refine ⟨W,![a,b],h,hw,?_,hm,?_⟩
  · intro j
    fin_cases j <;> assumption
  · have he (X : Inp m) : (![a X,b X]) = fun j => (![a,b] j) X := by
      funext j
      fin_cases j <;> rfl
    simp only [he]
    exact Set.Subset.rfl

private theorem gateBuilt {m k : ℕ} {W : Set (Wire m)} (hw : built k W)
    (w : Inp m → List Bool) (ha : available W w) (g : Gate) (hg : regular g) :
    built (k+1) (insert (fun X => g.op.eval (g.inputs.map fun i => (w X).getD i false)) W) := by
  obtain ⟨op,ins⟩ := g
  obtain ⟨hop,hlen⟩ := hg
  change op = _ ∨ op = _ at hop
  change ins.length ≤ 2 at hlen
  cases ins with
  | nil =>
    exact extendBuilt hw _ _ ha.1 ha.1 (fun _ => op.eval []) monotone_const
  | cons i ins =>
    cases ins with
    | nil =>
      have h := extendBuilt hw _ _ (ha.2 i) ha.1 (fun v => v 0) (fun _ _ h => h 0)
      rcases hop with rfl | rfl <;> simpa [GateOp.eval,readW] using h
    | cons j ins =>
      have he : ins = [] := by simpa using hlen
      subst ins
      rcases hop with rfl | rfl
      · have h := extendBuilt hw _ _ (ha.2 i) (ha.2 j) (fun v => v 0 && v 1)
          (fun _ _ h => by
            have h₀ := Bool.le_iff_imp.mp (h 0)
            have h₁ := Bool.le_iff_imp.mp (h 1)
            apply Bool.le_iff_imp.mpr
            simp only [Bool.and_eq_true]
            tauto)
        simpa [GateOp.eval,readW] using h
      · have h := extendBuilt hw _ _ (ha.2 i) (ha.2 j) (fun v => v 0 || v 1)
          (fun _ _ h => by
            have h₀ := Bool.le_iff_imp.mp (h 0)
            have h₁ := Bool.le_iff_imp.mp (h 1)
            apply Bool.le_iff_imp.mpr
            simp only [Bool.or_eq_true]
            tauto)
        simpa [GateOp.eval,readW] using h

private theorem runLength (gs : List Gate) (w : List Bool) :
    (gs.foldl step w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih => simp [ih,step,Nat.add_comm,Nat.add_left_comm]

private theorem runBuilt {m k : ℕ} {W : Set (Wire m)} (hw : built k W)
    (w : Inp m → List Bool) (ha : available W w) {L : ℕ} (hlen : ∀ X, (w X).length = L)
    (gs : List Gate) (hg : ∀ g ∈ gs, regular g) :
    ∃ V : Set (Wire m), built (k+gs.length) V ∧ W ⊆ V ∧
      available V (fun X => gs.foldl step (w X)) := by
  induction gs generalizing k W w L with
  | nil => exact ⟨W,hw,Set.Subset.rfl,ha⟩
  | cons g gs ih =>
    let u (X : Inp m) := g.op.eval (g.inputs.map fun i => (w X).getD i false)
    let T := insert u W
    have hT : built (k+1) T := gateBuilt hw w ha g (hg g (by simp))
    have hav : available T (fun X => step (w X) g) := by
      refine ⟨Set.mem_insert_of_mem _ ha.1,?_⟩
      intro i
      by_cases hi : i < L
      · have he : readW (fun X => step (w X) g) i = readW w i := by
          funext X
          exact List.getD_append _ _ _ _ (by rwa [hlen])
        exact he ▸ Set.mem_insert_of_mem _ (ha.2 i)
      · by_cases he : i = L
        · subst i
          apply Set.mem_insert_iff.mpr
          left
          funext X
          unfold readW step
          rw [List.getD_append_right _ _ _ _ (by rw [hlen X]),hlen X,Nat.sub_self]
          rfl
        · have heq : readW (fun X => step (w X) g) i = fun _ => false := by
            funext X
            unfold readW
            rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by simp [step,hlen]; omega)]
            rfl
          exact heq ▸ Set.mem_insert_of_mem _ ha.1
    obtain ⟨V,hV,hs,hv⟩ := ih hT _ hav (L := L+1) (fun X => by simp [step,hlen]) (fun a h => hg a (by simp [h]))
    exact ⟨V,by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hV,
      fun _ h => hs (Set.mem_insert_of_mem _ h),hv⟩

private def arg {m : ℕ} (w : Inp m → List Bool) (g : Gate) : Wire m :=
  fun X => (g.inputs.map fun i => (w X).getD i false).headD false

private theorem argMem {m : ℕ} {W : Set (Wire m)} {w : Inp m → List Bool}
    (ha : available W w) (g : Gate) : arg w g ∈ W := by
  cases g with | mk op ins =>
    cases ins with
    | nil => exact ha.1
    | cons i t => exact ha.2 i

private def fixedGate (b : Bool) : Gate := ⟨if b then .and else .or, []⟩

private theorem fixedRegular (b : Bool) : regular (fixedGate b) := by
  cases b <;> simp [fixedGate,regular]

private theorem fixValue (a d : List Gate) (g : Gate) (o : ℕ) (b : Bool) (x : List Bool)
    (h : g.op.eval (g.inputs.map fun i => (a.foldl step x).getD i false) = b) :
    (Circuit.mk (a ++ g :: d) o).eval x =
      (Circuit.mk (a ++ fixedGate b :: d) o).eval x := by
  change ((a ++ g :: d).foldl step x).getD o false =
    ((a ++ fixedGate b :: d).foldl step x).getD o false
  simp only [List.foldl_append,List.foldl_cons,step,h]
  cases b <;> rfl

private theorem splitList (gs : List Gate)
    (hf : ∀ g ∈ gs, regular g ∨ g.op = .not)
    (hu : ∀ i j : Fin gs.length, (gs.get i).op = .not → (gs.get j).op = .not → i = j) :
    (∀ g ∈ gs, regular g) ∨
      ∃ a g d, gs = a ++ g :: d ∧ g.op = .not ∧ (∀ v ∈ a, regular v) ∧ (∀ v ∈ d, regular v) := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    have ht : ∀ v ∈ gs, regular v ∨ v.op = .not := fun v hv => hf v (by simp [hv])
    rcases hf g (by simp) with hg | hg
    · rcases ih ht (fun i j hi hj => Fin.succ_injective _ (hu i.succ j.succ hi hj)) with h | ⟨a,v,d,he,hv,ha,hd⟩
      · exact Or.inl (by simpa using And.intro hg h)
      · exact Or.inr ⟨g::a,v,d,by simp [he],hv,by simpa using And.intro hg ha,hd⟩
    · refine Or.inr ⟨[],g,gs,rfl,hg,by simp,?_⟩
      intro v hv
      rcases ht v hv with h | h
      · exact h
      · obtain ⟨i,rfl⟩ := List.get_of_mem hv
        have he := hu 0 i.succ hg h
        have hh := congrArg Fin.val he
        simp at hh

private def projected {m : ℕ} (w : Inp m → List Bool) := ∀ i, literal (readW w i)

private theorem fromInputs {m : ℕ} (w : Inp m → List Bool) (hw : projected w) :
    available {f | literal f} w := ⟨Or.inl ⟨false,rfl⟩,hw⟩

private theorem extractCircuit {m L : ℕ} (D : Circuit) (hf : MetaComplexity.FanInTwo D)
    (hn : {i : Fin D.gates.length | (D.gates.get i).op = .not}.ncard ≤ 1)
    (inp : Inp m → Inp m → List Bool) (hlen : ∀ X Y, (inp X Y).length = L)
    (hproj₁ : ∀ Y, projected (fun X => inp X Y)) (hproj₂ : ∀ X, projected (inp X))
    (hpos₁ : ∀ σ, D.eval (inp (graph σ) ∅) = true)
    (hpos₂ : ∀ X σ, D.eval (inp X (graph σ)) = true)
    (hneg₁ : ∀ c, ¬ evenColor c → D.eval (inp (colorGraph c) ∅) = false)
    (hneg₂ : ∀ c b, ¬ evenColor c → ¬ evenColor b →
      D.eval (inp (colorGraph c) (colorGraph b)) = false) :
    ∃ k ≤ D.size+1, ∃ W : Set (Wire m), built k W ∧ ∃ f ∈ W, separates f := by
  classical
  have hbase : built 0 {f : Wire m | literal f} := fun _ hf => hf
  have hall : ∀ g ∈ D.gates, regular g ∨ g.op = .not := by
    intro g hg
    obtain ⟨ho,hl⟩ := hf g hg
    rcases ho with h | h | h
    · exact Or.inl ⟨Or.inl h,hl⟩
    · exact Or.inl ⟨Or.inr h,hl⟩
    · exact Or.inr h
  rcases splitList D.gates hall (fun _ _ hi hj => ((Set.ncard_le_one_iff (Set.toFinite _)).mp hn) hi hj) with hall | ⟨a,g,d,he,hg,ha,hd⟩
  · obtain ⟨V,hV,_,hv⟩ := runBuilt hbase _ (fromInputs _ (hproj₁ ∅)) (fun X => hlen X ∅) D.gates hall
    exact ⟨D.size,by omega,V,by simpa [Circuit.size] using hV,_,hv.2 D.output,hpos₁,hneg₁⟩
  let A (X Y : Inp m) := (g.inputs.map fun i => (a.foldl step (inp X Y)).getD i false).headD false
  let B (z : Bool) (X Y : Inp m) := (Circuit.mk (a ++ fixedGate z :: d) D.output).eval (inp X Y)
  have corr (X Y : Inp m) : D.eval (inp X Y) = B (!(A X Y)) X Y := by
    have eqD : D = ⟨a ++ g :: d,D.output⟩ := by cases D; simp_all
    conv_lhs => rw [eqD]
    apply fixValue
    simp [hg,A,GateOp.eval]
  have sz : D.size = a.length + 1 + d.length := by simp [Circuit.size,he]; omega
  have realize (w : Inp m → List Bool) (hw : projected w) (hl : ∀ X, (w X).length = L) (z : Bool) :
      ∃ V : Set (Wire m), built D.size V ∧ arg (fun X => a.foldl step (w X)) g ∈ V ∧
        (fun X => (Circuit.mk (a ++ fixedGate z :: d) D.output).eval (w X)) ∈ V := by
    obtain ⟨T,hT,_,ht⟩ := runBuilt hbase w (fromInputs w hw) hl a ha
    obtain ⟨V,hV,hs,hv⟩ := runBuilt hT _ ht (fun X => (runLength a (w X)).trans (by rw [hl X]))
      (fixedGate z :: d) (by simpa using And.intro (fixedRegular z) hd)
    refine ⟨V,by simpa [sz,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hV,hs (argMem ht g),?_⟩
    change (fun X => ((a ++ fixedGate z :: d).foldl step (w X)).getD D.output false) ∈ V
    simp only [List.foldl_append]
    exact hv.2 D.output
  by_cases hit : ∃ c, ¬ evenColor c ∧ A (colorGraph c) ∅ = true
  · obtain ⟨c,hc,hit⟩ := hit
    let X := colorGraph c
    obtain ⟨V,hV,ha',hb⟩ := realize (inp X) (hproj₂ X) (hlen X) false
    have hm : Monotone (A X) := builtMono hV _ ha'
    have htrue (Y : Inp m) : A X Y = true := Bool.le_iff_imp.mp (hm (Finset.empty_subset Y)) hit
    have heq (Y : Inp m) : D.eval (inp X Y) = B false X Y := by simpa [htrue] using corr X Y
    exact ⟨D.size,by omega,V,hV,_,hb,fun σ => (heq _).symm.trans (hpos₂ X σ),
      fun b h => (heq _).symm.trans (hneg₂ c b hc h)⟩
  · obtain ⟨V,hV,ha',hb⟩ := realize (fun X => inp X ∅) (hproj₁ ∅) (fun X => hlen X ∅) true
    let f (X : Inp m) := A X ∅ || B true X ∅
    have hV' : built (D.size+1) (insert f V) := extendBuilt hV _ _ ha' hb (fun v => v 0 || v 1) (by
      intro x y h
      have h₀ := Bool.le_iff_imp.mp (h 0)
      have h₁ := Bool.le_iff_imp.mp (h 1)
      apply Bool.le_iff_imp.mpr
      simp only [Bool.or_eq_true]
      tauto)
    refine ⟨D.size+1,le_rfl,_,hV',f,Set.mem_insert ..,?_,?_⟩
    · intro σ
      cases hh : A (graph σ) ∅ with
      | false => simp [f,hh,show B true (graph σ) ∅ = true by simpa [hh,hpos₁] using (corr (graph σ) ∅).symm]
      | true => simp [f,hh]
    · intro c hc
      have hh : A (colorGraph c) ∅ = false := Bool.eq_false_iff.mpr fun h => hit ⟨c,hc,h⟩
      simpa [f,hh] using (show B true (colorGraph c) ∅ = false by simpa [hh,hneg₁ c hc] using (corr (colorGraph c) ∅).symm)

private abbrev Tag (m : ℕ) := Bool × Bool × Edge m
private def offset (m : ℕ) (s : Bool) := if s then 3*m+1 else 0
private def node (m : ℕ) (r : Bool) (i : ℕ) :=
  if r then (if i = 0 then 0 else m+i) else (if i = m then 2*m else i)

private def lo {m : ℕ} (t : Tag m) := offset m t.1 + node m t.2.1 t.2.2.1.val
private def mid {m : ℕ} (t : Tag m) := offset m t.1 + node m t.2.1 (t.2.2.1.val+1)
private def hi {m : ℕ} (t : Tag m) := offset m t.1 + (2*m+1+t.2.2.2.val)
private def rhs {m : ℕ} (t : Tag m) := t.2.1 && decide (t.2.2.1.val+1 = m)
private def active {m : ℕ} (X Y : Inp m) (t : Tag m) : Bool :=
  if t.2.1 then decide (t.2.2.1 = t.2.2.2) else decide (t.2.2 ∈ if t.1 then Y else X)

private theorem posOrder {m : ℕ} (t : Tag m) :
    lo t < mid t ∧ mid t < hi t ∧ hi t < 2*(3*m+1) := by
  obtain ⟨s,r,i,j⟩ := t
  have hi := i.isLt
  have hj := j.isLt
  cases s <;> cases r <;> simp [lo,mid,L_clb_571.hi,offset,node] <;> split_ifs <;> omega

private theorem tagInj {m : ℕ} (hm : 2 ≤ m) {t u : Tag m}
    (ha : lo t = lo u) (hb : mid t = mid u) (hc : hi t = hi u) : t = u := by
  obtain ⟨s,r,i,j⟩ := t
  obtain ⟨s',r',i',j'⟩ := u
  have hi := i.isLt
  have hj := j.isLt
  have hi' := i'.isLt
  have hj' := j'.isLt
  have hs : s = s' := by
    cases s <;> cases s' <;> simp [L_clb_571.hi,offset] at hc ⊢ <;> omega
  subst s'
  have he : j = j' := by apply Fin.ext; simp [L_clb_571.hi] at hc; omega
  subst j'
  simp only [lo,mid,Nat.add_right_inj] at ha hb
  have hri : r = r' ∧ i.val = i'.val := by
    cases r <;> cases r' <;> simp [node] at ha hb ⊢ <;> split_ifs at * <;> omega
  obtain ⟨rfl,he⟩ := hri
  exact congrArg (fun z => (s,r,z,j)) (Fin.ext he)

private def key {m : ℕ} (n : ℕ) (t : Tag m) :=
  lo t + n*(mid t + n*(hi t + n*(rhs t).toNat))
private def digits (n e : ℕ) := (e % n,e / n % n,e / (n*n) % n)
private def highBit (n e : ℕ) := decide (n*n*n ≤ e)

private theorem decode {m n : ℕ} (hn : 2*(3*m+1) ≤ n) (t : Tag m) :
    key n t < 2*(n*n*n) ∧ digits n (key n t) = (lo t,mid t,hi t) ∧
      highBit n (key n t) = rhs t := by
  obtain ⟨ha,hb,hc⟩ := posOrder t
  have ha' : lo t < n := by omega
  have hb' : mid t < n := by omega
  have hc' : hi t < n := by omega
  have hn' : 0 < n := by omega
  have hd (a k : ℕ) (h : a < n) : (a+n*k)/n = k := by
    rw [Nat.add_mul_div_left _ _ hn',Nat.div_eq_of_lt h,Nat.zero_add]
  have hmod (a k : ℕ) (h : a < n) : (a+n*k)%n = a := by simp [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
  have hlow : lo t + n*(mid t + n*hi t) < n*n*n := by
    have h1 : mid t + n*hi t < n*(hi t+1) := by rw [Nat.mul_succ]; omega
    have h2 := h1.trans_le (Nat.mul_le_mul_left n (by omega : hi t+1 ≤ n))
    have h3 : lo t + n*(mid t + n*hi t) < n*((mid t + n*hi t)+1) := by rw [Nat.mul_succ]; omega
    exact h3.trans_le (by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left n h2)
  have hdig : digits n (key n t) = (lo t,mid t,hi t) := by
    simp only [digits,key,← Nat.div_div_eq_div_mul,hmod _ _ ha',hd _ _ ha',hmod _ _ hb',hd _ _ hb',hmod _ _ hc']
  have he : key n t = (lo t + n*(mid t + n*hi t)) + (n*n*n)*(rhs t).toNat := by unfold key; ring
  refine ⟨?_,hdig,?_⟩
  · rw [he]
    cases hr : rhs t <;> simp <;> omega
  · unfold highBit
    rw [he]
    cases hr : rhs t <;> simp
    omega

private noncomputable def tagAt {m : ℕ} (n e : ℕ) : Option (Tag m) :=
  if h : ∃ t : Tag m, key n t = e then some h.choose else none

private theorem tagAtKey {m n : ℕ} (hm : 2 ≤ m) (hn : 2*(3*m+1) ≤ n) (t : Tag m) :
    tagAt n (key n t) = some t := by
  classical
  have h : ∃ u : Tag m, key n u = key n t := ⟨t,rfl⟩
  rw [tagAt,dite_eq_left h]
  congr 1
  have hh := (decode hn h.choose).2.1.symm.trans ((congrArg (digits n) h.choose_spec).trans (decode hn t).2.1)
  exact tagInj hm (congrArg Prod.fst hh) (congrArg (fun v => v.2.1) hh) (congrArg (fun v => v.2.2) hh)

private noncomputable def inputBit {m : ℕ} (n : ℕ) (X Y : Inp m) (e : ℕ) :=
  ((tagAt n e).map (active X Y)).getD false
private noncomputable def inputs {m : ℕ} (n : ℕ) (X Y : Inp m) :=
  List.ofFn (fun e : Fin (2*(n*n*n)) => inputBit n X Y e)

private theorem projectedInputs {m : ℕ} (n : ℕ) (Z : Inp m) :
    projected (fun X => inputs n X Z) ∧ projected (inputs n Z) := by
  constructor <;> intro i <;> unfold readW inputs <;>
    simp only [List.getD_eq_getElem?_getD,List.getElem?_ofFn] <;>
    split_ifs <;> simp only [Option.getD_some,Option.getD_none]
  all_goals try exact Or.inl ⟨false,rfl⟩
  all_goals
    unfold inputBit
    cases ht : (tagAt n i : Option (Tag m)) with
    | none => exact Or.inl ⟨false,rfl⟩
    | some t =>
      obtain ⟨s,r,i,j⟩ := t
      cases s <;> cases r <;> simp [active] <;> first | exact Or.inl ⟨_,rfl⟩ | exact Or.inr ⟨_,rfl⟩

private abbrev Vec (n : ℕ) := Fin (n+1) → ZMod 2
private def unitV (n k : ℕ) : Vec n := fun y => if y.val = k then 1 else 0
private def row {m : ℕ} (n : ℕ) (t : Tag m) : Vec n :=
  unitV n (mid t) - unitV n (lo t) - unitV n (hi t) - (if rhs t then unitV n n else 0)
private def raw (n : ℕ) (e : Fin (2*(n*n*n))) : Vec n := fun y =>
  if y.val = n then (if n*n*n ≤ e.val then 1 else 0)
  else if y.val = e.val % n ∨ y.val = e.val / n % n ∨ y.val = e.val / (n*n) % n then 1 else 0

private def generators {m : ℕ} (n : ℕ) (X Y : Inp m) :=
  raw n '' {e : Fin (2*(n*n*n)) | inputBit n X Y e = true ∧
    e.val % n < e.val / n % n ∧ e.val / n % n < e.val / (n*n) % n}

private theorem rawKey {m n : ℕ} (hn : 2*(3*m+1) ≤ n) (t : Tag m) :
    raw n ⟨key n t,(decode hn t).1⟩ = row n t := by
  obtain ⟨_,hd,hr⟩ := decode hn t
  have h₁ := congrArg Prod.fst hd
  have h₂ := congrArg (fun v => v.2.1) hd
  have h₃ := congrArg (fun v => v.2.2) hd
  change _ % n = lo t at h₁
  change _ / n % n = mid t at h₂
  change _ / (n*n) % n = hi t at h₃
  obtain ⟨ha,hb,hc⟩ := posOrder t
  funext y
  simp only [raw,h₁,h₂,h₃,row,Pi.sub_apply]
  by_cases h : rhs t = false
  · have hlt : ¬ n*n*n ≤ key n t := by simpa [highBit,h] using hr
    simp only [hlt,ite_false,h,Bool.false_eq_true,Pi.zero_apply,sub_zero,unitV]
    split_ifs <;> first | omega | decide
  · have h : rhs t = true := by simpa using h
    have hle : n*n*n ≤ key n t := by simpa [highBit,h] using hr
    simp only [hle,ite_true,h,unitV]
    split_ifs <;> first | omega | decide

private theorem genEq {m n : ℕ} (hm : 2 ≤ m) (hn : 2*(3*m+1) ≤ n) (X Y : Inp m) :
    generators n X Y = row n '' {t | active X Y t = true} := by
  classical
  apply Set.Subset.antisymm
  · rintro _ ⟨e,⟨ha,_,_⟩,rfl⟩
    change ((tagAt n e.val).map (active X Y)).getD false = true at ha
    unfold tagAt at ha
    split at ha
    · rename_i h
      refine ⟨h.choose,ha,?_⟩
      have he : e = ⟨key n h.choose,(decode hn h.choose).1⟩ := Fin.ext h.choose_spec.symm
      exact (rawKey hn h.choose).symm.trans (congrArg (raw n) he.symm)
    · contradiction
  · rintro _ ⟨t,ha,rfl⟩
    refine ⟨⟨key n t,(decode hn t).1⟩,⟨?_,?_⟩,rawKey hn t⟩
    · simpa [inputBit,tagAtKey hm hn] using ha
    · have hd := (decode hn t).2.1
      exact (show (digits n (key n t)).1 < (digits n (key n t)).2.1 ∧
        (digits n (key n t)).2.1 < (digits n (key n t)).2.2 by rw [hd]; exact ⟨(posOrder t).1,(posOrder t).2.1⟩)

private theorem telescope {G : Type*} [AddCommGroup G] (m : ℕ) (f : ℕ → G) :
    (∑ i : Fin m, (f (i.val+1) - f i.val)) = f m - f 0 := by
  exact (Fin.sum_univ_eq_sum_range (fun i => f (i+1)-f i) m).trans (Finset.sum_range_sub f m)

private theorem matchForces {m n : ℕ} (hm : 2 ≤ m) (hn : 2*(3*m+1) ≤ n)
    (X Y : Inp m) (s : Bool) (σ : Perm m) (hg : graph σ ⊆ if s then Y else X) :
    unitV n n ∈ Submodule.span (ZMod 2) (generators n X Y) := by
  classical
  let P := Submodule.span (ZMod 2) (generators n X Y)
  have act (t : Tag m) (ht : active X Y t = true) : row n t ∈ P :=
    Submodule.subset_span (by rw [genEq hm hn]; exact ⟨t,ht,rfl⟩)
  let left (i : Fin m) : Tag m := (s,false,i,σ i)
  let right (i : Fin m) : Tag m := (s,true,i,i)
  have hl : (∑ i, row n (left i)) ∈ P := P.sum_mem fun i _ => act _ (by
    simpa [left,active] using hg (show (i,σ i) ∈ graph σ by simp [graph]))
  have hr : (∑ i, row n (right i)) ∈ P := P.sum_mem fun i _ => act _ (by simp [right,active])
  let v (r : Bool) (i : ℕ) := unitV n (offset m s + node m r i)
  let label (j : Fin m) := unitV n (offset m s + (2*m+1+j.val))
  let last : Fin m := ⟨m-1,by omega⟩
  have atLast (i : Fin m) : i.val+1 = m ↔ i = last := by
    simp only [Fin.ext_iff,last]; omega
  have el (i : Fin m) : row n (left i) = (v false (i.val+1) - v false i.val) - label (σ i) := by
    simp [row,left,rhs,mid,lo,hi,v,label]
  have er (i : Fin m) : row n (right i) = ((v true (i.val+1) - v true i.val) - label i) -
      (if i = last then unitV n n else 0) := by
    simp [row,right,rhs,mid,lo,hi,v,label,atLast]
  have headEq : v false 0 = v true 0 := by simp [v,node,show 0 ≠ m by omega]
  have tailEq : v false m = v true m := by simp [v,node,show m ≠ 0 by omega,two_mul]
  have eqn : (∑ i, row n (left i)) - (∑ i, row n (right i)) = unitV n n := by
    simp only [el,er,Finset.sum_sub_distrib]
    have ht (r : Bool) := telescope m (v r)
    simp only [Finset.sum_sub_distrib] at ht
    rw [ht,ht,Equiv.sum_comp σ label,headEq,tailEq]
    simp
  exact eqn ▸ P.sub_mem hl hr

private def pigment {m : ℕ} (c : Color m) (r : Bool) (i : Fin m) : ZMod 2 :=
  ((c (if r then Sum.inr i else Sum.inl i)).toNat : ℕ)
private def accum {m : ℕ} (c : Color m) (r : Bool) (k : ℕ) : ZMod 2 :=
  ∑ i ∈ Finset.range k, if h : i < m then pigment c r ⟨i,h⟩ else 0

private theorem accumStep {m : ℕ} (c : Color m) (r : Bool) (i : Fin m) :
    accum c r (i.val+1) = accum c r i.val + pigment c r i := by
  simp [accum,Finset.sum_range_succ,i.isLt]

private theorem accumLast {m : ℕ} (c : Color m) (hc : ¬ evenColor c) :
    accum c false m = accum c true m + 1 := by
  have hsum (r : Bool) : accum c r m = ∑ i, pigment c r i := by
    rw [accum,← Fin.sum_univ_eq_sum_range]
    simp
  have hn : accum c false m ≠ accum c true m := by
    intro he
    apply hc
    rw [hsum,hsum] at he
    simp only [pigment,Bool.false_eq_true,ite_false,ite_true,← Nat.cast_sum] at he
    exact (ZMod.natCast_eq_natCast_iff _ _ 2).mp he
  generalize accum c false m = a at *
  generalize accum c true m = b at *
  revert hn
  decide +revert

private def potential {m : ℕ} (c : Color m) (k : ℕ) : ZMod 2 :=
  if k < m then accum c false k else
  if k ≤ 2*m then accum c true (k-m) + (if k = 2*m then 1 else 0) else
  if h : k-(2*m+1) < m then pigment c true ⟨k-(2*m+1),h⟩ else 0

private theorem atNode {m : ℕ} (hm : 2 ≤ m) (c : Color m) (hc : ¬ evenColor c) (r : Bool)
    (i : ℕ) (hi : i ≤ m) :
    potential c (node m r i) = accum c r i + (if r = true ∧ i = m then 1 else 0) := by
  cases r
  · by_cases he : i = m
    · subst i
      simp [node,potential,show ¬2*m < m by omega,show 2*m-m = m by omega,accumLast c hc]
    · simp [node,he,potential,show i < m by omega]
  · by_cases he : i = 0
    · subst i
      simp [node,potential,accum,show 0 < m by omega,show 0 ≠ m by omega]
    · simp [node,he,potential,show ¬ m+i < m by omega,show m+i ≤ 2*m by omega,
        show m+i = 2*m ↔ i = m by omega]

private theorem atLabel {m : ℕ} (c : Color m) (j : Fin m) :
    potential c (2*m+1+j.val) = pigment c true j := by
  simp [potential,show ¬ 2*m+1+j.val < m by omega,show ¬ 2*m+1+j.val ≤ 2*m by omega,j.isLt]

private noncomputable def testMap (n : ℕ) (w : ℕ → ZMod 2) : Vec n →ₗ[ZMod 2] ZMod 2 :=
  ∑ i : Fin (n+1), w i.val • LinearMap.proj i

private theorem testUnit {n k : ℕ} (w : ℕ → ZMod 2) (hk : k ≤ n) :
    testMap n w (unitV n k) = w k := by
  let j : Fin (n+1) := ⟨k,by omega⟩
  have he (i : Fin (n+1)) : i.val = k ↔ i = j := (Fin.ext_iff (a := i) (b := j)).symm
  simp [testMap,LinearMap.sum_apply,unitV,he,mul_ite,j]

private def assign {m : ℕ} (n : ℕ) (c b : Color m) (k : ℕ) : ZMod 2 :=
  if k = n then 1 else if k < 3*m+1 then potential c k else potential b (k-(3*m+1))

private theorem assignAt {m n : ℕ} (hn : 2*(3*m+1) ≤ n) (c b : Color m) (s : Bool)
    (k : ℕ) (hk : k < 3*m+1) :
    assign n c b (offset m s + k) = potential (if s then b else c) k := by
  cases s <;> simp [assign,offset,show k ≠ n by omega,hk,show 3*m+1+k ≠ n by omega,
    show ¬3*m+1+k < 3*m+1 by omega]

private theorem coloringSolves {m n : ℕ} (hm : 2 ≤ m) (hn : 2*(3*m+1) ≤ n)
    (X Y : Inp m) (c b : Color m) (hc : ¬ evenColor c) (hb : ¬ evenColor b)
    (hX : X ⊆ colorGraph c) (hY : Y ⊆ colorGraph b) :
    unitV n n ∉ Submodule.span (ZMod 2) (generators n X Y) := by
  let w := assign n c b
  let F := testMap n w
  have hf (t : Tag m) (ht : active X Y t = true) : F (row n t) = 0 := by
    obtain ⟨ha,hb',hc'⟩ := posOrder t
    have htarget : F (unitV n n) = 1 := (testUnit w le_rfl).trans (by simp [w,assign])
    have hv (q : ℕ) (hq : q < 2*(3*m+1)) : F (unitV n q) = w q := testUnit w (by omega)
    rw [row,map_sub,map_sub,map_sub,hv _ (by omega),hv _ (by omega),hv _ hc',apply_ite F,htarget,map_zero]
    obtain ⟨s,r,i,j⟩ := t
    let d := if s then b else c
    have hd : ¬ evenColor d := by cases s <;> assumption
    have hn' (r : Bool) (i : ℕ) (hi : i ≤ m) : node m r i < 3*m+1 := by
      unfold node
      split_ifs <;> omega
    have hj := j.isLt
    have hi := i.isLt
    simp only [w,mid,lo,L_clb_571.hi,assignAt hn c b s _ (hn' r _ (by omega : i.val+1 ≤ m)),
      assignAt hn c b s _ (hn' r _ hi.le),assignAt hn c b s _ (by omega : 2*m+1+j.val < 3*m+1)]
    change potential d (node m r (i.val+1)) - potential d (node m r i.val) -
      potential d (2*m+1+j.val) - (if rhs (s,r,i,j) then 1 else 0) = 0
    rw [atNode hm d hd r _ (by omega),atNode hm d hd r _ hi.le,atLabel,accumStep]
    cases r
    · have hcol : pigment d false i = pigment d true j := by
        have hEq : d (Sum.inl i) = d (Sum.inr j) := by
          cases s
          · exact (Finset.mem_filter.mp (hX (by simpa [active] using ht))).2
          · exact (Finset.mem_filter.mp (hY (by simpa [active] using ht))).2
        simp [pigment,hEq]
      simp [rhs,hcol]
    · have he : i = j := by simpa [active] using ht
      subst j
      simp [rhs,show i.val ≠ m by omega]
      abel
  have sub : Submodule.span (ZMod 2) (generators n X Y) ≤ LinearMap.ker F := by
    apply Submodule.span_le.mpr
    rw [genEq hm hn]
    rintro _ ⟨t,ht,rfl⟩
    exact hf t ht
  intro h
  have hh : F (unitV n n) = 0 := sub h
  have h1 : F (unitV n n) = 1 := (testUnit w le_rfl).trans (by simp [w,assign])
  exact one_ne_zero (h1.symm.trans hh)

private theorem conclude (C : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ D : Circuit, MetaComplexity.FanInTwo D → D.size ≤ n^C →
    {i : Fin D.gates.length | (D.gates.get i).op = .not}.ncard ≤ 1 →
    ¬ (∀ x : Fin (2*(n*n*n)) → Bool,
      D.eval (List.ofFn x) = true ↔ unitV n n ∈ Submodule.span (ZMod 2)
        (raw n '' {e | x e = true ∧ e.val % n < e.val / n % n ∧ e.val / n % n < e.val / (n*n) % n})) := by
  obtain ⟨M,hM⟩ := floorBound (2*C+1)
  refine ⟨8*(M+16),?_⟩
  intro n hn D hf hs hnot hcorrect
  let m := n/8
  have hm : M+16 ≤ m := by dsimp [m]; omega
  have hfit : 2*(3*m+1) ≤ n := by dsimp [m]; omega
  have hm₂ : 2 ≤ m := by omega
  have evalEq (X Y : Inp m) : D.eval (inputs n X Y) = true ↔
      unitV n n ∈ Submodule.span (ZMod 2) (generators n X Y) := hcorrect _
  obtain ⟨k,hk,W,hW,f,hf',hsep⟩ := extractCircuit (m := m) D hf hnot (inputs n)
    (fun X Y => List.length_ofFn) (fun Y => (projectedInputs n Y).1) (fun X => (projectedInputs n X).2)
    (fun σ => (evalEq _ _).mpr (matchForces hm₂ hfit _ _ false σ (by simp)))
    (fun X σ => (evalEq _ _).mpr (matchForces hm₂ hfit X _ true σ (by simp)))
    (fun c hc => Bool.eq_false_iff.mpr fun h => coloringSolves hm₂ hfit _ _ c c hc hc Finset.Subset.rfl
      (Finset.empty_subset _) ((evalEq _ _).mp h))
    (fun c b hc hb => Bool.eq_false_iff.mpr fun h => coloringSolves hm₂ hfit _ _ c b hc hb Finset.Subset.rfl
      Finset.Subset.rfl ((evalEq _ _).mp h))
  have hn' : n ≤ m*m := by
    have hu : n < 8*(m+1) := by dsimp [m]; omega
    nlinarith [Nat.mul_le_mul_left m (show 16 ≤ m by omega)]
  have hp : 0 < (m*m)^C := pow_pos (by positivity) C
  have hb : k ≤ m^(2*C+1) := calc
    k ≤ n^C+1 := hk.trans (Nat.add_le_add_right hs 1)
    _ ≤ (m*m)^C+1 := Nat.add_le_add_right (Nat.pow_le_pow_left hn' C) 1
    _ ≤ m^(2*C+1) := by
      rw [pow_succ,pow_mul,pow_two]
      nlinarith [Nat.mul_le_mul_left ((m*m)^C) hm₂]
  exact hM m (by omega) k hb W hW f hf' hsep

end PEqualNP.Outside.L_clb_571

theorem PEqualNP.Outside.L_clb_571 : ∀ C : ℕ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
  ¬ ∃ D : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo D ∧ D.size ≤ n ^ C ∧
    {i : Fin D.gates.length | (D.gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not}.ncard ≤ 1 ∧
    ∀ x : Fin (2 * (n * n * n)) → Bool,
      (D.eval (List.ofFn x) = true ↔
        (fun y : Fin (n + 1) => if (y : ℕ) = n then (1 : ZMod 2) else 0) ∈
          Submodule.span (ZMod 2) (Set.image
            (fun e : Fin (2 * (n * n * n)) => fun y : Fin (n + 1) =>
              if (y : ℕ) = n then (if n * n * n ≤ (e : ℕ) then (1 : ZMod 2) else 0)
              else if (y : ℕ) = (e : ℕ) % n ∨ (y : ℕ) = (e : ℕ) / n % n ∨ (y : ℕ) = (e : ℕ) / (n * n) % n
              then (1 : ZMod 2) else 0)
            {e : Fin (2 * (n * n * n)) | x e = true ∧ (e : ℕ) % n < (e : ℕ) / n % n ∧
              (e : ℕ) / n % n < (e : ℕ) / (n * n) % n})) := by
  intro C
  obtain ⟨n₀,h₀⟩ := PEqualNP.Outside.L_clb_571.conclude C
  refine ⟨n₀,?_⟩
  rintro n hn ⟨D,hf,hs,hneg,hc⟩
  exact h₀ n hn D hf hs hneg hc
