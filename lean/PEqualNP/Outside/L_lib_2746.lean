import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2746_aux

def delta {V : Type} [DecidableEq V] (u v j : Option V) : Int :=
  (if u = j then 1 else 0) - (if v = j then 1 else 0)

theorem trail {V E : Type} [DecidableEq V] [DecidableEq E]
    (u v : E → Option V) (S : Finset E) (x : Option V)
    (h : ∀ j : V, (∑ e ∈ S, delta (u e) (v e) (some j)) = if x = some j then 1 else 0) :
    ∃ D ⊆ S, (∀ j : V, (∑ e ∈ D, delta (u e) (v e) (some j)) =
        if x = some j then 1 else 0) ∧
      (∀ e ∈ D, u e ≠ none) ∧ (D.filter (fun e => v e = none)).card ≤ (if x = none then 0 else 1) := by
  classical
  induction S using Finset.strongInduction generalizing x with
  | _ S ih =>
    cases x with
    | none => exact ⟨∅, Finset.empty_subset _, by simp, by simp, by simp⟩
    | some x =>
      have hex : ∃ e ∈ S, u e = some x := by
        by_contra! hn
        have hh := h x
        simp only [delta, Finset.sum_sub_distrib] at hh
        simp only [ite_true] at hh
        have hzero : (∑ e ∈ S, (if u e = some x then 1 else 0 : Int)) = 0 :=
          Finset.sum_eq_zero (fun e he => ite_eq_right_iff.mpr (fun h => (hn e he h).elim))
        have hnon : 0 ≤ ∑ e ∈ S, (if v e = some x then 1 else 0 : Int) :=
          Finset.sum_nonneg (fun _ _ => by split <;> decide)
        omega
      obtain ⟨e, he, hue⟩ := hex
      have hh (j : V) := Finset.sum_erase_add S (fun e => delta (u e) (v e) (some j)) he
      have hres (j : V) : (∑ a ∈ S.erase e, delta (u a) (v a) (some j)) =
          if v e = some j then 1 else 0 := by
        have hz := h j
        have hy := hh j
        rw [hz] at hy
        unfold delta at hy
        rw [hue] at hy
        change (∑ a ∈ S.erase e, delta (u a) (v a) (some j)) + _ = _ at hy
        omega
      by_cases hv : v e = none
      · refine ⟨{e}, Finset.singleton_subset_iff.mpr he, ?_, ?_, ?_⟩
        · intro j; rw [Finset.sum_singleton]; simp [delta, hue, hv]
        · simp [hue]
        · exact le_trans (Finset.card_filter_le _ _) (by simp)
      obtain ⟨D,hD,hd,hu,ht⟩ := ih _ (Finset.erase_ssubset he) (v e) hres
      have heD : e ∉ D := fun hem => (Finset.mem_erase.mp (hD hem)).1 rfl
      refine ⟨insert e D, Finset.insert_subset he (hD.trans (Finset.erase_subset _ _)), ?_, ?_, ?_⟩
      · intro j
        rw [Finset.sum_insert heD, hd j]
        simp only [delta, hue]; omega
      · intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha
        · simp [hue]
        · exact hu _ ha
      · simpa [Finset.filter_insert, hv] using ht

theorem decompose {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    (u v : E → Option V) (S : Finset E)
    (h : ∀ j : V, (∑ e ∈ S, delta (u e) (v e) (some j)) = 0) :
    ∃ parts : Finset (Finset E),
      (∀ D ∈ parts, D ⊆ S ∧ (∀ j : V, (∑ e ∈ D, delta (u e) (v e) (some j)) = 0) ∧
        (D.filter (fun e => u e = none)).card ≤ 1 ∧ (D.filter (fun e => v e = none)).card ≤ 1) ∧
      (∀ D ∈ parts, ∀ F ∈ parts, D ≠ F → Disjoint D F) ∧
      ∀ e ∈ S, u e = none ∨ v e = none → ∃ D ∈ parts, e ∈ D := by
  classical
  induction S using Finset.strongInduction with
  | _ S ih =>
    by_cases hx : ∃ e ∈ S, u e = none
    · obtain ⟨e,he,hue⟩ := hx
      have hh (j : V) := Finset.sum_erase_add S (fun e => delta (u e) (v e) (some j)) he
      obtain ⟨D, hD, hd, hdu, hdv⟩ := trail u v (S.erase e) (v e) (by
        intro j
        have hz := hh j
        rw [h j] at hz
        change (∑ a ∈ S.erase e, delta (u a) (v a) (some j)) + ((if u e = some j then 1 else 0) - (if v e = some j then 1 else 0)) = 0 at hz
        rw [hue] at hz
        simp only [reduceCtorEq, ite_false, zero_sub] at hz
        omega)
      let A := insert e D
      have heD : e ∉ D := fun hem => (Finset.mem_erase.mp (hD hem)).1 rfl
      have ha : A ⊆ S := Finset.insert_subset he (hD.trans (Finset.erase_subset _ _))
      have bal (j : V) : (∑ a ∈ A, delta (u a) (v a) (some j)) = 0 := by
        rw [show A = insert e D from rfl, Finset.sum_insert heD, hd]
        simp [delta, hue]
      have hu : (A.filter (fun a => u a = none)).card ≤ 1 := by
        have hnone : D.filter (fun a => u a = none) = ∅ := Finset.filter_eq_empty_iff.mpr hdu
        simp [A, Finset.filter_insert, hue, hnone]
      have hv : (A.filter (fun a => v a = none)).card ≤ 1 := by
        by_cases hz : v e = none
        · simp only [hz, ite_true, Nat.le_zero] at hdv
          simp [A, Finset.filter_insert, hz, Finset.card_eq_zero.mp hdv]
        · simpa [A, Finset.filter_insert, hz] using (show (D.filter (fun a => v a = none)).card ≤ (if v e = none then 0 else 1) from hdv)
      have hss : S \ A ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun hh =>
        (Finset.mem_sdiff.mp (((hh.symm ▸ he) : e ∈ S \ A))).2 (Finset.mem_insert_self _ _)⟩
      obtain ⟨parts,hp,hdis,hcover⟩ := ih _ hss (by
        intro j
        have := Finset.sum_sdiff ha (f := fun a => delta (u a) (v a) (some j))
        rw [bal, h j] at this
        omega)
      refine ⟨insert A parts, ?_, ?_, ?_⟩
      · intro B hB
        rcases Finset.mem_insert.mp hB with rfl | hB
        · exact ⟨ha,bal,hu,hv⟩
        · exact ⟨(hp B hB).1.trans Finset.sdiff_subset, (hp B hB).2⟩
      · have sep (B) (hb : B ∈ parts) : Disjoint B A := Finset.disjoint_left.mpr
          (fun _ h => (Finset.mem_sdiff.mp ((hp B hb).1 h)).2)
        intro B hB C hC hne
        rcases Finset.mem_insert.mp hB with rfl | hB <;> rcases Finset.mem_insert.mp hC with rfl | hC
        · exact (hne rfl).elim
        · exact (sep _ hC).symm
        · exact sep _ hB
        · exact hdis _ hB _ hC hne
      · intro a haa hx
        by_cases hA : a ∈ A
        · exact ⟨_, Finset.mem_insert_self _ _, hA⟩
        · obtain ⟨B,hB,hb⟩ := hcover a (Finset.mem_sdiff.mpr ⟨haa,hA⟩) hx
          exact ⟨_,Finset.mem_insert_of_mem hB,hb⟩
    · refine ⟨∅, by simp, by simp, ?_⟩
      intro e he hu
      rcases hu with hu | hv
      · exact (hx ⟨e,he,hu⟩).elim
      · have hs (a : E) (ha : a ∈ S) : u a ≠ none := fun hh => hx ⟨a,ha,hh⟩
        have cnt (z : Option V) : (∑ j : V, (if z = some j then 1 else 0 : Int)) =
            if z = none then 0 else 1 := by cases z <;> simp
        have hh := Finset.sum_congr rfl (fun j (_ : j ∈ (Finset.univ : Finset V)) => h j)
        rw [Finset.sum_comm] at hh
        simp only [delta, Finset.sum_sub_distrib, cnt, Finset.sum_const_zero] at hh
        have nonneg (a : E) (ha : a ∈ S) : (0 : Int) ≤
            (if u a = none then 0 else 1) - (if v a = none then 0 else 1) := by
          simp only [hs a ha, ite_false]; split <;> decide
        rw [← Finset.sum_sub_distrib] at hh
        have hz := (Finset.sum_eq_zero_iff_of_nonneg nonneg).mp hh e he
        simp [hs _ he, hv] at hz

def patch {α : Type} [DecidableEq α] (X Y D : Finset α) := (X \ D) ∪ (Y ∩ D)

theorem patchSum {α : Type} [DecidableEq α] (X Y D : Finset α) (g : α → Int) :
    (∑ e ∈ patch X Y D, g e) = (∑ e ∈ X, g e) +
      ∑ e ∈ D, ((if e ∈ Y then g e else 0) - (if e ∈ X then g e else 0)) := by
  classical
  have hh := Finset.sum_sdiff (Finset.inter_subset_left (s₂ := D) : X ∩ D ⊆ X) (f := g)
  have hs : X \ (X ∩ D) = X \ D := by ext; simp
  rw [hs] at hh
  rw [patch, Finset.sum_union (by exact Finset.disjoint_left.mpr (fun _ ha hb =>
    (Finset.mem_sdiff.mp ha).2 (Finset.mem_inter.mp hb).2)), Finset.sum_sub_distrib]
  have he (A : Finset α) : (∑ x ∈ D, if x ∈ A then g x else 0) = ∑ x ∈ A ∩ D, g x := by
    rw [← Finset.sum_filter]
    congr 1
    ext; simp [and_comm]
  rw [he, he]; omega

theorem combine {α β : Type} [DecidableEq α] [DecidableEq β] [Fintype β]
    (X Y S : Finset α) (key : β → α) (hk : Function.Injective key)
    (parts : Finset (Finset α)) (dis : ∀ D ∈ parts, ∀ B ∈ parts, D ≠ B → Disjoint D B)
    (sep : ∀ D ∈ parts, D ⊆ S ∧ (∀ e ∈ D, ∀ f ∈ D, e ∈ X → f ∈ X →
      e ∈ Set.range key → f ∈ Set.range key → e = f) ∧
      (∀ e ∈ D, ∀ f ∈ D, e ∈ Y → f ∈ Y → e ∈ Set.range key → f ∈ Set.range key → e = f))
    (hs : ∀ e, e ∈ S ↔ (e ∈ X ∧ e ∉ Y) ∨ (e ∈ Y ∧ e ∉ X))
    (cov : ∀ i, key i ∈ S → ∃ D ∈ parts, key i ∈ D)
    (ok : Finset β → Prop)
    (works : ∀ J ⊆ parts, ok (Finset.univ.filter (fun i => key i ∈ patch X Y (J.biUnion id)))) :
    let F := Finset.univ.filter (fun i => key i ∈ X)
    let G := Finset.univ.filter (fun i => key i ∈ Y)
    let diff := fun (A B : Finset β) => (A \ B) ∪ (B \ A)
    ∃ blocks : Finset (Finset β),
      (∀ D ∈ blocks, D.Nonempty ∧ (D ∩ F).card ≤ 1 ∧ (D ∩ G).card ≤ 1) ∧
      (∀ D ∈ blocks, ∀ E ∈ blocks, D ≠ E → Disjoint D E) ∧
      blocks.biUnion id = diff F G ∧
      ∀ J ⊆ blocks, ok (diff F (J.biUnion id)) := by
  classical
  let pr := fun (D : Finset α) => Finset.univ.filter (fun i => key i ∈ D)
  let blocks := (parts.image pr).filter Finset.Nonempty
  have mem (D : Finset β) : D ∈ blocks ↔ (∃ T ∈ parts, pr T = D) ∧ D.Nonempty := by simp [blocks]
  refine ⟨blocks, ?_, ?_, ?_, ?_⟩
  · intro D hD
    obtain ⟨⟨T,ht,rfl⟩,hn⟩ := (mem D).mp hD
    refine ⟨hn, Finset.card_le_one.mpr ?_, Finset.card_le_one.mpr ?_⟩
    · intro a ha b hb
      simp [pr] at ha hb
      exact hk ((sep T ht).2.1 _ ha.1 _ hb.1 ha.2 hb.2 ⟨_,rfl⟩ ⟨_,rfl⟩)
    · intro a ha b hb
      simp [pr] at ha hb
      exact hk ((sep T ht).2.2 _ ha.1 _ hb.1 ha.2 hb.2 ⟨_,rfl⟩ ⟨_,rfl⟩)
  · intro D hd E he hne
    obtain ⟨⟨T, ht,rfl⟩,_⟩ := (mem D).mp hd
    obtain ⟨⟨U, hu,rfl⟩,_⟩ := (mem E).mp he
    exact Finset.disjoint_left.mpr (fun x hx hy => Finset.disjoint_left.mp
      (dis T ht U hu (fun h => hne (congrArg pr h))) (by simpa [pr] using hx : key x ∈ T)
      (by simpa [pr] using hy))
  · ext x
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_univ, true_and]
    rw [← hs]
    constructor
    · rintro ⟨D,hd,hx⟩
      obtain ⟨⟨T,ht,rfl⟩,_⟩ := (mem D).mp hd
      exact (sep T ht).1 (by simpa [pr] using hx)
    · intro hx
      obtain ⟨T,ht,hxt⟩ := cov x hx
      have hy : x ∈ pr T := by simpa [pr] using hxt
      exact ⟨_, (mem _).mpr ⟨⟨_,ht,rfl⟩,_,hy⟩, hy⟩
  · intro J hJ
    let I := parts.filter (fun D => pr D ∈ J)
    have hI : I ⊆ parts := Finset.filter_subset _ _
    have he (x) : key x ∈ I.biUnion id ↔ x ∈ J.biUnion id := by
      simp only [Finset.mem_biUnion, id_eq]
      constructor
      · rintro ⟨T,hT,hx⟩
        exact ⟨_,(Finset.mem_filter.mp hT).2, by simpa [pr] using hx⟩
      · rintro ⟨D,hD,hx⟩
        obtain ⟨⟨T,ht,rfl⟩,_⟩ := (mem D).mp (hJ hD)
        exact ⟨_,Finset.mem_filter.mpr ⟨ht,hD⟩,by simpa [pr] using hx⟩
    convert works I hI using 1
    ext x
    have hz : x ∈ J.biUnion id → key x ∈ S := by
      intro h
      obtain ⟨D,hd,hx⟩ := Finset.mem_biUnion.mp ((he x).mpr h)
      exact (sep D (hI hd)).1 hx
    simp only [patch, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter,
      Finset.mem_filter, Finset.mem_univ, true_and, he]
    rw [hs] at hz
    tauto

theorem patchBoth {E : Type} [DecidableEq E] (X Y D : Finset E) (g : E → Int) :
    (∑ e ∈ patch X Y D, g e) + (∑ e ∈ patch Y X D, g e) =
      (∑ e ∈ X, g e) + (∑ e ∈ Y, g e) := by
  rw [patchSum, patchSum]
  simp only [Finset.sum_sub_distrib]
  omega

theorem network {V E β : Type} [Fintype V] [Fintype β] [DecidableEq V] [DecidableEq E]
    [DecidableEq β] (u v : E → Option V) (g : E → Int) (supply : V → Int)
    (key : β → E) (hk : Function.Injective key) (ht : ∀ x, v (key x) = none)
    (X Y : Finset E) (c : Int)
    (legal : Finset E → Prop)
    (hl : ∀ T, legal T ↔ ∀ j : V, (∑ e ∈ T, delta (u e) (v e) (some j)) = supply j)
    (low : ∀ T, legal T → c ≤ ∑ e ∈ T, g e) (hx : legal X) (hy : legal Y)
    (cx : (∑ e ∈ X, g e) = c) (cy : (∑ e ∈ Y, g e) = c) :
    let F := Finset.univ.filter (fun i => key i ∈ X)
    let G := Finset.univ.filter (fun i => key i ∈ Y)
    let diff := fun (A B : Finset β) => (A \ B) ∪ (B \ A)
    ∃ blocks : Finset (Finset β),
      (∀ D ∈ blocks, D.Nonempty ∧ (D ∩ F).card ≤ 1 ∧ (D ∩ G).card ≤ 1) ∧
      (∀ D ∈ blocks, ∀ E ∈ blocks, D ≠ E → Disjoint D E) ∧
      blocks.biUnion id = diff F G ∧
      ∀ J ⊆ blocks, ∃ T, legal T ∧ (∑ e ∈ T, g e) = c ∧
        Finset.univ.filter (fun i => key i ∈ T) = diff F (J.biUnion id) := by
  classical
  let S := (X \ Y) ∪ (Y \ X)
  have hs (e) : e ∈ S ↔ (e ∈ X ∧ e ∉ Y) ∨ (e ∈ Y ∧ e ∉ X) := by simp [S]
  let a := fun e => if e ∈ X then v e else u e
  let b := fun e => if e ∈ X then u e else v e
  let f := fun j e => delta (u e) (v e) (some j)
  have transfer (D) (hd : D ⊆ S) (j : V) :
      (∑ e ∈ patch X Y D, f j e) = (∑ e ∈ X, f j e) + ∑ e ∈ D, delta (a e) (b e) (some j) := by
    rw [patchSum]; congr 1
    apply Finset.sum_congr rfl
    intro e he
    rcases (hs _).mp (hd he) with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · simp [a,b,h₁,h₂,f,delta]
    · simp [a,b,h₁,h₂,f]
  have heq : patch X Y S = Y := by ext; simp [patch,S]; tauto
  obtain ⟨parts,hp,hd,hc⟩ := decompose a b S (by
    intro j
    have hh := transfer S (by rfl) j
    rw [heq] at hh
    have h₁ := (hl X).mp hx j
    have h₂ := (hl Y).mp hy j
    change (∑ e ∈ X, f j e) = _ at h₁
    change (∑ e ∈ Y, f j e) = _ at h₂
    omega)
  refine combine X Y S key hk parts hd ?_ hs ?_ (fun Z => ∃ T, legal T ∧
    (∑ e ∈ T, g e) = c ∧ Finset.univ.filter (fun i => key i ∈ T) = Z) ?_
  · intro D hD
    obtain ⟨hDS,_,ha,hb⟩ := hp D hD
    refine ⟨hDS,?_,?_⟩
    · rintro e he f hf hex hfx ⟨i,rfl⟩ ⟨j,rfl⟩
      apply Finset.card_le_one.mp ha
      · simp [he,a,hex,ht]
      · simp [hf,a,hfx,ht]
    · rintro e he f hf hey hfy ⟨i,rfl⟩ ⟨j,rfl⟩
      have hi := (hs _).mp (hDS he)
      have hj := (hs _).mp (hDS hf)
      apply Finset.card_le_one.mp hb
      · simp [he,b,show key i ∉ X by tauto,ht]
      · simp [hf,b,show key j ∉ X by tauto,ht]
  · intro i hi
    apply hc _ hi
    by_cases hh : key i ∈ X
    · exact Or.inl (by simp [a,hh,ht])
    · exact Or.inr (by simp [b,hh,ht])
  · intro J hJ
    let D := J.biUnion id
    have hDS : D ⊆ S := by
      intro e he
      obtain ⟨T,hT,ht⟩ := Finset.mem_biUnion.mp he
      exact (hp _ (hJ hT)).1 ht
    have forward : legal (patch X Y D) := by
      apply (hl _).mpr
      intro j
      have hh := transfer D hDS j
      have hz : (∑ e ∈ D, delta (a e) (b e) (some j)) = 0 := by
        rw [show D = J.biUnion id from rfl, Finset.sum_biUnion (t := id) (fun B hb C hc hne =>
          hd _ (hJ hb) _ (hJ hc) hne)]
        exact Finset.sum_eq_zero (fun T ht => (hp _ (hJ ht)).2.1 j)
      rw [hz, add_zero] at hh
      exact hh.trans ((hl X).mp hx j)
    have back : legal (patch Y X D) := by
      apply (hl _).mpr
      intro j
      have hh := patchBoth X Y D (f j)
      have h₁ := (hl _).mp forward j
      have h₂ := (hl _).mp hx j
      have h₃ := (hl _).mp hy j
      change (∑ e ∈ patch X Y D, f j e) = _ at h₁
      change (∑ e ∈ X, f j e) = _ at h₂
      change (∑ e ∈ Y, f j e) = _ at h₃
      change (∑ e ∈ patch Y X D, f j e) = _
      omega
    refine ⟨patch X Y D, forward, ?_, rfl⟩
    have h₁ := low _ forward
    have h₂ := low _ back
    have h₃ := patchBoth X Y D g
    omega

end PEqualNP.Outside.L_lib_2746_aux

theorem PEqualNP.Outside.L_lib_2746 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n h v a : Nat), let P := Sum (Fin n) (Fin h)
  ∀ (tail head : Fin a → Fin v) (port : P → Fin v) (supply : Fin v → Int) (w : Fin a → Int) (price : P → Int),
    let flow := fun (F : Finset (Fin a)) (T : Finset P) =>
      ∀ j : Fin v,
        ((F.filter (fun e => tail e = j)).card : Int) + ((T.filter (fun i => port i = j)).card : Int) =
        ((F.filter (fun e => head e = j)).card : Int) + supply j
    let cost := fun (F : Finset (Fin a)) (T : Finset P) => (∑ e ∈ F, w e) + ∑ i ∈ T, price i
    let vis := fun (T : Finset P) => (Finset.univ : Finset (Fin n)).filter (fun i => Sum.inl i ∈ T)
    let diff := fun (X Y : Finset (Fin n)) => (X \ Y) ∪ (Y \ X)
    ∀ c : Int, (∀ F T, flow F T → c ≤ cost F T) →
      let ok := fun (X : Finset (Fin n)) =>
        ∃ F T, flow F T ∧ cost F T = c ∧ vis T = X
      ∀ X Y : Finset (Fin n), ok X → ok Y →
        ∃ blocks : Finset (Finset (Fin n)),
          (∀ D ∈ blocks, D.Nonempty ∧ (D ∩ X).card ≤ 1 ∧ (D ∩ Y).card ≤ 1) ∧
          (∀ D ∈ blocks, ∀ E ∈ blocks, D ≠ E → Disjoint D E) ∧
          blocks.biUnion id = diff X Y ∧
          ∀ J : Finset (Finset (Fin n)), J ⊆ blocks → ok (diff X (J.biUnion id)) := by
  classical
  intro n h v a P tail head port supply w price flow cost vis diff c low ok X Y hx hy
  let _ : DecidableEq (Fin n) := fun _ _ => Classical.propDecidable _
  obtain ⟨F,T,hFT,cFT,rfl⟩ := hx
  obtain ⟨G,U,hGU,cGU,rfl⟩ := hy
  let E := Fin a ⊕ P
  let u : E → Option (Fin v) := Sum.elim (fun e => some (tail e)) (fun i => some (port i))
  let v' : E → Option (Fin v) := Sum.elim (fun e => some (head e)) (fun _ => none)
  let g : E → Int := Sum.elim w price
  let key : Fin n → E := fun i => Sum.inr (Sum.inl i)
  let legal := fun D : Finset E => flow D.toLeft D.toRight
  have recomb (D : Finset E) : D.toLeft.disjSum D.toRight = D := by ext x; cases x <;> simp
  have priceEq (D : Finset E) : (∑ e ∈ D, g e) = cost D.toLeft D.toRight := by
    conv_lhs => rw [← recomb D, Finset.sum_disjSum]
    rfl
  have eqflow (D : Finset E) : legal D ↔ ∀ j : Fin v,
      (∑ e ∈ D, PEqualNP.Outside.L_lib_2746_aux.delta (u e) (v' e) (some j)) = supply j := by
    conv_rhs => intro j; lhs; rw [← recomb D, Finset.sum_disjSum]
    dsimp only [legal,flow]
    apply forall_congr'
    intro j
    simp [PEqualNP.Outside.L_lib_2746_aux.delta, u, v', Finset.sum_sub_distrib]
    have ar (a b c d : Int) : a+b = c+d ↔ a-c+b = d := by omega
    rw [ar]
    congr! 12
  have hkey : Function.Injective key := fun i j h => Sum.inl.inj (Sum.inr.inj h)
  have pr (D : Finset E) : Finset.univ.filter (fun i => key i ∈ D) = vis D.toRight := by
    ext i
    simp [vis,key]
  obtain ⟨blocks,h₁,h₂,h₃,h₄⟩ := PEqualNP.Outside.L_lib_2746_aux.network u v' g supply key hkey
    (fun _ => rfl) (F.disjSum T) (G.disjSum U) c legal eqflow
    (fun D h => (priceEq D).symm ▸ low _ _ h)
    (by simpa [legal] using hFT) (by simpa [legal] using hGU)
    (by simpa only [priceEq,Finset.toLeft_disjSum,Finset.toRight_disjSum] using cFT)
    (by simpa only [priceEq,Finset.toLeft_disjSum,Finset.toRight_disjSum] using cGU)
  simp only [pr,Finset.toRight_disjSum] at h₁ h₃ h₄
  refine ⟨blocks,h₁,h₂,h₃,?_⟩
  intro J hJ
  obtain ⟨D,hd,hc,he⟩ := h₄ J hJ
  exact ⟨D.toLeft,D.toRight,hd,(priceEq D).symm.trans hc,he⟩
