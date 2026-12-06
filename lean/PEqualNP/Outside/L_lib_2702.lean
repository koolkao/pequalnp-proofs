import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2702_aux

open Module

theorem pad {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (m : Nat) (hm : m ≤ finrank K V) (U : Submodule K V) (hu : finrank K U ≤ m) :
    ∃ T : Submodule K V, U ≤ T ∧ finrank K T = m := by
  induction k : m - finrank K U using Nat.strong_induction_on generalizing U with
  | ind k ih =>
    by_cases he : finrank K U = m
    · exact ⟨U, le_rfl, he⟩
    have htop : U < ⊤ := lt_top_iff_ne_top.mpr (fun e => by subst U; rw [finrank_top] at hu he; omega)
    obtain ⟨v, _, hv⟩ := IsConcreteLE.exists_of_lt htop
    have hs := Submodule.finrank_sup_span_singleton hv
    obtain ⟨T, hT, hdim⟩ := ih (m - finrank K ↥(U ⊔ K ∙ v)) (by omega)
      (U ⊔ K ∙ v) (by omega) rfl
    exact ⟨T, le_trans le_sup_left hT, hdim⟩

theorem packing {ι β : Type} [DecidableEq ι] [DecidableEq β]
    (w : ι → Nat) (A : Finset ι → Finset β → Prop) (S : Finset ι) (U : Finset β)
    (single : ∀ i ∈ S, ∃ F, A {i} F)
    (merge : ∀ G ⊆ S, ∀ H ⊆ S, Disjoint G H → ∀ F T,
      A G F → A H T → ¬ Disjoint F T → ∃ B, A (G ∪ H) B)
    (size : ∀ G ⊆ S, ∀ F, A G F → (∑ i ∈ G, w i) ≤ F.card)
    (inside : ∀ G ⊆ S, G.Nonempty → ∀ F, A G F → F ⊆ U) :
    (∑ i ∈ S, w i) ≤ U.card := by
  classical
  induction S using Finset.strongInduction generalizing U with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he | ⟨i, hi⟩
    · simp [he]
    let groups := S.powerset.filter (fun G => ∃ F, A G F)
    obtain ⟨F, hF⟩ := single i hi
    have his : {i} ∈ groups := by simpa [groups] using And.intro hi (Exists.intro F hF)
    obtain ⟨G, hG, hmax⟩ := groups.exists_max_image Finset.card ⟨_, his⟩
    obtain ⟨hGS, B, hB⟩ : G ⊆ S ∧ ∃ B, A G B := by simpa [groups] using hG
    have hpos := hmax _ his
    have hss : S \ G ⊂ S := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨Finset.sdiff_subset, ?_⟩
      intro e
      have hh := Finset.card_sdiff_of_subset hGS
      have heq := congrArg Finset.card e
      have := Finset.card_le_card hGS
      rw [Finset.card_singleton] at hpos
      omega
    have hsub : S \ G ⊆ S := Finset.sdiff_subset
    have hrest := ih _ hss (U \ B) (fun i hi => single i (hsub hi))
      (fun H hH J hJ => merge H (hH.trans hsub) J (hJ.trans hsub))
      (fun H hH => size H (hH.trans hsub)) (by
        intro H hH hne T hT x hx
        refine Finset.mem_sdiff.mpr ⟨inside H (hH.trans hsub) hne T hT hx, ?_⟩
        intro hxb
        have hd : Disjoint G H := Finset.disjoint_left.mpr (fun y hy hy' =>
          (Finset.mem_sdiff.mp (hH hy')).2 hy)
        obtain ⟨D, hD⟩ := merge G hGS H (hH.trans hsub) hd B T hB hT
          (fun d => Finset.disjoint_left.mp d hxb hx)
        have hg : G ∪ H ∈ groups := by
          simpa [groups] using And.intro (Finset.union_subset hGS (hH.trans hsub)) (Exists.intro D hD)
        have := hmax _ hg
        rw [Finset.card_union_of_disjoint hd] at this
        have := Finset.card_pos.mpr hne
        omega)
    have hs := size G hGS B hB
    have he := Finset.sum_sdiff hGS (f := w)
    have hnG : G.Nonempty := Finset.card_pos.mp (by simpa using hpos)
    have hu := Finset.card_sdiff_of_subset (inside G hGS hnG B hB)
    have := Finset.card_le_card (inside G hGS hnG B hB)
    omega

theorem outsideCard {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Fintype V] (F U : Submodule K V) (h : F ≤ U) :
    letI := Classical.propDecidable
    (Finset.univ.filter (fun x : V => x ∈ U ∧ x ∉ F)).card =
      Fintype.card K ^ finrank K U - Fintype.card K ^ finrank K F := by
  classical
  have count (T : Submodule K V) :
      (Finset.univ.filter (fun x : V => x ∈ T)).card = Fintype.card K ^ finrank K T := by
    rw [← Fintype.card_subtype]
    exact Module.card_eq_pow_finrank
  rw [← count U, ← count F, ← Finset.card_sdiff_of_subset (show
    Finset.univ.filter (fun x : V => x ∈ F) ⊆ Finset.univ.filter (fun x : V => x ∈ U) from
      fun x hx => by simpa using h (by simpa using hx : x ∈ F))]
  congr 1
  ext x
  simp

theorem geomLower (q d : Nat) (hq : 1 < q) :
    (1+d*q)*(q-1)+1 ≤ q^(d+1) := by
  induction d with
  | zero => simp; omega
  | succ d ih =>
    rw [pow_succ]
    have hp := Nat.le_pow (a := q) (by omega : 0 < d+1)
    have he : q-1+1 = q := by omega
    have hh : q*(q-1) ≤ q^(d+1)*(q-1) := Nat.mul_le_mul_right _ hp
    nlinarith [Nat.mul_add (q^(d+1)) (q-1) 1]

theorem rankBound {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {n r t : Nat} (P : Fin n → V) (H : Fin t → Bool → V)
    (hyp : ∀ I : Finset (Fin n), I.card = r → ∃ y : Fin t → Bool,
      LinearIndependent K (Sum.elim (fun i : ↥I => P i.val) (fun j : Fin t => H j (y j))))
    (I : Finset (Fin n)) (hi : I.card = r) (J : Finset (Fin t)) (T : Submodule K V)
    (pIn : ∀ i ∈ I, P i ∈ T) (hIn : ∀ j ∈ J, ∀ b, H j b ∈ T) :
    r+J.card ≤ finrank K T := by
  classical
  obtain ⟨y, hy⟩ := hyp I hi
  let f : ↥I ⊕ ↥J → T := Sum.elim (fun i => ⟨P i, pIn _ i.2⟩)
    (fun j => ⟨H j (y j), hIn _ j.2 _⟩)
  have hf : LinearIndependent K f := by
    apply LinearIndependent.of_comp T.subtype
    convert hy.comp (Sum.map id Subtype.val : ↥I ⊕ ↥J → ↥I ⊕ Fin t)
      (Sum.map_injective.mpr ⟨Function.injective_id, Subtype.val_injective⟩) using 1
    ext z
    cases z <;> rfl
  simpa [hi] using hf.fintype_card_le_finrank

theorem growOne {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (F : Submodule K V) (x : V) : finrank K ↥(F ⊔ K ∙ x) ≤ finrank K F + 1 := by
  by_cases hx : x ∈ F
  · rw [sup_eq_left.mpr (Submodule.span_le.mpr (by simpa using hx))]
    omega
  · rw [Submodule.finrank_sup_span_singleton hx]

theorem bound :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (K : Type) [Field K] [Fintype K] (n r t : Nat), 2 ≤ r → r ≤ n →
  ∀ (P : Fin n → Fin (r+t) → K) (H : Fin t → Bool → Fin (r+t) → K),
    (∀ I : Finset (Fin n), I.card = r → ∃ y : Fin t → Bool,
      LinearIndependent K (Sum.elim (fun i : ↥I => P i.val) (fun j : Fin t => H j (y j)))) →
    n-r+2 + t * Fintype.card K ≤ ∑ j ∈ Finset.range (t+2), (Fintype.card K)^j := by
  classical
  intro K _ _ n r t hr hn P H hyp
  let V := Fin (r+t) → K
  let q := Fintype.card K
  let d := r-2
  have hdr : d+2 = r := by dsimp [d]; omega
  have hdv : finrank K V = r+t := by simp [V]
  obtain ⟨D, _, hD⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
    (n := d) (by simp; omega)
  let F₀ := Submodule.span K (Set.range (fun i : ↥D => P i))
  have h₀ : finrank K F₀ ≤ d := by simpa [hD, F₀, Set.finrank] using finrank_range_le_card (R := K) (fun i : ↥D => P i)
  obtain ⟨F, hFF, hf⟩ := pad d (by omega : d ≤ finrank K V) F₀ h₀
  have hDP (i) (hi : i ∈ D) : P i ∈ F := hFF (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
  let S := (Finset.univ \ D).disjSum (Finset.univ : Finset (Fin t))
  let outer := fun T : Submodule K V => Finset.univ.filter (fun v => v ∈ T ∧ v ∉ F)
  let A := fun (G : Finset (Fin n ⊕ Fin t)) (B : Finset V) => ∃ T : Submodule K V,
    F ≤ T ∧ finrank K T = d+1+G.toRight.card ∧
    (∀ i ∈ G.toLeft, P i ∈ T) ∧ (∀ j ∈ G.toRight, ∀ b, H j b ∈ T) ∧ B = outer T
  let scale := q^d*(q-1)
  let w := Sum.elim (fun _ : Fin n => scale) (fun _ : Fin t => q*scale)
  have hq : 1 < q := Fintype.one_lt_card
  have hp : 0 < scale := Nat.mul_pos (pow_pos (by omega) _) (by omega)
  have res := packing w A S (outer ⊤) (by
    intro i _
    cases i with
    | inl i =>
      have hleft : ({Sum.inl i} : Finset (Fin n ⊕ Fin t)).toLeft = {i} := by ext; simp
      have hright : ({Sum.inl i} : Finset (Fin n ⊕ Fin t)).toRight = ∅ := by ext; simp
      obtain ⟨T, hT, ht⟩ := pad (d+1) (by omega : d+1 ≤ finrank K V) (F ⊔ K ∙ P i)
        (by simpa [hf] using growOne F (P i))
      refine ⟨outer T, T, le_trans le_sup_left hT, ?_, ?_, ?_, rfl⟩
      · simpa [hright] using ht
      · simpa [hleft] using hT (Submodule.mem_sup_right (Submodule.mem_span_singleton_self (P i)) : P i ∈ F ⊔ K ∙ P i)
      · simp
    | inr j =>
      have hright : ({Sum.inr j} : Finset (Fin n ⊕ Fin t)).toRight = {j} := by ext; simp
      let M := F ⊔ K ∙ H j false
      let U := M ⊔ K ∙ H j true
      have h₁ := growOne F (H j false)
      have h₂ := growOne M (H j true)
      obtain ⟨T, hT, ht⟩ := pad (d+2) (by omega : d+2 ≤ finrank K V) U (by
        change finrank K M ≤ _ at h₁; change finrank K U ≤ _ at h₂; omega)
      refine ⟨outer T, T, le_trans (le_trans le_sup_left le_sup_left) hT, ?_, ?_, ?_, rfl⟩
      · simpa [hright, Nat.add_assoc] using ht
      · simp
      · simp only [hright, Finset.mem_singleton, forall_eq]
        intro b
        cases b
        · exact hT (Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _ ) : H j false ∈ M) : H j false ∈ U)
        · exact hT (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _) : H j true ∈ U)) (by
    rintro G _ J _ hd B C ⟨T, hT, ht, htp, hth, rfl⟩ ⟨U, hU, hu, hup, huh, rfl⟩ hnd
    obtain ⟨v, hv, hv'⟩ := Finset.not_disjoint_iff.mp hnd
    have hvT : v ∈ T ∧ v ∉ F := by simpa [outer] using hv
    have hvU : v ∈ U ∧ v ∉ F := by simpa [outer] using hv'
    have hh := Submodule.finrank_mono (show F ⊔ K ∙ v ≤ T ⊓ U from sup_le (le_inf hT hU)
      (Submodule.span_le.mpr (by simpa using (show v ∈ T ⊓ U from ⟨hvT.1,hvU.1⟩))))
    rw [Submodule.finrank_sup_span_singleton hvT.2, hf] at hh
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq T U
    have hd' : Disjoint G.toRight J.toRight := Finset.disjoint_left.mpr (fun _ ha hb =>
      Finset.disjoint_left.mp hd (Finset.mem_toRight.mp ha) (Finset.mem_toRight.mp hb))
    have hj : (G ∪ J).toRight.card = G.toRight.card + J.toRight.card := by
      rw [Finset.toRight_union, Finset.card_union_of_disjoint hd']
    have hc := Finset.card_le_univ (G ∪ J).toRight
    simp only [Fintype.card_fin] at hc
    obtain ⟨M, hm, hM⟩ := pad (d+1+(G ∪ J).toRight.card) (by omega : _ ≤ finrank K V)
      (T ⊔ U) (by omega)
    refine ⟨outer M, M, le_trans (le_trans hT le_sup_left) hm, hM, ?_, ?_, rfl⟩
    · intro i hi
      rw [Finset.toLeft_union, Finset.mem_union] at hi
      rcases hi with ha | hb
      · exact hm (Submodule.mem_sup_left (htp i ha) : P i ∈ T ⊔ U)
      · exact hm (Submodule.mem_sup_right (hup i hb) : P i ∈ T ⊔ U)
    · intro j hj b
      rw [Finset.toRight_union, Finset.mem_union] at hj
      rcases hj with ha | hb
      · exact hm (Submodule.mem_sup_left (hth j ha b) : H j b ∈ T ⊔ U)
      · exact hm (Submodule.mem_sup_right (huh j hb b) : H j b ∈ T ⊔ U)) (by
    rintro G hG B ⟨T,hT,ht,htp,hth,rfl⟩
    have hl : G.toLeft.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      by_contra hab
      have hmiss (i) (hi : i ∈ G.toLeft) : i ∉ D := by
        simpa [S] using hG (Finset.mem_toLeft.mp hi)
      have hi : (insert a (insert b D)).card = r := by
        rw [Finset.card_insert_of_notMem (by simp [hab, hmiss a ha]), Finset.card_insert_of_notMem (hmiss b hb), hD]
        omega
      have hh := rankBound P H hyp _ hi G.toRight T (by
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact htp _ ha
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact htp _ hb
        exact hT (hDP _ hi)) hth
      rw [ht] at hh
      omega
    have he : G.toLeft.disjSum G.toRight = G := by ext x; cases x <;> simp
    have hsum : (∑ i ∈ G, w i) = G.toLeft.card*scale + G.toRight.card*(q*scale) := by
      conv_lhs => rw [← he, Finset.sum_disjSum]
      simp [w]
    have hc := outsideCard F T hT
    have hc' : (outer T).card = _ := (show (outer T).card = _ from by congr 1; ext x; simp [outer]).trans hc
    rw [ht, hf] at hc'
    have hg := geomLower q G.toRight.card hq
    have hz := Nat.mul_le_mul_left (q^d) hg
    rw [hsum, hc']
    change _ ≤ q^(d+1+G.toRight.card)-q^d
    rw [show d+1+G.toRight.card=d+(G.toRight.card+1) by omega, pow_add]
    have hs := Nat.mul_le_mul_right scale hl
    apply Nat.le_sub_of_add_le
    dsimp [scale] at hs ⊢
    nlinarith only [hs, hz]) (by
    rintro G _ _ B ⟨T,_,_,_,_,rfl⟩ x hx
    simpa [outer] using (Finset.mem_filter.mp hx).2.2)
  change (∑ i ∈ (Finset.univ \ D).disjSum Finset.univ, w i) ≤ (outer ⊤).card at res
  rw [Finset.sum_disjSum] at res
  have hsize : (Finset.univ \ D).card = n-d := by simp [Finset.card_sdiff_of_subset, hD]
  simp [w, hsize] at res
  have hc := outsideCard F (⊤ : Submodule K V) le_top
  have hcc : (outer ⊤).card = _ := (show (outer ⊤).card = _ from by congr 1; ext x; simp [outer]).trans hc
  rw [finrank_top, hdv, hf] at hcc
  have he := geom_sum_mul_add (q-1) (t+2)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ q)] at he
  have : q^(r+t) = q^d*q^(t+2) := by rw [← pow_add]; congr 1; omega
  have hn' : n-d=n-r+2 := by omega
  change (n-d)*scale+t*(q*scale) ≤ (outer ⊤).card at res
  rw [hcc] at res
  change (n-d)*scale+t*(q*scale) ≤ q^(r+t)-q^d at res
  rw [this, ← he] at res
  have heq : q^d*((∑ i ∈ Finset.range (t+2), q^i)*(q-1)+1)-q^d =
      (∑ i ∈ Finset.range (t+2), q^i)*scale := by
    rw [Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel]
    dsimp [scale]; ring
  rw [heq, hn', ← Nat.mul_assoc t q scale, ← Nat.add_mul] at res
  exact Nat.le_of_mul_le_mul_right res hp

end PEqualNP.Outside.L_lib_2702_aux

theorem PEqualNP.Outside.L_lib_2702 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (K : Type) [Field K] [Fintype K] (n r t : Nat), 2 ≤ r → r ≤ n →
  ∀ (P : Fin n → Fin (r+t) → K) (H : Fin t → Bool → Fin (r+t) → K),
    (∀ I : Finset (Fin n), I.card = r → ∃ y : Fin t → Bool,
      LinearIndependent K (Sum.elim (fun i : ↥I => P i.val) (fun j : Fin t => H j (y j)))) →
    n-r+2 + t * Fintype.card K ≤ ∑ j ∈ Finset.range (t+2), (Fintype.card K)^j := by
  exact PEqualNP.Outside.L_lib_2702_aux.bound
