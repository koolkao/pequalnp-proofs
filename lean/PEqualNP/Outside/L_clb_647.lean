import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_647

private theorem fresh {q n : ℕ} (S T : Finset (Fin q)) (y : Fin q → Fin n)
    (hT : T ⊆ S) (h : (T.image y).card + (S.card - T.card) ≤ n) :
    ∃ f : Fin q → Fin n, (∀ i ∈ T, f i = y i) ∧
      ∀ i ∈ S, ∀ j ∈ S, f i = f j → i = j ∨ (i ∈ T ∧ j ∈ T) := by
  classical
  let D := S \ T
  let C := (T.image y)ᶜ
  have hc : Fintype.card D ≤ Fintype.card C := by
    simp only [D, C, Fintype.card_coe, Finset.card_compl, Fintype.card_fin,
      Finset.card_sdiff_of_subset hT]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let f (i : Fin q) : Fin n := if hi : i ∈ D then (e ⟨i, hi⟩).val else y i
  have agree (i) (hi : i ∈ T) : f i = y i := by simp [f, D, hi]
  have sep (i j) (hi : i ∈ D) (hj : j ∈ T) : f i ≠ f j := by
    rw [agree j hj]
    intro he
    have hm := Finset.mem_image_of_mem y hj
    rw [← he] at hm
    have hn := (e ⟨i, hi⟩).property
    exact (Finset.mem_compl.mp hn) (by simpa [f, hi] using hm)
  refine ⟨f, agree, ?_⟩
  intro i hi j hj he
  by_cases hit : i ∈ T
  · by_cases hjt : j ∈ T
    · exact Or.inr ⟨hit, hjt⟩
    · exact (sep j i (Finset.mem_sdiff.mpr ⟨hj, hjt⟩) hit he.symm).elim
  · have hid : i ∈ D := Finset.mem_sdiff.mpr ⟨hi, hit⟩
    by_cases hjt : j ∈ T
    · exact (sep i j hid hjt he).elim
    · have hjd : j ∈ D := Finset.mem_sdiff.mpr ⟨hj, hjt⟩
      have eqv : e ⟨i, hid⟩ = e ⟨j, hjd⟩ := Subtype.ext (by simpa [f, hid, hjd] using he)
      exact Or.inl (congrArg Subtype.val (e.injective eqv))

private theorem binary (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem sum_rep {α : Type} {d : ℕ} (v : α → Fin d → ZMod 2) (s : Set α)
    (t : Fin d → ZMod 2) (ht : t ∈ Submodule.span (ZMod 2) (v '' s)) :
    ∃ A : Finset α, (∀ e ∈ A, e ∈ s) ∧ ∑ e ∈ A, v e = t := by
  classical
  obtain ⟨B, hB, a, ha⟩ := (Submodule.mem_span_image_iff_exists_fun (ZMod 2)).mp ht
  let C := Finset.univ.filter (fun i : B => a i = 1)
  refine ⟨C.map (Function.Embedding.subtype _), ?_, ?_⟩
  · intro e he
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp he
    exact hB i.property
  · rw [Finset.sum_map]
    change ∑ i ∈ C, v i.val = t
    rw [← ha, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    rcases binary (a i) with h | h <;> simp [h]

private lemma extendColor {q c : ℕ} {T K : Finset (Fin q)} (y : Fin q → Fin c)
    (hy : Set.InjOn y T) (ht : T ⊆ K) (hc : K.card ≤ c) :
    ∃ f : Fin q → Fin c, (∀ i ∈ T, f i = y i) ∧ Set.InjOn f K := by
  obtain ⟨f, h, h'⟩ := fresh K T y ht (by
    rw [Finset.card_image_of_injOn hy]
    have := Finset.card_le_card ht
    omega)
  refine ⟨f, h, fun i hi j hj he => ?_⟩
  rcases h' i hi j hj he with e | ⟨ha, hb⟩
  · exact e
  · exact hy ha hb (by rwa [← h i ha, ← h j hb])

variable {q k a d : ℕ}
private abbrev Rows (lab : Fin a → Fin q × Fin q) (K : Finset (Fin q)) :=
  {j : Fin a | (lab j).1 ∈ K ∧ (lab j).2 ∈ K ∧ (lab j).1 ≠ (lab j).2}
private abbrev Acc (w : Fin a → Fin d → ZMod 2) (t : Fin d → ZMod 2)
    (lab : Fin a → Fin q × Fin q) (K : Finset (Fin q)) :=
  t ∈ Submodule.span (ZMod 2) (w '' Rows lab K)
private abbrev Reject (w : Fin a → Fin d → ZMod 2) (t : Fin d → ZMod 2)
    (lab : Fin a → Fin q × Fin q) (L : Fin q → Finset (Fin (k-1))) :=
  ∀ f : Fin q → Fin (k-1), (∀ u, f u ∈ L u) →
    t ∉ Submodule.span (ZMod 2) (w '' {j : Fin a | f (lab j).1 ≠ f (lab j).2})

private lemma forcedRow {w : Fin a → Fin d → ZMod 2} {t : Fin d → ZMod 2}
    {lab : Fin a → Fin q × Fin q} {L : Fin q → Finset (Fin (k-1))}
    (hi : Function.Injective lab) (ho : ∀ j, (lab j).1 < (lab j).2)
    (rej : Reject w t lab L) {A K : Finset (Fin q)} (hs : A ⊆ K) (hc : K.card = k)
    {y : Fin q → Fin (k-1)} (hy : ∀ u, y u ∈ L u) (ha : Set.InjOn y A)
    (hL : ∀ u ∈ K, u ∉ A → L u = Finset.univ)
    {b : Finset (Fin a)} (hb : ∀ j ∈ b, j ∈ Rows lab K) (ht : ∑ j ∈ b, w j = t)
    (j : Fin a) (hj : j ∈ Rows lab K) (hn : ¬ ((lab j).1 ∈ A ∧ (lab j).2 ∈ A)) :
    j ∈ b := by
  classical
  have merge (u v : Fin q) (hu : u ∈ K) (hv : v ∈ K) (huv : u ≠ v) (hva : v ∉ A)
      (ep : ((lab j).1 = u ∧ (lab j).2 = v) ∨ ((lab j).1 = v ∧ (lab j).2 = u)) :
      j ∈ b := by
    obtain ⟨f, hag, hf⟩ := extendColor y ha (Finset.subset_erase.mpr ⟨hs, hva⟩)
      (by rw [Finset.card_erase_of_mem hv, hc])
    let p (i : Fin q) := if i = v then u else i
    have hp (i) (h : i ∈ K) : p i ∈ K.erase v := by
      by_cases h' : i = v <;> simp [p, h', huv, hu, h]
    let g (i : Fin q) := if i ∈ K then f (p i) else y i
    apply Classical.byContradiction
    intro hn'
    apply rej g (by
      intro i
      by_cases hik : i ∈ K
      · by_cases hia : i ∈ A
        · have ne : i ≠ v := fun e => hva (e ▸ hia)
          simpa [g, hik, p, ne, hag i hia] using hy i
        · simp [hL i hik hia]
      · simpa [g, hik] using hy i)
    rw [← ht]
    apply Submodule.sum_mem
    intro l hl
    obtain ⟨h₁,h₂,hnl⟩ := hb l hl
    apply Submodule.subset_span
    refine ⟨l, ?_, rfl⟩
    intro he
    have he' := hf (hp _ h₁) (hp _ h₂) (by simpa [g, h₁, h₂] using he)
    have heq : lab l = lab j := by
      have ol := ho l
      have oj := ho j
      apply Prod.ext
      all_goals
        rcases ep with ep | ep <;> by_cases e₁ : (lab l).1 = v <;>
          by_cases e₂ : (lab l).2 = v <;> simp_all [p] <;> omega
    exact hn' (hi heq ▸ hl)
  by_cases h : (lab j).2 ∈ A
  · exact merge _ _ hj.2.1 hj.1 hj.2.2.symm (fun e => hn ⟨e,h⟩) (Or.inr ⟨rfl,rfl⟩)
  · exact merge _ _ hj.1 hj.2.1 hj.2.2 h (Or.inl ⟨rfl,rfl⟩)

private lemma paint {A R : Finset (Fin q)} {y : Fin q → Fin (k-1)}
    (hi : Set.InjOn y A) (hd : Disjoint A R) (hc : A.card + R.card ≤ k-1) :
    ∃ f : Fin q → Fin (k-1), Set.InjOn f R ∧ ∀ u ∈ R, ∀ v ∈ A, f u ≠ y v := by
  obtain ⟨f,hf,h⟩ := extendColor y hi (K := A ∪ R) Finset.subset_union_left
    (by rwa [Finset.card_union_of_disjoint hd])
  refine ⟨f, h.mono (by exact_mod_cast (Finset.subset_union_right : R ⊆ A ∪ R)), ?_⟩
  intro u hu v hv e
  have e' : u = v := h (Finset.mem_union_right _ hu) (Finset.mem_union_left _ hv)
    (e.trans (hf v hv).symm)
  exact Finset.disjoint_left.mp hd hv (e' ▸ hu)

private lemma triple {w : Fin a → Fin d → ZMod 2} {t : Fin d → ZMod 2}
    {lab : Fin a → Fin q × Fin q} {L : Fin q → Finset (Fin (k-1))}
    (hi : Function.Injective lab) (ho : ∀ j, (lab j).1 < (lab j).2)
    (rej : Reject w t lab L)
    (A X Y Z : Finset (Fin q)) (ha : 2 ≤ A.card)
    (hX : Disjoint A X) (hY : Disjoint A Y) (hZ : Disjoint A Z)
    (hXY : Disjoint X Y) (hx : A.card + X.card = k)
    (hy : A.card + Y.card = k) (hz : A.card + Z.card = k)
    (lx : ∀ u ∈ X ∪ Y ∪ Z, L u = Finset.univ)
    (y : Fin q → Fin (k-1)) (yl : ∀ u, y u ∈ L u) (yi : Set.InjOn y A)
    (ax : Acc w t lab (A ∪ X)) (ay : Acc w t lab (A ∪ Y))
    (az : Acc w t lab (A ∪ Z)) (px : (Z ∩ X).Nonempty) (py : (Z ∩ Y).Nonempty) :
    False := by
  classical
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp ha
  let P := Z ∩ X
  let Q := Z ∩ Y
  let R := X \ Z
  let S := Y \ Z
  let V := Z \ (X ∪ Y)
  have small (J E : Finset (Fin q)) (jc : A.card + J.card = k)
      (hit : (J ∩ E).Nonempty) : A.card + (J \ E).card ≤ k-1 := by
    obtain ⟨p,hp⟩ := hit
    have := Finset.card_lt_card (show J \ E ⊂ J from Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.sdiff_subset, fun e => by
        have hh : p ∈ J \ E := e.symm ▸ (Finset.mem_inter.mp hp).1
        exact (Finset.mem_sdiff.mp hh).2 (Finset.mem_inter.mp hp).2⟩)
    omega
  obtain ⟨fr,ir,sr⟩ := paint yi (hX.mono_right (Finset.sdiff_subset : R ⊆ X))
    (small X Z hx (Finset.inter_comm Z X ▸ px))
  obtain ⟨fs,is',ss⟩ := paint yi (hY.mono_right (Finset.sdiff_subset : S ⊆ Y))
    (small Y Z hy (Finset.inter_comm Z Y ▸ py))
  obtain ⟨fz,iz,sz⟩ := paint yi (hZ.mono_right (Finset.sdiff_subset : V ⊆ Z))
    (small Z (X ∪ Y) hz (px.mono (fun _ he => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp he).1, Finset.mem_union_left _ (Finset.mem_inter.mp he).2⟩)))
  let g (i : Fin q) := if i ∈ P then y u else if i ∈ Q then y v else if i ∈ R then fr i
    else if i ∈ S then fs i else if i ∈ V then fz i else y i
  have xy := Finset.disjoint_left.mp hXY
  have ap := Finset.disjoint_left.mp hX
  have aq := Finset.disjoint_left.mp hY
  have ar := Finset.disjoint_left.mp hZ
  have ga (i) (h : i ∈ A) : g i = y i := by
    simp [g, P, Q, R, S, V, ap h, aq h, ar h]
  have gp (i) (h : i ∈ P) : g i = y u := by simp [g,h]
  have gq (i) (h : i ∈ Q) : g i = y v := by
    have hn : i ∉ P := fun h' => xy (Finset.mem_inter.mp h').2 (Finset.mem_inter.mp h).2
    simp [g,h,hn]
  have gr (i) (h : i ∈ R) : g i = fr i := by simp [g, P, Q, (Finset.mem_sdiff.mp h).2, h]
  have gs (i) (h : i ∈ S) : g i = fs i := by
    have hn : i ∉ X := fun h' => xy h' (Finset.mem_sdiff.mp h).1
    simp [g, P, Q, R, hn, (Finset.mem_sdiff.mp h).2,h]
  have gz (i) (h : i ∈ V) : g i = fz i := by
    obtain ⟨_,hn⟩ := Finset.mem_sdiff.mp h
    simp only [Finset.mem_union, not_or] at hn
    simp [g,P,Q,R,S,hn.1,hn.2,h]
  have gl (i) : g i ∈ L i := by
    by_cases h : i ∈ X ∪ Y ∪ Z
    · simp [lx i h]
    · simp only [Finset.mem_union, not_or] at h
      simpa [g,P,Q,R,S,V,h.1.1,h.1.2,h.2] using yl i
  obtain ⟨f, hft, hf⟩ := Submodule.exists_le_ker_of_notMem (rej g gl)
  have zero (j) (h : g (lab j).1 ≠ g (lab j).2) : f (w j) = 0 :=
    hf (Submodule.subset_span ⟨j,h,rfl⟩)
  let M (I : Finset (Fin q)) (j : Fin a) := (lab j).1 ∈ A ∪ I ∧ (lab j).2 ∈ A ∪ I ∧
    ¬ ((lab j).1 ∈ A ∧ (lab j).2 ∈ A)
  have side (J I O : Finset (Fin q)) (c : Fin q) (F : Fin q → Fin (k-1))
      (hc : c ∈ A) (de : ∀ i ∈ J, i ∈ I ∨ i ∈ O)
      (gi : ∀ i ∈ I, g i = y c) (go' : ∀ i ∈ O, g i = F i)
      (inj : Set.InjOn F O) (sep : ∀ i ∈ O, ∀ v ∈ A, F i ≠ y v)
      (j : Fin a) (hj : j ∈ Rows lab (A ∪ J)) (eqc : g (lab j).1 = g (lab j).2) :
      M I j := by
    obtain ⟨h₁,h₂,ne⟩ := hj
    have classify (i) (h : i ∈ A ∪ J) : i ∈ A ∨ i ∈ I ∨ i ∈ O :=
      (Finset.mem_union.mp h).imp_right (de i)
    have noO (i l) (ei : i ∈ O) (hl : l ∈ A ∪ J) (neq : i ≠ l) (eqv : g i = g l) : False := by
      rcases classify l hl with h | h | h
      · exact sep i ei l h (by rwa [← go' i ei, ← ga l h])
      · exact sep i ei c hc (by rwa [← go' i ei, ← gi l h])
      · exact neq (inj ei h (by rwa [← go' i ei, ← go' l h]))
    refine ⟨?_,?_,?_⟩
    · exact Finset.mem_union.mpr ((classify _ h₁).imp_right
        fun h => h.resolve_right fun he => noO _ _ he h₂ ne eqc)
    · exact Finset.mem_union.mpr ((classify _ h₂).imp_right
        fun h => h.resolve_right fun he => noO _ _ he h₁ ne.symm eqc.symm)
    · rintro ⟨e₁,e₂⟩
      exact ne (yi e₁ e₂ (by rwa [← ga _ e₁, ← ga _ e₂]))
  have cx (i) (h : i ∈ X) : i ∈ P ∨ i ∈ R := by by_cases e : i ∈ Z <;> simp [P,R,e,h]
  have cy (i) (h : i ∈ Y) : i ∈ Q ∨ i ∈ S := by by_cases e : i ∈ Z <;> simp [Q,S,e,h]
  have cz (i) (h : i ∈ Z) : i ∈ A ∪ P ∨ i ∈ Q ∨ i ∈ V := by
    by_cases e : i ∈ X <;> by_cases e' : i ∈ Y <;> simp [P,Q,V,e,e',h]
  have mixed : y u ≠ y v := fun e => huv (yi hu hv e)
  have third (j : Fin a) (hj : j ∈ Rows lab (A ∪ Z)) (eqc : g (lab j).1 = g (lab j).2) :
      M P j ∨ M Q j := by
    have cl (i) (h : i ∈ A ∪ Z) : i ∈ A ∨ i ∈ P ∨ i ∈ Q ∨ i ∈ V := by
      rcases Finset.mem_union.mp h with h | h
      · exact Or.inl h
      · simpa only [Finset.mem_union, or_assoc] using cz i h
    obtain ⟨h₁,h₂,ne⟩ := hj
    have na : ¬ ((lab j).1 ∈ A ∧ (lab j).2 ∈ A) := by
      rintro ⟨e₁,e₂⟩
      exact ne (yi e₁ e₂ (by rwa [← ga _ e₁, ← ga _ e₂]))
    have exclude (i l) (ei : i ∈ V) (hl : l ∈ A ∪ Z) (neq : i ≠ l) (eqv : g i = g l) : False := by
      rcases cl l hl with h | h | h | h
      · exact sz i ei l h (by rwa [← gz i ei, ← ga l h])
      · exact sz i ei u hu (by rwa [← gz i ei, ← gp l h])
      · exact sz i ei v hv (by rwa [← gz i ei, ← gq l h])
      · exact neq (iz ei h (by rwa [← gz i ei, ← gz l h]))
    have cl' (i l) (hi' : i ∈ A ∪ Z) (hl : l ∈ A ∪ Z) (neq : i ≠ l) (eqv : g i = g l) :
        i ∈ A ∨ i ∈ P ∨ i ∈ Q := by
      rcases cl i hi' with h | h | h | h
      exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr h), (exclude i l h hl neq eqv).elim]
    have mp (e : (lab j).1 ∈ A ∨ (lab j).1 ∈ P) (e' : (lab j).2 ∈ A ∨ (lab j).2 ∈ P) :=
      Or.inl (b := M Q j) (show M P j from ⟨Finset.mem_union.mpr e, Finset.mem_union.mpr e', na⟩)
    have mq (e : (lab j).1 ∈ A ∨ (lab j).1 ∈ Q) (e' : (lab j).2 ∈ A ∨ (lab j).2 ∈ Q) :=
      Or.inr (a := M P j) (show M Q j from ⟨Finset.mem_union.mpr e, Finset.mem_union.mpr e', na⟩)
    rcases cl' _ _ h₁ h₂ ne eqc with e | e | e <;>
      rcases cl' _ _ h₂ h₁ ne.symm eqc.symm with e' | e' | e'
    · exact (na ⟨e,e'⟩).elim
    · exact mp (.inl e) (.inr e')
    · exact mq (.inl e) (.inr e')
    · exact mp (.inr e) (.inl e')
    · exact mp (.inr e) (.inr e')
    · exact (mixed (by rwa [← gp _ e, ← gq _ e'])).elim
    · exact mq (.inr e) (.inl e')
    · exact (mixed (by rw [← gp _ e', ← gq _ e]; exact eqc.symm)).elim
    · exact mq (.inr e) (.inr e')
  let weight (I : Finset (Fin q)) (j : Fin a) := if M I j then f (w j) else 0
  have evalSide (J : Finset (Fin q)) (E : Fin a → Prop) [DecidablePred E]
      (hcard : A.card + J.card = k) (hd : Disjoint A J) (hl : ∀ u ∈ J, L u = Finset.univ)
      (accept : Acc w t lab (A ∪ J))
      (inside : ∀ j, E j → j ∈ Rows lab (A ∪ J) ∧ ¬ ((lab j).1 ∈ A ∧ (lab j).2 ∈ A))
      (cover : ∀ j ∈ Rows lab (A ∪ J), g (lab j).1 = g (lab j).2 → E j) :
      (∑ j, if E j then f (w j) else 0) = f t := by
    obtain ⟨b, hb, ht⟩ := sum_rep w _ t accept
    have force (j) (e : E j) : j ∈ b :=
      forcedRow hi ho rej Finset.subset_union_left ((Finset.card_union_of_disjoint hd).trans hcard)
        yl yi (fun i h h' => hl i ((Finset.mem_union.mp h).resolve_left h')) hb ht j
        (inside j e).1 (inside j e).2
    rw [← ht, map_sum]
    symm
    apply Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _)
    · intro j hj
      have hn := (Finset.mem_sdiff.mp hj).2
      simp [show ¬ E j from fun e => hn (force j e)]
    · intro j hj
      by_cases e : E j
      · simp [e]
      · simp [e, zero j (fun h => e (cover j (hb j hj) h))]
  have ins (I J : Finset (Fin q)) (h : I ⊆ J) (j) (e : M I j) :
      j ∈ Rows lab (A ∪ J) ∧ ¬ ((lab j).1 ∈ A ∧ (lab j).2 ∈ A) :=
    ⟨⟨Finset.union_subset_union_right h e.1, Finset.union_subset_union_right h e.2.1,
      (ho j).ne⟩,e.2.2⟩
  have fx := evalSide X (M P) hx hX (fun i h => lx i (by simp [h])) ax
    (ins P X Finset.inter_subset_right) (side X P R u fr hu cx gp gr ir sr)
  have fy := evalSide Y (M Q) hy hY (fun i h => lx i (by simp [h])) ay
    (ins Q Y Finset.inter_subset_right) (side Y Q S v fs hv cy gq gs is' ss)
  have fz' := evalSide Z (fun j => M P j ∨ M Q j) hz hZ (fun i h => lx i (by simp [h])) az
    (fun j h => h.elim (ins P Z Finset.inter_subset_left j) (ins Q Z Finset.inter_subset_left j)) third
  have apart (i) (hp : i ∈ A ∪ P) (hq : i ∈ A ∪ Q) : i ∈ A := by
    by_contra h
    exact xy (Finset.mem_inter.mp ((Finset.mem_union.mp hp).resolve_left h)).2
      (Finset.mem_inter.mp ((Finset.mem_union.mp hq).resolve_left h)).2
  have splitSum (j) : (if M P j ∨ M Q j then f (w j) else 0) = weight P j + weight Q j := by
    by_cases e : M P j <;> by_cases e' : M Q j
    · exact (e.2.2 ⟨apart _ e.1 e'.1, apart _ e.2.1 e'.2.1⟩).elim
    all_goals simp [weight,e,e']
  simp_rw [splitSum] at fz'
  rw [Finset.sum_add_distrib] at fz'
  change (∑ j, weight P j) = f t at fx
  change (∑ j, weight Q j) = f t at fy
  rw [fx,fy] at fz'
  exact hft (add_left_cancel (fz'.trans (add_zero (f t)).symm))


variable {n : ℕ}

private abbrev verts (H : Finset (Finset (Fin n))) := H.biUnion fun J => J

private abbrev Cond (r : ℕ) (H : Finset (Finset (Fin n))) :=
  ∀ S : Finset (Fin n), S.card ≤ r - 2 →
    ∀ A ∈ H, ∀ B ∈ H, ∀ C ∈ H, S ⊆ A → S ⊆ B → S ⊆ C → Disjoint (A \ S) (B \ S) →
      ¬ (((C \ S) ∩ (A \ S)).Nonempty ∧ ((C \ S) ∩ (B \ S)).Nonempty)

private lemma restrictCond {r : ℕ} {H K : Finset (Finset (Fin n))} (h : Cond r H)
    (hs : K ⊆ H) : Cond r K :=
  fun S hS A hA B hB C hC => h S hS A (hs hA) B (hs hB) C (hs hC)

private abbrev through (H : Finset (Finset (Fin n))) (v : Fin n) :=
  H.filter fun J => v ∈ J

private abbrev link (H : Finset (Finset (Fin n))) (v : Fin n) :=
  (through H v).image fun J => J.erase v

private lemma linkCard (H : Finset (Finset (Fin n))) (v : Fin n) :
    (link H v).card = (through H v).card := by
  apply Finset.card_image_of_injOn
  intro A hA B hB he
  simpa only [Finset.insert_erase (Finset.mem_filter.mp hA).2,
    Finset.insert_erase (Finset.mem_filter.mp hB).2] using congrArg (insert v) he

private lemma linkCond {r : ℕ} (hr : 2 ≤ r) {H : Finset (Finset (Fin n))}
    (h : Cond (r+1) H) (v : Fin n) : Cond r (link H v) := by
  intro S hS A hA B hB C hC sA sB sC hd
  obtain ⟨A, ha, rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨B, hb, rfl⟩ := Finset.mem_image.mp hB
  obtain ⟨C, hc, rfl⟩ := Finset.mem_image.mp hC
  have sub (J : Finset (Fin n)) (hv : v ∈ J) (hs : S ⊆ J.erase v) : insert v S ⊆ J :=
    Finset.insert_subset hv (hs.trans (Finset.erase_subset _ _))
  have eqs (J : Finset (Fin n)) : J \ insert v S = J.erase v \ S := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
    tauto
  have hcnd := h (insert v S) (by have := Finset.card_insert_le v S; omega)
    A (Finset.mem_filter.mp ha).1 B (Finset.mem_filter.mp hb).1 C (Finset.mem_filter.mp hc).1
    (sub A (Finset.mem_filter.mp ha).2 sA) (sub B (Finset.mem_filter.mp hb).2 sB)
    (sub C (Finset.mem_filter.mp hc).2 sC)
  simpa only [eqs] using hcnd (by simpa only [eqs] using hd)

private lemma incidence (H : Finset (Finset (Fin n))) (M : Finset (Fin n)) :
    ∑ v ∈ M, (through H v).card = ∑ J ∈ H, (M ∩ J).card := by
  simp only [through, Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro J _
  rw [← Finset.card_filter]
  congr 1

private lemma degreeTwo {H : Finset (Finset (Fin n))} (v : Fin n) (T : Finset (Fin n))
    (sz : ∀ J ∈ H, J.card = 2)
    (hit : ∀ J ∈ through H v, ((J.erase v) ∩ T).Nonempty) :
    (through H v).card ≤ T.card := by
  rw [← linkCard]
  calc
    _ ≤ (T.image fun x => ({x} : Finset (Fin n))).card := by
      apply Finset.card_le_card
      intro K hK
      obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hK
      obtain ⟨hH, hv⟩ := Finset.mem_filter.mp hJ
      have hs : (J.erase v).card = 1 := by rw [Finset.card_erase_of_mem hv, sz J hH]
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hs
      obtain ⟨y, hy⟩ := hit J hJ
      obtain ⟨hyx, hyt⟩ := Finset.mem_inter.mp hy
      rw [hx, Finset.mem_singleton] at hyx
      exact Finset.mem_image.mpr ⟨y, hyt, by rw [hyx, hx]⟩
    _ ≤ _ := Finset.card_image_le

private lemma base {H : Finset (Finset (Fin n))} (sz : ∀ J ∈ H, J.card = 2)
    (meet : ∀ A ∈ H, ∀ B ∈ H, (A ∩ B).Nonempty) : H.card ≤ (verts H).card := by
  classical
  by_cases h : ∃ v : Fin n, ∀ J ∈ H, v ∈ J
  · obtain ⟨v, hv⟩ := h
    have he : through H v = H := Finset.filter_true_of_mem hv
    calc
      H.card = (through H v).card := by rw [he]
      _ ≤ _ := by
        apply degreeTwo v _ sz
        intro J hJ
        obtain ⟨hH, hV⟩ := Finset.mem_filter.mp hJ
        have hp : 0 < (J.erase v).card := by rw [Finset.card_erase_of_mem hV, sz J hH]; decide
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hp
        exact ⟨x, Finset.mem_inter.mpr ⟨hx, Finset.mem_biUnion.mpr
          ⟨J, hH, Finset.mem_of_mem_erase hx⟩⟩⟩
  · push Not at h
    have deg (v : Fin n) : (through H v).card ≤ 2 := by
      obtain ⟨D, hD, hv⟩ := h v
      rw [← sz D hD]
      apply degreeTwo v D sz
      intro J hJ
      obtain ⟨x, hx⟩ := meet J (Finset.mem_filter.mp hJ).1 D hD
      obtain ⟨ha, hb⟩ := Finset.mem_inter.mp hx
      exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨by rintro rfl; exact hv hb, ha⟩, hb⟩⟩
    have tot := Finset.sum_le_sum (s := verts H) (g := fun _ => 2) (fun v _ => deg v)
    rw [incidence] at tot
    have inter (J : Finset (Fin n)) (hJ : J ∈ H) : verts H ∩ J = J :=
      Finset.inter_eq_right.mpr fun x hx => Finset.mem_biUnion.mpr ⟨J, hJ, hx⟩
    simpa [Finset.sum_congr rfl (fun J hJ => (congrArg Finset.card (inter J hJ)).trans (sz J hJ))] using tot

private lemma assemble (r : ℕ) (hr : 2 ≤ r)
    (piece : ∀ (C : Finset (Finset (Fin n))), (∀ J ∈ C, J.card = r) → Cond r C →
      C.Nonempty → (∀ A ∈ C, ∀ B ∈ C, (A ∩ B).Nonempty) →
        2 * C.card ≤ r.factorial * (verts C).card)
    (H : Finset (Finset (Fin n))) (sz : ∀ J ∈ H, J.card = r) (hc : Cond r H) :
    2 * H.card ≤ r.factorial * (verts H).card := by
  classical
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    rcases H.eq_empty_or_nonempty with rfl | ⟨M, hM⟩
    · simp
    have hm : M.Nonempty := Finset.card_pos.mp (by rw [sz M hM]; omega)
    let C := H.filter fun J => ¬ Disjoint J M
    let R := H.filter fun J => Disjoint J M
    have csub : C ⊆ H := Finset.filter_subset _ _
    have rsub : R ⊆ H := Finset.filter_subset _ _
    have hm' : ¬ Disjoint M M := fun hd => (Finset.disjoint_left.mp hd hm.choose_spec) hm.choose_spec
    have mc : M ∈ C := Finset.mem_filter.mpr ⟨hM, hm'⟩
    have forbid (A B D : Finset (Fin n)) (ha : A ∈ H) (hb : B ∈ H) (hd : D ∈ H)
        (hab : Disjoint A B) : ¬ ((D ∩ A).Nonempty ∧ (D ∩ B).Nonempty) := by
      simpa using hc ∅ (by simp) A ha B hb D hd (by simp) (by simp) (by simp) (by simpa using hab)
    have meets (A : Finset (Fin n)) (ha : A ∈ C) : (A ∩ M).Nonempty :=
      Finset.not_disjoint_iff_nonempty_inter.mp (Finset.mem_filter.mp ha).2
    have hpiece := piece C (fun J hJ => sz J (csub hJ)) (restrictCond hc csub) ⟨M, mc⟩ (by
      intro A ha B hb
      apply Finset.not_disjoint_iff_nonempty_inter.mp
      intro h
      apply forbid A B M (csub ha) (csub hb) hM h
      exact ⟨by simpa only [Finset.inter_comm M] using meets A ha,
        by simpa only [Finset.inter_comm M] using meets B hb⟩)
    have hrem := ih R (Finset.filter_ssubset.mpr ⟨M, hM, hm'⟩) (fun J hJ => sz J (rsub hJ))
      (restrictCond hc rsub)
    have union_eq : C ∪ R = H := by
      ext J
      simp only [C, R, Finset.mem_union, Finset.mem_filter]
      tauto
    have dis : Disjoint C R := by
      apply Finset.disjoint_left.mpr
      intro J hj hrj
      exact (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hrj).2
    have vd : Disjoint (verts C) (verts R) := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      obtain ⟨A, ha, xa⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨B, hb, xb⟩ := Finset.mem_biUnion.mp hy
      exact forbid B M A (rsub hb) hM (csub ha) (Finset.mem_filter.mp hb).2
        ⟨⟨x, Finset.mem_inter.mpr ⟨xa, xb⟩⟩, meets A ha⟩
    rw [← union_eq, Finset.card_union_of_disjoint dis, verts, Finset.union_biUnion,
      Finset.card_union_of_disjoint vd, Nat.mul_add, Nat.mul_add]
    exact Nat.add_le_add hpiece hrem

private lemma result (r : ℕ) (hr : 2 ≤ r) (H : Finset (Finset (Fin n)))
    (sz : ∀ J ∈ H, J.card = r) (hc : Cond r H) :
    2 * H.card ≤ r.factorial * (verts H).card := by
  classical
  induction r, hr using Nat.le_induction generalizing H with
  | base =>
    apply assemble 2 (by decide) _ H sz hc
    intro C hsz _ _ meet
    simpa using Nat.mul_le_mul_left 2 (base hsz meet)
  | succ r hr ih =>
    apply assemble (r+1) (by omega) _ H sz hc
    intro C hsz hcond hne meet
    obtain ⟨M, hM⟩ := hne
    have cover : C.card ≤ ∑ v ∈ M, (through C v).card := by
      rw [incidence, Finset.card_eq_sum_ones C]
      exact Finset.sum_le_sum fun J hJ => Finset.card_pos.mpr (meet M hM J hJ)
    have each (v : Fin n) : 2 * (through C v).card ≤ r.factorial * (verts C).card := by
      rw [← linkCard]
      have s (J : Finset (Fin n)) (hJ : J ∈ link C v) : J.card = r := by
        obtain ⟨A, ha, rfl⟩ := Finset.mem_image.mp hJ
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mp ha).2, hsz A (Finset.mem_filter.mp ha).1]
        rfl
      apply (ih (link C v) s (linkCond hr hcond v)).trans
      apply Nat.mul_le_mul_left
      apply Finset.card_le_card
      intro x hx
      obtain ⟨J, hJ, hx⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨A, ha, rfl⟩ := Finset.mem_image.mp hJ
      exact Finset.mem_biUnion.mpr ⟨A, (Finset.mem_filter.mp ha).1, Finset.mem_of_mem_erase hx⟩
    calc
      2 * C.card ≤ 2 * ∑ v ∈ M, (through C v).card := Nat.mul_le_mul_left _ cover
      _ = ∑ v ∈ M, 2 * (through C v).card := Finset.mul_sum ..
      _ ≤ ∑ _v ∈ M, r.factorial * (verts C).card := Finset.sum_le_sum fun v _ => each v
      _ = _ := by simp [hsz M hM, Nat.factorial_succ, Nat.mul_assoc]

private abbrev Feasible (L : Fin q → Finset (Fin (k-1))) (A : Finset (Fin q)) :=
  ∃ y : Fin q → Fin (k-1), (∀ u, y u ∈ L u) ∧ Set.InjOn y A

private lemma enlarge {L : Fin q → Finset (Fin (k-1))} {A K : Finset (Fin q)}
    (h : Feasible L A) (hs : A ⊆ K) (hc : K.card ≤ k-1)
    (hl : ∀ u ∈ K, u ∉ A → L u = Finset.univ) : Feasible L K := by
  classical
  obtain ⟨y,hy,hi⟩ := h
  obtain ⟨f,he,hf⟩ := extendColor y hi hs hc
  let g u := if u ∈ K then f u else y u
  refine ⟨g,?_,?_⟩
  · intro u
    by_cases hu : u ∈ K
    · by_cases hA : u ∈ A
      · simpa [g,hu,he u hA] using hy u
      · simp [hl u hu hA]
    · simpa [g,hu] using hy u
  · intro i hi j hj eqv
    apply hf hi hj
    simpa [g, show i ∈ K from hi, show j ∈ K from hj] using eqv

private lemma tripleCount {w : Fin a → Fin d → ZMod 2} {t : Fin d → ZMod 2}
    {lab : Fin a → Fin q × Fin q} {L : Fin q → Finset (Fin (k-1))}
    (hi : Function.Injective lab) (ho : ∀ j, (lab j).1 < (lab j).2)
    (rej : Reject w t lab L) (A : Finset (Fin q)) (ha : A.card + 3 = k) (hk : 5 ≤ k)
    (af : Feasible L A) (H : Finset (Finset (Fin q)))
    (hH : ∀ J ∈ H, J.card = 3 ∧ Disjoint A J ∧ (∀ u ∈ J, L u = Finset.univ) ∧
      Acc w t lab (A ∪ J)) : H.card ≤ 3*q := by
  classical
  have r := result 3 (by decide) H (fun J h => (hH J h).1) (by
    intro S hS X hX Y hY Z hZ sx sy sz hd hits
    obtain ⟨xc,dx,lx,ax⟩ := hH X hX
    obtain ⟨yc,dy,ly,ay⟩ := hH Y hY
    obtain ⟨zc,dz,lz,az⟩ := hH Z hZ
    have ds := dx.mono_right sx
    have ac := Finset.card_union_of_disjoint ds
    have szA : 2 ≤ (A ∪ S).card := by omega
    obtain ⟨y,yl,yi⟩ := enlarge af Finset.subset_union_left (K := A ∪ S) (by omega)
      (fun i h hn => lx i (sx ((Finset.mem_union.mp h).resolve_left hn)))
    have dis (J : Finset (Fin q)) (dj : Disjoint A J) : Disjoint (A ∪ S) (J \ S) := by
      apply Finset.disjoint_left.mpr
      intro i h hi'
      rcases Finset.mem_union.mp h with h | h
      · exact Finset.disjoint_left.mp dj h (Finset.mem_sdiff.mp hi').1
      · exact (Finset.mem_sdiff.mp hi').2 h
    have eqs (J : Finset (Fin q)) (sj : S ⊆ J) : A ∪ S ∪ (J \ S) = A ∪ J := by
      rw [Finset.union_assoc, Finset.union_comm S, Finset.sdiff_union_of_subset sj]
    apply triple hi ho rej (A ∪ S) (X \ S) (Y \ S) (Z \ S) szA
      (dis X dx) (dis Y dy) (dis Z dz) hd
    · rw [ac, Finset.card_sdiff_of_subset sx,xc]; omega
    · rw [ac, Finset.card_sdiff_of_subset sy,yc]; omega
    · rw [ac, Finset.card_sdiff_of_subset sz,zc]; omega
    · intro i h
      simp only [Finset.mem_union, Finset.mem_sdiff] at h
      rcases h with (h | h) | h
      exacts [lx i h.1, ly i h.1, lz i h.1]
    · exact yl
    · exact yi
    · rwa [eqs _ sx]
    · rwa [eqs _ sy]
    · rwa [eqs _ sz]
    · exact hits.1
    · exact hits.2)
  have v := Finset.card_le_univ (verts H)
  rw [Fintype.card_fin] at v
  change 2 * H.card ≤ 6 * (verts H).card at r
  omega

private abbrev layer (q k : ℕ) := (Finset.univ : Finset (Fin q)).powersetCard k

private lemma countGood {w : Fin a → Fin d → ZMod 2} {t : Fin d → ZMod 2}
    {lab : Fin a → Fin q × Fin q} {L : Fin q → Finset (Fin (k-1))}
    (hi : Function.Injective lab) (ho : ∀ j, (lab j).1 < (lab j).2)
    (rej : Reject w t lab L) (D : Finset (Fin q)) (hl : ∀ u ∉ D, L u = Finset.univ)
    (hk : 5 ≤ k) (G : Finset (Finset (Fin q)))
    (good : ∀ K ∈ G, K.card = k ∧ Acc w t lab K ∧ (K ∩ D).card ≤ 15 ∧ Feasible L (K ∩ D)) :
    G.card * (k-15).choose 3 ≤ 3*q * q.choose (k-3) := by
  classical
  let F := layer q (k-3)
  let rel (A K : Finset (Fin q)) := A ⊆ K ∧ Disjoint (K \ A) D
  have low (K) (hK : K ∈ G) :
      (k-15).choose 3 ≤ (F.filter fun A => rel A K).card := by
    obtain ⟨hc,_,ht,_⟩ := good K hK
    have h := Finset.card_sdiff_add_card_inter K D
    have hle := Nat.choose_le_choose 3 (show k-15 ≤ (K \ D).card by omega)
    rw [← Finset.card_powersetCard] at hle
    apply hle.trans
    apply Finset.card_le_card_of_injOn (fun J => K \ J)
    · intro J hj
      obtain ⟨hs,hc'⟩ := Finset.mem_powersetCard.mp hj
      have sub := hs.trans Finset.sdiff_subset
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard_univ.mpr ?_, Finset.sdiff_subset, ?_⟩
      · rw [Finset.card_sdiff_of_subset sub,hc,hc']
      · change Disjoint (K \ (K \ J)) D
        rw [Finset.sdiff_sdiff_eq_self sub]
        exact Finset.disjoint_left.mpr fun i hi' => (Finset.mem_sdiff.mp (hs hi')).2
    · intro J hJ I hI he
      have sub {T : Finset (Fin q)} (h : T ∈ (K \ D).powersetCard 3) : T ⊆ K :=
        (Finset.mem_powersetCard.mp h).1.trans Finset.sdiff_subset
      simpa only [Finset.sdiff_sdiff_eq_self (sub hJ), Finset.sdiff_sdiff_eq_self (sub hI)]
        using congrArg (K \ ·) he
  have up (A) (hA : A ∈ F) : (G.filter fun K => rel A K).card ≤ 3*q := by
    let T := G.filter fun K => rel A K
    let H := T.image (· \ A)
    have memT {K : Finset (Fin q)} (h : K ∈ T) := Finset.mem_filter.mp h
    have back {K : Finset (Fin q)} (h : K ∈ T) : A ∪ (K \ A) = K := by
      rw [Finset.union_comm, Finset.sdiff_union_of_subset (memT h).2.1]
    have he : H.card = T.card := Finset.card_image_of_injOn (by
      intro I hI J hJ e
      simpa only [back hI, back hJ] using congrArg (A ∪ ·) e)
    change T.card ≤ _
    rw [← he]
    rcases T.eq_empty_or_nonempty with emp | ⟨K,hK⟩
    · simp [H,emp]
    have ac := Finset.mem_powersetCard_univ.mp hA
    obtain ⟨_,_,_,y,yl,yi⟩ := good K (memT hK).1
    have sub : A ∩ D ⊆ K ∩ D := Finset.inter_subset_inter (memT hK).2.1 (Finset.Subset.refl _)
    have af := enlarge (L := L) (A := A ∩ D) (K := A)
      ⟨y,yl,yi.mono (by exact_mod_cast sub)⟩ Finset.inter_subset_left (by omega)
      (fun i h hn => hl i (fun e => hn (Finset.mem_inter.mpr ⟨h,e⟩)))
    apply tripleCount hi ho rej A (by omega) hk af H
    intro J hJ
    obtain ⟨I,hI,rfl⟩ := Finset.mem_image.mp hJ
    have hh := memT hI
    obtain ⟨ic,ia,_,_⟩ := good I hh.1
    refine ⟨?_,Finset.disjoint_sdiff,fun i h => hl i (Finset.disjoint_left.mp hh.2.2 h),?_⟩
    · rw [Finset.card_sdiff_of_subset hh.2.1,ic,ac]; omega
    · rwa [back hI]
  calc
    _ = ∑ _K ∈ G, (k-15).choose 3 := by simp
    _ ≤ _ := Finset.sum_le_sum low
    _ = ∑ A ∈ F, (G.filter fun K => rel A K).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
    _ ≤ _ := Finset.sum_le_sum up
    _ = _ := by simp [F,layer,Nat.mul_comm]

private lemma freshList {L : Fin q → Finset (Fin (k-1))} {T K : Finset (Fin q)}
    (hT : Feasible L T) (hs : T ⊆ K) (hl : ∀ i ∈ K, i ∉ T → K.card ≤ (L i).card) :
    Feasible L K := by
  classical
  induction K using Finset.strongInductionOn with
  | _ K ih =>
    by_cases he : K = T
    · rwa [he]
    obtain ⟨i,hik,hit⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hs,Ne.symm he⟩)
    have sub : T ⊆ K.erase i := Finset.subset_erase.mpr ⟨hs,hit⟩
    obtain ⟨y,yl,yi⟩ := ih (K.erase i) (Finset.erase_ssubset hik) sub
      (fun u h hn => (Finset.card_le_card (Finset.erase_subset _ _)).trans
        (hl u (Finset.mem_of_mem_erase h) hn))
    have hc := Finset.card_image_le (s := K.erase i) (f := y)
    have hh := Finset.card_lt_card (Finset.erase_ssubset hik)
    obtain ⟨c,hc',hn⟩ := Finset.exists_mem_notMem_of_card_lt_card (hc.trans_lt (hh.trans_le (hl i hik hit)))
    let f (u : Fin q) := if u = i then c else y u
    refine ⟨f,fun u => by by_cases e : u = i <;> simp [f,e,hc',yl],?_⟩
    intro u hu v hv e
    by_cases e₁ : u = i <;> by_cases e₂ : v = i
    · exact e₁.trans e₂.symm
    · have hh' : c = y v := by simpa [f,e₁,e₂] using e
      exact (hn (hh' ▸ Finset.mem_image_of_mem y (Finset.mem_erase.mpr ⟨e₂,hv⟩))).elim
    · have hh' : c = y u := by simpa [f,e₁,e₂] using e.symm
      exact (hn (hh' ▸ Finset.mem_image_of_mem y (Finset.mem_erase.mpr ⟨e₁,hu⟩))).elim
    · exact yi (Finset.mem_erase.mpr ⟨e₁,hu⟩) (Finset.mem_erase.mpr ⟨e₂,hv⟩) (by simpa [f,e₁,e₂] using e)

private abbrev BadPair (L : Fin q → Finset (Fin (k-1))) (K : Finset (Fin q)) :=
  ∃ u ∈ K, ∃ v ∈ K, u ≠ v ∧ (L u).card = 1 ∧ L u = L v

private lemma smallFeasible {L : Fin q → Finset (Fin (k-1))} (y : Fin q → Fin (k-1))
    (hy : ∀ i, y i ∈ L i) (K D E : Finset (Fin q)) (hl : ∀ i ∉ E, 15 ≤ (L i).card)
    (hd : (K ∩ D).card ≤ 15) (he : (K ∩ E).card ≤ 2) (hp : ¬ BadPair L K) :
    Feasible L (K ∩ D) := by
  classical
  let T := (K ∩ D) ∩ E
  have sub : T ⊆ K ∩ E := Finset.inter_subset_inter Finset.inter_subset_left (Finset.Subset.refl _)
  have tc := (Finset.card_le_card sub).trans he
  apply freshList (T := T) _ Finset.inter_subset_left (fun i h hn =>
    hd.trans (hl i (fun e => hn (Finset.mem_inter.mpr ⟨h,e⟩))))
  by_cases h : T.card ≤ 1
  · exact ⟨y,hy,fun i hi j hj _ => Finset.card_le_one.mp h i hi j hj⟩
  obtain ⟨i,j,ne,eqT⟩ := Finset.card_eq_two.mp (show T.card = 2 by omega)
  have ik := (sub.trans Finset.inter_subset_left) (show i ∈ T by simp [eqT])
  have jk := (sub.trans Finset.inter_subset_left) (show j ∈ T by simp [eqT])
  have distinct : ∃ c ∈ L i, ∃ e ∈ L j, c ≠ e := by
    by_contra! no
    have ei : L i = {y j} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨no (y i) (hy i) (y j) (hy j) ▸ hy i, fun u hu => no u hu _ (hy j)⟩
    have ej : L j = {y j} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hy j, fun u hu => (no _ (hy i) u hu).symm.trans (no _ (hy i) _ (hy j))⟩
    exact hp ⟨i,ik,j,jk,ne,by simp [ei],ei.trans ej.symm⟩
  obtain ⟨c,hc,e,he',hn⟩ := distinct
  let f (u : Fin q) := if u = i then c else if u = j then e else y u
  refine ⟨f,?_,?_⟩
  · intro u
    by_cases ui : u = i
    · subst u; simpa [f] using hc
    · by_cases uj : u = j
      · subst u; simpa [f,ui] using he'
      · simpa [f,ui,uj] using hy u
  · intro u hu v hv eq
    have cases' (x) (hx : x ∈ T) : x = i ∨ x = j := by simpa [eqT] using hx
    have rev := ne.symm
    have revc := hn.symm
    rcases cases' u hu with rfl | rfl <;> rcases cases' v hv with rfl | rfl <;>
      simp_all [f]

open Finset

private theorem degreeBound {q k : ℕ} (A : Finset (Finset (Fin q))) (S : Finset (Fin q))
    (hA : ∀ K ∈ A, K.card = k) :
    (A.filter (S ⊆ ·)).card ≤ (q-S.card).choose (k-S.card) := by
  classical
  let T := A.filter (S ⊆ ·)
  have h := Finset.card_le_card_of_injOn (s := T) (t := Sᶜ.powersetCard (k-S.card))
    (fun K => K \ S) (by
      intro K hK
      obtain ⟨hK,hS⟩ := mem_filter.mp hK
      apply mem_powersetCard.mpr
      refine ⟨fun i hi => mem_compl.mpr (mem_sdiff.mp hi).2,?_⟩
      rw [card_sdiff_of_subset hS,hA K hK]) (by
      intro K hK L hL he
      have h₁ := sdiff_union_of_subset (mem_filter.mp hK).2
      have h₂ := sdiff_union_of_subset (mem_filter.mp hL).2
      exact h₁.symm.trans ((congrArg (· ∪ S) he).trans h₂))
  simpa [T,card_compl] using h

private theorem chooseRatio (q k s : ℕ) (hk : k ≤ q) (hs : s ≤ k) :
    q^s * (q - s).choose (k - s) ≤ k^s * q.choose k := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hsk : s < k := by omega
    have hsq : s < q := by omega
    have hr : (q-s) = (q-(s+1))+1 := by omega
    have ht : (k-s) = (k-(s+1))+1 := by omega
    have he := Nat.choose_mul_succ_eq (q-(s+1)) (k-(s+1))
    have he' : (q-s) * (q-(s+1)).choose (k-(s+1)) = (k-s) * (q-s).choose (k-s) := by
      have hc := Nat.choose_succ_right_eq (q-s) (k-(s+1))
      have hx : q-s - (k-(s+1)) = q-(s+1)+1 - (k-(s+1)) := by omega
      rw [← ht] at hc
      rw [← hr] at he
      nlinarith only [he,hc,hx]
    have hscale : q*(k-s) ≤ k*(q-s) := by
      have hks := Nat.sub_add_cancel hsk.le
      have hqs := Nat.sub_add_cancel hsq.le
      have hh := Nat.mul_le_mul_right s hk
      nlinarith only [hks,hqs,hh]
    have hh := Nat.mul_le_mul_right ((q-s).choose (k-s)) hscale
    have hstep : q * (q-(s+1)).choose (k-(s+1)) ≤ k * (q-s).choose (k-s) := by
      refine Nat.le_of_mul_le_mul_left ?_ (show 0 < q-s by omega)
      · calc
          _ = q * ((q-s) * (q-(s+1)).choose (k-(s+1))) := by ring
          _ = q * ((k-s) * (q-s).choose (k-s)) := by rw [he']
          _ ≤ _ := by convert hh using 1 <;> ring
    calc
      _ = q^s * (q * (q-(s+1)).choose (k-(s+1))) := by ring
      _ ≤ q^s * (k * (q-s).choose (k-s)) := Nat.mul_le_mul_left _ hstep
      _ = k * (q^s * (q-s).choose (k-s)) := by ring
      _ ≤ k * (k^s * q.choose k) := Nat.mul_le_mul_left _ (ih hsk.le)
      _ = _ := by ring

private lemma countHit {q k i : ℕ} (E : Finset (Fin q)) (H : Finset (Finset (Fin q)))
    (hk : k ≤ q) (hi : i ≤ k) (hH : ∀ K ∈ H, K.card = k ∧ i ≤ (K ∩ E).card) :
    H.card * q^i ≤ E.card.choose i * k^i * q.choose k := by
  classical
  let F (S : Finset (Fin q)) := H.filter (S ⊆ ·)
  have sub : H ⊆ (E.powersetCard i).biUnion F := by
    intro K hK
    obtain ⟨S,hs,hc⟩ := exists_subset_card_eq (hH K hK).2
    exact mem_biUnion.mpr ⟨S,mem_powersetCard.mpr ⟨hs.trans inter_subset_right,hc⟩,
      mem_filter.mpr ⟨hK,hs.trans inter_subset_left⟩⟩
  have b : H.card ≤ E.card.choose i * (q-i).choose (k-i) := calc
    _ ≤ _ := (card_le_card sub).trans card_biUnion_le
    _ ≤ ∑ _S ∈ E.powersetCard i, (q-i).choose (k-i) := by
      apply sum_le_sum
      intro S hS
      simpa only [F,(mem_powersetCard.mp hS).2] using degreeBound H S (fun K h => (hH K h).1)
    _ = _ := by simp
  calc
    _ ≤ _ := Nat.mul_le_mul_right _ b
    _ = E.card.choose i * (q^i * (q-i).choose (k-i)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (chooseRatio q k i hk hi)
    _ = _ := by ring

private lemma goodArith {q k g : ℕ} (hk : 20000 ≤ k) (hq : k^3 ≤ q)
    (h : g * (k-15).choose 3 ≤ 3*q*q.choose (k-3)) :
    2*(g*q^2) ≤ 37*q.choose k := by
  have hkq : 1000*k ≤ q := by nlinarith [Nat.mul_self_le_mul_self hk]
  have kk : k-(k-3) = 3 := by omega
  have id := Nat.choose_mul (n := q) (k := k) (s := k-3) (by omega)
  rw [kk,Nat.choose_symm (by omega : 3 ≤ k)] at id
  have b := Nat.mul_le_mul_right ((q-(k-3)).choose 3) h
  have b' : g * (k-15).choose 3 * (q-(k-3)).choose 3 ≤ 3*q*(q.choose k * k.choose 3) := by
    rwa [id,← Nat.mul_assoc]
  have lo (n : ℕ) : (n+1-3)^3 ≤ 6 * n.choose 3 := by
    simpa only [Nat.descFactorial_eq_factorial_mul_choose, show Nat.factorial 3 = 6 by decide] using Nat.pow_sub_le_descFactorial n 3
  have l₃ : 6*k.choose 3 ≤ k^3 := by
    simpa only [Nat.descFactorial_eq_factorial_mul_choose, show Nat.factorial 3 = 6 by decide] using Nat.descFactorial_le_pow k 3
  have w₁ : 999*k ≤ 1000*(k-15+1-3) := by omega
  have w₂ : 999*q ≤ 1000*(q-(k-3)+1-3) := by omega
  have sc (m n : ℕ) (w : 999*m ≤ 1000*(n+1-3)) :
      999^3*m^3 ≤ 1000^3*(6*n.choose 3) := by
    rw [← mul_pow]
    exact (Nat.pow_le_pow_left w 3).trans (by rw [mul_pow]; exact Nat.mul_le_mul_left _ (lo n))
  have main : 999^6 * (g*q^2) * (k^3*q) ≤ 18 * 1000^6 * q.choose k * (k^3*q) := calc
    _ = g * ((999^3*k^3)*(999^3*q^3)) := by ring
    _ ≤ g * ((1000^3*(6*(k-15).choose 3))*(1000^3*(6*(q-(k-3)).choose 3))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (sc _ _ w₁) (sc _ _ w₂))
    _ = (1000^6*36)*(g*(k-15).choose 3*(q-(k-3)).choose 3) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ b'
    _ = (18*1000^6*q.choose k*q)*(6*k.choose 3) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ l₃
    _ = _ := by ring
  have hp : 0 < k^3*q := Nat.mul_pos (pow_pos (by omega) _) (by omega)
  have fin := Nat.le_of_mul_le_mul_right main hp
  norm_num at fin
  omega

private lemma polyThreshold (r : ℕ) : ∃ z₀ : ℕ, ∀ z ≥ z₀, z^r < 2^z := by
  let p := r+1
  let C := 2^p * p.factorial
  refine ⟨C + 2*p + 1, ?_⟩
  intro z hz
  have h : z ≤ 2*(z+1-p) := by omega
  have b := Nat.pow_sub_le_descFactorial z p
  rw [Nat.descFactorial_eq_factorial_mul_choose] at b
  have bound : z^p ≤ C * 2^z := calc
    _ ≤ _ := Nat.pow_le_pow_left h p
    _ = 2^p * (z+1-p)^p := mul_pow ..
    _ ≤ _ := Nat.mul_le_mul_left _ b
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.choose_le_two_pow z p))
    _ = _ := by simp only [C,Nat.mul_assoc]
  by_contra! no
  have hh := Nat.mul_le_mul_right C no
  rw [Nat.mul_comm (2^z), Nat.mul_comm (z^r)] at hh
  have hz' : C < z := by omega
  have step := Nat.mul_lt_mul_of_pos_right hz' (pow_pos (by omega : 0 < z) r)
  rw [show z^p = z * z^r by exact pow_succ' z r] at bound
  omega

private lemma gain (b n : ℕ) : b^(n+1) + (n+1)*b^n ≤ (b+1)^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Nat.mul_le_mul_right (b+1) ih
    simp only [pow_succ] at h ⊢
    nlinarith only [h,Nat.zero_le ((n+1)*b^n)]

private lemma restrictedPower {q c B : ℕ} (L : Fin q → Finset (Fin c))
    (den : c^q ≤ (∏ i, (L i).card)*q^B) (hc : 0 < c)
    (E : Finset (Fin q)) (s : ℕ) (hE : ∀ i ∈ E, (L i).card ≤ s) :
    c^E.card ≤ s^E.card * q^B := by
  have ec := Finset.card_le_univ E
  rw [Fintype.card_fin] at ec
  have h₁ := Finset.prod_le_prod hE
  have h₂ := Finset.prod_le_prod (s := Eᶜ) (g := fun _ => c) (fun i _ =>
    show (L i).card ≤ c by simpa using Finset.card_le_univ (L i))
  simp only [Finset.prod_const,Finset.card_compl,Fintype.card_fin] at h₁ h₂
  have h := den.trans (Nat.mul_le_mul_right (q^B)
    ((Finset.prod_compl_mul_prod E (fun i => (L i).card)).ge.trans (Nat.mul_le_mul h₂ h₁)))
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hc (q-E.card))
  rwa [← Nat.pow_add, Nat.sub_add_cancel ec, ← Nat.mul_assoc]

private lemma densityBounds (B : ℕ) : ∃ q₀ : ℕ, ∀ q k : ℕ, q₀ ≤ q → k^3 ≤ q →
    q < (k+1)^3 → 20000 ≤ k ∧
    ∀ L : Fin q → Finset (Fin (k-1)), (k-1)^q ≤ (∏ i, (L i).card)*q^B →
    (∀ i, (L i).Nonempty) ∧ (Finset.univ.filter (fun i => (L i).card ≤ 15)).card ≤ 4*B ∧
    (Finset.univ.filter (fun i => L i ≠ Finset.univ)).card^2 ≤ k^3 := by
  classical
  obtain ⟨z₀,hz₀⟩ := polyThreshold (12*B)
  let K := 1000000 + z₀*z₀
  refine ⟨K^3, ?_⟩
  intro q k hq _ hu
  have lb : K ≤ k := by
    by_contra! h
    exact (not_lt_of_ge hq) (hu.trans_le (Nat.pow_le_pow_left h 3))
  have big : 1000000 ≤ k := by dsimp [K] at lb; omega
  refine ⟨by omega,?_⟩
  intro L den
  let c := k-1
  let b := k-2
  have cb : c = b+1 := by dsimp [c,b]; omega
  have cp : 0 < c := by omega
  have bp : 0 < b := by dsimp [b]; omega
  have all' (i : Fin q) : (L i).Nonempty := by
    apply Finset.card_pos.mp
    by_contra! no
    have h := Finset.prod_eq_zero (f := fun j => (L j).card) (Finset.mem_univ i) (by omega : (L i).card = 0)
    rw [h,zero_mul] at den
    exact (Nat.not_lt_of_le den) (pow_pos cp _)
  refine ⟨all',?_,?_⟩
  · let E := Finset.univ.filter (fun i => (L i).card ≤ 15)
    change E.card ≤ 4*B
    by_contra! no
    obtain ⟨S,sub,sz⟩ := Finset.exists_subset_card_eq (show 4*B+1 ≤ E.card from no)
    have bound := restrictedPower L den cp S 15 (fun i hi => (Finset.mem_filter.mp (sub hi)).2)
    rw [sz] at bound
    change c^(4*B+1) ≤ 15^(4*B+1)*q^B at bound
    have hq' := hu.le.trans (Nat.pow_le_pow_left (by dsimp [c]; omega : k+1 ≤ 2*c) 3)
    have cl : 15^4*8 ≤ c := by dsimp [c]; omega
    have b₁ : 15^4*q ≤ c^4 := calc
      _ ≤ _ := Nat.mul_le_mul_left _ hq'
      _ = (15^4*8)*c^3 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ cl
      _ = _ := by ring
    have b₂ := Nat.pow_le_pow_left b₁ B
    rw [mul_pow,← pow_mul,← pow_mul] at b₂
    have lt : 15^(4*B+1)*q^B < c^(4*B+1) := calc
      _ = (15^(4*B)*q^B)*15 := by rw [pow_succ]; ring
      _ ≤ _ := Nat.mul_le_mul_right 15 b₂
      _ < c^(4*B)*c := Nat.mul_lt_mul_of_pos_left (by dsimp [c]; omega) (pow_pos cp _)
      _ = _ := (pow_succ ..).symm
    omega
  · let D := Finset.univ.filter (fun i => L i ≠ Finset.univ)
    let z := k.sqrt
    have zlo : z₀ ≤ z := Nat.le_sqrt.mpr (by dsimp [K] at lb; omega)
    have ztwo : 2 ≤ z := Nat.le_sqrt.mpr (by omega)
    have zbound : q ≤ z^12 := calc
      _ ≤ _ := hu.le
      _ ≤ ((z+1)^2)^3 := Nat.pow_le_pow_left (by simpa [pow_two,z] using Nat.lt_succ_sqrt k) 3
      _ ≤ ((z^2)^2)^3 := Nat.pow_le_pow_left (Nat.pow_le_pow_left (by nlinarith : z+1 ≤ z^2) 2) 3
      _ = _ := by ring
    have qsmall : q^B < 2^z := by
      have h := Nat.pow_le_pow_left zbound B
      rw [← pow_mul] at h
      exact h.trans_lt (hz₀ z zlo)
    have msmall : D.card < k*z := by
      by_contra! no
      obtain ⟨S,sub,sz⟩ := Finset.exists_subset_card_eq no
      have bound := restrictedPower L den cp S b (by
        intro i hi
        have hne := (Finset.mem_filter.mp (sub hi)).2
        have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,hne⟩)
        rw [Finset.card_univ,Fintype.card_fin] at hlt
        dsimp [b]; omega)
      rw [sz] at bound
      have g := gain b (k-1)
      have ke : k-1+1 = k := by omega
      rw [ke,← cb] at g
      have bk : b^k = b*b^(k-1) := by conv_lhs => rw [← ke, pow_succ']
      have gb : 2*b^k ≤ c^k := calc
        _ = b^k + b*b^(k-1) := by omega
        _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ (by dsimp [b]; omega : b ≤ k)) _
        _ ≤ _ := g
      have gg := Nat.pow_le_pow_left gb z
      rw [mul_pow,← pow_mul,← pow_mul] at gg
      have endb := Nat.mul_lt_mul_of_pos_right qsmall (pow_pos bp (k*z))
      rw [Nat.mul_comm (b^(k*z))] at bound
      exact (not_lt_of_ge (gg.trans bound)) endb
    change D.card^2 ≤ k^3
    calc
      _ ≤ _ := Nat.pow_le_pow_left msmall.le 2
      _ = k^2*(z*z) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.sqrt_le k)
      _ = _ := by ring

private lemma smallCount {B q k : ℕ} {E : Finset (Fin q)} {S : Finset (Finset (Fin q))}
    (hk : 3 ≤ k) (hkq : k ≤ q) (hc : k^3 ≤ q) (he : E.card ≤ 4*B)
    (hS : ∀ K ∈ S, K.card = k ∧ 3 ≤ (K ∩ E).card) :
    S.card*q^2 ≤ 58*B^3*q.choose k := by
  have cnt := countHit E S hkq hk hS
  have ec : 6*E.card.choose 3 ≤ E.card^3 := by
    simpa only [Nat.descFactorial_eq_factorial_mul_choose, show Nat.factorial 3 = 6 by decide]
      using Nat.descFactorial_le_pow E.card 3
  have s := ec.trans (Nat.pow_le_pow_left he 3)
  rw [mul_pow] at s
  have ub : E.card.choose 3 ≤ 58*B^3 := by omega
  have scaled := cnt.trans (Nat.mul_le_mul_right (q.choose k) (Nat.mul_le_mul ub hc))
  apply Nat.le_of_mul_le_mul_right _ (show 0 < q by omega)
  convert scaled using 1 <;> ring

private lemma largeCount {q k : ℕ} {D : Finset (Fin q)} {S : Finset (Finset (Fin q))}
    (hk : 16 ≤ k) (hkq : k ≤ q) (hc : k^3 ≤ q) (hd : D.card^2 ≤ k^3)
    (hS : ∀ K ∈ S, K.card = k ∧ 16 ≤ (K ∩ D).card) :
    2*(S.card*q^2) ≤ q.choose k := by
  have cnt := countHit D S hkq hk hS
  have ec : D.card.choose 16 ≤ (k^3)^8 := calc
    _ ≤ D.card^16 := Nat.choose_le_pow .. 
    _ = (D.card^2)^8 := by ring
    _ ≤ _ := Nat.pow_le_pow_left hd 8
  have scale : 2*(D.card.choose 16*k^16) ≤ q^14 := calc
    _ ≤ k^2*((k^3)^8*k^16) :=
      Nat.mul_le_mul (by nlinarith : 2 ≤ k^2) (Nat.mul_le_mul_right _ ec)
    _ = (k^3)^14 := by ring
    _ ≤ _ := Nat.pow_le_pow_left hc 14
  have scaled : 2*(S.card*q^16) ≤ q^14*q.choose k := calc
    _ ≤ _ := Nat.mul_le_mul_left 2 cnt
    _ = (2*(D.card.choose 16*k^16))*q.choose k := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ scale
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (by omega : 0 < q) 14)
  convert scaled using 1 <;> ring

open Classical in
private lemma totalBound (B q k a d : ℕ) (w : Fin a → Fin d → ZMod 2) (t : Fin d → ZMod 2)
    (lab : Fin a → Fin q × Fin q) (L : Fin q → Finset (Fin (k-1)))
    (hk : 20000 ≤ k) (hc : k^3 ≤ q) (hi : Function.Injective lab)
    (ho : ∀ j, (lab j).1 < (lab j).2) (rej : Reject w t lab L)
    (hn : ∀ i, (L i).Nonempty)
    (he : (Finset.univ.filter (fun i => (L i).card ≤ 15)).card ≤ 4*B)
    (hd : (Finset.univ.filter (fun i => L i ≠ Finset.univ)).card^2 ≤ k^3) :
    ((layer q k).filter (Acc w t lab)).card*q^2 ≤
      ((layer q k).filter (BadPair L)).card*q^2 + (58*B^3+19)*q.choose k := by
  classical
  let D := Finset.univ.filter (fun i => L i ≠ Finset.univ)
  let E := Finset.univ.filter (fun i => (L i).card ≤ 15)
  let F := (layer q k).filter (Acc w t lab)
  let P := (layer q k).filter (BadPair L)
  let G := F.filter fun K => ¬ BadPair L K ∧ (K ∩ D).card ≤ 15 ∧ (K ∩ E).card ≤ 2
  let S := (layer q k).filter fun K => 3 ≤ (K ∩ E).card
  let T := (layer q k).filter fun K => 16 ≤ (K ∩ D).card
  choose y hy using hn
  have hkq : k ≤ q := by nlinarith [Nat.mul_self_le_mul_self hk]
  have full (i) (h : i ∉ D) : L i = Finset.univ := by simpa [D] using h
  have gc := countGood hi ho rej D full (by omega) G (by
    intro K hK
    obtain ⟨hF,hn',hD,hE⟩ := Finset.mem_filter.mp hK
    obtain ⟨h,hA⟩ := Finset.mem_filter.mp hF
    refine ⟨Finset.mem_powersetCard_univ.mp h,hA,hD,smallFeasible y hy K D E ?_ hD hE hn'⟩
    intro i h
    have : ¬ (L i).card ≤ 15 := by simpa [E] using h
    omega)
  have g := goodArith hk hc gc
  have s := smallCount (S := S) (E := E) (by omega) hkq hc he (by
    intro K hK
    exact ⟨Finset.mem_powersetCard_univ.mp (Finset.mem_filter.mp hK).1,(Finset.mem_filter.mp hK).2⟩)
  have tt := largeCount (S := T) (D := D) (by omega) hkq hc hd (by
    intro K hK
    exact ⟨Finset.mem_powersetCard_univ.mp (Finset.mem_filter.mp hK).1,(Finset.mem_filter.mp hK).2⟩)
  have sub : F ⊆ P ∪ G ∪ S ∪ T := by
    intro K hK
    have hk' := (Finset.mem_filter.mp hK).1
    by_cases hp : BadPair L K
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk',hp⟩)))
    by_cases ht : 16 ≤ (K ∩ D).card
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hk',ht⟩)
    by_cases hs : 3 ≤ (K ∩ E).card
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hk',hs⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hK,hp,by omega,by omega⟩)))
  have cc := (Finset.card_le_card sub).trans (Finset.card_union_le ..)
  have cc' := Finset.card_union_le (P ∪ G) S
  have cc'' := Finset.card_union_le P G
  have finalCount := Nat.mul_le_mul_right (q^2)
    (show F.card ≤ P.card + G.card + S.card + T.card by omega)
  change F.card*q^2 ≤ P.card*q^2 + (58*B^3+19)*q.choose k
  simp only [Nat.add_mul] at finalCount ⊢
  omega


end PEqualNP.Outside.L_clb_647

theorem PEqualNP.Outside.L_clb_647 : ∀ B : ℕ, ∃ q₀ : ℕ, ∀ (q k a d : ℕ) (w : Fin a → (Fin d → ZMod 2)) (t : Fin d → ZMod 2)
  (lab : Fin a → Fin q × Fin q) (L : Fin q → Finset (Fin (k - 1))),
  q₀ ≤ q → k ^ 3 ≤ q → q < (k + 1) ^ 3 →
  Function.Injective lab → (∀ j : Fin a, (lab j).1 < (lab j).2) →
  (k - 1) ^ q ≤ (∏ u : Fin q, (L u).card) * q ^ B →
  (∀ χ : Fin q → Fin (k - 1), (∀ u : Fin q, χ u ∈ L u) →
    t ∉ Submodule.span (ZMod 2) (Set.image w {j : Fin a | χ (lab j).1 ≠ χ (lab j).2})) →
  {K : Finset (Fin q) | K.card = k ∧ t ∈ Submodule.span (ZMod 2)
      (Set.image w {j : Fin a | (lab j).1 ∈ K ∧ (lab j).2 ∈ K ∧ (lab j).1 ≠ (lab j).2})}.ncard * q ^ 2 ≤
    {K : Finset (Fin q) | K.card = k ∧ ∃ u ∈ K, ∃ v ∈ K, u ≠ v ∧ (L u).card = 1 ∧ L u = L v}.ncard * q ^ 2 +
      (58 * B ^ 3 + 19) * q.choose k := by
  classical
  intro B
  obtain ⟨q₀,h₀⟩ := L_clb_647.densityBounds B
  refine ⟨q₀,?_⟩
  intro q k a d w t lab L hq hc hu hi ho den rej
  obtain ⟨hk,h⟩ := h₀ q k hq hc hu
  obtain ⟨hn,he,hd⟩ := h L den
  have bound := L_clb_647.totalBound B q k a d w t lab L hk hc hi ho rej hn he hd
  have count (p : Finset (Fin q) → Prop) [DecidablePred p] :
      {K : Finset (Fin q) | K.card = k ∧ p K}.ncard =
      ((L_clb_647.layer q k).filter p).card := by
    have eq : {K : Finset (Fin q) | K.card = k ∧ p K} =
        (↑((L_clb_647.layer q k).filter p) : Set (Finset (Fin q))) := by
      ext K
      simp [L_clb_647.layer]
    rw [eq, Set.ncard_coe_finset]
  rw [← count, ← count] at bound
  exact bound
