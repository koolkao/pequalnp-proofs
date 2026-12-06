import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_669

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
    {lab : Fin a → Fin q × Fin q} {Y : Set (Fin q → Fin (k-1))} {l : ℕ}
    (hi : Function.Injective lab) (ho : ∀ j, (lab j).1 < (lab j).2)
    (D : Finset (Fin q))
    (rej : ∀ f : Fin q → Fin (k-1), (∃ y ∈ Y, ∀ u ∈ D, f u = y u) →
      t ∉ Submodule.span (ZMod 2) (w '' {j : Fin a | f (lab j).1 ≠ f (lab j).2}))
    (hk : 5 ≤ k) (G : Finset (Finset (Fin q)))
    (good : ∀ K ∈ G, K.card = k ∧ Acc w t lab K ∧ (K ∩ D).card ≤ l ∧ (∃ y ∈ Y, Set.InjOn y (K ∩ D))) :
    G.card * (k-l).choose 3 ≤ 3*q * q.choose (k-3) := by
  classical
  let F := layer q (k-3)
  let rel (A K : Finset (Fin q)) := A ⊆ K ∧ Disjoint (K \ A) D
  have low (K) (hK : K ∈ G) :
      (k-l).choose 3 ≤ (F.filter fun A => rel A K).card := by
    obtain ⟨hc,_,ht,_⟩ := good K hK
    have h := Finset.card_sdiff_add_card_inter K D
    have hle := Nat.choose_le_choose 3 (show k-l ≤ (K \ D).card by omega)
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
    let L (i : Fin q) : Finset (Fin (k-1)) := if i ∈ D then {y i} else Finset.univ
    have hl (u) (hu : u ∉ D) : L u = Finset.univ := by simp [L,hu]
    have yl' (u) : y u ∈ L u := by by_cases h : u ∈ D <;> simp [L,h]
    have rej' : Reject w t lab L := by
      intro f hf
      exact rej f ⟨y,yl,fun u hu => by simpa [L,hu] using hf u⟩
    have af := enlarge (L := L) (A := A ∩ D) (K := A)
      ⟨y,yl',yi.mono (by exact_mod_cast sub)⟩ Finset.inter_subset_left (by omega)
      (fun i h hn => hl i (fun e => hn (Finset.mem_inter.mpr ⟨h,e⟩)))
    apply tripleCount hi ho rej' A (by omega) hk af H
    intro J hJ
    obtain ⟨I,hI,rfl⟩ := Finset.mem_image.mp hJ
    have hh := memT hI
    obtain ⟨ic,ia,_,_⟩ := good I hh.1
    refine ⟨?_,Finset.disjoint_sdiff,fun i h => hl i (Finset.disjoint_left.mp hh.2.2 h),?_⟩
    · rw [Finset.card_sdiff_of_subset hh.2.1,ic,ac]; omega
    · rwa [back hI]
  calc
    _ = ∑ _K ∈ G, (k-l).choose 3 := by simp
    _ ≤ _ := Finset.sum_le_sum low
    _ = ∑ A ∈ F, (G.filter fun K => rel A K).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
    _ ≤ _ := Finset.sum_le_sum up
    _ = _ := by simp [F,layer,Nat.mul_comm]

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

private lemma goodArith {q k g l : ℕ} (hkl : 1000*(l+3) ≤ k) (hk : 20000 ≤ k) (hq : k^3 ≤ q)
    (h : g * (k-l).choose 3 ≤ 3*q*q.choose (k-3)) :
    2*(g*q^2) ≤ 37*q.choose k := by
  have hkq : 1000*k ≤ q := by nlinarith [Nat.mul_self_le_mul_self hk]
  have kk : k-(k-3) = 3 := by omega
  have id := Nat.choose_mul (n := q) (k := k) (s := k-3) (by omega)
  rw [kk,Nat.choose_symm (by omega : 3 ≤ k)] at id
  have b := Nat.mul_le_mul_right ((q-(k-3)).choose 3) h
  have b' : g * (k-l).choose 3 * (q-(k-3)).choose 3 ≤ 3*q*(q.choose k * k.choose 3) := by
    rwa [id,← Nat.mul_assoc]
  have lo (n : ℕ) : (n+1-3)^3 ≤ 6 * n.choose 3 := by
    simpa only [Nat.descFactorial_eq_factorial_mul_choose, show Nat.factorial 3 = 6 by decide] using Nat.pow_sub_le_descFactorial n 3
  have l₃ : 6*k.choose 3 ≤ k^3 := by
    simpa only [Nat.descFactorial_eq_factorial_mul_choose, show Nat.factorial 3 = 6 by decide] using Nat.descFactorial_le_pow k 3
  have w₁ : 999*k ≤ 1000*(k-l+1-3) := by omega
  have w₂ : 999*q ≤ 1000*(q-(k-3)+1-3) := by omega
  have sc (m n : ℕ) (w : 999*m ≤ 1000*(n+1-3)) :
      999^3*m^3 ≤ 1000^3*(6*n.choose 3) := by
    rw [← mul_pow]
    exact (Nat.pow_le_pow_left w 3).trans (by rw [mul_pow]; exact Nat.mul_le_mul_left _ (lo n))
  have main : 999^6 * (g*q^2) * (k^3*q) ≤ 18 * 1000^6 * q.choose k * (k^3*q) := calc
    _ = g * ((999^3*k^3)*(999^3*q^3)) := by ring
    _ ≤ g * ((1000^3*(6*(k-l).choose 3))*(1000^3*(6*(q-(k-3)).choose 3))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (sc _ _ w₁) (sc _ _ w₂))
    _ = (1000^6*36)*(g*(k-l).choose 3*(q-(k-3)).choose 3) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ b'
    _ = (18*1000^6*q.choose k*q)*(6*k.choose 3) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ l₃
    _ = _ := by ring
  have hp : 0 < k^3*q := Nat.mul_pos (pow_pos (by omega) _) (by omega)
  have fin := Nat.le_of_mul_le_mul_right main hp
  norm_num at fin
  omega


private lemma floorBound {x c v M : ℕ} (hv : 0 < v) (hcv : v < c)
    (h : x*v^(M+1) < c^(M+1)) :
    ⌊Real.log (x : ℝ) / Real.log ((c : ℝ) / v)⌋₊ ≤ M := by
  by_cases hx : x = 0
  · simp [hx]
  have hx' : 0 < x := by omega
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  have base : (1 : ℝ) < (c : ℝ)/v := (one_lt_div hv').mpr (by exact_mod_cast hcv)
  have hh : (x : ℝ) < ((c : ℝ)/v)^(M+1) := by
    rw [div_pow,lt_div_iff₀ (pow_pos hv' _)]
    exact_mod_cast h
  have lg := Real.log_lt_log (by exact_mod_cast hx') hh
  rw [Real.log_pow] at lg
  have lt : Real.log (x : ℝ) / Real.log ((c : ℝ) / v) < ((M+1 : ℕ) : ℝ) :=
    (div_lt_iff₀ (Real.log_pos base)).mpr lg
  exact Nat.le_of_lt_succ ((Nat.floor_lt' (by omega)).mpr lt)

private lemma scaleFloor {A q B c V v x : ℕ} (hv : 0 < v) (hv' : v ≤ V)
    (hcv : v < c) (hx : x ≤ A*q^B) (hq : q ≤ 8*c^3)
    (hc : A*8^B*V^(3*B+1) < c) :
    ⌊Real.log (x : ℝ) / Real.log ((c : ℝ)/v)⌋₊ ≤ 3*B := by
  apply floorBound hv hcv
  calc
    x*v^(3*B+1) ≤ (A*(8*c^3)^B)*V^(3*B+1) :=
      Nat.mul_le_mul (hx.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq B)))
        (Nat.pow_le_pow_left hv' _)
    _ = (A*8^B*V^(3*B+1))*c^(3*B) := by rw [mul_pow,← pow_mul]; ring
    _ < c*c^(3*B) := Nat.mul_lt_mul_of_pos_right hc (pow_pos (by omega) _)
    _ = _ := by rw [pow_succ]; ring

private lemma tailScale {m q k N : ℕ} (hN : 1 ≤ N) (hq : k^3 ≤ q)
    (hd : m^(3*N) ≤ q^(2*N-1)) : m^(6*N)*k^(6*N) ≤ q^(6*N-2) := by
  have hm := Nat.pow_le_pow_left hd 2
  have hk := Nat.pow_le_pow_left hq (2*N)
  rw [← pow_mul,← pow_mul] at hm
  rw [← pow_mul] at hk
  rw [show 3*N*2 = 6*N by omega] at hm
  rw [show 3*(2*N) = 6*N by omega] at hk
  have h := Nat.mul_le_mul hm hk
  rwa [← pow_add, show (2*N-1)*2 + 2*N = 6*N-2 by omega] at h

open Classical in
private noncomputable def witnessGate (D : Finset (Fin q)) (Y : Set (Fin q → Fin c))
    (G : Fin q → Fin q → Bool) : Bool :=
  decide (∀ y ∈ Y, ∃ i ∈ D, ∃ j ∈ D, y i = y j ∧ G i j = true)

private lemma gateMono (D : Finset (Fin q)) (Y : Set (Fin q → Fin c))
    (G H : Fin q → Fin q → Bool) (h : ∀ i j, G i j ≤ H i j) :
    witnessGate D Y G ≤ witnessGate D Y H := by
  classical
  simp only [witnessGate,Bool.le_iff_imp,decide_eq_true_eq]
  intro hg y hy
  obtain ⟨i,hi,j,hj,e,ht⟩ := hg y hy
  exact ⟨i,hi,j,hj,e,(Bool.le_iff_imp.mp (h i j)) ht⟩

private lemma gateReject (D : Finset (Fin q)) (Y : Set (Fin q → Fin c))
    (f : Fin q → Fin c) (h : ∃ y ∈ Y, ∀ u ∈ D, f u = y u) :
    witnessGate D Y (fun i j => decide (f i ≠ f j)) = false := by
  classical
  obtain ⟨y,hy,he⟩ := h
  simp only [witnessGate,decide_eq_false_iff_not,decide_eq_true_eq]
  intro hg
  obtain ⟨i,hi,j,hj,e,hne⟩ := hg y hy
  exact hne ((he i hi).trans (e.trans (he j hj).symm))

private abbrev Small (D : Finset (Fin q)) (Y : Set (Fin q → Fin c)) (l : ℕ)
    (K : Finset (Fin q)) :=
  ∃ X : Finset (Fin q), X ⊆ K ∧ 2 ≤ X.card ∧ X.card ≤ l ∧
    witnessGate D Y (fun i j => decide (i ∈ X ∧ j ∈ X ∧ i ≠ j)) = true

private lemma smallWitness {D K : Finset (Fin q)} {Y : Set (Fin q → Fin c)} {l : ℕ}
    (yn : Y.Nonempty) (hc : (K ∩ D).card ≤ l)
    (hf : ¬ ∃ y ∈ Y, Set.InjOn y (K ∩ D : Finset (Fin q))) : Small D Y l K := by
  classical
  let X := K ∩ D
  have pairs (y) (hy : y ∈ Y) : ∃ i ∈ X, ∃ j ∈ X, y i = y j ∧ i ≠ j := by
    by_contra! h
    exact hf ⟨y,hy,fun i hi j hj eq => h i hi j hj eq⟩
  obtain ⟨y,hy⟩ := yn
  obtain ⟨i,hi,j,hj,_,hne⟩ := pairs y hy
  refine ⟨X,Finset.inter_subset_left,Finset.one_lt_card.mpr ⟨i,hi,j,hj,hne⟩,hc,?_⟩
  simp only [witnessGate,decide_eq_true_eq]
  intro f h
  obtain ⟨u,hu,v,hv,eq,ne⟩ := pairs f h
  exact ⟨u,(Finset.mem_inter.mp hu).2,v,(Finset.mem_inter.mp hv).2,eq,hu,hv,ne⟩

private lemma countLayer (p : Finset (Fin q) → Prop) [DecidablePred p] :
    {K : Finset (Fin q) | K.card = k ∧ p K}.ncard = ((layer q k).filter p).card := by
  have eq : {K : Finset (Fin q) | K.card = k ∧ p K} =
      (↑((layer q k).filter p) : Set (Finset (Fin q))) := by
    ext K
    simp [layer]
  rw [eq, Set.ncard_coe_finset]

private lemma reduction {w : Fin a → Fin d → ZMod 2} {t : Fin d → ZMod 2}
    {lab : Fin a → Fin q × Fin q} {D : Finset (Fin q)} {Y : Set (Fin q → Fin (k-1))}
    {N : ℕ} (hN : 1 ≤ N) (hi : Function.Injective lab) (ho : ∀ j, (lab j).1 < (lab j).2)
    (yn : Y.Nonempty)
    (rej : ∀ f : Fin q → Fin (k-1), (∃ y ∈ Y, ∀ u ∈ D, f u = y u) →
      t ∉ Submodule.span (ZMod 2) (w '' {j : Fin a | f (lab j).1 ≠ f (lab j).2}))
    (hk : 20000 ≤ k) (hl : 1000*(6*N+3) ≤ k) (hq : k^3 ≤ q)
    (hd : D.card^(3*N) ≤ q^(2*N-1)) :
    {K : Finset (Fin q) | K.card = k ∧ Acc w t lab K}.ncard * (q*(q-1)) ≤
    {K : Finset (Fin q) | K.card = k ∧ Small D Y (6*N) K}.ncard * (q*(q-1)) +
      20*q.choose k := by
  classical
  let l := 6*N
  let F := (layer q k).filter (Acc w t lab)
  let W := (layer q k).filter (Small D Y l)
  let G := F.filter fun K => (K ∩ D).card ≤ l ∧ ∃ y ∈ Y, Set.InjOn y (K ∩ D : Finset (Fin q))
  let T := (layer q k).filter fun K => l ≤ (K ∩ D).card
  have kg : k ≤ q := by nlinarith [Nat.mul_self_le_mul_self hk]
  have hG := countGood hi ho D rej (by omega) G (l := l) (by
    intro K hK
    obtain ⟨hF,hg⟩ := mem_filter.mp hK
    obtain ⟨hm,ha⟩ := mem_filter.mp hF
    exact ⟨mem_powersetCard_univ.mp hm,ha,by simpa only [Finset.coe_inter] using hg⟩)
  have gg := goodArith hl hk hq hG
  have tt := countHit D T kg (show l ≤ k by dsimp [l]; omega) (by
    intro K hK
    exact ⟨mem_powersetCard_univ.mp (mem_filter.mp hK).1,(mem_filter.mp hK).2⟩)
  have ts : D.card.choose l * k^l ≤ q^(l-2) :=
    (Nat.mul_le_mul_right _ (Nat.choose_le_pow ..)).trans (tailScale hN hq hd)
  have tb : T.card*q^2 ≤ q.choose k := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos (by omega : 0 < q) (l-2))
    have e : 2+(l-2) = l := by dsimp [l]; omega
    rw [Nat.mul_assoc,← pow_add,e,Nat.mul_comm (q.choose k)]
    exact tt.trans (Nat.mul_le_mul_right _ ts)
  have sub : F ⊆ W ∪ G ∪ T := by
    intro K hK
    have h := (mem_filter.mp hK).1
    by_cases hc : (K ∩ D).card ≤ l
    · by_cases hf : ∃ y ∈ Y, Set.InjOn y (K ∩ D : Finset (Fin q))
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hK,hc,hf⟩))
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨h,smallWitness yn hc hf⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨h,by omega⟩)
  have cards := (card_le_card sub).trans (card_union_le ..)
  have cards' := card_union_le W G
  have sc := Nat.mul_le_mul_right (q*(q-1)) (show F.card ≤ W.card + (G.card+T.card) by omega)
  have rem : (G.card+T.card)*(q*(q-1)) ≤ (G.card+T.card)*q^2 := by
    apply Nat.mul_le_mul_left
    rw [sq]
    exact Nat.mul_le_mul_left _ (Nat.sub_le ..)
  simp only [Nat.add_mul] at rem sc
  rw [countLayer,countLayer]
  change F.card*_ ≤ W.card*_ + _
  omega

private lemma finishBound {f s C q k P A J : ℕ} (hk : 20000 ≤ k) (hc : k^3 ≤ q)
    (hj : J ≤ k) (hp : P ≤ A)
    (hred : f*(q*(q-1)) ≤ s*(q*(q-1))+20*C)
    (hmain : s*(q*(q-1)*(q-2)) ≤
      (P*(k*(k-1)*(q-2))+J*(k*(k-1)*(k-2)))*C) :
    f*(q*(q-1)) ≤ (A+1)*(k*(k-1))*C := by
  have h₁ : 2*(J*(k-2)) ≤ q-2 := by
    have b := Nat.mul_le_mul hj (Nat.sub_le k 2)
    have b' : 3*k^2 ≤ k^3 := by nlinarith only [Nat.mul_le_mul_right (k^2) (show 3 ≤ k by omega)]
    have : 2*k^2+2 ≤ q := by nlinarith [Nat.mul_self_le_mul_self hk]
    nlinarith [Nat.sub_add_cancel (show 2 ≤ q by omega)]
  have h₂ : 40 ≤ k*(k-1) := by
    have := Nat.mul_le_mul (show 10 ≤ k by omega) (show 10 ≤ k-1 by omega)
    omega
  have err : J*(k*(k-1)*(k-2)) + 20*(q-2) ≤ k*(k-1)*(q-2) := by
    nlinarith only [Nat.mul_le_mul_left (k*(k-1)) h₁,Nat.mul_le_mul_right (q-2) h₂]
  have qbig := (Nat.pow_le_pow_left hk 3).trans hc
  apply Nat.le_of_mul_le_mul_right _ (show 0 < q-2 by omega)
  calc
    _ ≤ (s*(q*(q-1))+20*C)*(q-2) := Nat.mul_le_mul_right _ hred
    _ = s*(q*(q-1)*(q-2))+20*(q-2)*C := by ring
    _ ≤ _ := Nat.add_le_add_right hmain _
    _ = (P*(k*(k-1)*(q-2))+(J*(k*(k-1)*(k-2))+20*(q-2)))*C := by ring
    _ ≤ (A*(k*(k-1)*(q-2))+k*(k-1)*(q-2))*C :=
      Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul_right _ hp) err)
    _ = _ := by ring

end PEqualNP.Outside.L_clb_669

theorem PEqualNP.Outside.L_clb_669 : (∀ (q c k l b e r' t D R : ℕ) (g : (Fin q → Fin q → Bool) → Bool),
  (∀ G H : Fin q → Fin q → Bool, (∀ i j : Fin q, G i j ≤ H i j) → g G ≤ g H) →
  2 ≤ l → 3 ≤ k → l * (l - 1) < 2 * c → 0 < b →
  b * c ^ q ≤ {χ : Fin q → Fin c | g (fun i j => decide (χ i ≠ χ j)) = false}.ncard * e →
  r' = ⌊Real.log ((e : ℝ) / b) / Real.log ((c : ℝ) / l.choose 2)⌋₊ →
  t = (r' * l) ^ 2 →
  D = ⌊Real.log (2 * (t : ℝ) ^ 2 * e / b) / Real.log ((c : ℝ) / l.choose 2)⌋₊ + 1 →
  R = ⌊Real.log (2 * (e : ℝ) / b) / Real.log (c : ℝ)⌋₊ →
  {K : Finset (Fin q) | K.card = k ∧ ∃ X : Finset (Fin q), X ⊆ K ∧ 2 ≤ X.card ∧ X.card ≤ l ∧
      g (fun i j => decide (i ∈ X ∧ j ∈ X ∧ i ≠ j)) = true}.ncard * (q * (q - 1) * (q - 2)) ≤
    ((R + 1).choose 2 * (k * (k - 1) * (q - 2)) +
      (t.choose 3 + t.choose 2 * (D - 1) * (l - 2)) * (k * (k - 1) * (k - 2))) * q.choose k) →
∀ B N : ℕ, 1 ≤ N → ∃ q₀ : ℕ, ∀ (q k a d : ℕ) (w : Fin a → (Fin d → ZMod 2)) (t : Fin d → ZMod 2)
  (lab : Fin a → Fin q × Fin q) (D : Finset (Fin q)) (Y : Set (Fin q → Fin (k - 1))),
  q₀ ≤ q → k ^ 3 ≤ q → q < (k + 1) ^ 3 →
  Function.Injective lab → (∀ j : Fin a, (lab j).1 < (lab j).2) →
  D.card ^ (3 * N) ≤ q ^ (2 * N - 1) →
  (k - 1) ^ q ≤ {χ : Fin q → Fin (k - 1) | ∃ y ∈ Y, ∀ u ∈ D, χ u = y u}.ncard * q ^ B →
  (∀ χ : Fin q → Fin (k - 1), (∃ y ∈ Y, ∀ u ∈ D, χ u = y u) →
    t ∉ Submodule.span (ZMod 2) (Set.image w {j : Fin a | χ (lab j).1 ≠ χ (lab j).2})) →
  {K : Finset (Fin q) | K.card = k ∧ t ∈ Submodule.span (ZMod 2)
      (Set.image w {j : Fin a | (lab j).1 ∈ K ∧ (lab j).2 ∈ K ∧ (lab j).1 ≠ (lab j).2})}.ncard * (q * (q - 1)) ≤
    ((3 * B + 1).choose 2 + 1) * (k * (k - 1)) * q.choose k := by
  open PEqualNP.Outside.L_clb_669 in
  classical
  intro H B N hN
  let l := 6*N
  let V := l.choose 2
  let M := 3*B
  let T := (M*l)^2
  let A := 2*(T+1)^2
  let J := T.choose 3 + T.choose 2*M*(l-2)
  let K₀ := 20000 + 1000*(l+3) + A*8^B*V^(M+1) + l*l + V + J
  refine ⟨(K₀+2)^3,?_⟩
  intro q k a d w t lab D Y hq₀ hq hu hi ho hd hden hrej
  have hk₀ : K₀+2 ≤ k := by
    have h := (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mp (hq₀.trans_lt hu)
    omega
  have hk : 20000 ≤ k := by dsimp [K₀] at hk₀; omega
  have hkl : 1000*(l+3) ≤ k := by dsimp [K₀] at hk₀; omega
  let c := k-1
  have hl : 2 ≤ l := by dsimp [l]; omega
  have vv : 0 < V := Nat.choose_pos hl
  have vc : V < c := by dsimp [K₀] at hk₀; dsimp [c]; omega
  have sc : A*8^B*V^(3*B+1) < c := by change A*8^B*V^(M+1) < k-1; dsimp [K₀] at hk₀; omega
  have qsmall : q ≤ 8*c^3 := by
    have h := Nat.pow_le_pow_left (show k+1 ≤ 2*c by dsimp [c]; omega) 3
    rw [mul_pow] at h
    omega
  let e := q^B
  let r := ⌊Real.log (e : ℝ) / Real.log ((c : ℝ)/V)⌋₊
  let u := (r*l)^2
  let p := ⌊Real.log ((2*u^2*e : ℕ) : ℝ) / Real.log ((c : ℝ)/V)⌋₊
  let R := ⌊Real.log ((2*e : ℕ) : ℝ) / Real.log (c : ℝ)⌋₊
  have ha : 2 ≤ A := Nat.mul_le_mul_left 2 (show 1 ≤ (T+1)^2 from Nat.one_le_pow _ _ (by omega))
  have hr : r ≤ M := scaleFloor vv (le_refl V) vc (by
    simpa only [one_mul] using Nat.mul_le_mul_right e (show 1 ≤ A by omega)) qsmall sc
  have ht : u ≤ T := Nat.pow_le_pow_left (Nat.mul_le_mul_right l hr) 2
  have hA : 2*u^2 ≤ A := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega : u ≤ T+1) 2)
  have hp : p ≤ M := scaleFloor vv (le_refl V) vc (Nat.mul_le_mul_right e hA) qsmall sc
  have hR : R ≤ M := by
    have v := scaleFloor (by decide : 0 < 1) vv (by omega : 1 < c)
      (Nat.mul_le_mul_right e ha) qsmall sc
    simpa only [Nat.cast_one,div_one] using v
  have hj : u.choose 3 + u.choose 2*((p+1)-1)*(l-2) ≤ k := calc
    _ ≤ J := Nat.add_le_add (Nat.choose_le_choose 3 ht) (Nat.mul_le_mul_right _
      (Nat.mul_le_mul (Nat.choose_le_choose 2 ht) (by simpa using hp)))
    _ ≤ _ := by dsimp [K₀] at hk₀; omega
  let cyl := {f : Fin q → Fin (k-1) | ∃ y ∈ Y, ∀ i ∈ D, f i = y i}
  have cypos : 0 < cyl.ncard := by
    by_contra! h
    change (k-1)^q ≤ cyl.ncard * q^B at hden
    rw [Nat.eq_zero_of_le_zero h,zero_mul] at hden
    exact (Nat.not_le_of_gt (pow_pos (by omega : 0 < k-1) q)) hden
  obtain ⟨f,hf⟩ := (Set.ncard_pos (Set.toFinite cyl)).mp cypos
  obtain ⟨y,hy,_⟩ := hf
  have hred := reduction hN hi ho ⟨y,hy⟩ hrej hk hkl hq hd
  have sub : cyl ⊆ {f : Fin q → Fin (k-1) | witnessGate D Y (fun i j => decide (f i ≠ f j)) = false} :=
    fun f hf => gateReject D Y f hf
  have sh := H q c k l 1 e r u (p+1) R (witnessGate D Y) (gateMono D Y) hl (by omega)
    (by
      have h := Nat.mul_le_mul_left l (Nat.sub_le l 1)
      dsimp [K₀] at hk₀
      dsimp [c]
      omega) (by decide)
    (by rw [one_mul]; exact hden.trans (Nat.mul_le_mul_right e (Set.ncard_le_ncard sub)))
    (by simp [r,V]) rfl (by simp [p,V]) (by simp [R])
  exact finishBound hk hq hj (Nat.choose_le_choose 2 (Nat.add_le_add_right hR 1)) hred sh
