import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_568

private abbrev BlockPair (k : ℕ) := {p : Fin k × Fin k // p.1 < p.2}
private abbrev Edge (k B : ℕ) := BlockPair k × (Fin B × Fin B)

private theorem countPair (k : ℕ) : Fintype.card (BlockPair k) = k.choose 2 := by
  classical
  let S := (Finset.univ : Finset (Fin k)).powersetCard 2
  let f (p : BlockPair k) : S := ⟨{p.val.1,p.val.2}, Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _, Finset.card_pair p.property.ne⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨⟨a,b⟩,hab⟩ ⟨⟨c,d⟩,hcd⟩ he
      change a < b at hab
      change c < d at hcd
      have he' : ({a,b} : Finset _) = {c,d} := congrArg Subtype.val he
      have ha : a ∈ ({c,d} : Finset _) := he' ▸ Finset.mem_insert_self _ _
      have hb : b ∈ ({c,d} : Finset _) := he' ▸ (by simp : b ∈ ({a,b} : Finset _))
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first | rfl | omega
    · rintro ⟨s,hs⟩
      obtain ⟨a,b,hn,rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
      rcases lt_or_gt_of_ne hn with h | h
      · exact ⟨⟨(a,b),h⟩,rfl⟩
      · exact ⟨⟨(b,a),h⟩,Subtype.ext (Finset.pair_comm _ _)⟩
  simpa [S] using Fintype.card_congr (Equiv.ofBijective f hf)

private theorem countEdge (k B : ℕ) : Fintype.card (Edge k B) = k.choose 2 * B^2 := by
  rw [Fintype.card_prod, countPair, Fintype.card_prod]
  simp [sq]

private def chosen {k B} (c : Fin k → Fin B) (p : BlockPair k) : Edge k B :=
  (p, c p.val.1, c p.val.2)

private def monoEdge {k B n} (χ : Fin k × Fin B → Fin n) (e : Edge k B) :=
  χ (e.1.val.1,e.2.1) = χ (e.1.val.2,e.2.2)

private def balanced {k b n} (χ : Fin k × Fin (b*n) → Fin n) :=
  ∀ i col, (Finset.univ.filter (fun u => χ (i,u) = col)).card = b

private theorem liftColors {k b n} (hb : 0 < b) (c : Fin k → Fin (b*n)) (g : Fin k → Fin n) :
    ∃ χ : Fin k × Fin (b*n) → Fin n, balanced χ ∧ ∀ i, χ (i,c i) = g i := by
  let t (i : Fin k) := (Equiv.swap (c i) (finProdFinEquiv (⟨0,hb⟩,g i))).trans
    (finProdFinEquiv (m := b) (n := n)).symm
  refine ⟨fun x => (t x.1 x.2).2, ?_, ?_⟩
  · intro i col
    let e : {u : Fin (b*n) // (t i u).2 = col} ≃ Fin b :=
      { toFun := fun u => (t i u.val).1
        invFun := fun a => ⟨(t i).symm (a,col), by simp⟩
        left_inv := by
          intro u
          apply Subtype.ext
          apply (t i).injective
          rw [Equiv.apply_symm_apply]
          exact Prod.ext rfl u.property.symm
        right_inv := by intro a; simp }
    simpa [Fintype.card_subtype] using Fintype.card_congr e
  · intro i
    simp [t]

private theorem uniqueColors {k} (p : BlockPair k) :
    ∃ g : Fin k → Fin (k-1), ∀ q : BlockPair k, g q.val.1 = g q.val.2 ↔ q = p := by
  classical
  let a := p.val.1
  let b := p.val.2
  have hab : a < b := p.property
  let E : {i : Fin k // i ≠ b} ≃ Fin (k-1) :=
    Fintype.equivOfCardEq (by simp [Fintype.card_subtype_compl])
  let f (i : Fin k) : {i : Fin k // i ≠ b} := if h : i = b then ⟨a,hab.ne⟩ else ⟨i,h⟩
  refine ⟨fun i => E (f i), fun q => ?_⟩
  rw [E.injective.eq_iff]
  constructor
  · intro h
    have hv := congrArg Subtype.val h
    have hq := q.property
    apply Subtype.ext
    apply Prod.ext
    all_goals
      dsimp [f] at hv
      split at hv <;> split at hv <;> dsimp at hv <;>
        first | assumption | omega
  · intro h
    subst q
    simp [f, show p.val.1 ≠ b from hab.ne, b, a]

private theorem pick {k B} (e : Edge k B) : ∃ c, chosen c e.1 = e := by
  let c (i : Fin k) := if i = e.1.val.1 then e.2.1 else e.2.2
  exact ⟨c, by simp [chosen,c,e.1.property.ne']⟩

private theorem fitColors {k b} (hb : 0 < b)
    {χ : Fin k × Fin (b*(k-1)) → Fin (k-1)} (hχ : balanced χ)
    (e : Edge k (b*(k-1))) (hm : monoEdge χ e) :
    ∃ c, chosen c e.1 = e ∧ ∀ q, monoEdge χ (chosen c q) ↔ q = e.1 := by
  classical
  obtain ⟨g,hg⟩ := uniqueColors e.1
  let a := e.1.val.1
  let z := e.1.val.2
  let σ := Equiv.swap (g a) (χ (a,e.2.1))
  have hz : g z = g a := ((hg e.1).mpr rfl).symm
  have hx (i : Fin k) : ∃ u, χ (i,u) = σ (g i) := by
    have hh := hχ i (σ (g i))
    obtain ⟨u,hu⟩ := Finset.card_pos.mp (hh ▸ hb)
    exact ⟨u,(Finset.mem_filter.mp hu).2⟩
  choose x hx using hx
  let c (i : Fin k) := if i = a then e.2.1 else if i = z then e.2.2 else x i
  have hc (i : Fin k) : χ (i,c i) = σ (g i) := by
    by_cases hi : i = a
    · subst i
      simp [c,σ]
    · by_cases hj : i = z
      · subst i
        simpa [c,hi,hz,σ] using hm.symm
      · simpa [c,hi,hj] using hx i
  refine ⟨c, by simp [chosen,c,a,z,e.1.property.ne'], fun q => ?_⟩
  change χ (q.val.1,c q.val.1) = χ (q.val.2,c q.val.2) ↔ _
  rw [hc,hc,σ.injective.eq_iff,hg]

private def orient {k B} (x y : Fin k × Fin B) (h : x.1 ≠ y.1) : Edge k B :=
  if h' : x.1 < y.1 then (⟨(x.1,y.1),h'⟩,x.2,y.2)
  else (⟨(y.1,x.1),lt_of_le_of_ne (le_of_not_gt h') h.symm⟩,y.2,x.2)

private theorem orientChosen {k B} (x y : Fin k × Fin B) (h : x.1 ≠ y.1)
    (c : Fin k → Fin B) :
    orient x y h = chosen c (orient x y h).1 ↔ c x.1 = x.2 ∧ c y.1 = y.2 := by
  unfold orient
  split <;> simp [chosen,eq_comm,and_comm]

private theorem orientMono {k B n} (x y : Fin k × Fin B) (h : x.1 ≠ y.1)
    (χ : Fin k × Fin B → Fin n) :
    monoEdge χ (orient x y h) ↔ χ x = χ y := by
  unfold orient
  split <;> simp [monoEdge,eq_comm]

private theorem coeff {F I E : Type} [Field F] [Fintype I] [AddCommGroup E] [Module F E]
    (v : I → E) (S : Set I) (τ : E) (h : τ ∈ Submodule.span F (v '' S)) :
    ∃ a : I → F, (∀ i, i ∉ S → a i = 0) ∧ ∑ i, a i • v i = τ := by
  classical
  obtain ⟨u, hu, c, hc⟩ := (Submodule.mem_span_image_iff_exists_fun F).mp h
  let a (i : I) : F := if hi : i ∈ u then c ⟨i, hi⟩ else 0
  refine ⟨a, fun i hi => by
    show (if hi : i ∈ u then c ⟨i, hi⟩ else 0) = 0
    rw [dite_eq_right_iff]
    intro h
    exact absurd (hu h) hi, ?_⟩
  calc
    ∑ i, a i • v i = ∑ i ∈ u, a i • v i := (Finset.sum_subset (Finset.subset_univ _) (by
      intro i _ hi
      simp [a, hi])).symm
    _ = ∑ i : u, a i • v i := (Finset.sum_coe_sort u _).symm
    _ = τ := by simpa [a] using hc

private theorem separate {F I E : Type} [Field F] [AddCommGroup E] [Module F E]
    (v : I → E) (S : Set I) (τ : E) (h : τ ∉ Submodule.span F (v '' S)) :
    ∃ f : E →ₗ[F] F, f τ = 1 ∧ ∀ i ∈ S, f (v i) = 0 := by
  obtain ⟨f, hf, hτ⟩ := LinearMap.exists_extend_of_notMem 0 h (1 : F)
  refine ⟨f, hτ, fun i hi => ?_⟩
  exact LinearMap.congr_fun hf ⟨v i, Submodule.subset_span ⟨i, hi, rfl⟩⟩

private theorem isolate {k b} (hb : 0 < b) (c : Fin k → Fin (b*(k-1))) (p : BlockPair k) :
    ∃ χ, balanced χ ∧ ∀ q, monoEdge χ (chosen c q) ↔ q = p := by
  obtain ⟨g,hg⟩ := uniqueColors p
  obtain ⟨χ,hχ,ha⟩ := liftColors hb c g
  refine ⟨χ,hχ,fun q => ?_⟩
  change χ (q.val.1,c q.val.1) = χ (q.val.2,c q.val.2) ↔ _
  rw [ha,ha,hg]

private theorem doubleColors {k} (hk : 4 ≤ k) :
    ∃ (p r : BlockPair k) (g : Fin k → Fin (k-1)), p ≠ r ∧
      ∀ q : BlockPair k, g q.val.1 = g q.val.2 ↔ q = p ∨ q = r := by
  let p : BlockPair k := ⟨(⟨0,by omega⟩,⟨1,by omega⟩),by change 0 < 1; decide⟩
  let r : BlockPair k := ⟨(⟨2,by omega⟩,⟨3,by omega⟩),by change 2 < 3; decide⟩
  let g (i : Fin k) : Fin (k-1) :=
    ⟨if i.val < 2 then 0 else if i.val < 4 then 1 else i.val-2, by split_ifs <;> omega⟩
  refine ⟨p,r,g,fun h => ?_,fun q => ⟨fun h => ?_, ?_⟩⟩
  · have := congrArg (fun q : BlockPair k => q.val.1.val) h
    change 0 = 2 at this
    omega
  · have H := congrArg Fin.val h
    have Hq : q.val.1.val < q.val.2.val := q.property
    simp only [g] at H
    have hh : (q.val.1.val = 0 ∧ q.val.2.val = 1) ∨
        (q.val.1.val = 2 ∧ q.val.2.val = 3) := by split_ifs at H <;> omega
    rcases hh with h | h
    · exact Or.inl (Subtype.ext (Prod.ext (Fin.ext h.1) (Fin.ext h.2)))
    · exact Or.inr (Subtype.ext (Prod.ext (Fin.ext h.1) (Fin.ext h.2)))
  · rintro (rfl | rfl) <;> rfl

private theorem binary (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

private theorem almostSingle {s : ℕ} (R : Fin s → Edge 4 3) (sur : Function.Surjective R)
    (hs : s ≤ 55) :
    ∃ bad : Edge 4 3, ∀ e, e ≠ bad → ∃ j, R j = e ∧ ∀ i, R i = e → i = j := by
  classical
  choose J hJ using sur
  have inj : Function.Injective J := fun a b h => (hJ a).symm.trans ((congrArg R h).trans (hJ b))
  let S := Finset.univ.image J
  have hcard : S.card = 54 := by
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,countEdge]
    decide
  have hsmall : Sᶜ.card ≤ 1 := by
    rw [Finset.card_compl,hcard,Fintype.card_fin]
    omega
  by_cases h : Sᶜ.Nonempty
  · obtain ⟨t,ht⟩ := h
    refine ⟨R t, fun e he => ⟨J e,hJ e,fun i hi => ?_⟩⟩
    have hm : i ∈ S := by
      by_contra hh
      have hit := Finset.card_le_one.mp hsmall i (Finset.mem_compl.mpr hh) t ht
      exact he (hi.symm.trans (congrArg R hit))
    obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hm
    subst i
    rw [(hJ a).symm.trans hi]
  · let p : BlockPair 4 := ⟨(0,1),by decide⟩
    refine ⟨(p,0,0), fun e _ => ⟨J e,hJ e,fun i hi => ?_⟩⟩
    have hm : i ∈ S := by
      by_contra hh
      exact h ⟨i,Finset.mem_compl.mpr hh⟩
    obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hm
    subst i
    rw [(hJ a).symm.trans hi]

private theorem lower : ∀ (s d : ℕ) (v : Fin s → (Fin d → ZMod 2)) (τ : Fin d → ZMod 2)
  (ℓ : Fin s → (Fin 4 × Fin 3) × (Fin 4 × Fin 3)),
  τ ≠ 0 →
  (∀ j : Fin s, (ℓ j).1.1 ≠ (ℓ j).2.1) →
  (∀ c : Fin 4 → Fin 3,
    τ ∈ Submodule.span (ZMod 2) (Set.image v {j : Fin s |
      c (ℓ j).1.1 = (ℓ j).1.2 ∧ c (ℓ j).2.1 = (ℓ j).2.2})) →
  (∀ χ : Fin 4 × Fin 3 → Fin 3,
    (∀ (i : Fin 4) (col : Fin 3),
      (Finset.univ.filter (fun u : Fin 3 => χ (i, u) = col)).card = 1) →
    τ ∉ Submodule.span (ZMod 2) (Set.image v {j : Fin s | χ (ℓ j).1 ≠ χ (ℓ j).2})) →
  56 ≤ s := by
  classical
  intro s d v τ ℓ _ hℓ hpos hneg
  let R (j : Fin s) := orient (ℓ j).1 (ℓ j).2 (hℓ j)
  choose A ha heq using fun c => coeff v _ τ (hpos c)
  choose f hf hz using fun χ (h : @balanced 4 1 3 χ) => separate v _ τ (hneg χ h)
  let D χ (j : Fin s) : ZMod 2 := if h : balanced χ then f χ h (v j) else 0
  have hA c j (h : R j ≠ chosen c (R j).1) : A c j = 0 :=
    ha c j (fun hj => h ((orientChosen _ _ _ _).mpr hj))
  have hD χ (h : @balanced 4 1 3 χ) j (hj : ¬monoEdge χ (R j)) : D χ j = 0 := by
    simp only [D,dite_eq_left h]
    exact hz χ h j (fun m => hj ((orientMono _ _ _ _).mpr m))
  have law c χ (h : @balanced 4 1 3 χ) : ∑ j, A c j * D χ j = 1 := by
    have hh := congrArg (f χ h) (heq c)
    simpa only [map_sum,map_smul,smul_eq_mul,D,dite_eq_left h,hf χ h] using hh
  have sur : Function.Surjective R := by
    intro e
    obtain ⟨c,he⟩ := pick e
    obtain ⟨χ,hχ,hu⟩ := isolate (k := 4) (b := 1) (by decide) c e.1
    by_contra! hn
    have hh := law c χ hχ
    rw [Finset.sum_eq_zero] at hh
    · exact zero_ne_one hh
    · intro j _
      by_cases hj : R j = chosen c (R j).1
      · apply mul_eq_zero_of_right
        apply hD χ hχ
        intro hm
        exact hn j (hj.trans ((congrArg (chosen c) ((hu _).mp (hj ▸ hm))).trans he))
      · simp [hA _ _ hj]
  by_contra! hn
  obtain ⟨bad,good⟩ := almostSingle R sur (by omega)
  have single (c χ) (hχ : @balanced 4 1 3 χ) (p : BlockPair 4)
      (hu : ∀ q, monoEdge χ (chosen c q) ↔ q = p)
      (j : Fin s)
      (uniq : ∀ i, R i = chosen c p → i = j) :
      A c j = 1 ∧ D χ j = 1 := by
    have ht := law c χ hχ
    rw [Finset.sum_eq_single j] at ht
    · constructor <;> apply (binary _).resolve_left <;> intro h <;> simp [h] at ht
    · intro i _ hij
      by_cases hi : R i = chosen c (R i).1
      · apply mul_eq_zero_of_right
        apply hD χ hχ
        intro hm
        exact hij (uniq i (hi.trans (congrArg (chosen c) ((hu _).mp (hi ▸ hm)))))
      · simp [hA _ _ hi]
    · simp
  obtain ⟨p,r,g,hpr,hg⟩ := doubleColors (k := 4) (by decide)
  let u : Fin 3 := if bad.2.1 = 0 then 1 else 0
  have hun : u ≠ bad.2.1 := by
    by_cases h : bad.2.1 = 0
    · simp [u,h]
    · simpa [u,h] using Ne.symm h
  let c (_ : Fin 4) := u
  have avoid (q : BlockPair 4) : chosen c q ≠ bad :=
    fun h => hun (congrArg (fun e : Edge 4 3 => e.2.1) h)
  obtain ⟨χ,hχ,hc⟩ := liftColors (k := 4) (b := 1) (n := 3) (by decide) c g
  have hm (q : BlockPair 4) : monoEdge χ (chosen c q) ↔ q = p ∨ q = r := by
    change χ (q.val.1,c q.val.1) = χ (q.val.2,c q.val.2) ↔ _
    rw [hc,hc,hg]
  choose J hJ unique using fun q => good (chosen c q) (avoid q)
  have term (q : BlockPair 4) (hq : monoEdge χ (chosen c q)) :
      A c (J q) * D χ (J q) = 1 := by
    obtain ⟨ψ,hψ,hu⟩ := isolate (k := 4) (b := 1) (by decide) c q
    have a := (single c ψ hψ q hu (J q) (unique q)).1
    obtain ⟨c',he,he'⟩ := fitColors (k := 4) (b := 1) (by decide) hχ (chosen c q) hq
    change chosen c' q = chosen c q at he
    have d := (single c' χ hχ q he' (J q)
      (fun i hi => unique q i (hi.trans he))).2
    rw [a,d,one_mul]
  have hne : J p ≠ J r := fun h => hpr (congrArg Prod.fst
    ((hJ p).symm.trans ((congrArg R h).trans (hJ r))))
  let S : Finset (Fin s) := {J p,J r}
  have ht : ∑ i ∈ S, A c i * D χ i = 1 := by
    rw [Finset.sum_subset (Finset.subset_univ S) _,law c χ hχ]
    intro i _ hi
    by_cases h : R i = chosen c (R i).1
    · apply mul_eq_zero_of_right
      apply hD χ hχ
      intro m
      rcases (hm _).mp (h ▸ m) with hp | hr
      · exact hi (by simp [S,unique p i (h.trans (congrArg (chosen c) hp))])
      · exact hi (by simp [S,unique r i (h.trans (congrArg (chosen c) hr))])
    · simp [hA _ _ h]
  change ∑ i ∈ {J p,J r}, A c i * D χ i = 1 at ht
  rw [Finset.sum_pair hne,term p ((hm p).mpr (.inl rfl)),
    term r ((hm r).mpr (.inr rfl))] at ht
  exact (by decide : ¬ ((1:ZMod 2)+1=1)) ht

end PEqualNP.Outside.L_clb_568

theorem PEqualNP.Outside.L_clb_568 : ∀ (s d : ℕ) (v : Fin s → (Fin d → ZMod 2)) (τ : Fin d → ZMod 2)
  (ℓ : Fin s → (Fin 4 × Fin 3) × (Fin 4 × Fin 3)),
  τ ≠ 0 →
  (∀ j : Fin s, (ℓ j).1.1 ≠ (ℓ j).2.1) →
  (∀ c : Fin 4 → Fin 3,
    τ ∈ Submodule.span (ZMod 2) (Set.image v {j : Fin s |
      c (ℓ j).1.1 = (ℓ j).1.2 ∧ c (ℓ j).2.1 = (ℓ j).2.2})) →
  (∀ χ : Fin 4 × Fin 3 → Fin 3,
    (∀ (i : Fin 4) (col : Fin 3),
      (Finset.univ.filter (fun u : Fin 3 => χ (i, u) = col)).card = 1) →
    τ ∉ Submodule.span (ZMod 2) (Set.image v {j : Fin s | χ (ℓ j).1 ≠ χ (ℓ j).2})) →
  56 ≤ s := by
  exact PEqualNP.Outside.L_clb_568.lower
