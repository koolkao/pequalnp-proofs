import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_517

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

private theorem rigidity {k b : ℕ} (hb : 0 < b) (hk : 4 ≤ k)
    (A : (Fin k → Fin (b*(k-1))) → Edge k (b*(k-1)) → ZMod 2)
    (D : (Fin k × Fin (b*(k-1)) → Fin (k-1)) → Edge k (b*(k-1)) → ZMod 2)
    (hA : ∀ c e, e ≠ chosen c e.1 → A c e = 0)
    (hD : ∀ χ, balanced χ → ∀ e, ¬monoEdge χ e → D χ e = 0)
    (law : ∀ c χ, balanced χ → ∑ e, A c e * D χ e = 1) : False := by
  classical
  have single (c χ) (hχ : balanced χ) (p : BlockPair k)
      (hu : ∀ q, monoEdge χ (chosen c q) ↔ q = p) :
      A c (chosen c p) = 1 ∧ D χ (chosen c p) = 1 := by
    have ht := law c χ hχ
    rw [Finset.sum_eq_single (chosen c p)] at ht
    · constructor
      · apply (binary _).resolve_left
        intro h
        simp [h] at ht
      · apply (binary _).resolve_left
        intro h
        simp [h] at ht
    · intro e _ hn
      by_cases he : e = chosen c e.1
      · rw [hD χ hχ e (fun hm => hn (he.trans (congrArg (chosen c)
          ((hu e.1).mp (he ▸ hm))))),mul_zero]
      · rw [hA _ _ he,zero_mul]
    · simp
  have pos (c) (p : BlockPair k) : A c (chosen c p) = 1 := by
    obtain ⟨χ,hχ,hu⟩ := isolate hb c p
    exact (single c χ hχ p hu).1
  have neg (χ) (hχ : balanced χ) (e) (he : monoEdge χ e) : D χ e = 1 := by
    obtain ⟨c,hc,hu⟩ := fitColors hb hχ e he
    rw [← hc]
    exact (single c χ hχ _ hu).2
  obtain ⟨p,r,g,hpr,hg⟩ := doubleColors hk
  let c (_ : Fin k) : Fin (b*(k-1)) := ⟨0,Nat.mul_pos hb (by omega)⟩
  obtain ⟨χ,hχ,hc⟩ := liftColors hb c g
  have hm (q : BlockPair k) : monoEdge χ (chosen c q) ↔ q = p ∨ q = r := by
    change χ (q.val.1,c q.val.1) = χ (q.val.2,c q.val.2) ↔ _
    rw [hc,hc,hg]
  let S : Finset _ := {chosen c p,chosen c r}
  have ht : ∑ e ∈ S, A c e * D χ e = 1 := by
    rw [Finset.sum_subset (Finset.subset_univ S) _,law c χ hχ]
    intro e _ he
    by_cases h : e = chosen c e.1
    · apply mul_eq_zero_of_right
      apply hD χ hχ e
      intro m
      rcases (hm e.1).mp (h ▸ m) with hp | hr
      · exact he (by simp [S,h.trans (congrArg (chosen c) hp)])
      · exact he (by simp [S,h.trans (congrArg (chosen c) hr)])
    · simp [hA _ _ h]
  have ne : chosen c p ≠ chosen c r := fun h => hpr (congrArg Prod.fst h)
  rw [Finset.sum_pair ne,pos,pos,neg χ hχ _ ((hm p).mpr (.inl rfl)),
    neg χ hχ _ ((hm r).mpr (.inr rfl))] at ht
  exact (by decide : ¬ ((1:ZMod 2)*1+1*1=1)) ht

private theorem lower (k b : ℕ) (hb : 1 ≤ b) :
  ∀ (s d : ℕ) (v : Fin s → (Fin d → ZMod 2)) (τ : Fin d → ZMod 2)
    (ℓ : Fin s → (Fin k × Fin (b * (k - 1))) × (Fin k × Fin (b * (k - 1)))),
    τ ≠ 0 → (∀ j : Fin s, (ℓ j).1.1 ≠ (ℓ j).2.1) →
    (∀ c : Fin k → Fin (b * (k - 1)),
      τ ∈ Submodule.span (ZMod 2) (Set.image v {j : Fin s |
        c (ℓ j).1.1 = (ℓ j).1.2 ∧ c (ℓ j).2.1 = (ℓ j).2.2})) →
    (∀ χ : Fin k × Fin (b * (k - 1)) → Fin (k - 1),
      (∀ (i : Fin k) (col : Fin (k - 1)),
        (Finset.univ.filter (fun u : Fin (b * (k - 1)) => χ (i, u) = col)).card = b) →
      τ ∉ Submodule.span (ZMod 2) (Set.image v {j : Fin s | χ (ℓ j).1 ≠ χ (ℓ j).2})) →
    k.choose 2 * (b * (k - 1)) ^ 2 + (if 4 ≤ k then 1 else 0) ≤ s := by
  classical
  intro s d v τ ℓ _ hℓ hpos hneg
  let R (j : Fin s) := orient (ℓ j).1 (ℓ j).2 (hℓ j)
  choose A ha heq using fun c => coeff v _ τ (hpos c)
  choose f hf hz using fun χ (h : balanced χ) => separate v _ τ (hneg χ h)
  let D χ (j : Fin s) : ZMod 2 := if h : balanced χ then f χ h (v j) else 0
  have hA c j (h : R j ≠ chosen c (R j).1) : A c j = 0 :=
    ha c j (fun hj => h ((orientChosen _ _ _ _).mpr hj))
  have hD χ (h : balanced χ) j (hj : ¬monoEdge χ (R j)) : D χ j = 0 := by
    simp only [D,dite_eq_left h]
    exact hz χ h j (fun m => hj ((orientMono _ _ _ _).mpr m))
  have law c χ (h : balanced χ) : ∑ j, A c j * D χ j = 1 := by
    have hh := congrArg (f χ h) (heq c)
    simpa only [map_sum,map_smul,smul_eq_mul,D,dite_eq_left h,hf χ h] using hh
  have sur : Function.Surjective R := by
    intro e
    obtain ⟨c,he⟩ := pick e
    obtain ⟨χ,hχ,hu⟩ := isolate hb c e.1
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
  have bd := Fintype.card_le_of_surjective R sur
  rw [countEdge,Fintype.card_fin] at bd
  by_cases hk : 4 ≤ k
  · simp only [ite_eq_left hk]
    by_contra! hn
    have hc : Fintype.card (Fin s) = Fintype.card (Edge k (b*(k-1))) := by
      rw [countEdge,Fintype.card_fin]
      omega
    let E := Equiv.ofBijective R ((Fintype.bijective_iff_surjective_and_card R).mpr ⟨sur,hc⟩)
    have hE (e) : R (E.symm e) = e := E.apply_symm_apply e
    apply rigidity hb hk (fun c e => A c (E.symm e)) (fun χ e => D χ (E.symm e))
    · intro c e h
      apply hA
      rwa [hE]
    · intro χ hχ e h
      apply hD χ hχ
      rwa [hE]
    · intro c χ h
      exact (E.symm.sum_comp (fun j => A c j * D χ j)).trans (law c χ h)
  · simpa [hk] using bd

private theorem upper (b : ℕ) :
  ∃ (s d : ℕ) (v : Fin s → (Fin d → ZMod 2)) (τ : Fin d → ZMod 2)
      (ℓ : Fin s → (Fin 3 × Fin (b * (3 - 1))) × (Fin 3 × Fin (b * (3 - 1)))),
      s = 3 * (b * (3 - 1)) ^ 2 ∧ τ ≠ 0 ∧ (∀ j : Fin s, (ℓ j).1.1 ≠ (ℓ j).2.1) ∧
      (∀ c : Fin 3 → Fin (b * (3 - 1)),
        τ ∈ Submodule.span (ZMod 2) (Set.image v {j : Fin s |
          c (ℓ j).1.1 = (ℓ j).1.2 ∧ c (ℓ j).2.1 = (ℓ j).2.2})) ∧
      (∀ χ : Fin 3 × Fin (b * (3 - 1)) → Fin (3 - 1),
        (∀ (i : Fin 3) (col : Fin (3 - 1)),
          (Finset.univ.filter (fun u : Fin (b * (3 - 1)) => χ (i, u) = col)).card = b) →
        τ ∉ Submodule.span (ZMod 2) (Set.image v {j : Fin s | χ (ℓ j).1 ≠ χ (ℓ j).2})) := by
  classical
  let B := b * (3-1)
  let E := Fintype.equivFin (Edge 3 B)
  let I := Fintype.equivFin (Option (Fin 3 × Fin B))
  let ℓ (j : Fin _) : (Fin 3 × Fin B) × (Fin 3 × Fin B) :=
    let e := E.symm j
    ((e.1.val.1,e.2.1),(e.1.val.2,e.2.2))
  let τ : Fin _ → ZMod 2 := Pi.single (I none) 1
  let pt (x : Fin 3 × Fin B) : Fin _ → ZMod 2 := Pi.single (I (some x)) 1
  let v (j : Fin _) := τ + pt (ℓ j).1 + pt (ℓ j).2
  refine ⟨_,_,v,τ,ℓ,countEdge 3 B,?_,fun j => (E.symm j).1.property.ne,?_,?_⟩
  · intro h
    have hh := congrFun h (I none)
    simp [τ] at hh
  · intro c
    let V := Submodule.span (ZMod 2) (Set.image v {j | c (ℓ j).1.1 = (ℓ j).1.2 ∧
      c (ℓ j).2.1 = (ℓ j).2.2})
    let x (i : Fin 3) := pt (i,c i)
    have edge (i j : Fin 3) (h : i < j) : τ + x i + x j ∈ V := by
      let e := chosen c ⟨(i,j),h⟩
      apply Submodule.subset_span
      refine ⟨E e,?_,?_⟩
      · change c (ℓ (E e)).1.1 = _ ∧ c (ℓ (E e)).2.1 = _
        simp [ℓ,e,chosen]
      · simp [v,ℓ,e,chosen,x]
    have ht := V.add_mem (V.add_mem (edge 0 1 (by decide)) (edge 1 2 (by decide)))
      (edge 0 2 (by decide))
    have he : τ + x 0 + x 1 + (τ + x 1 + x 2) + (τ + x 0 + x 2) =
        τ + (τ + τ) + (x 0 + x 0) + (x 1 + x 1) + (x 2 + x 2) := by abel
    simpa only [he,ZModModule.add_self,add_zero] using ht
  · intro χ _ ht
    let val : Option (Fin 3 × Fin B) → ZMod 2 := fun o => o.elim 1 (fun x => (χ x).val)
    let w := val ∘ I.symm
    let f := dotProductBilin (ZMod 2) (ZMod 2) w
    have htgt : f τ = 1 := by
      change w ⬝ᵥ Pi.single (I none) 1 = _
      simp [dotProduct_single,w,val]
    have hp (x) : f (pt x) = ((χ x).val : ZMod 2) := by
      change w ⬝ᵥ Pi.single (I (some x)) 1 = _
      simp [dotProduct_single,w,val]
    have hk : Submodule.span (ZMod 2) (Set.image v {j | χ (ℓ j).1 ≠ χ (ℓ j).2}) ≤ f.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      change χ (ℓ j).1 ≠ χ (ℓ j).2 at hj
      change f (τ + pt (ℓ j).1 + pt (ℓ j).2) = 0
      simp only [map_add,htgt,hp]
      exact (by decide : ∀ a b : Fin 2, a ≠ b → 1 + (a.val : ZMod 2) + b.val = 0) _ _ hj
    exact one_ne_zero (htgt.symm.trans (LinearMap.mem_ker.mp (hk ht)))

end PEqualNP.Outside.L_clb_517

theorem PEqualNP.Outside.L_clb_517 : ∀ (k b : ℕ), 1 ≤ b →
  (∀ (s d : ℕ) (v : Fin s → (Fin d → ZMod 2)) (τ : Fin d → ZMod 2)
    (ℓ : Fin s → (Fin k × Fin (b * (k - 1))) × (Fin k × Fin (b * (k - 1)))),
    τ ≠ 0 → (∀ j : Fin s, (ℓ j).1.1 ≠ (ℓ j).2.1) →
    (∀ c : Fin k → Fin (b * (k - 1)),
      τ ∈ Submodule.span (ZMod 2) (Set.image v {j : Fin s |
        c (ℓ j).1.1 = (ℓ j).1.2 ∧ c (ℓ j).2.1 = (ℓ j).2.2})) →
    (∀ χ : Fin k × Fin (b * (k - 1)) → Fin (k - 1),
      (∀ (i : Fin k) (col : Fin (k - 1)),
        (Finset.univ.filter (fun u : Fin (b * (k - 1)) => χ (i, u) = col)).card = b) →
      τ ∉ Submodule.span (ZMod 2) (Set.image v {j : Fin s | χ (ℓ j).1 ≠ χ (ℓ j).2})) →
    k.choose 2 * (b * (k - 1)) ^ 2 + (if 4 ≤ k then 1 else 0) ≤ s) ∧
  (k = 3 →
    ∃ (s d : ℕ) (v : Fin s → (Fin d → ZMod 2)) (τ : Fin d → ZMod 2)
      (ℓ : Fin s → (Fin k × Fin (b * (k - 1))) × (Fin k × Fin (b * (k - 1)))),
      s = 3 * (b * (k - 1)) ^ 2 ∧ τ ≠ 0 ∧ (∀ j : Fin s, (ℓ j).1.1 ≠ (ℓ j).2.1) ∧
      (∀ c : Fin k → Fin (b * (k - 1)),
        τ ∈ Submodule.span (ZMod 2) (Set.image v {j : Fin s |
          c (ℓ j).1.1 = (ℓ j).1.2 ∧ c (ℓ j).2.1 = (ℓ j).2.2})) ∧
      (∀ χ : Fin k × Fin (b * (k - 1)) → Fin (k - 1),
        (∀ (i : Fin k) (col : Fin (k - 1)),
          (Finset.univ.filter (fun u : Fin (b * (k - 1)) => χ (i, u) = col)).card = b) →
        τ ∉ Submodule.span (ZMod 2) (Set.image v {j : Fin s | χ (ℓ j).1 ≠ χ (ℓ j).2}))) := by
  open PEqualNP.Outside.L_clb_517 in
  intro k b hb
  exact ⟨lower k b hb,fun h => h ▸ upper b⟩
