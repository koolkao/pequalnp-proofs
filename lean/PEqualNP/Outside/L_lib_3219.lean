import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3219_aux

abbrev Proper {V : Type} (G : SimpleGraph V) (f : V → Fin 3) :=
  ∀ i j : V, G.Adj i j → f i ≠ f j

abbrev Shatter {V : Type} (H : SimpleGraph V) :=
  ∀ S : SimpleGraph V, S ≤ H → ∃ G : SimpleGraph V,
    (∃ f : V → Fin 3, Proper G f) ∧ ∀ x y : V, H.Adj x y →
      ((∃ f : V → Fin 3, Proper G f ∧ f x = f y) ↔ ¬ S.Adj x y)

theorem third (a b x y : Fin 3) (h : a ≠ b) (h₁ : a ≠ x) (h₂ : b ≠ x)
    (h₃ : a ≠ y) (h₄ : b ≠ y) : x = y := by
  omega

theorem obstruction {V : Type} {H : SimpleGraph V} (hs : Shatter H)
    {a b t x y : V} (hab : H.Adj a b) (hta : t ≠ a) (htb : t ≠ b)
    (ax : H.Adj a x) (bx : H.Adj b x) (tx : H.Adj t x)
    (ay : H.Adj a y) (by' : H.Adj b y) (ty : H.Adj t y) : x = y := by
  classical
  by_contra hxy
  let D : Set (Sym2 V) := {s(t, y)}
  obtain ⟨G, _, hG⟩ := hs (H.deleteEdges D) (H.deleteEdges_le D)
  have hd : ¬ (H.deleteEdges D).Adj t y := by simp [SimpleGraph.deleteEdges_adj, D]
  obtain ⟨f, hf, he⟩ := (hG t y ty).2 hd
  have force {i j : V} (hij : H.Adj i j) (h : s(i,j) ≠ s(t,y)) : f i ≠ f j := by
    intro e
    exact ((hG i j hij).1 ⟨f, hf, e⟩) ((SimpleGraph.deleteEdges_adj).2 ⟨hij, h⟩)
  have ea := ay.ne
  have eb := by'.ne
  have et := tx.ne
  have fxy : f x = f y := third _ _ _ _ (force hab (by simp; tauto))
    (force ax (by simp; tauto)) (force bx (by simp; tauto))
    (force ay (by simp; tauto)) (force by' (by simp; tauto))
  exact force tx (by simp; tauto) (he.trans fxy.symm)

theorem side {V W : Type} {H : SimpleGraph V} [DecidableRel H.Adj]
    (hs : Shatter H) (v b y : V) (hvb : H.Adj v b) (hyv : y ≠ v) (hyb : y ≠ b)
    (A : Finset V) (E : Finset W) (k : V → V → W)
    (inj : ∀ i j r s, k i r = k j s → i = j)
    (hit : ∀ i ∈ A, H.Adj v i → ∀ z, z = b ∨ z = y → ¬ H.Adj i z → k i z ∈ E) :
    (A.filter (H.Adj v)).card ≤ E.card + 1 := by
  classical
  let P := fun i => H.Adj b i ∧ H.Adj y i
  let F := A.filter (H.Adj v)
  have h₁ : (F.filter P).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    simp only [F, P, Finset.mem_filter] at hi hj
    exact obstruction hs hvb hyv hyb hi.1.2 hi.2.1 hi.2.2 hj.1.2 hj.2.1 hj.2.2
  let pick := fun i => if H.Adj b i then y else b
  have h₂ : (F.filter (fun i => ¬ P i)).card ≤ E.card := by
    apply Finset.card_le_card_of_injOn (fun i => k i (pick i))
    · intro i hi
      change i ∈ F.filter (fun i => ¬ P i) at hi
      simp only [F, P, Finset.mem_filter] at hi
      by_cases hb : H.Adj b i
      · exact hit i hi.1.1 hi.1.2 _ (Or.inr (ite_eq_left hb)) (by
          simpa [pick, hb] using (fun h : H.Adj i y => hi.2 ⟨hb, h.symm⟩))
      · exact hit i hi.1.1 hi.1.2 _ (Or.inl (ite_eq_right hb)) (by
          simpa [pick, hb] using (fun h : H.Adj i b => hb h.symm))
    · intro i _ j _ e
      exact inj _ _ _ _ e
  have eq := Finset.card_filter_add_card_filter_not (s := F) P
  change F.card ≤ _
  omega

theorem crosses {V : Type} {H : SimpleGraph V} [DecidableRel H.Adj]
    (hs : Shatter H) {v a b x y : V} {A B : Finset V}
    (ha : a ∈ A) (hb : b ∈ B) (hx : x ∈ A) (hy : y ∈ B)
    (hva : H.Adj v a) (hvb : H.Adj v b) (hab : H.Adj a b)
    (hvx : ¬ H.Adj v x) (hvy : ¬ H.Adj v y) (hvA : v ∉ A) (hvB : v ∉ B) :
    (A.filter (H.Adj v)).card + (B.filter (H.Adj v)).card ≤
      ((A ×ˢ B).filter (fun e => ¬ H.Adj e.1 e.2)).card + 2 := by
  classical
  let M := (A ×ˢ B).filter (fun e => ¬ H.Adj e.1 e.2)
  let L := M.filter (fun e => H.Adj v e.1 ∧ (e.2 = b ∨ e.2 = y))
  let R := M.filter (fun e => H.Adj v e.2 ∧ (e.1 = a ∨ e.1 = x))
  have hl := side hs v b y hvb (fun h => hvB (h ▸ hy)) (fun h => hvy (h ▸ hvb))
    A L (fun i z => (i,z)) (fun _ _ _ _ e => congrArg Prod.fst e) (by
      intro i hi hvi z hz hm
      have hzB : z ∈ B := hz.elim (fun e => e ▸ hb) (fun e => e ▸ hy)
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi,hzB⟩,hm⟩,hvi,hz⟩)
  have hr := side hs v a x hva (fun h => hvA (h ▸ hx)) (fun h => hvx (h ▸ hva))
    B R (fun i z => (z,i)) (fun _ _ _ _ e => congrArg Prod.snd e) (by
      intro i hi hvi z hz hm
      have hzA : z ∈ A := hz.elim (fun e => e ▸ ha) (fun e => e ▸ hx)
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hzA,hi⟩,
        fun h => hm h.symm⟩,hvi,hz⟩)
  have hd : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    rintro ⟨i,j⟩ hl' hr'
    simp only [L, R, M, Finset.mem_filter] at hl' hr'
    rcases hl'.2.2 with rfl | rfl <;> rcases hr'.2.2 with rfl | rfl <;> tauto
  have sub : L ∪ R ⊆ M := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hsum := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint hd] at hsum
  change _ ≤ M.card + 2
  omega

end PEqualNP.Outside.L_lib_3219_aux

theorem PEqualNP.Outside.L_lib_3219 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : Nat,
  let V := Fin n
  let proper := fun (G : SimpleGraph V) (f : V → Fin 3) =>
    ∀ i j : V, G.Adj i j → f i ≠ f j
  let shatter := fun H : SimpleGraph V =>
    ∀ S : SimpleGraph V, S ≤ H → ∃ G : SimpleGraph V,
      (∃ f : V → Fin 3, proper G f) ∧ ∀ x y : V, H.Adj x y →
        ((∃ f : V → Fin 3, proper G f ∧ f x = f y) ↔ ¬ S.Adj x y)
  ∀ (H : SimpleGraph V) (v : V) (A B : Finset V),
    shatter H → Disjoint A B → v ∉ A → v ∉ B →
    (∃ a ∈ A, ∃ b ∈ B, H.Adj v a ∧ H.Adj v b ∧ H.Adj a b) →
    (∃ x ∈ A, ¬ H.Adj v x) → (∃ y ∈ B, ¬ H.Adj v y) →
    (A.filter (H.Adj v)).card + (B.filter (H.Adj v)).card ≤
      ((A ×ˢ B).filter (fun e => ¬ H.Adj e.1 e.2)).card + 2 := by
  classical
  rintro n V proper shatter H v A B hs _ hvA hvB ⟨a, ha, b, hb, hva, hvb, hab⟩
    ⟨x, hx, hvx⟩ ⟨y, hy, hvy⟩
  convert! L_lib_3219_aux.crosses hs ha hb hx hy hva hvb hab hvx hvy hvA hvB using 0
  congr!
