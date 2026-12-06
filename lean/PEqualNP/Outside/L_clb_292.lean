import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_292

private def dot {D : Type} [Fintype D] (x y : D → ℝ) : ℝ := ∑ j, x j * y j

private theorem tensor_dot {D : Type} [Fintype D] (a b p q : D → ℝ) :
    dot (fun z : D × D => a z.1 * b z.2) (fun z => p z.1 * q z.2) =
      dot a p * dot b q := by
  unfold dot
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem orth_bound {I D : Type} [Fintype I] [Nonempty I] [Fintype D]
    (x : I → D → ℝ) (c : D) (t : ℝ) (hc : ∀ i, x i c = 1)
    (ho : ∀ i j, i ≠ j → dot (x i) (x j) = 0)
    (hn : ∀ i, dot (x i) (x i) ≤ t) : (Fintype.card I : ℝ) ≤ t := by
  classical
  have hd (i : I) : ∑ j, dot (x i) (x j) = dot (x i) (x i) :=
    Finset.sum_eq_single i (fun j _ hj => ho i j hj.symm) (by simp)
  have he : ∑ z, (∑ i, x i z)^2 = ∑ i, dot (x i) (x i) := by
    calc
      _ = ∑ z, ∑ i, ∑ j, x i z * x j z := by simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
      _ = ∑ i, ∑ j, dot (x i) (x j) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
      _ = _ := Finset.sum_congr rfl (fun i _ => hd i)
  have H := Finset.single_le_sum (s := Finset.univ) (fun z _ => sq_nonneg (∑ i, x i z)) (Finset.mem_univ c)
  rw [he] at H
  simp only [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at H
  have H' := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hn i)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at H'
  have hp : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  nlinarith [H.trans H']

private def linked {m : ℕ} (p q : Fin m × Fin 5) : Prop :=
  p.1 ≠ q.1 ∨ p.2 + 1 = q.2 ∨ q.2 + 1 = p.2

private theorem pent_step (i j : Fin 5) (h : i ≠ j) :
    i + 1 = j ∨ j + 1 = i ∨ 2*i + 1 = 2*j ∨ 2*j + 1 = 2*i := by
  revert i j
  decide

private theorem gadget_bound {m : ℕ} [NeZero m] {D : Type} [Fintype D]
    (x : Fin m × Fin 5 → D → ℝ) (c : D) (t : ℝ) (hc : ∀ i, x i c = 1)
    (ho : ∀ i j, linked i j → dot (x i) (x j) = 0)
    (hn : ∀ i, dot (x i) (x i) ≤ t) : 5 * (m : ℝ)^2 ≤ t^2 := by
  let A := Fin m × Fin m × Fin 5
  let p (s : A) : Fin m × Fin 5 := (s.1,s.2.2)
  let q (s : A) : Fin m × Fin 5 := (s.2.1,2*s.2.2)
  let y (s : A) (z : D × D) := x (p s) z.1 * x (q s) z.2
  have hy : ∀ i j : A, i ≠ j → linked (p i) (p j) ∨ linked (q i) (q j) := by
    rintro ⟨a,b,i⟩ ⟨a',b',j⟩ h
    by_cases ha : a = a'
    · by_cases hb : b = b'
      · have hij : i ≠ j := by rintro rfl; simp_all
        rcases pent_step i j hij with h|h|h|h
        · exact Or.inl (Or.inr (Or.inl h))
        · exact Or.inl (Or.inr (Or.inr h))
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inl hb)
    · exact Or.inl (Or.inl ha)
  have hpos (s) : 0 ≤ dot (x s) (x s) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have H := orth_bound y (c,c) (t*t) (fun i => by simp [y,hc]) (fun i j hij => by
    dsimp only [y]
    rw [tensor_dot]
    rcases hy i j hij with h|h
    · rw [ho _ _ h, zero_mul]
    · rw [ho _ _ h, mul_zero]) (fun i => by
    dsimp only [y]
    rw [tensor_dot]
    exact mul_le_mul (hn _) (hn _) (hpos _) ((hpos (p i)).trans (hn _)))
  simp [A, Fintype.card_prod] at H
  nlinarith

private theorem local_sum_obstruction {E X : Type} [Fintype X] [Nonempty X] [DecidableEq E]
    {k t : ℕ} (F G : X → Finset E) (tag : E → Fin k)
    (swap : Fin k → X ≃ X)
    (pairing : ∀ i x e, tag e ≠ i → (e ∈ F x ↔ e ∈ G (swap i x)))
    (wires : Fin t → Finset E) (score : Fin t → Finset E → ℝ)
    (locality : ∀ a A B, (∀ e∈wires a, e∈A ↔ e∈B) → score a A = score a B)
    (pos : ∀ x, 0 < ∑ a, score a (F x)) (neg : ∀ x, ∑ a, score a (G x) ≤ 0) :
    ∃ a, k ≤ (wires a).card := by
  classical
  by_contra! h
  have he (a : Fin t) : ∑ x, score a (F x) = ∑ x, score a (G x) := by
    obtain ⟨i,hi⟩ : ∃ i : Fin k, i ∉ (wires a).image tag := by
      by_contra! hh
      have H := Finset.card_le_card (show Finset.univ ⊆ (wires a).image tag from fun i _ => hh i)
      simp only [Finset.card_univ, Fintype.card_fin] at H
      exact (h a).not_ge (H.trans Finset.card_image_le)
    apply Fintype.sum_equiv (swap i)
    intro x
    apply locality
    intro e hem
    apply pairing
    rintro rfl
    exact hi (Finset.mem_image_of_mem tag hem)
  have eqs : ∑ x, ∑ a, score a (F x) = ∑ x, ∑ a, score a (G x) := by
    rw [Finset.sum_comm, Finset.sum_comm (f := fun x a => score a (G x))]
    exact Finset.sum_congr rfl (fun a _ => he a)
  have hpos := Finset.sum_pos (s := Finset.univ) (fun x _ => pos x) Finset.univ_nonempty
  have hneg := Finset.sum_nonpos (s := Finset.univ) (fun x _ => neg x)
  linarith

private abbrev Bit := ZMod 2

private def chain {k : ℕ} (b : Bit) (s : Fin k → Bit) (p q : Fin k × Bit) : Prop :=
  p.1 ≠ q.1 ∧
  (p.1.val + 1 = q.1.val → p.2 + s p.1 = q.2 + s q.1) ∧
  (q.1.val + 1 = p.1.val → p.2 + s p.1 = q.2 + s q.1) ∧
  (p.1.val = 0 → q.1.val + 1 = k → p.2 + s p.1 + b = q.2 + s q.1) ∧
  (q.1.val = 0 → p.1.val + 1 = k → q.2 + s q.1 + b = p.2 + s p.1)

private theorem yes_chain {k : ℕ} (s : Fin k → Bit) (i j : Fin k) (h : i ≠ j) :
    chain 0 s (i,-s i) (j,-s j) := by simp only [chain, neg_add_cancel, add_zero, implies_true, and_self, and_true]; exact h

private theorem no_chain {k : ℕ} (hk : 2 ≤ k) (s f : Fin k → Bit)
    (hall : ∀ i j, i ≠ j → chain 1 s (i,f i) (j,f j)) : False := by
  let z : Fin k := ⟨0,by omega⟩
  let l : Fin k := ⟨k-1,by omega⟩
  have hh (n : ℕ) (h : n < k) : f ⟨n,h⟩ + s ⟨n,h⟩ = f z + s z := by
    induction n with
    | zero => rfl
    | succ n ih =>
      let i : Fin k := ⟨n,by omega⟩
      let j : Fin k := ⟨n+1,h⟩
      have hn : i ≠ j := by simp [i,j,Fin.ext_iff]
      exact ((hall i j hn).2.1 rfl).symm.trans (ih (by omega))
  have hzl : z ≠ l := by simp [z,l,Fin.ext_iff]; omega
  have H := (hall z l hzl).2.2.2.1 rfl (by dsimp [l]; omega)
  change f z + s z + 1 = f l + s l at H
  rw [hh (k-1) l.isLt] at H
  simp at H

private def flipMask {k : ℕ} (i j : Fin k) : Bit := if i < j then 1 else 0

private def slide {k : ℕ} (i : Fin k) : (Fin k → Bit) ≃ (Fin k → Bit) :=
  Equiv.addRight (flipMask i)

private def edgeTag {k : ℕ} (hk : 0 < k) (p q : Fin k × Bit) : Fin k :=
  if p.1.val + 1 = q.1.val then p.1 else if q.1.val + 1 = p.1.val then q.1 else ⟨k-1,by omega⟩

private theorem edgeTag_symm {k : ℕ} (hk : 0 < k) (p q : Fin k × Bit) :
    edgeTag hk p q = edgeTag hk q p := by
  unfold edgeTag
  split_ifs <;> first | rfl | omega

private theorem slide_chain {k : ℕ} (hk : 3 ≤ k) (s : Fin k → Bit) (i : Fin k)
    (p q : Fin k × Bit) (h : edgeTag (by omega) p q ≠ i) :
    chain 0 s p q ↔ chain 1 (slide i s) p q := by
  have hh : ∀ j : Fin k, slide i s j = s j + flipMask i j := fun _ => rfl
  have adj (a b : Fin k) (hab : a.val + 1 = b.val) (ha : a ≠ i) :
      flipMask i a = flipMask i b := by
    have hv : a.val ≠ i.val := fun he => ha (Fin.ext he)
    simp only [flipMask, Fin.lt_def]
    split_ifs <;> first | rfl | omega
  have hpq (ha : p.1.val + 1 = q.1.val) := adj _ _ ha (by simpa [edgeTag,ha] using h)
  have hqp (ha : q.1.val + 1 = p.1.val) := adj _ _ ha (by
    rw [edgeTag_symm] at h
    simpa [edgeTag,ha] using h)
  have wrap (a b : Fin k × Bit) (hcut : edgeTag (by omega) a b ≠ i)
      (ha : a.1.val = 0) (hb : b.1.val + 1 = k) :
      flipMask i a.1 = 0 ∧ flipMask i b.1 = 1 := by
    have n1 : a.1.val + 1 ≠ b.1.val := by omega
    have n2 : b.1.val + 1 ≠ a.1.val := by omega
    simp [edgeTag,n1,n2,Fin.ext_iff] at hcut
    simp only [flipMask, Fin.lt_def]
    split_ifs <;> simp_all; omega
  have heq (a b e : Bit) : a + e = b + e ↔ a = b := add_left_inj e
  simp only [chain,hh,add_zero]
  constructor <;> rintro ⟨hn,h1,h2,h3,h4⟩ <;> refine ⟨hn,?_,?_,?_,?_⟩
  all_goals first
    | intro ha; specialize hpq ha; simpa only [← add_assoc,hpq,heq] using h1 ha
    | intro ha; specialize hqp ha; simpa only [← add_assoc,hqp,heq] using h2 ha
    | intro ha hb; obtain ⟨e,f⟩ := wrap p q h ha hb
      simpa only [e,f,add_zero,← add_assoc,heq] using h3 ha hb
    | intro ha hb; obtain ⟨e,f⟩ := wrap q p (edgeTag_symm _ _ _ ▸ h) ha hb
      simpa only [e,f,add_zero,← add_assoc,heq] using h4 ha hb

private theorem odd_no_select {k : ℕ} (hk : 2 ≤ k) (s : Fin k → Bit)
    (f : Fin k → Fin k × Bit) (h : ∀ i j, i ≠ j → chain 1 s (f i) (f j)) : False := by
  classical
  let g (i : Fin k) := (f i).1
  have hg : Function.Injective g := by
    intro i j he
    by_contra hn
    exact (h i j hn).1 he
  let e := Equiv.ofBijective g ⟨hg, Finite.surjective_of_injective hg⟩
  apply no_chain hk s (fun i => (f (e.symm i)).2)
  intro i j hij
  have H := h (e.symm i) (e.symm j) (fun hh => hij (e.symm.injective hh))
  have hh (i : Fin k) : (f (e.symm i)).1 = i := e.apply_symm_apply i
  simpa only [chain,hh] using H

private theorem pent_small (S : Finset (Fin 5))
    (hs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → i+1=j ∨ j+1=i) : S.card ≤ 2 := by
  revert S
  decide

private theorem gadget_small {m k : ℕ} (f : Fin k → Fin m × Fin 5)
    (h : ∀ i j, i ≠ j → linked (f i) (f j)) : k ≤ 2*m := by
  classical
  let fiber (a : Fin m) := Finset.univ.filter fun i => (f i).1 = a
  have hf (a : Fin m) : (fiber a).card ≤ 2 := by
    have mem (i) : i ∈ fiber a ↔ (f i).1 = a := by simp [fiber]
    let col (i : Fin k) := (f i).2
    have hp (i j : Fin k) (hi : i ∈ fiber a) (hj : j ∈ fiber a) (hn : i ≠ j) :
        col i + 1 = col j ∨ col j + 1 = col i :=
      (h i j hn).resolve_left (not_not_intro ((mem i).mp hi |>.trans ((mem j).mp hj).symm))
    have hs := pent_small ((fiber a).image col) (by
      intro i hi j hj hij
      obtain ⟨p,hp',rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hj
      exact hp p q hp' hq (fun he => hij (congrArg col he)))
    rw [Finset.card_image_of_injOn] at hs
    · exact hs
    · intro i hi j hj he
      by_contra hn
      have H := hp i j hi hj hn
      rw [he] at H
      rcases H with H | H <;> simp at H
  have he := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
    (f := fun i => (f i).1) (fun _ _ => Finset.mem_univ _)
  have H := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hf a)
  change ∑ a, (fiber a).card ≤ _ at H
  change _ = ∑ a, (fiber a).card at he
  rw [← he] at H
  simpa [Nat.mul_comm] using H

private theorem clique_map {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (G : Finset (Finset V)) :
    (∃ S ∈ (Finset.univ : Finset V).powersetCard k, S.powersetCard 2 ⊆ G) ↔
    ∃ f : Fin k ↪ V, ∀ i j, i ≠ j → {f i,f j} ∈ G := by
  classical
  constructor
  · rintro ⟨S,hS,hG⟩
    let e := (Fintype.equivFinOfCardEq (α := ↥S) (by simpa using (Finset.mem_powersetCard.mp hS).2)).symm
    let f : Fin k ↪ V := e.toEmbedding.trans (Function.Embedding.subtype _)
    refine ⟨f,fun i j hij => hG (Finset.mem_powersetCard.mpr ⟨?_,by simp [f.injective.ne hij]⟩)⟩
    exact Finset.insert_subset (e i).property (Finset.singleton_subset_iff.mpr (e j).property)
  · rintro ⟨f,hf⟩
    let S := Finset.univ.map f
    refine ⟨S,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by simp [S]⟩,?_⟩
    intro e he
    obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp he
    obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hcard
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp (hsub (Finset.mem_insert_self a _))
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
    exact hf i j (fun heq => hab (congrArg f heq))

private theorem chain_sym {k : ℕ} (b : Bit) (s : Fin k → Bit) (i j : Fin k × Bit)
    (h : chain b s i j) : chain b s j i := by
  exact ⟨h.1.symm,fun H => (h.2.2.1 H).symm,fun H => (h.2.1 H).symm,h.2.2.2.2,h.2.2.2.1⟩

private abbrev Core (k m : ℕ) := (Fin k × Bit) ⊕ (Fin m × Fin 5)

private def rel {k m : ℕ} (b : Bit) (s : Fin k → Bit) : Core k m → Core k m → Prop
  | .inl i, .inl j => chain b s i j
  | .inr i, .inr j => linked i j
  | _, _ => False

private theorem rel_sym {k m : ℕ} (b : Bit) (s : Fin k → Bit) {p q : Core k m}
    (h : rel b s p q) : rel b s q p := by
  cases p <;> cases q
  · exact chain_sym _ _ _ _ h
  · exact h.elim
  · exact h.elim
  · rcases h with h|h|h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)

private theorem core_no {k m : ℕ} (hk : 2 ≤ k) (hm : 2*m < k) (s : Fin k → Bit)
    (f : Fin k → Core k m) (hf : ∀ i j, i ≠ j → rel 1 s (f i) (f j)) : False := by
  classical
  let z : Fin k := ⟨0,by omega⟩
  cases hh : f z with
  | inl p =>
    have H (i : Fin k) : ∃ p, f i = Sum.inl p := by
      by_cases he : i = z
      · exact ⟨p,he ▸ hh⟩
      cases hi : f i with
      | inl q => exact ⟨_,rfl⟩
      | inr q => simpa [hh,hi,rel] using hf i z he
    choose g hg using H
    exact odd_no_select hk s g fun i j h => by simpa [hg,rel] using hf i j h
  | inr p =>
    have H (i : Fin k) : ∃ p, f i = Sum.inr p := by
      by_cases he : i = z
      · exact ⟨p,he ▸ hh⟩
      cases hi : f i with
      | inr q => exact ⟨_,rfl⟩
      | inl q => simpa [hh,hi,rel] using hf i z he
    choose g hg using H
    exact hm.not_ge (gadget_small g fun i j h => by simpa [hg,rel] using hf i j h)

private theorem core_high {k m d : ℕ} [NeZero m] (hsize : (k : ℝ)^2 ≤ 5*(m : ℝ)^2)
    (s : Fin k → Bit) (b : Bit) (t : ℝ) (c : Fin d) (x : Core k m → Fin d → ℝ)
    (hc : ∀ i, x i c = 1) (ho : ∀ i j, rel b s i j → dot (x i) (x j) = 0)
    (hn : ∀ i, dot (x i) (x i) ≤ t) : (k : ℝ) ≤ t := by
  let y (p : Fin m × Fin 5) := x (.inr p)
  have H := gadget_bound y c t (fun _ => hc _) (fun p q h => ho (.inr p) (.inr q) h) (fun _ => hn _)
  let i : Core k m := .inr (0,0)
  have hpos : 0 ≤ t := (Finset.sum_nonneg (s := Finset.univ) (fun j _ => mul_self_nonneg (x i j))).trans (hn i)
  nlinarith

private def coreTag {k m : ℕ} (hk : 0 < k) : Core k m → Core k m → Fin k
  | .inl p, .inl q => edgeTag hk p q
  | _, _ => ⟨0,hk⟩

private theorem core_slide {k m : ℕ} (hk : 3 ≤ k) (s : Fin k → Bit) (i : Fin k)
    (p q : Core k m) (hi : coreTag (by omega) p q ≠ i) :
    rel 0 s p q ↔ rel 1 (slide i s) p q := by
  cases p <;> cases q <;> first | rfl | exact slide_chain hk _ _ _ _ hi

private abbrev PairSlot (C : Type) [Fintype C] [DecidableEq C] :=
  ↥((Finset.univ : Finset C).powersetCard 2)

private theorem slot_spec {C : Type} [Fintype C] [DecidableEq C] (e : PairSlot C) :
    ∃ a b : C, a ≠ b ∧ e.val = {a,b} :=
  Finset.card_eq_two.mp (Finset.mem_powersetCard.mp e.property).2

private noncomputable def ends {C : Type} [Fintype C] [DecidableEq C] (e : PairSlot C) : C × C :=
  ((slot_spec e).choose,(slot_spec e).choose_spec.choose)

private theorem ends_spec {C : Type} [Fintype C] [DecidableEq C] (e : PairSlot C) :
    (ends e).1 ≠ (ends e).2 ∧ e.val = {(ends e).1,(ends e).2} :=
  (slot_spec e).choose_spec.choose_spec

private abbrev PadV (C : Type) (n : ℕ) := Fin 4 × (C ⊕ Fin n)

private def port {C : Type} {n : ℕ} (j : Fin 4) (a : C) : PadV C n := (j,.inl a)

private noncomputable def slotEdge {C : Type} [Fintype C] [DecidableEq C] {n : ℕ}
    (e : PairSlot C) (on : Prop) : Finset (PadV C n) := by
  classical
  exact if on then {port 0 (ends e).1,port 0 (ends e).2} else
    {port 1 (ends e).1,port 2 (ends e).2}

private theorem slot_image {C : Type} [Fintype C] [DecidableEq C] {n : ℕ}
    (e : PairSlot C) (on : Prop) (c : C) :
    (slotEdge (n := n) e on).image (fun v => v.2.elim id (fun _ => c)) = e.val := by
  classical
  unfold slotEdge
  split <;> simp [port,(ends_spec e).2]

private theorem slot_inj {C : Type} [Fintype C] [DecidableEq C] {n : ℕ}
    {e f : PairSlot C} {A B : Prop} (h : slotEdge (n := n) e A = slotEdge f B) : e = f := by
  apply Subtype.ext
  rw [← slot_image (n := n) e A (ends e).1,h,slot_image]

private noncomputable def slots {C : Type} [Fintype C] [DecidableEq C] {n : ℕ}
    (on : PairSlot C → Prop) : Finset (Finset (PadV C n)) :=
  Finset.univ.image fun e => slotEdge e (on e)

private theorem slots_card {C : Type} [Fintype C] [DecidableEq C] {n : ℕ}
    (on : PairSlot C → Prop) : (slots (n := n) on).card = (Fintype.card C).choose 2 := by
  rw [slots,Finset.card_image_of_injective _ (fun _ _ h => slot_inj h)]
  simp [PairSlot,Finset.card_powersetCard]

private theorem slots_pairing {C : Type} [Fintype C] [DecidableEq C] {n k : ℕ}
    (hk : 0 < k) (color : PairSlot C → Fin k) :
    ∃ tag : Finset (PadV C n) → Fin k, ∀ (A B : PairSlot C → Prop) (i : Fin k),
      (∀ e, color e ≠ i → (A e ↔ B e)) → ∀ p, tag p ≠ i →
      (p ∈ slots A ↔ p ∈ slots B) := by
  classical
  let hits (p : Finset (PadV C n)) (e : PairSlot C) :=
    p = slotEdge e True ∨ p = slotEdge e False
  let tag (p : Finset (PadV C n)) := if h : ∃ e, hits p e then color h.choose else ⟨0,hk⟩
  have ht (e : PairSlot C) (A : Prop) : tag (slotEdge (n := n) e A) = color e := by
    have h : ∃ f, hits (slotEdge (n := n) e A) f := by
      refine ⟨e,?_⟩
      by_cases ha : A
      · exact Or.inl (by simp [slotEdge,ha])
      · exact Or.inr (by simp [slotEdge,ha])
    unfold tag
    simp only [h, ↓reduceDIte]
    congr 1
    rcases h.choose_spec with he|he <;> exact (slot_inj he).symm
  refine ⟨tag,fun A B i h p hi => ?_⟩
  have impl (D E : PairSlot C → Prop) (he : ∀ e, color e ≠ i → (D e ↔ E e)) :
      p ∈ slots D → p ∈ slots E := by
    intro hp
    obtain ⟨e,_,hpe⟩ := Finset.mem_image.mp hp
    have hc : color e ≠ i := by rwa [← hpe,ht] at hi
    apply Finset.mem_image.mpr
    exact ⟨e,Finset.mem_univ _,(congrArg (slotEdge e) (propext (he e hc)).symm).trans hpe⟩
  exact ⟨impl _ _ h,impl _ _ (fun e he => (h e he).symm)⟩

private theorem pair_cases {C : Type} [DecidableEq C] {a b c d : C}
    (h : ({a,b} : Finset C) = {c,d}) (hab : a ≠ b) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have ha : a ∈ ({c,d} : Finset C) := h ▸ Finset.mem_insert_self _ _
  have hb : b ∈ ({c,d} : Finset C) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  grind

private def pa : Fin 6 → Fin 4 := ![0,0,0,1,1,2]
private def pb : Fin 6 → Fin 4 := ![1,2,3,2,3,3]

private def padEdge {C : Type} [DecidableEq C] {n : ℕ} (w : Fin 6 × Fin n × Fin n) :
    Finset (PadV C n) := {(pa w.1,.inr w.2.1),(pb w.1,.inr w.2.2)}

private theorem pad_inj {C : Type} [DecidableEq C] (n : ℕ) :
    Function.Injective (padEdge (C := C) (n := n)) := by
  have hlt : ∀ i, pa i < pb i := by decide
  have he : ∀ i j, pa i = pa j → pb i = pb j → i = j := by decide
  rintro ⟨i,a,b⟩ ⟨j,c,d⟩ h
  have hn : ((pa i,Sum.inr a) : PadV C n) ≠ (pb i,Sum.inr b) := fun hh => (hlt i).ne (congrArg Prod.fst hh)
  rcases pair_cases h hn with ⟨h1,h2⟩|⟨h1,h2⟩
  · have hij := he i j (congrArg Prod.fst h1) (congrArg Prod.fst h2)
    simp_all
  · have H1 := congrArg Prod.fst h1
    have H2 := congrArg Prod.fst h2
    change pa i = pb j at H1
    change pb i = pa j at H2
    exact False.elim ((hlt j).not_ge (by rw [← H1,← H2]; exact (hlt i).le))

private def pool (C : Type) [DecidableEq C] (n : ℕ) : Finset (Finset (PadV C n)) :=
  Finset.univ.image padEdge

private theorem pool_card (C : Type) [DecidableEq C] (n : ℕ) :
    (pool C n).card = 6*n*n := by
  rw [pool, Finset.card_image_of_injective _ (pad_inj n)]
  simp [Fintype.card_prod,Nat.mul_assoc]

private theorem pool_sep {C : Type} [Fintype C] [DecidableEq C] {n : ℕ} (A : PairSlot C → Prop) :
    Disjoint (slots (n := n) A) (pool C n) := by
  classical
  apply Finset.disjoint_left.mpr
  intro p hp hq
  obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨⟨j,a,b⟩,_,hh⟩ := Finset.mem_image.mp hq
  have H : ((pa j,Sum.inr a) : PadV C n) ∈ slotEdge e (A e) := hh ▸ Finset.mem_insert_self _ _
  unfold slotEdge at H
  split at H <;> simp [port] at H

private theorem pad_capacity (k r : ℕ) (hk : 256 ≤ k) (hr : r ≤ 5*k) :
    r.choose 2 ≤ (4*k^2).choose 2 / 2 ∧
    (4*k^2).choose 2 / 2 - r.choose 2 ≤ 6*(k^2-r)*(k^2-r) := by
  have hrk : r ≤ k^2 := by nlinarith
  have hn : 10*r ≤ k^2 := by nlinarith
  have h1 : k^2-r+r = k^2 := Nat.sub_add_cancel hrk
  have h2 : 9*k^2 ≤ 10*(k^2-r) := by omega
  have H := Nat.mul_self_le_mul_self h2
  have H' : (4*k^2).choose 2 / 2 ≤ 4*k^2*k^2 := by
    rw [Nat.choose_two_right]
    have H'' := Nat.mul_le_mul_left (4*k^2) (Nat.sub_le (4*k^2) 1)
    have hy : 4*k^2*(4*k^2-1) ≤ 4*(4*k^2*k^2) := by nlinarith
    omega
  constructor
  · have hle : r.choose 2 ≤ k^2*k^2 := by
      rw [Nat.choose_two_right]
      have hh := Nat.mul_le_mul hrk ((Nat.sub_le r 1).trans hrk)
      omega
    have hx : k^2 ≤ 4*k^2-1 := by omega
    have hx' := Nat.mul_le_mul_left (4*k^2) hx
    rw [Nat.choose_two_right (4*k^2)]
    have hy : 4*(k^2*k^2) ≤ 4*k^2*(4*k^2-1) := by nlinarith
    omega
  · have hle : 4*k^2*k^2 ≤ 6*(k^2-r)*(k^2-r) := by nlinarith
    omega

private theorem pad_layer {C : Type} [Fintype C] [DecidableEq C] {n target : ℕ}
    (lo : (Fintype.card C).choose 2 ≤ target)
    (hi : target - (Fintype.card C).choose 2 ≤ 6*n*n) :
    ∃ F ⊆ pool C n, ∀ A : PairSlot C → Prop,
    (slots A ∪ F) ∈ ((Finset.univ : Finset (PadV C n)).powersetCard 2).powersetCard target := by
  classical
  rw [← pool_card C n] at hi
  obtain ⟨F,hF,hc⟩ := Finset.exists_subset_card_eq hi
  refine ⟨F,hF,fun A => Finset.mem_powersetCard.mpr ⟨?_,?_⟩⟩
  · intro p hp
    apply Finset.mem_powersetCard.mpr
    refine ⟨Finset.subset_univ _,?_⟩
    rcases Finset.mem_union.mp hp with hp|hp
    · obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hp
      unfold slotEdge
      split
      · apply Finset.card_pair
        simpa [port] using (ends_spec e).1
      · apply Finset.card_pair
        simp [port]
    · obtain ⟨⟨j,a,b⟩,_,rfl⟩ := Finset.mem_image.mp (hF hp)
      have hlt : ∀ i, pa i < pb i := by decide
      exact Finset.card_pair (fun h => (hlt j).ne (congrArg Prod.fst h))
  · rw [Finset.card_union_of_disjoint ((pool_sep A).mono_right hF),slots_card,hc]
    omega

private def active {k m : ℕ} (b : Bit) (s : Fin k → Bit) (e : PairSlot (Core k m)) : Prop :=
  rel b s (ends e).1 (ends e).2

private theorem core_present {k m n : ℕ} (b : Bit) (s : Fin k → Bit) (p q : Core k m) (hne : p ≠ q) :
    ({port 0 p,port 0 q} : Finset (PadV (Core k m) n)) ∈ slots (active b s) ↔ rel b s p q := by
  classical
  simp only [slots, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro h
    obtain ⟨e,he⟩ := h
    unfold slotEdge at he
    split at he
    next ha =>
      have hne' : port (n := n) 0 (ends e).1 ≠ port 0 (ends e).2 := by simpa [port] using (ends_spec e).1
      rcases pair_cases he hne' with ⟨h1,h2⟩|⟨h1,h2⟩ <;> simp [port] at h1 h2
      · simpa only [active,← h1,← h2] using ha
      · simpa only [← h1,← h2] using rel_sym b s ha
    next =>
      have H : port (n := n) 1 (ends e).1 ∈ ({port 0 p,port 0 q} : Finset _) := he ▸ Finset.mem_insert_self _ _
      simp [port] at H
  · intro h
    let e : PairSlot (Core k m) := ⟨{p,q},Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,Finset.card_pair hne⟩⟩
    refine ⟨e,?_⟩
    have hh : ({p,q} : Finset _) = {(ends e).1,(ends e).2} := (ends_spec e).2
    rcases pair_cases hh hne with ⟨h1,h2⟩|⟨h1,h2⟩
    · have ha : active b s e := by simpa only [active,← h1,← h2] using h
      simp [slotEdge,ha,h1,h2]
    · have ha : active b s e := by simpa only [active,← h1,← h2] using rel_sym b s h
      simp only [slotEdge,ha,↓reduceIte,h1,h2]
      exact Finset.pair_comm _ _

private theorem sizes (u : ℕ) :
    let k : ℕ := 2^(u+8)
    let m := k / 2 - 1
    256 ≤ k ∧ 0 < m ∧ 2*m < k ∧ (k : ℝ)^2 ≤ 5*(m : ℝ)^2 ∧
      Fintype.card (Core k m) ≤ 5*k := by
  dsimp only
  let t := 2^u
  have H : 2^(u+8) = 256*t := by simp [t,pow_add,Nat.mul_comm]
  have ht : 0 < t := by dsimp [t]; positivity
  rw [H]
  let m := 256*t / 2 - 1
  have hm : m+1 = 128*t := by dsimp [m]; omega
  refine ⟨by omega,by omega,by omega,?_,?_⟩
  · change ((256*t : ℕ) : ℝ)^2 ≤ 5*(m : ℝ)^2
    have hh : (m : ℝ) + 1 = 128*(t : ℝ) := by exact_mod_cast hm
    have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
    push_cast
    nlinarith [sq_nonneg ((t : ℝ)-1)]
  · simp only [Core,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Bit,ZMod.card]
    omega

private noncomputable def combined {C : Type} [Fintype C] [DecidableEq C] {n : ℕ}
    (A : PairSlot C → Prop) (F : Finset (Finset (PadV C n))) := slots A ∪ F

private def decoded {C : Type} {n : ℕ} (x : PadV C n) : Option C :=
  x.2.elim (fun p => if x.1 = 0 then some p else none) (fun _ => none)

private theorem classify_pair {k m n : ℕ} (b : Bit) (s : Fin k → Bit)
    {F : Finset (Finset (PadV (Core k m) n))} (hF : F ⊆ pool _ _)
    {x y : PadV (Core k m) n} (hne : x ≠ y)
    (h : {x,y} ∈ combined (active (m := m) b s) F) :
    (∃ p q, decoded x = some p ∧ decoded y = some q ∧ rel b s p q) ∨
    (decoded x = none ∧ decoded y = none ∧ x.1 ≠ y.1) := by
  simp only [combined,Finset.mem_union] at h
  rcases h with h|h
  · simp only [slots,Finset.mem_image,Finset.mem_univ,true_and] at h
    obtain ⟨e,he⟩ := h
    unfold slotEdge at he
    split at he
    next ha =>
      rcases pair_cases he.symm hne with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Or.inl ⟨_,_,rfl,rfl,ha⟩
      · exact Or.inl ⟨_,_,rfl,rfl,rel_sym b s ha⟩
    next =>
      rcases pair_cases he.symm hne with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        first | exact Or.inr ⟨rfl,rfl,show (1 : Fin 4) ≠ 2 by decide⟩ | exact Or.inr ⟨rfl,rfl,show (2 : Fin 4) ≠ 1 by decide⟩
  · have hh := hF h
    simp only [pool,Finset.mem_image,Finset.mem_univ,true_and] at hh
    obtain ⟨⟨j,a,c⟩,he⟩ := hh
    have hlt : ∀ i, pa i < pb i := by decide
    rcases pair_cases he.symm hne with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,rfl,(hlt j).ne⟩
    · exact Or.inr ⟨rfl,rfl,(hlt j).ne'⟩

private theorem padded_no {k m n : ℕ} (hk : 4 < k) (hm : 2*m < k) (s : Fin k → Bit)
    {F : Finset (Finset (PadV (Core k m) n))} (hF : F ⊆ pool _ _)
    (f : Fin k ↪ PadV (Core k m) n)
    (hf : ∀ i j, i ≠ j → {f i,f j} ∈ combined (active (m := m) 1 s) F) : False := by
  have H (i j : Fin k) (h : i ≠ j) := classify_pair 1 s hF (f.injective.ne h) (hf i j h)
  by_cases hh : ∃ i p, decoded (f i) = some p
  · obtain ⟨i,p,hip⟩ := hh
    have allp (j : Fin k) : ∃ q, decoded (f j) = some q := by
      by_cases he : i = j
      · exact he ▸ ⟨p,hip⟩
      rcases H i j he with ⟨_,q,_,hq,_⟩|⟨hn,_⟩
      · exact ⟨q,hq⟩
      · simp [hip] at hn
    choose g hg using allp
    apply core_no (by omega) hm s g
    intro i j hij
    rcases H i j hij with ⟨p,q,hp,hq,hr⟩|⟨hp,_⟩
    · simp only [hg,Option.some.injEq] at hp hq
      subst p
      subst q
      exact hr
    · simp [hg] at hp
  · have hinj : Function.Injective (fun i => (f i).1) := by
      intro i j he
      by_contra hij
      rcases H i j hij with ⟨p,_,hp,_⟩|⟨_,_,hne⟩
      · exact hh ⟨i,p,hp⟩
      · exact hne he
    have hcard := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin] at hcard
    omega

private theorem rel_ne {k m : ℕ} (b : Bit) (s : Fin k → Bit) {p q : Core k m}
    (h : rel b s p q) : p ≠ q := by
  rintro rfl
  cases p with
  | inl a => exact h.1 rfl
  | inr a =>
    rcases h with h|h|h
    · exact h rfl
    · simp at h
    · simp at h

set_option maxHeartbeats 350000 in
private theorem finish (k m : ℕ) (hk : 256 ≤ k) (hm : 0 < m) (hmk : 2*m < k)
    (hs : (k : ℝ)^2 ≤ 5*(m : ℝ)^2) (hr : Fintype.card (Core k m) ≤ 5*k) :
let v : ℕ := 4*k^2
∃ (V : Type) (fv : Fintype V) (eqv : DecidableEq V),
letI : Fintype V := fv
letI : DecidableEq V := eqv
let U := (Finset.univ : Finset V).powersetCard 2
let clique := fun g : Finset (Finset V) =>
  ∃ S ∈ (Finset.univ : Finset V).powersetCard k, S.powersetCard 2 ⊆ g
let low := fun g : Finset (Finset V) =>
  ∃ t : ℝ, t < (k : ℝ) ∧ ∃ d : ℕ, ∃ c : Fin d, ∃ x : V → Fin d → ℝ,
    (∀ i, x i c = 1) ∧
    (∀ i j, i ≠ j → ({i,j} : Finset V) ∈ g →
      (Finset.univ.sum fun z => x i z * x j z) = 0) ∧
    (∀ i, (Finset.univ.sum fun z => x i z * x i z) ≤ t)
Fintype.card V = v ∧
∀ (t : ℕ) (wires : Fin t → Finset (Finset V))
  (score : Fin t → Finset (Finset V) → ℝ),
  (∀ a G H, (∀ e∈wires a, e∈G ↔ e∈H) → score a G=score a H) →
  (∀ G∈U.powersetCard (v.choose 2/2), ¬low G →
    (0 < Finset.univ.sum (fun a => score a G) ↔ clique G)) →
  ∃ a, k≤(wires a).card := by
  let C := Core k m
  let n := k^2-Fintype.card C
  let V := PadV C n
  have : NeZero m := ⟨hm.ne'⟩
  refine ⟨V,inferInstance,inferInstance,?_,?_⟩
  · have h : Fintype.card C ≤ k^2 := by nlinarith
    change Fintype.card (PadV C n) = 4*k^2
    simp only [PadV,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,n]
    rw [Nat.add_sub_of_le h]
  intro t wires score hloc hscore
  obtain ⟨lo,hi⟩ := pad_capacity k (Fintype.card C) hk hr
  obtain ⟨F,hF,hlayer⟩ := pad_layer (C := C) (n := n) lo hi
  let graph (b : Bit) (s : Fin k → Bit) := combined (active (m := m) b s) F
  let color (e : PairSlot C) := coreTag (by omega : 0 < k) (ends e).1 (ends e).2
  obtain ⟨tag,htag⟩ := slots_pairing (n := n) (by omega : 0 < k) color
  have memcore (b : Bit) (s : Fin k → Bit) {p q : C} (h : rel b s p q) :
      {port 0 p,port 0 q} ∈ graph b s := by
    simp only [graph,combined,Finset.mem_union]
    exact Or.inl ((core_present b s p q (rel_ne b s h)).mpr h)
  have correct (b : Bit) (s : Fin k → Bit) := hscore (graph b s) (hlayer (active b s)) (by
    rintro ⟨w,hw,d,c,x,hc,ho,hn⟩
    apply hw.not_ge
    refine core_high hs s b w c (fun p => x (port 0 p)) (fun p => hc _) ?_ (fun p => hn _)
    intro p q hp
    apply ho _ _ _ (memcore b s hp)
    exact fun he => rel_ne b s hp (Sum.inl.inj (congrArg Prod.snd he)))
  classical
  apply local_sum_obstruction (graph 0) (graph 1) tag slide _ wires score hloc
  · intro s
    apply (correct 0 s).mpr
    apply (clique_map _).mpr
    let f (i : Fin k) : V := port 0 (Sum.inl (i,-s i) : C)
    have hf : Function.Injective f := by
      intro i j hij
      let get (v : V) : Fin k := v.2.elim (fun c : C => c.elim Prod.fst (fun _ => i)) (fun _ => i)
      exact congrArg get hij
    refine ⟨⟨f,hf⟩,?_⟩
    intro i j hij
    exact memcore 0 s (p := Sum.inl (i,-s i)) (q := Sum.inl (j,-s j)) (yes_chain s i j hij)
  · intro s
    apply le_of_not_gt
    intro hpos
    obtain ⟨f,hf⟩ := (clique_map _).mp ((correct 1 s).mp hpos)
    exact padded_no (by omega) hmk s hF f hf
  · intro i s e he
    simp only [graph,combined,Finset.mem_union]
    apply or_congr_left'
    intro _
    exact htag _ _ i (fun z hz => core_slide (by omega) s i (ends z).1 (ends z).2 hz) e he

end PEqualNP.Outside.L_clb_292

open PEqualNP.Outside.L_clb_292 in
theorem PEqualNP.Outside.L_clb_292 : ∀ u : ℕ,
let k := 2^(u+8)
let v := 4*k^2
∃ (V : Type) (fv : Fintype V) (eqv : DecidableEq V),
letI : Fintype V := fv
letI : DecidableEq V := eqv
let U := (Finset.univ : Finset V).powersetCard 2
let clique := fun g : Finset (Finset V) =>
  ∃ S ∈ (Finset.univ : Finset V).powersetCard k, S.powersetCard 2 ⊆ g
let low := fun g : Finset (Finset V) =>
  ∃ t : ℝ, t < (k : ℝ) ∧ ∃ d : ℕ, ∃ c : Fin d, ∃ x : V → Fin d → ℝ,
    (∀ i, x i c = 1) ∧
    (∀ i j, i ≠ j → ({i,j} : Finset V) ∈ g →
      (Finset.univ.sum fun z => x i z * x j z) = 0) ∧
    (∀ i, (Finset.univ.sum fun z => x i z * x i z) ≤ t)
Fintype.card V = v ∧
∀ (t : ℕ) (wires : Fin t → Finset (Finset V))
  (score : Fin t → Finset (Finset V) → ℝ),
  (∀ a G H, (∀ e∈wires a, e∈G ↔ e∈H) → score a G=score a H) →
  (∀ G∈U.powersetCard (v.choose 2/2), ¬low G →
    (0 < Finset.univ.sum (fun a => score a G) ↔ clique G)) →
  ∃ a, k≤(wires a).card := by
  intro u
  obtain ⟨hk,hm,hmk,hs,hr⟩ := sizes u
  exact finish _ _ hk hm hmk hs hr
