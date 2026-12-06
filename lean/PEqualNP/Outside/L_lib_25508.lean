import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25508

variable {V : Type}

def Undir (R : V → V → Prop) := ∀ ⦃x y⦄, R x y → R y x

variable [DecidableEq V]
variable {R : V → V → Prop} {S A B : Finset V} {a b v : V}

noncomputable def nb (R : V → V → Prop) (S : Finset V) (v : V) : Finset V := by
  classical exact S.filter (R v)

omit [DecidableEq V] in
@[simp] theorem mem_nb {u : V} : u ∈ nb R S v ↔ u ∈ S ∧ R v u := by
  classical exact Finset.mem_filter

def Good (R : V → V → Prop) (S : Finset V) (c : V → Fin 3) :=
  ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → R x y → c x ≠ c y

def Col (R : V → V → Prop) (S : Finset V) := ∃ c, Good R S c

def Free (R : V → V → Prop) (S : Finset V) :=
  ¬ ∃ f : Fin 4 → V, (∀ i, f i ∈ S) ∧ ∀ i j, i ≠ j → R (f i) (f j)

omit [DecidableEq V] in
theorem nb_mono (h : A ⊆ B) : nb R A v ⊆ nb R B v := by
  simp only [Finset.subset_iff, mem_nb] at *
  grind

theorem spare (T : Finset (Fin 3)) (h : T.card ≤ 2) : ∃ i, i ∉ T := by
  by_contra! hh
  have he : T = Finset.univ := Finset.eq_univ_of_forall hh
  subst T
  simp at h

theorem paint (sy : Undir R) (ir : ∀ x, ¬ R x x) {c : V → Fin 3}
    (hc : Good R S c) (i : Fin 3) (hi : ∀ x ∈ nb R S v, c x ≠ i) :
    Good R (insert v S) (Function.update c v i) := by
  intro x hx y hy hxy
  by_cases hxv : x = v
  · subst x
    have hyv : y ≠ v := fun h => ir v (h ▸ hxy)
    simp only [Function.update_self, Function.update_of_ne hyv]
    exact (hi y (mem_nb.mpr ⟨(Finset.mem_insert.mp hy).resolve_left hyv, hxy⟩)).symm
  by_cases hyv : y = v
  · subst y
    simp only [Function.update_self, Function.update_of_ne hxv]
    exact hi x (mem_nb.mpr ⟨(Finset.mem_insert.mp hx).resolve_left hxv, sy hxy⟩)
  simp only [Function.update_of_ne hxv, Function.update_of_ne hyv]
  exact hc ((Finset.mem_insert.mp hx).resolve_left hxv)
    ((Finset.mem_insert.mp hy).resolve_left hyv) hxy

omit [DecidableEq V] in
theorem available {c : V → Fin 3} (h : (nb R S v).card ≤ 2) :
    ∃ i, ∀ x ∈ nb R S v, c x ≠ i := by
  obtain ⟨i, hi⟩ := spare ((nb R S v).image c) (Finset.card_image_le.trans h)
  exact ⟨i, fun x hx e => hi (e ▸ Finset.mem_image_of_mem c hx)⟩

theorem align (p q i j : Fin 3) (h : p = q ↔ i = j) :
    ∃ e : Equiv.Perm (Fin 3), e p = i ∧ e q = j := by
  let t := Equiv.swap p i
  refine ⟨t.trans (Equiv.swap (t q) j), ?_, ?_⟩
  · change Equiv.swap (t q) j (t p) = i
    have ht : t p = i := Equiv.swap_apply_left p i
    rw [ht]
    by_cases hp : p = q
    · subst q
      simp [ht, h.mp rfl]
    · have hq : i ≠ t q := fun he => hp (t.injective (ht.trans he))
      exact Equiv.swap_apply_of_ne_of_ne hq (fun he => hp (h.mpr he))
  · exact Equiv.swap_apply_left _ _

omit [DecidableEq V] in
theorem recolor {c : V → Fin 3} (hc : Good R S c) (i j : Fin 3)
    (h : c a = c b ↔ i = j) : ∃ d, Good R S d ∧ d a = i ∧ d b = j := by
  obtain ⟨e, he, hf⟩ := align _ _ _ _ h
  exact ⟨e ∘ c, fun _ hx _ hy hxy => e.injective.ne (hc hx hy hxy), he, hf⟩

def side (S : Finset V) (a b : V) := insert a (insert b S)

@[simp] theorem mem_side {x : V} : x ∈ side S a b ↔ x = a ∨ x = b ∨ x ∈ S := by
  simp [side]

def Flex (R : V → V → Prop) (S : Finset V) (a b : V) :=
  ∀ i j : Fin 3, ∃ c, Good R (side S a b) c ∧ c a = i ∧ c b = j

omit [DecidableEq V] in
theorem Good.mono {c : V → Fin 3} (hc : Good R B c) (h : A ⊆ B) : Good R A c :=
  fun _ hx _ hy hxy => hc (h hx) (h hy) hxy

theorem flex_zero (sy : Undir R) (ir : ∀ x, ¬ R x x) (hab : a ≠ b) (hn : ¬ R a b)
    (h : (nb R S a).card = 0) (col : Col R (side S a b)) : Flex R S a b := by
  intro i j
  obtain ⟨c, hc⟩ := col
  let e := Equiv.swap (c b) j
  have hg : Good R (insert b S) (e ∘ c) :=
    fun _ hx _ hy hxy => e.injective.ne
      (hc (Finset.mem_insert_of_mem hx) (Finset.mem_insert_of_mem hy) hxy)
  have hz : nb R S a = ∅ := Finset.card_eq_zero.mp h
  have he := paint sy ir (v := a) hg i (by
    intro x hx
    obtain ⟨hm, hr⟩ := mem_nb.mp hx
    rcases Finset.mem_insert.mp hm with rfl | hs
    · exact (hn hr).elim
    · have : x ∈ nb R S a := mem_nb.mpr ⟨hs, hr⟩
      simp [hz] at this)
  exact ⟨_, he, Function.update_self .., by simp [Function.update_of_ne hab.symm, e]⟩

theorem flex_swap (h : Flex R S b a) : Flex R S a b := by
  intro i j
  obtain ⟨c, hc, hb, ha⟩ := h j i
  exact ⟨c, by simpa [side, Finset.insert_comm] using hc, ha, hb⟩

theorem flex_small (sy : Undir R) (ir : ∀ x, ¬ R x x) (hab : a ≠ b) (hn : ¬ R a b)
    (ha : (nb R S a).card ≤ 1) (hb : (nb R S b).card ≤ 1) (col : Col R S) :
    Flex R S a b := by
  classical
  intro i j
  obtain ⟨c, hc⟩ := col
  let ca := (nb R S a).image c
  let cb := (nb R S b).image c
  have hca : ca.card ≤ 1 := Finset.card_image_le.trans ha
  have hcb : cb.card ≤ 1 := Finset.card_image_le.trans hb
  obtain ⟨u, w, hua, hwb, huw⟩ : ∃ u w, u ∉ ca ∧ w ∉ cb ∧ (u = w ↔ i = j) := by
    by_cases hij : i = j
    · obtain ⟨u, hu⟩ := spare (ca ∪ cb) ((Finset.card_union_le _ _).trans (by omega))
      simp only [Finset.mem_union, not_or] at hu
      exact ⟨u, u, hu.1, hu.2, by simp [hij]⟩
    · obtain ⟨u, hu⟩ := spare ca (by omega)
      obtain ⟨w, hw⟩ := spare (insert u cb) ((Finset.card_insert_le _ _).trans (by omega))
      simp only [Finset.mem_insert, not_or] at hw
      exact ⟨u, w, hu, hw.2, by simp [hij, Ne.symm hw.1]⟩
  have h1 := paint sy ir (v := b) hc w (by
    intro x hx he
    exact hwb (he ▸ Finset.mem_image_of_mem c hx))
  have h2 := paint sy ir (v := a) h1 u (by
    intro x hx
    obtain ⟨hs, hr⟩ := mem_nb.mp hx
    have hxb : x ≠ b := fun he => hn (he ▸ hr)
    rw [Function.update_of_ne hxb]
    intro he
    exact hua (he ▸ Finset.mem_image_of_mem c (mem_nb.mpr
      ⟨(Finset.mem_insert.mp hs).resolve_left hxb, hr⟩)))
  apply recolor (S := side S a b) h2 i j
  simpa [Function.update_of_ne hab.symm] using huw

def plus (R : V → V → Prop) (a b x y : V) := R x y ∨ x = a ∧ y = b ∨ x = b ∧ y = a

omit [DecidableEq V] in
theorem plus_sym (sy : Undir R) : Undir (plus R a b) := by
  unfold Undir plus at *
  grind

omit [DecidableEq V] in
theorem plus_ir (ir : ∀ x, ¬ R x x) (hab : a ≠ b) : ∀ x, ¬ plus R a b x x := by
  unfold plus
  grind

theorem nb_plus_left (ir : ∀ x, ¬ R x x) :
    nb (plus R a b) (side S a b) a ⊆ insert b (nb R S a) := by
  intro x hx
  simp only [mem_nb, mem_side, plus, Finset.mem_insert] at *
  grind

theorem nb_plus_right (ir : ∀ x, ¬ R x x) :
    nb (plus R a b) (side S a b) b ⊆ insert a (nb R S b) := by
  intro x hx
  simp only [mem_nb, mem_side, plus, Finset.mem_insert] at *
  grind

def Bounded (R : V → V → Prop) (S : Finset V) := ∀ x ∈ S, (nb R S x).card ≤ 3

omit [DecidableEq V] in
theorem Bounded.mono (h : Bounded R B) (hs : A ⊆ B) : Bounded R A :=
  fun x hx => (Finset.card_le_card (nb_mono hs)).trans (h x (hs hx))

omit [DecidableEq V] in
theorem Free.mono (h : Free R B) (hs : A ⊆ B) : Free R A :=
  fun ⟨f, hf, hr⟩ => h ⟨f, fun i => hs (hf i), hr⟩

theorem plus_bounded (ir : ∀ x, ¬ R x x) (hd : Bounded R (side S a b))
    (ha : (nb R S a).card ≤ 2) (hb : (nb R S b).card ≤ 2) :
    Bounded (plus R a b) (side S a b) := by
  intro x hx
  rcases eq_or_ne x a with rfl | hxa
  · exact (Finset.card_le_card (nb_plus_left ir)).trans ((Finset.card_insert_le _ _).trans (by omega))
  rcases eq_or_ne x b with rfl | hxb
  · exact (Finset.card_le_card (nb_plus_right ir)).trans ((Finset.card_insert_le _ _).trans (by omega))
  apply le_trans _ (hd x hx)
  apply Finset.card_le_card
  simp only [Finset.subset_iff, mem_nb, plus, hxa, hxb, false_and, or_false, imp_self, implies_true]

theorem free_low {Q : V → V → Prop} (ir : ∀ x, ¬ Q x x) (hf : Free R S)
    (hl : (nb Q S v).card ≤ 2) (h : ∀ x y, x ≠ v → y ≠ v → Q x y → R x y) :
    Free Q S := by
  rintro ⟨f, hm, hr⟩
  have inj : Function.Injective f := by
    intro i j he
    by_contra hn
    exact ir _ (he ▸ hr i j hn)
  have hn : ∀ i, f i ≠ v := by
    intro i hi
    let t := (Finset.univ : Finset (Fin 4)).erase i
    have hs : t.image f ⊆ nb Q S v := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      exact mem_nb.mpr ⟨hm j, hi ▸ hr i j (Finset.ne_of_mem_erase hj).symm⟩
    have hh := Finset.card_le_card hs
    rw [Finset.card_image_of_injective _ inj] at hh
    have ht : t.card = 3 := by simp [t]
    omega
  exact hf ⟨f, hm, fun i j hij => h _ _ (hn i) (hn j) (hr i j hij)⟩

theorem plus_free (ir : ∀ x, ¬ R x x) (hab : a ≠ b) (hf : Free R (side S a b))
    (hl : (nb R S a).card ≤ 1 ∨ (nb R S b).card ≤ 1) :
    Free (plus R a b) (side S a b) := by
  rcases hl with ha | hb
  · apply free_low (v := a) (plus_ir ir hab) hf
    · exact (Finset.card_le_card (nb_plus_left ir)).trans ((Finset.card_insert_le _ _).trans (by omega))
    · unfold plus
      grind
  · apply free_low (v := b) (plus_ir ir hab) hf
    · exact (Finset.card_le_card (nb_plus_right ir)).trans ((Finset.card_insert_le _ _).trans (by omega))
    · unfold plus
      grind

theorem glue (sy : Undir R) (hd : Disjoint A B)
    (ha : a ∉ A) (hb : b ∉ A) (cross : ∀ x ∈ A, ∀ y ∈ B, ¬ R x y)
    {c d : V → Fin 3} (hc : Good R (side A a b) c) (hf : Good R (side B a b) d)
    (ea : c a = d a) (eb : c b = d b) : Col R (side (A ∪ B) a b) := by
  let g := fun x => if x ∈ A then c x else d x
  have h1 (x) (hx : x ∈ side A a b) : g x = c x := by
    rcases mem_side.mp hx with rfl | rfl | hx
    · simp [g, ha, ea]
    · simp [g, hb, eb]
    · simp [g, hx]
  have h2 (x) (hx : x ∈ side B a b) : g x = d x := by
    rcases mem_side.mp hx with rfl | rfl | hx
    · simp [g, ha]
    · simp [g, hb]
    · have hn : x ∉ A := fun hxA => Finset.disjoint_left.mp hd hxA hx
      simp [g, hn]
  refine ⟨g, ?_⟩
  intro x hx y hy hxy
  have hh : (x ∈ side A a b ∧ y ∈ side A a b) ∨ (x ∈ side B a b ∧ y ∈ side B a b) := by
    simp only [mem_side, Finset.mem_union] at *
    have hyx := sy hxy
    grind
  rcases hh with ⟨hxl, hyl⟩ | ⟨hxr, hyr⟩
  · rw [h1 x hxl, h1 y hyl]
    exact hc hxl hyl hxy
  · rw [h2 x hxr, h2 y hyr]
    exact hf hxr hyr hxy

def Smaller (S : Finset V) :=
  ∀ (T : Finset V), T.card < S.card → ∀ Q : V → V → Prop,
    Undir Q → (∀ x, ¬ Q x x) → Bounded Q T → Free Q T → Col Q T

theorem side_lt (hs : B.Nonempty) (ha : a ∉ B) (hb : b ∉ B) (hd : Disjoint A B) :
    (side A a b).card < (side (A ∪ B) a b).card := by
  apply Finset.card_lt_card
  obtain ⟨x, hx⟩ := hs
  have hn : x ∉ A := fun h => Finset.disjoint_left.mp hd h hx
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro y hy
    simp only [mem_side, Finset.mem_union] at *
    tauto
  · intro he
    have hxr : x ∈ side (A ∪ B) a b := mem_side.mpr (Or.inr (Or.inr (Finset.mem_union_right _ hx)))
    rw [← he] at hxr
    simp only [mem_side] at hxr
    grind

theorem degree_sum (hd : Disjoint A B) (hs : A ∪ B ⊆ S) (hv : v ∈ S)
    (bound : Bounded R S) : (nb R A v).card + (nb R B v).card ≤ 3 := by
  have hd' : Disjoint (nb R A v) (nb R B v) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact Finset.disjoint_left.mp hd (mem_nb.mp hx).1 (mem_nb.mp hy).1
  rw [← Finset.card_union_of_disjoint hd']
  apply le_trans _ (bound v hv)
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_union, mem_nb] at hx
  rcases hx with ⟨hx, hr⟩ | ⟨hx, hr⟩
  · exact mem_nb.mpr ⟨hs (Finset.mem_union_left _ hx), hr⟩
  · exact mem_nb.mpr ⟨hs (Finset.mem_union_right _ hx), hr⟩

theorem rigid (sy : Undir R) (ir : ∀ x, ¬ R x x) (hab : a ≠ b) (hn : ¬ R a b)
    (col : Col R (side S a b)) (h : ¬ Flex R S a b) :
    1 ≤ (nb R S a).card ∧ 1 ≤ (nb R S b).card ∧
      (2 ≤ (nb R S a).card ∨ 2 ≤ (nb R S b).card) := by
  have h1 : (nb R S a).card ≠ 0 := fun hz => h (flex_zero sy ir hab hn hz col)
  have h2 : (nb R S b).card ≠ 0 := by
    intro hz
    have hc : Col R (side S b a) := by simpa [side, Finset.insert_comm] using col
    exact h (flex_swap (flex_zero sy ir hab.symm (fun he => hn (sy he)) hz hc))
  have h3 : ¬ ((nb R S a).card ≤ 1 ∧ (nb R S b).card ≤ 1) := by
    rintro ⟨ha, hb⟩
    obtain ⟨c, hc⟩ := col
    exact h (flex_small sy ir hab hn ha hb ⟨c, hc.mono (fun _ hx => mem_side.mpr (Or.inr (Or.inr hx)))⟩)
  omega

theorem distinct_side (ih : Smaller S) (sy : Undir R) (ir : ∀ x, ¬ R x x)
    (hd : Bounded R S) (hf : Free R S) (hab : a ≠ b)
    (hs : side A a b ⊆ S) (hlt : (side A a b).card < S.card)
    (ha : (nb R A a).card ≤ 2) (hb : (nb R A b).card ≤ 2)
    (hl : (nb R A a).card ≤ 1 ∨ (nb R A b).card ≤ 1) :
    ∃ c, Good R (side A a b) c ∧ c a ≠ c b := by
  obtain ⟨c, hc⟩ := ih _ hlt (plus R a b) (plus_sym sy) (plus_ir ir hab)
    (plus_bounded ir (hd.mono hs) ha hb) (plus_free ir hab (hf.mono hs) hl)
  exact ⟨c, fun _ hx _ hy hr => hc hx hy (Or.inl hr),
    hc (by simp) (by simp) (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩

theorem separate (ih : Smaller S) (sy : Undir R) (ir : ∀ x, ¬ R x x)
    (hd : Bounded R S) (hf : Free R S) (hab : a ≠ b) (hn : ¬ R a b)
    (cov : S = side (A ∪ B) a b) (hA : A.Nonempty) (hB : B.Nonempty)
    (haA : a ∉ A) (hbA : b ∉ A) (haB : a ∉ B) (hbB : b ∉ B)
    (dis : Disjoint A B) (cross : ∀ x ∈ A, ∀ y ∈ B, ¬ R x y) : Col R S := by
  have lA : (side A a b).card < S.card := cov ▸ side_lt hB haB hbB dis
  have lB : (side B a b).card < S.card := by
    rw [cov, Finset.union_comm]
    exact side_lt hA haA hbA dis.symm
  have sA : side A a b ⊆ S := by
    rw [cov]
    intro x hx
    simp only [mem_side, Finset.mem_union] at *
    tauto
  have sB : side B a b ⊆ S := by
    rw [cov]
    intro x hx
    simp only [mem_side, Finset.mem_union] at *
    tauto
  have cA := ih _ lA R sy ir (hd.mono sA) (hf.mono sA)
  have cB := ih _ lB R sy ir (hd.mono sB) (hf.mono sB)
  rw [cov]
  by_cases fA : Flex R A a b
  · obtain ⟨d, h⟩ := cB
    obtain ⟨c, g, ea, eb⟩ := fA (d a) (d b)
    exact glue sy dis haA hbA cross g h ea eb
  by_cases fB : Flex R B a b
  · obtain ⟨c, g⟩ := cA
    obtain ⟨d, h, ea, eb⟩ := fB (c a) (c b)
    exact glue sy dis haA hbA cross g h ea.symm eb.symm
  obtain ⟨a1, a2, a3⟩ := rigid sy ir hab hn cA fA
  obtain ⟨b1, b2, b3⟩ := rigid sy ir hab hn cB fB
  have hs : A ∪ B ⊆ S := by
    rw [cov]
    exact fun _ hx => mem_side.mpr (Or.inr (Or.inr hx))
  have sa := degree_sum dis hs (sA (mem_side.mpr (Or.inl rfl))) hd
  have sb := degree_sum dis hs (sA (mem_side.mpr (Or.inr (Or.inl rfl)))) hd
  obtain ⟨c, g, ec⟩ := distinct_side ih sy ir hd hf hab sA lA (by omega) (by omega) (by omega)
  obtain ⟨d, h, ed⟩ := distinct_side ih sy ir hd hf hab sB lB (by omega) (by omega) (by omega)
  obtain ⟨e, he, ea, eb⟩ := recolor (a := a) (b := b) h (c a) (c b) (by simp [ec, ed])
  exact glue sy dis haA hbA cross g he ea.symm eb.symm

omit [DecidableEq V] in
theorem degree_drop {x y : V} (hd : Bounded R S) (hs : A ⊆ S) (hx : x ∈ S)
    (hy : y ∈ S) (ho : y ∉ A) (he : R x y) : (nb R A x).card ≤ 2 := by
  have lt : nb R A x ⊂ nb R S x := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨nb_mono hs, fun eq => ho ?_⟩
    have hm : y ∈ nb R S x := mem_nb.mpr ⟨hy, he⟩
    rw [← eq] at hm
    exact (mem_nb.mp hm).1
  have := Finset.card_lt_card lt
  have := hd x hx
  omega

def Crosses (R : V → V → Prop) (I : Finset V) (v : V) :=
  ∀ T ⊆ I, T.Nonempty → v ∉ T → ∃ x ∈ T, ∃ y ∈ I, y ∉ T ∧ R x y

theorem peel (I U : Finset V) (sy : Undir R) (ir : ∀ x, ¬ R x x)
    (hd : Bounded R S) (hn : ¬ R a b) (ha : a ∉ I) (hb : b ∉ I)
    (hs : side I a b ⊆ S) (cross : Crosses R I v) (hu : U ⊆ I) (hv : v ∉ U) :
    ∃ c, Good R (side U a b) c ∧ c a = c b := by
  classical
  rcases U.eq_empty_or_nonempty with rfl | hU
  · refine ⟨fun _ => 0, ?_, rfl⟩
    intro x hx y hy hxy
    simp only [mem_side, Finset.notMem_empty, or_false] at hx hy
    have hyx := sy hxy
    grind
  obtain ⟨x, hx, y, hy, hyo, hxy⟩ := cross U hu hU hv
  have hxu : U.erase x ⊆ U := Finset.erase_subset ..
  obtain ⟨c, hc, eq⟩ := peel I (U.erase x) sy ir hd hn ha hb hs cross
    (hxu.trans hu) (fun hm => hv (hxu hm))
  have hsi : side (U.erase x) a b ⊆ S := by
    intro z hz
    apply hs
    simp only [mem_side] at hz ⊢
    exact hz.imp_right (fun h => h.imp_right (fun e => hu (hxu e)))
  have hxo : x ∈ S := hs (mem_side.mpr (Or.inr (Or.inr (hu hx))))
  have hys : y ∈ S := hs (mem_side.mpr (Or.inr (Or.inr hy)))
  have hys' : y ∉ side (U.erase x) a b := by
    simp only [mem_side, Finset.mem_erase]
    grind
  obtain ⟨i, hi⟩ := available (c := c) (degree_drop hd hsi hxo hys hys' hxy)
  have hg := paint sy ir hc i hi
  have hiU : insert x (side (U.erase x) a b) = side U a b := by
    ext z
    simp only [mem_side, Finset.mem_erase, Finset.mem_insert]
    grind
  rw [hiU] at hg
  have hxa : a ≠ x := fun e => ha (e ▸ hu hx)
  have hxb : b ≠ x := fun e => hb (e ▸ hu hx)
  exact ⟨_, hg, by simpa [Function.update_of_ne hxa, Function.update_of_ne hxb] using eq⟩
termination_by U.card
decreasing_by exact Finset.card_erase_lt_of_mem hx

theorem finish_pair (ih : Smaller S) (sy : Undir R) (ir : ∀ x, ¬ R x x)
    (hd : Bounded R S) (hf : Free R S) (hv : v ∈ S) (ha : a ∈ nb R S v)
    (hb : b ∈ nb R S v) (hab : a ≠ b) (hn : ¬ R a b) : Col R S := by
  classical
  obtain ⟨has, hva⟩ := mem_nb.mp ha
  obtain ⟨hbs, hvb⟩ := mem_nb.mp hb
  let I := (S.erase a).erase b
  have haI : a ∉ I := by simp [I]
  have hbI : b ∉ I := by simp [I]
  have hvI : v ∈ I := by
    simp only [I, Finset.mem_erase]
    grind
  have cov : S = side I a b := by
    ext x
    simp only [mem_side, I, Finset.mem_erase]
    grind
  by_cases cross : Crosses R I v
  · let U := I.erase v
    obtain ⟨c, hc, eq⟩ := peel I U sy ir hd hn haI hbI (le_of_eq cov.symm)
      cross (Finset.erase_subset ..) (by simp [U])
    have hs : insert v (side U a b) = S := by
      rw [cov]
      ext x
      simp only [Finset.mem_insert, mem_side, U, Finset.mem_erase]
      grind
    have hcS := (hd v hv)
    have hne : ((nb R S v).image c).card ≠ (nb R S v).card := by
      intro he
      exact hab ((Finset.card_image_iff.mp he) ha hb eq)
    have hle : ((nb R S v).image c).card ≤ (nb R S v).card := Finset.card_image_le
    obtain ⟨i, hi⟩ := spare ((nb R S v).image c) (by omega)
    rw [← hs]
    apply Exists.intro _ (paint sy ir hc i ?_)
    intro x hx e
    apply hi
    apply e ▸ Finset.mem_image_of_mem c
    exact nb_mono (hs ▸ Finset.subset_insert ..) hx
  · unfold Crosses at cross
    push Not at cross
    obtain ⟨A, hA, hAn, hvA, hno⟩ := cross
    let B := I \ A
    have hB : B ⊆ I := Finset.sdiff_subset
    have hu : A ∪ B = I := Finset.union_sdiff_of_subset hA
    apply separate ih sy ir hd hf hab hn (hu ▸ cov) hAn (⟨v, Finset.mem_sdiff.mpr ⟨hvI, hvA⟩⟩ : B.Nonempty)
      (fun h => haI (hA h)) (fun h => hbI (hA h)) (fun h => haI (hB h)) (fun h => hbI (hB h))
    · exact Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp hy).2 hx
    · intro x hx y hy he
      exact hno x hx y (hB hy) (Finset.mem_sdiff.mp hy).2 he

theorem choose_pair (sy : Undir R) (hf : Free R S) (hv : v ∈ S) (h3 : (nb R S v).card = 3) :
    ∃ a ∈ nb R S v, ∃ b ∈ nb R S v, a ≠ b ∧ ¬ R a b := by
  obtain ⟨x, y, z, hxy, hxz, hyz, he⟩ := Finset.card_eq_three.mp h3
  have hx : x ∈ nb R S v := by simp [he]
  have hy : y ∈ nb R S v := by simp [he]
  have hz : z ∈ nb R S v := by simp [he]
  by_cases xy : R x y
  · by_cases xz : R x z
    · by_cases yz : R y z
      · obtain ⟨hxs, vx⟩ := mem_nb.mp hx
        obtain ⟨hys, vy⟩ := mem_nb.mp hy
        obtain ⟨hzs, vz⟩ := mem_nb.mp hz
        apply False.elim
        apply hf
        refine ⟨![v, x, y, z], ?_, ?_⟩
        · intro i
          fin_cases i <;> assumption
        · intro i j hij
          fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | assumption | (apply sy; assumption)
      · exact ⟨y, hy, z, hz, hyz, yz⟩
    · exact ⟨x, hx, z, hz, hxz, xz⟩
  · exact ⟨x, hx, y, hy, hxy, xy⟩

theorem color_all (S : Finset V) (R : V → V → Prop) (sy : Undir R) (ir : ∀ x, ¬ R x x)
    (hd : Bounded R S) (hf : Free R S) : Col R S := by
  classical
  have ih : Smaller S := fun T _ Q sq iq dq fq => color_all T Q sq iq dq fq
  rcases S.eq_empty_or_nonempty with rfl | hs
  · exact ⟨fun _ => 0, by intro x hx; simp at hx⟩
  obtain ⟨v, hv⟩ := hs
  by_cases h2 : (nb R S v).card ≤ 2
  · have he := Finset.erase_subset v S
    obtain ⟨c, hc⟩ := ih _ (Finset.card_erase_lt_of_mem hv) R sy ir (hd.mono he) (hf.mono he)
    obtain ⟨i, hi⟩ := available (c := c) ((Finset.card_le_card (nb_mono he)).trans h2)
    exact ⟨_, Finset.insert_erase hv ▸ paint sy ir hc i hi⟩
  · have h := hd v hv
    obtain ⟨a, ha, b, hb, hab, hn⟩ := choose_pair sy hf hv (by omega)
    exact finish_pair ih sy ir hd hf hv ha hb hab hn
termination_by S.card

end PEqualNP.Outside.L_lib_25508

theorem PEqualNP.Outside.L_lib_25508 : ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
  (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
  (∀ v : Fin n, (Finset.univ.filter (fun u : Fin n => adj v u = true)).card ≤ 3) →
  (¬ ∃ f : Fin 4 → Fin n, ∀ x y, x ≠ y → adj (f x) (f y) = true) →
  ∃ col : Fin n → Fin 3, ∀ u v, adj u v = true → col u ≠ col v := by
  intro n adj sym loop deg clique
  classical
  let R := fun x y => adj x y = true
  have sy : L_lib_25508.Undir R := fun {x y} h => (sym x y).symm.trans h
  have ir : ∀ x, ¬ R x x := by simp [R, loop]
  have hd : L_lib_25508.Bounded R Finset.univ := by
    intro v _
    simpa [L_lib_25508.nb, R] using deg v
  have hf : L_lib_25508.Free R Finset.univ := fun ⟨f, _, h⟩ => clique ⟨f, h⟩
  obtain ⟨c, hc⟩ := L_lib_25508.color_all Finset.univ R sy ir hd hf
  exact ⟨c, fun u v h => hc (Finset.mem_univ u) (Finset.mem_univ v) h⟩
