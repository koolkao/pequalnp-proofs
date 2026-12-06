import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25550

variable {V W : Type} [DecidableEq V] [DecidableEq W]

def inside (E : Finset (Finset V)) (S : Finset V) := E.filter (· ⊆ S)

@[simp] theorem mem_inside {E : Finset (Finset V)} {S e : Finset V} :
    e ∈ inside E S ↔ e ∈ E ∧ e ⊆ S := Finset.mem_filter

def potential (E : Finset (Finset V)) (S : Finset V) : ℤ :=
  5 * (S.card : ℤ) - 3 * (inside E S).card

def Good (E : Finset (Finset V)) (c : V → Fin 3) :=
  ∀ e ∈ E, Set.InjOn c (e : Set V)

def Col (E : Finset (Finset V)) := ∃ c, Good E c

def Smaller (k : ℕ) := ∀ (W : Type) [DecidableEq W] (B : Finset W) (Q : Finset (Finset W)),
  B.card < k → Q ⊆ B.powersetCard 2 → ¬ Col Q →
  ∃ T ⊆ B, ¬ Col (inside Q T) ∧ potential Q T ≤ 2

variable {S A T : Finset V} {E : Finset (Finset V)}

theorem inside_mono (h : A ⊆ S) : inside E A ⊆ inside E S :=
  fun _ he => ⟨(mem_inside.mp he).1,(mem_inside.mp he).2.trans h⟩ |> mem_inside.mpr

theorem inside_twice (h : A ⊆ S) : inside (inside E S) A = inside E A := by
  ext e
  simp only [mem_inside]
  exact ⟨fun ⟨⟨he,_⟩,ha⟩ => ⟨he,ha⟩,fun ⟨he,ha⟩ => ⟨⟨he,ha.trans h⟩,ha⟩⟩

theorem inside_full (h : E ⊆ S.powersetCard 2) : inside E S = E := by
  ext e
  exact mem_inside.trans ⟨And.left,fun he => ⟨he,(Finset.mem_powersetCard.mp (h he)).1⟩⟩

theorem inside_valid (h : E ⊆ S.powersetCard 2) : inside E A ⊆ A.powersetCard 2 := by
  intro e he
  obtain ⟨hm,hs⟩ := mem_inside.mp he
  exact Finset.mem_powersetCard.mpr ⟨hs,(Finset.mem_powersetCard.mp (h hm)).2⟩

theorem small_potential (h : E ⊆ S.powersetCard 2) (h₂ : 2 ≤ A.card) (h₃ : A.card ≤ 3) :
    6 ≤ potential E A := by
  have z := Finset.card_le_card (inside_valid (A := A) h)
  rw [Finset.card_powersetCard] at z
  unfold potential
  interval_cases k : A.card  <;> norm_num at * <;> omega

def tag (A : Finset V) (c : V → Fin 3) (v : V) : V ⊕ Fin 3 :=
  if v ∈ A then .inr (c v) else .inl v

def core (V : Type) : Finset (V ⊕ Fin 3) :=
  Finset.univ.map (Function.Embedding.inr)

def ground (S A : Finset V) := ((S \ A).map (Function.Embedding.inl (β := Fin 3))) ∪ core V

def foldEdges (E : Finset (Finset V)) (A : Finset V) (c : V → Fin 3) :=
  (core V).powersetCard 2 ∪ (E \ inside E A).image (fun e => e.image (tag A c))

omit [DecidableEq V] in
@[simp] theorem inr_core (i : Fin 3) : Sum.inr i ∈ core V := by simp [core]
omit [DecidableEq V] in
@[simp] theorem inl_core (v : V) : Sum.inl v ∉ core V := by simp [core]
omit [DecidableEq V] in
@[simp] theorem card_core : (core V).card = 3 := by simp [core]

theorem tag_mem {x : V} (hx : x ∈ S) (c : V → Fin 3) : tag A c x ∈ ground S A := by
  by_cases ha : x ∈ A <;> simp [tag,ground,ha,hx]

theorem tag_inj {e : Finset V} {c : V → Fin 3} (ha : ¬ e ⊆ A) (h₂ : e.card = 2) :
    Set.InjOn (tag A c) (e : Set V) := by
  obtain ⟨x,y,hn,rfl⟩ := Finset.card_eq_two.mp h₂
  intro a h₁ b h₂ he
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at h₁ h₂
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at ha
  rcases h₁ with rfl|rfl <;> rcases h₂ with h|h <;> subst b <;> simp_all [tag] <;> split_ifs at he <;> grind

theorem fold_valid (h : E ⊆ S.powersetCard 2) (c : V → Fin 3) :
    foldEdges E A c ⊆ (ground S A).powersetCard 2 := by
  intro e he
  rcases Finset.mem_union.mp he with he|he
  · obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp he
    exact Finset.mem_powersetCard.mpr ⟨hs.trans Finset.subset_union_right,hc⟩
  · obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp hf
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp (h hm)
    refine Finset.mem_powersetCard.mpr ⟨?_,(Finset.card_image_of_injOn (tag_inj (fun h => hn (mem_inside.mpr ⟨hm,h⟩)) hc)).trans hc⟩
    exact Finset.image_subset_iff.mpr fun _ hx => tag_mem (hs hx) c

theorem fold_bad (valid : E ⊆ S.powersetCard 2) {c : V → Fin 3} (hc : Good (inside E A) c) (bad : ¬ Col E) :
    ¬ Col (foldEdges E A c) := by
  rintro ⟨d,hd⟩
  apply bad
  refine ⟨d ∘ tag A c,fun e he x hx y hy eq => ?_⟩
  by_cases ha : e ⊆ A
  · have hxA := ha hx
    have hyA := ha hy
    simp [tag,hxA,hyA] at eq
    apply hc e (mem_inside.mpr ⟨he,ha⟩) hx hy
    by_contra hn
    have hne : (Sum.inr (c x) : V ⊕ Fin 3) ≠ Sum.inr (c y) := fun h => hn (Sum.inr.inj h)
    have hm : {Sum.inr (c x),Sum.inr (c y)} ∈ (core V).powersetCard 2 := by
      simp [Finset.mem_powersetCard,Finset.insert_subset_iff,hne]
    exact hne (hd _ (Finset.mem_union_left _ hm) (by simp) (by simp) eq)
  · have hm : e.image (tag A c) ∈ foldEdges E A c := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨he, fun h => ha (mem_inside.mp h).2⟩))
    have eq' := hd _ hm (Finset.mem_image_of_mem _ hx) (Finset.mem_image_of_mem _ hy) eq
    exact tag_inj ha (Finset.mem_powersetCard.mp (valid he)).2 hx hy eq'

def inner (T : Finset (V ⊕ Fin 3)) := T ∩ core V

def outer (T : Finset (V ⊕ Fin 3)) (D : Finset V) := D.filter fun x => Sum.inl x ∈ T

theorem decomp {T : Finset (V ⊕ Fin 3)} (h : T ⊆ ground S A) :
    T = (outer T (S \ A)).map Function.Embedding.inl ∪ inner T := by
  ext z
  cases z with
  | inl x =>
    have hx : Sum.inl x ∈ T → x ∈ S ∧ x ∉ A := by
      intro he
      simpa [ground] using h he
    simp [outer,inner]; tauto
  | inr i => simp [inner]

theorem card_decomp {T : Finset (V ⊕ Fin 3)} (h : T ⊆ ground S A) :
    T.card = (outer T (S \ A)).card + (inner T).card := by
  conv_lhs => rw [decomp h]
  rw [Finset.card_union_of_disjoint,Finset.card_map]
  apply Finset.disjoint_left.mpr
  intro z hz hi
  obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hz
  exact inl_core x (Finset.mem_inter.mp hi).2

def kept (E : Finset (Finset V)) (A : Finset V) (c : V → Fin 3) (T : Finset (V ⊕ Fin 3)) :=
  (E \ inside E A).filter fun e => e.image (tag A c) ⊆ T

theorem kept_sub {T : Finset (V ⊕ Fin 3)} {c : V → Fin 3} (valid : E ⊆ S.powersetCard 2) :
    kept E A c T ⊆ inside E (A ∪ outer T (S \ A)) \ inside E A := by
  intro e he
  obtain ⟨hm,hs⟩ := Finset.mem_filter.mp he
  obtain ⟨he,hn⟩ := Finset.mem_sdiff.mp hm
  refine Finset.mem_sdiff.mpr ⟨mem_inside.mpr ⟨he,?_⟩,hn⟩
  intro x hx
  by_cases h : x ∈ A
  · exact Finset.mem_union_left _ h
  · have := hs (Finset.mem_image_of_mem (tag A c) hx)
    have hxS := (Finset.mem_powersetCard.mp (valid he)).1 hx
    simp_all [outer,tag]

theorem card_fold {T : Finset (V ⊕ Fin 3)} {c : V → Fin 3} :
    (inside (foldEdges E A c) T).card ≤ (inner T).card.choose 2 + (kept E A c T).card := by
  have h : inside (foldEdges E A c) T ⊆
      (inner T).powersetCard 2 ∪ (kept E A c T).image (fun e => e.image (tag A c)) := by
    intro e he
    obtain ⟨hm,hs⟩ := mem_inside.mp he
    rcases Finset.mem_union.mp hm with hm|hm
    · obtain ⟨hc,h₂⟩ := Finset.mem_powersetCard.mp hm
      exact Finset.mem_union_left _ (Finset.mem_powersetCard.mpr ⟨Finset.subset_inter hs hc,h₂⟩)
    · obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hm
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hf,hs⟩))
  exact (Finset.card_le_card h).trans ((Finset.card_union_le ..).trans (by
    rw [Finset.card_powersetCard]
    exact Nat.add_le_add_left Finset.card_image_le _))

theorem inner_ne {T : Finset (V ⊕ Fin 3)} {c : V → Fin 3}
    (valid : E ⊆ S.powersetCard 2) (outCol : Col (inside E (S \ A)))
    (bad : ¬ Col (inside (foldEdges E A c) T)) : (inner T).Nonempty := by
  by_contra! hn
  obtain ⟨d,hd⟩ := outCol
  apply bad
  refine ⟨Sum.elim d id,fun e he => ?_⟩
  obtain ⟨he,hs⟩ := mem_inside.mp he
  rcases Finset.mem_union.mp he with h|h
  · obtain ⟨hsub,hc⟩ := Finset.mem_powersetCard.mp h
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < e.card by omega)
    have hm : x ∈ inner T := Finset.mem_inter.mpr ⟨hs hx,hsub hx⟩
    simp [hn] at hm
  · obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp h
    have hm := (Finset.mem_sdiff.mp hf).1
    have dis : ∀ x ∈ f, x ∉ A := by
      intro x hx ha
      have : Sum.inr (c x) ∈ T := by simpa [tag,ha] using hs (Finset.mem_image_of_mem (tag A c) hx)
      have hi : Sum.inr (c x) ∈ inner T := Finset.mem_inter.mpr ⟨this,inr_core _⟩
      simp [hn] at hi
    have hg := hd f (mem_inside.mpr ⟨hm,fun x hx => Finset.mem_sdiff.mpr
      ⟨(Finset.mem_powersetCard.mp (valid hm)).1 hx,dis x hx⟩⟩)
    intro x hx y hy eq
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
    simp only [tag,dis u hu,dis v hv,↓reduceIte,Sum.elim_inl] at eq ⊢
    rw [hg hu hv eq]

theorem outer_ne {T : Finset (V ⊕ Fin 3)} {c : V → Fin 3}
    (valid : E ⊆ S.powersetCard 2)
    (bad : ¬ Col (inside (foldEdges E A c) T)) : (outer T (S \ A)).Nonempty := by
  by_contra! hn
  apply bad
  refine ⟨Sum.elim c id,fun e he => ?_⟩
  obtain ⟨he,hs⟩ := mem_inside.mp he
  rcases Finset.mem_union.mp he with h|h
  · have sub := (Finset.mem_powersetCard.mp h).1
    intro x hx y hy eq
    cases x <;> cases y <;> first | exact (inl_core _ (sub hx)).elim | exact (inl_core _ (sub hy)).elim | exact congrArg Sum.inr eq
  · obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hm,nh⟩ := Finset.mem_sdiff.mp hf
    have ns : ¬ f ⊆ A := fun h => nh (mem_inside.mpr ⟨hm,h⟩)
    obtain ⟨x,hx,ha⟩ := Finset.not_subset.mp ns
    have : Sum.inl x ∈ T := by simpa [tag,ha] using hs (Finset.mem_image_of_mem (tag A c) hx)
    have hh : x ∈ outer T (S \ A) := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
      ⟨(Finset.mem_powersetCard.mp (valid hm)).1 hx,ha⟩,this⟩
    simp [hn] at hh

def Touch (E : Finset (Finset V)) (A : Finset V) (x : V) :=
  x ∈ A ∧ ∃ e ∈ E \ inside E A, x ∈ e

def Varies (E : Finset (Finset V)) (A : Finset V) (c : V → Fin 3) :=
  ∃ x y, Touch E A x ∧ Touch E A y ∧ c x ≠ c y

theorem shrink (ih : Smaller S.card) (valid : E ⊆ S.powersetCard 2)
    (hA : A ⊆ S) (h₄ : 4 ≤ A.card) {c : V → Fin 3} (hc : Good (inside E A) c)
    (bad : ¬ Col E) (ho : Col (inside E (S \ A))) :
    ∃ Y, A ⊂ Y ∧ Y ⊆ S ∧ potential E Y ≤ potential E A - 3 ∧
      (Y = S → Varies E A c → potential E Y ≤ potential E A - 4) := by
  have hground : (ground S A).card < S.card := by
    have := Finset.card_union_le ((S \ A).map (Function.Embedding.inl (β := Fin 3))) (core V)
    rw [Finset.card_map,card_core] at this
    have := Finset.card_sdiff_add_card_eq_card hA
    unfold ground
    omega
  obtain ⟨T,hT,htbad,htp⟩ := ih _ (ground S A) (foldEdges E A c) hground (fold_valid valid c)
    (fold_bad valid hc bad)
  let O := outer T (S \ A)
  let I := inner T
  let Y := A ∪ O
  have hoD : O ⊆ S \ A := Finset.filter_subset _ _
  have hd : Disjoint A O := Finset.disjoint_left.mpr fun _ ha h => (Finset.mem_sdiff.mp (hoD h)).2 ha
  have haY : A ⊆ Y := Finset.subset_union_left
  have hyS : Y ⊆ S := Finset.union_subset hA (hoD.trans Finset.sdiff_subset)
  have hY : Y.card = A.card + O.card := Finset.card_union_of_disjoint hd
  have htcard : T.card = O.card + I.card := card_decomp hT
  have hi₁ : 0 < I.card := Finset.card_pos.mpr (inner_ne valid ho htbad)
  have hi₃ : I.card ≤ 3 := by simpa [I,inner] using Finset.card_le_card (Finset.inter_subset_right (s₁ := T) (s₂ := core V))
  have hAO : A ⊂ Y := Finset.ssubset_iff_subset_ne.mpr ⟨haY,fun eq => by
    have := Finset.card_pos.mpr (outer_ne valid htbad)
    change 0 < O.card at this
    have := congrArg Finset.card eq
    omega⟩
  let K := kept E A c T
  let D := inside E Y \ inside E A
  have sub : K ⊆ D := kept_sub valid
  have hD : D.card + (inside E A).card = (inside E Y).card :=
    Finset.card_sdiff_add_card_eq_card (inside_mono haY)
  have cf := card_fold (T := T) (c := c) (E := E) (A := A)
  change _ ≤ I.card.choose 2 + K.card at cf
  have delta := Finset.card_le_card sub
  have p (d : ℤ) (hd : d ≤ 5 * (I.card : ℤ) - 3 * (I.card.choose 2) + 3 * ((D.card : ℤ) - K.card) - 2) :
      potential E Y ≤ potential E A - d := by
    unfold potential at htp ⊢
    omega
  refine ⟨Y,hAO,hyS,p 3 ?_,fun eq hv => p 4 ?_⟩
  · interval_cases k : I.card <;> norm_num <;> omega
  · have sharp : I.card = 1 → K.card < D.card := by
      intro h1
      apply Finset.card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun hKD => ?_⟩
      obtain ⟨x,y,hx,hy,hxy⟩ := hv
      have hit (z : V) (hz : Touch E A z) : Sum.inr (c z) ∈ I := by
        obtain ⟨ha,e,he,hm⟩ := hz
        have heD : e ∈ D := by simpa [D,eq,inside_full valid] using he
        have heK : e ∈ K := hKD.symm ▸ heD
        have hs := (Finset.mem_filter.mp heK).2
        have ht : Sum.inr (c z) ∈ T := by simpa [tag,ha] using hs (Finset.mem_image_of_mem (tag A c) hm)
        exact Finset.mem_inter.mpr ⟨ht,inr_core _⟩
      exact hxy (Sum.inr.inj (Finset.card_le_one.mp (by omega : I.card ≤ 1) _ (hit x hx) _ (hit y hy)))
    interval_cases k : I.card <;> norm_num <;> omega

def Critical (E : Finset (Finset V)) (S : Finset V) :=
  ∀ A ⊂ S, Col (inside E A)

theorem six (ih : Smaller S.card) (valid : E ⊆ S.powersetCard 2) (cr : Critical E S)
    (bad : ¬ Col E) (hp : 3 ≤ potential E S) :
    ∀ A ⊂ S, 2 ≤ A.card → 6 ≤ potential E A := by
  intro A hA h₂
  by_contra! hh
  have h₄ : 4 ≤ A.card := by
    by_contra! sm
    have := small_potential valid h₂ (by omega : A.card ≤ 3)
    omega
  obtain ⟨c,hc⟩ := cr A hA
  have hD : S \ A ⊂ S := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.sdiff_subset,fun h => ?_⟩
    have := Finset.card_sdiff_add_card_eq_card (Finset.Subset.trans (Finset.Subset.refl A) hA.le)
    rw [h] at this
    omega
  obtain ⟨Y,hY,hy,drop,_⟩ := shrink ih valid hA.le h₄ hc bad (cr _ hD)
  by_cases he : Y = S
  · rw [he] at drop
    omega
  · have hstrict := Finset.ssubset_iff_subset_ne.mpr ⟨hy,he⟩
    have more := Finset.card_lt_card hY
    have := six ih valid cr bad hp Y hstrict (by omega)
    omega
termination_by A _ _ => S.card - A.card
decreasing_by have := Finset.card_le_card hy; omega

theorem touch_pair (valid : E ⊆ S.powersetCard 2) (cr : Critical E S) (bad : ¬ Col E)
    (hA : A ⊂ S) (h₂ : 2 ≤ A.card) : ∃ x y, Touch E A x ∧ Touch E A y ∧ x ≠ y := by
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  by_contra! h
  obtain ⟨a,ha,unique⟩ : ∃ a ∈ A, ∀ x, Touch E A x → x = a := by
    by_cases he : ∃ x, Touch E A x
    · obtain ⟨x,hx⟩ := he
      exact ⟨x,hx.1,fun y hy => h y x hy hx⟩
    · exact ⟨a,ha,fun x hx => (he ⟨x,hx⟩).elim⟩
  let B := insert a (S \ A)
  have hB : B ⊂ S := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.insert_subset (hA.le ha) Finset.sdiff_subset,fun he => ?_⟩
    have := Finset.card_insert_le a (S \ A)
    have := Finset.card_sdiff_add_card_eq_card hA.le
    have eq := congrArg Finset.card he
    change (insert a (S \ A)).card = S.card at eq
    omega
  obtain ⟨c,hc⟩ := cr A hA
  obtain ⟨d,hd⟩ := cr B hB
  let f := Equiv.swap (c a) (d a)
  let col := fun x => if x ∈ A then f (c x) else d x
  apply bad
  refine ⟨col,fun e he => ?_⟩
  by_cases hs : e ⊆ A
  · intro x hx y hy hh
    apply hc e (mem_inside.mpr ⟨he,hs⟩) hx hy
    apply f.injective
    simpa [col,hs hx,hs hy] using hh
  · have hu (x) (hx : x ∈ e) (ha : x ∈ A) : x = a := unique x
        ⟨ha,e,Finset.mem_sdiff.mpr ⟨he,fun h => hs (mem_inside.mp h).2⟩,hx⟩
    have sub : e ⊆ B := by
      intro x hx
      by_cases hi : x ∈ A
      · exact Finset.mem_insert.mpr (Or.inl (hu x hx hi))
      · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨(Finset.mem_powersetCard.mp (valid he)).1 hx,hi⟩)
    have same (x) (hx : x ∈ e) : col x = d x := by
      by_cases hi : x ∈ A
      · rw [hu x hx hi]
        simp [col,ha,f]
      · simp [col,hi]
    intro x hx y hy hh
    exact hd e (mem_inside.mpr ⟨he,sub⟩) hx hy ((same x hx).symm.trans (hh.trans (same y hy)))

theorem good_pair {c : V → Fin 3} (hc : Good E c) {x y : V} (he : {x,y} ∈ E) (hne : x ≠ y) :
    c x ≠ c y := fun h => hne (hc _ he (by simp) (by simp) h)

theorem pair_good {c : V → Fin 3} (valid : E ⊆ S.powersetCard 2)
    (h : ∀ x y, x ≠ y → {x,y} ∈ E → c x ≠ c y) : Good E c := by
  intro e he
  obtain ⟨x,y,hxy,rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp (valid he)).2
  have hn := h x y hxy he
  intro a ha b hb eq
  simp only [Finset.coe_insert,Finset.coe_singleton,Set.mem_insert_iff,Set.mem_singleton_iff] at ha hb
  grind

theorem seven (ih : Smaller S.card) (valid : E ⊆ S.powersetCard 2) (cr : Critical E S)
    (bad : ¬ Col E) (hp : 3 ≤ potential E S) (hA : A ⊂ S) (h₄ : 4 ≤ A.card) :
    7 ≤ potential E A := by
  obtain ⟨x,y,hx,hy,hxy⟩ := touch_pair valid cr bad hA (by omega)
  let e : Finset V := {x,y}
  let Q := insert e (inside E A)
  have he : e ∈ A.powersetCard 2 := Finset.mem_powersetCard.mpr ⟨by simp [e,Finset.insert_subset_iff,hx.1,hy.1],by simp [e,hxy]⟩
  have hQ : Q ⊆ A.powersetCard 2 := Finset.insert_subset he (inside_valid valid)
  have hcol : Col Q := by
    by_contra hn
    obtain ⟨T,hT,htbad,htp⟩ := ih V A Q (Finset.card_lt_card hA) hQ hn
    have hTS : T ⊂ S := lt_of_le_of_lt hT hA
    have sub : e ⊆ T := by
      by_contra hs
      obtain ⟨c,hc⟩ := cr T hTS
      apply htbad
      refine ⟨c,fun f hf => hc f (mem_inside.mpr ⟨?_,(mem_inside.mp hf).2⟩)⟩
      rcases Finset.mem_insert.mp (mem_inside.mp hf).1 with rfl|hm
      · exact (hs (mem_inside.mp hf).2).elim
      · exact (mem_inside.mp hm).1
    have lb := six ih valid cr bad hp T hTS (by
      have := Finset.card_le_card sub
      simpa [(Finset.mem_powersetCard.mp he).2] using this)
    have hsub : inside Q T ⊆ insert e (inside E T) := by
      intro f hf
      obtain ⟨hm,hs⟩ := mem_inside.mp hf
      rcases Finset.mem_insert.mp hm with rfl|h
      · simp
      · exact Finset.mem_insert_of_mem (mem_inside.mpr ⟨(mem_inside.mp h).1,hs⟩)
    have := (Finset.card_le_card hsub).trans (Finset.card_insert_le ..)
    unfold potential at *
    omega
  obtain ⟨c,hc⟩ := hcol
  have hg : Good (inside E A) c := fun f hf => hc f (Finset.mem_insert_of_mem hf)
  have hv : Varies E A c := ⟨x,y,hx,hy,good_pair hc (Finset.mem_insert_self ..) hxy⟩
  have hD : S \ A ⊂ S := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset,fun h => ?_⟩
    have := Finset.card_sdiff_add_card_eq_card hA.le
    rw [h] at this
    omega
  obtain ⟨Y,hY,hy,drop,sharp⟩ := shrink ih valid hA.le h₄ hg bad (cr _ hD)
  by_cases he : Y = S
  · have := sharp he hv
    rw [he] at this
    omega
  · have := Finset.card_lt_card hY
    have := six ih valid cr bad hp Y (Finset.ssubset_iff_subset_ne.mpr ⟨hy,he⟩) (by omega)
    omega

def nbr (E : Finset (Finset V)) (S : Finset V) (v : V) := S.filter fun x => {v,x} ∈ E

theorem extend_color (valid : E ⊆ S.powersetCard 2) {v : V} {c : V → Fin 3}
    (hc : Good (inside E (S.erase v)) c) (miss : ∃ i, ∀ x ∈ nbr E S v, c x ≠ i) :
    ∃ d, Good E d ∧ ∀ x, x ≠ v → d x = c x := by
  obtain ⟨i,hi⟩ := miss
  refine ⟨Function.update c v i,pair_good valid ?_,fun _ h => Function.update_of_ne h ..⟩
  intro x y hn he
  have sub := (Finset.mem_powersetCard.mp (valid he)).1
  have hx : x ∈ S := sub (by simp)
  have hy : y ∈ S := sub (by simp)
  by_cases h : x = v
  · subst v
    simpa [Function.update_of_ne hn.symm] using (hi y (Finset.mem_filter.mpr ⟨hy,he⟩)).symm
  by_cases h' : y = v
  · subst v
    simpa [Function.update_of_ne hn] using hi x (Finset.mem_filter.mpr ⟨hx,by rwa [Finset.pair_comm]⟩)
  simp only [Function.update_of_ne h,Function.update_of_ne h']
  exact good_pair hc (mem_inside.mpr ⟨he,by simp [Finset.insert_subset_iff, hx,hy,h,h']⟩) hn

theorem missing {v : V} {c : V → Fin 3} (h : ((nbr E S v).image c).card ≤ 2) :
    ∃ i, ∀ x ∈ nbr E S v, c x ≠ i := by
  by_contra! hn
  have he := Finset.eq_univ_of_forall (s := (nbr E S v).image c) (fun i => by
    obtain ⟨x,hx,hi⟩ := hn i
    exact Finset.mem_image.mpr ⟨x,hx,hi⟩)
  simp [he] at h

theorem min_degree (valid : E ⊆ S.powersetCard 2) (cr : Critical E S)
    (bad : ¬ Col E) {v : V} (hv : v ∈ S) : 3 ≤ (nbr E S v).card := by
  by_contra! hn
  obtain ⟨c,hc⟩ := cr _ (Finset.erase_ssubset hv)
  obtain ⟨d,hd,_⟩ := extend_color valid hc (missing (Finset.card_image_le.trans (by omega)))
  exact bad ⟨d,hd⟩

theorem no_diamond (ih : Smaller S.card) (valid : E ⊆ S.powersetCard 2) (cr : Critical E S)
    (bad : ¬ Col E) (hp : 3 ≤ potential E S) {v x y z : V}
    (h₁ : v ≠ x) (h₂ : v ≠ y) (h₃ : v ≠ z) (h₄ : x ≠ y) (h₅ : x ≠ z) (h₆ : y ≠ z)
    (vx : {v,x} ∈ E) (vy : {v,y} ∈ E) (vz : {v,z} ∈ E) (xz : {x,z} ∈ E) (yz : {y,z} ∈ E) :
    False := by
  let A : Finset V := {v,x,y,z}
  have hv (a b : V) (h : {a,b} ∈ E) : a ∈ S ∧ b ∈ S := by
    have := (Finset.mem_powersetCard.mp (valid h)).1
    exact ⟨this (by simp),this (by simp)⟩
  have sub : A ⊆ S := by simp [A,Finset.insert_subset_iff,(hv _ _ vx).1,(hv _ _ vx).2,(hv _ _ vy).2,(hv _ _ vz).2]
  have ca : A.card = 4 := by simp [A,h₁,h₂,h₃,h₄,h₅,h₆]
  have neS : A ≠ S := by
    intro eq
    have deg : 3 ≤ (nbr E S x).card := min_degree valid cr bad (hv _ _ vx).2
    have hx : x ∉ nbr E S x := by
      intro hn
      have := (Finset.mem_powersetCard.mp (valid (Finset.mem_filter.mp hn).2)).2
      simp at this
    have xy : {x,y} ∈ E := by
      by_contra hn
      have sub' : nbr E S x ⊆ {v,z} := by
        intro t ht
        have hm := (Finset.mem_filter.mp ht).1
        rw [← eq] at hm
        simp only [A,Finset.mem_insert,Finset.mem_singleton] at hm ⊢
        rcases hm with rfl|rfl|rfl|rfl
        · exact Or.inl rfl
        · exact (hx ht).elim
        · exact (hn (Finset.mem_filter.mp ht).2).elim
        · exact Or.inr rfl
      have := Finset.card_le_card sub'
      simp [h₃] at this
      omega
    have allpairs : A.powersetCard 2 ⊆ E := by
      intro f hf
      obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hf
      obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hc
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff,A,Finset.mem_insert,Finset.mem_singleton] at hs
      rcases hs with ⟨h,h'⟩
      rcases h with rfl|rfl|rfl|rfl <;> rcases h' with rfl|rfl|rfl|rfl <;> first | contradiction | assumption | rwa [Finset.pair_comm]
    have := Finset.card_le_card allpairs
    rw [Finset.card_powersetCard,ca] at this
    have cc := eq ▸ ca
    unfold potential at hp
    rw [inside_full valid,cc] at hp
    change 6 ≤ E.card at this
    omega
  have low := six ih valid cr bad hp A (Finset.ssubset_iff_subset_ne.mpr ⟨sub,neS⟩) (by omega)
  let F : Finset (Finset V) := {{v,x},{v,y},{v,z},{x,z},{y,z}}
  have subF : F ⊆ inside E A := by
    simp [F,Finset.insert_subset_iff,A,vx,vy,vz,xz,yz]
  have cF : F.card = 5 := by
    have pe {a b i j : V} (h : ({a,b} : Finset V) = {i,j}) : (a = i ∨ a = j) ∧ (b = i ∨ b = j) := by
      have ha : a ∈ ({i,j} : Finset V) := h ▸ (by simp : a ∈ ({a,b} : Finset V))
      have hb : b ∈ ({i,j} : Finset V) := h ▸ (by simp : b ∈ ({a,b} : Finset V))
      simpa using And.intro ha hb
    unfold F
    repeat rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert,Finset.mem_singleton]; grind)]
    rfl
  have := Finset.card_le_card subF
  unfold potential at low
  omega

theorem four_of_bad (valid : E ⊆ S.powersetCard 2) (bad : ¬ Col E) : 4 ≤ S.card := by
  by_contra! hn
  let c (v : V) : Fin 3 := if h : v ∈ S then Fin.castLE (by omega : S.card ≤ 3) (S.equivFin ⟨v,h⟩) else 0
  apply bad
  refine ⟨c,fun e he x hx y hy hh => ?_⟩
  have hs := (Finset.mem_powersetCard.mp (valid he)).1
  have hx' := hs hx
  have hy' := hs hy
  simpa [c,hx',hy'] using hh

theorem merge_color (valid : E ⊆ S.powersetCard 2) (bad : ¬ Col E) {v u x y : V}
    (hux : u ≠ x) (huy : u ≠ y)
    (nv : nbr E S v = {u,x,y}) (deg : (nbr E S u).card = 3) (hs : v ∈ S)
    (hvuE : {v,u} ∈ E)
    {d : V → Fin 3} (gd : Good (inside E ((S.erase v).erase u)) d) (eq : d x = d y) : False := by
  let Q := inside E (S.erase v)
  have hQ : Q ⊆ (S.erase v).powersetCard 2 := inside_valid valid
  have gdu : Good (inside Q ((S.erase v).erase u)) d := by rwa [inside_twice (Finset.erase_subset ..)]
  have small : (nbr Q (S.erase v) u).card ≤ 2 := by
    have sub : nbr Q (S.erase v) u ⊆ (nbr E S u).erase v := by
      intro a ha
      obtain ⟨hm,he⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hm).1,Finset.mem_filter.mpr
        ⟨(Finset.mem_erase.mp hm).2,(mem_inside.mp he).1⟩⟩
    have mem : v ∈ nbr E S u := Finset.mem_filter.mpr ⟨hs,by rwa [Finset.pair_comm]⟩
    have h := Finset.card_le_card sub
    rw [Finset.card_erase_of_mem mem,deg] at h
    exact h
  obtain ⟨d',gd',hd⟩ := extend_color hQ gdu (missing (Finset.card_image_le.trans small))
  have eq' : d' y = d' x := by rw [hd y huy.symm,hd x hux.symm,eq]
  have hcard : ((nbr E S v).image d').card ≤ 2 := by
    rw [nv]
    simpa [eq'] using (Finset.card_le_two (a := d' u) (b := d' x))
  obtain ⟨d'',gd'',_⟩ := extend_color valid gd' (missing hcard)
  exact bad ⟨d'',gd''⟩

theorem neighbors_join (ih : Smaller S.card) (valid : E ⊆ S.powersetCard 2) (cr : Critical E S)
    (bad : ¬ Col E) (hp : 3 ≤ potential E S) {v u x y : V}
    (hv : v ∈ S) (hu : u ∈ S) (hx : x ∈ S) (hy : y ∈ S)
    (hvu : v ≠ u) (hvx : v ≠ x) (hvy : v ≠ y) (hux : u ≠ x) (huy : u ≠ y) (hxy : x ≠ y)
    (nv : nbr E S v = {u,x,y}) (deg : (nbr E S u).card = 3) : {x,y} ∈ E := by
  by_contra hne
  let H := (S.erase v).erase u
  let B := H.erase y
  let g := Function.update id y x
  let Q := (inside E H).image (fun e => e.image g)
  have hxB : x ∈ B := by simp [B,H,hxy,hux.symm,hvx.symm,hx]
  have gmap (z) (hz : z ∈ H) : g z ∈ B := by
    by_cases h : z = y
    · simpa [g,h] using hxB
    · simp [g,B,h,hz]
  have ginj (e : Finset V) (he : e ∈ E) : Set.InjOn g (e : Set V) := by
    obtain ⟨a,b,hn,rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp (valid he)).2
    have hab : g a ≠ g b := by
      by_cases ha : a = y <;> by_cases hb : b = y <;> simp_all [g,Function.update_of_ne] <;> grind [Finset.pair_comm]
    intro i hi j hj eq
    simp only [Finset.coe_insert,Finset.coe_singleton,Set.mem_insert_iff,Set.mem_singleton_iff] at hi hj
    grind
  have valQ : Q ⊆ B.powersetCard 2 := by
    intro f hf
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨he,hs⟩ := mem_inside.mp he
    exact Finset.mem_powersetCard.mpr ⟨Finset.image_subset_iff.mpr (fun z hz => gmap z (hs hz)),
      (Finset.card_image_of_injOn (ginj e he)).trans (Finset.mem_powersetCard.mp (valid he)).2⟩
  have nmem (z : V) (hz : z ∈ ({u,x,y} : Finset V)) : {v,z} ∈ E :=
    (Finset.mem_filter.mp (nv ▸ hz : z ∈ nbr E S v)).2
  have badQ : ¬ Col Q := by
    rintro ⟨c,hc⟩
    let d := c ∘ g
    have gd : Good (inside E H) d := by
      intro e he i hi j hj eq
      exact ginj e (mem_inside.mp he).1 hi hj (hc _ (Finset.mem_image_of_mem _ he)
        (Finset.mem_image_of_mem _ hi) (Finset.mem_image_of_mem _ hj) eq)
    exact merge_color valid bad hux huy nv deg hv (nmem u (by simp)) gd
      (by simp [d,g,Function.update_of_ne hxy])
  have hBS : B ⊆ S.erase v := (Finset.erase_subset ..).trans (Finset.erase_subset ..)
  have ltB : B.card < S.card := (Finset.card_le_card hBS).trans_lt (Finset.card_erase_lt_of_mem hv)
  obtain ⟨T,hT,htbad,htp⟩ := ih V B Q ltB valQ badQ
  have h₄ := four_of_bad (inside_valid (A := T) valQ) htbad
  have huT : u ∉ T := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hT h)).2).1 rfl
  have hvT : v ∉ T := fun h => (Finset.mem_erase.mp (hBS (hT h))).1 rfl
  have hyT : y ∉ T := fun h => (Finset.mem_erase.mp (hT h)).1 rfl
  let Z := if x ∈ T then insert y T else T
  have subZ : T ⊆ Z := by unfold Z; split <;> simp
  have hvZ : v ∉ Z := by unfold Z; split <;> simp_all
  have huZ : u ∉ Z := by unfold Z; split <;> simp_all
  have zs : Z ⊆ S := by unfold Z; split <;> simp [Finset.insert_subset_iff,hy,hT.trans (hBS.trans (Finset.erase_subset ..))]
  have zcard : Z.card ≤ T.card + 1 := by unfold Z; split <;> simp [hyT]
  have cz : (inside Q T).card ≤ (inside E Z).card := by
    refine le_trans (Finset.card_le_card (t := (inside E Z).image (fun e => e.image g)) ?_) Finset.card_image_le
    intro f hf
    obtain ⟨hm,hs⟩ := mem_inside.mp hf
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hm
    refine Finset.mem_image_of_mem _ (mem_inside.mpr ⟨(mem_inside.mp he).1,?_⟩)
    intro z hz
    have hh := hs (Finset.mem_image_of_mem g hz)
    by_cases ha : z = y
    · subst z
      simp [g] at hh
      simp [Z,hh]
    · apply subZ
      simpa [g,Function.update_of_ne ha] using hh
  by_cases ht : x ∈ T
  · have hY : insert v Z ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.insert_subset hv zs,by
      intro hh
      have hm : u ∈ insert v Z := hh.symm ▸ hu
      simp [hvu.symm,huZ] at hm⟩
    have hcard := Finset.card_insert_le v Z
    have lower := seven ih valid cr bad hp hY (le_trans h₄ (Finset.card_le_card (subZ.trans (Finset.subset_insert ..))))
    have hxZ := subZ ht
    have hyZ : y ∈ Z := by simp [Z,ht]
    have ins (z : V) (hz : z ∈ Z) (ed : {v,z} ∈ E) :
        {v,z} ∈ inside E (insert v Z) \ inside E Z := by
      simp [Finset.insert_subset_iff,hvZ,hz,ed]
    have hsub : ({ {v,x},{v,y} } : Finset (Finset V)) ⊆ inside E (insert v Z) \ inside E Z :=
      Finset.insert_subset (ins _ hxZ (nmem _ (by simp))) (Finset.singleton_subset_iff.mpr (ins _ hyZ (nmem _ (by simp))))
    have hpair : ({v,x} : Finset V) ≠ {v,y} := by
      intro h
      have z := h ▸ (by simp : x ∈ ({v,x} : Finset V))
      simp [hvx.symm,hxy] at z
    have ci := Finset.card_le_card hsub
    simp [hpair] at ci
    have := Finset.card_sdiff_add_card_eq_card (inside_mono (E := E) (Finset.subset_insert v Z))
    unfold potential at htp lower
    omega
  · have he : Z = T := by simp [Z,ht]
    have proper : T ⊂ S := lt_of_le_of_lt (hT.trans hBS) (Finset.erase_ssubset hv)
    have low := seven ih valid cr bad hp proper h₄
    rw [he] at cz
    unfold potential at htp low
    omega

theorem few_low (ih : Smaller S.card) (valid : E ⊆ S.powersetCard 2) (cr : Critical E S)
    (bad : ¬ Col E) (hp : 3 ≤ potential E S) {v : V} (hv : v ∈ S)
    (hn : (nbr E S v).card = 3) :
    ((nbr E S v).filter fun x => (nbr E S x).card = 3).card ≤ 1 := by
  by_contra! hh
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp hh
  obtain ⟨ha,da⟩ := Finset.mem_filter.mp ha
  obtain ⟨hb,db⟩ := Finset.mem_filter.mp hb
  let N := nbr E S v
  have hn' : ((N.erase a).erase b).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm,hb⟩),Finset.card_erase_of_mem ha,hn]
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp hn'
  have hz' : z ∈ (N.erase a).erase b := by simp [hz]
  obtain ⟨hzb,hz'⟩ := Finset.mem_erase.mp hz'
  obtain ⟨hza,hzN⟩ := Finset.mem_erase.mp hz'
  obtain ⟨as,va⟩ := Finset.mem_filter.mp ha
  obtain ⟨bs,vb⟩ := Finset.mem_filter.mp hb
  obtain ⟨zs,vz⟩ := Finset.mem_filter.mp hzN
  have neq (x : V) (h : {v,x} ∈ E) : v ≠ x := by
    rintro rfl
    have := (Finset.mem_powersetCard.mp (valid h)).2
    simp at this
  have na : N = {a,b,z} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset ha (Finset.insert_subset hb (Finset.singleton_subset_iff.mpr hzN))
    · simp [N,hn,hab,hza.symm,hzb.symm]
  have nb : N = {b,a,z} := by rw [na,Finset.insert_comm]
  have bz := neighbors_join ih valid cr bad hp hv as bs zs (neq _ va) (neq _ vb) (neq _ vz)
    hab hza.symm hzb.symm na da
  have az := neighbors_join ih valid cr bad hp hv bs as zs (neq _ vb) (neq _ va) (neq _ vz)
    hab.symm hzb.symm hza.symm nb db
  exact no_diamond ih valid cr bad hp (neq _ va) (neq _ vb) (neq _ vz) hab hza.symm hzb.symm va vb vz az bz

omit [DecidableEq V] [DecidableEq W] in
theorem switch_sum (S : Finset V) (B : Finset W) (p : V → W → Prop) [DecidableRel p] :
    (∑ x ∈ S, (B.filter (p x)).card) = ∑ y ∈ B, (S.filter fun x => p x y).card := by
  simp_rw [Finset.card_eq_sum_ones,Finset.sum_filter]
  rw [Finset.sum_comm]

theorem handshake (valid : E ⊆ S.powersetCard 2) :
    (∑ x ∈ S, (nbr E S x).card) = 2 * E.card := by
  have inc (x : V) : (nbr E S x).card = (E.filter (x ∈ ·)).card := by
    apply Finset.card_bij (fun y _ => {x,y})
    · intro y hy
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).2,by simp⟩
    · intro y _ z _ he
      have hy : y ∈ ({x,z} : Finset V) := he ▸ (by simp : y ∈ ({x,y} : Finset V))
      have hz : z ∈ ({x,y} : Finset V) := he.symm ▸ (by simp : z ∈ ({x,z} : Finset V))
      simp only [Finset.mem_insert,Finset.mem_singleton] at hy hz
      grind
    · intro f hf
      obtain ⟨hm,hs⟩ := Finset.mem_filter.mp hf
      obtain ⟨sub,hc⟩ := Finset.mem_powersetCard.mp (valid hm)
      obtain ⟨a,b,_,rfl⟩ := Finset.card_eq_two.mp hc
      rcases Finset.mem_insert.mp hs with rfl|h
      · exact ⟨b,Finset.mem_filter.mpr ⟨sub (by simp),hm⟩,rfl⟩
      · obtain rfl := Finset.mem_singleton.mp h
        exact ⟨a,Finset.mem_filter.mpr ⟨sub (by simp),by rwa [Finset.pair_comm]⟩,Finset.pair_comm ..⟩
  simp_rw [inc]
  rw [switch_sum S E (· ∈ ·)]
  have eq (e) (he : e ∈ E) : (S.filter (· ∈ e)).card = 2 := by
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp (valid he)
    rwa [Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr hs]
  rw [Finset.sum_congr rfl eq]
  simp [Nat.mul_comm]

theorem density (ih : Smaller S.card) (valid : E ⊆ S.powersetCard 2) (cr : Critical E S)
    (bad : ¬ Col E) : potential E S ≤ 2 := by
  by_contra! hp
  have high := fun {v} hv hn => few_low ih valid cr bad (by omega) (v := v) hv hn
  let L := S.filter fun x => (nbr E S x).card = 3
  let H := S \ L
  have subL : L ⊆ S := Finset.filter_subset .. 
  have subH : H ⊆ S := Finset.sdiff_subset
  have part : H.card + L.card = S.card := Finset.card_sdiff_add_card_eq_card subL
  let f := fun x => (nbr E S x).card
  have low (x) (h : x ∈ L) : f x = 3 := (Finset.mem_filter.mp h).2
  have large (x) (h : x ∈ H) : 4 ≤ f x := by
    obtain ⟨hs,hl⟩ := Finset.mem_sdiff.mp h
    have := min_degree valid cr bad hs
    have ne : (nbr E S x).card ≠ 3 := fun eq => hl (Finset.mem_filter.mpr ⟨hs,eq⟩)
    dsimp [f]; omega
  have two (x) (h : x ∈ L) : 2 ≤ (H.filter fun y => {x,y} ∈ E).card := by
    let N := nbr E S x
    have hs := subL h
    have hd := low x h
    have small := high hs hd
    have eq : H.filter (fun y => {x,y} ∈ E) = N \ (N.filter fun y => (nbr E S y).card = 3) := by
      ext y
      simp only [H,L,N,nbr,Finset.mem_filter,Finset.mem_sdiff]
      change ((y ∈ S ∧ ¬ y ∈ L) ∧ {x,y} ∈ E) ↔
        (y ∈ S ∧ {x,y} ∈ E) ∧ ¬ ((y ∈ S ∧ {x,y} ∈ E) ∧ (nbr E S y).card = 3)
      have hl : y ∈ L ↔ y ∈ S ∧ (nbr E S y).card = 3 := Finset.mem_filter
      tauto
    rw [eq]
    have tot := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun y => (nbr E S y).card = 3) N)
    change N.card = 3 at hd
    change (N.filter _).card ≤ 1 at small
    omega
  have halves : (∑ x ∈ H, f x) + ∑ x ∈ L, f x = 2 * E.card := by
    rw [← handshake valid]
    exact Finset.sum_sdiff subL
  have sumL : (∑ x ∈ L, f x) = 3 * L.card := by rw [Finset.sum_congr rfl low]; simp [Nat.mul_comm]
  have fourH : 4 * H.card ≤ ∑ x ∈ H, f x := by simpa [Nat.mul_comm] using Finset.sum_le_sum large
  have twice : 2 * L.card ≤ ∑ x ∈ H, f x := by
    have h₂ := Finset.sum_le_sum two
    rw [switch_sum L H (fun x y => {x,y} ∈ E)] at h₂
    apply le_trans (by simpa [Nat.mul_comm] using h₂)
    apply Finset.sum_le_sum
    intro y _
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hl,he⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨subL hl,by rwa [Finset.pair_comm]⟩
  unfold potential at hp
  rw [inside_full valid] at hp
  omega

theorem critical_bound (V : Type) [DecidableEq V] (S : Finset V) (E : Finset (Finset V)) (valid : E ⊆ S.powersetCard 2)
    (bad : ¬ Col E) : ∃ T ⊆ S, ¬ Col (inside E T) ∧ potential E T ≤ 2 := by
  have ih : Smaller S.card := fun W _ B Q _ hv hb => critical_bound W B Q hv hb
  by_cases h : Critical E S
  · exact ⟨S,Finset.Subset.refl _,by simpa [inside_full valid] using bad,density ih valid h bad⟩
  · unfold Critical at h
    push Not at h
    obtain ⟨A,hA,ha⟩ := h
    obtain ⟨T,hT,ht,hp⟩ := ih V A (inside E A) (Finset.card_lt_card hA) (inside_valid valid) ha
    rw [inside_twice hT] at ht
    unfold potential at hp ⊢
    rw [inside_twice hT] at hp
    exact ⟨T,hT.trans hA.le,ht,hp⟩
termination_by S.card

end PEqualNP.Outside.L_lib_25550

theorem PEqualNP.Outside.L_lib_25550 : ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
  (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
  (¬ ∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v) →
  (∀ w : Fin n, ∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → u ≠ w → v ≠ w → c u ≠ c v) →
  (∀ a b : Fin n, adj a b = true → ∃ c : Fin n → Fin 3,
     ∀ u v, adj u v = true → ¬ (u = a ∧ v = b) → ¬ (u = b ∧ v = a) → c u ≠ c v) →
  5 * n ≤ 3 * (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ adj p.1 p.2 = true)).card + 2 := by
  classical
  intro n adj sym ir noncol del _
  let S : Finset (Fin n) := Finset.univ
  let P := Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ adj p.1 p.2 = true)
  let pair := fun p : Fin n × Fin n => ({p.1,p.2} : Finset (Fin n))
  let E := P.image pair
  have valid : E ⊆ S.powersetCard 2 := by
    intro e he
    obtain ⟨⟨x,y⟩,hm,rfl⟩ := Finset.mem_image.mp he
    have hn : x ≠ y := ne_of_lt (Finset.mem_filter.mp hm).2.1
    simp [S,pair,Finset.mem_powersetCard,hn]
  have bad : ¬ L_lib_25550.Col E := by
    rintro ⟨c,hc⟩
    apply noncol
    refine ⟨c,fun x y he => ?_⟩
    have hn : x ≠ y := fun h => by subst y; simp [ir] at he
    have edge (a b : Fin n) (hlt : a < b) (hed : adj a b = true) : ({a,b} : Finset _) ∈ E :=
      Finset.mem_image.mpr ⟨(a,b),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlt,hed⟩,rfl⟩
    rcases lt_or_gt_of_ne hn with h|h
    · exact L_lib_25550.good_pair hc (edge x y h he) hn
    · exact (L_lib_25550.good_pair hc (edge y x h ((sym y x).trans he)) hn.symm).symm
  have cr : L_lib_25550.Critical E S := by
    intro A hs
    obtain ⟨w,_,hw⟩ := Finset.exists_of_ssubset hs
    obtain ⟨c,hc⟩ := del w
    refine ⟨c,fun e he => ?_⟩
    obtain ⟨hm,hA⟩ := L_lib_25550.mem_inside.mp he
    obtain ⟨⟨x,y⟩,hp,rfl⟩ := Finset.mem_image.mp hm
    have hx : x ∈ A := hA (by simp [pair])
    have hy : y ∈ A := hA (by simp [pair])
    have hn := hc x y (Finset.mem_filter.mp hp).2.2 (fun h => hw (h ▸ hx)) (fun h => hw (h ▸ hy))
    intro i hi j hj heq
    simp only [pair,Finset.coe_insert,Finset.coe_singleton,Set.mem_insert_iff,Set.mem_singleton_iff] at hi hj
    grind
  have ih : L_lib_25550.Smaller S.card := fun V _ B Q _ hv hb => L_lib_25550.critical_bound V B Q hv hb
  have bound := L_lib_25550.density ih valid cr bad
  unfold L_lib_25550.potential at bound
  rw [L_lib_25550.inside_full valid] at bound
  have sz : S.card = n := by simp [S]
  have edges : E.card ≤ P.card := Finset.card_image_le
  change 5 * n ≤ 3 * P.card + 2
  omega
