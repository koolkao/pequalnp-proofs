import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3033_aux

variable {V : Type} [Fintype V] [DecidableEq V]
variable (E : V → V → Prop)

def edge (A S : Finset V) (e : V × V) : Prop :=
  e.1 ∈ A ∧ e.1 ∈ S ∧ e.2 ∈ A ∧ e.2 ∉ S ∧ E e.1 e.2

def good (A S : Finset V) (M : Finset (V × V)) : Prop :=
  (∀ e ∈ M, edge E A S e) ∧ ∀ e ∈ M, ∀ f ∈ M, e.1 = f.1 ∨ e.2 = f.2 → e = f

def View (V : Type) : Bool → Type
  | false => Finset (V × V)
  | true => Finset V × Finset V

def view : (b : Bool) → Finset (V × V) → View V b
  | false, M => M
  | true, M => (M.image Prod.fst, M.image Prod.snd)

noncomputable def matchings (A S : Finset V) : Finset (Finset (V × V)) :=
  @Finset.filter _ (good E A S) (fun _ => Classical.propDecidable _) Finset.univ

noncomputable def views (b : Bool) (A S : Finset V) : Finset (View V b) :=
  @Finset.image _ _ (Classical.decEq _) (view b) (matchings E A S)

theorem mem_views {b : Bool} {A S : Finset V} {v : View V b} :
    v ∈ views E b A S ↔ ∃ M, good E A S M ∧ view b M = v := by
  classical
  simp [views, matchings]

omit [Fintype V] in
theorem good_union {A B H S : Finset V} (ha : A ⊆ H) (hb : B ⊆ H) (hd : Disjoint A B)
    {M N : Finset (V × V)} (hm : good E A S M) (hn : good E B S N) :
    good E H S (M ∪ N) := by
  obtain ⟨hm, hm'⟩ := hm
  obtain ⟨hn, hn'⟩ := hn
  have hd' := Finset.disjoint_left.mp hd
  constructor
  · intro e he
    rcases Finset.mem_union.mp he with h | h
    · obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hm e h
      exact ⟨ha h₁,h₂,ha h₃,h₄,h₅⟩
    · obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hn e h
      exact ⟨hb h₁,h₂,hb h₃,h₄,h₅⟩
  · intro e he f hf h
    rcases Finset.mem_union.mp he with he | he <;> rcases Finset.mem_union.mp hf with hf | hf
    · exact hm' e he f hf h
    · have := hm e he
      have := hn f hf
      grind [edge]
    · have := hn e he
      have := hm f hf
      grind [edge]
    · exact hn' e he f hf h

theorem filter_union_part {W : Type} [DecidableEq W] {P : W → Prop} [DecidablePred P]
    {M N : Finset W} (hm : ∀ e ∈ M, P e) (hn : ∀ e ∈ N, ¬ P e) :
    (M ∪ N).filter P = M := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_union]
  grind

omit [Fintype V] in
theorem recover {A B S : Finset V} (hd : Disjoint A B) (b : Bool)
    {M N M' N' : Finset (V × V)}
    (hm : good E A S M) (hn : good E B S N) (hm' : good E A S M') (hn' : good E B S N')
    (h : view b (M ∪ N) = view b (M' ∪ N')) : view b M = view b M' := by
  have hdis := Finset.disjoint_left.mp hd
  have one {M N : Finset (V × V)} (hm : good E A S M) (hn : good E B S N) :
      (M ∪ N).filter (fun e => e.1 ∈ A) = M :=
    filter_union_part (fun e he => (hm.1 e he).1)
      (fun e he ha => hdis ha (hn.1 e he).1)
  have two (f : V × V → V) {M N : Finset (V × V)}
      (h₁ : ∀ e ∈ M, f e ∈ A) (h₂ : ∀ e ∈ N, f e ∈ B) :
      ((M ∪ N).image f).filter (· ∈ A) = M.image f := by
    rw [Finset.image_union]
    apply filter_union_part
    · simpa only [Finset.forall_mem_image] using h₁
    · simpa only [Finset.forall_mem_image] using (fun e he ha => hdis ha (h₂ e he))
  cases b with
  | false => exact (one hm hn).symm.trans ((congrArg (Finset.filter (fun e => e.1 ∈ A)) h).trans (one hm' hn'))
  | true =>
    apply Prod.ext
    · exact (two Prod.fst (fun e he => (hm.1 e he).1) (fun e he => (hn.1 e he).1)).symm.trans
        ((congrArg (fun u : Finset V × Finset V => u.1.filter (· ∈ A)) h).trans
        (two Prod.fst (fun e he => (hm'.1 e he).1) (fun e he => (hn'.1 e he).1)))
    · exact (two Prod.snd (fun e he => (hm.1 e he).2.2.1) (fun e he => (hn.1 e he).2.2.1)).symm.trans
        ((congrArg (fun u : Finset V × Finset V => u.2.filter (· ∈ A)) h).trans
        (two Prod.snd (fun e he => (hm'.1 e he).2.2.1) (fun e he => (hn'.1 e he).2.2.1)))

theorem product_bound {A B H S : Finset V} (ha : A ⊆ H) (hb : B ⊆ H) (hd : Disjoint A B)
    (b : Bool) : (views E b A S).card * (views E b B S).card ≤ (views E b H S).card := by
  classical
  let rep (A : Finset V) (v : View V b) :=
    if h : v ∈ views E b A S then ((mem_views E).mp h).choose else ∅
  have spec {A : Finset V} {v : View V b} (h : v ∈ views E b A S) :
      good E A S (rep A v) ∧ view b (rep A v) = v := by
    simpa only [rep, dite_eq_left h] using ((mem_views E).mp h).choose_spec
  let f := fun u : View V b × View V b => view b (rep A u.1 ∪ rep B u.2)
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn f
  · intro u hu
    obtain ⟨hl,hr⟩ := Finset.mem_product.mp hu
    exact (mem_views E).mpr ⟨_,good_union E ha hb hd (spec hl).1 (spec hr).1,rfl⟩
  · intro u hu v hv he
    obtain ⟨ul,ur⟩ := Finset.mem_product.mp hu
    obtain ⟨vl,vr⟩ := Finset.mem_product.mp hv
    apply Prod.ext
    · exact (spec ul).2.symm.trans ((recover E hd b (spec ul).1 (spec ur).1
        (spec vl).1 (spec vr).1 he).trans (spec vl).2)
    · have he' : view b (rep B u.2 ∪ rep A u.1) = view b (rep B v.2 ∪ rep A v.1) := by
        simpa only [Finset.union_comm, f] using he
      exact (spec ur).2.symm.trans ((recover E hd.symm b (spec ur).1 (spec ul).1
        (spec vr).1 (spec vl).1 he').trans (spec vr).2)

omit [Fintype V] in
theorem single_inj (b : Bool) : Function.Injective (fun e : V × V => view b {e}) := by
  intro e f h
  cases b with
  | false =>
    change ({e} : Finset _) = {f} at h
    simpa using h
  | true =>
    apply Prod.ext
    · simpa [view] using congrArg Prod.fst h
    · simpa [view] using congrArg Prod.snd h

theorem single_bound (b : Bool) {A S : Finset V} (T : Finset (V × V))
    (ht : ∀ e ∈ T, edge E A S e) : T.card + 1 ≤ (views E b A S).card := by
  classical
  let F := T.image (fun e => view b {e})
  have h : view b (∅ : Finset (V × V)) ∉ F := by
    intro he
    obtain ⟨e, _, he⟩ := Finset.mem_image.mp he
    cases b with
    | false => exact Finset.singleton_ne_empty _ he
    | true =>
      have hf := congrArg Prod.fst he
      simp [view] at hf
  have hsub : insert (view b (∅ : Finset (V × V))) F ⊆ views E b A S := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hf
    · exact (mem_views E).mpr ⟨∅, by simp [good], rfl⟩
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hf
    exact (mem_views E).mpr ⟨{e}, by simpa [good] using ht e he, rfl⟩
  simpa only [Finset.card_insert_of_notMem h, F, Finset.card_image_of_injective T (single_inj b)]
    using Finset.card_le_card hsub

theorem crossing {W : Type} {R : W → W → Prop} {x y : W}
    (p : Relation.ReflTransGen R x y) (P : W → Prop) (hx : P x) (hy : ¬ P y) :
    ∃ u v, P u ∧ ¬ P v ∧ R u v := by
  classical
  induction p with
  | refl => exact (hy hx).elim
  | @tail u v _ he ih =>
    by_cases hu : P u
    · exact ⟨u,v,hu,hy,he⟩
    · exact ih hu

noncomputable def pref {n : ℕ} (pos : Equiv.Perm (Fin n)) (t : ℕ) : Finset (Fin n) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (Finset.univ.filter (fun i : Fin n => i.val < t)).image (fun i => pos i)

theorem pref_mono {n : ℕ} (pos : Equiv.Perm (Fin n)) : Monotone (pref pos) := by
  let : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro t u h
  apply Finset.image_subset_image
  intro x hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hx).2 h⟩

theorem three_order (t : Fin 3 → ℕ) : ∃ i j l : Fin 3,
    i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ t i ≤ t j ∧ t j ≤ t l := by
  rcases le_total (t 0) (t 1) with h | h
  · rcases le_total (t 1) (t 2) with g | g
    · exact ⟨0,1,2,by decide,by decide,by decide,h,g⟩
    rcases le_total (t 0) (t 2) with k | k
    · exact ⟨0,2,1,by decide,by decide,by decide,k,g⟩
    · exact ⟨2,0,1,by decide,by decide,by decide,k,h⟩
  · rcases le_total (t 0) (t 2) with g | g
    · exact ⟨1,0,2,by decide,by decide,by decide,h,g⟩
    rcases le_total (t 1) (t 2) with k | k
    · exact ⟨1,2,0,by decide,by decide,by decide,k,g⟩
    · exact ⟨2,1,0,by decide,by decide,by decide,k,h⟩

omit [Fintype V] in
theorem two_card {A B H : Finset V} {d : ℕ} (hd : Disjoint A B)
    (ha : A ⊆ H) (hb : B ⊆ H) (hl : d ≤ A.card) (hr : d ≤ B.card) : 2*d ≤ H.card := by
  have h := Finset.card_le_card (Finset.union_subset ha hb)
  rw [Finset.card_union_of_disjoint hd] at h
  omega

theorem count_eq (b : Bool) (A S : Finset V) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    let ms := (Finset.univ : Finset (Finset (V × V))).filter (fun M =>
      (∀ e ∈ M, e.1 ∈ A ∧ e.1 ∈ S ∧ e.2 ∈ A ∧ e.2 ∉ S ∧ E e.1 e.2) ∧
      ∀ e ∈ M, ∀ f ∈ M, e.1=f.1 ∨ e.2=f.2 → e=f)
    (if b then (ms.image (fun M => (M.image Prod.fst, M.image Prod.snd))).card else ms.card) =
      (views E b A S).card := by
  intro ms
  have he : ms = matchings E A S := by
    ext M
    simp only [ms, matchings, Finset.mem_filter, Finset.mem_univ, true_and, good, edge]
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    rw [he]
    exact (@Finset.card_image_of_injective _ _ (view (V := V) false) (Classical.decEq _)
      (matchings E A S) (fun _ _ h => h)).symm
  | true =>
    simp only [ite_true]
    rw [he]
    unfold views
    congr!
    subst_vars
    unfold view
    congr!

set_option maxHeartbeats 1000000 in
theorem recorded_statement :
letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ n : Nat, let V := Fin n
  ∀ (E : V → V → Prop), (∀ i j, E i j ↔ E j i) →
    ∀ (H : Finset V) (U : Fin 3 → Finset V),
    (∀ i, U i ⊆ H) → (∀ i j, i ≠ j → Disjoint (U i) (U j)) →
    (∀ i j l : Fin 3, i ≠ j → i ≠ l → j ≠ l →
      ∀ x ∈ U i, ∀ y ∈ U j, Relation.ReflTransGen
        (fun a b : V => a ∈ H ∧ b ∈ H ∧ a ∉ U l ∧ b ∉ U l ∧ E a b) x y) →
    ∀ endpointOnly : Bool,
      let count := fun (A S : Finset V) =>
        let ms := (Finset.univ : Finset (Finset (V × V))).filter (fun M =>
          (∀ e ∈ M, e.1 ∈ A ∧ e.1 ∈ S ∧ e.2 ∈ A ∧ e.2 ∉ S ∧ E e.1 e.2) ∧
          ∀ e ∈ M, ∀ f ∈ M, e.1=f.1 ∨ e.2=f.2 → e=f)
        if endpointOnly then (ms.image (fun M => (M.image Prod.fst, M.image Prod.snd))).card
        else ms.card
      let forces := fun (A : Finset V) (b d : Nat) =>
        ∀ pos : Equiv.Perm V, ∃ t : Nat, t ≤ n ∧
          let S := ((Finset.univ : Finset V).filter (fun i => i.val<t)).image (fun i => pos i)
          d ≤ (A ∩ S).card ∧ d ≤ (A \ S).card ∧ b ≤ count A S
      ∀ b d : Nat, 1 ≤ d → (∀ i, forces (U i) b d) → forces H (2*b) (2*d) := by
  let : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro n V E hE H U hU dis path mode count forces b d hd hf pos
  have hcount (A S : Finset V) : count A S = (views E mode A S).card := by
    dsimp only [count]
    exact count_eq E mode A S
  choose t ht hs using fun i => hf i pos
  obtain ⟨i,j,l,hij,hil,hjl,h₁,h₂⟩ := three_order t
  let S := pref pos (t j)
  have hiS : pref pos (t i) ⊆ S := pref_mono pos h₁
  have hlS : S ⊆ pref pos (t l) := pref_mono pos h₂
  have hi : d ≤ (U i ∩ S).card :=
    (hs i).1.trans (Finset.card_le_card (Finset.inter_subset_inter (by rfl) hiS))
  have hl : d ≤ (U l \ S).card :=
    (hs l).2.1.trans (Finset.card_le_card (Finset.sdiff_subset_sdiff (by rfl) hlS))
  refine ⟨t j, ht j, ?_, ?_, ?_⟩
  · exact two_card ((dis i j hij).mono Finset.inter_subset_left Finset.inter_subset_left)
      (Finset.inter_subset_inter (hU i) (by rfl)) (Finset.inter_subset_inter (hU j) (by rfl)) hi (hs j).1
  · exact two_card ((dis j l hjl).mono Finset.sdiff_subset Finset.sdiff_subset)
      (Finset.sdiff_subset_sdiff (hU j) (by rfl)) (Finset.sdiff_subset_sdiff (hU l) (by rfl)) (hs j).2.1 hl
  obtain ⟨x,hx⟩ := Finset.one_le_card.mp (hd.trans hi)
  obtain ⟨y,hy⟩ := Finset.one_le_card.mp (hd.trans hl)
  obtain ⟨hx, hxS⟩ := Finset.mem_inter.mp hx
  obtain ⟨hy, hyS⟩ := Finset.mem_sdiff.mp hy
  obtain ⟨u,v,hu,hv,huH,hvH,huj,hvj,he⟩ := crossing
    (path i l j hil hij hjl.symm x hx y hy) (· ∈ S) hxS hyS
  have hev : edge E (H \ U j) S (u,v) :=
    ⟨Finset.mem_sdiff.mpr ⟨huH,huj⟩,hu,Finset.mem_sdiff.mpr ⟨hvH,hvj⟩,hv,he⟩
  have htwo : 2 ≤ (views E mode (H \ U j) S).card := by
    simpa using single_bound E mode {(u,v)} (by simpa using hev)
  have hj : b ≤ (views E mode (U j) S).card := (hs j).2.2.trans_eq (hcount _ _)
  rw [hcount]
  exact (Nat.mul_le_mul htwo hj).trans (product_bound E Finset.sdiff_subset (hU j) Finset.disjoint_sdiff.symm mode)

end PEqualNP.Outside.L_lib_3033_aux

theorem PEqualNP.Outside.L_lib_3033 :
letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ n : Nat, let V := Fin n
  ∀ (E : V → V → Prop), (∀ i j, E i j ↔ E j i) →
    ∀ (H : Finset V) (U : Fin 3 → Finset V),
    (∀ i, U i ⊆ H) → (∀ i j, i ≠ j → Disjoint (U i) (U j)) →
    (∀ i j l : Fin 3, i ≠ j → i ≠ l → j ≠ l →
      ∀ x ∈ U i, ∀ y ∈ U j, Relation.ReflTransGen
        (fun a b : V => a ∈ H ∧ b ∈ H ∧ a ∉ U l ∧ b ∉ U l ∧ E a b) x y) →
    ∀ endpointOnly : Bool,
      let count := fun (A S : Finset V) =>
        let ms := (Finset.univ : Finset (Finset (V × V))).filter (fun M =>
          (∀ e ∈ M, e.1 ∈ A ∧ e.1 ∈ S ∧ e.2 ∈ A ∧ e.2 ∉ S ∧ E e.1 e.2) ∧
          ∀ e ∈ M, ∀ f ∈ M, e.1=f.1 ∨ e.2=f.2 → e=f)
        if endpointOnly then (ms.image (fun M => (M.image Prod.fst, M.image Prod.snd))).card
        else ms.card
      let forces := fun (A : Finset V) (b d : Nat) =>
        ∀ pos : Equiv.Perm V, ∃ t : Nat, t ≤ n ∧
          let S := ((Finset.univ : Finset V).filter (fun i => i.val<t)).image (fun i => pos i)
          d ≤ (A ∩ S).card ∧ d ≤ (A \ S).card ∧ b ≤ count A S
      ∀ b d : Nat, 1 ≤ d → (∀ i, forces (U i) b d) → forces H (2*b) (2*d) :=
  PEqualNP.Outside.L_lib_3033_aux.recorded_statement
