import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3046_aux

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

theorem median {s : ℕ} (t : Fin (2*s+1) → ℕ) :
    ∃ j, s+1 ≤ (Finset.univ.filter (fun i => t i ≤ t j)).card ∧
      s+1 ≤ (Finset.univ.filter (fun i => t j ≤ t i)).card := by
  classical
  let L (u : ℕ) := Finset.univ.filter (fun i => t i ≤ u)
  have ok : ∃ u, s+1 ≤ (L u).card := by
    refine ⟨Finset.univ.sup t, ?_⟩
    have h : L (Finset.univ.sup t) = Finset.univ := by
      ext i
      simp [L, Finset.le_sup (Finset.mem_univ i)]
    rw [h, Finset.card_univ, Fintype.card_fin]
    omega
  let u := Nat.find ok
  have hu : s+1 ≤ (L u).card := Nat.find_spec ok
  let A := Finset.univ.filter (fun i => t i < u)
  let B := Finset.univ.filter (fun i => u ≤ t i)
  have ha : A.card ≤ s := by
    by_cases hz : u = 0
    · simp [A, hz]
    have hmin := Nat.find_min ok (show u-1 < u by omega)
    have he : A = L (u-1) := by ext i; simp [A,L]; omega
    rw [he]
    omega
  have hj : ∃ j, t j = u := by
    by_contra! h
    have he : L u = A := by ext i; simp [A,L]; specialize h i; omega
    rw [he] at hu
    omega
  obtain ⟨j, hj⟩ := hj
  refine ⟨j, ?_⟩
  rw [hj]
  refine ⟨hu, ?_⟩
  have hdis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro i hi hi'
    exact (not_lt_of_ge (Finset.mem_filter.mp hi').2) (Finset.mem_filter.mp hi).2
  have he : A ∪ B = Finset.univ := by ext i; simp [A,B]; omega
  have heq := Finset.card_union_of_disjoint hdis
  rw [he, Finset.card_univ, Fintype.card_fin] at heq
  change s+1 ≤ B.card
  omega

omit [Fintype V] in
theorem many_card {I : Type} [DecidableEq I] (J : Finset I) (U : I → Finset V)
    {H : Finset V} {d : ℕ} (hdis : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (hh : ∀ i ∈ J, U i ⊆ H) (hd : ∀ i ∈ J, d ≤ (U i).card) : J.card*d ≤ H.card := by
  calc
    J.card*d = ∑ _i ∈ J, d := by simp
    _ ≤ ∑ i ∈ J, (U i).card := Finset.sum_le_sum hd
    _ = (J.biUnion U).card := (Finset.card_biUnion (fun i _ j _ h => hdis i j h)).symm
    _ ≤ H.card := Finset.card_le_card (Finset.biUnion_subset.mpr hh)

omit [Fintype V] in
theorem branch_edge {I : Type} {H S : Finset V} (w : V) (U : I → Finset V)
    (hsym : ∀ u v, E u v ↔ E v u) (hw : w ∈ H) (hU : ∀ i, U i ⊆ H ∧ w ∉ U i)
    (hd : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (path : ∀ i, ∀ x ∈ U i, Relation.ReflTransGen
      (fun a b : V => (a=w ∨ a ∈ U i) ∧ (b=w ∨ b ∈ U i) ∧ E a b) x w)
    {i j : I} (hij : i ≠ j) (x : V) (hx : x ∈ U i) (hs : x ∈ S ↔ w ∉ S) :
    ∃ e, edge E (H \ U j) S e ∧ (if w ∈ S then e.2 else e.1) ∈ U i := by
  have hh (z : V) (hz : z = w ∨ z ∈ U i) : z ∈ H \ U j := by
    rcases hz with rfl | h
    · exact Finset.mem_sdiff.mpr ⟨hw,(hU j).2⟩
    · exact Finset.mem_sdiff.mpr ⟨(hU i).1 h, Finset.disjoint_left.mp (hd i j hij) h⟩
  by_cases h : w ∈ S
  · obtain ⟨a,b,ha,hb,h₁,h₂,he⟩ := crossing (path i x hx) (· ∉ S) (fun h' => hs.mp h' h) (by simpa using h)
    have hb' : b ∈ S := by simpa using hb
    exact ⟨(b,a), ⟨hh b h₂,hb',hh a h₁,ha,(hsym a b).1 he⟩,
      by simpa only [ite_eq_left h] using h₁.resolve_left (fun heq => ha (heq ▸ h))⟩
  · obtain ⟨a,b,ha,hb,h₁,h₂,he⟩ := crossing (path i x hx) (· ∈ S) (hs.mpr h) h
    exact ⟨(a,b), ⟨hh a h₁,ha,hh b h₂,hb,he⟩,
      by simpa only [ite_eq_right h] using h₁.resolve_left (fun heq => h (heq ▸ ha))⟩

set_option maxHeartbeats 1000000 in
theorem recorded_statement :
letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ n : Nat, let V := Fin n
  ∀ (E : V → V → Prop), (∀ i j, E i j ↔ E j i) →
    ∀ s : Nat, 1 ≤ s →
    ∀ (H : Finset V) (w : V) (U : Fin (2*s+1) → Finset V), w ∈ H →
    (∀ i, U i ⊆ H ∧ w ∉ U i) → (∀ i j, i ≠ j → Disjoint (U i) (U j)) →
    (∀ i, ∀ x ∈ U i, Relation.ReflTransGen
      (fun a b : V => (a=w ∨ a ∈ U i) ∧ (b=w ∨ b ∈ U i) ∧ E a b) x w) →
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
      ∀ b d : Nat, 1 ≤ d → (∀ i, forces (U i) b d) → forces H ((s+1)*b) ((s+1)*d) := by
  let : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro n V E hE s hs H w U hw hU dis path mode count forces b d hd hf pos
  have hcount (A S : Finset V) : count A S = (views E mode A S).card := count_eq E mode A S
  choose t ht hcut using fun i => hf i pos
  obtain ⟨j,hL,hR⟩ := median t
  let S := pref pos (t j)
  let L := Finset.univ.filter (fun i => t i ≤ t j)
  let R := Finset.univ.filter (fun i => t j ≤ t i)
  have hL' : s+1 ≤ L.card := by
    unfold L
    convert hL using 1
    congr!
  have hR' : s+1 ≤ R.card := by
    unfold R
    convert hR using 1
    congr!
  have left (i) (hi : i ∈ L) : d ≤ (U i ∩ S).card :=
    (hcut i).1.trans (Finset.card_le_card (Finset.inter_subset_inter (by rfl)
      (pref_mono pos (Finset.mem_filter.mp hi).2)))
  have right (i) (hi : i ∈ R) : d ≤ (U i \ S).card :=
    (hcut i).2.1.trans (Finset.card_le_card (Finset.sdiff_subset_sdiff (by rfl)
      (pref_mono pos (Finset.mem_filter.mp hi).2)))
  refine ⟨t j,ht j,?_,?_,?_⟩
  · exact (Nat.mul_le_mul_right d hL').trans (many_card L (fun i => U i ∩ S)
      (fun i j h => (dis i j h).mono Finset.inter_subset_left Finset.inter_subset_left)
      (fun i _ => Finset.inter_subset_inter (hU i).1 (by rfl)) left)
  · exact (Nat.mul_le_mul_right d hR').trans (many_card R (fun i => U i \ S)
      (fun i j h => (dis i j h).mono Finset.sdiff_subset Finset.sdiff_subset)
      (fun i _ => Finset.sdiff_subset_sdiff (hU i).1 (by rfl)) right)
  let J := (if w ∈ S then R else L).erase j
  have hJ : s ≤ J.card := by
    have hlarge : s+1 ≤ (if w ∈ S then R else L).card := by split <;> assumption
    have hm : j ∈ (if w ∈ S then R else L) := by split <;> simp [L,R]
    rw [Finset.card_erase_of_mem hm]
    exact Nat.le_sub_of_add_le hlarge
  have get (i : J) : ∃ e, edge E (H \ U j) S e ∧ (if w ∈ S then e.2 else e.1) ∈ U i := by
    obtain ⟨hne,hin⟩ := Finset.mem_erase.mp i.property
    have hex : ∃ x ∈ U i, x ∈ S ↔ w ∉ S := by
      by_cases h : w ∈ S
      · rw [ite_eq_left h] at hin
        obtain ⟨x,hx⟩ := Finset.one_le_card.mp (hd.trans (right i hin))
        obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hx
        exact ⟨x,h₁,by simp [h,h₂]⟩
      · rw [ite_eq_right h] at hin
        obtain ⟨x,hx⟩ := Finset.one_le_card.mp (hd.trans (left i hin))
        obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp hx
        exact ⟨x,h₁,by simp [h,h₂]⟩
    obtain ⟨x,hx,h⟩ := hex
    convert branch_edge E w U hE hw hU dis path hne x hx h using 1
    congr!
  choose f hgood hown using get
  have hinj : Function.Injective f := by
    intro i k he
    apply Subtype.ext
    by_contra hn
    exact Finset.disjoint_left.mp (dis i k hn) (hown i) (he ▸ hown k)
  have hbonus : s+1 ≤ (views E mode (H \ U j) S).card := by
    have h := single_bound E mode (J.attach.image f) (by
      intro e he
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
      exact hgood i)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach] at h
    exact (Nat.add_le_add_right hJ 1).trans h
  have hj : b ≤ (views E mode (U j) S).card := (hcut j).2.2.trans_eq (hcount _ _)
  rw [hcount]
  exact (Nat.mul_le_mul hbonus hj).trans (product_bound E Finset.sdiff_subset (hU j).1 Finset.disjoint_sdiff.symm mode)

end PEqualNP.Outside.L_lib_3046_aux

theorem PEqualNP.Outside.L_lib_3046 :
letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ n : Nat, let V := Fin n
  ∀ (E : V → V → Prop), (∀ i j, E i j ↔ E j i) →
    ∀ s : Nat, 1 ≤ s →
    ∀ (H : Finset V) (w : V) (U : Fin (2*s+1) → Finset V), w ∈ H →
    (∀ i, U i ⊆ H ∧ w ∉ U i) → (∀ i j, i ≠ j → Disjoint (U i) (U j)) →
    (∀ i, ∀ x ∈ U i, Relation.ReflTransGen
      (fun a b : V => (a=w ∨ a ∈ U i) ∧ (b=w ∨ b ∈ U i) ∧ E a b) x w) →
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
      ∀ b d : Nat, 1 ≤ d → (∀ i, forces (U i) b d) → forces H ((s+1)*b) ((s+1)*d) :=
  PEqualNP.Outside.L_lib_3046_aux.recorded_statement
