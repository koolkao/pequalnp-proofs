import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_289

private theorem handle_bound {I D : Type*} [Fintype I] [Fintype D]
    (x : I → D → ℝ) (c : D) (t : ℝ)
    (hc : ∀ i, x i c = 1)
    (ho : ∀ i j, i ≠ j → ∑ z, x i z * x j z = 0)
    (hn : ∀ i, ∑ z, x i z * x i z ≤ t) (hi : Nonempty I) :
    (Fintype.card I : ℝ) ≤ t := by
  classical
  have hs : (Fintype.card I : ℝ) ^ 2 ≤ ∑ z, (∑ i, x i z) ^ 2 := by
    have h := Finset.single_le_sum (s := (Finset.univ : Finset D))
      (fun z _ => sq_nonneg (∑ i, x i z)) (Finset.mem_univ c)
    simpa [hc] using h
  have he : ∑ z, (∑ i, x i z) ^ 2 = ∑ i, ∑ z, x i z * x i z := by
    simp only [sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    exact Finset.sum_eq_single i (fun j _ hj => ho j i hj) (by simp)
  have hle := Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun i _ => hn i)
  rw [he] at hs
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hle
  have hp : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  nlinarith

private def adjacent (i j : Fin 5) : Prop := j = i + 1 ∨ i = j + 1

private theorem adjacent_double : ∀ i j : Fin 5,
    i ≠ j → adjacent i j ∨ adjacent (2*i) (2*j) := by unfold adjacent; decide

private theorem adjacent_ne : ∀ i j : Fin 5, adjacent i j → i ≠ j := by unfold adjacent; decide

private theorem cycle_bound {m d : ℕ} (x : (Fin m × Fin 5) → Fin d → ℝ)
    (c : Fin d) (t : ℝ) (hm : 0 < m)
    (hc : ∀ i, x i c = 1)
    (ho : ∀ i j, i.1 ≠ j.1 ∨ adjacent i.2 j.2 → ∑ z, x i z * x j z = 0)
    (hn : ∀ i, ∑ z, x i z * x i z ≤ t) :
    5 * (m : ℝ)^2 ≤ t^2 := by
  classical
  let I := Fin m × Fin m × Fin 5
  let f : I → Fin m × Fin 5 := fun i => (i.1, i.2.2)
  let g : I → Fin m × Fin 5 := fun i => (i.2.1, 2 * i.2.2)
  let y : I → Fin d × Fin d → ℝ := fun i p => x (f i) p.1 * x (g i) p.2
  have inner_eq (i j : I) : ∑ z, y i z * y j z =
      (∑ z, x (f i) z * x (f j) z) * ∑ z, x (g i) z * x (g j) z := by
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro z _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    dsimp [y]
    ring
  have hsep (i j : I) (hij : i ≠ j) : ∑ z, y i z * y j z = 0 := by
    rw [inner_eq, mul_eq_zero]
    by_cases h : i.1 = j.1
    · by_cases h' : i.2.1 = j.2.1
      · have h'' : i.2.2 ≠ j.2.2 := fun e => hij (Prod.ext h (Prod.ext h' e))
        rcases adjacent_double _ _ h'' with h1 | h2
        · exact Or.inl (ho _ _ (Or.inr h1))
        · exact Or.inr (ho _ _ (Or.inr h2))
      · exact Or.inr (ho _ _ (Or.inl h'))
    · exact Or.inl (ho _ _ (Or.inl h))
  have nn (i : Fin m × Fin 5) : 0 ≤ ∑ z, x i z * x i z :=
    Finset.sum_nonneg fun z _ => mul_self_nonneg _
  let q : Fin m := ⟨0,hm⟩
  have h := handle_bound y (c,c) (t*t) (fun i => by simp [y,hc]) hsep (fun i => by
    rw [inner_eq]
    exact mul_le_mul (hn _) (hn _) (nn _) (le_trans (nn _) (hn (f i)))) ⟨(q,q,0)⟩
  simp [I, Fintype.card_prod] at h
  nlinarith

private theorem tree_bound {Q : Type*} [DecidableEq Q] (S : Finset (Finset Q))
    (r w : ℕ) (hcard : ∀ s ∈ S, s.card = r)
    (hnext : ∀ p : Finset Q, p.card < r → ∃ C : Finset Q, C.card ≤ w ∧
      ∀ s ∈ S, p ⊆ s → ∃ q ∈ C, q ∈ s ∧ q ∉ p) : S.card ≤ w^r := by
  classical
  let above (p : Finset Q) := S.filter (p ⊆ ·)
  have count (n : ℕ) (p : Finset Q) (hn : p.card + n = r) : (above p).card ≤ w^n := by
    induction n generalizing p with
    | zero =>
      have h : above p ⊆ {p} := by
        intro s hs
        obtain ⟨hs, hp⟩ := Finset.mem_filter.mp hs
        have e := Finset.eq_of_subset_of_card_le hp (by simpa [hcard s hs] using hn.ge)
        simpa using e.symm
      simpa using Finset.card_le_card h
    | succ n ih =>
      obtain ⟨C,hC,hcover⟩ := hnext p (by omega)
      let D := C \ p
      have h : above p ⊆ D.biUnion (fun q => above (insert q p)) := by
        intro s hs
        obtain ⟨hs,hp⟩ := Finset.mem_filter.mp hs
        obtain ⟨q,hq,hqs,hqp⟩ := hcover s hs hp
        exact Finset.mem_biUnion.mpr ⟨q,Finset.mem_sdiff.mpr ⟨hq,hqp⟩,
          Finset.mem_filter.mpr ⟨hs,Finset.insert_subset hqs hp⟩⟩
      calc
        (above p).card ≤ _ := Finset.card_le_card h
        _ ≤ _ := Finset.card_biUnion_le
        _ ≤ ∑ _q ∈ D, w^n := Finset.sum_le_sum fun q hq => ih _ (by
          rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hq).2]
          omega)
        _ = D.card * w^n := by simp
        _ ≤ w * w^n := Nat.mul_le_mul_right _ ((Finset.card_le_card Finset.sdiff_subset).trans hC)
        _ = _ := by rw [pow_succ, Nat.mul_comm]
  simpa [above] using count r ∅ (by simp)

private theorem theta_obstruction {V : Type*} [DecidableEq V]
    (k m : ℕ) (hm : 0 < m) (hkm : k^2 ≤ 5*m^2)
    (G : Finset (Finset V)) (f : (Fin m × Fin 5) ↪ V)
    (hG : ∀ i j, i.1 ≠ j.1 ∨ adjacent i.2 j.2 → {f i, f j} ∈ G) :
    ¬ ∃ t : ℝ, t < (k : ℝ) ∧ ∃ d : ℕ, ∃ c : Fin d, ∃ x : V → Fin d → ℝ,
      (∀ i, x i c = 1) ∧ (∀ i j, i ≠ j → ({i,j} : Finset V) ∈ G →
        (Finset.univ.sum fun z => x i z * x j z) = 0) ∧
      (∀ i, (Finset.univ.sum fun z => x i z * x i z) ≤ t) := by
  rintro ⟨t,ht,d,c,x,hc,ho,hn⟩
  have h := cycle_bound (fun i => x (f i)) c t hm (fun i => hc _) (fun i j hij =>
    ho _ _ (fun e => by
      have he := f.injective e
      subst j
      exact hij.elim (fun h => h rfl) (fun h => adjacent_ne _ _ h rfl)) (hG i j hij)) (fun i => hn _)
  have hn0 := (Finset.sum_nonneg (s := Finset.univ)
    (fun z _ => mul_self_nonneg (x (f (⟨0,hm⟩,0)) z))).trans (hn _)
  have hk : (k : ℝ)^2 ≤ 5*(m : ℝ)^2 := by exact_mod_cast hkm
  nlinarith [mul_pos (sub_pos.mpr ht) (show 0 < (k : ℝ) + t by linarith)]

private theorem avoid_cylinders {Q J : Type*} [Fintype Q] [DecidableEq Q]
    (A : Finset J) (support pattern : J → Finset Q) (n : ℕ)
    (hn : n ≤ Fintype.card Q) (hs : ∀ j ∈ A, n ≤ (support j).card)
    (hsize : A.card < 2^n) : ∃ x : Finset Q, ∀ j ∈ A,
    ∃ q ∈ support j, (q ∈ x ↔ q ∉ pattern j) := by
  classical
  let all := (Finset.univ : Finset Q).powerset
  let bad (j : J) := all.filter fun x => ∀ q ∈ support j, q ∈ x ↔ q ∈ pattern j
  have bcnt (j : J) (hj : j ∈ A) : (bad j).card ≤ 2^(Fintype.card Q - n) := by
    let C := support j
    have h := Finset.card_le_card_of_injOn (s := bad j)
      (t := ((Finset.univ : Finset Q) \ C).powerset) (fun x => x \ C)
      (fun x _ => Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff (Finset.subset_univ _) (by rfl))) (by
        intro x hx y hy he
        have hx' := (Finset.mem_filter.mp hx).2
        have hy' := (Finset.mem_filter.mp hy).2
        ext q
        by_cases hq : q ∈ C
        · exact (hx' q hq).trans (hy' q hq).symm
        · have h := Finset.ext_iff.mp he q
          simpa [hq] using h)
    rw [Finset.card_powerset, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ] at h
    exact h.trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left (hs j hj) _))
  have count : (A.biUnion bad).card < all.card := calc
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ A, 2^(Fintype.card Q - n) := Finset.sum_le_sum bcnt
    _ = A.card * 2^(Fintype.card Q - n) := by simp
    _ < 2^n * 2^(Fintype.card Q - n) := Nat.mul_lt_mul_of_pos_right hsize (by positivity)
    _ = all.card := by simp [all, ← pow_add, Nat.add_sub_of_le hn]
  obtain ⟨x,hx,hfree⟩ := Finset.exists_mem_notMem_of_card_lt_card count
  refine ⟨x,fun j hj => ?_⟩
  by_contra! h
  apply hfree
  refine Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_filter.mpr ⟨hx,fun q hq => ?_⟩⟩
  specialize h q hq
  tauto

private theorem robust_choice {Q J : Type*} [Fintype Q] [Fintype J] [DecidableEq Q]
    (support pattern : J → Finset Q) (r w : ℕ)
    (hr : r ≤ Fintype.card Q) (hw : w ≤ Fintype.card Q)
    (hsize : Fintype.card J * (Fintype.card Q).choose r < 2^(w-r)) :
    ∃ x : Finset Q, ∀ j, w < (support j).card → ∀ p : Finset Q, p.card ≤ r →
      ∃ q ∈ support j, q ∉ p ∧ (q ∈ x ↔ q ∉ pattern j) := by
  classical
  let all := (Finset.univ : Finset J) ×ˢ (Finset.univ : Finset Q).powersetCard r
  let A := all.filter fun i => w < (support i.1).card
  have hcnt : A.card < 2^(w-r) := (Finset.card_filter_le ..).trans_lt (by
    simpa [all,Finset.card_powersetCard] using hsize)
  have hsup (i : J × Finset Q) (hi : i ∈ A) : w-r ≤ (support i.1 \ i.2).card := by
    obtain ⟨hi, hw'⟩ := Finset.mem_filter.mp hi
    have hcard := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hi).2).2
    rw [Finset.card_sdiff]
    have h := Finset.card_le_card (Finset.inter_subset_left (s₂ := support i.1) (s₁ := i.2))
    omega
  obtain ⟨x,hx⟩ := avoid_cylinders A (fun i => support i.1 \ i.2) (fun i => pattern i.1)
    (w-r) ((Nat.sub_le ..).trans hw) hsup hcnt
  refine ⟨x,fun j hj p hp => ?_⟩
  obtain ⟨t,hpt,hrt⟩ := Finset.exists_superset_card_eq hp hr
  have hi : (j,t) ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_univ _, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hrt⟩⟩, hj⟩
  obtain ⟨q,hq,e⟩ := hx _ hi
  obtain ⟨hqs,hqt⟩ := Finset.mem_sdiff.mp hq
  exact ⟨q,hqs,fun h => hqt (hpt h),e⟩

private def graphInput {E Q : Type*} [DecidableEq E] [DecidableEq Q] [Fintype Q]
    (fixed : Finset E) (lo hi both : Q → Finset E) (x p : Finset Q) :=
  fixed ∪ Finset.univ.biUnion (fun q => if q ∈ p then both q else if q ∈ x then hi q else lo q)

private theorem restricted_bound {E Q : Type*} [DecidableEq E] [DecidableEq Q] [Fintype Q]
    {a b r w : ℕ} (bank : Fin a → Fin b → Finset E)
    (fixed : Finset E) (lo hi both : Q → Finset E) (hboth : ∀ q, both q ⊆ lo q ∪ hi q)
    (S : Finset (Finset Q)) (hcard : ∀ s ∈ S, s.card = r)
    (pos : ∀ x, ∀ s ∈ S, ∃ i, ∀ j, ¬Disjoint (graphInput fixed lo hi both x s) (bank i j))
    (neg : ∀ x p, p.card < r → ∀ i, ∃ j, Disjoint (graphInput fixed lo hi both x p) (bank i j))
    (hr : r ≤ Fintype.card Q) (hw : w ≤ Fintype.card Q)
    (hsize : a * b * (Fintype.card Q).choose r < 2^(w-r)) :
    S.card ≤ a*w^r := by
  classical
  let bank' (j : Fin a × Fin b) := bank j.1 j.2
  let C (j : Fin a × Fin b) := Finset.univ.filter fun q => ¬ Disjoint (lo q ∪ hi q) (bank' j)
  let pat (j : Fin a × Fin b) := Finset.univ.filter fun q => ¬ Disjoint (lo q) (bank' j)
  obtain ⟨x,hx⟩ := robust_choice C pat r w hr hw (by simpa using hsize)
  let G := graphInput fixed lo hi both x
  let B (i : Fin a) := S.filter fun s => ∀ j, ¬ Disjoint (G s) (bank i j)
  have bcnt (i : Fin a) : (B i).card ≤ w^r := by
    apply tree_bound _ _ _ (fun s hs => hcard s (Finset.mem_filter.mp hs).1)
    intro p hp
    obtain ⟨j,hj⟩ := neg x p hp i
    let l : Fin a × Fin b := (i,j)
    have hnothit (q : Q) (hqp : q ∉ p) :
        Disjoint (if q ∈ x then hi q else lo q) (bank i j) := by
      apply hj.mono_left
      intro e he
      apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨q,Finset.mem_univ _,by simpa [hqp] using he⟩
    have small : (C l).card ≤ w := by
      by_contra! h
      obtain ⟨q,hq,hqp,hbit⟩ := hx l h p hp.le
      have hh := hnothit q hqp
      have huu : ¬ Disjoint (lo q ∪ hi q) (bank i j) := (Finset.mem_filter.mp hq).2
      have hpat : q ∈ pat l ↔ ¬ Disjoint (lo q) (bank i j) := by simp [pat,bank',l]
      rw [hpat] at hbit
      by_cases hqx : q ∈ x
      · simp [hqx] at hh
        exact huu (Finset.disjoint_union_left.mpr ⟨by simpa using hbit.mp hqx,hh⟩)
      · simp [hqx] at hh
        exact hqx (hbit.mpr (by simpa using hh))
    refine ⟨C l,small,fun s hs hps => ?_⟩
    have hh := (Finset.mem_filter.mp hs).2 j
    obtain ⟨e,he,heb⟩ := Finset.not_disjoint_iff.mp hh
    have hno : e ∉ G p := fun h => Finset.disjoint_left.mp hj h heb
    rcases Finset.mem_union.mp he with he | he
    · exact False.elim (hno (Finset.mem_union_left _ he))
    obtain ⟨q,_,he⟩ := Finset.mem_biUnion.mp he
    have changed : q ∈ s ∧ q ∉ p := by
      by_contra! h
      apply hno
      apply Finset.mem_union_right
      apply Finset.mem_biUnion.mpr
      refine ⟨q,Finset.mem_univ _,?_⟩
      by_cases hq : q ∈ s
      · simpa [hq,h hq] using he
      · have hn : q ∉ p := fun h => hq (hps h)
        simpa [hn,hq] using he
    have he' : e ∈ both q := by simpa [changed.1] using he
    exact ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.not_disjoint_iff.mpr
      ⟨e,hboth q he',heb⟩⟩,changed⟩
  have hcov : S ⊆ Finset.univ.biUnion B := by
    intro s hs
    obtain ⟨i,hi⟩ := pos x s hs
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hs,hi⟩⟩
  calc
    S.card ≤ _ := Finset.card_le_card hcov
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin a, w^r := Finset.sum_le_sum fun i _ => bcnt i
    _ = _ := by simp

private def transversal {r m : ℕ} (f : Fin r → Fin m) : Finset (Fin r × Fin m) :=
  Finset.univ.image fun i => (i,f i)

private theorem transversal_card {r m : ℕ} (f : Fin r → Fin m) : (transversal f).card = r := by
  simpa [transversal] using Finset.card_image_of_injective Finset.univ
    (f := fun i => (i,f i)) (fun _ _ h => congrArg Prod.fst h)

private theorem transversal_inj {r m : ℕ} : Function.Injective (@transversal r m) := by
  intro f g he
  funext i
  have hi : (i,f i) ∈ transversal f := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  rw [he] at hi
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hi
  cases Prod.mk.inj hj with
  | intro e e' => subst j; exact e'.symm

private theorem separated {E : Type*} [DecidableEq E]
    (r a b : ℕ) (hr : 64 ≤ r) (bank : Fin a → Fin b → Finset E)
    (fixed : Finset E)
    (lo hi both : Fin r × Fin (512*r^2) → Finset E) (hboth : ∀ q, both q ⊆ lo q ∪ hi q)
    (pos : ∀ x f, ∃ i, ∀ j, ¬Disjoint (graphInput fixed lo hi both x (transversal f)) (bank i j))
    (neg : ∀ x p, p.card < r → ∀ i, ∃ j, Disjoint (graphInput fixed lo hi both x p) (bank i j)) :
    2^(4*r) < a ∨ 2^(4*r) < b := by
  classical
  by_contra! h
  let m := 512*r^2
  let w := 16*r^2
  have hr0 : 0 < r := by omega
  have hmw : 16 * w < m := by dsimp [m,w]; nlinarith [sq_pos_of_pos hr0]
  let S := Finset.univ.image (@transversal r m)
  have Sc : S.card = m^r := by simp [S, Finset.card_image_of_injective _ transversal_inj]
  have hQ : r*m ≤ 2^(9+3*r) := by
    have h1 := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := r)).le 3
    rw [pow_add, Nat.mul_comm 3 r, pow_mul]
    dsimp [m]
    nlinarith
  have hsize : a*b*(r*m).choose r < 2^(w-r) := calc
    _ ≤ (2^(4*r)*2^(4*r))*(2^(9+3*r))^r := Nat.mul_le_mul (Nat.mul_le_mul h.1 h.2)
      ((Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left hQ _))
    _ = 2^(4*r+4*r+(9+3*r)*r) := by rw [← pow_mul, ← pow_add, ← pow_add]
    _ < _ := Nat.pow_lt_pow_right (by decide) (by
      dsimp [w]
      have hlt : 4*r+4*r+(9+3*r)*r + r < 16*r^2 := by nlinarith [Nat.mul_le_mul_right r hr]
      omega)
  have hc := restricted_bound bank fixed lo hi both hboth S (fun s hs => by
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hs
    exact transversal_card f) (fun x s hs => by
      obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hs
      exact pos x f) neg (w := w) (by
        simp only [Fintype.card_prod, Fintype.card_fin]
        exact Nat.le_mul_of_pos_right _ (by positivity))
      (by
          simp only [Fintype.card_prod, Fintype.card_fin]
          dsimp [w]
          nlinarith [Nat.mul_le_mul_right (r^2) hr])
      (by simpa [m] using hsize)
  rw [Sc] at hc
  have hu : a*w^r ≤ (16*w)^r := by
    rw [Nat.mul_pow 16 w r]
    apply Nat.mul_le_mul_right
    simpa [pow_mul] using h.1
  exact (Nat.pow_lt_pow_left hmw hr0.ne').not_ge (hc.trans hu)

private def common5 : Finset (Finset (Fin 5)) := {{1,2},{4,0},{4,1},{4,2},{4,3}}
private def vars5 : Fin 3 → Finset (Finset (Fin 5)) := ![{{0,1},{3,2}},{{3,1},{0,2}},{{0,1},{0,2}}]

private theorem local_cap : ∀ (z : Fin 3) (s : Finset (Fin 5)),
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ({i,j} : Finset (Fin 5)) ∈ common5 ∪ vars5 z) →
    s.card ≤ if z = 2 then 4 else 3 := by decide

private theorem local_pos : ∀ i ∈ ({0,1,2,4} : Finset (Fin 5)), ∀ j ∈ ({0,1,2,4} : Finset (Fin 5)),
    i ≠ j → ({i,j} : Finset (Fin 5)) ∈ common5 ∪ vars5 2 := by decide

private def mode {Q : Type*} [DecidableEq Q] (x p : Finset Q) (q : Q) : Fin 3 :=
  if q ∈ p then 2 else if q ∈ x then 1 else 0

private def wired {r m : ℕ} (x p : Finset (Fin r × Fin m))
    (i j : (Fin r × Fin m) × Fin 5) :=
  i.1.1 ≠ j.1.1 ∨ i.1 = j.1 ∧ ({i.2,j.2} : Finset (Fin 5)) ∈ common5 ∪ vars5 (mode x p i.1)

private theorem wired_cap {r m : ℕ} (x p : Finset (Fin r × Fin m)) (hp : p.card < r)
    (s : Finset ((Fin r × Fin m) × Fin 5)) (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → wired x p i j) :
    s.card < 4*r := by
  classical
  let rows := p.image Prod.fst
  obtain ⟨bad,_,hb⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := rows) (t := Finset.univ)
    (by simpa using Finset.card_image_le.trans_lt hp)
  let F (a : Fin r) := s.filter (fun i => i.1.1 = a)
  have one (a : Fin r) : (F a).card ≤ if a = bad then 3 else 4 := by
    by_cases h : (F a).Nonempty
    · obtain ⟨b,hb'⟩ := h
      have key (i) (hi : i ∈ F a) : i.1 = b.1 := by
        by_cases he : i = b
        · rw [he]
        have hh := hs i (Finset.mem_filter.mp hi).1 b (Finset.mem_filter.mp hb').1 he
        exact (hh.resolve_left (not_not.mpr ((Finset.mem_filter.mp hi).2.trans
          (Finset.mem_filter.mp hb').2.symm))).1
      let L := (F a).image Prod.snd
      have e : L.card = (F a).card := Finset.card_image_of_injOn (fun i hi j hj h =>
        Prod.ext ((key i hi).trans (key j hj).symm) h)
      have cap := local_cap (mode x p b.1) L (by
        intro i hi j hj hne
        obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hj
        have hh := hs u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1
          (fun h => hne (congrArg Prod.snd h))
        have he := (key u hu).trans (key v hv).symm
        have hmem := (hh.resolve_left (not_not.mpr (congrArg Prod.fst he))).2
        rwa [key u hu] at hmem)
      rw [← e]
      split_ifs with ha
      · have hn : b.1 ∉ p := fun h => hb (Finset.mem_image.mpr ⟨b.1,h,
          (Finset.mem_filter.mp hb').2.trans ha⟩)
        by_cases hbxx : b.1 ∈ x <;> simpa [mode,hn,hbxx] using cap
      · split_ifs at cap <;> omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]
  have H := Finset.card_eq_sum_card_fiberwise (s := s) (t := Finset.univ)
    (f := fun i => i.1.1) (fun _ _ => Finset.mem_univ _)
  change s.card = ∑ a, (F a).card at H
  rw [H]
  calc
    _ ≤ ∑ a : Fin r, (if a = bad then 3 else 4 : ℕ) := Finset.sum_le_sum fun a _ => one a
    _ < ∑ _a : Fin r, (4 : ℕ) := Finset.sum_lt_sum (fun a _ => by split_ifs <;> decide)
      ⟨bad,Finset.mem_univ _,by simp⟩
    _ = _ := by simp [Nat.mul_comm]

private theorem wired_pos {r m : ℕ} (x : Finset (Fin r × Fin m)) (f : Fin r → Fin m) :
    ∃ s : Finset ((Fin r × Fin m) × Fin 5), s.card = 4*r ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → wired x (transversal f) i j := by
  classical
  let L : Finset (Fin 5) := {0,1,2,4}
  refine ⟨transversal f ×ˢ L, ?_, ?_⟩
  · have h : L.card = 4 := by decide
    simp [transversal_card,h,Nat.mul_comm]
  intro i hi j hj hne
  obtain ⟨hif,hil⟩ := Finset.mem_product.mp hi
  obtain ⟨hjf,hjl⟩ := Finset.mem_product.mp hj
  by_cases h : i.1.1 = j.1.1
  · right
    obtain ⟨u,_,hu⟩ := Finset.mem_image.mp hif
    obtain ⟨v,_,hv⟩ := Finset.mem_image.mp hjf
    have e : u = v := (congrArg Prod.fst hu).trans (h.trans (congrArg Prod.fst hv).symm)
    subst v
    refine ⟨hu.symm.trans hv,?_⟩
    simpa [mode,hif] using local_pos _ hil _ hjl (fun h => hne (Prod.ext (hu.symm.trans hv) h))
  · exact Or.inl h

private theorem pentagon_cap {n : ℕ} (s : Finset (Fin n × Fin 5))
    (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → i.1 ≠ j.1 ∨ adjacent i.2 j.2) :
    s.card ≤ 2*n := by
  classical
  have h5 : ∀ t : Finset (Fin 5), (∀ i ∈ t, ∀ j ∈ t, i ≠ j →
      j = i + 1 ∨ i = j + 1) → t.card ≤ 2 := by decide
  apply (Finset.card_le_mul_card_image_of_maps_to (t := Finset.univ) (f := Prod.fst)
    (fun _ _ => Finset.mem_univ _) 2 ?_).trans_eq (by simp)
  intro u _
  let F := s.filter (fun i => i.1 = u)
  let L := F.image Prod.snd
  have he : L.card = F.card := Finset.card_image_of_injOn (fun i hi j hj e =>
    Prod.ext ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm) e)
  change F.card ≤ 2
  rw [← he]
  apply h5
  intro i hi j hj hn
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hj
  exact (hs a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
    (fun e => hn (congrArg Prod.snd e))).resolve_left (not_not.mpr
    ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm))

private def parts := {i : Fin 4 × Fin 4 // i.1 < i.2}

private def padEdge {L : ℕ} (t : parts × Fin L × Fin L) : Finset (Fin 4 × Fin L) :=
  {(t.1.1.1,t.2.1),(t.1.1.2,t.2.2)}

private theorem padInj {L : ℕ} : Function.Injective (@padEdge L) := by
  rintro ⟨⟨⟨a,b⟩,hab⟩,i,j⟩ ⟨⟨⟨c,d⟩,hcd⟩,u,v⟩ e
  change ({(a,i),(b,j)} : Finset _) = {(c,u),(d,v)} at e
  have h₁ : (a,i) = (c,u) ∨ (a,i) = (d,v) := by
    have h : (a,i) ∈ ({(c,u),(d,v)} : Finset _) := e ▸ Finset.mem_insert_self _ _
    simpa using h
  have h₂ : (b,j) = (c,u) ∨ (b,j) = (d,v) := by
    have h : (b,j) ∈ ({(c,u),(d,v)} : Finset _) := e ▸ (by simp)
    simpa using h
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h₁ <;> obtain ⟨rfl,rfl⟩ := Prod.mk.inj h₂ <;>
    first | rfl | exact False.elim (lt_irrefl _ hab) | exact False.elim (lt_asymm hab hcd)

private def liftEdges {A V : Type*} (f : A ↪ V) (g : Finset (Finset A)) : Finset (Finset V) :=
  g.map (Finset.mapEmbedding f).toEmbedding

private theorem lift_pair {A V : Type*} [DecidableEq A] [DecidableEq V] (f : A ↪ V)
    (g : Finset (Finset A)) (i j : A) :
    ({f i,f j} : Finset V) ∈ liftEdges f g ↔ ({i,j} : Finset A) ∈ g := by
  simpa [liftEdges] using Finset.mem_map' (Finset.mapEmbedding f).toEmbedding (a := {i,j}) (s := g)

private theorem pad_available {L n : ℕ} (hn : n ≤ 6*L^2) :
    ∃ H : Finset (Finset (Fin 4 × Fin L)), H.card = n ∧
      (∀ e ∈ H, e.card = 2) ∧
      ∀ i j : Fin 4 × Fin L, {i,j} ∈ H → i.1 ≠ j.1 := by
  classical
  let : Fintype parts := inferInstanceAs (Fintype {i : Fin 4 × Fin 4 // i.1 < i.2})
  have hc : Fintype.card parts = 6 := by decide
  let S := Finset.univ.image (@padEdge L)
  have he : S.card = 6*L^2 := by simp [S,Finset.card_image_of_injective _ padInj,hc,sq]
  obtain ⟨H,hH,hn'⟩ := Finset.exists_subset_card_eq (s := S) (hn.trans_eq he.symm)
  refine ⟨H,hn',?_,?_⟩
  · intro e h
    obtain ⟨⟨⟨⟨a,b⟩,hab⟩,i,j⟩,_,rfl⟩ := Finset.mem_image.mp (hH h)
    exact Finset.card_pair (fun e => hab.ne (congrArg Prod.fst e))
  intro i j hij hsame
  obtain ⟨⟨⟨⟨a,b⟩,hab⟩,u,v⟩,_,he⟩ := Finset.mem_image.mp (hH hij)
  have hcolor (z : Fin 4 × Fin L) (hz : z ∈ ({i,j} : Finset _)) : z.1 = j.1 := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp_all
  have ha : a = j.1 := hcolor (a,u) (he ▸ Finset.mem_insert_self _ _)
  have hb : b = j.1 := hcolor (b,v) (he ▸ (by simp [padEdge]))
  exact hab.ne (ha.trans hb.symm)

private theorem pair_condition {V : Type*} [DecidableEq V] (s : Finset V) (g : Finset (Finset V)) :
    s.powersetCard 2 ⊆ g ↔ ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ({i,j} : Finset V) ∈ g := by
  constructor
  · intro h i hi j hj hne
    exact h (Finset.mem_powersetCard.mpr ⟨Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj),Finset.card_pair hne⟩)
  · intro h e he
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp he
    obtain ⟨i,j,hn,rfl⟩ := Finset.card_eq_two.mp hc
    exact h _ (hs (by simp)) _ (hs (by simp)) hn

private theorem split_clique {A B : Type*} [DecidableEq A] [DecidableEq B]
    (G : Finset (Finset A)) (H : Finset (Finset B)) (k : ℕ) (hk : 1 < k)
    (s : Finset (A ⊕ B)) (hs : s.card = k)
    (h : s.powersetCard 2 ⊆ liftEdges Function.Embedding.inl G ∪ liftEdges Function.Embedding.inr H) :
    (∃ t : Finset A, t.card = k ∧ t.powersetCard 2 ⊆ G) ∨
    (∃ t : Finset B, t.card = k ∧ t.powersetCard 2 ⊆ H) := by
  classical
  have hne : s.Nonempty := Finset.card_pos.mp (by omega)
  have mixed (a : A) (b : B) (ha : Sum.inl a ∈ s) (hb : Sum.inr b ∈ s) : False := by
    have hh := (pair_condition ..).mp h _ ha _ hb (by simp)
    rcases Finset.mem_union.mp hh with he | he
    · obtain ⟨e,_,he⟩ := Finset.mem_map.mp he
      simp only [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply] at he
      have hz : (Sum.inr b : A ⊕ B) ∈ e.map Function.Embedding.inl := he.symm ▸ (by simp)
      simp at hz
    · obtain ⟨e,_,he⟩ := Finset.mem_map.mp he
      simp only [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply] at he
      have hz : (Sum.inl a : A ⊕ B) ∈ e.map Function.Embedding.inr := he.symm ▸ (by simp)
      simp at hz
  obtain ⟨z,hz⟩ := hne
  cases z with
  | inl a =>
    left
    let t := s.preimage Sum.inl Sum.inl_injective.injOn
    have ht : t.map Function.Embedding.inl = s := by
      ext z
      cases z with
      | inl u => simp [t]
      | inr b => simp; exact mixed a b hz
    refine ⟨t,by rw [← ht, Finset.card_map] at hs; exact hs,?_⟩
    apply (pair_condition ..).mpr
    intro i hi j hj hn
    have hh := (pair_condition ..).mp h (Sum.inl i) (Finset.mem_preimage.mp hi) (Sum.inl j)
      (Finset.mem_preimage.mp hj) (fun he => hn (Sum.inl.inj he))
    rcases Finset.mem_union.mp hh with he | he
    · exact (lift_pair Function.Embedding.inl G i j).mp he
    · obtain ⟨e,_,he⟩ := Finset.mem_map.mp he
      simp only [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply] at he
      have hf : (Sum.inl i : A ⊕ B) ∈ e.map Function.Embedding.inr := he.symm ▸ (by simp)
      simp at hf
  | inr b =>
    right
    let t := s.preimage Sum.inr Sum.inr_injective.injOn
    have ht : t.map Function.Embedding.inr = s := by
      ext z
      cases z with
      | inr u => simp [t]
      | inl a => simp; exact fun ha => mixed a b ha hz
    refine ⟨t,by rw [← ht, Finset.card_map] at hs; exact hs,?_⟩
    apply (pair_condition ..).mpr
    intro i hi j hj hn
    have hh := (pair_condition ..).mp h (Sum.inr i) (Finset.mem_preimage.mp hi) (Sum.inr j)
      (Finset.mem_preimage.mp hj) (fun he => hn (Sum.inr.inj he))
    rcases Finset.mem_union.mp hh with he | he
    · obtain ⟨e,_,he⟩ := Finset.mem_map.mp he
      simp only [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply] at he
      have hf : (Sum.inr i : A ⊕ B) ∈ e.map Function.Embedding.inl := he.symm ▸ (by simp)
      simp at hf
    · exact (lift_pair Function.Embedding.inr H i j).mp he

private noncomputable def edgesOf {A : Type*} [Fintype A] [DecidableEq A] (R : A → A → Prop) :
    Finset (Finset A) := by
  classical
  exact ((Finset.univ : Finset A).powersetCard 2).filter fun e =>
    ∀ i ∈ e, ∀ j ∈ e, i ≠ j → R i j

private theorem mem_edgesOf {A : Type*} [Fintype A] [DecidableEq A] (R : A → A → Prop)
    (sym : ∀ i j, R i j → R j i) (i j : A) (hn : i ≠ j) :
    ({i,j} : Finset A) ∈ edgesOf R ↔ R i j := by
  classical
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2 i (by simp) j (by simp) hn
  · intro h
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,Finset.card_pair hn⟩,?_⟩
    intro a ha b hb hab
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first | contradiction | exact h | exact sym _ _ h

private def cell {Q : Type*} (q : Q) : Fin 5 ↪ Q × Fin 5 := ⟨fun z => (q,z), fun _ _ h => congrArg Prod.snd h⟩

private def switched {Q : Type*} (q : Q) (z : Fin 3) := liftEdges (cell q) (vars5 z)

private def baseRel {r m : ℕ} (i j : (Fin r × Fin m) × Fin 5) :=
  i.1.1 ≠ j.1.1 ∨ i.1 = j.1 ∧ ({i.2,j.2} : Finset (Fin 5)) ∈ common5

private theorem baseSym {r m : ℕ} (i j : (Fin r × Fin m) × Fin 5) :
    baseRel i j → baseRel j i := by
  unfold baseRel
  rw [Finset.pair_comm j.2 i.2]
  tauto

private theorem switch_match {Q : Type*} [DecidableEq Q] (q : Q) (z : Fin 3) (i j : Q × Fin 5) :
    ({i,j} : Finset _) ∈ switched q z ↔ i.1 = q ∧ j.1 = q ∧ {i.2,j.2} ∈ vars5 z := by
  obtain ⟨a,i⟩ := i
  obtain ⟨b,j⟩ := j
  constructor
  · intro h
    obtain ⟨e,he,eq⟩ := Finset.mem_map.mp h
    change e.map (cell q) = {(a,i),(b,j)} at eq
    have fixed (t : Q × Fin 5) (ht : t ∈ ({(a,i),(b,j)} : Finset _)) : t.1 = q := by
      rw [← eq] at ht
      obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp ht
      rfl
    obtain rfl : a = q := fixed (a,i) (by simp)
    obtain rfl : b = a := fixed (b,j) (by simp)
    exact ⟨rfl,rfl,(lift_pair (cell b) (vars5 z) i j).mp h⟩
  · rintro ⟨rfl,rfl,h⟩
    exact (lift_pair (cell _) (vars5 z) i j).mpr h

private noncomputable def activeGraph {r m : ℕ} (x p : Finset (Fin r × Fin m)) :=
  graphInput (edgesOf (@baseRel r m)) (fun q => switched q 0)
    (fun q => switched q 1) (fun q => switched q 2) x p

private theorem active_eq {r m : ℕ} (x p : Finset (Fin r × Fin m)) :
    activeGraph x p = edgesOf (@baseRel r m) ∪ Finset.univ.biUnion (fun q => switched q (mode x p q)) := by
  unfold activeGraph graphInput
  congr 1
  apply Finset.biUnion_congr rfl
  intro q _
  unfold mode
  split_ifs <;> rfl

private theorem active_edge {r m : ℕ} (x p : Finset (Fin r × Fin m)) (i j : (Fin r × Fin m) × Fin 5)
    (hne : i ≠ j) : ({i,j} : Finset _) ∈ activeGraph x p ↔ wired x p i j := by
  classical
  rw [active_eq,Finset.mem_union,mem_edgesOf _ baseSym _ _ hne]
  simp only [Finset.mem_biUnion,Finset.mem_univ,true_and,switch_match]
  unfold wired baseRel
  rw [Finset.mem_union]
  constructor
  · rintro ((h | ⟨h,hh⟩) | ⟨q,h1,h2,h3⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h,Or.inl hh⟩
    · exact Or.inr ⟨h1.trans h2.symm,Or.inr (h1 ▸ h3)⟩
  · rintro (h | ⟨h,h1 | h2⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨h,h1⟩)
    · exact Or.inr ⟨_,rfl,h.symm,h2⟩

private theorem active_card {r m : ℕ} (x p : Finset (Fin r × Fin m)) :
    (activeGraph x p).card = (edgesOf (@baseRel r m)).card + r*m*2 := by
  classical
  let A := @baseRel r m
  let V (q : Fin r × Fin m) := switched q (mode x p q)
  have hs : ∀ z : Fin 3, ∀ e ∈ vars5 z, e.card = 2 ∧ e ∉ common5 := by decide
  have witness (q : Fin r × Fin m) {e} (he : e ∈ V q) :
      ∃ i j : Fin 5, i ≠ j ∧ e = {(q,i),(q,j)} ∧ ({i,j} : Finset _) ∉ common5 := by
    obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp he
    obtain ⟨h₂,hn⟩ := hs _ _ ht
    obtain ⟨i,j,ne,rfl⟩ := Finset.card_eq_two.mp h₂
    exact ⟨i,j,ne,by simp; rfl,hn⟩
  have dis : Disjoint (edgesOf A) (Finset.univ.biUnion V) := by
    apply Finset.disjoint_left.mpr
    intro e he h
    obtain ⟨q,_,hq⟩ := Finset.mem_biUnion.mp h
    obtain ⟨i,j,ne,rfl,hn⟩ := witness q hq
    have h' := (mem_edgesOf A baseSym _ _ (fun h => ne (Prod.mk.inj h).2)).mp he
    exact hn ((h'.resolve_left (fun h => h rfl)).2)
  have dis' : (↑(Finset.univ : Finset (Fin r × Fin m)) : Set _).PairwiseDisjoint V := by
    intro q _ t _ hn
    apply Finset.disjoint_left.mpr
    intro e he ht
    obtain ⟨i,j,_,rfl,_⟩ := witness q he
    exact hn ((switch_match ..).mp ht).1
  rw [active_eq,Finset.card_union_of_disjoint dis,Finset.card_biUnion dis']
  have hh : ∀ z : Fin 3, (vars5 z).card = 2 := by decide
  simp [V,switched,liftEdges,hh,A]

private theorem sizes (r : ℕ) (hr : 64 ≤ r) :
    let k := 4*r
    let v := 80*k^4
    let A := r*(512*r^2)*5
    let B := (2*r-1)*5
    let L := 18*k^4
    A+B+4*L ≤ v ∧ A.choose 2 + B.choose 2 ≤ v.choose 2 / 2 ∧
      v.choose 2 / 2 ≤ 6*L^2 ∧ k^2 ≤ 5*(2*r-1)^2 := by
  dsimp
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hr
  have hb : 2*(64+d)-1 = 127+2*d := by omega
  rw [hb]
  let N := 80*(4*(64+d))^4
  let A := (64+d)*(512*(64+d)^2)*5
  let B := (127+2*d)*5
  let L := 18*(4*(64+d))^4
  have hn : N-1+1=N := by
    have hpos : 0 < N := by dsimp [N]; positivity
    omega
  have hN : N - 1 ≤ N := Nat.sub_le .. 
  have hn2 : N*(N-1)+N = N^2 := by rw [sq, ← Nat.mul_add_one,hn]
  have hroom : 4*(A*A+B*B)+N ≤ N^2 := by
    dsimp [A,B,N]
    ring_nf
    omega
  have hpad : N^2 ≤ 24*L^2 := by
    dsimp [N,L]
    ring_nf
    omega
  change A+B+4*L ≤ N ∧ A.choose 2+B.choose 2 ≤ N.choose 2 / 2 ∧
    N.choose 2 / 2 ≤ 6*L^2 ∧ (4*(64+d))^2 ≤ 5*(127+2*d)^2
  simp only [Nat.choose_two_right]
  refine ⟨?_,?_,?_,?_⟩
  · dsimp [A,B,L,N]; ring_nf; omega
  · have h₁ := Nat.mul_le_mul_left A (Nat.sub_le A 1)
    have h₂ := Nat.mul_le_mul_left B (Nat.sub_le B 1)
    omega
  · omega
  · ring_nf; omega

private theorem active_typed {r m : ℕ} (x p : Finset (Fin r × Fin m)) :
    activeGraph x p ⊆ (Finset.univ : Finset ((Fin r × Fin m) × Fin 5)).powersetCard 2 := by
  classical
  rw [active_eq]
  intro e he
  rcases Finset.mem_union.mp he with h | h
  · unfold edgesOf at h
    grind
  obtain ⟨q,_,hq⟩ := Finset.mem_biUnion.mp h
  obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp hq
  have hs : ∀ z : Fin 3, ∀ e ∈ vars5 z, e.card = 2 := by decide
  exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,(Finset.card_map _).trans (hs _ _ ht)⟩

private theorem restricted_union {E F Q : Type*} [DecidableEq E] [DecidableEq F] [Fintype Q] [DecidableEq Q]
    (f : E ↪ F) (fixed : Finset E) (H : Finset F) (lo hi both : Q → Finset E)
    (x p : Finset Q) :
    (graphInput fixed lo hi both x p).map f ∪ H =
      graphInput (fixed.map f ∪ H) (fun q => (lo q).map f) (fun q => (hi q).map f)
        (fun q => (both q).map f) x p := by
  classical
  ext e
  simp only [graphInput,Finset.mem_union,Finset.mem_map,Finset.mem_biUnion,Finset.mem_univ,true_and]
  constructor
  · rintro (⟨u,hu,rfl⟩ | hh)
    · rcases hu with hu | ⟨q,hq⟩
      · exact Or.inl (Or.inl ⟨u,hu,rfl⟩)
      · right; refine ⟨q,?_⟩
        split_ifs at hq ⊢ <;> exact Finset.mem_map.mpr ⟨u,hq,rfl⟩
    · exact Or.inl (Or.inr hh)
  · rintro ((⟨u,hu,rfl⟩ | hh) | ⟨q,hq⟩)
    · exact Or.inl ⟨_,Or.inl hu,rfl⟩
    · exact Or.inr hh
    · left
      split_ifs at hq <;> obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hq <;>
        refine ⟨u,Or.inr ⟨q,?_⟩,rfl⟩ <;> split_ifs <;> assumption

private theorem active_positive {r m : ℕ} (x : Finset (Fin r × Fin m)) (f : Fin r → Fin m) :
    ∃ s ∈ (Finset.univ : Finset ((Fin r × Fin m) × Fin 5)).powersetCard (4*r),
      s.powersetCard 2 ⊆ activeGraph x (transversal f) := by
  obtain ⟨s,hs,h⟩ := wired_pos x f
  exact ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hs⟩,
    (pair_condition ..).mpr (fun i hi j hj hn => (active_edge _ _ _ _ hn).mpr (h i hi j hj hn))⟩

private theorem active_negative {r m : ℕ} (x p : Finset (Fin r × Fin m)) (hp : p.card < r)
    (s : Finset ((Fin r × Fin m) × Fin 5)) (hs : s.powersetCard 2 ⊆ activeGraph x p) :
    s.card < 4*r := wired_cap x p hp s fun i hi j hj hn =>
  (active_edge _ _ _ _ hn).mp ((pair_condition ..).mp hs i hi j hj hn)

private def cycleRel {n : ℕ} (i j : Fin n × Fin 5) := i.1 ≠ j.1 ∨ adjacent i.2 j.2

private theorem cycleSym {n : ℕ} (i j : Fin n × Fin 5) : cycleRel i j → cycleRel j i := by
  unfold cycleRel adjacent
  tauto

private theorem cycle_negative {r : ℕ} (hr : 0 < r) (s : Finset (Fin (2*r-1) × Fin 5))
    (hs : s.powersetCard 2 ⊆ edgesOf cycleRel) : s.card < 4*r := by
  have := pentagon_cap s (fun i hi j hj hn => (mem_edgesOf cycleRel cycleSym _ _ hn).mp
    ((pair_condition ..).mp hs i hi j hj hn))
  omega

private theorem pad_negative {L : ℕ} (H : Finset (Finset (Fin 4 × Fin L)))
    (h : ∀ i j : Fin 4 × Fin L, {i,j} ∈ H → i.1 ≠ j.1)
    (s : Finset (Fin 4 × Fin L)) (hs : s.powersetCard 2 ⊆ H) : s.card ≤ 4 := by
  have hi : Set.InjOn Prod.fst (↑s : Set (Fin 4 × Fin L)) := by
    intro i hi j hj he
    by_contra hn
    exact h _ _ ((pair_condition ..).mp hs _ hi _ hj hn) he
  simpa using Finset.card_le_card_of_injOn (t := Finset.univ) Prod.fst
    (fun _ _ => Finset.mem_univ _) hi

private theorem union_count {A B : Type*} [DecidableEq A] [DecidableEq B]
    (G : Finset (Finset A)) (H : Finset (Finset B)) (hg : ∀ e ∈ G, e.Nonempty) :
    (liftEdges Function.Embedding.inl G ∪ liftEdges Function.Embedding.inr H).card = G.card + H.card := by
  classical
  rw [Finset.card_union_of_disjoint]
  · simp [liftEdges]
  apply Finset.disjoint_left.mpr
  intro e he h
  obtain ⟨u,hu,eu⟩ := Finset.mem_map.mp he
  obtain ⟨v,_,ev⟩ := Finset.mem_map.mp h
  obtain ⟨i,hi⟩ := hg _ hu
  have eq : u.map Function.Embedding.inl = v.map Function.Embedding.inr := eu.trans ev.symm
  have hh : (Sum.inl i : A ⊕ B) ∈ u.map Function.Embedding.inl := Finset.mem_map.mpr ⟨i,hi,rfl⟩
  rw [eq] at hh
  simp at hh


private def sumGraph {A B : Type*} [DecidableEq A] [DecidableEq B]
    (G : Finset (Finset A)) (H : Finset (Finset B)) : Finset (Finset (A ⊕ B)) :=
  liftEdges Function.Embedding.inl G ∪ liftEdges Function.Embedding.inr H

private theorem lift_typed {A B : Type*} (f : A ↪ B) (G : Finset (Finset A))
    (h : ∀ e ∈ G, e.card = 2) : ∀ e ∈ liftEdges f G, e.card = 2 := by
  intro e he
  obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp he
  exact (Finset.card_map _).trans (h _ hu)

private theorem sum_typed {A B : Type*} [DecidableEq A] [DecidableEq B]
    (G : Finset (Finset A)) (H : Finset (Finset B))
    (hg : ∀ e ∈ G, e.card = 2) (hh : ∀ e ∈ H, e.card = 2) :
    ∀ e ∈ sumGraph G H, e.card = 2 := by
  intro e he
  rcases Finset.mem_union.mp he with h | h
  · exact lift_typed _ _ hg _ h
  · exact lift_typed _ _ hh _ h

private theorem pull_clique {A B : Type*} [DecidableEq A] [DecidableEq B]
    (f : A ↪ B) (G : Finset (Finset A)) (s : Finset B) (hs : 1 < s.card)
    (hh : s.powersetCard 2 ⊆ liftEdges f G) :
    ∃ t : Finset A, t.card = s.card ∧ t.powersetCard 2 ⊆ G := by
  classical
  let t := s.preimage f f.injective.injOn
  have ht : t.map f = s := by
    ext i
    constructor
    · intro hi
      obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hi
      exact Finset.mem_preimage.mp hu
    · intro hi
      obtain ⟨j,hj,hji⟩ := Finset.exists_mem_ne hs i
      obtain ⟨e,_,he⟩ := Finset.mem_map.mp ((pair_condition ..).mp hh i hi j hj hji.symm)
      change e.map f = {i,j} at he
      have hm : i ∈ e.map f := by rw [he]; exact Finset.mem_insert_self _ _
      obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hm
      exact Finset.mem_map.mpr ⟨u,Finset.mem_preimage.mpr hi,rfl⟩
  rw [← ht, Finset.powersetCard_map] at hh
  exact ⟨t,by rw [← ht, Finset.card_map],Finset.map_subset_map.mp hh⟩

private abbrev Vertices (r m n L : ℕ) :=
  ((Fin r × Fin m) × Fin 5) ⊕ ((Fin n × Fin 5) ⊕ (Fin 4 × Fin L))

private theorem assembly (r a b : ℕ) (hr : 64 ≤ r) :
let k := 4*r
let v := 80*k^4
let U := (Finset.univ : Finset (Fin v)).powersetCard 2
let layer := U.powersetCard (v.choose 2/2)
let clique := fun g : Finset (Finset (Fin v)) =>
  ∃ S ∈ (Finset.univ : Finset (Fin v)).powersetCard k, S.powersetCard 2 ⊆ g
let low := fun g : Finset (Finset (Fin v)) =>
  ∃ t : ℝ, t < (k : ℝ) ∧ ∃ d : ℕ, ∃ c : Fin d, ∃ x : Fin v → Fin d → ℝ,
    (∀ i, x i c = 1) ∧
    (∀ i j, i ≠ j → ({i,j} : Finset (Fin v)) ∈ g →
      (Finset.univ.sum fun z => x i z * x j z) = 0) ∧
    (∀ i, (Finset.univ.sum fun z => x i z * x i z) ≤ t)
∀ bank : Fin a → Fin b → Finset (Finset (Fin v)),
let accepts := fun g : Finset (Finset (Fin v)) => ∃ i, ∀ j, ¬ Disjoint g (bank i j)
(∀ i j, bank i j ⊆ U) →
(∀ g ∈ layer, clique g → accepts g) →
(∀ g ∈ layer, ¬ low g → ¬ clique g → ¬ accepts g) →
2^k < a ∨ 2^k < b := by
  dsimp only
  intro bank _ pos neg
  let k := 4*r
  let v := 80*k^4
  let m := 512*r^2
  let n := 2*r-1
  let L := 18*k^4
  obtain ⟨room,small,large,theta⟩ := sizes r hr
  have hroom : Fintype.card (Vertices r m n L) ≤ v := by
    simpa only [Vertices,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,← Nat.add_assoc] using room
  let F : (Vertices r m n L) ↪ Fin v := (Fintype.equivFin (Vertices r m n L)).toEmbedding.trans (Fin.castLEEmb hroom)
  let cyc := edgesOf (@cycleRel n)
  have ct : cyc ⊆ (Finset.univ : Finset (Fin n × Fin 5)).powersetCard 2 := by
    classical
    exact Finset.filter_subset _ _
  have ct' (e) (he : e ∈ cyc) : e.card = 2 := (Finset.mem_powersetCard.mp (ct he)).2
  let activeSize := (edgesOf (@baseRel r m)).card + r*m*2
  have ac (x p : Finset (Fin r × Fin m)) : (activeGraph x p).card = activeSize := active_card x p
  have at' (x p : Finset (Fin r × Fin m)) (e) (he : e ∈ activeGraph x p) : e.card = 2 :=
    (Finset.mem_powersetCard.mp (active_typed _ _ he)).2
  have acBound : activeSize ≤ (r*m*5).choose 2 := by
    rw [← ac ∅ ∅]
    simpa only [Finset.card_powersetCard,Finset.card_univ,Fintype.card_prod,Fintype.card_fin]
      using Finset.card_le_card (active_typed (r := r) (m := m) ∅ ∅)
  have cyBound : cyc.card ≤ (n*5).choose 2 := by
    simpa only [Finset.card_powersetCard,Finset.card_univ,Fintype.card_prod,Fintype.card_fin]
      using Finset.card_le_card ct
  have total : activeSize + cyc.card ≤ v.choose 2 / 2 := (Nat.add_le_add acBound cyBound).trans small
  let count := v.choose 2 / 2 - (activeSize + cyc.card)
  obtain ⟨pad,hpad,pt,pc⟩ := pad_available (L := L) (n := count) ((Nat.sub_le ..).trans large)
  let rest := sumGraph cyc pad
  let G (x p : Finset (Fin r × Fin m)) := liftEdges F (sumGraph (activeGraph x p) rest)
  have rc : rest.card = cyc.card + count := by
    rw [← hpad]
    exact union_count _ _ (fun e he => Finset.card_pos.mp (by rw [ct' _ he]; decide))
  have layerOk (x p : Finset (Fin r × Fin m)) : G x p ∈ ((Finset.univ : Finset (Fin v)).powersetCard 2).powersetCard
      (v.choose 2 / 2) := by
    apply Finset.mem_powersetCard.mpr
    constructor
    · intro e he
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,lift_typed _ _
        (sum_typed _ _ (at' x p) (sum_typed _ _ ct' pt)) _ he⟩
    · change ((sumGraph (activeGraph x p) rest).map _).card = _
      rw [Finset.card_map, sumGraph, union_count _ _ (fun e he => Finset.card_pos.mp (by rw [at' _ _ _ he]; decide)), ac, rc]
      dsimp only [count]
      omega
  let l : ((Fin r × Fin m) × Fin 5) ↪ (Vertices r m n L) := Function.Embedding.inl
  let eA := (Finset.mapEmbedding l).toEmbedding.trans (Finset.mapEmbedding F).toEmbedding
  let extra := liftEdges F (liftEdges (Function.Embedding.inr : ((Fin n × Fin 5) ⊕ (Fin 4 × Fin L)) ↪ (Vertices r m n L)) rest)
  let fixed := (edgesOf (@baseRel r m)).map eA ∪ extra
  let sw (z : Fin 3) (q : (Fin r × Fin m)) := (switched q z).map eA
  have form (x p : Finset (Fin r × Fin m)) : G x p = graphInput fixed (sw 0) (sw 1) (sw 2) x p := by
    dsimp only [G,sumGraph,liftEdges]
    rw [@Finset.map_union _ _ Finset.decidableEq Finset.decidableEq,Finset.map_map]
    exact restricted_union eA _ extra _ _ _ x p
  have hs (q : (Fin r × Fin m)) : sw 2 q ⊆ sw 0 q ∪ sw 1 q := by
    have h : vars5 2 ⊆ vars5 0 ∪ vars5 1 := by decide
    unfold sw switched liftEdges
    rw [← Finset.map_union,← Finset.map_union]
    exact Finset.map_subset_map.mpr (Finset.map_subset_map.mpr h)
  apply separated r a b hr bank fixed (sw 0) (sw 1) (sw 2) hs
  · intro x f
    rw [← form]
    apply pos _ (layerOk ..)
    obtain ⟨s,hsc,hs'⟩ := active_positive x f
    refine ⟨(s.map l).map F,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,?_⟩,?_⟩
    · simpa only [Finset.card_map] using (Finset.mem_powersetCard.mp hsc).2
    rw [Finset.powersetCard_map,Finset.powersetCard_map]
    apply Finset.map_subset_map.mpr
    unfold sumGraph
    exact (Finset.map_subset_map.mpr hs').trans (@Finset.subset_union_left _ Finset.decidableEq _ _)
  · intro x p hp
    rw [← form]
    have hnlow := theta_obstruction k n (by dsimp [n]; omega) theta (G x p)
      (((Function.Embedding.inl : (Fin n × Fin 5) ↪ (Fin n × Fin 5) ⊕ (Fin 4 × Fin L)).trans (Function.Embedding.inr : (Fin n × Fin 5) ⊕ (Fin 4 × Fin L) ↪ (Vertices r m n L))).trans F) (by
        intro i j hij
        apply (lift_pair F _ _ _).mpr
        unfold sumGraph
        apply @Finset.mem_union_right _ Finset.decidableEq
        apply (lift_pair Function.Embedding.inr _ _ _).mpr
        dsimp only [rest,sumGraph]
        apply @Finset.mem_union_left _ Finset.decidableEq
        apply (lift_pair Function.Embedding.inl _ _ _).mpr
        apply (mem_edgesOf cycleRel cycleSym i j _).mpr hij
        rintro rfl
        exact hij.elim (fun h => h rfl) (fun h => adjacent_ne _ _ h rfl))
    have hn := neg _ (layerOk x p) hnlow (by
      rintro ⟨s,hsc,hsg⟩
      have sc := (Finset.mem_powersetCard.mp hsc).2
      obtain ⟨t,ht,htg⟩ := pull_clique F _ s (by omega) hsg
      rcases split_clique _ _ (4*r) (by omega) t (ht.trans sc) htg with ⟨w,hw,hg⟩ | ⟨w,hw,hg⟩
      · have := active_negative x p hp w hg
        omega
      rcases split_clique _ _ (4*r) (by omega) w hw hg with ⟨u,hu,hu'⟩ | ⟨u,hu,hu'⟩
      · have := cycle_negative (r := r) (by omega) u hu'
        omega
      · have := pad_negative pad pc u hu'
        omega)
    push Not at hn
    exact hn

end PEqualNP.Outside.L_clb_289

theorem PEqualNP.Outside.L_clb_289 : ∀ (u a b : ℕ),
let k := 2^(u+8)
let v := 80*k^4
let U := (Finset.univ : Finset (Fin v)).powersetCard 2
let layer := U.powersetCard (v.choose 2/2)
let clique := fun g : Finset (Finset (Fin v)) =>
  ∃ S ∈ (Finset.univ : Finset (Fin v)).powersetCard k, S.powersetCard 2 ⊆ g
let low := fun g : Finset (Finset (Fin v)) =>
  ∃ t : ℝ, t < (k : ℝ) ∧ ∃ d : ℕ, ∃ c : Fin d, ∃ x : Fin v → Fin d → ℝ,
    (∀ i, x i c = 1) ∧
    (∀ i j, i ≠ j → ({i,j} : Finset (Fin v)) ∈ g →
      (Finset.univ.sum fun z => x i z * x j z) = 0) ∧
    (∀ i, (Finset.univ.sum fun z => x i z * x i z) ≤ t)
∀ bank : Fin a → Fin b → Finset (Finset (Fin v)),
let accepts := fun g : Finset (Finset (Fin v)) => ∃ i, ∀ j, ¬ Disjoint g (bank i j)
(∀ i j, bank i j ⊆ U) →
(∀ g ∈ layer, clique g → accepts g) →
(∀ g ∈ layer, ¬ low g → ¬ clique g → ¬ accepts g) →
2^k < a ∨ 2^k < b := by
  intro u a b
  let r := 2^(u+6)
  have hr : 64 ≤ r := by
    dsimp [r]
    rw [pow_add]
    have h : 0 < (2:ℕ)^u := by positivity
    norm_num
    omega
  have hk : (2:ℕ)^(u+8) = 4*r := by
    change (2:ℕ)^((u+6)+2) = 4*r
    rw [pow_add]
    change r * 4 = 4*r
    ring
  dsimp only
  rw [hk]
  exact PEqualNP.Outside.L_clb_289.assembly r a b hr
