import Mathlib.Combinatorics.Hall.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_716

open Finset

private abbrev Bits (n : ℕ) := Fin n → Bool

private def Owned {X Y : Type} {n : ℕ} (τ : X → Y → Bits n) :=
  ∀ t : Fin n, ∀ w : Bits n,
    (∀ x y y', (∀ u < t, τ x y u = w u) → (∀ u < t, τ x y' u = w u) →
      τ x y t = τ x y' t) ∨
    (∀ x x' y, (∀ u < t, τ x y u = w u) → (∀ u < t, τ x' y u = w u) →
      τ x y t = τ x' y t)

private def Sent {X Y A : Type} (n : ℕ) (a : X → Y → A) :=
  ∃ (τ : X → Y → Bits n) (o : Bits n → A), Owned τ ∧ ∀ x y, o (τ x y) = a x y

private theorem start {X Y : Type} : Sent 0 (fun (_ : X) (_ : Y) => ()) :=
  ⟨fun _ _ => Fin.elim0, fun _ => (), fun t => Fin.elim0 t, fun _ _ => rfl⟩

private theorem send {X Y A B : Type} [Fintype B] [Nonempty B] {n k : ℕ}
    {a : X → Y → A} (ha : Sent n a) (b : X → Y → B)
    (sz : Fintype.card B ≤ 2 ^ k)
    (side : (∃ f : X → A → B, ∀ x y, b x y = f x (a x y)) ∨
      (∃ f : Y → A → B, ∀ x y, b x y = f y (a x y))) :
    Sent (n+k) (fun x y => (a x y, b x y)) := by
  classical
  obtain ⟨τ, o, ho, he⟩ := ha
  have bound : Fintype.card B ≤ Fintype.card (Bits k) := by simpa [Bits] using sz
  let enc (v : B) : Bits k :=
    (Fintype.equivFin (Bits k)).symm (Fin.castLE bound (Fintype.equivFin B v))
  have inj : Function.Injective enc := by
    intro i j hij
    exact (Fintype.equivFin B).injective (Fin.ext (congrArg (fun z : Fin (Fintype.card (Bits k)) => z.val)
      ((Fintype.equivFin (Bits k)).symm.injective hij)))
  let tr (x : X) (y : Y) := Fin.append (τ x y) (enc (b x y))
  refine ⟨tr, fun w => (o (fun i => w (i.castAdd k)),
    Function.invFun enc (fun i => w (i.natAdd n))), ?_, ?_⟩
  · intro t
    induction t using Fin.addCases with
    | left t =>
      intro w
      have cut (x : X) (y : Y) (h : ∀ u < t.castAdd k, tr x y u = w u) :
          ∀ u < t, τ x y u = w (u.castAdd k) := by
        intro u hu
        simpa [tr] using h (u.castAdd k) hu
      rcases ho t (fun u => w (u.castAdd k)) with h | h
      · left
        intro x y y' h₁ h₂
        simpa [tr] using h x y y' (cut _ _ h₁) (cut _ _ h₂)
      · right
        intro x x' y h₁ h₂
        simpa [tr] using h x x' y (cut _ _ h₁) (cut _ _ h₂)
    | right t =>
      intro w
      have cut (x : X) (y : Y) (h : ∀ u < t.natAdd n, tr x y u = w u) :
          a x y = o (fun u => w (u.castAdd k)) := by
        rw [← he]
        congr 1
        funext u
        have hlt : u.castAdd k < t.natAdd n := by
          change u.val < n + t.val
          omega
        simpa [tr] using h (u.castAdd k) hlt
      rcases side with ⟨f, hf⟩ | ⟨f, hf⟩
      · left
        intro x y y' h₁ h₂
        simp only [tr, Fin.append_right, hf, cut _ _ h₁, cut _ _ h₂]
      · right
        intro x x' y h₁ h₂
        simp only [tr, Fin.append_right, hf, cut _ _ h₁, cut _ _ h₂]
  · intro x y
    simp only [tr, Fin.append_left, Fin.append_right, he,
      Function.leftInverse_invFun inj (b x y)]

private abbrev Row (m : ℕ) := Finset (Fin m)
private abbrev Edges (m : ℕ) := Finset (Fin m × Fin m)
private abbrev PM {m : ℕ} (x : Edges m) :=
  ∃ σ : Equiv.Perm (Fin m), ∀ k, (k, σ k) ∈ x

private noncomputable def matching {m : ℕ} (x : Edges m) : Equiv.Perm (Fin m) := by
  classical
  exact if h : PM x then h.choose else Equiv.refl _

private theorem matched {m : ℕ} {x : Edges m} (hx : PM x) (k : Fin m) :
    (k, matching x k) ∈ x := by
  simpa [matching, hx] using hx.choose_spec k

private def nbr {m : ℕ} (y : Edges m) (W : Row m) : Row m :=
  W.biUnion fun u => univ.filter fun c => (u,c) ∈ y

private theorem inNbr {m : ℕ} {y : Edges m} {W : Row m} {c : Fin m} :
    c ∈ nbr y W ↔ ∃ u ∈ W, (u,c) ∈ y := by simp [nbr]

private theorem deficient {m : ℕ} {y : Edges m} (hy : ¬ PM y) :
    ∃ W : Row m, (nbr y W).card < W.card := by
  by_contra! hn
  obtain ⟨f, hi, hf⟩ := (all_card_le_biUnion_card_iff_exists_injective _).mp hn
  exact hy ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi),
    fun k => (mem_filter.mp (hf k)).2⟩

private noncomputable def core {m : ℕ} (y : Edges m) : Row m := by
  classical
  exact univ.filter fun u => ∀ W : Row m, (nbr y W).card < W.card → u ∈ W

private theorem inCore {m : ℕ} {y : Edges m} {u : Fin m} :
    u ∈ core y ↔ ∀ W : Row m, (nbr y W).card < W.card → u ∈ W := by
  classical
  simp [core]

private def arc {m : ℕ} (σ : Equiv.Perm (Fin m)) (y : Edges m) (u v : Fin m) :=
  (u,σ v) ∈ y

private noncomputable def closure {m : ℕ} (σ : Equiv.Perm (Fin m)) (x : Edges m)
    (R : Row m) : Row m := by
  classical
  exact univ.filter fun v => ∃ r ∈ R, Relation.ReflTransGen (arc σ x) r v

private theorem inClosure {m : ℕ} {σ : Equiv.Perm (Fin m)} {x : Edges m} {R : Row m}
    {v : Fin m} : v ∈ closure σ x R ↔ ∃ r ∈ R, Relation.ReflTransGen (arc σ x) r v := by
  classical
  simp [closure]

private theorem tight {m : ℕ} {σ : Equiv.Perm (Fin m)} {y : Edges m} {t : Fin m}
    (diag : ∀ u ≠ t, (u,σ u) ∈ y) {W : Row m} (hw : (nbr y W).card < W.card) :
    t ∈ W ∧ (W.erase t).image σ = nbr y W := by
  have sub : (W.erase t).image σ ⊆ nbr y W := by
    intro c hc
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hc
    exact inNbr.mpr ⟨u, (mem_erase.mp hu).2, diag u (mem_erase.mp hu).1⟩
  have card := card_le_card sub
  rw [card_image_of_injective _ σ.injective] at card
  have ht : t ∈ W := by
    by_contra h
    rw [erase_eq_of_notMem h] at card
    omega
  refine ⟨ht, eq_of_subset_of_card_le sub ?_⟩
  rw [card_image_of_injective _ σ.injective, card_erase_of_mem ht]
  omega

private def small (m g : ℕ) : Finset (Row m) :=
  (range (g+3)).biUnion fun k => (univ : Row m).powersetCard k

private noncomputable def candidates {m : ℕ} (x : Edges m) (g : ℕ) :=
  (small m g).image (closure (matching x) x)

private theorem candidateBound {m g : ℕ} (x : Edges m) :
    (candidates x g).card ≤ (range (g+3)).sum (fun k => m.choose k) := by
  exact card_image_le.trans (card_biUnion_le.trans (by simp [card_powersetCard]))

private theorem witness {m g : ℕ} {x y : Edges m} (hx : PM x) (hy : ¬ PM y)
    (hxy : (x \ y).card = 1) (hs : y.card = x.card + g) :
    ∃ t : Fin m, (t, matching x t) ∈ x ∧ (t, matching x t) ∉ y ∧ t ∈ core y ∧
      ((core y).erase t).image (matching x) = nbr y (core y) ∧ core y ∈ candidates x g := by
  classical
  let σ := matching x
  have hex : ∃ t, (t, σ t) ∉ y := by
    by_contra! h
    exact hy ⟨σ,h⟩
  obtain ⟨t, ht⟩ := hex
  have htx : (t,σ t) ∈ x := matched hx t
  have single : x \ y = {(t,σ t)} := by
    obtain ⟨e, he⟩ := card_eq_one.mp hxy
    have h := mem_sdiff.mpr ⟨htx, ht⟩
    rw [he, mem_singleton] at h
    exact h ▸ he
  have delta {e} (he : e ∈ x) (hn : e ∉ y) : e = (t,σ t) := by
    have hh := mem_sdiff.mpr ⟨he,hn⟩
    rwa [single, mem_singleton] at hh
  have diag : ∀ u ≠ t, (u,σ u) ∈ y := by
    intro u hu
    by_contra hn
    exact hu (congrArg Prod.fst (delta (matched hx u) hn))
  let S := closure σ y {t}
  have reach (u : Fin m) : u ∈ S ↔ Relation.ReflTransGen (arc σ y) t u := by
    simp [S, inClosure]
  have ts : t ∈ S := (reach _).mpr .refl
  have hered {W : Row m} (hw : (nbr y W).card < W.card) {u v : Fin m}
      (hu : u ∈ W) (he : arc σ y u v) : v ∈ W.erase t := by
    have hc := inNbr.mpr ⟨u, hu, he⟩
    rw [← (tight diag hw).2] at hc
    obtain ⟨z, hz, heq⟩ := mem_image.mp hc
    exact σ.injective heq ▸ hz
  have least {W : Row m} (hw : (nbr y W).card < W.card) : S ⊆ W := by
    intro v hv
    have path := (reach _).mp hv
    clear hv
    induction path with
    | refl => exact (tight diag hw).1
    | tail _ he ih => exact (mem_erase.mp (hered hw ih he)).2
  have stable {u v} (hu : u ∈ S) (he : arc σ y u v) : v ∈ S :=
    (reach _).mpr (((reach _).mp hu).tail he)
  obtain ⟨W,hW⟩ := deficient hy
  have deficientS : (nbr y S).card < S.card := by
    have sub : nbr y S ⊆ (S.erase t).image σ := by
      intro c hc
      obtain ⟨u,hu,he⟩ := inNbr.mp hc
      have arcH : arc σ y u (σ.symm c) := by simpa [arc] using he
      exact mem_image.mpr ⟨σ.symm c, mem_erase.mpr
        ⟨(mem_erase.mp (hered hW (least hW hu) arcH)).1, stable hu arcH⟩, σ.apply_symm_apply c⟩
    have hc := card_le_card sub
    rw [card_image_of_injective _ σ.injective, card_erase_of_mem ts] at hc
    have hp := card_pos.mpr ⟨t,ts⟩
    omega
  have coreEq : core y = S :=
    Subset.antisymm (fun _ hu => inCore.mp hu S deficientS)
      (fun _ hu => inCore.mpr fun _ hw => least hw hu)
  rw [coreEq]
  refine ⟨t, htx, ht, ts, (tight diag deficientS).2, ?_⟩
  let D := (y \ x).filter fun e => e.1 ∈ S
  let R := insert t (D.image fun e => σ.symm e.2)
  have sizeD : (y \ x).card = g+1 := by
    have h₁ := card_sdiff_add_card_inter x y
    have h₂ := card_sdiff_add_card_inter y x
    rw [inter_comm] at h₂
    omega
  have sizeR : R.card ≤ g+2 := by
    have h₁ := card_insert_le t (D.image fun e => σ.symm e.2)
    have h₂ : (D.image fun e => σ.symm e.2).card ≤ D.card := card_image_le
    have h₃ : D.card ≤ (y \ x).card := card_filter_le _ _
    dsimp only [R]
    omega
  have subR : R ⊆ S := by
    intro r hr
    rcases mem_insert.mp hr with h | h
    · exact h ▸ ts
    obtain ⟨⟨u,c⟩,hu,rfl⟩ := mem_image.mp h
    obtain ⟨hedge,hus⟩ := mem_filter.mp hu
    apply stable hus
    simpa [arc] using (mem_sdiff.mp hedge).1
  have stableX {u v} (hu : u ∈ S) (he : arc σ x u v) : v ∈ S := by
    by_cases hy' : (u,σ v) ∈ y
    · exact stable hu hy'
    have eq := σ.injective (congrArg Prod.snd (delta he hy'))
    exact eq ▸ ts
  have eqCl : closure σ x R = S := by
    apply Subset.antisymm
    · intro v hv
      obtain ⟨r, hr, path⟩ := inClosure.mp hv
      clear hv
      induction path with
      | refl => exact subR hr
      | tail _ he ih => exact stableX ih he
    · intro v hv
      have path := (reach _).mp hv
      clear hv
      induction path with
      | refl => exact inClosure.mpr ⟨t, mem_insert_self .., .refl⟩
      | @tail u v path he ih =>
        by_cases hx' : (u,σ v) ∈ x
        · obtain ⟨r,hr,hp⟩ := inClosure.mp ih
          exact inClosure.mpr ⟨r,hr,hp.tail hx'⟩
        · have hd : (u,σ v) ∈ D := mem_filter.mpr ⟨mem_sdiff.mpr ⟨he,hx'⟩, (reach _).mpr path⟩
          exact inClosure.mpr ⟨v, mem_insert_of_mem (mem_image.mpr
            ⟨(u,σ v), hd, σ.symm_apply_apply v⟩), .refl⟩
  apply mem_image.mpr
  refine ⟨R, mem_biUnion.mpr ⟨R.card, mem_range.mpr (by omega), ?_⟩, eqCl⟩
  exact mem_powersetCard.mpr ⟨subset_univ _, rfl⟩

private noncomputable def poly (K : Type) [Field K] {m : ℕ} (s : Row m) : Polynomial K :=
  ∑ i ∈ s, Polynomial.X ^ i.val

private theorem polyInj (K : Type) [Field K] {m : ℕ} :
    Function.Injective (poly K (m := m)) := by
  have coef (s : Row m) (i : Fin m) : (poly K s).coeff i.val = if i ∈ s then 1 else 0 := by
    simp [poly, Polynomial.coeff_X_pow, Fin.val_inj]
  intro s t h
  ext i
  have he := congrArg (fun p : Polynomial K => p.coeff i.val) h
  change (poly K s).coeff i.val = (poly K t).coeff i.val at he
  rw [coef, coef] at he
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp_all

private theorem polyDeg (K : Type) [Field K] {m : ℕ} (s : Row m) :
    (poly K s).natDegree ≤ m := by
  induction s using Finset.induction_on with
  | empty => simp [poly]
  | insert a s ha ih =>
    rw [poly, sum_insert ha]
    exact (Polynomial.natDegree_add_le ..).trans (max_le (by simp) ih)

private theorem separates {K : Type} [Field K] [Fintype K] {m : ℕ} (L : Finset (Row m))
    (bound : L.card * L.card * m < Fintype.card K) :
    ∃ z : K, Set.InjOn (fun s => (poly K s).eval z) (↑L : Set (Row m)) := by
  classical
  let bad (p : Row m × Row m) := (poly K p.1 - poly K p.2).roots.toFinset
  have count (p : Row m × Row m) : (bad p).card ≤ m :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
      ((Polynomial.natDegree_sub_le ..).trans (max_le (polyDeg K _) (polyDeg K _))))
  let pairs := L ×ˢ L
  have limit : (pairs.biUnion bad).card < (univ : Finset K).card := by
    apply lt_of_le_of_lt card_biUnion_le
    apply lt_of_le_of_lt (sum_le_card_nsmul pairs (fun p => (bad p).card) m (fun p _ => count p))
    simpa [pairs] using bound
  obtain ⟨z, _, hz⟩ := exists_mem_notMem_of_card_lt_card limit
  refine ⟨z, ?_⟩
  intro a ha b hb he
  by_contra hn
  have pn := sub_ne_zero.mpr (fun h => hn (polyInj K h))
  apply hz
  refine mem_biUnion.mpr ⟨(a,b), mem_product.mpr ⟨ha,hb⟩, ?_⟩
  apply Multiset.mem_toFinset.mpr
  apply (Polynomial.mem_roots pn).mpr
  change (poly K a - poly K b).eval z = 0
  exact (Polynomial.eval_sub ..).trans (sub_eq_zero.mpr he)

private noncomputable def recover {K : Type} [Field K] {m : ℕ} (L : Finset (Row m))
    (z v : K) : Row m := by
  classical
  exact if h : ∃ s ∈ L, (poly K s).eval z = v then h.choose else ∅

private theorem recovers {K : Type} [Field K] {m : ℕ} {L : Finset (Row m)} {z : K}
    (hi : Set.InjOn (fun s => (poly K s).eval z) (↑L : Set (Row m))) {s : Row m}
    (hs : s ∈ L) : recover L z ((poly K s).eval z) = s := by
  classical
  have h : ∃ a ∈ L, (poly K a).eval z = (poly K s).eval z := ⟨s,hs,rfl⟩
  unfold recover
  split
  next hh => exact hi hh.choose_spec.1 hs hh.choose_spec.2
  next hh => exact (hh h).elim

private theorem result : ∃ C : ℕ, ∀ (m l g : ℕ), 2 ≤ m → 1 ≤ g →
  ∃ (d : ℕ) (τ : Finset (Fin m × Fin m) → Finset (Fin m × Fin m) → Fin d → Bool)
    (o : (Fin d → Bool) → Fin m × Fin m),
    d ≤ 4 * Nat.clog 2 ((Finset.range (g + 3)).sum (fun k => m.choose k)) + C * Nat.clog 2 m ∧
    (∀ t : Fin d, ∀ w : Fin d → Bool,
      (∀ x y y' : Finset (Fin m × Fin m), (∀ u < t, τ x y u = w u) → (∀ u < t, τ x y' u = w u) →
        τ x y t = τ x y' t) ∨
      (∀ x x' y : Finset (Fin m × Fin m), (∀ u < t, τ x y u = w u) → (∀ u < t, τ x' y u = w u) →
        τ x y t = τ x' y t)) ∧
    ∀ x y : Finset (Fin m × Fin m), x.card = l → y.card = l + g →
      (∃ σ : Equiv.Perm (Fin m), ∀ k : Fin m, (k, σ k) ∈ x) →
      ¬ (∃ σ : Equiv.Perm (Fin m), ∀ k : Fin m, (k, σ k) ∈ y) →
      (x \ y).card = 1 → o (τ x y) ∈ x ∧ o (τ x y) ∉ y := by
  classical
  refine ⟨7, ?_⟩
  intro m l g hm _
  let : NeZero m := ⟨by omega⟩
  let N := (range (g+3)).sum fun k => m.choose k
  let L := Nat.clog 2 N
  let h := Nat.clog 2 m
  let k := L + L + h + 1
  let K := GaloisField 2 k
  let : Fintype K := Fintype.ofFinite K
  have kpos : k ≠ 0 := by dsimp [k]; omega
  have kc : Fintype.card K = 2^k := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 k kpos
  have mb : m ≤ 2^h := Nat.le_pow_clog (by decide) m
  have nb : N ≤ 2^L := Nat.le_pow_clog (by decide) N
  have good (x : Edges m) : ∃ z : K, Set.InjOn (fun s => (poly K s).eval z)
      (↑(candidates x g) : Set (Row m)) := by
    apply separates
    have cb := (candidateBound (g := g) x).trans nb
    have bound := Nat.mul_le_mul (Nat.mul_le_mul cb cb) mb
    rw [kc]
    apply lt_of_le_of_lt bound
    dsimp only [k]
    rw [← pow_add, ← pow_add, pow_succ]
    have hp : 0 < 2^(L+L+h) := by positivity
    omega
  let point (x : Edges m) : K := (good x).choose
  let hash (y : Edges m) (z : K) := (poly K (core y)).eval z
  let total (x : Edges m) (z v : K) := ∑ i ∈ recover (candidates x g) z v, matching x i
  let col (y : Edges m) (a : Fin m) := a - ∑ c ∈ nbr y (core y), c
  let b (x y : Edges m) := col y (total x (point x) (hash y (point x)))
  have fc : Fintype.card (Fin m) ≤ 2^h := by simpa using mb
  have p₁ := send (start (X := Edges m) (Y := Edges m)) (fun x _ => point x) kc.le
    (Or.inl ⟨fun x _ => point x, fun _ _ => rfl⟩)
  have p₂ := send p₁ (fun x y => hash y (point x)) kc.le
    (Or.inr ⟨fun y a => hash y a.2, fun _ _ => rfl⟩)
  have p₃ := send p₂ (fun x y => total x (point x) (hash y (point x))) fc
    (Or.inl ⟨fun x a => total x a.1.2 a.2, fun _ _ => rfl⟩)
  have p₄ := send p₃ b fc (Or.inr ⟨fun y a => col y a.2, fun _ _ => rfl⟩)
  have p₅ := send p₄ (fun x y => (matching x).symm (b x y)) fc
    (Or.inl ⟨fun x a => (matching x).symm a.2, fun _ _ => rfl⟩)
  obtain ⟨τ,o,ho,he⟩ := p₅
  refine ⟨_, τ, fun w => ((o w).2, (o w).1.2), ?_, ho, ?_⟩
  · change 0+k+k+h+h+h ≤ 4*L + 7*h
    have hp : 0 < h := Nat.clog_pos (by decide) hm
    dsimp only [k]
    omega
  · intro x y hx hy px py hd
    obtain ⟨t,tx,ty,tc,eqN,memL⟩ := witness px py hd (hy.trans (by rw [hx]))
    have hrec := recovers (good x).choose_spec memL
    have bEq : b x y = matching x t := by
      change (∑ i ∈ recover (candidates x g) (point x) ((poly K (core y)).eval (point x)),
        matching x i) - (∑ c ∈ nbr y (core y), c) = matching x t
      rw [hrec, ← eqN, sum_image (matching x).injective.injOn]
      have eqS := sum_erase_add (core y) (fun i => matching x i) tc
      rw [← eqS, add_sub_cancel_left]
    simpa only [he, bEq, Equiv.symm_apply_apply] using And.intro tx ty

end PEqualNP.Outside.L_clb_716

theorem PEqualNP.Outside.L_clb_716 : ∃ C : ℕ, ∀ (m l g : ℕ), 2 ≤ m → 1 ≤ g →
  ∃ (d : ℕ) (τ : Finset (Fin m × Fin m) → Finset (Fin m × Fin m) → Fin d → Bool)
    (o : (Fin d → Bool) → Fin m × Fin m),
    d ≤ 4 * Nat.clog 2 ((Finset.range (g + 3)).sum (fun k => m.choose k)) + C * Nat.clog 2 m ∧
    (∀ t : Fin d, ∀ w : Fin d → Bool,
      (∀ x y y' : Finset (Fin m × Fin m), (∀ u < t, τ x y u = w u) → (∀ u < t, τ x y' u = w u) →
        τ x y t = τ x y' t) ∨
      (∀ x x' y : Finset (Fin m × Fin m), (∀ u < t, τ x y u = w u) → (∀ u < t, τ x' y u = w u) →
        τ x y t = τ x' y t)) ∧
    ∀ x y : Finset (Fin m × Fin m), x.card = l → y.card = l + g →
      (∃ σ : Equiv.Perm (Fin m), ∀ k : Fin m, (k, σ k) ∈ x) →
      ¬ (∃ σ : Equiv.Perm (Fin m), ∀ k : Fin m, (k, σ k) ∈ y) →
      (x \ y).card = 1 → o (τ x y) ∈ x ∧ o (τ x y) ∉ y := by
  exact PEqualNP.Outside.L_clb_716.result
