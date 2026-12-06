import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_699

universe u v
variable {X : Type u} {Z : Type v}

private def Owned (f : X → X → Bool) :=
  (∀ x y y', f x y = f x y') ∨ (∀ x x' y, f x y = f x' y)

private def Game (W : X → X → Z → Prop) : ℕ → (X → X → Prop) → Prop
  | 0, G => ∃ z, ∀ x y, G x y → W x y z
  | k+1, G => ∃ f, Owned f ∧ ∀ b, Game W k (fun x y => G x y ∧ f x y = b)

private theorem weaken {W : X → X → Z → Prop} {k : ℕ} {G G' : X → X → Prop}
    (h : ∀ x y, G' x y → G x y) (p : Game W k G) : Game W k G' := by
  induction k generalizing G G' with
  | zero =>
    obtain ⟨z, hz⟩ := p
    exact ⟨z, fun x y h' => hz x y (h x y h')⟩
  | succ k ih =>
    obtain ⟨f, hf, p⟩ := p
    exact ⟨f, hf, fun b => ih (fun x y hx => ⟨h x y hx.1, hx.2⟩) (p b)⟩

private theorem bitQuery {W : X → X → Z → Prop} {k : ℕ} {G : X → X → Prop}
    (f : X → X → Bool) (hf : Owned f)
    (cont : ∀ b, Game W k (fun x y => G x y ∧ f x y = b)) :
    Game W (k+1) G := ⟨f, hf, cont⟩

private theorem numQuery {W : X → X → Z → Prop} {k : ℕ} {G : X → X → Prop}
    (a : ℕ) (f : X → X → ℕ)
    (hf : (∀ x y y', f x y = f x y') ∨ (∀ x x' y, f x y = f x' y))
    (bound : ∀ x y, G x y → f x y < 2^a)
    (cont : ∀ r, Game W k (fun x y => G x y ∧ f x y = r)) : Game W (k+a) G := by
  induction a generalizing G f with
  | zero =>
    exact weaken (fun x y h => ⟨h, by have := bound x y h; simpa using this⟩) (cont 0)
  | succ a ih =>
    apply bitQuery (fun x y => decide (f x y % 2 = 1))
    · rcases hf with h | h
      · left; intro x y y'; dsimp only; rw [h x y y']
      · right; intro x x' y; dsimp only; rw [h x x' y]
    intro b
    apply ih (f := fun x y => f x y / 2)
    · rcases hf with h | h
      · left; intro x y y'; rw [h x y y']
      · right; intro x x' y; rw [h x x' y]
    · intro x y hx
      have hh := bound x y hx.1
      rw [pow_succ] at hh
      omega
    · intro r
      apply weaken _ (cont (2*r + (if b then 1 else 0)))
      rintro x y ⟨⟨hg, hb⟩, hr⟩
      refine ⟨hg, ?_⟩
      change f x y / 2 = r at hr
      cases b <;> simp_all <;> omega

private def Local {d : ℕ} (τ : X → X → Fin d → Bool) :=
  ∀ t : Fin d, ∀ w : Fin d → Bool,
    (∀ x y y', (∀ u < t, τ x y u = w u) → (∀ u < t, τ x y' u = w u) →
        τ x y t = τ x y' t) ∨
    (∀ x x' y, (∀ u < t, τ x y u = w u) → (∀ u < t, τ x' y u = w u) →
        τ x y t = τ x' y t)

private theorem realize {W : X → X → Z → Prop} {k : ℕ} {G : X → X → Prop}
    (p : Game W k G) : ∃ (τ : X → X → Fin k → Bool) (o : (Fin k → Bool) → Z),
      Local τ ∧ ∀ x y, G x y → W x y (o (τ x y)) := by
  classical
  induction k generalizing G with
  | zero =>
    obtain ⟨z, hz⟩ := p
    exact ⟨fun _ _ => Fin.elim0, fun _ => z, fun t => t.elim0, hz⟩
  | succ k ih =>
    obtain ⟨f, hf, hp⟩ := p
    choose τ o hloc hw using fun b => ih (hp b)
    let tr : X → X → Fin (k+1) → Bool := fun x y => Fin.cons (f x y) (τ (f x y) x y)
    refine ⟨tr, fun w => o (w 0) (Fin.tail w), ?_, ?_⟩
    · intro t
      refine Fin.cases ?_ (fun i => ?_) t
      · intro w
        rcases hf with h | h
        · exact Or.inl (fun x y y' _ _ => h x y y')
        · exact Or.inr (fun x x' y _ _ => h x x' y)
      · intro w
        have past {x y : X} (h : ∀ u < i.succ, tr x y u = w u) :
            f x y = w 0 ∧ ∀ u < i, τ (w 0) x y u = Fin.tail w u := by
          have he := h 0 (by simp)
          change f x y = w 0 at he
          refine ⟨he, fun u hu => ?_⟩
          simpa [tr, he, Fin.tail] using h u.succ (Fin.succ_lt_succ_iff.mpr hu)
        rcases hloc (w 0) i (Fin.tail w) with h | h
        · left
          intro x y y' h₁ h₂
          simpa [tr, (past h₁).1, (past h₂).1] using h x y y' (past h₁).2 (past h₂).2
        · right
          intro x x' y h₁ h₂
          simpa [tr, (past h₁).1, (past h₂).1] using h x x' y (past h₁).2 (past h₂).2
    · intro x y hg
      simpa [tr, Fin.tail] using hw (f x y) x y ⟨hg, rfl⟩

private theorem valueQuery {W : X → X → Z → Prop} {k : ℕ} {G : X → X → Prop}
    {A : Type*} [Fintype A] [Inhabited A] (a : ℕ) (hA : Fintype.card A ≤ 2^a)
    (f : X → X → A)
    (hf : (∀ x y y', f x y = f x y') ∨ (∀ x x' y, f x y = f x' y))
    (cont : ∀ r, Game W k (fun x y => G x y ∧ f x y = r)) : Game W (k+a) G := by
  classical
  let enc := Fintype.equivFin A
  let dec (i : ℕ) := if h : i < Fintype.card A then enc.symm ⟨i,h⟩ else default
  have inv (z : A) : dec (enc z).val = z := by simp [dec, (enc z).isLt]
  apply numQuery a (fun x y => (enc (f x y)).val)
  · rcases hf with hl | hr
    · left; intro x y y'; rw [hl x y y']
    · right; intro x x' y; rw [hr x x' y]
  · intro x y _; exact (enc (f x y)).isLt.trans_le hA
  · intro r
    apply weaken _ (cont (dec r))
    rintro x y ⟨hg, he⟩
    exact ⟨hg, (inv _).symm.trans (congrArg dec he)⟩



private abbrev Vert (v : ℕ) := Finset (Fin v)
private abbrev Graph (v : ℕ) := Finset (Vert v)

private def Clique {v : ℕ} (k : ℕ) (x : Graph v) (C : Vert v) :=
  C.card = k ∧ ∀ a ∈ C, ∀ b ∈ C, a ≠ b → ({a,b} : Vert v) ∈ x

private theorem hasLeast {A : Type*} [Fintype A] (P : A → Prop) (h : ∃ a, P a) :
    ∃ a, P a ∧ ∀ b, P b → Fintype.equivFin A a ≤ Fintype.equivFin A b := by
  classical
  let s := Finset.univ.filter P
  have hs : s.Nonempty := by
    obtain ⟨a, ha⟩ := h
    exact ⟨a, by simpa [s] using ha⟩
  obtain ⟨a, ha, hl⟩ := s.exists_min_image (Fintype.equivFin A) hs
  exact ⟨a, (Finset.mem_filter.mp ha).2, fun b hb => hl b (by simpa [s] using hb)⟩

private noncomputable def least {A : Type*} [Fintype A] [Inhabited A] (P : A → Prop) : A := by
  classical
  exact if h : ∃ a, P a then (hasLeast P h).choose else default

private theorem least_spec {A : Type*} [Fintype A] [Inhabited A] {P : A → Prop} (h : ∃ a, P a) :
    P (least P) ∧ ∀ b, P b → Fintype.equivFin A (least P) ≤ Fintype.equivFin A b := by
  classical
  simpa [least, h] using (hasLeast P h).choose_spec

private theorem least_restrict {A : Type*} [Fintype A] [Inhabited A] {P Q : A → Prop}
    (h : ∃ a, P a) (sub : ∀ a, Q a → P a) (keep : Q (least P)) : least Q = least P := by
  obtain ⟨hq, hmin⟩ := least_spec (P := Q) ⟨_, keep⟩
  exact (Fintype.equivFin A).injective (le_antisymm (hmin _ keep) ((least_spec h).2 _ (sub _ hq)))

private noncomputable def chooseOn {v : ℕ} (k : ℕ) (H : Graph v) (S : Vert v) :=
  least (fun C => Clique k H C ∧ C ⊆ S)

private noncomputable def bucket {v : ℕ} (k : ℕ) (H : Graph v) (C : Vert v) : Finset (Vert v) := by
  classical
  exact Finset.univ.filter (fun S => chooseOn k H S = C)

private noncomputable def heavy {v : ℕ} (k t : ℕ) (H : Graph v) : Finset (Vert v) := by
  classical
  exact Finset.univ.filter (fun C => 2^(v-t) ≤ (bucket k H C).card)

private theorem heavy_bound {v : ℕ} (k t : ℕ) (H : Graph v) :
    (heavy k t H).card ≤ 2^t := by
  classical
  let s := heavy k t H
  have hd : (↑s : Set (Vert v)).PairwiseDisjoint (bucket k H) := by
    intro a _ b _ hab
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact hab ((Finset.mem_filter.mp hu).2.symm.trans (Finset.mem_filter.mp hv).2)
  have ha : s.card * 2^(v-t) ≤ 2^v := calc
    _ = ∑ _ ∈ s, 2^(v-t) := by simp
    _ ≤ ∑ c ∈ s, (bucket k H c).card := Finset.sum_le_sum (fun c hc => (Finset.mem_filter.mp hc).2)
    _ = (s.biUnion (bucket k H)).card := (Finset.card_biUnion hd).symm
    _ ≤ _ := by simpa using (s.biUnion (bucket k H)).card_le_univ
  have hb : 2^v ≤ 2^t * 2^(v-t) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.le_of_mul_le_mul_right (ha.trans hb) (by positivity)

private theorem mem_heavy {v k g : ℕ} {x y : Graph v} {e : Vert v}
    (hy : ∀ a ∈ y, a.card = 2) (hd : y.card = x.card + g)
    (hex : ∃ C, Clique k x C) (he : x \ y = {e}) :
    least (Clique k x) ∈ heavy k (k+2*(g+1)) (insert e y) := by
  classical
  let C := least (Clique k x)
  have hC : Clique k x C := (least_spec hex).1
  let J := y \ x
  let T := (J.biUnion id) \ C
  have hJ : J.card = g+1 := by
    have h₁ := Finset.card_sdiff_add_card_inter x y
    have h₂ := Finset.card_sdiff_add_card_inter y x
    rw [he, Finset.card_singleton, Finset.inter_comm] at h₁
    dsimp [J]; omega
  have hT : T.card ≤ 2*(g+1) := calc
    _ ≤ (J.biUnion id).card := Finset.card_le_card Finset.sdiff_subset
    _ ≤ ∑ a ∈ J, a.card := Finset.card_biUnion_le
    _ = _ := by
      rw [Finset.sum_congr rfl (g := fun _ => 2) (fun a ha => hy a (Finset.mem_sdiff.mp ha).1)]
      simp only [Finset.sum_const, smul_eq_mul]
      change J.card * 2 = _
      rw [hJ, Nat.mul_comm]
  have hsub : x ⊆ insert e y := by
    intro f hf
    by_cases hfy : f ∈ y
    · exact Finset.mem_insert_of_mem hfy
    · have hh := Finset.mem_sdiff.mpr ⟨hf,hfy⟩
      rw [he, Finset.mem_singleton] at hh
      simp [hh]
  have hem : e ∈ x := (Finset.mem_sdiff.mp (he ▸ Finset.mem_singleton_self e)).1
  let R := (C ∪ T)ᶜ
  have hR : v - (k+2*(g+1)) ≤ R.card := by
    have hu := Finset.card_union_le C T
    have hc := hC.1
    simp only [R, Finset.card_compl, Fintype.card_fin]
    omega
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, (Nat.pow_le_pow_right (by decide) hR).trans ?_⟩
  rw [← Finset.card_powerset]
  apply Finset.card_le_card_of_injOn (fun U => C ∪ U)
  · intro U hU
    have hu := Finset.mem_powerset.mp hU
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, least_restrict hex ?_ ?_⟩
    · rintro D ⟨hD, hDs⟩
      refine ⟨hD.1, ?_⟩
      intro a ha b hb hab
      have hf := hD.2 a ha b hb hab
      rcases Finset.mem_insert.mp hf with hef | hfy
      · exact hef ▸ hem
      by_contra hn
      have hj : ({a,b} : Vert v) ∈ J := Finset.mem_sdiff.mpr ⟨hfy,hn⟩
      have inside (u : Fin v) (hud : u ∈ D) (hue : u ∈ ({a,b} : Vert v)) : u ∈ C := by
        by_contra huc
        have hut : u ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨_, hj, hue⟩, huc⟩
        have huu := (Finset.mem_union.mp (hDs hud)).resolve_left huc
        exact (Finset.mem_compl.mp (hu huu)) (Finset.mem_union_right _ hut)
      exact hn (hC.2 a (inside a ha (by simp)) b (inside b hb (by simp)) hab)
    · exact ⟨⟨hC.1, fun a ha b hb hab => hsub (hC.2 a ha b hb hab)⟩, Finset.subset_union_left⟩
  · intro U hU V hV huv
    have rem (A : Vert v) (hA : A ∈ R.powerset) : (C ∪ A) \ C = A := by
      ext a
      have ha : a ∈ A → a ∉ C := fun hh hc =>
        (Finset.mem_compl.mp (Finset.mem_powerset.mp hA hh)) (Finset.mem_union_left _ hc)
      simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun h => h.1.resolve_left h.2, fun h => ⟨Or.inr h, ha h⟩⟩
    exact (rem U hU).symm.trans ((congrArg (fun A => A \ C) huv).trans (rem V hV))

private abbrev Pair (v : ℕ) := Fin v × Fin v

private def edge {v : ℕ} (p : Pair v) : Vert v := {p.1,p.2}

private noncomputable def candidates {v : ℕ} (k g : ℕ) (y : Graph v) : Finset (Vert v) :=
  (Finset.univ : Finset (Pair v)).biUnion (fun p => heavy k (k+2*(g+1)) (insert (edge p) y))

private theorem cand_bound {v : ℕ} (k g : ℕ) (y : Graph v) :
    (candidates k g y).card ≤ (v*v) * 2^(k+2*(g+1)) := calc
  _ ≤ ∑ p : Pair v, (heavy k (k+2*(g+1)) (insert (edge p) y)).card := Finset.card_biUnion_le
  _ ≤ ∑ _ : Pair v, 2^(k+2*(g+1)) := Finset.sum_le_sum (fun _ _ => heavy_bound ..)
  _ = _ := by simp [Pair]

private def Promise {v : ℕ} (k g : ℕ) (x y : Graph v) :=
  (∀ a ∈ x, a.card = 2) ∧ (∀ a ∈ y, a.card = 2) ∧ y.card = x.card + g ∧
    (∃ C, Clique k x C) ∧ ¬ (∃ C, Clique k y C) ∧ (x \ y).card = 1

private theorem cand_mem {v k g : ℕ} {x y : Graph v} (hp : Promise k g x y) :
    least (Clique k x) ∈ candidates k g y := by
  obtain ⟨hx, hy, hd, hex, _, hs⟩ := hp
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp hs
  have hem : e ∈ x := (Finset.mem_sdiff.mp (he ▸ Finset.mem_singleton_self e)).1
  obtain ⟨a,b,_,hab⟩ := Finset.card_eq_two.mp (hx e hem)
  exact Finset.mem_biUnion.mpr ⟨(a,b), Finset.mem_univ _, by simpa only [edge, ← hab] using mem_heavy hy hd hex he⟩

private def missing {v : ℕ} (y : Graph v) (C : Vert v) (p : Pair v) :=
  p.1 ∈ C ∧ p.2 ∈ C ∧ p.1 ≠ p.2 ∧ edge p ∉ y

private theorem missing_spec {v k g : ℕ} [NeZero v] {x y : Graph v} (hp : Promise k g x y) :
    let p := least (missing y (least (Clique k x)))
    edge p ∈ x ∧ edge p ∉ y := by
  obtain ⟨_, _, _, hex, hn, _⟩ := hp
  let C := least (Clique k x)
  have hc : Clique k x C := (least_spec hex).1
  have hm : ∃ p, missing y C p := by
    by_contra hh
    apply hn
    refine ⟨C,hc.1,?_⟩
    intro a ha b hb hab
    by_contra hf
    exact hh ⟨(a,b),ha,hb,hab,hf⟩
  obtain ⟨ha,hb,hab,hf⟩ := (least_spec hm).1
  exact ⟨hc.2 _ ha _ hb hab, hf⟩



private noncomputable def codePoly (F : Type*) [Field F] {v : ℕ} (C : Finset (Fin v)) : Polynomial F :=
  ∑ i ∈ C, Polynomial.X ^ i.val

private theorem code_inj (F : Type*) [Field F] {v : ℕ} : Function.Injective (codePoly F (v := v)) := by
  intro C D he
  have coeff (A : Finset (Fin v)) (i : Fin v) :
      (codePoly F A).coeff i.val = if i ∈ A then 1 else 0 := by
    simp only [codePoly, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, Fin.val_inj]
    simp
  ext i
  have h := congrArg (fun p : Polynomial F => p.coeff i.val) he
  change (codePoly F C).coeff _ = (codePoly F D).coeff _ at h
  rw [coeff, coeff] at h
  by_cases hc : i ∈ C <;> by_cases hd : i ∈ D <;> simp_all

private theorem code_degree (F : Type*) [Field F] {v : ℕ} (C : Finset (Fin v)) :
    (codePoly F C).natDegree ≤ v := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  simpa only [Polynomial.natDegree_X_pow] using i.isLt.le

private theorem goodHash (F : Type*) [Field F] [Fintype F] {v : ℕ} (s : Finset (Finset (Fin v)))
    (hs : s.card * s.card * v < Fintype.card F) :
    ∃ a : F, Set.InjOn (fun C : Finset (Fin v) => (codePoly F C).eval a) (↑s) := by
  classical
  let bad (p : Finset (Fin v) × Finset (Fin v)) :=
    (codePoly F p.1 - codePoly F p.2).roots.toFinset
  let allBad := (s ×ˢ s).biUnion bad
  have hb (p : Finset (Fin v) × Finset (Fin v)) : (bad p).card ≤ v := by
    exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
      ((Polynomial.natDegree_sub_le _ _).trans (max_le (code_degree F _) (code_degree F _))))
  have hall : allBad.card ≤ s.card * s.card * v := calc
    _ ≤ ∑ p ∈ s ×ˢ s, (bad p).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ s ×ˢ s, v := Finset.sum_le_sum (fun p _ => hb p)
    _ = _ := by simp
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (t := (Finset.univ : Finset F)) (by simpa using hall.trans_lt hs)
  refine ⟨a, ?_⟩
  intro C hC D hD he
  by_contra hne
  apply ha
  refine Finset.mem_biUnion.mpr ⟨(C,D), Finset.mem_product.mpr ⟨hC,hD⟩, ?_⟩
  apply Multiset.mem_toFinset.mpr
  apply (Polynomial.mem_roots (sub_ne_zero.mpr ((code_inj F).ne hne))).mpr
  simpa only [Polynomial.IsRoot, Polynomial.eval_sub, sub_eq_zero] using he

private theorem protocol {v k g s : ℕ} [NeZero v] (F : Type) [Field F] [Fintype F]
    (hF : Fintype.card F ≤ 2^s) (hV : v*v ≤ 2^s)
    (bound : ∀ y : Graph v, (candidates k g y).card * (candidates k g y).card * v < Fintype.card F) :
    Game (fun x y z => z ∈ x ∧ z ∉ y) (s+s+s) (Promise (v := v) k g) := by
  classical
  let _ : Inhabited F := ⟨0⟩
  choose alpha hinj using fun y => goodHash F (candidates k g y) (bound y)
  apply valueQuery s hF (fun _ y => alpha y) (Or.inr (by intros; rfl))
  intro a
  apply valueQuery s hF (fun x _ => (codePoly F (least (Clique k x))).eval a) (Or.inl (by intros; rfl))
  intro r
  let pred (y : Graph v) (D : Vert v) := D ∈ candidates k g y ∧ (codePoly F D).eval a = r
  let answer (y : Graph v) := least (missing y (least (pred y)))
  rw [← Nat.zero_add s]
  apply valueQuery (k := 0) s (by simpa [Pair] using hV) (fun _ y => answer y) (Or.inr (by intros; rfl))
  intro p
  refine ⟨edge p, ?_⟩
  rintro x y ⟨⟨⟨hp, h₁⟩, h₂⟩, h₃⟩
  change alpha y = a at h₁
  change (codePoly F (least (Clique k x))).eval a = r at h₂
  change answer y = p at h₃
  have hm := cand_mem hp
  have hpr : pred y (least (Clique k x)) := ⟨hm,h₂⟩
  obtain ⟨hd, he⟩ := (least_spec (P := pred y) ⟨_,hpr⟩).1
  have same : least (pred y) = least (Clique k x) := by
    apply hinj y hd hm
    rw [h₁]
    exact he.trans h₂.symm
  rw [← h₃]
  simpa only [answer, same] using missing_spec hp

private theorem build (g : ℕ) (hg : 0 < g) :
    Game (fun x y z => z ∈ x ∧ z ∉ y) (100*g+100*g+100*g)
      (Promise (v := (4*g)^3) (4*g) g) := by
  let v := (4*g)^3
  let s := 100*g
  let F := GaloisField 2 s
  let _ : Fintype F := Fintype.ofFinite F
  let _ : NeZero v := ⟨by dsimp [v]; positivity⟩
  have hc : Fintype.card F = 2^s := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 s (by dsimp [s]; positivity)
  have hk : 4*g ≤ 2^(3*g) := calc
    _ ≤ 2^2 * 2^g := Nat.mul_le_mul_left 4 (Nat.le_of_lt Nat.lt_two_pow_self)
    _ = 2^(2+g) := (pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hv : v ≤ 2^(9*g) := calc
    _ ≤ (2^(3*g))^3 := Nat.pow_le_pow_left hk 3
    _ = _ := by rw [← pow_mul]; congr 1; omega
  have hv₂ : v*v ≤ 2^(18*g) := calc
    _ ≤ 2^(9*g) * 2^(9*g) := Nat.mul_le_mul hv hv
    _ = _ := by rw [← pow_add]; congr 1; omega
  change Game _ (s+s+s) (Promise (v := v) (4*g) g)
  apply protocol F hc.le (hv₂.trans (Nat.pow_le_pow_right (by decide) (by dsimp [s]; omega)))
  intro y
  have hL : (candidates (4*g) g y).card ≤ 2^(26*g) := calc
    _ ≤ v*v * 2^(4*g+2*(g+1)) := cand_bound .. 
    _ ≤ 2^(18*g) * 2^(4*g+2*(g+1)) := Nat.mul_le_mul_right _ hv₂
    _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [hc]
  calc
    _ ≤ 2^(26*g) * 2^(26*g) * 2^(9*g) := Nat.mul_le_mul (Nat.mul_le_mul hL hL) hv
    _ < _ := by rw [← pow_add, ← pow_add]; exact Nat.pow_lt_pow_right (by decide) (by dsimp [s]; omega)

end PEqualNP.Outside.L_clb_699

theorem PEqualNP.Outside.L_clb_699 : ¬ (∃ b v₀ : ℕ, ∀ (v k g d : ℕ) (τ : Finset (Finset (Fin v)) → Finset (Finset (Fin v)) → Fin d → Bool)
    (o : (Fin d → Bool) → Finset (Fin v)),
  v₀ ≤ v → (k - 1) ^ 3 < v → v ≤ k ^ 3 → 1 ≤ g → 4 * g ≤ k →
  (∀ t : Fin d, ∀ w : Fin d → Bool,
    (∀ x y y' : Finset (Finset (Fin v)), (∀ u < t, τ x y u = w u) → (∀ u < t, τ x y' u = w u) →
      τ x y t = τ x y' t) ∨
    (∀ x x' y : Finset (Finset (Fin v)), (∀ u < t, τ x y u = w u) → (∀ u < t, τ x' y u = w u) →
      τ x y t = τ x' y t)) →
  (∀ x y : Finset (Finset (Fin v)), (∀ e ∈ x, e.card = 2) → (∀ e ∈ y, e.card = 2) →
    x.card = Nat.choose v 2 / 2 → y.card = Nat.choose v 2 / 2 + g →
    (∃ K : Finset (Fin v), K.card = k ∧ ∀ a ∈ K, ∀ c ∈ K, a ≠ c → ({a, c} : Finset (Fin v)) ∈ x) →
    ¬ (∃ K : Finset (Fin v), K.card = k ∧ ∀ a ∈ K, ∀ c ∈ K, a ≠ c → ({a, c} : Finset (Fin v)) ∈ y) →
    (x \ y).card = 1 → o (τ x y) ∈ x ∧ o (τ x y) ∉ y) →
  g * Nat.log 2 v ≤ b * d) := by
  classical
  rintro ⟨b, v₀, h⟩
  let n := 300*b+v₀+1
  let g := 2^n
  let k := 4*g
  let v := k^3
  have hg : 0 < g := by dsimp [g]; positivity
  have hng : n ≤ g := Nat.le_of_lt Nat.lt_two_pow_self
  have hgk : g ≤ k := by dsimp [k]; omega
  have hkv : k ≤ v := Nat.le_self_pow (by decide : 3 ≠ 0) k
  have h₀ : v₀ ≤ v := by dsimp [n] at hng; omega
  have hlt : (k-1)^3 < v := Nat.pow_lt_pow_left (by omega) (by decide)
  obtain ⟨τ,o,hl,hw⟩ := PEqualNP.Outside.L_clb_699.realize (PEqualNP.Outside.L_clb_699.build g hg)
  have lower := h v k g _ τ o h₀ hlt le_rfl hg le_rfl hl (by
    intro x y hx hy hcx hcy hyes hno hs
    exact hw x y ⟨hx,hy,by omega,hyes,hno,hs⟩)
  have hn : n ≤ Nat.log 2 v := calc
    n = Nat.log 2 g := (Nat.log_pow (by decide) n).symm
    _ ≤ _ := Nat.log_mono_right (hgk.trans hkv)
  have high : 300*b < Nat.log 2 v := by dsimp [n] at hn; omega
  have strict := Nat.mul_lt_mul_of_pos_left high hg
  nlinarith only [strict, lower]
