import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_636

private theorem witness : ∀ (n l g : ℕ) (A B : Finset (Finset (Fin n))),
  (∀ x ∈ A, x.card = l) → (∀ y ∈ B, y.card = l + g) →
  (∀ x ∈ A, ∀ y ∈ B, (x \ y).card ≠ 1) →
  ∀ x₀ ∈ A, ∀ y₀ ∈ B, x₀ ⊆ y₀ →
    ∃ M : Finset (Fin n), x₀ ⊆ M ∧ M ⊆ y₀ ∧ (∀ x ∈ A, x ⊆ M → x = x₀) ∧ (∀ y ∈ B, M ⊆ y → y = y₀) := by
  classical
  intro n l g A B hA hB hdiff x₀ hx₀ y₀ hy₀ hxy
  let good (M : Finset (Fin n)) := x₀ ⊆ M ∧ M ⊆ y₀ ∧ ∀ y ∈ B, M ⊆ y → y = y₀
  have existsSize : ∃ k : ℕ, ∃ M, good M ∧ M.card = k := by
    refine ⟨y₀.card, y₀, ⟨hxy, Finset.Subset.refl _, ?_⟩, rfl⟩
    intro y hy hsub
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hB y hy, hB y₀ hy₀])).symm
  obtain ⟨M, ⟨hlo, hhi, huniq⟩, hsize⟩ := Nat.find_spec existsSize
  refine ⟨M, hlo, hhi, ?_, huniq⟩
  intro x hx hxM
  apply Finset.eq_of_subset_of_card_le _ (by rw [hA x hx, hA x₀ hx₀])
  intro v hv
  by_contra hv₀
  have hvM := hxM hv
  have herase : good (M.erase v) := by
    refine ⟨Finset.subset_erase.mpr ⟨hlo, hv₀⟩, (Finset.erase_subset v M).trans hhi, ?_⟩
    intro y hy hsub
    by_cases hvy : v ∈ y
    · apply huniq y hy
      intro z hz
      by_cases heq : z = v
      · exact heq ▸ hvy
      · exact hsub (Finset.mem_erase.mpr ⟨heq, hz⟩)
    · have heq : x \ y = {v} := by
        ext z
        rw [Finset.mem_sdiff, Finset.mem_singleton]
        constructor
        · rintro ⟨hz, hzy⟩
          by_contra hne
          exact hzy (hsub (Finset.mem_erase.mpr ⟨hne, hxM hz⟩))
        · rintro rfl
          exact ⟨hv, hvy⟩
      exact (hdiff x hx y hy (by rw [heq, Finset.card_singleton])).elim
  have hmin := Nat.find_min' existsSize ⟨M.erase v, herase, rfl⟩
  exact (Nat.not_le_of_lt (Finset.card_erase_lt_of_mem hvM)) (hsize.trans_le hmin)

private theorem removePoint {n : ℕ} {x y : Finset (Fin n)} {a : Fin n}
    (h : x ⊆ insert a y) (hn : (x \ y).card ≠ 1) : x ⊆ y := by
  intro z hz
  by_contra hzy
  apply hn
  have he : x \ y = {z} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨Finset.mem_sdiff.mpr ⟨hz, hzy⟩, ?_⟩
    intro b hb
    obtain ⟨hx, hy⟩ := Finset.mem_sdiff.mp hb
    exact ((Finset.mem_insert.mp (h hx)).resolve_right hy).trans
      (((Finset.mem_insert.mp (h hz)).resolve_right hzy).symm)
  rw [he, Finset.card_singleton]

private abbrev Pair (n : ℕ) := Finset (Fin n) × Finset (Fin n)

private theorem upper {n l g e : ℕ} (S : Finset (Pair n)) (M : Pair n → Finset (Fin n))
    (h : ∀ p ∈ S, p.1.card = l ∧ p.2.card = l+g ∧ p.1 ⊆ M p ∧ M p ⊆ p.2 ∧ (M p).card = l+e)
    (hi : Set.InjOn M ↑S) (hf : ∀ p ∈ S, ∀ q ∈ S, (p.1 \ q.2).card ≠ 1) :
    S.card * (n-l-g) ≤ (e+1) * n.choose (l+e+1) := by
  classical
  let D := S.sigma (fun p => p.2ᶜ)
  let F (u : (_ : Pair n) × Fin n) := insert u.2 (M u.1)
  have spec {u} (hu : u ∈ D) : u.1 ∈ S ∧ u.2 ∉ u.1.2 := by
    simpa [D] using hu
  have out {u} (hu : u ∈ D) : u.2 ∉ M u.1 :=
    fun ha => (spec hu).2 ((h _ (spec hu).1).2.2.2.1 ha)
  have count := Finset.card_le_mul_card_image_of_maps_to (s := D) (f := F)
    (t := Finset.univ.powersetCard (l+e+1)) (by
      intro u hu
      exact Finset.mem_powersetCard_univ.mpr (by
        dsimp only [F]
        rw [Finset.card_insert_of_notMem (out hu), (h _ (spec hu).1).2.2.2.2])) (e+1) (by
      intro T hT
      let V := D.filter (fun u => F u = T)
      change V.card ≤ e+1
      by_cases hv : V.Nonempty
      · obtain ⟨v, hv⟩ := hv
        obtain ⟨hvd, hvT⟩ := Finset.mem_filter.mp hv
        have hx : v.1.1 ⊆ T := hvT ▸ ((h _ (spec hvd).1).2.2.1.trans (Finset.subset_insert _ _))
        have bd : V.card ≤ (T \ v.1.1).card := by
          apply Finset.card_le_card_of_injOn (fun u => u.2)
          · intro u hu
            obtain ⟨hud, huT⟩ := Finset.mem_filter.mp hu
            have hx' : v.1.1 ⊆ insert u.2 u.1.2 := hx.trans (by
              rw [← huT]
              exact Finset.insert_subset_insert _ (h _ (spec hud).1).2.2.2.1)
            exact Finset.mem_sdiff.mpr ⟨huT ▸ Finset.mem_insert_self _ _,
              fun ha => (spec hud).2 (removePoint hx' (hf _ (spec hvd).1 _ (spec hud).1) ha)⟩
          · rintro ⟨p,a⟩ hp ⟨q,b⟩ hq rfl
            obtain ⟨hpD, hpT⟩ := Finset.mem_filter.mp hp
            obtain ⟨hqD, hqT⟩ := Finset.mem_filter.mp hq
            have he := congrArg (fun t : Finset (Fin n) => t.erase a) (hpT.trans hqT.symm)
            change (insert a (M p)).erase a = (insert a (M q)).erase a at he
            rw [Finset.erase_insert (out hpD), Finset.erase_insert (out hqD)] at he
            exact congrArg (fun r : Pair n => Sigma.mk r a) (hi (spec hpD).1 (spec hqD).1 he)
        rw [Finset.card_sdiff_of_subset hx, Finset.mem_powersetCard_univ.mp hT,
          (h _ (spec hvd).1).1] at bd
        omega
      · simp [Finset.not_nonempty_iff_eq_empty.mp hv])
  have hc : D.card = S.card * (n-l-g) := by
    dsimp only [D]
    rw [Finset.card_sigma]
    calc
      _ = ∑ _p ∈ S, (n-l-g) := Finset.sum_congr rfl fun p hp => by
        rw [Finset.card_compl, Fintype.card_fin, (h p hp).2.1]
        omega
      _ = _ := by simp
  simpa [hc, Finset.card_powersetCard] using count

private theorem lowerLast {n l g : ℕ} (S : Finset (Pair n))
    (h : ∀ p ∈ S, p.1.card = l ∧ p.2.card = l+g ∧ p.1 ⊆ p.2)
    (hi : Set.InjOn (fun p : Pair n => p.2) ↑S) (hf : ∀ p ∈ S, ∀ q ∈ S, (p.1 \ q.2).card ≠ 1) :
    S.card * l ≤ n.choose (l+g-1) := by
  classical
  let D := S.sigma (fun p => p.1)
  let F (u : (_ : Pair n) × Fin n) := u.1.2.erase u.2
  have mem {u} (hu : u ∈ D) : u.2 ∈ u.1.2 :=
    (h _ (Finset.mem_sigma.mp hu).1).2.2 (Finset.mem_sigma.mp hu).2
  have bd : D.card ≤ (Finset.univ.powersetCard (l+g-1) : Finset (Finset (Fin n))).card := by
    apply Finset.card_le_card_of_injOn F
    · intro u hu
      exact Finset.mem_powersetCard_univ.mpr (by
        dsimp only [F]
        rw [Finset.card_erase_of_mem (mem hu), (h _ (Finset.mem_sigma.mp hu).1).2.1])
    · rintro ⟨p,a⟩ hp ⟨q,b⟩ hq he
      obtain ⟨hpS, ha⟩ := Finset.mem_sigma.mp hp
      obtain ⟨hqS, _⟩ := Finset.mem_sigma.mp hq
      change p.2.erase a = q.2.erase b at he
      have hsub : p.2 ⊆ insert a q.2 := by
        calc
          p.2 = insert a (p.2.erase a) := (Finset.insert_erase (mem hp)).symm
          _ ⊆ insert a q.2 := Finset.insert_subset_insert _ (he ▸ Finset.erase_subset _ _)
      have haq := removePoint ((h _ hpS).2.2.trans hsub) (hf _ hpS _ hqS) ha
      have hab : a = b := by
        by_contra hne
        exact Finset.notMem_erase a p.2 (he ▸ Finset.mem_erase.mpr ⟨hne, haq⟩)
      subst b
      have he' := congrArg (insert a) he
      rw [Finset.insert_erase (mem hp), Finset.insert_erase (mem hq)] at he'
      exact congrArg (fun r : Pair n => Sigma.mk r a) (hi hpS hqS he')
  have hc : D.card = S.card * l := by
    dsimp only [D]
    rw [Finset.card_sigma]
    calc
      _ = ∑ _p ∈ S, l := Finset.sum_congr rfl fun p hp => (h p hp).1
      _ = _ := by simp
  simpa [hc, Finset.card_powersetCard] using bd

private theorem factBound (a u k : ℕ) (hu : u ≤ a) :
    a.factorial * u^k ≤ (a+k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Nat.mul_assoc, ← Nat.add_assoc, Nat.factorial_succ]
    exact (Nat.mul_le_mul ih (show u ≤ a+k+1 by omega)).trans_eq (Nat.mul_comm _ _)

private theorem layerBound {n l g e u : ℕ} (he : e ≤ g) (hn : l+g ≤ n)
    (hul : u ≤ l) (hum : u ≤ n-l-g) :
    n.choose (l+e) * u^g ≤ g.factorial * n.choose l * (n-l).choose g := by
  let m := n-l-g
  have h₁ := factBound l u e hul
  have h₂ := factBound m u (g-e) hum
  have hm : m + (g-e) = n-(l+e) := by dsimp [m]; omega
  rw [hm] at h₂
  have h₃ := Nat.mul_le_mul_left (n.choose (l+e)) (Nat.mul_le_mul h₁ h₂)
  have hA := Nat.choose_mul_factorial_mul_factorial (n := n) (k := l+e) (by omega)
  have hB := Nat.choose_mul_factorial_mul_factorial (n := n) (k := l) (by omega)
  have hC := Nat.choose_mul_factorial_mul_factorial (n := n-l) (k := g) (by omega)
  apply Nat.le_of_mul_le_mul_right (c := l.factorial * m.factorial) _ (by positivity)
  calc
    _ = n.choose (l+e) * (l.factorial * u^e * (m.factorial * u^(g-e))) := by
      conv_lhs => rw [show g = e + (g-e) by omega, pow_add]
      ring
    _ ≤ _ := h₃
    _ = n.factorial := by simpa [Nat.mul_assoc] using hA
    _ = n.choose l * l.factorial * ((n-l).choose g * g.factorial * m.factorial) := by
      rw [← hB, ← hC]
    _ = _ := by ring

private theorem totalWeights (g : ℕ) :
    (∑ e ∈ Finset.range g, (e+1)) * 2 = g^2+g := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [Finset.sum_range_succ, Nat.add_mul, ih]
    ring

private theorem countLayers : ∀ (n l g : ℕ) (A B : Finset (Finset (Fin n))), 1 ≤ l → l + g + 1 ≤ n →
  (∀ x ∈ A, x.card = l) → (∀ y ∈ B, y.card = l + g) →
  (∀ x ∈ A, ∀ y ∈ B, (x \ y).card ≠ 1) →
  ((A ×ˢ B).filter (fun p : Finset (Fin n) × Finset (Fin n) => p.1 ⊆ p.2)).card *
      (2 * (min l (n - l - g)) ^ (g + 1)) ≤
    Nat.factorial g * (g ^ 2 + g + 2) * Nat.choose n l * Nat.choose (n - l) g := by
  classical
  intro n l g A B hl hn hA hB hfree
  let I := (A ×ˢ B).filter (fun p : Finset (Fin n) × Finset (Fin n) => p.1 ⊆ p.2)
  let u := min l (n-l-g)
  let R := g.factorial * n.choose l * (n-l).choose g
  have hul : u ≤ l := min_le_left _ _
  have hum : u ≤ n-l-g := min_le_right _ _
  have memI {p : Pair n} (hp : p ∈ I) : (p.1 ∈ A ∧ p.2 ∈ B) ∧ p.1 ⊆ p.2 := by
    simpa [I] using hp
  have hw (p : Pair n) : ∃ M : Finset (Fin n), p ∈ I → p.1 ⊆ M ∧ M ⊆ p.2 ∧
      (∀ x ∈ A, x ⊆ M → x = p.1) ∧ (∀ y ∈ B, M ⊆ y → y = p.2) := by
    by_cases hp : p ∈ I
    · obtain ⟨M, hM⟩ := witness n l g A B hA hB hfree p.1 (memI hp).1.1 p.2 (memI hp).1.2 (memI hp).2
      exact ⟨M, fun _ => hM⟩
    · exact ⟨∅, fun h => (hp h).elim⟩
  choose M hM using hw
  have injM : Set.InjOn M ↑I := by
    intro p hp q hq he
    apply Prod.ext
    · exact (hM q hq).2.2.1 _ (memI hp).1.1 (he ▸ (hM p hp).1)
    · exact (hM q hq).2.2.2 _ (memI hp).1.2 (he ▸ (hM p hp).2.1)
  let f (p : Pair n) := (M p).card-l
  let S (e : ℕ) := I.filter (fun p => f p = e)
  have bounds {p : Pair n} (hp : p ∈ I) : l ≤ (M p).card ∧ (M p).card ≤ l+g := by
    simpa [hA _ (memI hp).1.1, hB _ (memI hp).1.2] using
      And.intro (Finset.card_le_card (hM p hp).1) (Finset.card_le_card (hM p hp).2.1)
  have split : I.card = ∑ e ∈ Finset.range (g+1), (S e).card := by
    apply Finset.card_eq_sum_card_fiberwise (f := f)
    intro p hp
    have := bounds hp
    apply Finset.mem_range.mpr
    dsimp [f]
    omega
  have prop (e) (p) (hp : p ∈ S e) :
      p.1.card = l ∧ p.2.card = l+g ∧ p.1 ⊆ M p ∧ M p ⊆ p.2 ∧ (M p).card = l+e := by
    obtain ⟨hpI, he⟩ := Finset.mem_filter.mp hp
    refine ⟨hA _ (memI hpI).1.1, hB _ (memI hpI).1.2, (hM _ hpI).1, (hM _ hpI).2.1, ?_⟩
    have := bounds hpI
    dsimp [f] at he
    omega
  have freeS (e) (p) (hp : p ∈ S e) (q) (hq : q ∈ S e) :=
    hfree p.1 (memI (Finset.mem_filter.mp hp).1).1.1 q.2 (memI (Finset.mem_filter.mp hq).1).1.2
  have up (e) := upper (S e) M (prop e) (fun _ hp _ hq => injM (Finset.mem_filter.mp hp).1
    (Finset.mem_filter.mp hq).1) (freeS e)
  have layer (e) (he : e ≤ g) : n.choose (l+e) * u^g ≤ R :=
    layerBound he (by omega) hul hum
  have early (e) (he : e ∈ Finset.range g) : (S e).card * u^(g+1) ≤ (e+1)*R := by
    have he' := Finset.mem_range.mp he
    calc
      _ = ((S e).card * u) * u^g := by rw [pow_succ]; ring
      _ ≤ ((e+1) * n.choose (l+e+1)) * u^g :=
        Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ hum).trans (up e))
      _ = (e+1) * (n.choose (l+(e+1)) * u^g) := by rw [Nat.add_assoc, Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left _ (layer _ he')
  have last : (S g).card * u^(g+1) ≤ R := by
    by_cases hg : g = 0
    · subst g
      have hu := up 0
      simp only [Nat.add_zero, Nat.zero_add, Nat.sub_zero, one_mul] at hu
      have hz := Nat.mul_le_mul_right (l+1) hu
      rw [Nat.choose_succ_right_eq] at hz
      have hd : (S 0).card * (l+1) ≤ n.choose l := by
        apply Nat.le_of_mul_le_mul_right (c := n-l) _ (by omega)
        simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hz
      simpa [R] using (Nat.mul_le_mul_left (S 0).card (show u ≤ l+1 by omega)).trans hd
    · have eqY (p) (hp : p ∈ S g) : M p = p.2 := by
        have H := prop _ _ hp
        exact Finset.eq_of_subset_of_card_le H.2.2.2.1 (by rw [H.2.1, H.2.2.2.2])
      have hd := lowerLast (S g) (l := l) (g := g) (fun p hp =>
        ⟨(prop _ p hp).1, (prop _ p hp).2.1, (memI (Finset.mem_filter.mp hp).1).2⟩) (by
          intro p hp q hq he
          exact injM (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1
            ((eqY p hp).trans (he.trans (eqY q hq).symm))) (freeS g)
      calc
        _ = ((S g).card * u) * u^g := by rw [pow_succ]; ring
        _ ≤ n.choose (l+g-1) * u^g :=
          Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ hul).trans hd)
        _ ≤ R := by rw [show l+g-1 = l+(g-1) by omega]; exact layer _ (by omega)
  have total := Finset.sum_le_sum early
  rw [← Finset.sum_mul, ← Finset.sum_mul] at total
  have allBd := Nat.add_le_add total last
  change I.card * (2*u^(g+1)) ≤ _
  rw [split, Finset.sum_range_succ]
  calc
    _ = ((∑ e ∈ Finset.range g, (S e).card) * u^(g+1) + (S g).card*u^(g+1))*2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right 2 allBd
    _ = ((∑ e ∈ Finset.range g, (e+1))*2+2)*R := by ring
    _ = _ := by rw [totalWeights]; dsimp [R]; ring

private theorem polynomialBound (g : ℕ) : g^2+g+2 ≤ 2*4^g := by
  induction g with
  | zero => decide
  | succ g ih =>
    rw [pow_succ 4]
    nlinarith

end PEqualNP.Outside.L_clb_636

theorem PEqualNP.Outside.L_clb_636 : ∃ c : ℕ, ∀ (n l g : ℕ) (S : Finset (Finset (Fin n) × Finset (Fin n))),
  (∀ p ∈ S, p.1.card = l ∧ p.2.card = l + g ∧ p.1 ⊆ p.2) →
  (∀ p ∈ S, ∀ q ∈ S, (p.1 \ q.2).card ≠ 1) →
  S.card * Nat.choose (min l (n - l - g)) g ≤ 2 ^ (c * g) * (Nat.choose n l * Nat.choose (n - l) g) := by
  classical
  refine ⟨2, ?_⟩
  intro n l g S hs hf
  by_cases hg : g = 0
  · subst g
    have diag (p) (hp : p ∈ S) : p.1 = p.2 :=
      Finset.eq_of_subset_of_card_le (hs p hp).2.2 (by simp [(hs p hp).1, (hs p hp).2.1])
    have bd : S.card ≤ (Finset.univ.powersetCard l : Finset (Finset (Fin n))).card := by
      apply Finset.card_le_card_of_injOn Prod.fst
      · intro p hp
        exact Finset.mem_powersetCard_univ.mpr (hs p hp).1
      · intro p hp q hq he
        exact Prod.ext he ((diag p hp).symm.trans (he.trans (diag q hq)))
    simpa [Finset.card_powersetCard] using bd
  let u := min l (n-l-g)
  change S.card * u.choose g ≤ _
  by_cases hu : u < g
  · simp [Nat.choose_eq_zero_of_lt hu]
  have hpos : 0 < u := by omega
  have hul : u ≤ l := min_le_left _ _
  have hun : u ≤ n-l-g := min_le_right _ _
  let A := S.image Prod.fst
  let B := S.image Prod.snd
  have hA (x) (hx : x ∈ A) : x.card = l := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact (hs p hp).1
  have hB (y) (hy : y ∈ B) : y.card = l+g := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
    exact (hs p hp).2.1
  have hF (x) (hx : x ∈ A) (y) (hy : y ∈ B) : (x \ y).card ≠ 1 := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
    exact hf p hp q hq
  have bound := L_clb_636.countLayers n l g A B (by omega) (by omega) hA hB hF
  let I := (A ×ˢ B).filter (fun p : Finset (Fin n) × Finset (Fin n) => p.1 ⊆ p.2)
  have hSI : S ⊆ I := by
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_image.mpr ⟨p, hp, rfl⟩, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩, (hs p hp).2.2⟩
  have bin : g.factorial * u.choose g ≤ u^(g+1) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose, pow_succ]
    exact (Nat.descFactorial_le_pow u g).trans (Nat.le_mul_of_pos_right _ hpos)
  rw [Nat.pow_mul]
  apply Nat.le_of_mul_le_mul_right (c := 2*g.factorial) _ (by positivity)
  calc
    _ = S.card * 2 * (g.factorial * u.choose g) := by ring
    _ ≤ S.card * 2 * u^(g+1) := Nat.mul_le_mul_left _ bin
    _ = S.card * (2*u^(g+1)) := Nat.mul_assoc _ _ _
    _ ≤ I.card * (2*u^(g+1)) := Nat.mul_le_mul_right _ (Finset.card_le_card hSI)
    _ ≤ _ := bound
    _ ≤ g.factorial * (2 * 4^g) * n.choose l * (n-l).choose g := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (L_clb_636.polynomialBound g)))
    _ = _ := by
      norm_num
      ring
