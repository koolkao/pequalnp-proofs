import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_567

private def close {n : ℕ} (S : Finset (Fin n)) (x : Fin n) (d : ℕ) : Prop :=
  x.val + 1 ≤ d ∨ ∃ a ∈ S, a < x ∧ x.val ≤ a.val + d

private def clears {n : ℕ} : ℕ → ℕ → Finset (Fin n) → Prop
  | 0, _, S => S = ∅
  | m + 1, f, S => ∃ x ∈ S, close S x (2 ^ f) ∧ clears m (f + 1) (S.erase x)

private theorem near_erase {n d : ℕ} {S : Finset (Fin n)} {x p : Fin n}
    (hx : close S x d) (hp : close S p d) : close (S.erase p) x (d * 2) := by
  rcases hx with hx | ⟨a, ha, hax, hxa⟩
  · exact Or.inl (by omega)
  by_cases h : a = p
  · subst a
    rcases hp with hp | ⟨b, hb, hbp, hpb⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨b, Finset.mem_erase.mpr ⟨ne_of_lt hbp, hb⟩, lt_trans hbp hax, by omega⟩
  · exact Or.inr ⟨a, Finset.mem_erase.mpr ⟨h, ha⟩, hax, by omega⟩

private theorem clears_erase {n m f : ℕ} {S : Finset (Fin n)} {p : Fin n}
    (hc : clears (m+1) f S) (hp : p ∈ S) (hn : close S p (2^f)) :
    clears m (f+1) (S.erase p) := by
  induction m generalizing f S with
  | zero =>
    obtain ⟨x, _, _, h⟩ := hc
    change S.erase x = ∅ at h
    by_cases he : p = x
    · simpa [he, clears] using h
    · have hh := Finset.mem_erase.mpr ⟨he, hp⟩
      rw [h] at hh
      exact False.elim (Finset.notMem_empty _ hh)
  | succ m ih =>
    obtain ⟨x, hx, hnx, h⟩ := hc
    by_cases he : p = x
    · simpa [he] using h
    · refine ⟨x, Finset.mem_erase.mpr ⟨Ne.symm he, hx⟩, ?_, ?_⟩
      · simpa [pow_succ] using near_erase hnx hn
      · rw [Finset.erase_right_comm]
        apply ih h (Finset.mem_erase.mpr ⟨he, hp⟩)
        simpa [pow_succ] using near_erase hn hnx

private theorem position_bound {n m f : ℕ} {S : Finset (Fin n)}
    (hc : clears m f S) (p : Fin n) (hp : p ∈ S) :
    p.val + 1 + 2^f ≤ 2^(f+m) := by
  induction m generalizing S p f with
  | zero =>
    change S = ∅ at hc
    simp [hc] at hp
  | succ m ih =>
    obtain ⟨x, hx, hn, h⟩ := hc
    have hpow : f + (m+1) = f+1+m := by omega
    rw [hpow]
    by_cases he : p = x
    · subst p
      rcases hn with hn | ⟨a, ha, hax, hxa⟩
      · have hle : 2^(f+1) ≤ 2^(f+1+m) := Nat.pow_le_pow_right (by decide) (by omega)
        rw [pow_succ] at hle
        omega
      · have hi := ih h a (Finset.mem_erase.mpr ⟨ne_of_lt hax, ha⟩)
        rw [pow_succ] at hi
        omega
    · have hi := ih h p (Finset.mem_erase.mpr ⟨he, hp⟩)
      rw [pow_succ] at hi
      omega

private def good {n : ℕ} (t : ℕ) (S : Finset (Fin n)) : Prop :=
  S.card ≤ t ∧ clears S.card (t-S.card) S

private theorem good_toggle {n t : ℕ} {S : Finset (Fin n)} {p : Fin n}
    (hp : p ∈ S) (hc : S.card ≤ t) (hn : close S p 1) :
    good t S ↔ good t (S.erase p) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr ⟨p, hp⟩)
  have he : (S.erase p).card = m := by rw [Finset.card_erase_of_mem hp, hm]; omega
  have hf : t-m = (t-S.card)+1 := by omega
  have hn' : close S p (2^(t-S.card)) := by
    have h1 : 0 < 2^(t-S.card) := Nat.two_pow_pos _
    rcases hn with h | ⟨a, ha, hax, hxa⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨a, ha, hax, by omega⟩
  simp only [good, he, hf]
  constructor
  · rintro ⟨_, hh⟩
    refine ⟨by omega, ?_⟩
    apply clears_erase (p := p) _ hp hn'
    exact hm ▸ hh
  · rintro ⟨_, hh⟩
    refine ⟨hc, ?_⟩
    rw [hm]
    exact ⟨p, hp, by simpa only [← hm] using hn', by simpa only [← hm] using hh⟩

private noncomputable def weight (F : Type) [Field F] {n : ℕ} (t : ℕ)
    (P : Finset (Fin n)) : F := by
  classical
  exact if good t P then (-1)^P.card else 0

private noncomputable def kernelVal (F : Type) [Field F] {n : ℕ} (t : ℕ)
    (Z : Finset (Fin n)) : F :=
  ∑ P : Finset (Fin n), if Z ⊆ P then weight F t P else 0

private theorem weight_empty (F : Type) [Field F] {n : ℕ} (t : ℕ) :
    weight F t (∅ : Finset (Fin n)) = 1 := by
  simp [weight, good, clears]

private theorem last_zero (F : Type) [Field F] {t : ℕ} {Z : Finset (Fin (2^t))}
    {p : Fin (2^t)} (hl : p.val + 1 = 2^t) (hp : p ∈ Z) :
    kernelVal F t Z = 0 := by
  apply Finset.sum_eq_zero
  intro P _
  by_cases hs : Z ⊆ P
  · have hg : ¬ good t P := by
      rintro ⟨hh, h⟩
      have he := position_bound h p (hs hp)
      rw [Nat.sub_add_cancel hh, hl] at he
      have := Nat.two_pow_pos (t - P.card)
      omega
    simp [hs, weight, hg]
  · simp [hs]

private theorem local_sum (F : Type) [Field F] {n t : ℕ} {Z : Finset (Fin n)}
    {p : Fin n} (hp : p ∉ Z) (hn : close Z p 1) :
    kernelVal F t Z = ∑ P ∈ (Finset.univ.erase p).powersetCard t,
      if Z ⊆ insert p P then weight F t P else 0 := by
  classical
  let A := (Finset.univ : Finset (Fin n)).erase p
  let term := fun P : Finset (Fin n) => if Z ⊆ P then weight F t P else 0
  have ha : p ∉ A := Finset.notMem_erase _ _
  have hall : Finset.univ = (insert p A).powerset := by simp [A]
  unfold kernelVal
  change ∑ P, term P = _
  rw [hall, Finset.sum_powerset_insert ha, ← Finset.sum_add_distrib]
  change _ = ∑ P ∈ A.powersetCard t, _
  rw [Finset.powersetCard_eq_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro P hP
  have hpa : P ⊆ A := Finset.mem_powerset.mp hP
  have hnp : p ∉ P := fun h => ha (hpa h)
  have hi : (insert p P).card = P.card+1 := Finset.card_insert_of_notMem hnp
  have hsub : Z ⊆ insert p P ↔ Z ⊆ P := by
    constructor
    · intro h i hi'
      exact (Finset.mem_insert.mp (h hi')).resolve_left (fun hh => hp (hh ▸ hi'))
    · exact fun h => h.trans (Finset.subset_insert _ _)
  by_cases hz : Z ⊆ P
  · have hnear : close (insert p P) p 1 := by
      rcases hn with h | ⟨a, ha', hlt, hle⟩
      · exact Or.inl h
      · exact Or.inr ⟨a, Finset.mem_insert_of_mem (hz ha'), hlt, hle⟩
    by_cases hlt : P.card < t
    · have he := good_toggle (p := p) (Finset.mem_insert_self p P)
          (show (insert p P).card ≤ t by omega) hnear
      rw [Finset.erase_insert hnp] at he
      by_cases hg : good t P <;> simp [term, hz, hsub, weight, he, hi, pow_succ, Nat.ne_of_lt hlt, hg]
    · have hbad : ¬ good t (insert p P) := fun h => by have := h.1; omega
      by_cases he : P.card = t
      · simp [term, hz, hsub, he, weight, hbad]
      · have hb : ¬ good t P := fun h => by have := h.1; omega
        simp [term, hz, hsub, he, weight, hbad, hb]
  · simp [term, hz, hsub]

private def misses {n b : ℕ} (y : Fin n → Finset (Fin b)) (x : Fin n → Fin b) :=
  Finset.univ.filter fun i => x i ∈ y i

private theorem full_columns (F : Type) [Field F] {n b t : ℕ}
    (H : Submodule F ((Fin n → Fin b) → F))
    (hH : ∀ y : Fin n → Finset (Fin b), (fun x => kernelVal F t (misses y x)) ∈ H) :
    H = ⊤ := by
  classical
  have hdelta (a : Fin n → Fin b) : (fun x => if x = a then (1:F) else 0) ∈ H := by
    let z : Finset (Fin n) → (Fin n → Fin b) → F := fun Q x =>
      if ∀ i ∉ Q, x i = a i then weight F t Q else 0
    have hz (P : Finset (Fin n)) : z P ∈ H := by
      refine Finset.strongDownwardInductionOn (p := fun Q => z Q ∈ H) (n := n) P ?_ (by simpa using P.card_le_univ)
      intro P ih _
      let y : Fin n → Finset (Fin b) := fun i => if i ∈ P then Finset.univ else Finset.univ.erase (a i)
      have he (x) (Q : Finset (Fin n)) :
          misses y x ⊆ Q ↔ P ⊆ Q ∧ ∀ i ∉ Q, x i = a i := by
        simp only [misses, Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and, y]
        constructor
        · intro h
          refine ⟨fun i hi => h (by simp [hi]), ?_⟩
          intro i hi
          by_contra hne
          exact hi (h (by split_ifs <;> simp [hne]))
        · rintro ⟨h, h'⟩ i hi
          by_contra hn
          have hp : i ∉ P := fun hh => hn (h hh)
          simp [hp, h' i hn] at hi
      let A := Finset.univ.filter (fun Q : Finset (Fin n) => P ⊆ Q)
      have hsum : ∑ Q ∈ A, z Q ∈ H := by
        convert hH y using 1
        ext x
        simp only [kernelVal, Finset.sum_apply, A, Finset.sum_filter, he, z]
        apply Finset.sum_congr rfl
        intro Q _
        split_ifs <;> tauto
      have hp : P ∈ A := by simp [A]
      rw [← Finset.add_sum_erase A (fun Q => z Q) hp] at hsum
      exact (H.add_mem_iff_left (H.sum_mem (fun Q hQ => ih (by simpa using Q.card_le_univ) (by
        have h := Finset.mem_erase.mp hQ
        exact lt_of_le_of_ne (Finset.mem_filter.mp h.2).2 h.1.symm)))).mp hsum
    have he : (fun x => if x = a then (1:F) else 0) = z ∅ := by
      funext x
      simp [z, weight_empty, funext_iff]
    rw [he]
    exact hz ∅
  apply top_unique
  intro f _
  have hmem := H.sum_mem (t := Finset.univ) (fun a _ => H.smul_mem (f a) (hdelta a))
  convert hmem using 1
  ext x
  simp [Finset.sum_apply, mul_ite]

private theorem gate_factors (F : Type) [Field F] {X Y : Type} {s d : ℕ}
    (v : Fin s → (Fin d → F)) (τ : Fin d → F)
    (pos : X → Fin s → Prop) (neg : Y → Fin s → Prop)
    (acc : ∀ x, τ ∈ Submodule.span F (v '' {j | pos x j}))
    (rej : ∀ y, τ ∉ Submodule.span F (v '' {j | neg y j})) :
    ∃ (a : X → Fin s → F) (c : Y → Fin s → F),
      (∀ x y, ∑ j, a x j * c y j = 1) ∧ (∀ x j, a x j ≠ 0 → pos x j) ∧
        (∀ y j, c y j ≠ 0 → ¬ neg y j) := by
  classical
  have hpos (x) : ∃ a : Fin s → F, (∑ j, a j • v j = τ) ∧ ∀ j, a j ≠ 0 → pos x j := by
    let S := Finset.univ.filter (pos x)
    have hm : τ ∈ Submodule.span F (v '' (S : Set (Fin s))) := by simpa [S] using acc x
    obtain ⟨a, ha⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' F).mp hm
    refine ⟨fun j => if j ∈ S then a j else 0, ?_, ?_⟩
    · simpa [ite_smul, ← Finset.sum_filter] using ha
    · intro j hj
      by_contra hn
      exact hj (by simp [S, hn])
  choose a ha hapos using hpos
  have hneg (y) : ∃ f : (Fin d → F) →ₗ[F] F, f τ = 1 ∧ ∀ j, neg y j → f (v j) = 0 := by
    let W := Submodule.span F (v '' {j | neg y j})
    have ht : W.mkQ τ ≠ 0 := fun h => rej y ((Submodule.Quotient.mk_eq_zero W).mp h)
    obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one F ht
    refine ⟨g.comp W.mkQ, hg, fun j hj => ?_⟩
    have hz : W.mkQ (v j) = 0 := (Submodule.Quotient.mk_eq_zero W).mpr (Submodule.subset_span ⟨j, hj, rfl⟩)
    simp [hz]
  choose f hf hfzero using hneg
  refine ⟨a, fun y j => f y (v j), ?_, hapos, fun y j hn hj => hn (hfzero y j hj)⟩
  intro x y
  have he := congrArg (f y) (ha x)
  simpa [map_sum, hf] using he

private def choices {n : ℕ} (t : ℕ) (p : Fin n) :=
  (Finset.univ.erase p).powersetCard t

private def residual {n : ℕ} (p : Fin n) (P : Finset (Fin n)) :=
  (insert p P)ᶜ

private theorem residual_size {n t : ℕ} (p : Fin n) (P : ↥(choices t p)) :
    (residual p P.val).card = n-(t+1) := by
  have ⟨hs, hc⟩ := Finset.mem_powersetCard.mp P.property
  have hp : p ∉ P.val := fun h => Finset.notMem_erase _ _ (hs h)
  rw [residual, Finset.card_compl, Finset.card_insert_of_notMem hp, hc, Fintype.card_fin]

private theorem lift_bound (F : Type) [Field F] {n b t s : ℕ} (hb : 0 < b) (ht : t+1 ≤ n)
    (a : (Fin n → Fin b) → Fin s → F) (c : (Fin n → Finset (Fin b)) → Fin s → F)
    (p : Fin s → Fin n)
    (hsum : ∀ x y, ∑ j, a x j * c y j = 1)
    (hrect : ∀ j,
      (∀ x y, a x j * c y j ≠ 0 → kernelVal F t (misses y x) = 0) ∨
      (∀ x y, a x j * c y j ≠ 0 → p j ∉ misses y x ∧ close (misses y x) (p j) 1)) :
    b^(t+1) ≤ s * (n-1).choose t := by
  classical
  let I := (j : Fin s) × (P : ↥(choices t (p j))) × (↥(residual (p j) P.val) → Fin b)
  let gen : I → (Fin n → Fin b) → F := fun ⟨j, P, u⟩ x =>
    if (fun i : ↥(residual (p j) P.val) => x i) = u then a x j else 0
  let H := Submodule.span F (Set.range gen)
  have hlocal (j) (P : ↥(choices t (p j))) (y : Fin n → Finset (Fin b)) :
      (fun x => (if misses y x ⊆ insert (p j) P.val then weight F t P.val else 0) * a x j) ∈ H := by
    let R := residual (p j) P.val
    let g (u : ↥R → Fin b) : F := if ∀ i : ↥R, u i ∉ y i then weight F t P.val else 0
    have h := H.sum_mem (t := Finset.univ) (fun u _ => H.smul_mem (g u)
        (Submodule.subset_span (Set.mem_range_self (f := gen) ⟨j, P, u⟩)))
    convert h using 1
    ext x
    have he : misses y x ⊆ insert (p j) P.val ↔ ∀ i : ↥R, x i ∉ y i := by
      constructor
      · intro hs i hi
        exact (Finset.mem_compl.mp i.property) (hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
      · intro hs i hi
        by_contra hn
        exact hs ⟨i, Finset.mem_compl.mpr hn⟩ (Finset.mem_filter.mp hi).2
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, gen]
    rw [Finset.sum_eq_single (fun i : ↥R => x i)]
    · rw [ite_eq_left (show (fun i : ↥(residual (p j) P.val) => x i) = (fun i : ↥R => x i) by rfl)]
      simp only [he, g]
    · intro u _ hu
      rw [ite_eq_right (show (fun i : ↥(residual (p j) P.val) => x i) ≠ u from Ne.symm hu), mul_zero]
    · simp

  have hterm (j) (y : Fin n → Finset (Fin b)) :
      (fun x => a x j * c y j * kernelVal F t (misses y x)) ∈ H := by
    rcases hrect j with h | h
    · convert H.zero_mem using 1
      ext x
      by_cases hz : a x j * c y j = 0
      · simp [hz]
      · simp [h x y hz]
    · have h' := H.smul_mem (c y j) (H.sum_mem (t := Finset.univ)
          (fun P _ => hlocal j P y))
      convert h' using 1
      ext x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_mul]
      by_cases hz : a x j * c y j = 0
      · rcases mul_eq_zero.mp hz with hz | hz <;> simp [hz]
      · obtain ⟨hp, hc⟩ := h x y hz
        rw [local_sum F hp hc]
        let B := fun P : Finset (Fin n) => if misses y x ⊆ insert (p j) P then weight F t P else 0
        change _ * (∑ P ∈ choices t (p j), B P) = c y j * ((∑ P : ↥(choices t (p j)), B P.val) * a x j)
        rw [Finset.sum_coe_sort (choices t (p j)) B]
        ring
  have htop : H = ⊤ := by
    apply full_columns F (t := t)
    intro y
    have h := H.sum_mem (t := Finset.univ) (fun j _ => hterm j y)
    convert h using 1
    ext x
    simp [Finset.sum_apply, ← Finset.sum_mul, hsum]
  have hdim := finrank_range_le_card (R := F) gen
  change Module.finrank F H ≤ Fintype.card I at hdim
  rw [htop] at hdim
  have hcard (j : Fin s) : Fintype.card (↥(choices t (p j))) = (n-1).choose t := by
    rw [Fintype.card_coe, choices, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  simp only [I, Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
    residual_size, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hdim
  simp only [finrank_top, Module.finrank_pi, Fintype.card_fun, Fintype.card_fin] at hdim
  change b^n ≤ ∑ j : Fin s, (choices t (p j)).card * b^(n-(t+1)) at hdim
  simp only [← Fintype.card_coe, hcard, Finset.sum_const,
    nsmul_eq_mul, ← Nat.mul_assoc] at hdim
  apply Nat.le_of_mul_le_mul_right (c := b^(n-(t+1))) _ (Nat.pow_pos hb)
  rw [← pow_add, Nat.add_sub_of_le ht]
  simpa using hdim

private def hole {n : ℕ} (Z : Finset (Fin n)) (i : ℕ) : ℕ :=
  if h : 0 < i ∧ i ≤ n then
    if (⟨i-1, by omega⟩ : Fin n) ∈ Z then i else i-1
  else i-1

private theorem hole_bounds {n : ℕ} (Z : Finset (Fin n)) (i : ℕ) :
    i-1 ≤ hole Z i ∧ hole Z i ≤ i := by
  unfold hole
  split_ifs <;> omega

private def indexAt {n : ℕ} (hn : 0 < n) (j : ℕ) : Fin n :=
  ⟨min (j-1) (n-1), by omega⟩

private theorem collision {n i j : ℕ} (hn : 0 < n) {Z : Finset (Fin n)}
    (hlt : i < j) (he : hole Z i = hole Z j) :
    if j ≤ n then indexAt hn j ∉ Z ∧ close Z (indexAt hn j) 1
    else ∃ p ∈ Z, p.val + 1 = n := by
  obtain ⟨hi₁, hi₂⟩ := hole_bounds Z i
  obtain ⟨hj₁, hj₂⟩ := hole_bounds Z j
  have hj : j = i+1 := by omega
  have hi : hole Z i = i := by omega
  have hr : hole Z j = j-1 := by omega
  have leftMem (h : 0 < i) : ∃ q ∈ Z, q.val+1 = i := by
    unfold hole at hi
    split at hi
    · rename_i h'
      split at hi
      · rename_i hh
        exact ⟨⟨i-1, by omega⟩, hh, by dsimp; omega⟩
      · omega
    · omega
  split
  · rename_i hn'
    have hh : 0 < j ∧ j ≤ n := ⟨by omega, hn'⟩
    have hv : (indexAt hn j).val = j-1 := by simp [indexAt, Nat.min_eq_left (by omega : j-1 ≤ n-1)]
    have hp : indexAt hn j ∉ Z := by
      rw [hole, dite_eq_left hh] at hr
      have eqp : indexAt hn j = ⟨j-1, by omega⟩ := Fin.ext hv
      rw [eqp]
      split at hr
      · omega
      · assumption
    refine ⟨hp, ?_⟩
    by_cases h : i = 0
    · exact Or.inl (by omega)
    · obtain ⟨q, hq, hvq⟩ := leftMem (by omega)
      exact Or.inr ⟨q, hq, (show q.val < (indexAt hn j).val by omega), by omega⟩
  · rename_i hh
    obtain ⟨q, hq, hvq⟩ := leftMem (by omega)
    exact ⟨q, hq, by have := q.isLt; omega⟩

private theorem collide_both {n i j : ℕ} (hn : 0 < n) {Z : Finset (Fin n)}
    (hne : i ≠ j) (he : hole Z i = hole Z j) :
    if max i j ≤ n then indexAt hn (max i j) ∉ Z ∧ close Z (indexAt hn (max i j)) 1
    else ∃ p ∈ Z, p.val+1 = n := by
  rcases lt_or_gt_of_ne hne with h | h
  · simpa only [max_eq_right h.le] using collision hn h he
  · simpa only [max_eq_left h.le] using collision hn h he.symm

private theorem completeMap {A B : Type} [Fintype B] (f g : A → B)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ e : Equiv.Perm B, ∀ u, e (f u) = g u := by
  classical
  let q := (Equiv.ofInjective f hf).symm.trans (Equiv.ofInjective g hg)
  let r : ↥((Set.range f)ᶜ) ≃ ↥((Set.range g)ᶜ) := Fintype.equivOfCardEq (by
    rw [Fintype.card_compl_set, Fintype.card_compl_set, Fintype.card_congr q])
  let e := (Equiv.Set.sumCompl (Set.range f)).symm.trans
    ((q.sumCongr r).trans (Equiv.Set.sumCompl (Set.range g)))
  refine ⟨e, fun u => ?_⟩
  have hf' := Equiv.Set.sumCompl_apply_inl (Set.range f) (Equiv.ofInjective f hf u)
  have h : (Equiv.Set.sumCompl (Set.range f)).symm (f u) =
      Sum.inl ((Equiv.ofInjective f hf) u) :=
    (Equiv.symm_apply_eq _).mpr hf'.symm
  change (Equiv.Set.sumCompl (Set.range g)) ((q.sumCongr r)
    ((Equiv.Set.sumCompl (Set.range f)).symm (f u))) = g u
  rw [h]
  change (q ((Equiv.ofInjective f hf) u)).val = g u
  simp [q]

private def ptr {n b : ℕ} (hb : 0 < b) (x : Fin n → Fin b) (g : ℕ) : Fin b :=
  if h : 0 < g ∧ g ≤ n then x ⟨g-1, by omega⟩ else ⟨0,hb⟩

private def digit {b : ℕ} (hb : 0 < b) (i : ℕ) : Fin b := ⟨i % b, Nat.mod_lt _ hb⟩

private theorem color_bound {n k b : ℕ} (hk : (n+2)*b ≤ k) (_hb : 0 < b)
    (Z : Finset (Fin n)) (i : Fin k) (a : Fin b) :
    hole Z (i.val / b) * b + a.val < k-1 := by
  let g := i.val / b
  have hi := i.isLt
  have ha := a.isLt
  have hnear := (hole_bounds Z g).2
  have hstep : hole Z g * b + a.val < (hole Z g + 1)*b := by
    rw [Nat.add_mul, one_mul]
    omega
  by_cases h : g ≤ n
  · have h₁ := Nat.mul_le_mul_right b (show hole Z g + 1 ≤ n+1 by omega)
    have h₂ : (n+2)*b = (n+1)*b + b := Nat.succ_mul _ _
    change hole Z g * b + _ < _
    omega
  · have he : hole Z g = g-1 := by simp [hole, h]
    have hd := Nat.div_add_mod' i.val b
    change g*b + _ = _ at hd
    rw [he, Nat.sub_add_cancel (by omega : 1 ≤ g)] at hstep
    change hole Z g * b + _ < _
    rw [he]
    omega

private theorem pair_eq {b h₁ h₂ : ℕ} (hb : 0 < b) {a₁ a₂ : Fin b}
    (he : h₁*b + a₁.val = h₂*b + a₂.val) : h₁ = h₂ ∧ a₁ = a₂ := by
  have hv := congrArg (fun z => z / b) he
  simp [Nat.add_comm, Nat.add_mul_div_right, hb, Nat.div_eq_of_lt a₁.isLt,
    Nat.div_eq_of_lt a₂.isLt] at hv
  refine ⟨hv, Fin.ext ?_⟩
  rwa [hv, Nat.add_left_cancel_iff] at he

private def colorCode {n k b : ℕ} (hb : 0 < b) (hk : (n+2)*b ≤ k)
    (y : Fin n → Finset (Fin b)) (i : Fin k) (u : Fin b) : Fin (k-1) :=
  let tag := u + digit hb i.val
  ⟨hole (misses y (fun _ => u)) (i.val / b) * b + tag.val, color_bound hk hb _ i tag⟩

private theorem encoded {n k b : ℕ} (hb : 0 < b) (hk : (n+2)*b ≤ k) :
    ∃ (C : (Fin n → Fin b) → Fin k → Fin (k-1))
      (χ : (Fin n → Finset (Fin b)) → Fin k × Fin (k-1) → Fin (k-1)),
      (∀ y i col, (Finset.univ.filter (fun u => χ y (i,u) = col)).card = 1) ∧
      ∀ x y i j, i ≠ j → χ y (i,C x i) = χ y (j,C x j) →
        i.val / b ≠ j.val / b ∧
        hole (misses y x) (i.val / b) = hole (misses y x) (j.val / b) := by
  classical
  let : NeZero b := ⟨by omega⟩
  have hbk : b ≤ k-1 := by
    have : 2*b ≤ (n+2)*b := Nat.mul_le_mul_right _ (by omega)
    omega
  let f (u : Fin b) : Fin (k-1) := Fin.castLE hbk u
  have hf : Function.Injective f := fun a c h => Fin.ext (congrArg (Fin.val (n := k-1)) h)
  have hinj (y : Fin n → Finset (Fin b)) (i : Fin k) :
      Function.Injective (colorCode hb hk y i) := by
    intro u w h
    have he := (pair_eq hb (congrArg Fin.val h)).2
    exact add_right_cancel he
  choose e he using fun y i => completeMap f (colorCode hb hk y i) hf (hinj y i)
  refine ⟨fun x i => f (ptr hb x (i.val / b)), fun y z => e y z.1 z.2, ?_, ?_⟩
  · intro y i col
    apply Finset.card_eq_one.mpr
    refine ⟨(e y i).symm col, ?_⟩
    ext u
    simp [(e y i).eq_symm_apply]
  · intro x y i j hij h
    change e y i (f (ptr hb x (i.val / b))) = e y j (f (ptr hb x (j.val / b))) at h
    rw [he, he] at h
    obtain ⟨hh, ht⟩ := pair_eq hb (congrArg Fin.val h)
    have hv (g : ℕ) : hole (misses y (fun _ => ptr hb x g)) g = hole (misses y x) g := by
      by_cases ha : 0 < g ∧ g ≤ n
      · simp [hole, ha, ptr, misses]
      · simp [hole, ha]
    refine ⟨?_, (hv _).symm.trans (hh.trans (hv _))⟩
    intro hg
    change ptr hb x (i.val / b) + digit hb i.val = ptr hb x (j.val / b) + digit hb j.val at ht
    rw [hg] at ht
    have hd := congrArg Fin.val (add_left_cancel ht)
    change i.val % b = j.val % b at hd
    apply hij
    apply Fin.ext
    have hi := Nat.div_add_mod' i.val b
    rw [hg, hd, Nat.div_add_mod'] at hi
    exact hi.symm

private theorem hardBound (k s d : ℕ) (v : Fin s → (Fin d → ZMod 2)) (τ : Fin d → ZMod 2)
  (ℓ : Fin s → (Fin k × Fin (k - 1)) × (Fin k × Fin (k - 1))) :
  (∀ j : Fin s, (ℓ j).1.1 ≠ (ℓ j).2.1) →
  (∀ c : Fin k → Fin (k - 1),
    τ ∈ Submodule.span (ZMod 2) (Set.image v {j : Fin s |
      c (ℓ j).1.1 = (ℓ j).1.2 ∧ c (ℓ j).2.1 = (ℓ j).2.2})) →
  (∀ χ : Fin k × Fin (k - 1) → Fin (k - 1),
    (∀ (i : Fin k) (col : Fin (k - 1)),
      (Finset.univ.filter (fun u : Fin (k - 1) => χ (i, u) = col)).card = 1) →
    τ ∉ Submodule.span (ZMod 2) (Set.image v {j : Fin s | χ (ℓ j).1 ≠ χ (ℓ j).2})) →
  ∀ (t b : ℕ), 0 < b → (2^t+2)*b ≤ k →
    b^(t+1) ≤ s * (2^t-1).choose t := by
  classical
  intro hdiff acc rej t b hb hk
  let n := 2^t
  have hn : 0 < n := Nat.two_pow_pos _
  obtain ⟨C, χ, hbal, hχ⟩ := encoded (n := n) hb hk
  let pos (x : Fin n → Fin b) (j : Fin s) :=
    C x (ℓ j).1.1 = (ℓ j).1.2 ∧ C x (ℓ j).2.1 = (ℓ j).2.2
  let neg (y : Fin n → Finset (Fin b)) (j : Fin s) := χ y (ℓ j).1 ≠ χ y (ℓ j).2
  obtain ⟨a, c, hsum, ha, hc⟩ := gate_factors (ZMod 2) v τ pos neg
    (fun x => acc (C x)) (fun y => rej (χ y) (hbal y))
  let r (j : Fin s) := max ((ℓ j).1.1.val / b) ((ℓ j).2.1.val / b)
  apply lift_bound (ZMod 2) (n := n) hb Nat.lt_two_pow_self a c
    (fun j => indexAt hn (r j)) hsum
  intro j
  have geom (x y) (h : a x j * c y j ≠ 0) := by
    obtain ⟨h₁,h₂⟩ := ha x j (left_ne_zero_of_mul h)
    have he : χ y (ℓ j).1 = χ y (ℓ j).2 := not_ne_iff.mp (hc y j (right_ne_zero_of_mul h))
    obtain ⟨hd, he'⟩ := hχ x y (ℓ j).1.1 (ℓ j).2.1 (hdiff j) (by
      simpa only [h₁,h₂] using he)
    exact collide_both hn hd he'
  by_cases hh : r j ≤ n
  · right
    intro x y h
    have hg := geom x y h
    change (if r j ≤ n then _ else _) at hg
    rw [ite_eq_left hh] at hg
    exact hg
  · left
    intro x y h
    have hg := geom x y h
    change (if r j ≤ n then _ else _) at hg
    rw [ite_eq_right hh] at hg
    obtain ⟨q,hq,hv⟩ := hg
    exact last_zero (ZMod 2) hv hq

end PEqualNP.Outside.L_clb_567

theorem PEqualNP.Outside.L_clb_567 : ∀ C : ℕ, ∃ k₀ : ℕ, ∀ (k s d : ℕ) (v : Fin s → (Fin d → ZMod 2)) (τ : Fin d → ZMod 2)
  (ℓ : Fin s → (Fin k × Fin (k - 1)) × (Fin k × Fin (k - 1))),
  k₀ ≤ k → τ ≠ 0 →
  (∀ j : Fin s, (ℓ j).1.1 ≠ (ℓ j).2.1) →
  (∀ c : Fin k → Fin (k - 1),
    τ ∈ Submodule.span (ZMod 2) (Set.image v {j : Fin s |
      c (ℓ j).1.1 = (ℓ j).1.2 ∧ c (ℓ j).2.1 = (ℓ j).2.2})) →
  (∀ χ : Fin k × Fin (k - 1) → Fin (k - 1),
    (∀ (i : Fin k) (col : Fin (k - 1)),
      (Finset.univ.filter (fun u : Fin (k - 1) => χ (i, u) = col)).card = 1) →
    τ ∉ Submodule.span (ZMod 2) (Set.image v {j : Fin s | χ (ℓ j).1 ≠ χ (ℓ j).2})) →
  k ^ C < s := by
  intro C
  let m := 2^C+2
  let D := (2^C-1).choose C
  let A := (2*m)^C * D
  refine ⟨(A+1)*m, ?_⟩
  intro k s d v τ ℓ hk _ hdiff acc rej
  have hm : 0 < m := Nat.zero_lt_succ _
  let b := k / m
  have hA : A+1 ≤ b := (Nat.le_div_iff_mul_le hm).mpr hk
  have hb : 0 < b := by omega
  have hbound := L_clb_567.hardBound k s d v τ ℓ hdiff acc rej C b hb (Nat.mul_div_le k m)
  change b^(C+1) ≤ s*D at hbound
  have hk' : k ≤ (2*m)*b := calc
    k ≤ m*(b+1) := (Nat.lt_mul_div_succ k hm).le
    _ ≤ m*(b+b) := Nat.mul_le_mul_left _ (by omega)
    _ = (2*m)*b := by ring
  by_contra! hs
  have hle : b^C*b ≤ b^C*A := calc
    b^C*b = b^(C+1) := (pow_succ _ _).symm
    _ ≤ s*D := hbound
    _ ≤ ((2*m)*b)^C * D := Nat.mul_le_mul_right _ (hs.trans (Nat.pow_le_pow_left hk' _))
    _ = b^C*A := by rw [mul_pow]; dsimp [A]; ring
  have := Nat.le_of_mul_le_mul_left hle (Nat.pow_pos hb)
  omega
