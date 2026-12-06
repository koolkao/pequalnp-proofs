import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_652

namespace L_clb_504

def close {n : ℕ} (S : Finset (Fin n)) (x : Fin n) (d : ℕ) : Prop :=
  x.val + 1 ≤ d ∨ ∃ a ∈ S, a < x ∧ x.val ≤ a.val + d

def clears {n : ℕ} : ℕ → ℕ → Finset (Fin n) → Prop
  | 0, _, S => S = ∅
  | m + 1, f, S => ∃ x ∈ S, close S x (2 ^ f) ∧ clears m (f + 1) (S.erase x)

theorem near_erase {n d : ℕ} {S : Finset (Fin n)} {x p : Fin n}
    (hx : close S x d) (hp : close S p d) : close (S.erase p) x (d * 2) := by
  rcases hx with hx | ⟨a, ha, hax, hxa⟩
  · exact Or.inl (by omega)
  by_cases h : a = p
  · subst a
    rcases hp with hp | ⟨b, hb, hbp, hpb⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨b, Finset.mem_erase.mpr ⟨ne_of_lt hbp, hb⟩, lt_trans hbp hax, by omega⟩
  · exact Or.inr ⟨a, Finset.mem_erase.mpr ⟨h, ha⟩, hax, by omega⟩

theorem clears_erase {n m f : ℕ} {S : Finset (Fin n)} {p : Fin n}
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

theorem position_bound {n m f : ℕ} {S : Finset (Fin n)}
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

def good {n : ℕ} (t : ℕ) (S : Finset (Fin n)) : Prop :=
  S.card ≤ t ∧ clears S.card (t-S.card) S

theorem good_toggle {n t : ℕ} {S : Finset (Fin n)} {p : Fin n}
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

noncomputable def weight (F : Type) [Field F] {n : ℕ} (t : ℕ)
    (P : Finset (Fin n)) : F := by
  classical
  exact if good t P then (-1)^P.card else 0

noncomputable def kernelVal (F : Type) [Field F] {n : ℕ} (t : ℕ)
    (Z : Finset (Fin n)) : F :=
  ∑ P : Finset (Fin n), if Z ⊆ P then weight F t P else 0

theorem weight_empty (F : Type) [Field F] {n : ℕ} (t : ℕ) :
    weight F t (∅ : Finset (Fin n)) = 1 := by
  simp [weight, good, clears]

theorem last_zero (F : Type) [Field F] {t : ℕ} {Z : Finset (Fin (2^t))}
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

theorem local_sum (F : Type) [Field F] {n t : ℕ} {Z : Finset (Fin n)}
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

def misses {n b : ℕ} (y : Fin n → Finset (Fin b)) (x : Fin n → Fin b) :=
  Finset.univ.filter fun i => x i ∈ y i

theorem full_columns (F : Type) [Field F] {n b t : ℕ}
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

theorem gate_factors (F : Type) [Field F] {X Y : Type} {s d : ℕ}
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

def choices {n : ℕ} (t : ℕ) (p : Fin n) :=
  (Finset.univ.erase p).powersetCard t

def residual {n : ℕ} (p : Fin n) (P : Finset (Fin n)) :=
  (insert p P)ᶜ

theorem residual_size {n t : ℕ} (p : Fin n) (P : ↥(choices t p)) :
    (residual p P.val).card = n-(t+1) := by
  have ⟨hs, hc⟩ := Finset.mem_powersetCard.mp P.property
  have hp : p ∉ P.val := fun h => Finset.notMem_erase _ _ (hs h)
  rw [residual, Finset.card_compl, Finset.card_insert_of_notMem hp, hc, Fintype.card_fin]

theorem lift_bound (F : Type) [Field F] {n b t s : ℕ} (hb : 0 < b) (ht : t+1 ≤ n)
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

theorem balance {k b h : ℕ} (base : Fin h) (D : Fin k → Fin b → Fin h) :
    ∃ χ : Fin k × Fin (b*h) → Fin h,
      (∀ i col, (Finset.univ.filter (fun u => χ (i,u) = col)).card = b) ∧
      ∀ i u, χ (i,finProdFinEquiv (u,base)) = D i u := by
  classical
  let e (i : Fin k) : Fin (b*h) ≃ Fin b × Fin h :=
    finProdFinEquiv.symm.trans (Equiv.prodCongrRight fun u => Equiv.swap base (D i u))
  refine ⟨fun z => (e z.1 z.2).2, ?_, ?_⟩
  · intro i col
    trans (Finset.univ : Finset (Fin b)).card
    swap
    · simp
    apply Finset.card_bij' (fun u _ => (e i u).1) (fun a _ => (e i).symm (a,col))
    · simp
    · simp
    · intro u hu
      have he := (Finset.mem_filter.mp hu).2
      change (e i u).2 = col at he
      rw [← he, Prod.mk.eta, Equiv.symm_apply_apply]
    · simp
  · simp [e]

def hole {n : ℕ} (Z : Finset (Fin n)) (i : ℕ) : ℕ :=
  if h : 0 < i ∧ i ≤ n then
    if (⟨i-1, by omega⟩ : Fin n) ∈ Z then i else i-1
  else i-1

theorem hole_bounds {n : ℕ} (Z : Finset (Fin n)) (i : ℕ) :
    i-1 ≤ hole Z i ∧ hole Z i ≤ i := by
  unfold hole
  split_ifs <;> omega

def indexAt {n : ℕ} (hn : 0 < n) (j : ℕ) : Fin n :=
  ⟨min (j-1) (n-1), by omega⟩

theorem collision {n i j : ℕ} (hn : 0 < n) {Z : Finset (Fin n)}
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

theorem encode {n k b : ℕ} (hk : n+2 ≤ k) (hb : 0 < b) :
    ∃ (C : (Fin n → Fin b) → Fin k → Fin (b*(k-1)))
      (χ : (Fin n → Finset (Fin b)) → Fin k × Fin (b*(k-1)) → Fin (k-1)),
      (∀ y i col, (Finset.univ.filter (fun u => χ y (i,u) = col)).card = b) ∧
      ∀ x y i, (χ y (i, C x i)).val = hole (misses y x) i.val := by
  classical
  let base : Fin (k-1) := ⟨0, by omega⟩
  let ptr (x : Fin n → Fin b) (i : Fin k) : Fin b :=
    if h : 0 < i.val ∧ i.val ≤ n then x ⟨i.val-1, by omega⟩ else ⟨0,hb⟩
  let D (y : Fin n → Finset (Fin b)) (i : Fin k) (u : Fin b) : Fin (k-1) :=
    ⟨hole (misses y (fun _ => u)) i.val, by
      unfold hole
      have := i.isLt
      split_ifs <;> omega⟩
  choose χ hbal hχ using fun y => balance base (D y)
  refine ⟨fun x i => finProdFinEquiv (ptr x i,base), χ, hbal, ?_⟩
  intro x y i
  rw [hχ]
  change hole (misses y (fun _ => ptr x i)) i.val = _
  by_cases hh : 0 < i.val ∧ i.val ≤ n
  · simp [hole, ptr, hh, misses]
  · simp [hole, hh]

theorem collide_both {n i j : ℕ} (hn : 0 < n) {Z : Finset (Fin n)}
    (hne : i ≠ j) (he : hole Z i = hole Z j) :
    if max i j ≤ n then indexAt hn (max i j) ∉ Z ∧ close Z (indexAt hn (max i j)) 1
    else ∃ p ∈ Z, p.val+1 = n := by
  rcases lt_or_gt_of_ne hne with h | h
  · simpa only [max_eq_right h.le] using collision hn h he
  · simpa only [max_eq_left h.le] using collision hn h he.symm



theorem partiteFloor : ∀ (F : Type) [Field F] (t k b s d : ℕ) (v : Fin s → (Fin d → F)) (τ : Fin d → F)
  (ℓ : Fin s → (Fin k × Fin (b * (k - 1))) × (Fin k × Fin (b * (k - 1)))),
  τ ≠ 0 → 2 ^ t + 2 ≤ k → 2 ≤ b →
  (∀ j : Fin s, (ℓ j).1.1 ≠ (ℓ j).2.1) →
  (∀ c : Fin k → Fin (b * (k - 1)),
    τ ∈ Submodule.span F (Set.image v {j : Fin s |
      c (ℓ j).1.1 = (ℓ j).1.2 ∧ c (ℓ j).2.1 = (ℓ j).2.2})) →
  (∀ χ : Fin k × Fin (b * (k - 1)) → Fin (k - 1),
    (∀ (i : Fin k) (col : Fin (k - 1)),
      (Finset.univ.filter (fun u : Fin (b * (k - 1)) => χ (i, u) = col)).card = b) →
    τ ∉ Submodule.span F (Set.image v {j : Fin s | χ (ℓ j).1 ≠ χ (ℓ j).2})) →
  (b - 1) ^ (t + 1) ≤ s * (2 ^ t - 1).choose t := by
  classical
  intro F _ t k b s d v τ ℓ _ hk hb hdiff acc rej
  let n := 2^t
  have hn : 0 < n := Nat.two_pow_pos _
  obtain ⟨C, χ, hbal, hχ⟩ := encode (n := n) hk (show 0 < b by omega)
  let pos (x : Fin n → Fin b) (j : Fin s) :=
    C x (ℓ j).1.1 = (ℓ j).1.2 ∧ C x (ℓ j).2.1 = (ℓ j).2.2
  let neg (y : Fin n → Finset (Fin b)) (j : Fin s) := χ y (ℓ j).1 ≠ χ y (ℓ j).2
  obtain ⟨a, c, hsum, ha, hc⟩ := gate_factors F v τ pos neg
    (fun x => acc (C x)) (fun y => rej (χ y) (hbal y))
  let r (j : Fin s) := max (ℓ j).1.1.val (ℓ j).2.1.val
  apply le_trans (Nat.pow_le_pow_left (Nat.sub_le b 1) (t+1))
  apply lift_bound F (n := n) (by omega) Nat.lt_two_pow_self a c
    (fun j => indexAt hn (r j)) hsum
  intro j
  have geom (x y) (h : a x j * c y j ≠ 0) := by
    obtain ⟨h₁,h₂⟩ := ha x j (left_ne_zero_of_mul h)
    have he : χ y (ℓ j).1 = χ y (ℓ j).2 := not_ne_iff.mp (hc y j (right_ne_zero_of_mul h))
    have he' : (χ y ((ℓ j).1.1, C x (ℓ j).1.1)).val = (χ y ((ℓ j).2.1, C x (ℓ j).2.1)).val := by
      simpa only [h₁,h₂] using congrArg Fin.val he
    rw [hχ, hχ] at he'
    exact collide_both hn (fun hh => hdiff j (Fin.ext hh)) he'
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
    exact last_zero F hv hq


open Finset

def degree {q : ℕ} (A : Finset (Finset (Fin q))) (S : Finset (Fin q)) :=
  (A.filter (S ⊆ ·)).card

theorem spreadCore {q R : ℕ} (hR : 0 < R) (A : Finset (Finset (Fin q))) :
    ∃ S : Finset (Fin q), A.card ≤ R^S.card * degree A S ∧
      ∀ Y : Finset (Fin q), Disjoint S Y →
        R^Y.card * degree A (S ∪ Y) ≤ degree A S := by
  classical
  let weight (S : Finset (Fin q)) := R^S.card * degree A S
  obtain ⟨S,_,hmax⟩ := Finset.exists_max_image univ weight Finset.univ_nonempty
  refine ⟨S,?_,?_⟩
  · simpa [weight,degree] using hmax ∅ (mem_univ _)
  · intro Y hY
    have hh := hmax (S ∪ Y) (mem_univ _)
    simp only [weight,card_union_of_disjoint hY,pow_add,mul_assoc] at hh
    exact Nat.le_of_mul_le_mul_left hh (pow_pos hR _)

theorem degreeBound {q k : ℕ} (A : Finset (Finset (Fin q))) (S : Finset (Fin q))
    (hA : ∀ K ∈ A, K.card = k) :
    degree A S ≤ (q-S.card).choose (k-S.card) := by
  classical
  let T := A.filter (S ⊆ ·)
  have h := Finset.card_le_card_of_injOn (s := T) (t := Sᶜ.powersetCard (k-S.card))
    (fun K => K \ S) (by
      intro K hK
      obtain ⟨hK,hS⟩ := mem_filter.mp hK
      apply mem_powersetCard.mpr
      refine ⟨fun i hi => mem_compl.mpr (mem_sdiff.mp hi).2,?_⟩
      rw [card_sdiff_of_subset hS,hA K hK]) (by
      intro K hK L hL he
      have h₁ := sdiff_union_of_subset (mem_filter.mp hK).2
      have h₂ := sdiff_union_of_subset (mem_filter.mp hL).2
      exact h₁.symm.trans ((congrArg (· ∪ S) he).trans h₂))
  simpa [degree,T,card_compl] using h

theorem chooseRatio (q k s : ℕ) (hk : k ≤ q) (hs : s ≤ k) :
    q^s * (q - s).choose (k - s) ≤ k^s * q.choose k := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hsk : s < k := by omega
    have hsq : s < q := by omega
    have hr : (q-s) = (q-(s+1))+1 := by omega
    have ht : (k-s) = (k-(s+1))+1 := by omega
    have he := Nat.choose_mul_succ_eq (q-(s+1)) (k-(s+1))
    have he' : (q-s) * (q-(s+1)).choose (k-(s+1)) = (k-s) * (q-s).choose (k-s) := by
      have hc := Nat.choose_succ_right_eq (q-s) (k-(s+1))
      have hx : q-s - (k-(s+1)) = q-(s+1)+1 - (k-(s+1)) := by omega
      rw [← ht] at hc
      rw [← hr] at he
      nlinarith only [he,hc,hx]
    have hscale : q*(k-s) ≤ k*(q-s) := by
      have hks := Nat.sub_add_cancel hsk.le
      have hqs := Nat.sub_add_cancel hsq.le
      have hh := Nat.mul_le_mul_right s hk
      nlinarith only [hks,hqs,hh]
    have hh := Nat.mul_le_mul_right ((q-s).choose (k-s)) hscale
    have hstep : q * (q-(s+1)).choose (k-(s+1)) ≤ k * (q-s).choose (k-s) := by
      refine Nat.le_of_mul_le_mul_left ?_ (show 0 < q-s by omega)
      · calc
          _ = q * ((q-s) * (q-(s+1)).choose (k-(s+1))) := by ring
          _ = q * ((k-s) * (q-s).choose (k-s)) := by rw [he']
          _ ≤ _ := by convert hh using 1 <;> ring
    calc
      _ = q^s * (q * (q-(s+1)).choose (k-(s+1))) := by ring
      _ ≤ q^s * (k * (q-s).choose (k-s)) := Nat.mul_le_mul_left _ hstep
      _ = k * (q^s * (q-s).choose (k-s)) := by ring
      _ ≤ k * (k^s * q.choose k) := Nat.mul_le_mul_left _ (ih hsk.le)
      _ = _ := by ring

theorem boundedCore {q k R b D : ℕ} (hk : k ≤ q) (hR : 0 < R)
    (hb : 1 < b) (hscale : b*(R*k) ≤ q) (hq : 0 < q)
    (A : Finset (Finset (Fin q))) (hA : ∀ K ∈ A, K.card = k)
    (hdensity : q.choose k ≤ b^D * A.card) :
    ∃ S : Finset (Fin q), S.card ≤ D ∧ 0 < degree A S ∧
      ∀ Y : Finset (Fin q), Disjoint S Y →
        R^Y.card * degree A (S ∪ Y) ≤ degree A S := by
  obtain ⟨S,hS,hs⟩ := spreadCore hR A
  have hpos : 0 < q.choose k := Nat.choose_pos hk
  have ha : 0 < A.card := by
    by_contra! he
    simp [Nat.eq_zero_of_le_zero he] at hdensity
    omega
  have hd : 0 < degree A S := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,mul_zero] at hS
    omega
  obtain ⟨K,hK⟩ := Finset.card_pos.mp hd
  have hsk := Finset.card_le_card (mem_filter.mp hK).2
  rw [hA K (mem_filter.mp hK).1] at hsk
  have hcount := (Nat.mul_le_mul_left (q^S.card) (degreeBound A S hA)).trans
    (chooseRatio q k S.card hk hsk)
  refine ⟨S,?_,hd,hs⟩
  have hl : b^S.card * A.card ≤ b^D * A.card := by
    refine Nat.le_of_mul_le_mul_left ?_ (pow_pos hq S.card)
    calc
      q^S.card*(b^S.card*A.card) ≤ q^S.card*(b^S.card*(R^S.card*degree A S)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hS)
      _ = (b*R)^S.card * (q^S.card * degree A S) := by rw [mul_pow]; ring
      _ ≤ (b*R)^S.card * (k^S.card * q.choose k) := Nat.mul_le_mul_left _ hcount
      _ = (b*(R*k))^S.card * q.choose k := by simp only [mul_pow]; ring
      _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left hscale _) hdensity
  exact (Nat.pow_le_pow_iff_right hb).mp (Nat.le_of_mul_le_mul_right hl ha)

theorem overlapTail {q R i : ℕ} (A : Finset (Finset (Fin q))) (S K : Finset (Fin q))
    (hdis : Disjoint S K)
    (hs : ∀ Y : Finset (Fin q), Disjoint S Y →
      R^Y.card * degree A (S ∪ Y) ≤ degree A S) :
    R^i * (A.filter (fun L => S ⊆ L ∧ i ≤ (K ∩ L).card)).card ≤
      K.card.choose i * degree A S := by
  classical
  let H (Y : Finset (Fin q)) := A.filter (S ∪ Y ⊆ ·)
  have hcover : A.filter (fun L => S ⊆ L ∧ i ≤ (K ∩ L).card) ⊆
      (K.powersetCard i).biUnion H := by
    intro L hL
    obtain ⟨ha,hsL,hc⟩ := mem_filter.mp hL
    obtain ⟨Y,hY,hy⟩ := Finset.exists_subset_card_eq hc
    have hYK := hY.trans inter_subset_left
    have hYL := hY.trans inter_subset_right
    exact mem_biUnion.mpr ⟨Y,mem_powersetCard.mpr ⟨hYK,hy⟩,
      mem_filter.mpr ⟨ha,union_subset hsL hYL⟩⟩
  calc
    _ ≤ R^i * ∑ Y ∈ K.powersetCard i, (H Y).card :=
      Nat.mul_le_mul_left _ ((card_le_card hcover).trans card_biUnion_le)
    _ = ∑ Y ∈ K.powersetCard i, (R^i * (H Y).card) := Finset.mul_sum ..
    _ ≤ ∑ _Y ∈ K.powersetCard i, degree A S := by
      apply sum_le_sum
      intro Y hY
      obtain ⟨hyk,hy⟩ := mem_powersetCard.mp hY
      simpa only [hy,degree,H] using hs Y (hdis.mono_right hyk)
    _ = _ := by simp


noncomputable def fills {q n : ℕ} (K : Finset (Fin q)) (B : Finset (Fin n)) :
    Finset (Fin q → Fin n) := by
  classical
  exact univ.filter fun x => Set.BijOn x K B

theorem fills_mem {q n} {K : Finset (Fin q)} {B : Finset (Fin n)} {x : Fin q → Fin n} :
    x ∈ fills K B ↔ Set.BijOn x K B := by classical simp [fills]

noncomputable def joinMap {q n} (K : Finset (Fin q)) (B : Finset (Fin n))
    (e : ↥K ≃ ↥B) (f : ↥Kᶜ → Fin n) (v : Fin q) : Fin n :=
  if h : v ∈ K then e ⟨v,h⟩ else f ⟨v,mem_compl.mpr h⟩

theorem joinGood {q n} (K : Finset (Fin q)) (B : Finset (Fin n))
    (e : ↥K ≃ ↥B) (f : ↥Kᶜ → Fin n) : joinMap K B e f ∈ fills K B := by
  apply fills_mem.mpr
  refine ⟨?_,?_,?_⟩
  · intro v hv
    simp [joinMap,show v ∈ K from hv]
  · intro v hv u hu he
    have h : e ⟨v,hv⟩ = e ⟨u,hu⟩ := Subtype.ext (by
      simpa [joinMap,show v ∈ K from hv,show u ∈ K from hu] using he)
    exact congrArg Subtype.val (e.injective h)
  · intro b hb
    obtain ⟨u,hu⟩ := e.surjective ⟨b,hb⟩
    exact ⟨u.val,u.property,by simpa [joinMap,u.property] using congrArg Subtype.val hu⟩

noncomputable def fillsEquiv {q n} (K : Finset (Fin q)) (B : Finset (Fin n)) :
    ↥(fills K B) ≃ ((↥K ≃ ↥B) × (↥Kᶜ → Fin n)) where
  toFun x := ⟨(fills_mem.mp x.property).equiv _, fun v => x.val v.val⟩
  invFun p := ⟨joinMap K B p.1 p.2,joinGood K B p.1 p.2⟩
  left_inv x := by
    apply Subtype.ext
    funext v
    by_cases hv : v ∈ K <;> simp [joinMap,hv,Set.BijOn.equiv]
  right_inv p := by
    apply Prod.ext
    · ext v
      simp [Set.BijOn.equiv,joinMap,v.property]
    · funext v
      simp [joinMap,mem_compl.mp v.property]

theorem fillsCard {q n} (K : Finset (Fin q)) (B : Finset (Fin n)) (hc : K.card = B.card) :
    (fills K B).card = K.card.factorial * n^(q-K.card) := by
  classical
  let e : ↥K ≃ ↥B := Fintype.equivOfCardEq (by simpa using hc)
  have he := Fintype.card_equiv e
  simpa [he,card_compl] using Fintype.card_congr (fillsEquiv K B)

theorem fiberBound {q n : ℕ} (K L : Finset (Fin q)) (B : Finset (Fin n))
    (F : Finset (Fin q → Fin n)) (hf : ∀ x ∈ F, x ∈ fills L B)
    (heq : ∀ x ∈ F, ∀ y ∈ F, ∀ v ∈ K, x v = y v) :
    F.card ≤ (L \ K).card.factorial * n^(q-(K ∪ L).card) := by
  classical
  by_cases hn : F.Nonempty
  · obtain ⟨z,hz⟩ := hn
    let T := L \ K
    let C := T.image z
    have hzL := fills_mem.mp (hf z hz)
    have hh (x : ↥F) : Set.BijOn x.val (T : Set (Fin q)) (C : Set (Fin n)) := by
      obtain ⟨hm,hi,hs⟩ := fills_mem.mp (hf _ x.property)
      refine ⟨?_,hi.mono (fun _ h => (mem_sdiff.mp h).1),?_⟩
      · intro v hv
        obtain ⟨hvL,hvK⟩ := mem_sdiff.mp hv
        obtain ⟨u,hu,hux⟩ := hzL.surjOn (hm hvL)
        refine mem_image.mpr ⟨u,mem_sdiff.mpr ⟨hu,?_⟩,hux⟩
        intro huk
        have he := (heq x.val x.property z hz u huk).trans hux
        exact hvK ((hi hu hvL he) ▸ huk)
      · intro b hb
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
        obtain ⟨hvL,hvK⟩ := mem_sdiff.mp hv
        obtain ⟨u,hu,heu⟩ := hs (hzL.mapsTo hvL)
        refine ⟨u,mem_sdiff.mpr ⟨hu,?_⟩,heu⟩
        intro huk
        have he := (heq z hz x.val x.property u huk).trans heu
        exact hvK ((hzL.injOn hu hvL he) ▸ huk)
    let code (x : ↥F) : (↥T ≃ ↥C) × (↥(K ∪ L)ᶜ → Fin n) :=
      ⟨(hh x).equiv _,fun v => x.val v.val⟩
    have hinj : Function.Injective code := by
      intro x y h
      apply Subtype.ext
      funext v
      by_cases hv : v ∈ K
      · exact heq _ x.property _ y.property _ hv
      by_cases hl : v ∈ L
      · exact congrArg Subtype.val (Equiv.congr_fun (congrArg Prod.fst h) ⟨v,mem_sdiff.mpr ⟨hl,hv⟩⟩)
      · exact congrFun (congrArg Prod.snd h) ⟨v,by simp [hv,hl]⟩
    have h := Fintype.card_le_of_injective code hinj
    rw [Fintype.card_prod] at h
    change Fintype.card ↥F ≤ Fintype.card (↥T ≃ ↥C) * _ at h
    let e : ↥T ≃ ↥C := (hh ⟨z,hz⟩).equiv _
    rw [Fintype.card_equiv e] at h
    simpa only [Fintype.card_coe,Fintype.card_fun,card_compl,Fintype.card_fin,T] using h
  · simp [not_nonempty_iff_eq_empty.mp hn]

theorem fillsInterBound {q n} (K L : Finset (Fin q)) (B : Finset (Fin n)) :
    (fills K B ∩ fills L B).card ≤
      K.card.factorial * (L \ K).card.factorial * n^(q-(K ∪ L).card) := by
  classical
  let T := fills K B ∩ fills L B
  by_cases hn : T.Nonempty
  · let code (x : Fin q → Fin n) : ↥K ≃ ↥B := if h : x ∈ fills K B then
      (fills_mem.mp h).equiv _ else (fills_mem.mp (mem_inter.mp hn.choose_spec).1).equiv _
    have hf : T.card ≤ ((L \ K).card.factorial * n^(q-(K ∪ L).card)) *
          (univ : Finset (↥K ≃ ↥B)).card := by
      apply Finset.card_le_mul_card_image_of_maps_to (f := code) (fun _ _ => mem_univ _) _
      intro e _
      apply fiberBound
      · intro x hx
        exact (mem_inter.mp (mem_filter.mp hx).1).2
      · intro x hx y hy v hv
        obtain ⟨hx,hex⟩ := mem_filter.mp hx
        obtain ⟨hy,hey⟩ := mem_filter.mp hy
        have he := hex.trans hey.symm
        simp only [code,dite_eq_left (mem_inter.mp hx).1,dite_eq_left (mem_inter.mp hy).1] at he
        exact congrArg Subtype.val (Equiv.congr_fun he ⟨v,hv⟩)
    rw [card_univ,Fintype.card_equiv (code hn.choose),Fintype.card_coe] at hf
    simpa only [T,mul_comm,mul_left_comm,mul_assoc] using hf
  · change T.card ≤ _
    simp [not_nonempty_iff_eq_empty.mp hn]

theorem relativePair {q n h} (K L : Finset (Fin q)) (B : Finset (Fin n))
    (hK : K.card = h) (hL : L.card = h) :
    h.choose (K ∩ L).card * (n^q * (fills K B ∩ fills L B).card) ≤
      (h.factorial * n^(q-h))^2 * n^(K ∩ L).card := by
  let i := (K ∩ L).card
  have hi : i ≤ h := hK ▸ card_le_card (inter_subset_left (s₁ := K) (s₂ := L))
  have hsub : (L \ K).card = h-i := by
    have hdis : Disjoint (L \ K) (K ∩ L) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      exact (mem_sdiff.mp hx).2 (mem_inter.mp hy).1
    have he : (L \ K) ∪ (K ∩ L) = L := by ext x; simp; tauto
    have hh := card_union_of_disjoint hdis
    rw [he,hL] at hh
    dsimp only [i]
    omega
  have hqu : (K ∪ L).card ≤ q := by simpa using (K ∪ L).card_le_univ
  have hqk : h ≤ q := by simpa [hK] using K.card_le_univ
  have hu := card_union_add_card_inter K L
  rw [hK,hL] at hu
  have he : q+(q-(K ∪ L).card) = ((q-h)*2)+(K ∩ L).card := by omega
  have hn : n^q*n^(q-(K ∪ L).card) = (n^(q-h))^2*n^i := by
    rw [← pow_add,he,pow_add,pow_mul]
  have hfac : h.choose i * (h-i).factorial ≤ h.factorial := calc
    _ ≤ (h.choose i * (h-i).factorial) * i.factorial :=
      Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
    _ = _ := by rw [mul_right_comm,Nat.choose_mul_factorial_mul_factorial hi]
  have H := fillsInterBound K L B
  rw [hK,hsub] at H
  calc
    _ ≤ h.choose i * (n^q * (h.factorial * (h-i).factorial * n^(q-(K ∪ L).card))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ H)
    _ = (h.choose i*(h-i).factorial)*h.factorial*(n^q*n^(q-(K ∪ L).card)) := by ring
    _ ≤ h.factorial*h.factorial*(n^q*n^(q-(K ∪ L).card)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hfac)
    _ = _ := by rw [hn]; ring

theorem layerBound {q n h R b i} (K : Finset (Fin q)) (B : Finset (Fin n))
    (F : Finset (Finset (Fin q))) (hK : K.card = h) (hF : ∀ L ∈ F, L.card = h)
    (hs : ∀ Y, R^Y.card * degree F Y ≤ F.card) (hR : b*n ≤ R) (hi : i ≤ h) :
    b^i * (∑ L ∈ F.filter (fun L => (K ∩ L).card = i),
      n^q * (fills K B ∩ fills L B).card) ≤ F.card*(h.factorial*n^(q-h))^2 := by
  classical
  let T := F.filter (fun L => (K ∩ L).card = i)
  let a := (h.factorial*n^(q-h))^2
  have ho := overlapTail (R := R) (i := i) F ∅ K (by simp)
    (fun Y _ => by simpa [degree] using hs Y)
  have hT : T ⊆ F.filter (fun L => ∅ ⊆ L ∧ i ≤ (K ∩ L).card) := by
    intro L hL
    obtain ⟨hL,he⟩ := mem_filter.mp hL
    exact mem_filter.mpr ⟨hL,empty_subset _,he.ge⟩
  have hc := (Nat.mul_le_mul (Nat.pow_le_pow_left hR i) (card_le_card hT)).trans ho
  have hc' : (b*n)^i*T.card ≤ h.choose i * F.card := by simpa [degree,hK] using hc
  have hp := Nat.choose_pos hi
  apply Nat.le_of_mul_le_mul_left _ hp
  calc
    _ = b^i * ∑ L ∈ T, (h.choose i * (n^q * (fills K B ∩ fills L B).card)) := by
      simp only [Finset.mul_sum,T]
      apply sum_congr rfl
      intro L _
      ring
    _ ≤ b^i * ∑ _L ∈ T, (a*n^i) := by
      apply Nat.mul_le_mul_left _ (sum_le_sum _)
      intro L hL
      obtain ⟨hL,he⟩ := mem_filter.mp hL
      simpa [he,a] using relativePair K L B hK (hF _ hL)
    _ = ((b*n)^i*T.card)*a := by simp [mul_pow]; ring
    _ ≤ (h.choose i * F.card)*a := Nat.mul_le_mul_right _ hc'
    _ = _ := by ring

theorem decay {b a : ℕ} (hb : 2 ≤ b) (l : ℕ) (f : ℕ → ℕ)
    (he : ∀ i < l, b^i*f i ≤ a) : ∑ i ∈ range l, f i ≤ 2*a := by
  induction l generalizing f with
  | zero => simp
  | succ l ih =>
    have h := ih (fun i => b*f (i+1)) (by
      intro i hi
      simpa only [pow_succ,mul_assoc] using he (i+1) (by omega))
    rw [← Finset.mul_sum] at h
    have htail := (Nat.mul_le_mul_right _ hb).trans h
    have h0 := he 0 (Nat.succ_pos _)
    simp only [pow_zero,one_mul] at h0
    rw [sum_range_succ']
    omega

theorem sumLayers {q n h R b} (K : Finset (Fin q)) (B : Finset (Fin n))
    (F : Finset (Finset (Fin q))) (hK : K.card = h) (hF : ∀ L ∈ F, L.card = h)
    (hs : ∀ Y, R^Y.card * degree F Y ≤ F.card) (hR : b*n ≤ R) (hb : 2 ≤ b) :
    b*n^q*(∑ L ∈ F, (fills K B ∩ fills L B).card) ≤
      (b+2)*(F.card*(h.factorial*n^(q-h))^2) := by
  classical
  let f (i : ℕ) := ∑ L ∈ F.filter (fun L => (K ∩ L).card = i),
    n^q*(fills K B ∩ fills L B).card
  let a := F.card*(h.factorial*n^(q-h))^2
  have he (i) (hi : i ≤ h) : b^i*f i ≤ a := layerBound K B F hK hF hs hR hi
  have ht := decay hb h (fun i => b*f (i+1)) (by
    intro i hi
    simpa only [pow_succ,mul_assoc] using he (i+1) hi)
  rw [← Finset.mul_sum] at ht
  have hzero : f 0 ≤ a := by simpa using he 0 (Nat.zero_le _)
  have hmax (L : Finset (Fin q)) (_ : L ∈ F) : (K ∩ L).card ∈ range (h+1) :=
    mem_range.mpr (by have := card_le_card (inter_subset_left (s₁ := K) (s₂ := L)); omega)
  have heq := sum_fiberwise_of_maps_to hmax (fun L => n^q*(fills K B ∩ fills L B).card)
  change ∑ i ∈ range (h+1), f i = _ at heq
  rw [sum_range_succ', ← Finset.mul_sum] at heq
  change _ ≤ (b+2)*a
  have h₁ := Nat.mul_le_mul_left b hzero
  calc
    _ = b*(n^q*∑ L ∈ F, (fills K B ∩ fills L B).card) := by ring
    _ = _ := by rw [← heq]
    _ ≤ (b+2)*a := by nlinarith only [ht,h₁]

theorem cauchyCover {ι α : Type} [DecidableEq α] (F : Finset ι) (E : ι → Finset α) :
    (∑ K ∈ F, (E K).card)^2 ≤ (F.biUnion E).card * ∑ K ∈ F, ∑ L ∈ F, (E K ∩ E L).card := by
  classical
  let P := F.biUnion E
  let v (K : ι) (x : α) : ℕ := if x ∈ E K then 1 else 0
  have hone (K) (hK : K ∈ F) : ∑ x ∈ P, v K x = (E K).card := by
    rw [show (∑ x ∈ P, v K x) = (P.filter (· ∈ E K)).card from (card_filter ..).symm]
    congr 1
    ext x
    simp only [mem_filter,and_iff_right_iff_imp]
    exact fun hx => mem_biUnion.mpr ⟨K,hK,hx⟩
  have htwo (K L) (hK : K ∈ F) :
      ∑ x ∈ P, v K x * v L x = (E K ∩ E L).card := by
    have hh : ∑ x ∈ P, v K x * v L x = (P.filter (· ∈ E K ∩ E L)).card := by
      rw [card_filter]
      apply sum_congr rfl
      intro x _
      by_cases hx : x ∈ E K <;> by_cases hy : x ∈ E L <;> simp [v,hx,hy]
    rw [hh]
    congr 1
    ext x
    simp only [mem_filter,and_iff_right_iff_imp]
    exact fun hx => mem_biUnion.mpr ⟨K,hK,(mem_inter.mp hx).1⟩
  have h := Finset.sum_mul_sq_le_sq_mul_sq P (fun _ => 1) (fun x => ∑ K ∈ F, v K x)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at h
  rw [Finset.sum_comm] at h
  rw [sum_congr rfl hone] at h
  convert h using 2
  symm
  calc
    (∑ x ∈ P, (∑ K ∈ F, v K x)^2) =
        ∑ x ∈ P, ∑ K ∈ F, ∑ L ∈ F, v K x*v L x := by simp only [pow_two,Finset.sum_mul_sum]
    _ = ∑ K ∈ F, ∑ L ∈ F, ∑ x ∈ P, v K x*v L x := by
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro K _
      rw [Finset.sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro K hk
      exact sum_congr rfl (fun L _ => htwo K L hk)

theorem rainbowDensity {q n h R b} (B : Finset (Fin n)) (F : Finset (Finset (Fin q)))
    (hB : B.card = h) (hF : ∀ L ∈ F, L.card = h)
    (hs : ∀ Y, R^Y.card * degree F Y ≤ F.card) (hR : b*n ≤ R) (hb : 2 ≤ b)
    (hn : 0 < n) (hne : F.Nonempty) :
    b * n^q ≤ (b+2) * (F.biUnion (fun K => fills K B)).card := by
  classical
  let E (K : Finset (Fin q)) := fills K B
  let w := h.factorial * n^(q-h)
  have hw : 0 < w := Nat.mul_pos (Nat.factorial_pos _) (pow_pos hn _)
  have hf : 0 < F.card := card_pos.mpr hne
  have hcard K (hk : K ∈ F) : (E K).card = w := by
    rw [show E K = fills K B from rfl,fillsCard K B ((hF K hk).trans hB.symm),hF K hk]
  have h₁ := cauchyCover F E
  rw [sum_congr rfl hcard,sum_const,nsmul_eq_mul] at h₁
  have h₂ := sum_le_sum (s := F) (fun K hk => sumLayers K B F (hF K hk) hF hs hR hb)
  rw [← Finset.mul_sum,sum_const,nsmul_eq_mul] at h₂
  let z := (F.biUnion E).card
  have h₃ := (Nat.mul_le_mul_left (b*n^q) h₁).trans (show _ ≤ z*(F.card*((b+2)*(F.card*w^2))) from by
    change b*n^q*(z*_) ≤ _
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left z h₂)
  change _ ≤ (b+2)*z
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (Nat.mul_pos hf hw) 2)
  convert h₃ using 1
  ring

noncomputable def badColors {q n} (F : Finset (Finset (Fin q))) (B : Finset (Fin n)) :
    Finset (Fin q → Fin n) := (F.biUnion (fun K => fills K B))ᶜ

theorem badColors_mem {q n} {F : Finset (Finset (Fin q))} {B : Finset (Fin n)}
    {x : Fin q → Fin n} : x ∈ badColors F B ↔ ∀ K ∈ F, ¬ Set.BijOn x K B := by
  classical simp [badColors,fills_mem]

theorem separateTrials {l q n} (φ : Fin q → Fin (l+1))
    (F : Finset (Finset (Fin q))) (B : Finset (Fin n)) :
    (badColors F B).card * (n^q)^l ≤
      ∏ i : Fin (l+1), (badColors (F.filter (fun K => ∀ v ∈ K, φ v = i)) B).card := by
  classical
  let Q := Fin q → Fin n
  let D (i : Fin (l+1)) := if i = 0 then badColors F B else univ
  let T (i : Fin (l+1)) := badColors (F.filter (fun K => ∀ v ∈ K, φ v = i)) B
  let flip (x : Fin (l+1) → Q) (i : Fin (l+1)) (v : Fin q) := x (Equiv.swap 0 (φ v) i) v
  have hi : Function.Injective flip := by
    intro x y h
    funext i v
    have hh := congrFun (congrFun h (Equiv.swap 0 (φ v) i)) v
    simpa [flip] using hh
  have hmap : Set.MapsTo flip (Fintype.piFinset D) (Fintype.piFinset T) := by
    intro x hx
    apply Fintype.mem_piFinset.mpr
    intro i
    apply badColors_mem.mpr
    intro K hK hh
    obtain ⟨hK,hφ⟩ := mem_filter.mp hK
    have hz : x 0 ∈ badColors F B := by
      simpa [D] using Fintype.mem_piFinset.mp hx 0
    apply badColors_mem.mp hz K hK
    apply hh.congr
    intro v hv
    simp [flip,hφ v hv]
  have H := card_le_card_of_injOn flip hmap hi.injOn
  rw [Fintype.card_piFinset,Fintype.card_piFinset,Fin.prod_univ_succ] at H
  simpa [D,Q,T] using H

def channel {l n} (i : Fin l) (u : Fin n) : Fin (l*n) := finProdFinEquiv (i,u)

theorem channel_inj {l n} (i : Fin l) : Function.Injective (channel (n := n) i) :=
  fun _ _ h => congrArg Prod.snd (finProdFinEquiv.injective h)

theorem channelMatch {q l n} (K : Finset (Fin q)) (B : Finset (Fin n)) (i : Fin l)
    (φ : Fin q → Fin l) (x : Fin q → Fin n)
    (hh : Set.BijOn (fun v => channel (φ v) (x v)) K (B.image (channel i))) :
    (∀ v ∈ K, φ v = i) ∧ Set.BijOn x K B := by
  have hv v (h : v ∈ K) : φ v = i ∧ x v ∈ B := by
    obtain ⟨u,hu,he⟩ := mem_image.mp (hh.mapsTo h)
    have hpair := finProdFinEquiv.injective he
    have hx : u = x v := congrArg Prod.snd hpair
    exact ⟨(congrArg Prod.fst hpair).symm,hx ▸ hu⟩
  refine ⟨fun v h => (hv v h).1,fun v h => (hv v h).2,?_,?_⟩
  · intro v hv' u hu' he
    apply hh.injOn hv' hu'
    simp [(hv v hv').1,(hv u hu').1,he]
  · intro u hu
    obtain ⟨v,hv',he⟩ := hh.surjOn (mem_image_of_mem (channel i) hu)
    exact ⟨v,hv',congrArg Prod.snd (finProdFinEquiv.injective he)⟩

theorem channelTotal {q l n h R b} (B : Finset (Fin n)) (F : Finset (Finset (Fin q)))
    (hB : B.card = h) (hF : ∀ L ∈ F, L.card = h)
    (hs : ∀ Y, R^Y.card * degree F Y ≤ F.card) (hR : b*(l*n) ≤ R) (hb : 2 ≤ b)
    (hl : 0 < l) (hn : 0 < n) (hne : F.Nonempty) (i : Fin l) :
    b*(∑ φ : Fin q → Fin l,
      (badColors (F.filter (fun K => ∀ v ∈ K, φ v = i)) B).card) ≤ 2*(l*n)^q := by
  classical
  let C := B.image (channel i)
  let D (φ : Fin q → Fin l) := badColors (F.filter (fun K => ∀ v ∈ K, φ v = i)) B
  let P := F.biUnion (fun K => fills K C)
  have hC : C.card = h := (card_image_of_injective _ (channel_inj i)).trans hB
  have hp := rainbowDensity C F hC hF hs hR hb (Nat.mul_pos hl hn) hne
  have hu : P.card ≤ (l*n)^q := by simpa using P.card_le_univ
  change b*(l*n)^q ≤ (b+2)*P.card at hp
  let E := badColors F C
  have hE : E.card = (l*n)^q-P.card := by simp [E,badColors,P,card_compl]
  have bound : b*E.card ≤ 2*(l*n)^q := by
    have hh := Nat.sub_add_cancel hu
    rw [hE]
    nlinarith only [hp,hh,hu]
  let code (p : (φ : Fin q → Fin l) × ↥(D φ)) (v : Fin q) := channel (p.1 v) (p.2.val v)
  have hmap (p) : code p ∈ E := by
    apply badColors_mem.mpr
    intro K hK hk
    obtain ⟨hφ,hbij⟩ := channelMatch K B i p.1 p.2.val hk
    exact badColors_mem.mp p.2.property K (mem_filter.mpr ⟨hK,hφ⟩) hbij
  let f (p) : ↥E := ⟨code p,hmap p⟩
  have hi : Function.Injective f := by
    rintro ⟨φ,x⟩ ⟨ψ,y⟩ hh
    have he v := finProdFinEquiv.injective (congrFun (congrArg Subtype.val hh) v)
    have hφ : φ = ψ := funext fun v => congrArg Prod.fst (he v)
    subst ψ
    congr 1
    exact Subtype.ext (funext fun v => congrArg Prod.snd (he v))
  have hc := Fintype.card_le_of_injective f hi
  simp only [Fintype.card_sigma,Fintype.card_coe] at hc
  exact (Nat.mul_le_mul_left b hc).trans bound

theorem rainbowAmplified {q l n h R b} (B : Finset (Fin n)) (F : Finset (Finset (Fin q)))
    (hB : B.card = h) (hF : ∀ L ∈ F, L.card = h)
    (hs : ∀ Y, R^Y.card * degree F Y ≤ F.card) (hR : b*((l+1)*n) ≤ R) (hb : 2 ≤ b)
    (hn : 0 < n) (hne : F.Nonempty) :
    b^(l+1)*(badColors F B).card ≤ (2*(l+1))^(l+1)*n^q := by
  classical
  let T (φ : Fin q → Fin (l+1)) (i : Fin (l+1)) :=
    badColors (F.filter (fun K => ∀ v ∈ K, φ v = i)) B
  have ht := sum_le_sum (s := univ) (fun (i : Fin (l+1)) _ =>
    channelTotal B F hB hF hs hR hb (Nat.succ_pos _) hn hne i)
  simp only [Finset.mul_sum] at ht
  rw [Finset.sum_comm] at ht
  have hav : ∑ φ, (∑ i, b*(T φ i).card) ≤
      ∑ _φ : Fin q → Fin (l+1), (2*(l+1)*n^q) := by
    convert ht using 1
    simp [mul_pow]
    ring
  obtain ⟨φ,_,hφ⟩ := Finset.exists_le_of_sum_le univ_nonempty hav
  have hx (i : Fin (l+1)) : b*(T φ i).card ≤ 2*(l+1)*n^q :=
    (Finset.single_le_sum (fun j _ => Nat.zero_le (b*(T φ j).card)) (mem_univ i)).trans hφ
  have hprod := Finset.prod_le_prod (s := univ) (fun i _ => hx i)
  rw [Finset.prod_mul_distrib] at hprod
  simp only [prod_const,card_univ,Fintype.card_fin,mul_pow] at hprod
  have hz := (Nat.mul_le_mul_left (b^(l+1)) (separateTrials φ F B)).trans hprod
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (pow_pos hn q) l)
  convert hz using 1
  · ring
  · rw [mul_pow,pow_succ (n^q) l]
    ring

theorem deletePairs {q k} (A : Finset (Finset (Fin q))) (T : Finset (Fin q))
    (hA : ∀ K ∈ A, K.card = k) :
    A.card ≤ (A.filter (fun K => (K ∩ T).card ≤ 1)).card +
      T.card.choose 2 * (q-2).choose (k-2) := by
  classical
  let H (Y : Finset (Fin q)) := A.filter (Y ⊆ ·)
  have hsub : A.filter (fun K => ¬ (K ∩ T).card ≤ 1) ⊆ (T.powersetCard 2).biUnion H := by
    intro K hK
    obtain ⟨hK,ht⟩ := mem_filter.mp hK
    obtain ⟨Y,hY,hy⟩ := exists_subset_card_eq (show 2 ≤ (K ∩ T).card by omega)
    exact mem_biUnion.mpr ⟨Y,mem_powersetCard.mpr ⟨hY.trans inter_subset_right,hy⟩,
      mem_filter.mpr ⟨hK,hY.trans inter_subset_left⟩⟩
  have hh := (card_le_card hsub).trans card_biUnion_le
  have hb : (∑ Y ∈ T.powersetCard 2, (H Y).card) ≤ T.card.choose 2 * (q-2).choose (k-2) := calc
    _ ≤ ∑ _Y ∈ T.powersetCard 2, (q-2).choose (k-2) := by
      apply sum_le_sum
      intro Y hY
      simpa only [H,degree,(mem_powersetCard.mp hY).2] using degreeBound A Y hA
    _ = _ := by simp
  have he := card_filter_add_card_filter_not (s := A) (fun K => (K ∩ T).card ≤ 1)
  omega

def HasLink {q} (A : Finset (Finset (Fin q))) (k R : ℕ) (S : Finset (Fin q)) :=
  ∃ F : Finset (Finset (Fin q)), F.Nonempty ∧
    (∀ L ∈ F, L.card = k-S.card ∧ Disjoint S L ∧ S ∪ L ∈ A) ∧
    ∀ Y : Finset (Fin q), R^Y.card * degree F Y ≤ F.card

theorem extractLink {q k R} (A : Finset (Finset (Fin q))) (S : Finset (Fin q))
    (hA : ∀ K ∈ A, K.card = k) (hd : 0 < degree A S)
    (hs : ∀ Y : Finset (Fin q), Disjoint S Y → R^Y.card*degree A (S ∪ Y) ≤ degree A S) :
    HasLink A k R S := by
  classical
  let T := A.filter (S ⊆ ·)
  let f (K : Finset (Fin q)) := K \ S
  let F := T.image f
  have hi : Set.InjOn f T := by
    intro K hK L hL he
    have ht := sdiff_union_of_subset (mem_filter.mp hK).2
    have hu := sdiff_union_of_subset (mem_filter.mp hL).2
    exact ht.symm.trans ((congrArg (· ∪ S) he).trans hu)
  have hc : F.card = degree A S := card_image_of_injOn hi
  have hl L (hL : L ∈ F) : L.card = k-S.card ∧ Disjoint S L ∧ S ∪ L ∈ A := by
    obtain ⟨K,hK,rfl⟩ := mem_image.mp hL
    obtain ⟨hK,hS⟩ := mem_filter.mp hK
    exact ⟨by simp only [f,card_sdiff_of_subset hS,hA K hK],disjoint_sdiff,by simpa only [f,union_sdiff_of_subset hS] using hK⟩
  refine ⟨F,card_pos.mp (hc ▸ hd),hl,?_⟩
  intro Y
  by_cases hdis : Disjoint S Y
  · have hb : degree F Y ≤ degree A (S ∪ Y) := by
      unfold degree
      apply card_le_card_of_injOn (fun L => S ∪ L)
      · intro L hL
        obtain ⟨hL,hY⟩ := mem_filter.mp hL
        exact mem_filter.mpr ⟨(hl L hL).2.2,Finset.union_subset_union_right hY⟩
      · intro L hL M hM he
        have h₁ := (hl L (mem_filter.mp hL).1).2.1
        have h₂ := (hl M (mem_filter.mp hM).1).2.1
        change S ∪ L = S ∪ M at he
        ext x
        by_cases hx : x ∈ S
        · have hL' := disjoint_left.mp h₁ hx
          have hM' := disjoint_left.mp h₂ hx
          simp [hL',hM']
        · simpa [hx] using (show x ∈ S ∪ L ↔ x ∈ S ∪ M from he ▸ Iff.rfl)
    rw [hc]
    exact (Nat.mul_le_mul_left _ hb).trans (hs Y hdis)
  · have he : degree F Y = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro L hL
      obtain ⟨hL,hY⟩ := mem_filter.mp hL
      exact hdis ((hl L hL).2.1.mono_right hY)
    simp [he]

def used {q} : List (Finset (Fin q)) → Finset (Fin q)
  | [] => ∅
  | S :: ss => S ∪ used ss

def thin {q} : List (Finset (Fin q)) → Prop
  | [] => True
  | S :: ss => (S ∩ used ss).card ≤ 1 ∧ thin ss

theorem coreList {q k R b D r : ℕ} (hk : k ≤ q) (hR : 0 < R)
    (hb : 1 < b) (hscale : b*(R*k) ≤ q) (hq : 0 < q)
    (A : Finset (Finset (Fin q))) (hA : ∀ K ∈ A, K.card = k)
    (hp : q.choose k ≤ b^D*(q-2).choose (k-2))
    (hdens : ((r*D).choose 2 + 1)*(q-2).choose (k-2) ≤ A.card) :
    ∃ ss : List (Finset (Fin q)), ss.length = r ∧ thin ss ∧ (used ss).card ≤ r*D ∧
      ∀ S ∈ ss, S.card ≤ D ∧ HasLink A k R S := by
  classical
  induction r with
  | zero => exact ⟨[],by simp,by trivial,by simp [used],by simp⟩
  | succ r ih =>
    have hr : r*D ≤ (r+1)*D := Nat.mul_le_mul_right _ (Nat.le_succ _)
    have hbnd := Nat.choose_le_choose 2 hr
    obtain ⟨ss,hlen,hthin,hu,hss⟩ := ih ((Nat.mul_le_mul_right _ (Nat.add_le_add_right hbnd 1)).trans hdens)
    let T := used ss
    let P := A.filter (fun K => (K ∩ T).card ≤ 1)
    have ht := Nat.choose_le_choose 2 (hu.trans hr)
    have h₁ := deletePairs A T hA
    have h₂ := Nat.mul_le_mul_right ((q-2).choose (k-2)) ht
    have hP : (q-2).choose (k-2) ≤ P.card := by
      change A.card ≤ P.card + (used ss).card.choose 2 * _ at h₁
      rw [Nat.add_mul,one_mul] at hdens
      omega
    have hpK (K) (hK : K ∈ P) := hA K (mem_filter.mp hK).1
    obtain ⟨S,hD,hpos,hsp⟩ := boundedCore hk hR hb hscale hq P hpK
      (hp.trans (Nat.mul_le_mul_left _ hP))
    obtain ⟨F,hn,hF,hFsp⟩ := extractLink P S hpK hpos hsp
    obtain ⟨L,hL⟩ := hn
    have hh := mem_filter.mp (hF L hL).2.2
    have hsi : (S ∩ T).card ≤ 1 :=
      (card_le_card (show S ∩ T ⊆ (S ∪ L) ∩ T from fun v hv => mem_inter.mpr ⟨mem_union_left _ (mem_inter.mp hv).1,(mem_inter.mp hv).2⟩)).trans hh.2
    refine ⟨S :: ss,by simp [hlen],⟨hsi,hthin⟩,?_,?_⟩
    · exact (card_union_le _ _).trans (by rw [Nat.succ_mul]; omega)
    · intro X hX
      rcases List.mem_cons.mp hX with rfl | hx
      · exact ⟨hD,F,⟨L,hL⟩,fun L hL => ⟨(hF L hL).1,(hF L hL).2.1,
          (mem_filter.mp (hF L hL).2.2).1⟩,hFsp⟩
      · exact hss X hx

theorem trimSpread {q R : ℕ} (F : Finset (Finset (Fin q))) (T : Finset (Fin q))
    (hne : F.Nonempty) (hR : 0 < R) (hT : T.card ≤ R)
    (hs : ∀ Y, (2*R)^Y.card * degree F Y ≤ F.card) :
    let P := F.filter (Disjoint T)
    P.Nonempty ∧ ∀ Y, R^Y.card * degree P Y ≤ P.card := by
  classical
  let P := F.filter (Disjoint T)
  let J (v : Fin q) := F.filter ({v} ⊆ ·)
  have hsub : F.filter (fun L => ¬ Disjoint T L) ⊆ T.biUnion J := by
    intro L hL
    obtain ⟨hL,hn⟩ := mem_filter.mp hL
    obtain ⟨v,hv,hv'⟩ := Finset.not_disjoint_iff.mp hn
    exact mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨hL,singleton_subset_iff.mpr hv'⟩⟩
  have hbound : (2*R)*(F.filter (fun L => ¬ Disjoint T L)).card ≤ R*F.card := calc
    _ ≤ (2*R)*∑ v ∈ T, (J v).card :=
      Nat.mul_le_mul_left _ ((card_le_card hsub).trans card_biUnion_le)
    _ = _ := Finset.mul_sum ..
    _ ≤ ∑ _v ∈ T, F.card := by
      exact sum_le_sum (fun v _ => by simpa only [card_singleton,pow_one,J,degree] using hs {v})
    _ ≤ _ := by simpa using Nat.mul_le_mul_right F.card hT
  rw [mul_assoc, mul_left_comm] at hbound
  have hh := Nat.le_of_mul_le_mul_left hbound hR
  have hc := card_filter_add_card_filter_not (s := F) (Disjoint T)
  have hP : F.card ≤ 2*P.card := by dsimp [P]; omega
  change P.Nonempty ∧ _
  refine ⟨card_pos.mp (by have := card_pos.mpr hne; omega),?_⟩
  intro Y
  by_cases hy : Y = ∅
  · simp [hy,degree]
  have hm : degree P Y ≤ degree F Y := card_le_card (filter_subset_filter _ (filter_subset _ _))
  have h₂ : 2 ≤ 2^Y.card := by
    simpa using Nat.pow_le_pow_right (i := 1) (by decide : 0 < 2) (card_pos.mpr (nonempty_iff_ne_empty.mpr hy))
  have hh' := (Nat.mul_le_mul_right (R^Y.card*degree P Y) h₂).trans (show
    2^Y.card*(R^Y.card*degree P Y) ≤ 2*P.card from calc
      _ = (2*R)^Y.card*degree P Y := by rw [mul_pow]; ring
      _ ≤ (2*R)^Y.card*degree F Y := Nat.mul_le_mul_left _ hm
      _ ≤ _ := (hs Y).trans hP)
  exact Nat.le_of_mul_le_mul_left hh' (by decide)

theorem used_mem {q} {ss : List (Finset (Fin q))} {S : Finset (Fin q)} (h : S ∈ ss) :
    S ⊆ used ss := by
  induction ss with
  | nil => simp at h
  | cons T rest ih =>
    rcases List.mem_cons.mp h with rfl | hs
    · exact subset_union_left
    · exact (ih hs).trans subset_union_right

noncomputable def allCollide {q} (c : ℕ) (ss : List (Finset (Fin q))) :
    Finset (Fin q → Fin c) := by
  classical exact univ.filter fun x => ∀ S ∈ ss, ¬Set.InjOn x S

theorem collisionFiber {q c} (A : Finset (Fin q → Fin c)) (u v : Fin q)
    (huv : u ≠ v) (hs : ∀ x ∈ A, ∀ z, Function.update x u z ∈ A) :
    c*(A.filter (fun x => x u = x v)).card ≤ A.card := by
  classical
  let B := A.filter (fun x => x u = x v)
  let f (p : ↥B × Fin c) : ↥A := ⟨Function.update p.1.val u p.2,hs _ (mem_filter.mp p.1.property).1 _⟩
  have hf : Function.Injective f := by
    rintro ⟨x,m⟩ ⟨y,n⟩ he
    have h := congrArg Subtype.val he
    change Function.update x.val u m = Function.update y.val u n at h
    have hoff j (hj : j ≠ u) : x.val j = y.val j := by
      simpa only [Function.update_of_ne hj] using congrFun h j
    apply Prod.ext
    · apply Subtype.ext
      funext j
      by_cases hj : j = u
      · subst j
        exact (mem_filter.mp x.property).2.trans ((hoff v huv.symm).trans (mem_filter.mp y.property).2.symm)
      · exact hoff j hj
    · simpa using congrFun h u
  simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,mul_comm,B] using Fintype.card_le_of_injective f hf

theorem thinBad {q c D} (ss : List (Finset (Fin q)))
    (ht : thin ss) (hd : ∀ S ∈ ss, S.card ≤ D) :
    c^ss.length*(allCollide c ss).card ≤ (D^2)^ss.length * c^q := by
  classical
  induction ss with
  | nil => simp [allCollide]
  | cons S ss ih =>
    obtain ⟨hsmall,hthin⟩ := ht
    have hprev := ih hthin (fun X hX => hd X (List.mem_cons_of_mem _ hX))
    let A := allCollide c ss
    let J := ((S \ used ss) ×ˢ S).filter (fun p => p.1 ≠ p.2)
    let E (p : Fin q × Fin q) := A.filter fun x => x p.1 = x p.2
    have hcover : allCollide c (S :: ss) ⊆ J.biUnion E := by
      intro x hx
      have hx' := (mem_filter.mp hx).2
      have hA : x ∈ A := mem_filter.mpr ⟨mem_univ _,fun X hX => hx' X (List.mem_cons_of_mem _ hX)⟩
      have hn := hx' S (List.mem_cons_self ..)
      obtain ⟨u,hu,v,hv,he,huv⟩ := by
        simpa only [Set.InjOn,not_forall,Classical.not_imp] using hn
      have hfresh : u ∉ used ss ∨ v ∉ used ss := by
        by_contra! hh
        have h₁ := mem_inter.mpr ⟨hu,hh.1⟩
        have h₂ := mem_inter.mpr ⟨hv,hh.2⟩
        exact huv ((card_le_one.mp hsmall) u h₁ v h₂)
      rcases hfresh with h | h
      · exact mem_biUnion.mpr ⟨(u,v),mem_filter.mpr ⟨mem_product.mpr
          ⟨mem_sdiff.mpr ⟨hu,h⟩,hv⟩,huv⟩,mem_filter.mpr ⟨hA,he⟩⟩
      · exact mem_biUnion.mpr ⟨(v,u),mem_filter.mpr ⟨mem_product.mpr
          ⟨mem_sdiff.mpr ⟨hv,h⟩,hu⟩,Ne.symm huv⟩,mem_filter.mpr ⟨hA,he.symm⟩⟩
    have hE (p) (hp : p ∈ J) : c*(E p).card ≤ A.card := by
      obtain ⟨hp,hne⟩ := mem_filter.mp hp
      have hout := (mem_sdiff.mp (mem_product.mp hp).1).2
      apply collisionFiber _ _ _ hne
      intro x hx z
      apply mem_filter.mpr ⟨mem_univ _,?_⟩
      intro X hX hi
      apply (mem_filter.mp hx).2 X hX
      intro u hu v hv he
      have hn (u : Fin q) (hu : u ∈ X) : u ≠ p.1 := by
        rintro rfl
        exact hout (used_mem hX hu)
      exact hi hu hv (by simpa [Function.update_of_ne,hn u hu,hn v hv] using he)
    have hJ : J.card ≤ D^2 := by
      have hS := hd S (List.mem_cons_self ..)
      have h := (Finset.card_le_card (sdiff_subset (s := S) (t := used ss))).trans hS
      exact (card_filter_le ..).trans (by simpa [sq] using Nat.mul_le_mul h hS)
    have hh : c*(allCollide c (S :: ss)).card ≤ D^2*A.card := calc
      _ ≤ c*∑ p ∈ J, (E p).card := Nat.mul_le_mul_left _ ((card_le_card hcover).trans card_biUnion_le)
      _ = _ := Finset.mul_sum ..
      _ ≤ ∑ _p ∈ J, A.card := sum_le_sum hE
      _ ≤ _ := by simpa using Nat.mul_le_mul_right _ hJ
    simp only [List.length_cons,pow_succ]
    calc
      _ = c^ss.length*(c*(allCollide c (S :: ss)).card) := by ring
      _ ≤ c^ss.length*(D^2*A.card) := Nat.mul_le_mul_left _ hh
      _ = D^2*(c^ss.length*A.card) := by ring
      _ ≤ _ := (Nat.mul_le_mul_left (D^2) hprev).trans_eq (by ring)

def covered {q k c n} (A : Finset (Finset (Fin q))) (T : Finset (Fin q))
    (f : Fin c ↪ Fin k) (e : Fin k ↪ Fin n) (x : Fin q → Fin c) (z : Fin q → Fin n) :=
  ∃ K ∈ A, ∀ j : Fin k, ∃ v ∈ K, (v ∈ T ∧ f (x v) = j) ∨ (v ∉ T ∧ z v = e j)

open scoped Classical

theorem goodSlice {q k c n R l b} (A : Finset (Finset (Fin q))) (T S : Finset (Fin q))
    (f : Fin c ↪ Fin k) (e : Fin k ↪ Fin n) (x : Fin q → Fin c)
    (hc : Set.InjOn x S) (hst : S ⊆ T) (hs : HasLink A k (2*R) S)
    (hr : 0 < R) (ht : T.card ≤ R) (hR : b*((l+1)*n) ≤ R) (hb : 2 ≤ b) (hn : 0 < n) :
    b^(l+1)*(univ.filter (fun z => ¬covered A T f e x z)).card ≤ (2*(l+1))^(l+1)*n^q := by
  classical
  obtain ⟨F,hne,hF,hspread⟩ := hs
  obtain ⟨hP,hPspread⟩ := trimSpread F T hne hr ht hspread
  let P := F.filter (Disjoint T)
  let U := S.image (fun v => f (x v))
  let B := Uᶜ.image e
  have hU : U.card = S.card := card_image_of_injOn (fun _ hu _ hv h => hc hu hv (f.injective h))
  have hB : B.card = k-S.card := by
    rw [show B = Uᶜ.image e from rfl,card_image_of_injective _ e.injective,card_compl,Fintype.card_fin,hU]
  have hh := rainbowAmplified B P hB (fun L hL => (hF L (mem_filter.mp hL).1).1)
    hPspread hR hb hn hP
  apply le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) hh
  intro z hz
  apply badColors_mem.mpr
  intro L hL hbij
  obtain ⟨hL,hdis⟩ := mem_filter.mp hL
  apply (mem_filter.mp hz).2
  refine ⟨S ∪ L,(hF _ hL).2.2,?_⟩
  intro j
  by_cases hj : j ∈ U
  · obtain ⟨v,hv,he⟩ := mem_image.mp hj
    exact ⟨v,mem_union_left _ hv,Or.inl ⟨hst hv,he⟩⟩
  · obtain ⟨v,hv,he⟩ := hbij.surjOn (mem_image_of_mem e (mem_compl.mpr hj))
    exact ⟨v,mem_union_right _ hv,Or.inr ⟨fun ht => (disjoint_left.mp hdis ht) hv,he⟩⟩

theorem positiveTransfer {q k c n R b l D} (A : Finset (Finset (Fin q)))
    (ss : List (Finset (Fin q))) (f : Fin c ↪ Fin k) (e : Fin k ↪ Fin n)
    (ht : thin ss) (hs : ∀ S ∈ ss, S.card ≤ D ∧ HasLink A k (2*R) S)
    (hr : 0 < R) (hT : (used ss).card ≤ R) (hR : b*((l+1)*n) ≤ R)
    (hb : 2 ≤ b) (hn : 0 < n) :
    let W := fun x : Fin q → Fin c => (univ.filter (fun z => ¬covered A (used ss) f e x z)).card
    (c^ss.length*b^(l+1))*(∑ x, W x) ≤
      ((D^2)^ss.length*b^(l+1) + c^ss.length*(2*(l+1))^(l+1))*(c^q*n^q) := by
  classical
  intro W
  let M := allCollide c ss
  have hm := thinBad (c := c) ss ht (fun S hS => (hs _ hS).1)
  have hgood x (hx : x ∉ M) : b^(l+1)*W x ≤ (2*(l+1))^(l+1)*n^q := by
    obtain ⟨S,hS,hi⟩ : ∃ S ∈ ss, Set.InjOn x S := by
      by_contra! hnone
      exact hx (mem_filter.mpr ⟨mem_univ _,hnone⟩)
    exact goodSlice A _ S f e x hi (used_mem hS) (hs _ hS).2 hr hT hR hb hn
  have hcap x : W x ≤ n^q := by simpa only [card_univ,Fintype.card_fun,Fintype.card_fin] using
                                  (univ.filter (fun z => ¬covered A (used ss) f e x z)).card_le_univ
  have hsum : b^(l+1)*(∑ x, W x) ≤ M.card*(b^(l+1)*n^q) + c^q*((2*(l+1))^(l+1)*n^q) := calc
    _ = (∑ x ∈ M, b^(l+1)*W x) + ∑ x ∈ Mᶜ, b^(l+1)*W x := by
      rw [Finset.mul_sum,Finset.sum_add_sum_compl]
    _ ≤ (∑ _x ∈ M, b^(l+1)*n^q) + ∑ _x ∈ Mᶜ, (2*(l+1))^(l+1)*n^q :=
      Nat.add_le_add (sum_le_sum (fun x _ => Nat.mul_le_mul_left _ (hcap x)))
        (sum_le_sum (fun x hx => hgood x (mem_compl.mp hx)))
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul]
      apply Nat.add_le_add_left
      apply Nat.mul_le_mul_right
      simpa using Mᶜ.card_le_univ
  calc
    _ = c^ss.length*(b^(l+1)*∑ x, W x) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hsum
    _ = (c^ss.length*M.card)*(b^(l+1)*n^q) + c^ss.length*(c^q*((2*(l+1))^(l+1)*n^q)) := by ring
    _ ≤ ((D^2)^ss.length*c^q)*(b^(l+1)*n^q) + c^ss.length*(c^q*((2*(l+1))^(l+1)*n^q)) :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ hm) _
    _ = _ := by ring

theorem acceptThreshold {q k m N : ℕ} (hk : 2 ≤ k) (hq : k ≤ q)
    (hp : (m+1)*(k*(k-1))*q.choose k ≤ N*(q*(q-1))) :
    (m+1)*(q-2).choose (k-2) ≤ N := by
  have hc := Nat.choose_mul (n := q) hk
  have h₁ := Nat.choose_succ_right_eq k 1
  have h₂ := Nat.choose_succ_right_eq q 1
  simp only [Nat.reduceAdd,Nat.choose_one_right] at h₁ h₂
  have he : (k*(k-1))*q.choose k = (q*(q-1))*(q-2).choose (k-2) := by
    rw [← h₁,← h₂]
    nlinarith only [hc]
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (by omega : 0 < q) (by omega : 0 < q-1))
  calc
    _ = (m+1)*((q*(q-1))*(q-2).choose (k-2)) := by ring
    _ = _ := by rw [← he]; exact (Nat.mul_assoc ..).symm
    _ ≤ _ := hp

theorem fixedColourCount {q c : ℕ} (N : Finset (Fin q → Fin c))
    (hN : ∀ (π : Equiv.Perm (Fin c)) x, x ∈ N → π ∘ x ∈ N)
    (i : Fin q) (j : Fin c) :
    c*(N.filter (fun x => x i = j)).card ≤ N.card := by
  classical
  let A := N.filter fun x => x i = j
  let f (p : ↥A × Fin c) : ↥N :=
    ⟨Equiv.swap j p.2 ∘ p.1.val,hN _ _ (mem_filter.mp p.1.property).1⟩
  have hi : Function.Injective f := by
    rintro ⟨x,m⟩ ⟨y,n⟩ he
    have hh := congrArg Subtype.val he
    change Equiv.swap j m ∘ x.val = Equiv.swap j n ∘ y.val at hh
    have hc : m = n := by
      simpa only [Function.comp_apply,(mem_filter.mp x.property).2,(mem_filter.mp y.property).2,
        Equiv.swap_apply_left] using congrFun hh i
    subst n
    have hx : x = y := Subtype.ext (funext fun v => (Equiv.swap j m).injective (congrFun hh v))
    rw [hx]
  simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,mul_comm,A] using
    Fintype.card_le_of_injective f hi

theorem negativePalette {q c : ℕ} (N : Finset (Fin q → Fin c)) (T : Finset (Fin q))
    (H : Finset (Fin c)) (hN : ∀ (π : Equiv.Perm (Fin c)) x, x ∈ N → π ∘ x ∈ N)
    (hsize : 2*(T.card*H.card) ≤ c) (hc : 0 < c) :
    N.card ≤ 2*(N.filter (fun x => ∀ v ∈ T, x v ∉ H)).card := by
  classical
  let J := T ×ˢ H
  let E (p : Fin q × Fin c) := N.filter fun x => x p.1 = p.2
  have hsub : N.filter (fun x => ¬∀ v ∈ T, x v ∉ H) ⊆ J.biUnion E := by
    intro x hx
    obtain ⟨hx,hn⟩ := mem_filter.mp hx
    push Not at hn
    obtain ⟨v,hv,hh⟩ := hn
    exact mem_biUnion.mpr ⟨(v,x v),mem_product.mpr ⟨hv,hh⟩,mem_filter.mpr ⟨hx,rfl⟩⟩
  have hb : c*(N.filter (fun x => ¬∀ v ∈ T, x v ∉ H)).card ≤ (T.card*H.card)*N.card := calc
    _ ≤ c*∑ p ∈ J, (E p).card := Nat.mul_le_mul_left _ ((card_le_card hsub).trans card_biUnion_le)
    _ = _ := Finset.mul_sum ..
    _ ≤ ∑ _p ∈ J, N.card := sum_le_sum fun p _ => fixedColourCount N hN p.1 p.2
    _ = _ := by simp [J]
  have hh := (Nat.mul_le_mul_left 2 hb).trans (show 2*((T.card*H.card)*N.card) ≤ c*N.card by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hsize)
  rw [mul_left_comm] at hh
  have hbad := Nat.le_of_mul_le_mul_left hh hc
  have he := card_filter_add_card_filter_not (s := N) (fun x => ∀ v ∈ T, x v ∉ H)
  omega

theorem uniformFiber {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    (f : X → Y) (U N : Finset Y) (J : ℕ) (hf : ∀ x, f x ∈ U)
    (hJ : ∀ y ∈ U, (univ.filter (fun x => f x = y)).card = J) :
    (univ.filter (fun x => f x ∈ N)).card * U.card = (N ∩ U).card * Fintype.card X := by
  classical
  have hsum (V : Finset Y) (hV : V ⊆ U) :
      (univ.filter (fun x => f x ∈ V)).card = V.card*J := by
    rw [← sum_card_fiberwise_eq_card_filter]
    rw [sum_congr rfl (fun y hy => hJ y (hV hy))]
    simp
  have hU : (univ.filter (fun x => f x ∈ U)) = univ := by ext x; simp [hf]
  have hx := hsum U Subset.rfl
  rw [hU,card_univ] at hx
  have he : univ.filter (fun x => f x ∈ N) = univ.filter (fun x => f x ∈ N ∩ U) := by
    ext x
    simp [hf]
  rw [he,hsum _ inter_subset_right,hx]
  ring

theorem liftedRejections {q c n u H : ℕ} (T : Finset (Fin q))
    (N : Finset (Fin q → Fin c)) (f : Fin u ↪ Fin c) (g : Fin n → Fin c)
    (hbal : ∀ j, (univ.filter (fun a => g a = j)).card = H)
    (hN : ∀ (π : Equiv.Perm (Fin c)) x, x ∈ N → π ∘ x ∈ N)
    (hsize : 2*(T.card*(c-u)) ≤ c) (hc : 0 < c) :
    let mapColour (p : Fin q → Fin u × Fin n) (v : Fin q) :=
      if v ∈ T then f (p v).1 else g (p v).2
    N.card*(u*n)^q ≤ 2*(univ.filter (fun p => mapColour p ∈ N)).card*c^q := by
  classical
  intro col
  let L := univ.image f
  let U := univ.filter (fun y : Fin q → Fin c => ∀ v ∈ T, y v ∈ L)
  have him : ∀ p, col p ∈ U := by
    intro p
    apply mem_filter.mpr ⟨mem_univ _,?_⟩
    intro v hv
    simp only [col,ite_eq_left hv]
    exact mem_image_of_mem _ (mem_univ _)
  let J (v : Fin q) := if v ∈ T then n else u*H
  have hFib y (hy : y ∈ U) : (univ.filter (fun p => col p = y)).card = ∏ v, J v := by
    let B (v : Fin q) : Finset (Fin u × Fin n) := if v ∈ T then
      (univ.filter (fun a => f a = y v)) ×ˢ univ else univ ×ˢ (univ.filter (fun a => g a = y v))
    have he : univ.filter (fun p => col p = y) = Fintype.piFinset B := by
      ext p
      simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset,funext_iff]
      apply forall_congr'
      intro v
      by_cases hv : v ∈ T <;> simp [B,col,hv]
    rw [he,Fintype.card_piFinset]
    apply prod_congr rfl
    intro v _
    by_cases hv : v ∈ T
    · obtain ⟨a,_,ha⟩ := mem_image.mp ((mem_filter.mp hy).2 v hv)
      have hsmall : univ.filter (fun a => f a = y v) = {a} := by
        ext z
        simp [← ha]
      simp [J,B,hv,hsmall]
    · simp [J,B,hv,hbal]
  have hcount := uniformFiber col U N _ him hFib
  simp only [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin] at hcount
  have hL : L.card = u := by simp [L,card_image_of_injective _ f.injective]
  have hs : 2*(T.card*Lᶜ.card) ≤ c := by simpa only [card_compl,Fintype.card_fin,hL] using hsize
  have hneg := negativePalette N T Lᶜ hN hs hc
  have he : N.filter (fun x => ∀ v ∈ T, x v ∉ Lᶜ) = N ∩ U := by ext x; simp [U]
  rw [he] at hneg
  have hu : U.card ≤ c^q := by simpa using U.card_le_univ
  calc
    _ ≤ (2*(N ∩ U).card)*(u*n)^q := Nat.mul_le_mul_right _ hneg
    _ = 2*((univ.filter (fun p => col p ∈ N)).card*U.card) := by rw [hcount]; ring
    _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_left _ hu

theorem allInputs {Ω P N : Type} [Fintype Ω] [Fintype P] [Fintype N]
    (A : P → Finset Ω) (B : N → Finset Ω) (J u v : ℕ)
    (hp : ∀ p, (A p)ᶜ.card ≤ u) (hn : ∀ y, (B y).card ≤ v)
    (hbudget : Fintype.card P*(J+1)*(u*(Fintype.card Ω)^J) + Fintype.card N*v^(J+1) <
        (Fintype.card Ω)^(J+1)) :
    ∃ f : Fin (J+1) → Ω, (∀ p i, f i ∈ A p) ∧ ∀ y, ∃ i, f i ∉ B y := by
  classical
  let ps (a : P × Fin (J+1)) := Fintype.piFinset
    (fun i => if i = a.2 then (A a.1)ᶜ else univ)
  let ns (y : N) := Fintype.piFinset (fun _i : Fin (J+1) => B y)
  have hc a : (ps a).card ≤ u*(Fintype.card Ω)^J := by
    dsimp only [ps]
    rw [Fintype.card_piFinset,← Finset.mul_prod_erase _ _ (mem_univ a.2)]
    have he : (∏ i ∈ univ.erase a.2,
        (if i = a.2 then (A a.1)ᶜ else univ).card) = (Fintype.card Ω)^J := calc
      _ = ∏ _i ∈ univ.erase a.2, Fintype.card Ω := by
        apply prod_congr rfl
        intro i hi
        simp [(mem_erase.mp hi).1]
      _ = _ := by simp
    rw [he,ite_eq_left rfl]
    exact Nat.mul_le_mul_right _ (hp _)
  let X := univ.biUnion ps
  let Y := univ.biUnion ns
  have hX : X.card ≤ Fintype.card P*(J+1)*(u*(Fintype.card Ω)^J) := calc
    _ ≤ ∑ a, (ps a).card := card_biUnion_le
    _ ≤ ∑ _a : P × Fin (J+1), u*(Fintype.card Ω)^J := sum_le_sum fun a _ => hc a
    _ = _ := by simp
  have hY : Y.card ≤ Fintype.card N*v^(J+1) := calc
    _ ≤ ∑ y, (ns y).card := card_biUnion_le
    _ ≤ ∑ _y : N, v^(J+1) := by
      apply sum_le_sum
      intro y _
      simpa [ns] using Nat.pow_le_pow_left (hn y) (J+1)
    _ = _ := by simp
  have ht := (card_union_le X Y).trans (Nat.add_le_add hX hY)
  have he : (X ∪ Y)ᶜ.Nonempty := by
    apply card_pos.mp
    rw [card_compl,Fintype.card_fun,Fintype.card_fin]
    omega
  obtain ⟨f,hf⟩ := he
  have hno := mem_compl.mp hf
  refine ⟨f,?_,?_⟩
  · intro p i
    by_contra hi
    apply hno (mem_union_left _ (mem_biUnion.mpr ⟨(p,i),mem_univ _,?_⟩))
    apply Fintype.mem_piFinset.mpr
    intro j
    by_cases hj : j = i <;> simp [hj,hi]
  · intro y
    by_contra! hall
    exact hno (mem_union_right _ (mem_biUnion.mpr ⟨y,mem_univ _,Fintype.mem_piFinset.mpr hall⟩))

theorem gateCores {q k R b D r m a d} (w : Fin a → Fin d → ZMod 2)
    (t : Fin d → ZMod 2) (lab : Fin a → Fin q × Fin q)
    (hk : 2 ≤ k) (hkq : k ≤ q) (hR : 0 < R) (hb : 1 < b)
    (hscale : b*(R*k) ≤ q) (hd : q.choose k ≤ b^D*(q-2).choose (k-2))
    (hm : (r*D).choose 2 ≤ m)
    (hpos : (m + 1) * (k * (k - 1)) * q.choose k ≤
        {K : Finset (Fin q) | K.card = k ∧ t ∈ Submodule.span (ZMod 2)
          (Set.image w {j : Fin a | (lab j).1 ∈ K ∧ (lab j).2 ∈ K ∧ (lab j).1 ≠ (lab j).2})}.ncard *
          (q * (q - 1))) :
    let A := univ.filter (fun K : Finset (Fin q) => K.card = k ∧ t ∈ Submodule.span (ZMod 2)
          (Set.image w {j : Fin a | (lab j).1 ∈ K ∧ (lab j).2 ∈ K ∧ (lab j).1 ≠ (lab j).2}))
    ∃ ss : List (Finset (Fin q)), ss.length = r ∧ thin ss ∧ (used ss).card ≤ r*D ∧
      ∀ S ∈ ss, S.card ≤ D ∧ HasLink A k R S := by
  classical
  intro A
  have hp := acceptThreshold hk hkq hpos
  have he : {K : Finset (Fin q) | K.card = k ∧ t ∈ Submodule.span (ZMod 2)
          (Set.image w {j : Fin a | (lab j).1 ∈ K ∧ (lab j).2 ∈ K ∧ (lab j).1 ≠ (lab j).2})}
      = (A : Set (Finset (Fin q))) := by ext K; simp [A]
  rw [he,Set.ncard_coe_finset] at hp
  exact coreList hkq hR hb hscale (by omega) A (fun K hK => (mem_filter.mp hK).2.1)
    hd ((Nat.mul_le_mul_right _ (Nat.add_le_add_right hm 1)).trans hp)



theorem product_span {A B D : Type*}
    [AddCommGroup A] [Module (ZMod 2) A] [AddCommGroup B] [Module (ZMod 2) B]
    [AddCommGroup D] [Module (ZMod 2) D] (L : A × B →ₗ[ZMod 2] D) (X : Set A) (Y : Set B) :
    Submodule.span (ZMod 2) ((fun a => L (a, 0)) '' X ∪ (fun b => L (0, b)) '' Y) =
      ((Submodule.span (ZMod 2) X).prod (Submodule.span (ZMod 2) Y)).map L := by
  let p := LinearMap.inl (ZMod 2) A B
  let q := LinearMap.inr (ZMod 2) A B
  change Submodule.span (ZMod 2) ((L.comp p) '' X ∪ (L.comp q) '' Y) = _
  rw [Submodule.span_union, ← Submodule.map_span, ← Submodule.map_span]
  apply le_antisymm
  · apply sup_le
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨(x, 0), ⟨hx, Submodule.zero_mem _⟩, rfl⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨(0, y), ⟨Submodule.zero_mem _, hy⟩, rfl⟩
  · rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    apply Submodule.mem_sup.mpr
    exact ⟨L (p x), ⟨x, hx, rfl⟩, L (q y), ⟨y, hy, rfl⟩, by rw [← L.map_add]; simp [p, q]⟩

abbrev Vec (d : ℕ) := Fin d → ZMod 2
abbrev Inp (n : ℕ) := Fin n → Bool
abbrev Rows (n d : ℕ) := List (Fin n × Vec d)
def active {n d} (ls : Rows n d) (x : Inp n) : Set (Vec d) :=
  {y | ∃ e, (e,y) ∈ ls ∧ x e = true}
def Rep {n} (cost : ℕ) (f : Inp n → Prop) :=
  ∃ (d : ℕ) (ls : Rows n d) (t : Vec d), ls.length ≤ cost ∧
    ∀ x, t ∈ Submodule.span (ZMod 2) (active ls x) ↔ f x

theorem plug {d₁ d₂} (v₀ t : Vec d₁) (s : Vec d₂) :
    ∃ (d : ℕ) (l : Vec d₁ →ₗ[ZMod 2] Vec d) (r : Vec d₂ →ₗ[ZMod 2] Vec d),
    ∀ X Y, l t ∈ Submodule.span (ZMod 2) (l '' X ∪ r '' Y) ↔
      t ∈ Submodule.span (ZMod 2) (X ∪ {y | y = v₀ ∧ s ∈ Submodule.span (ZMod 2) Y}) := by
  classical
  let A := Fin d₁ → ZMod 2
  let B := Fin d₂ → ZMod 2
  let K := Submodule.span (ZMod 2) ({(v₀, s)} : Set (A × B))
  let b := Module.finBasis (ZMod 2) ((A × B) ⧸ K)
  let L := b.equivFun.toLinearMap.comp K.mkQ
  refine ⟨_, L.comp (LinearMap.inl _ A B), L.comp (LinearMap.inr _ A B),fun X Y => ?_⟩
  let P := Submodule.span (ZMod 2) X
  let Q := Submodule.span (ZMod 2) Y
  let T := Submodule.span (ZMod 2) (X ∪ {y | y = v₀ ∧ s ∈ Q})
  have hspan := product_span L X Y
  change L (t,0) ∈ Submodule.span (ZMod 2) ((fun a => L (a,0)) '' X ∪ (fun b => L (0,b)) '' Y) ↔ _
  rw [hspan]
  change L (t, 0) ∈ (P.prod Q).map L ↔ t ∈ T
  constructor
  · rintro ⟨⟨p, q⟩, ⟨hp, hq⟩, he⟩
    have he' : K.mkQ (p, q) = K.mkQ (t, 0) := b.equivFun.injective he
    have hmem : (p, q) - (t, 0) ∈ K := (Submodule.Quotient.eq K).mp he'
    obtain ⟨e, heq⟩ := Submodule.mem_span_singleton.mp hmem
    have h₁ : e • v₀ = p - t := congrArg Prod.fst heq
    have h₂ : e • s = q := by simpa using congrArg Prod.snd heq
    have hP : P ≤ T := Submodule.span_mono Set.subset_union_left
    by_cases hz : e = 0
    · subst e
      rw [zero_smul] at h₁
      exact sub_eq_zero.mp h₁.symm ▸ hP hp
    · have hs : s ∈ Q := by
        have h := Q.smul_mem e⁻¹ (h₂ ▸ hq : e • s ∈ Q)
        simpa [smul_smul, hz] using h
      have hv : v₀ ∈ T := Submodule.subset_span (Or.inr ⟨rfl, hs⟩)
      have ht := T.sub_mem (hP hp) (T.smul_mem e hv)
      rwa [h₁, sub_sub_cancel] at ht
  · intro ht
    let N := (P.prod Q).map L
    let l := L.comp (LinearMap.inl (ZMod 2) A B)
    have hle : T ≤ N.comap l := by
      apply Submodule.span_le.mpr
      rintro y (hy | ⟨hy, hs⟩)
      · exact ⟨(y, 0), ⟨Submodule.subset_span hy, Q.zero_mem⟩, rfl⟩
      · subst y
        refine ⟨(0, -s), ⟨P.zero_mem, Q.neg_mem hs⟩, ?_⟩
        apply congrArg b.equivFun
        apply (Submodule.Quotient.eq K).mpr
        change ((0 : A), -s) - (v₀, 0) ∈ K
        have hg : (v₀, s) ∈ K := Submodule.subset_span (Set.mem_singleton _)
        simpa [Prod.mk_sub_mk] using K.neg_mem hg
    exact hle ht

def carry {n d e} (f : Vec d →ₗ[ZMod 2] Vec e) (ls : Rows n d) : Rows n e :=
  ls.map (fun p => (p.1,f p.2))

theorem activeCarry {n d e} (f : Vec d →ₗ[ZMod 2] Vec e) (ls : Rows n d) (x : Inp n) :
    active (carry f ls) x = f '' active ls x := by
  ext y
  simp only [active,carry,Set.mem_ofPred_eq,List.mem_map,Set.mem_image]
  constructor
  · rintro ⟨i,⟨⟨j,u⟩,hu,h⟩,hi⟩
    cases h
    exact ⟨u,⟨j,hu,hi⟩,rfl⟩
  · rintro ⟨u,⟨j,hu,hj⟩,rfl⟩
    exact ⟨j,⟨(j,u),hu,rfl⟩,hj⟩

theorem activeAppend {n d} (a b : Rows n d) (x : Inp n) :
    active (a++b) x = active a x ∪ active b x := by
  ext y
  simp only [active,Set.mem_union,Set.mem_ofPred_eq,List.mem_append]
  aesop

def held {n d} (ls : List (Vec d × (Inp n → Prop))) (x : Inp n) : Set (Vec d) :=
  {y | ∃ f, (y,f) ∈ ls ∧ f x}

theorem replaceRows {n C} (m : ℕ) {d} (ls : Rows n d)
    (todo : List (Vec d × (Inp n → Prop))) (hm : todo.length = m)
    (hc : ∀ q ∈ todo, Rep C q.2) (t : Vec d) :
    Rep (ls.length+m*C) (fun x => t ∈ Submodule.span (ZMod 2) (active ls x ∪ held todo x)) := by
  classical
  induction m generalizing d with
  | zero =>
    have he : todo = [] := List.length_eq_zero_iff.mp hm
    exact ⟨d,ls,t,by simp,fun x => by simp [he,held]⟩
  | succ m ih =>
    cases todo with
    | nil => simp at hm
    | cons q qs =>
      obtain ⟨d',inner,s,hsize,hrep⟩ := hc q (by simp)
      obtain ⟨D,L,R,hLR⟩ := plug q.1 t s
      let rem := qs.map (fun a => (L a.1,a.2))
      let base := carry L ls ++ carry R inner
      obtain ⟨dd,out,u,hlen,hout⟩ := ih base rem (by simpa [rem] using hm)
        (fun a h => by
          obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
          exact hc z (List.mem_cons_of_mem _ hz)) (L t)
      refine ⟨dd,out,u,?_,fun x => ?_⟩
      · simp only [base,carry,List.length_append,List.length_map] at hlen
        rw [Nat.succ_mul]
        omega
      · have hrem : held rem x = L '' held qs x := by
          ext y
          simp only [held,rem,Set.mem_ofPred_eq,List.mem_map,Set.mem_image]
          constructor
          · rintro ⟨f,⟨⟨v,g⟩,hv,he⟩,hh⟩
            cases he
            exact ⟨v,⟨g,hv,hh⟩,rfl⟩
          · rintro ⟨v,⟨g,hv,hg⟩,rfl⟩
            exact ⟨g,⟨(v,g),hv,rfl⟩,hg⟩
        rw [hout]
        dsimp only [base]
        rw [activeAppend,activeCarry,activeCarry,hrem,
          Set.union_right_comm,← Set.image_union,hLR,hrep]
        apply Iff.of_eq
        congr 2
        ext y
        simp only [Set.mem_union,held,Set.mem_ofPred_eq,List.mem_cons]
        rcases q with ⟨v,f⟩
        dsimp
        grind

theorem repCongr {n C C'} {f g : Inp n → Prop} (h : Rep C f) (hC : C ≤ C')
    (he : ∀ x, f x ↔ g x) : Rep C' g := by
  obtain ⟨d,ls,t,hl,ht⟩ := h
  exact ⟨d,ls,t,hl.trans hC,fun x => (ht x).trans (he x)⟩

theorem repSpan {n C d I} [Fintype I] (v : I → Vec d) (t : Vec d) (f : I → Inp n → Prop)
    (h : ∀ i, Rep C (f i)) :
    Rep (Fintype.card I*C) (fun x => t ∈ Submodule.span (ZMod 2) (v '' {i | f i x})) := by
  classical
  let ls := Finset.univ.toList.map (fun i => (v i,f i))
  apply repCongr (replaceRows (Fintype.card I) ([] : Rows n d) ls (by simp [ls])
    (fun q hq => by obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq; exact h i) t) (by simp)
  intro x
  have he : held ls x = v '' {i | f i x} := by
    ext y
    simp only [held,ls,List.mem_map,Finset.mem_toList,Finset.mem_univ,true_and,
      Set.mem_ofPred_eq,Set.mem_image,Prod.mk.injEq]
    grind
  simp [active,he]

theorem repAll {n C I} [Fintype I] (f : I → Inp n → Prop) (h : ∀ i, Rep C (f i)) :
    Rep (Fintype.card I*C) (fun x => ∀ i, f i x) := by
  classical
  let e := Fintype.equivFin I
  let v (i : I) : Vec (Fintype.card I) := Pi.single (e i) 1
  let t : Vec (Fintype.card I) := fun _ => 1
  apply repCongr (repSpan v t f h) le_rfl
  intro x
  let S := Submodule.span (ZMod 2) (v '' {i | f i x})
  constructor
  · intro ht i
    by_contra hi
    let L := LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin (Fintype.card I) => ZMod 2) (e i)
    have hs : S ≤ L.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      have hij : i ≠ j := fun he => hi (he ▸ hj)
      change Pi.single (M := fun _ => ZMod 2) (e j) 1 (e i) = 0
      simp [e.injective.ne hij]
    exact one_ne_zero (show t (e i) = 0 from hs ht)
  · intro hall
    have he : ∑ i, v i = t := by
      funext j
      rw [Finset.sum_apply]
      change ∑ i, Pi.single (M := fun _ => ZMod 2) (e i) 1 j = _
      rw [e.sum_comp (fun z => Pi.single (M := fun _ => ZMod 2) z 1 j)]
      simp [Pi.single_apply,t]
    rw [← he]
    exact S.sum_mem (fun i _ => Submodule.subset_span ⟨i,hall i,rfl⟩)

theorem repAtom {n} (e : Fin n) : Rep 1 (fun x => x e = true) := by
  let t : Vec 1 := fun _ => 1
  refine ⟨1,[(e,t)],t,by simp,fun x => ⟨fun h => ?_,fun h => ?_⟩⟩
  · by_contra hn
    have he : active [(e,t)] x = ∅ := by ext y; simp [active,hn]
    simp [he] at h
    exact one_ne_zero (congrFun h 0)
  · exact Submodule.subset_span ⟨e,by simp,h⟩

theorem repConst {n C} (b : Prop) : Rep C (fun _ : Inp n => b) := by
  classical
  by_cases hb : b
  · exact ⟨0,[],0,by simp,fun _ => ⟨fun _ => hb,fun _ => Submodule.zero_mem _⟩⟩
  · refine ⟨1,[],fun _ => 1,by simp,fun x => ?_⟩
    have hn : (fun _ : Fin 1 => (1 : ZMod 2)) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
    simp [active,hn,hb]

def rowOn {E : Type} (z : E → Bool) (e : Bool ⊕ E) : Bool :=
  Sum.elim id z e

theorem assembleRows {E I : Type} [Fintype E] [Fintype I] {a d : ℕ}
    (w : Fin a → Vec d) (t : Vec d) (rows : I → Fin a → Bool ⊕ E) :
    ∃ (s n : ℕ) (v : Fin s → Vec n) (τ : Vec n) (lab : Fin s → E),
      s ≤ Fintype.card I*a ∧ ∀ z : E → Bool,
        τ ∈ Submodule.span (ZMod 2) (v '' {j | z (lab j) = true}) ↔
          ∀ i, t ∈ Submodule.span (ZMod 2) (w '' {j | rowOn z (rows i j) = true}) := by
  classical
  let e := Fintype.equivFin E
  let p (i : I) (j : Fin a) (x : Inp (Fintype.card E)) := rowOn (x ∘ e) (rows i j) = true
  have hr (i : I) (j : Fin a) : Rep 1 (p i j) := by
    unfold p rowOn
    cases rows i j with
    | inl b => exact repConst (b = true)
    | inr u => exact repAtom (e u)
  have hprogram (i : I) : Rep a (fun x => t ∈ Submodule.span (ZMod 2) (w '' {j | p i j x})) := by
    simpa only [Fintype.card_fin,mul_one] using repSpan w t (p i) (hr i)
  obtain ⟨n,ls,τ,hlen,hx⟩ := repAll _ hprogram
  let lab (j : Fin ls.length) := e.symm (ls.get j).1
  refine ⟨ls.length,n,fun j => (ls.get j).2,τ,lab,hlen,?_⟩
  intro z
  let x : Inp (Fintype.card E) := z ∘ e.symm
  have hset : (fun j : Fin ls.length => (ls.get j).2) '' {j | z (lab j) = true} = active ls x := by
    ext u
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact ⟨(ls.get j).1,by simp,hj⟩
    · rintro ⟨i,hi,hh⟩
      obtain ⟨j,he⟩ := List.mem_iff_get.mp hi
      refine ⟨j,?_,congrArg Prod.snd he⟩
      change z (e.symm (ls.get j).1) = true
      rw [he]
      exact hh
  rw [hset,hx]
  simp [p,x,Function.comp_def]

abbrev Node (u h M : ℕ) := Fin u ⊕ (Fin h × Fin M)
abbrev Cross (h M : ℕ) := {p : (Fin h × Fin M) × (Fin h × Fin M) // p.1.1 ≠ p.2.1}

def substitute {u h M} : Node u h M → Node u h M → Bool ⊕ Cross h M
  | .inl x, .inl y => .inl (decide (x ≠ y))
  | .inr x, .inr y => if hh : x.1 ≠ y.1 then .inr ⟨(x,y),hh⟩ else .inl false
  | .inl _, .inr _ => .inl true
  | .inr _, .inl _ => .inl true

def selected {u h M} (P : Fin h → Fin M) : Node u h M → Prop
  | .inl _ => True
  | .inr v => v.2 = P v.1

def colour {u h M} (y : Fin h × Fin M → Fin (h-1)) : Node u h M → Fin u ⊕ Fin (h-1)
  | .inl x => .inl x
  | .inr v => .inr (y v)

theorem substitutePos {u h M} (P : Fin h → Fin M) (p q : Node u h M)
    (hp : selected P p) (hq : selected P q) (hne : p ≠ q) :
    rowOn (fun e : Cross h M => decide (e.val.1.2 = P e.val.1.1 ∧ e.val.2.2 = P e.val.2.1))
      (substitute p q) = true := by
  cases p with
  | inl x =>
    cases q with
    | inl y => simpa [rowOn,substitute] using hne
    | inr y => rfl
  | inr x =>
    cases q with
    | inl y => rfl
    | inr y =>
      have hd : x.1 ≠ y.1 := by
        intro he
        exact hne (congrArg Sum.inr (Prod.ext he (hp.trans ((congrArg P he).trans hq.symm))))
      simp [rowOn,substitute,hd,show x.2 = P x.1 from hp,show y.2 = P y.1 from hq]

theorem substituteNeg {u h M} (y : Fin h × Fin M → Fin (h-1)) (p q : Node u h M)
    (hh : rowOn (fun e : Cross h M => decide (y e.val.1 ≠ y e.val.2)) (substitute p q) = true) :
    colour y p ≠ colour y q := by
  cases p with
  | inl a =>
    cases q with
    | inl b => simpa [rowOn,substitute,colour] using hh
    | inr b => simp [colour]
  | inr a =>
    cases q with
    | inl b => simp [colour]
    | inr b =>
      by_cases he : a.1 = b.1
      · simp [rowOn,substitute,he] at hh
      · simpa [rowOn,substitute,he,colour] using hh



open Finset
open scoped Classical

abbrev alphabet (u h M : ℕ) := (u+(h-1))*(h*M)
abbrev Seeds (q u h M : ℕ) := Fin q → Fin u × Fin (alphabet u h M)
def seedEq {u h M} :
    ((Fin u ⊕ Fin (h-1)) × (Fin h × Fin M)) ≃ Fin (alphabet u h M) :=
  (finSumFinEquiv.prodCongr finProdFinEquiv).trans finProdFinEquiv

def readSeed {u h M} (z : Fin (alphabet u h M)) : Node u h M :=
  match (seedEq.symm z).1 with
  | .inl i => .inl i
  | .inr _ => .inr (seedEq.symm z).2

def placed {q u h M} (T : Finset (Fin q)) (p : Seeds q u h M) (v : Fin q) : Node u h M :=
  if v ∈ T then .inl (p v).1 else readSeed (p v).2

def balanced {h b} (y : Fin h × Fin (b*(h-1)) → Fin (h-1)) :=
  ∀ i c, (univ.filter (fun j => y (i,j) = c)).card = b

def fullCol {u h M} (y : Fin h × Fin M → Fin (h-1)) (z : Fin (alphabet u h M)) :=
  finSumFinEquiv (colour y (readSeed z))

theorem fullBalance {u h b} (y : Fin h × Fin (b*(h-1)) → Fin (h-1)) (hy : balanced y)
    (j : Fin (u+(h-1))) :
    (univ.filter (fun z => fullCol y z = j)).card = h*(b*(h-1)) := by
  classical
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  rw [card_filter, ← seedEq.sum_comp]
  simp only [Fintype.sum_prod_type,Fintype.sum_sum_type,fullCol,readSeed,
    Equiv.symm_apply_apply,Equiv.apply_eq_iff_eq]
  cases j with
  | inl c => simp [colour]
  | inr c =>
    have hc i : (∑ j, if y (i,j) = c then 1 else 0) = b := by
      simpa only [card_filter] using hy i c
    simp [colour,hc]
    ring

def posNode {u h M} (P : Fin h → Fin M) : Fin (u+h) ↪ Node u h M :=
  finSumFinEquiv.symm.toEmbedding.trans
    (Function.Embedding.sumMap (Function.Embedding.refl _)
      ⟨fun i => (i,P i),fun _ _ e => congrArg Prod.fst e⟩)

def fbin {u h} : Fin u ↪ Fin (u+h) :=
  Function.Embedding.inl.trans finSumFinEquiv.toEmbedding

def chooseSeed {u h M} (hard : Fin (h-1)) (base : Fin h × Fin M) (v : Node u h M) :
    Fin (alphabet u h M) := seedEq (match v with
    | .inl i => (.inl i,base)
    | .inr j => (.inr hard,j))

theorem readChoose {u h M} (hard : Fin (h-1)) (base : Fin h × Fin M) (v : Node u h M) :
    readSeed (chooseSeed hard base v) = v := by
  cases v <;> simp [readSeed,chooseSeed]

def seedBin {u h M} (P : Fin h → Fin M) (hard : Fin (h-1)) (base : Fin h × Fin M) :
    Fin (u+h) ↪ Fin (alphabet u h M) :=
  (posNode P).trans ⟨chooseSeed hard base,fun _ _ e =>
    (Function.LeftInverse.injective (readChoose hard base)) e⟩

abbrev pass {a d} (w : Fin a → Vec d) (t : Vec d) (ok : Fin a → Prop) :=
  t ∈ Submodule.span (ZMod 2) (w '' {j | ok j})

def posTest {h M} (P : Fin h → Fin M) (e : Cross h M) :=
  decide (e.val.1.2 = P e.val.1.1 ∧ e.val.2.2 = P e.val.2.1)

def negTest {h M} (y : Fin h × Fin M → Fin (h-1)) (e : Cross h M) :=
  decide (y e.val.1 ≠ y e.val.2)

def rowMap {q u h M a} (lab : Fin a → Fin q × Fin q) (T : Finset (Fin q))
    (p : Seeds q u h M) (j : Fin a) :=
  substitute (placed T p (lab j).1) (placed T p (lab j).2)

noncomputable def accepted {a d q} (w : Fin a → Vec d) (t : Vec d) (lab : Fin a → Fin q × Fin q)
    (k : ℕ) := univ.filter fun K : Finset (Fin q) => K.card = k ∧
      pass w t (fun j => (lab j).1 ∈ K ∧ (lab j).2 ∈ K ∧ (lab j).1 ≠ (lab j).2)

theorem fromCover {q u h M a d} (w : Fin a → Vec d) (t : Vec d) (lab : Fin a → Fin q × Fin q)
    (T : Finset (Fin q)) (p : Seeds q u h M) (P : Fin h → Fin M)
    (hard : Fin (h-1)) (base : Fin h × Fin M)
    (hh : covered (accepted w t lab (u+h)) T fbin (seedBin P hard base)
      (fun v => (p v).1) (fun v => (p v).2)) :
    pass w t (fun j => rowOn (posTest P) (rowMap lab T p j) = true) := by
  classical
  obtain ⟨K,hK,hit⟩ := hh
  obtain ⟨hcard,hmem⟩ := (mem_filter.mp hK).2
  have him (j : Fin (u+h)) : ∃ v : K, placed T p v = posNode P j := by
    obtain ⟨v,hv,ha|ha⟩ := hit j
    · obtain ⟨ht,rfl⟩ := ha
      exact ⟨⟨v,hv⟩,by simp [placed,ht,posNode,fbin]⟩
    · obtain ⟨ht,he⟩ := ha
      exact ⟨⟨v,hv⟩,by simp only [placed,ite_eq_right ht,he]; exact readChoose hard base _⟩
  choose inv he using him
  have hinj : Function.Injective inv := fun x y hh =>
    (posNode P).injective (by rw [← he x,← he y,hh])
  have hs := ((Fintype.bijective_iff_injective_and_card inv).2
    ⟨hinj,by simpa only [Fintype.card_fin,Fintype.card_coe] using hcard.symm⟩).2
  apply Submodule.span_mono (Set.image_mono _ ) hmem
  intro j hj
  obtain ⟨ha,hb,hd⟩ := hj
  obtain ⟨i,hi⟩ := hs ⟨_,ha⟩
  obtain ⟨l,hl⟩ := hs ⟨_,hb⟩
  have ha' := he i
  have hb' := he l
  rw [hi] at ha'
  rw [hl] at hb'
  have sel (z : Fin (u+h)) : selected P (posNode P z) := by
    obtain ⟨z,rfl⟩ := finSumFinEquiv.surjective z
    cases z <;> simp [posNode,selected]; rfl
  apply substitutePos
  · exact ha' ▸ sel i
  · exact hb' ▸ sel l
  · rw [ha',hb']
    exact fun e => hd (congrArg Subtype.val (hi.symm.trans
      ((congrArg inv ((posNode P).injective e)).trans hl)))

noncomputable def live {q u h M a d} (w : Fin a → Vec d) (t : Vec d) (lab : Fin a → Fin q × Fin q)
    (T : Finset (Fin q)) (z : Cross h M → Bool) :=
  univ.filter (fun p : Seeds q u h M => pass w t (fun j => rowOn z (rowMap lab T p j) = true))

theorem seedPos {q u h M a d R b l D} (w : Fin a → Vec d) (t : Vec d) (lab : Fin a → Fin q × Fin q)
    (ss : List (Finset (Fin q))) (P : Fin h → Fin M) (hard : Fin (h-1)) (base : Fin h × Fin M)
    (ht : thin ss) (hs : ∀ S ∈ ss, S.card ≤ D ∧ HasLink (accepted w t lab (u+h)) (u+h) (2*R) S)
    (hr : 0 < R) (hT : (used ss).card ≤ R) (hR : b*((l+1)*alphabet u h M) ≤ R)
    (hb : 2 ≤ b) (hn : 0 < alphabet u h M) :
    (u^ss.length*b^(l+1))*(live (u := u) w t lab (used ss) (posTest P))ᶜ.card ≤
    ((D^2)^ss.length*b^(l+1) + u^ss.length*(2*(l+1))^(l+1))*Fintype.card (Seeds q u h M) := by
  classical
  let A := accepted w t lab (u+h)
  let hit := covered (c := u) A (used ss) fbin (seedBin P hard base)
  let E := Equiv.arrowProdEquivProdArrow (Fin q) (fun _ => Fin u) (fun _ => Fin (alphabet u h M))
  have H := positiveTransfer A ss fbin (seedBin P hard base) ht hs hr hT hR hb hn
  have leC : (live (u := u) w t lab (used ss) (posTest P))ᶜ ⊆ univ.filter (fun p => ¬ hit (E p).1 (E p).2) := by
    intro p hp
    exact mem_filter.mpr ⟨mem_univ _,fun hh => mem_compl.mp hp (mem_filter.mpr
      ⟨mem_univ _,fromCover w t lab _ p P hard base hh⟩)⟩
  apply (Nat.mul_le_mul_left _ (card_le_card leC)).trans
  have he : (univ.filter (fun p => ¬hit (E p).1 (E p).2)).card =
      ∑ x, (univ.filter (fun z => ¬hit x z)).card := by
    simp only [card_filter]
    exact (E.sum_comp (fun p => if ¬hit p.1 p.2 then 1 else 0)).trans (Fintype.sum_prod_type _)
  rw [he]
  simpa only [Seeds,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,mul_pow] using H

theorem seedNeg {q u h b a d Q} (w : Fin a → Vec d) (t : Vec d) (lab : Fin a → Fin q × Fin q)
    (T : Finset (Fin q)) (y : Fin h × Fin (b*(h-1)) → Fin (h-1)) (hy : balanced y)
    (hsize : 2*(T.card*(h-1)) ≤ u+(h-1)) (hc : 0 < u+(h-1))
    (hneg : 2*(u+(h-1))^q ≤
        {x : Fin q → Fin (u+(h-1)) | ¬pass w t (fun j => x (lab j).1 ≠ x (lab j).2)}.ncard * Q) :
    Fintype.card (Seeds q u h (b*(h-1))) ≤ (live (u := u) w t lab T (negTest y))ᶜ.card * Q := by
  classical
  let c := u+(h-1)
  let n := alphabet u h (b*(h-1))
  let N := univ.filter (fun x : Fin q → Fin c => ¬pass w t (fun j => x (lab j).1 ≠ x (lab j).2))
  have perm (π : Equiv.Perm (Fin c)) x (hx : x ∈ N) : π ∘ x ∈ N := by
    simpa [N,Function.comp_def] using hx
  let f : Fin u ↪ Fin c := Function.Embedding.inl.trans finSumFinEquiv.toEmbedding
  have H := liftedRejections T N f (fullCol y) (fullBalance y hy) perm (by simpa [c] using hsize) hc
  let Rj := univ.filter (fun p : Seeds q u h (b*(h-1)) =>
    (fun v => if v ∈ T then f (p v).1 else fullCol y (p v).2) ∈ N)
  have H' : N.card*(u*n)^q ≤ 2*Rj.card*c^q := H
  have sub : Rj ⊆ (live (u := u) w t lab T (negTest y))ᶜ := by
    intro p hp
    apply mem_compl.mpr
    intro ha
    have hr := (mem_filter.mp ((mem_filter.mp hp).2)).2
    apply hr
    apply Submodule.span_mono (Set.image_mono ?_) ((mem_filter.mp ha).2)
    intro j hj
    have hh := finSumFinEquiv.injective.ne (substituteNeg y _ _ hj)
    have he v : finSumFinEquiv (colour y (placed T p v)) =
        (if v ∈ T then f (p v).1 else fullCol y (p v).2) := by
      by_cases hv : v ∈ T <;> simp [placed,hv,f,fullCol,colour]
    simpa only [Set.mem_ofPred_eq,he] using hh
  have hn : 2*c^q ≤ N.card*Q := by
    have he : {x : Fin q → Fin c | ¬pass w t (fun j => x (lab j).1 ≠ x (lab j).2)} = (N : Set _) := by
      ext x
      simp [N]
    rw [he,Set.ncard_coe_finset] at hneg
    exact hneg
  have hh := (Nat.mul_le_mul_right ((u*n)^q) hn).trans
    (show N.card*Q*(u*n)^q ≤ (2*c^q)*(Rj.card*Q) by
      calc
        _ = (N.card*(u*n)^q)*Q := by ring
        _ ≤ _ := (Nat.mul_le_mul_right Q H').trans_eq (by ring))
  have small := Nat.le_of_mul_le_mul_left hh (show 0 < 2*c^q by positivity)
  simpa only [Seeds,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin] using
    small.trans (Nat.mul_le_mul_right Q (card_le_card sub))


open Finset
open scoped Classical

theorem trialGrowth (v d n : ℕ) :
    v^(n+1)+(n+1)*d*v^n ≤ (v+d)^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ ≤ (v^(n+1)+(n+1)*d*v^n)*(v+d) := by
        simp only [pow_succ]
        nlinarith only [Nat.zero_le ((n+1)*d*v^n*d)]
      _ ≤ _ := (Nat.mul_le_mul_right _ ih).trans_eq (pow_succ _ _).symm

theorem halfTrials {Z v Q : ℕ} (hv : v ≤ Z) (hQ : 0 < Q) (h : Z ≤ (Z-v)*Q) :
    2*v^Q ≤ Z^Q := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hQ)
  have hh := Nat.mul_le_mul_right (v^n) (hv.trans h)
  have ht := trialGrowth v (Z-v) n
  rw [Nat.add_sub_of_le hv] at ht
  simp only [Nat.succ_eq_add_one] at hh ⊢
  rw [pow_succ v n] at ht ⊢
  nlinarith only [ht,hh]

theorem pickTrials {Ω P N : Type} [Fintype Ω] [Fintype P] [Fintype N]
    (A : P → Finset Ω) (B : N → Finset Ω) (Q q : ℕ)
    (hz : 0 < Fintype.card Ω) (hQ : 0 < Q) (hq : 0 < q)
    (hp : ∀ p, 4*(Fintype.card P*(Q*q))*(A p)ᶜ.card ≤ Fintype.card Ω)
    (hn : ∀ y, Fintype.card Ω ≤ (B y)ᶜ.card*Q)
    (hnum : 4*Fintype.card N ≤ 2^q) :
    ∃ f : Fin (Q*q) → Ω, (∀ p i, f i ∈ A p) ∧ ∀ y, ∃ i, f i ∉ B y := by
  classical
  let Z := Fintype.card Ω
  let u := univ.sup (fun p => (A p)ᶜ.card)
  let v := univ.sup (fun y => (B y).card)
  have hu : 4*(Fintype.card P*(Q*q))*u ≤ Z := sup_mem
    {x : ℕ | 4*(Fintype.card P*(Q*q))*x ≤ Z} (by simp)
    (fun x hx y hy => (le_total x y).elim (fun h => (sup_of_le_right h).symm ▸ hy)
      (fun h => (sup_of_le_left h).symm ▸ hx))
    _ _ (fun p _ => hp p)
  have hv : 2*v^Q ≤ Z^Q := sup_mem {x : ℕ | 2*x^Q ≤ Z^Q} (by simp [Nat.ne_of_gt hQ])
    (fun x hx y hy => (le_total x y).elim (fun h => (sup_of_le_right h).symm ▸ hy)
      (fun h => (sup_of_le_left h).symm ▸ hx))
    _ _ (fun y _ => halfTrials (B y).card_le_univ hQ (by simpa [card_compl] using hn y))
  have hbig : 4*Fintype.card N*v^(Q*q) ≤ Z^(Q*q) := calc
    _ ≤ 2^q*v^(Q*q) := Nat.mul_le_mul_right _ hnum
    _ = (2*v^Q)^q := by rw [mul_pow,pow_mul]
    _ ≤ (Z^Q)^q := Nat.pow_le_pow_left hv q
    _ = _ := (pow_mul ..).symm
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.mul_pos hQ hq))
  rw [hj] at hu hbig ⊢
  apply allInputs A B j u v (fun p => le_sup (f := fun z => (A z)ᶜ.card) (mem_univ p)) (fun y => le_sup (f := fun z => (B z).card) (mem_univ y))
  have hsmall := Nat.mul_le_mul_right (Z^j) hu
  have hz' : 0 < Z^(j+1) := pow_pos hz _
  change _ < Z^(j+1)
  change Fintype.card P*(j+1)*(u*Z^j) + Fintype.card N*v^(j+1) < Z^(j+1)
  simp only [Nat.succ_eq_add_one] at hsmall hbig
  nlinarith only [hsmall,hbig,hz',pow_succ Z j]


open Finset
open scoped Classical

theorem smallLoss {u b r D W S Z : ℕ} (hb : 0 < b) (hu : b ≤ u)
    (hD : (D^2)^2 ≤ b) (hr : (2*(2*r))^2 ≤ b) (hW : 8*W ≤ b^r)
    (H : (u^(2*r)*b^(2*r))*S ≤ ((D^2)^(2*r)*b^(2*r)+u^(2*r)*(2*(2*r))^(2*r))*Z) :
    4*W*S ≤ Z := by
  have one (x : ℕ) (hx : x^2 ≤ b) : 8*W*x^(2*r) ≤ b^(2*r) := calc
    _ ≤ b^r*(x^2)^r := (Nat.mul_le_mul_right _ hW).trans_eq (by rw [pow_mul])
    _ ≤ b^r*b^r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx r)
    _ = _ := by rw [two_mul,pow_add]
  have ha := (one _ hD).trans (Nat.pow_le_pow_left hu (2*r))
  have hc := one _ hr
  let A := u^(2*r)
  let B := b^(2*r)
  have ab : 0 < A*B := Nat.mul_pos (pow_pos (hb.trans_le hu) _) (pow_pos hb _)
  apply Nat.le_of_mul_le_mul_left _ ab
  have h₁ := Nat.mul_le_mul_right B ha
  have h₂ := Nat.mul_le_mul_left A hc
  have hsum : 4*W*((D^2)^(2*r)*B+A*(2*(2*r))^(2*r)) ≤ A*B := by
    change 8*W*(D^2)^(2*r)*B ≤ A*B at h₁
    change A*(8*W*(2*(2*r))^(2*r)) ≤ A*B at h₂
    nlinarith only [h₁,h₂]
  calc
    _ = 4*W*((A*B)*S) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left (4*W) H).trans_eq (by rfl)
    _ = (4*W*((D^2)^(2*r)*B+A*(2*(2*r))^(2*r)))*Z := by dsimp only [A,B]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ hsum

theorem hardFloor {q u h b a d R r D Q g}
    (w : Fin a → Vec d) (t : Vec d) (lab : Fin a → Fin q × Fin q)
    (ss : List (Finset (Fin q))) (hlen : ss.length = 2*r) (ht : thin ss)
    (hs : ∀ S ∈ ss, S.card ≤ D ∧ HasLink (accepted w t lab (u+h)) (u+h) (2*R) S)
    (hb : 2 ≤ b) (hu : b ≤ u) (hg : 2^g+2 ≤ h)
    (hR : 0 < R) (hT : (used ss).card ≤ R) (hr : 0 < r)
    (hn : b*((2*r)*alphabet u h (b*(h-1))) ≤ R)
    (hsize : 2*((used ss).card*(h-1)) ≤ u+(h-1))
    (hD : (D^2)^2 ≤ b) (hrb : (2*(2*r))^2 ≤ b)
    (hpW : 8*((b*(h-1))^h*(Q*q)) ≤ b^r)
    (hnum : 4*(h-1)^(h*(b*(h-1))) ≤ 2^q) (hQ : 0 < Q) (hq : 0 < q)
    (hneg : 2*(u+(h-1))^q ≤
        {x : Fin q → Fin (u+(h-1)) | ¬pass w t (fun j => x (lab j).1 ≠ x (lab j).2)}.ncard * Q) :
    (b-1)^(g+1) ≤ ((Q*q)*a)*(2^g-1).choose g := by
  classical
  let M := b*(h-1)
  let T := used ss
  let N := {y : Fin h × Fin M → Fin (h-1) // balanced y}
  let A (P : Fin h → Fin M) := live (u := u) w t lab T (posTest P)
  let B (y : N) := live (u := u) w t lab T (negTest y.val)
  have hp2 := Nat.two_pow_pos g
  have hpos : 0 < h := by omega
  have upos : 0 < u := by omega
  have hh : 0 < h-1 := by omega
  have hm : 0 < M := Nat.mul_pos (by omega) hh
  have hn' : 0 < alphabet u h M := by unfold alphabet; positivity
  have hz : 0 < Fintype.card (Seeds q u h M) := by
    simp only [Seeds,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin]
    positivity
  have hsplit : 2*r = (2*r-1)+1 := by omega
  have hp P : 4*(Fintype.card (Fin h → Fin M)*(Q*q))*(A P)ᶜ.card ≤ Fintype.card (Seeds q u h M) := by
    have H := seedPos w t lab ss P ⟨0,hh⟩ (⟨0,by omega⟩,⟨0,hm⟩) ht hs hR hT
      (l := 2*r-1) (by rwa [← hsplit]) hb hn'
    rw [← hsplit,hlen] at H
    rw [show Fintype.card (Fin h → Fin M) = M^h by simp]
    exact smallLoss (by omega) hu hD hrb hpW H
  have hnN : 4*Fintype.card N ≤ 2^q := by
    apply le_trans (Nat.mul_le_mul_left 4 (Fintype.card_subtype_le _))
    simpa only [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin] using hnum
  obtain ⟨f,hp',hn'⟩ := pickTrials A B Q q hz hQ hq (fun P => by simpa only [card_compl] using hp P)
    (fun y => by simpa only [card_compl] using seedNeg w t lab T y.val y.property hsize (by omega) hneg) hnN
  obtain ⟨s,d',v,τ,labels,hcost,hz'⟩ := assembleRows w t (fun i => rowMap lab T (f i))
  have hpGate P := (hz' (posTest P)).2 (fun i => (mem_filter.mp (hp' P i)).2)
  have hnGate (y : N) : ¬pass v τ (fun j => negTest y.val (labels j) = true) := by
    obtain ⟨i,hi⟩ := hn' y
    exact fun ha => hi (mem_filter.mpr ⟨mem_univ _,(hz' _ |>.1 ha) i⟩)
  obtain ⟨_,χ,hy,_⟩ := encode hg (by omega : 0 < b)
  have hτ : τ ≠ 0 := by
    intro he
    apply hnGate ⟨χ (fun _ => ∅),hy _⟩
    rw [he]
    exact Submodule.zero_mem _
  have hh' := partiteFloor (ZMod 2) g h b s d' v τ (fun j => (labels j).val)
      hτ hg hb (fun j => (labels j).property)
      (fun P => by
        have he : {j | posTest P (labels j) = true} =
            {j | P (labels j).val.1.1 = (labels j).val.1.2 ∧ P (labels j).val.2.1 = (labels j).val.2.2} := by
          ext j
          simp only [Set.mem_ofPred_eq,posTest,decide_eq_true_eq]
          exact and_congr eq_comm eq_comm
        rw [← he]
        exact hpGate P)
      (fun y hy => by simpa only [negTest,pass,decide_eq_true_eq] using hnGate ⟨y,hy⟩)
  exact hh'.trans (Nat.mul_le_mul_right _ (by simpa only [Fintype.card_fin] using hcost))


theorem chooseCap {q k : ℕ} (hk : 2 ≤ k) : q.choose k ≤ q^2*(q-2).choose (k-2) := by
  have hc := Nat.choose_mul (n := q) hk
  have h₁ := Nat.choose_succ_right_eq k 1
  have h₂ := Nat.choose_succ_right_eq q 1
  simp only [Nat.reduceAdd,Nat.choose_one_right] at h₁ h₂
  have he : (k*(k-1))*q.choose k = (q*(q-1))*(q-2).choose (k-2) := by
    rw [← h₁,← h₂]
    nlinarith only [hc]
  calc
    _ ≤ (k*(k-1))*q.choose k := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
    _ = _ := he
    _ ≤ _ := Nat.mul_le_mul_right _ (by rw [pow_two]; exact Nat.mul_le_mul_left _ (Nat.sub_le ..))

theorem rootBounds {q k B : ℕ} (hB : 2 ≤ B) (hq : (B^8+1)^3 ≤ q) (hk : q < (k+1)^3) :
    ∃ b, B ≤ b ∧ b^8 ≤ k ∧ q ≤ b^48 := by
  have hex : ∃ b : ℕ, k < (b+1)^8 := ⟨k,lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_self_pow (by decide) _)⟩
  let b := Nat.find hex
  have high : k < (b+1)^8 := Nat.find_spec hex
  have low : b^8 ≤ k := by
    cases he : b with
    | zero => simp
    | succ n =>
      have hh := Nat.find_min hex (m := n) (show n < b by omega)
      simpa using Nat.le_of_not_gt hh
  have hkB := (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).1 (hq.trans hk.le)
  have h := (Nat.pow_le_pow_iff_left (by decide : 8 ≠ 0)).1
    (show B^8 ≤ (b+1)^8 from by omega)
  have hBb : B ≤ b := by
    by_contra! hn
    have hh := Nat.pow_le_pow_left (by omega : b+1 ≤ B) 8
    omega
  refine ⟨b,hBb,low,?_⟩
  have hb : b+1 ≤ b^2 := by nlinarith [show 2 ≤ b by omega]
  calc
    q ≤ (k+1)^3 := hk.le
    _ ≤ ((b+1)^8)^3 := Nat.pow_le_pow_left high 3
    _ ≤ ((b^2)^8)^3 := Nat.pow_le_pow_left (Nat.pow_le_pow_left hb _) _
    _ = _ := by ring

theorem posBudget {b h q G : ℕ} (hb : 8 ≤ b) (hh : h-1 ≤ b) (hq : q ≤ b^48) :
    8*((b*(h-1))^h*(q^(G+1)*q)) ≤ b^(2*h+48*(G+2)+1) := by
  have hm : b*(h-1) ≤ b^2 := by simpa [pow_two] using Nat.mul_le_mul_left b hh
  calc
    _ ≤ b*(((b^2)^h)*((b^48)^(G+2))) := by
      rw [← pow_succ]
      exact Nat.mul_le_mul hb (Nat.mul_le_mul (Nat.pow_le_pow_left hm _) (Nat.pow_le_pow_left hq _))
    _ = _ := by rw [pow_succ b (2*h+48*(G+2)),pow_add b (2*h),pow_mul b 2,pow_mul b 48]; ring

theorem negBudget {b h q : ℕ} (hb : 2 ≤ b) (hh : h^3 ≤ b) (hq : b^8 ≤ q) :
    4*(h-1)^(h*(b*(h-1))) ≤ 2^q := by
  have hh' : h-1 ≤ 2^h := (Nat.sub_le ..).trans Nat.lt_two_pow_self.le
  have hsmall : h*(h*(b*(h-1))) ≤ b^2 := calc
    _ ≤ h*(h*(b*h)) := by gcongr; exact Nat.sub_le .. 
    _ = h^3*b := by ring
    _ ≤ _ := by simpa [pow_two] using Nat.mul_le_mul_right b hh
  have hpow : b^2+2 ≤ b^8 := by
    have hstep := Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 3 ≤ 8)
    have hmul := Nat.mul_le_mul_left (b^2) hb
    have htwo : 2 ≤ b^2 := (show 2 ≤ b from hb).trans (Nat.le_self_pow (by decide) _)
    rw [pow_succ b 2] at hstep
    nlinarith only [hstep,hmul,htwo]
  calc
    _ ≤ 4*(2^h)^(h*(b*(h-1))) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh' _)
    _ = 2^(2+h*(h*(b*(h-1)))) := by rw [pow_add 2 2,pow_mul 2 h]; rfl
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem costContradiction {b q a G g : ℕ} (hb : 3 ≤ b) (hq : q ≤ b^48) (ha : a ≤ q^G)
    (hg : 2*(48*(2*G+2)+1) ≤ g) (hcoeff : (2^g-1).choose g ≤ b)
    (H : (b-1)^(g+1) ≤ (q^(G+1)*q*a)*(2^g-1).choose g) : False := by
  have hcost : (q^(G+1)*q*a)*(2^g-1).choose g ≤ b^(48*(2*G+2)+1) := calc
    _ ≤ (q^(G+1)*q*q^G)*b := Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) hcoeff
    _ = q^(2*G+2)*b := by rw [show 2*G+2 = (G+1+1)+G by omega,pow_add q (G+1+1),pow_succ q (G+1)]
    _ ≤ ((b^48)^(2*G+2))*b := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hq _)
    _ = _ := by rw [pow_succ b (48*(2*G+2)),pow_mul b 48]
  have hb' : b ≤ (b-1)^2 := by
    have := Nat.sub_add_cancel (by omega : 1 ≤ b)
    nlinarith [show 2 ≤ b-1 by omega]
  have H' := ((H.trans hcost).trans (Nat.pow_le_pow_left hb' _)).trans
    (show ((b-1)^2)^(48*(2*G+2)+1) ≤ (b-1)^g by
      rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) hg)
  have pos : 0 < (b-1)^g := pow_pos (by omega) _
  rw [pow_succ] at H'
  nlinarith [Nat.mul_le_mul_left ((b-1)^g) (show 2 ≤ b-1 by omega)]

end L_clb_504

theorem P504 : ∀ G : ℕ, ∃ m q₀ : ℕ, ∀ (q k a d : ℕ) (w : Fin a → (Fin d → ZMod 2)) (t : Fin d → ZMod 2)
  (lab : Fin a → Fin q × Fin q),
  q₀ ≤ q → k ^ 3 ≤ q → q < (k + 1) ^ 3 → a ≤ q ^ G →
  ¬ ((m + 1) * (k * (k - 1)) * q.choose k ≤
        {K : Finset (Fin q) | K.card = k ∧ t ∈ Submodule.span (ZMod 2)
          (Set.image w {j : Fin a | (lab j).1 ∈ K ∧ (lab j).2 ∈ K ∧ (lab j).1 ≠ (lab j).2})}.ncard *
          (q * (q - 1)) ∧
      2 * (k - 1) ^ q ≤
        {χ : Fin q → Fin (k - 1) | t ∉ Submodule.span (ZMod 2)
          (Set.image w {j : Fin a | χ (lab j).1 ≠ χ (lab j).2})}.ncard * q ^ (G + 1)) := by

  classical
  intro G
  let g := 2*(48*(2*G+2)+1)
  let h := 2^g+2
  let r := 2*h+48*(G+2)+1
  let D := 100
  let m := (2*r*D).choose 2
  let B := 8+h^3+(2^g-1).choose g+(D^2)^2+(2*(2*r))^2+2*r*D+
    2*(2*r*D*(h-1))+(2*r)*h*(h-1)+h
  refine ⟨m,(B^8+1)^3,?_⟩
  intro q k a d w t lab hq hkq hqk ha both
  obtain ⟨hp,hn⟩ := both
  have hB : 8 ≤ B := by dsimp only [B]; omega
  obtain ⟨b,hBb,hbk,hqb⟩ := L_clb_504.rootBounds (by omega : 2 ≤ B) hq hqk
  have hb : 8 ≤ b := by omega
  have hb0 : 0 < b := by omega
  have hhb : h ≤ b := by apply le_trans _ hBb; dsimp only [B]; omega
  have hh : 2 ≤ h := Nat.le_add_left 2 _
  have hh1 : 0 < h-1 := by omega
  have hD : (D^2)^2 ≤ b := by apply le_trans _ hBb; dsimp only [B]; omega
  have hrb : (2*(2*r))^2 ≤ b := by apply le_trans _ hBb; dsimp only [B]; omega
  have hT0 : 2*r*D ≤ b := by apply le_trans _ hBb; dsimp only [B]; omega
  have hsize0 : 2*(2*r*D*(h-1)) ≤ b := by apply le_trans _ hBb; dsimp only [B]; omega
  have hseed : (2*r)*h*(h-1) ≤ b := ((Nat.le_add_left _ _).trans (Nat.le_add_right _ h)).trans hBb
  have hcub : h^3 ≤ b := by apply le_trans _ hBb; dsimp only [B]; omega
  have hcoeff : (2^g-1).choose g ≤ b := by apply le_trans _ hBb; dsimp only [B]; omega
  have hb2 : b^2 ≤ k := (Nat.pow_le_pow_right hb0 (by decide : 2 ≤ 8)).trans hbk
  have hbig : b+h ≤ k := by nlinarith [Nat.mul_le_mul_left b (show 2 ≤ b by omega)]
  let u := k-h
  have hku : u+h = k := Nat.sub_add_cancel (by omega)
  have hu : b ≤ u := by omega
  have hk : 2 ≤ k := by omega
  have hk' : k ≤ q := (Nat.le_self_pow (by decide : 3 ≠ 0) k).trans hkq
  let R := k*b^3
  have hR : 0 < R := Nat.mul_pos (by omega) (pow_pos hb0 _)
  have h4 : 2*b^4 ≤ k := calc
    _ ≤ b^4*b^4 := Nat.mul_le_mul_right _ ((show 2 ≤ b by omega).trans (Nat.le_self_pow (by decide) _))
    _ = b^8 := by ring
    _ ≤ _ := hbk
  have hscale : b*(2*R*k) ≤ q := calc
    _ = (2*b^4)*k^2 := by dsimp only [R]; ring
    _ ≤ k*k^2 := Nat.mul_le_mul_right _ h4
    _ ≤ _ := by simpa [pow_succ,mul_comm] using hkq
  have hdens : q.choose k ≤ b^D*(q-2).choose (k-2) := by
    apply (L_clb_504.chooseCap hk).trans
    apply Nat.mul_le_mul_right
    calc
      q^2 ≤ (b^48)^2 := Nat.pow_le_pow_left hqb _
      _ = b^96 := by ring
      _ ≤ _ := Nat.pow_le_pow_right hb0 (by decide : 96 ≤ 100)
  obtain ⟨ss,hlen,ht,hT,hs⟩ := L_clb_504.gateCores (R := 2*R) (r := 2*r) w t lab hk hk'
    (by omega) (by omega) hscale hdens (by rfl : m ≤ m) hp
  have hT' : (L_clb_504.used ss).card ≤ R := by
    apply (hT.trans hT0).trans
    exact (show b ≤ k by omega).trans (Nat.le_mul_of_pos_right _ (pow_pos hb0 _))
  have hseed' : b*((2*r)*L_clb_504.alphabet u h (b*(h-1))) ≤ R := calc
    _ = (u+(h-1))*((2*r)*h*(h-1))*b^2 := by unfold L_clb_504.alphabet; ring
    _ ≤ k*b*b^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) hseed)
    _ = R := by dsimp only [R]; ring
  have hsize : 2*((L_clb_504.used ss).card*(h-1)) ≤ u+(h-1) :=
    (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hT)).trans (hsize0.trans (by omega))
  have hQ : 0 < q^(G+1) := pow_pos (by omega) _
  have hc : u+(h-1) = k-1 := by omega
  have HH := L_clb_504.hardFloor (g := g) w t lab ss hlen ht (by simpa only [hku,L_clb_504.accepted,L_clb_504.pass] using hs)
    (by omega) hu (by rfl : 2^g+2 ≤ h) hR hT' (by dsimp only [r]; omega) hseed' hsize hD hrb
    (L_clb_504.posBudget hb (by omega : h-1 ≤ b) hqb)
    (L_clb_504.negBudget (by omega) hcub (hbk.trans hk')) hQ (by omega)
    (by rw [hc]; exact hn)
  exact L_clb_504.costContradiction (by omega) hqb ha (by rfl : 2*(48*(2*G+2)+1) ≤ g) hcoeff HH

abbrev Ambient (a : ℕ) := (Fin a → ZMod 2) × ZMod 2

def inside {q a : ℕ} (lab : Fin a → Fin q × Fin q) (K : Finset (Fin q)) (j : Fin a) : Prop :=
  (lab j).1 ∈ K ∧ (lab j).2 ∈ K ∧ (lab j).1 ≠ (lab j).2

open scoped Classical
noncomputable def cliqueVec {q a : ℕ} (lab : Fin a → Fin q × Fin q) (K : Finset (Fin q)) :
    Fin a → ZMod 2 := fun j => if inside lab K j then 1 else 0

def unitRow {a : ℕ} (j : Fin a) : Fin a → ZMod 2 := Pi.single j 1

theorem cliqueSum {q a : ℕ} (lab : Fin a → Fin q × Fin q) (K : Finset (Fin q)) :
    ∑ j ∈ Finset.univ.filter (inside lab K), unitRow j = cliqueVec lab K := by
  classical
  funext i
  simp [Finset.sum_apply, unitRow, Pi.single_apply, cliqueVec]

noncomputable def relationMap {q a : ℕ} (lab : Fin a → Fin q × Fin q) (U : Finset (Finset (Fin q))) :
    (Finset (Fin q) → ZMod 2) →ₗ[ZMod 2] Ambient a :=
  ∑ K ∈ U, (LinearMap.proj K).smulRight (cliqueVec lab K, -1)

theorem relation_single {q a : ℕ} {lab : Fin a → Fin q × Fin q} {U : Finset (Finset (Fin q))}
    {K : Finset (Fin q)} (hK : K ∈ U) :
    (cliqueVec lab K, -1) ∈ (relationMap lab U).range := by
  classical
  refine ⟨Pi.single K 1, ?_⟩
  simp [relationMap, LinearMap.sum_apply, Pi.single_apply, ite_smul, hK]

theorem selectCoeffs {α : Type} (s : Finset α) (c f : α → ZMod 2) :
    ∑ x ∈ s, c x * f x = ∑ x ∈ s.filter (fun x => c x = 1), f x := by
  classical
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  have hh : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases hh (c x) with h | h <;> simp [h]

theorem acceptClique {q a d : ℕ} (lab : Fin a → Fin q × Fin q) (U : Finset (Finset (Fin q)))
    (F : Ambient a →ₗ[ZMod 2] (Fin d → ZMod 2)) (hF : (relationMap lab U).range ≤ F.ker)
    {K : Finset (Fin q)} (hK : K ∈ U) :
    F (0,1) ∈ Submodule.span (ZMod 2) ((fun j => F (unitRow j,0)) '' {j | inside lab K j}) := by
  classical
  have he : F (cliqueVec lab K,0) = F (0,1) := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact hF (by simpa using relation_single (lab := lab) hK)
  rw [← he, ← cliqueSum]
  have hs : (∑ j ∈ Finset.univ.filter (inside lab K), (unitRow j, (0 : ZMod 2))) =
      (∑ j ∈ Finset.univ.filter (inside lab K), unitRow j, 0) := by
    apply Prod.ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  rw [← hs, map_sum]
  apply Submodule.sum_mem
  intro j hj
  exact Submodule.subset_span ⟨j, (Finset.mem_filter.mp hj).2, rfl⟩

theorem liftRows {a d : ℕ} (F : Ambient a →ₗ[ZMod 2] (Fin d → ZMod 2)) (S : Set (Fin a))
    {t : Fin d → ZMod 2} (ht : t ∈ Submodule.span (ZMod 2) ((fun j => F (unitRow j,0)) '' S)) :
    ∃ v : Fin a → ZMod 2, F (v,0) = t ∧ ∀ j ∉ S, v j = 0 := by
  induction ht using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨j, hj, rfl⟩ := h
    refine ⟨unitRow j, rfl, ?_⟩
    intro i hi
    simp [unitRow, show i ≠ j by rintro rfl; exact hi hj]
  | zero => exact ⟨0, F.map_zero, by simp⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨x, rfl, hx⟩ := hx
    obtain ⟨y, rfl, hy⟩ := hy
    refine ⟨x+y, ?_, fun j hj => by simp [hx j hj, hy j hj]⟩
    simpa using F.map_add (x,0) (y,0)
  | smul r _ _ hx =>
    obtain ⟨x, rfl, hx⟩ := hx
    refine ⟨r • x, ?_, fun j hj => by simp [hx j hj]⟩
    simpa using F.map_smul r (x,0)

theorem rejectColor {q a d n : ℕ} (lab : Fin a → Fin q × Fin q) (onto : Function.Surjective lab)
    (U : Finset (Finset (Fin q))) (F : Ambient a →ₗ[ZMod 2] (Fin d → ZMod 2))
    (hF : F.ker ≤ (relationMap lab U).range) (χ : Fin q → Fin n)
    (hχ : ∀ V ⊆ U, Odd V.card → ∃ i j : Fin q, i < j ∧ χ i = χ j ∧
      Odd (V.filter (fun K : Finset (Fin q) => i ∈ K ∧ j ∈ K)).card) :
    F (0,1) ∉ Submodule.span (ZMod 2) ((fun j => F (unitRow j,0)) '' {j | χ (lab j).1 ≠ χ (lab j).2}) := by
  classical
  intro ht
  obtain ⟨v, hv, hvzero⟩ := liftRows _ _ ht
  have hker : (v,0) - (0,1) ∈ F.ker := by
    rw [LinearMap.mem_ker, map_sub, hv, sub_self]
  obtain ⟨c, hc⟩ := hF hker
  let V := U.filter (fun K => c K = 1)
  have hsum : ∑ K ∈ U, c K = (V.card : ZMod 2) := by
    simpa [V] using selectCoeffs U c (fun _ => 1)
  have hsnd := congrArg Prod.snd hc
  simp [relationMap, LinearMap.sum_apply, Prod.snd_sum, hsum] at hsnd
  have hodd : Odd V.card := ZMod.natCast_eq_one_iff_odd.mp hsnd
  obtain ⟨i,j,hij,hcol,hcount⟩ := hχ V (Finset.filter_subset _ _) hodd
  obtain ⟨e, he⟩ := onto (i,j)
  have hzero : v e = 0 := hvzero e (by simpa [he] using hcol)
  have hfst := congrArg (fun x : Ambient a => x.1 e) hc
  simp [relationMap, LinearMap.sum_apply, Prod.fst_sum, Finset.sum_apply, hzero] at hfst
  rw [selectCoeffs] at hfst
  change ∑ K ∈ V, cliqueVec lab K e = 0 at hfst
  have hentry (K : Finset (Fin q)) : cliqueVec lab K e = (if i ∈ K ∧ j ∈ K then 1 else 0) := by
    simp [cliqueVec, inside, he, hij.ne]
  simp only [hentry, Finset.sum_boole] at hfst
  have hone := ZMod.natCast_eq_one_iff_odd.mpr hcount
  exact zero_ne_one (hfst.symm.trans hone)

end PEqualNP.Outside.L_clb_652

theorem PEqualNP.Outside.L_clb_652 : ∀ B : ℕ, ∃ μ q₀ : ℕ, ∀ (q k : ℕ) (U : Finset (Finset (Fin q))),
  q₀ ≤ q → k ^ 3 ≤ q → q < (k + 1) ^ 3 → (∀ K ∈ U, K.card = k) →
  (k - 1) ^ q ≤ {χ : Fin q → Fin (k - 1) | ∀ V ⊆ U, Odd V.card →
      ∃ i j : Fin q, i < j ∧ χ i = χ j ∧ Odd (V.filter (fun K : Finset (Fin q) => i ∈ K ∧ j ∈ K)).card}.ncard *
    q ^ B →
  U.card * (q * (q - 1)) ≤ μ * (k * (k - 1)) * q.choose k := by
  classical
  intro B
  obtain ⟨m, qmin, H⟩ := L_clb_652.P504 (B+2)
  refine ⟨m+1, max qmin 2, ?_⟩
  intro q k U hq hk hk' hcard hgood
  let lab : Fin (q*q) → Fin q × Fin q := finProdFinEquiv.symm
  let N := (L_clb_652.relationMap lab U).range
  let Q := L_clb_652.Ambient (q*q) ⧸ N
  let E := (Module.finBasis (ZMod 2) Q).equivFun
  let F := E.toLinearMap.comp N.mkQ
  have hker : F.ker = N := by
    ext x
    change E (N.mkQ x) = 0 ↔ x ∈ N
    rw [map_eq_zero_iff E E.injective]
    exact Submodule.Quotient.mk_eq_zero N
  let w := fun j => F (L_clb_652.unitRow j,0)
  let t := F (0,1)
  have hq2 : 2 ≤ q := (le_max_right _ _).trans hq
  have ha : q*q ≤ q^(B+2) := by
    rw [← sq]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have h := H q k (q*q) _ w t lab ((le_max_left _ _).trans hq) hk hk' ha
  have hp : U.card ≤ {K : Finset (Fin q) | K.card = k ∧ t ∈ Submodule.span (ZMod 2)
      (Set.image w {j | (lab j).1 ∈ K ∧ (lab j).2 ∈ K ∧ (lab j).1 ≠ (lab j).2})}.ncard := by
    rw [← Set.ncard_coe_finset U]
    apply Set.ncard_le_ncard (ht := Set.toFinite _)
    intro K hK
    exact ⟨hcard K hK, L_clb_652.acceptClique lab U F hker.ge hK⟩
  apply le_of_not_gt
  intro hlarge
  apply h
  refine ⟨hlarge.le.trans (Nat.mul_le_mul_right _ hp), ?_⟩
  have hn := Set.ncard_le_ncard (t := {χ : Fin q → Fin (k-1) | t ∉ Submodule.span (ZMod 2)
      (Set.image w {j | χ (lab j).1 ≠ χ (lab j).2})})
    (s := {χ : Fin q → Fin (k - 1) | ∀ V ⊆ U, Odd V.card →
      ∃ i j : Fin q, i < j ∧ χ i = χ j ∧ Odd (V.filter (fun K : Finset (Fin q) => i ∈ K ∧ j ∈ K)).card})
    (fun χ hχ => L_clb_652.rejectColor lab finProdFinEquiv.symm.surjective U F hker.le χ hχ)
  calc
    2 * (k-1)^q ≤ 2 * (_ * q^B) := Nat.mul_le_mul_left _ hgood
    _ ≤ q^3 * (_ * q^B) := Nat.mul_le_mul (hq2.trans (Nat.le_self_pow (by decide : 3 ≠ 0) q))
      (Nat.mul_le_mul_right _ hn)
    _ = _ := by rw [show B+2+1 = B+3 by omega, pow_add]; ring
