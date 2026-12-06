import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_717

private abbrev Edge (m : ℕ) := Fin m × Fin m
private abbrev Graph (m : ℕ) := Finset (Edge m)
private abbrev Fits {m} (s : Graph m) (σ : Equiv.Perm (Fin m)) := ∀ k, (k, σ k) ∈ s

private noncomputable def forced {m} (s : Graph m) : Graph m := by
  classical
  exact Finset.univ.filter fun e => ∀ σ, Fits s σ → σ e.1 = e.2

private lemma memForced {m} {s : Graph m} {e : Edge m} :
    e ∈ forced s ↔ ∀ σ, Fits s σ → σ e.1 = e.2 := by
  classical
  simp [forced]

private lemma edgeForced {m} {y : Graph m} {e : Edge m} (hy : ¬ ∃ σ, Fits y σ) :
    e ∈ forced (insert e y) := by
  apply memForced.mpr
  intro σ hσ
  by_contra hn
  apply hy
  refine ⟨σ, fun k => ?_⟩
  rcases Finset.mem_insert.mp (hσ k) with h | h
  · rcases e with ⟨a,b⟩
    cases h
    exact (hn rfl).elim
  · exact h

private lemma covered {m} {x y : Graph m} {i : Edge m} (hd : x \ y = {i}) :
    x ⊆ insert i y := by
  intro e he
  by_cases h : e ∈ y
  · exact Finset.mem_insert_of_mem h
  · have hmem := Finset.mem_sdiff.mpr ⟨he,h⟩
    rw [hd, Finset.mem_singleton] at hmem
    exact Finset.mem_insert.mpr (Or.inl hmem)

private lemma identify {m} {x y : Graph m} {i : Edge m}
    (hx : ∃ σ, Fits x σ) (hy : ¬ ∃ σ, Fits y σ) (hd : x \ y = {i})
    (hh : forced x ⊆ forced (insert i y)) :
    forced x = forced (insert i y) ∧
    ∀ e, (∃ σ, Fits (insert e y) σ) → forced x = forced (insert e y) → e = i := by
  refine ⟨Finset.Subset.antisymm hh ?_, ?_⟩
  · intro e h
    exact memForced.mpr fun σ hs => memForced.mp h σ fun k => covered hd (hs k)
  · intro e hpm heq
    obtain ⟨σ, hσ⟩ := hx
    have hF := edgeForced (e := e) hy
    rw [← heq] at hF
    have hz := hσ e.1
    rw [memForced.mp hF σ hσ] at hz
    have hn : e ∉ y := by
      intro h
      rw [Finset.insert_eq_of_mem h] at hpm
      exact hy hpm
    have hmem := Finset.mem_sdiff.mpr ⟨show e ∈ x from hz,hn⟩
    rwa [hd, Finset.mem_singleton] at hmem

private noncomputable def codePoly {K : Type} [Field K] {m} (s : Graph m) : Polynomial K :=
  ∑ e ∈ s, Polynomial.monomial (finProdFinEquiv e).val 1

private lemma codeInj {K : Type} [Field K] {m} :
    Function.Injective (codePoly (K := K) (m := m)) := by
  classical
  have coeff (s : Graph m) (e : Edge m) :
      (codePoly (K := K) s).coeff (finProdFinEquiv e).val = if e ∈ s then 1 else 0 := by
    simp only [codePoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply,
      Fin.val_inj, Equiv.apply_eq_iff_eq]
    simp
  intro s t h
  ext e
  have eq := congrArg (fun p : Polynomial K => p.coeff (finProdFinEquiv e).val) h
  rw [coeff, coeff] at eq
  by_cases hs : e ∈ s <;> by_cases ht : e ∈ t <;> simp_all

private lemma codeDeg {K : Type} [Field K] {m} (s : Graph m) :
    (codePoly (K := K) s).natDegree ≤ m*m :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun e _ =>
    (Polynomial.natDegree_monomial_le _).trans (finProdFinEquiv e).isLt.le

private lemma goodPoint {K : Type} [Field K] [Fintype K] {m}
    (hsize : m^6 < Fintype.card K) (s : Edge m → Graph m) :
    ∃ z : K, ∀ i j, (codePoly (s i)).eval z = (codePoly (s j)).eval z → s i = s j := by
  classical
  let D (a : Edge m × Edge m) := codePoly (K := K) (s a.1) - codePoly (s a.2)
  let bad (a : Edge m × Edge m) := (D a).roots.toFinset
  let allBad := Finset.univ.biUnion bad
  have bound (a) : (bad a).card ≤ m*m :=
    ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)).trans
      ((Polynomial.natDegree_sub_le _ _).trans (max_le (codeDeg _) (codeDeg _)))
  have hcard : allBad.card ≤ m^6 := calc
    _ ≤ ∑ a, (bad a).card := Finset.card_biUnion_le
    _ ≤ ∑ _a : Edge m × Edge m, m*m := Finset.sum_le_sum fun a _ => bound a
    _ = _ := by simp [Fintype.card_prod]; ring
  have hne := (Finset.card_lt_iff_ne_univ allBad).mp (hcard.trans_lt hsize)
  have hex : ∃ z, z ∉ allBad := by
    by_contra! h
    exact hne (Finset.eq_univ_of_forall h)
  obtain ⟨z,hz⟩ := hex
  refine ⟨z, fun i j h => ?_⟩
  by_contra hn
  have hD : D (i,j) ≠ 0 := sub_ne_zero.mpr fun he => hn (codeInj he)
  apply hz
  apply Finset.mem_biUnion.mpr
  refine ⟨(i,j),Finset.mem_univ _, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hD).mpr ?_)⟩
  simpa [Polynomial.IsRoot,D] using sub_eq_zero.mpr h

private abbrev Bits (k : ℕ) := Fin k → Bool

private def messages {X : Type} {k} (a : X → Bits k) (b c : X → Bits k → Bits k)
    (x y : X) : Bits (k + (k+k)) :=
  Fin.append (a y) (Fin.append (b x (a y)) (c y (b x (a y))))

private lemma earlier {k n} (i : Fin k) (j : Fin n) : i.castAdd n < j.natAdd k := by
  change i.val < k + j.val
  omega

private lemma owners {X : Type} {k} (a : X → Bits k) (b c : X → Bits k → Bits k)
    (t : Fin (k+(k+k))) (w : Bits (k+(k+k))) :
    (∀ x y y', (∀ u < t, messages a b c x y u = w u) →
      (∀ u < t, messages a b c x y' u = w u) → messages a b c x y t = messages a b c x y' t) ∨
    (∀ x x' y, (∀ u < t, messages a b c x y u = w u) →
      (∀ u < t, messages a b c x' y u = w u) → messages a b c x y t = messages a b c x' y t) := by
  induction t using Fin.addCases with
  | left j =>
    right
    intros
    simp only [messages, Fin.append_left]
  | right j =>
    induction j using Fin.addCases with
    | left j =>
      left
      intro x y y' h h'
      have eq : a y = a y' := by
        funext i
        exact (by simpa only [messages, Fin.append_left] using
          (h _ (earlier i (j.castAdd k))).trans (h' _ (earlier i (j.castAdd k))).symm)
      simp only [messages, Fin.append_right, Fin.append_left, eq]
    | right j =>
      right
      intro x x' y h h'
      have eq : b x (a y) = b x' (a y) := by
        funext i
        have lt := (Fin.natAdd_lt_natAdd_iff k).mpr (earlier i j)
        simpa only [messages, Fin.append_right, Fin.append_left] using (h _ lt).trans (h' _ lt).symm
      simp only [messages, Fin.append_right, eq]

private noncomputable def bitsEmb (A : Type) [Fintype A] {k} (h : Fintype.card A ≤ 2^k) :
    A ↪ Bits k :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa [Bits] using h))

end PEqualNP.Outside.L_clb_717

open PEqualNP.Outside.L_clb_717 in
theorem PEqualNP.Outside.L_clb_717 : ∃ C : ℕ, ∀ (m l g : ℕ), 2 ≤ m → 1 ≤ g →
  ∃ (d : ℕ) (τ : Finset (Fin m × Fin m) → Finset (Fin m × Fin m) → Fin d → Bool)
    (o : (Fin d → Bool) → Fin m × Fin m),
    d ≤ C * Nat.clog 2 m ∧
    (∀ t : Fin d, ∀ w : Fin d → Bool,
      (∀ x y y' : Finset (Fin m × Fin m), (∀ u < t, τ x y u = w u) → (∀ u < t, τ x y' u = w u) →
        τ x y t = τ x y' t) ∨
      (∀ x x' y : Finset (Fin m × Fin m), (∀ u < t, τ x y u = w u) → (∀ u < t, τ x' y u = w u) →
        τ x y t = τ x' y t)) ∧
    ∀ (x y : Finset (Fin m × Fin m)) (i : Fin m × Fin m), x.card = l → y.card = l + g →
      (∃ σ : Equiv.Perm (Fin m), ∀ k : Fin m, (k, σ k) ∈ x) →
      ¬ (∃ σ : Equiv.Perm (Fin m), ∀ k : Fin m, (k, σ k) ∈ y) →
      x \ y = {i} →
      (∀ e : Fin m × Fin m, (∀ σ : Equiv.Perm (Fin m), (∀ k : Fin m, (k, σ k) ∈ x) → σ e.1 = e.2) →
        ∀ σ : Equiv.Perm (Fin m), (∀ k : Fin m, (k, σ k) ∈ insert i y) → σ e.1 = e.2) →
      o (τ x y) = i := by
  classical
  refine ⟨21, ?_⟩
  intro m l g hm _
  let q := Nat.clog 2 m
  let k := 6*q+1
  let K := GaloisField 2 k
  let : Fintype K := Fintype.ofFinite K
  have hk : k ≠ 0 := by simp [k]
  have cardK : Fintype.card K = 2^k := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 k hk
  have hsize : m^6 < Fintype.card K := calc
    m^6 ≤ (2^q)^6 := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) m) _
    _ = 2^(6*q) := by rw [← pow_mul, Nat.mul_comm q]
    _ < _ := by rw [cardK]; exact Nat.pow_lt_pow_right (by decide) (by dsimp [k]; omega)
  have heSize : Fintype.card (Edge m) ≤ 2^k := by
    simp only [Edge, Fintype.card_prod, Fintype.card_fin, ← cardK]
    calc
      m*m = m^2 := (sq m).symm
      _ ≤ m^6 := Nat.pow_le_pow_right (by omega) (by decide)
      _ ≤ _ := hsize.le
  let enc := bitsEmb K cardK.le
  let edge := bitsEmb (Edge m) heSize
  let : Nonempty (Edge m) := ⟨⟨⟨0,by omega⟩,⟨0,by omega⟩⟩⟩
  let cand (y : Graph m) (e : Edge m) := forced (insert e y)
  let z (y : Graph m) := Classical.choose (goodPoint hsize (cand y))
  let a (y : Graph m) := enc (z y)
  let b (x : Graph m) (u : Bits k) := enc ((codePoly (forced x)).eval (Function.invFun enc u))
  let agrees (y : Graph m) (v : Bits k) (e : Edge m) :=
    (∃ σ, Fits (insert e y) σ) ∧ enc ((codePoly (cand y e)).eval (z y)) = v
  let pick (y : Graph m) (v : Bits k) : Edge m :=
    if h : ∃ e, agrees y v e then h.choose else Classical.choice inferInstance
  let c (y : Graph m) (v : Bits k) := edge (pick y v)
  let out (w : Bits (k+(k+k))) := Function.invFun edge (fun j => w ((j.natAdd k).natAdd k))
  refine ⟨_, messages a b c, out, ?_, owners a b c, ?_⟩
  · have hq : 0 < q := Nat.clog_pos (by decide) hm
    change k+(k+k) ≤ 21*q
    dsimp [k]
    omega
  · intro x y i _ _ hx hy hd hh
    have hf : forced x ⊆ forced (insert i y) :=
      fun e he => memForced.mpr (hh e (memForced.mp he))
    obtain ⟨heq,unique⟩ := identify hx hy hd hf
    have hb : b x (a y) = enc ((codePoly (forced x)).eval (z y)) := by
      simp only [b,a,Function.leftInverse_invFun enc.injective (z y)]
    have hmatch : agrees y (b x (a y)) i := by
      obtain ⟨σ,hσ⟩ := hx
      refine ⟨⟨σ,fun j => covered hd (hσ j)⟩, ?_⟩
      rw [hb, heq]
    have hex : ∃ e, agrees y (b x (a y)) e := ⟨i,hmatch⟩
    obtain ⟨hpm, hv⟩ := hex.choose_spec
    have hv' := enc.injective (hv.trans hmatch.2.symm)
    have he := (Classical.choose_spec (goodPoint hsize (cand y))) _ _ hv'
    have ans : pick y (b x (a y)) = i := by
      simp only [pick, dite_eq_left hex]
      exact unique _ hpm (heq.trans he.symm)
    simp only [out, messages, Fin.append_right, c]
    exact (Function.leftInverse_invFun edge.injective _).trans ans
