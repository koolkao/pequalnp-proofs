import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171483

open MvPolynomial

variable {m : ℕ} {K : Type} [Field K]

def bits (x : Fin m → Bool) (b : Bool) := Finset.univ.filter fun i => x i = b

def side (t : ℕ) (x : Fin m → Bool) := decide ((bits x true).card < t)

theorem bits_bound (t : ℕ) (x : Fin m → Bool) :
    (bits x (side t x)).card ≤ max (t - 1) (m - t) := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => x i = true)
  have hc : (bits x true).card + (bits x false).card = m := by
    simpa [bits] using h
  by_cases hl : (bits x true).card < t <;> simp [side, hl] <;> omega

theorem bits_inj (b : Bool) {x y : Fin m → Bool} (h : bits x b = bits y b) : x = y := by
  funext i
  have he := Finset.ext_iff.mp h i
  simp [bits] at he
  cases b <;> cases hx : x i <;> cases hy : y i <;> simp_all

def bitval (x : Fin m → Bool) (i : Fin m) : K := if x i = true then 1 else 0

noncomputable def flipPoly (Q : MvPolynomial (Fin m) K) := 1 + C (-1) * Q

theorem flip_degree (Q : MvPolynomial (Fin m) K) : (flipPoly Q).totalDegree ≤ Q.totalDegree := by
  apply (totalDegree_add _ _).trans
  have h := totalDegree_mul (C (-1 : K)) Q
  rw [totalDegree_C, Nat.zero_add] at h
  simpa only [totalDegree_one, Nat.zero_max] using h

noncomputable def lit (b : Bool) (i : Fin m) : MvPolynomial (Fin m) K :=
  if b then X i else flipPoly (X i)

theorem lit_degree (b : Bool) (i : Fin m) : (lit (K := K) b i).totalDegree ≤ 1 := by
  cases b
  · simpa [lit] using flip_degree (X i : MvPolynomial (Fin m) K)
  · simp [lit]

theorem eval_lit (y : Fin m → Bool) (b : Bool) (i : Fin m) :
    eval (bitval y) (lit b i) = (if y i = b then (1 : K) else 0) := by
  cases b <;> cases h : y i <;> simp [lit, flipPoly, bitval, h]

noncomputable def witness (P : MvPolynomial (Fin m) K) (t : ℕ) (x : Fin m → Bool) :=
  (∏ i ∈ bits x (side t x), lit (side t x) i) *
    (if side t x then flipPoly P else P)

theorem witness_degree (P : MvPolynomial (Fin m) K) (t : ℕ) (x : Fin m → Bool) :
    (witness P t x).totalDegree ≤ max (t - 1) (m - t) + P.totalDegree := by
  apply (totalDegree_mul _ _).trans
  apply Nat.add_le_add
  · apply (totalDegree_finsetProd _ _).trans
    apply le_trans (Finset.sum_le_sum (fun i _ => lit_degree (K := K) (side t x) i))
    simpa using bits_bound t x
  · split
    · exact flip_degree P
    · rfl

theorem witness_eval (P : MvPolynomial (Fin m) K) (t : ℕ) (x y : Fin m → Bool)
    (hy : eval (bitval y) P = if side t y then 0 else 1) :
    eval (bitval y) (witness P t x) =
      if side t x = side t y ∧ bits x (side t x) ⊆ bits y (side t y) then 1 else 0 := by
  simp only [witness, map_mul, map_prod, eval_lit, Finset.prod_boole]
  cases hx : side t x <;> cases hy' : side t y <;>
    simp_all [flipPoly, bits, Finset.subset_iff]

def smallSets (m k : ℕ) : Finset (Finset (Fin m)) :=
  Finset.univ.filter fun s => s.card ≤ k

theorem count_small (m k : ℕ) :
    (smallSets m k).card = ∑ i ∈ Finset.range (k + 1), m.choose i := by
  have h := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset (Finset (Fin m))) (Finset.range (k + 1)) Finset.card
  simpa [smallSets, Finset.univ_filter_card_eq, Nat.lt_succ_iff] using h.symm

def monFun {A : Type} (pt : A → Fin m → Bool) (s : Finset (Fin m)) (a : A) : K :=
  ∏ i ∈ s, bitval (pt a) i

noncomputable def generators {A : Type} (pt : A → Fin m → Bool) (k : ℕ) : Finset (A → K) := by
  classical
  exact (smallSets m k).image (monFun pt)

theorem generators_card {A : Type} (pt : A → Fin m → Bool) (k : ℕ) :
    (generators (K := K) pt k).card ≤ (smallSets m k).card := by
  classical
  exact Finset.card_image_le

theorem eval_mem {A : Type} (pt : A → Fin m → Bool) (k : ℕ)
    (Q : MvPolynomial (Fin m) K) (hd : Q.totalDegree ≤ k) :
    (fun a => eval (bitval (pt a)) Q) ∈ Submodule.span K (↑(generators (K := K) pt k) : Set (A → K)) := by
  classical
  have he : (fun a => eval (bitval (pt a)) Q) =
      ∑ s ∈ Q.support, Q.coeff s • (monFun pt s.support : A → K) := by
    funext a
    conv_lhs => rw [Q.as_sum]
    simp only [map_sum, eval_monomial, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro s _
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    have hn := Finsupp.mem_support_iff.mp hi
    unfold bitval
    cases hb : pt a i <;> simp [hb, hn]
  rw [he]
  apply Submodule.sum_mem
  intro s hs
  apply Submodule.smul_mem
  apply Submodule.subset_span
  apply Finset.mem_image_of_mem
  have h1 : s.support.card ≤ s.sum (fun _ e => e) := by
    change _ ≤ ∑ i ∈ s.support, s i
    simpa using Finset.sum_le_sum (s := s.support) (f := fun _ => 1) (g := fun i => s i)
      (fun i hi => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.trans ((le_totalDegree hs).trans hd)⟩

theorem triangular {A : Type} [Fintype A] (v : A → A → K) (w : A → ℕ)
    (diag : ∀ i, v i i = 1) (off : ∀ i j, i ≠ j → v i j ≠ 0 → w i < w j) :
    LinearIndependent K v := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro g h j
  induction j using (measure w).wf.induction with
  | h j ih =>
    have he := congrFun h j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at he
    rw [Finset.sum_eq_single j] at he
    · simpa [diag] using he
    · intro i _ hij
      by_cases hv : v i j = 0
      · simp [hv]
      · simp [ih i (off i j hij hv)]
    · simp


theorem agreement_bound (P : MvPolynomial (Fin m) K) (t D : ℕ) (hd : P.totalDegree ≤ D)
    (S : Finset (Fin m → Bool)) (agree : ∀ y ∈ S, eval (bitval y) P = if side t y then 0 else 1) :
    S.card ≤ ∑ i ∈ Finset.range (max (t - 1) (m - t) + D + 1), m.choose i := by
  classical
  let k := max (t - 1) (m - t) + D
  let G := generators (K := K) (fun a : S => a.val) k
  let V := Submodule.span K (↑G : Set (S → K))
  let f (x : S) (y : S) := eval (bitval y.val) (witness P t x.val)
  have hf (x y : S) : f x y =
      if side t x.val = side t y.val ∧ bits x.val (side t x.val) ⊆ bits y.val (side t y.val)
      then 1 else 0 := witness_eval P t _ _ (agree _ y.property)
  have hli : LinearIndependent K f := by
    apply triangular f (fun x => (bits x.val (side t x.val)).card)
    · intro x
      simp [hf]
    · intro x y hxy h
      rw [hf] at h
      split at h
      · rename_i hh
        apply Nat.lt_of_not_ge
        intro hle
        have he := Finset.eq_of_subset_of_card_le hh.2 hle
        rw [hh.1] at he
        exact hxy (Subtype.ext (bits_inj _ he))
      · contradiction
  have hm (x : S) : f x ∈ V :=
    eval_mem (fun y : S => y.val) k _ ((witness_degree P t x.val).trans (Nat.add_le_add_left hd _))
  let v (x : S) : V := ⟨f x, hm x⟩
  have hv : LinearIndependent K v := LinearIndependent.of_comp V.subtype hli
  calc
    S.card = Fintype.card S := (Fintype.card_coe S).symm
    _ ≤ Module.finrank K V := hv.fintype_card_le_finrank
    _ ≤ G.card := by simpa [V] using finrank_span_le_card (R := K) (↑G : Set (S → K))
    _ ≤ (smallSets m k).card := generators_card _ _
    _ = _ := count_small m k

end PEqualNP.Outside.L_meta_171483

theorem PEqualNP.Outside.L_meta_171483 : ∀ (p m t D : ℕ) (P : MvPolynomial (Fin m) (ZMod p)), p.Prime → P.totalDegree ≤ D →
  (Finset.univ.filter fun x : Fin m → Bool =>
    MvPolynomial.eval (fun i => if x i = true then (1 : ZMod p) else 0) P =
      (if t ≤ (List.ofFn x).count true then (1 : ZMod p) else 0)).card ≤
  ∑ i ∈ Finset.range (max (t - 1) (m - t) + D + 1), m.choose i := by
  classical
  intro p m t D P hp hd
  let _ : Fact p.Prime := ⟨hp⟩
  apply L_meta_171483.agreement_bound P t D hd
  intro y hy
  have h := (Finset.mem_filter.mp hy).2
  change MvPolynomial.eval (fun i => if y i = true then (1 : ZMod p) else 0) P = _
  rw [h, List.count_ofFn]
  change (if t ≤ (L_meta_171483.bits y true).card then (1 : ZMod p) else 0) = _
  by_cases hl : t ≤ (L_meta_171483.bits y true).card
  · simp [L_meta_171483.side, hl, Nat.not_lt.mpr hl]
  · simp [L_meta_171483.side, hl, Nat.lt_of_not_ge hl]
