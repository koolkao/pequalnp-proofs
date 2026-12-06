import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exponential
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_634

private theorem count_bound {n k : ℕ} (hk : k ≤ n) :
    (2 ^ n * 2 ^ n) * ((2 ^ n - 2 ^ (n-k)) ^ (2 ^ k * (2*n+1))) <
      (2 ^ n : ℕ) ^ (2 ^ k * (2*n+1)) := by
  let a := 2 ^ k
  let d := 2 ^ (n-k)
  let b := 2 ^ n - d
  have ha : 0 < a := by dsimp [a]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  have hprod : a*d = 2 ^ n := by simp [a, d, ← pow_add, Nat.add_sub_of_le hk]
  have hb : b+d = 2^n := by dsimp [b]; have := Nat.mul_le_mul_right d ha; omega
  have hstep : 2*b^a ≤ (2^n)^a := by
    have he := pow_add_mul_le_add_pow (Nat.zero_le b) (Nat.zero_le (2*b+d)) a
    rw [hb] at he
    have hpow : b^a = b^(a-1)*b := by rw [← pow_succ]; congr 1; omega
    have hmul : b^(a-1)*b ≤ b^(a-1)*(a*d) :=
      Nat.mul_le_mul_left _ (by omega)
    rw [← hpow] at hmul
    simpa only [Nat.cast_id] using (show 2*b^a ≤ (2^n)^a by
      nlinarith only [he, hmul])
  change (2^n * 2^n) * b^(a*(2*n+1)) < (2^n)^(a*(2*n+1))
  rw [pow_mul, pow_mul]
  by_cases hz : b^a = 0
  · simp [hz]
    positivity
  have h := Nat.pow_le_pow_left hstep (2*n+1)
  rw [mul_pow] at h
  apply lt_of_lt_of_le _ h
  apply Nat.mul_lt_mul_of_pos_right _ (pow_pos (Nat.pos_of_ne_zero hz) _)
  rw [← pow_add]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

private theorem masks (n k : ℕ) (hk : k ≤ n) :
    ∃ f : Fin (2^k*(2*n+1)) → Finset (Fin n),
      ∀ C D : Finset (Fin n), C.card = k → D ⊆ C → ∃ j, C ∩ f j = D := by
  classical
  let T := 2^k*(2*n+1)
  let pairs := (Finset.univ : Finset (Finset (Fin n) × Finset (Fin n))).filter
    (fun p => p.1.card = k ∧ p.2 ⊆ p.1)
  let bad (p : Finset (Fin n) × Finset (Fin n)) :=
    (Finset.univ.filter (fun S : Finset (Fin n) => p.1 ∩ S = p.2))ᶜ
  have hbad (p) (hp : p ∈ pairs) : (bad p).card ≤ 2^n - 2^(n-k) := by
    obtain ⟨hc, hsub⟩ := (Finset.mem_filter.mp hp).2
    let good := Finset.univ.filter (fun S : Finset (Fin n) => p.1 ∩ S = p.2)
    have hgood : p.1ᶜ.powerset.card ≤ good.card := by
      apply Finset.card_le_card_of_injOn (fun S => S ∪ p.2)
      · intro S hS
        have hS' := Finset.mem_powerset.mp hS
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        ext i
        simp only [Finset.mem_inter, Finset.mem_union]
        have h1 := @hS' i
        simp only [Finset.mem_compl] at h1
        exact ⟨fun ⟨hi, hh⟩ => hh.elim (fun h => False.elim (h1 h hi)) id,
          fun hi => ⟨hsub hi, Or.inr hi⟩⟩
      · intro S hS R hR he
        have hS' := Finset.mem_powerset.mp hS
        have hR' := Finset.mem_powerset.mp hR
        ext i
        have hi := Finset.ext_iff.mp he i
        simp only [Finset.mem_union] at hi
        have hs := @hS' i
        have hr := @hR' i
        simp only [Finset.mem_compl] at hs hr
        by_cases h : i ∈ p.2
        · exact ⟨fun h' => False.elim (hs h' (hsub h)), fun h' => False.elim (hr h' (hsub h))⟩
        · simpa [h] using hi
    simp only [Finset.card_powerset, Finset.card_compl, Fintype.card_fin, hc] at hgood
    change goodᶜ.card ≤ _
    rw [Finset.card_compl, Fintype.card_finset, Fintype.card_fin]
    omega
  let missed (p : Finset (Fin n) × Finset (Fin n)) :=
    Fintype.piFinset (fun _ : Fin T => bad p)
  have hcard := Finset.card_biUnion_le_card_mul pairs missed ((2^n-2^(n-k))^T)
    (fun p hp => by
      dsimp only [missed]
      rw [Fintype.card_piFinset_const]
      exact Nat.pow_le_pow_left (hbad p hp) _)
  have hpc : pairs.card ≤ 2^n * 2^n := by simpa using pairs.card_le_univ
  have hlt : (pairs.biUnion missed).card < Fintype.card (Fin T → Finset (Fin n)) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_finset]
    exact lt_of_le_of_lt (hcard.trans (Nat.mul_le_mul_right _ hpc)) (count_bound hk)
  have hne := (Finset.card_lt_iff_ne_univ _).mp hlt
  have hex : ∃ f, f ∉ pairs.biUnion missed := by
    by_contra! h
    exact hne (Finset.eq_univ_of_forall h)
  obtain ⟨f, hf⟩ := hex
  refine ⟨f, fun C D hc hsub => ?_⟩
  by_contra! h
  apply hf
  apply Finset.mem_biUnion.mpr
  refine ⟨(C,D), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, hsub⟩, ?_⟩
  exact Fintype.mem_piFinset.mpr (fun j => by simpa [bad] using h j)

private theorem size_bound (n k : ℕ) (hn : 2 ≤ n) (hk : 1 ≤ k) :
    n + (2^k*(2*n+1))*(k*n) ≤ 2 ^ (Nat.clog 2 (Nat.floor
      (Real.exp (k : ℝ) * (k : ℝ) * Real.log (n : ℝ)) + 1) +
      1 + k + 2 * Nat.clog 2 n + Nat.clog 2 (Nat.clog 2 n) + Nat.clog 2 k) := by
  let t := Nat.floor (Real.exp (k : ℝ) * (k : ℝ) * Real.log (n : ℝ)) + 1
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have he : 2 ≤ Real.exp (k : ℝ) := by linarith [Real.add_one_le_exp (k : ℝ)]
  have hlog : (1/2 : ℝ) ≤ Real.log (n : ℝ) := by
    apply le_trans _ (Real.log_le_log (by norm_num : (0:ℝ) < 2) hnr)
    convert Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2) using 1
    norm_num
  have ht : 2 ≤ t := by
    have h1 : 2 * (1 : ℝ) * (1/2) ≤ Real.exp (k : ℝ) * k * Real.log (n : ℝ) := by gcongr
    norm_num at h1
    have := (Nat.one_le_floor_iff _).mpr h1
    dsimp only [t]
    omega
  have ht' := ht.trans (Nat.le_pow_clog (by decide : 1 < 2) t)
  have hn' := Nat.le_pow_clog (by decide : 1 < 2) n
  have hk' := Nat.le_pow_clog (by decide : 1 < 2) k
  have hm : 1 ≤ 2 ^ Nat.clog 2 (Nat.clog 2 n) := Nat.one_le_two_pow
  change _ ≤ 2 ^ (Nat.clog 2 t + 1 + k + 2 * Nat.clog 2 n + _ + _)
  calc
    _ ≤ 2*2*2^k*(n*n)*1*k := by
      have hkn : n ≤ k*n := by simpa using Nat.mul_le_mul_right n hk
      have hpower : 1 ≤ 2^k := Nat.one_le_two_pow
      have hpn : k*n ≤ 2^k*(k*n) := by simpa using Nat.mul_le_mul_right (k*n) hpower
      have hn1 : 1 ≤ n := by omega
      have hmore := Nat.mul_le_mul_right (2^k*(k*n)) hn1
      nlinarith only [hkn, hpn, hmore]
    _ ≤ (2 ^ Nat.clog 2 t)*2*2^k*((2^Nat.clog 2 n)*(2^Nat.clog 2 n))*
        (2^Nat.clog 2 (Nat.clog 2 n))*(2^Nat.clog 2 k) := by gcongr
    _ = _ := by simp only [two_mul, pow_add, pow_one]

private theorem diff_ne_one {n : ℕ} (D W : Finset (Fin n)) (hc : D.card = W.card)
    (hs : D.sum Fin.val = W.sum Fin.val) : (D \ W).card ≠ 1 := by
  intro h
  have h' := (Finset.card_sdiff_comm hc).symm.trans h
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h'
  have hD := Finset.sum_sdiff (f := Fin.val) (Finset.inter_subset_left (s₁ := D) (s₂ := W))
  have hW := Finset.sum_sdiff (f := Fin.val) (Finset.inter_subset_right (s₁ := D) (s₂ := W))
  rw [Finset.sdiff_inter_self_left, hi, Finset.sum_singleton] at hD
  rw [Finset.sdiff_inter_self_right, hj, Finset.sum_singleton] at hW
  have hij : i = j := Fin.ext (Nat.add_right_cancel (hD.trans (hs.trans hW.symm)))
  subst j
  have ha : i ∈ D \ W := by simp [hi]
  have hb : i ∈ W \ D := by simp [hj]
  exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_sdiff.mp hb).1

end PEqualNP.Outside.L_clb_634

theorem PEqualNP.Outside.L_clb_634 : ∀ (n l g : ℕ), 1 ≤ l → l < n →
  ∃ (L : ℕ) (A B : Fin L → Finset (Finset (Fin n))) (i : Fin L → Fin n),
    L ≤ 2 ^ (Nat.clog 2 (Nat.floor (Real.exp ((n - l : ℕ) : ℝ) * ((n - l : ℕ) : ℝ) * Real.log (n : ℝ)) + 1) +
      1 + (n - l) + 2 * Nat.clog 2 n + Nat.clog 2 (Nat.clog 2 n) + Nat.clog 2 (n - l)) ∧
    (∀ x y : Finset (Fin n), x.card = l → y.card = l + g → ∃ k : Fin L, x ∈ A k ∧ y ∈ B k) ∧
    (∀ k : Fin L, ∀ x ∈ A k, ∀ y ∈ B k, x.card = l → y.card = l + g → (x \ y).card = 1 →
      i k ∈ x ∧ i k ∉ y) := by
  classical
  intro n l g hl hln
  let k := n-l
  let T := 2^k*(2*n+1)
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hn : 2 ≤ n := by omega
  obtain ⟨f, hf⟩ := PEqualNP.Outside.L_clb_634.masks n k (Nat.sub_le _ _)
  let I := Fin n ⊕ (Fin T × Fin (k*n))
  let A : I → Finset (Finset (Fin n)) := Sum.elim
    (fun i => Finset.univ.filter (fun x => i ∈ x))
    (fun p => Finset.univ.filter (fun x =>
      (xᶜ ∩ f p.1).card = n-(l+g) ∧ (xᶜ ∩ f p.1).sum Fin.val = p.2.val))
  let B : I → Finset (Finset (Fin n)) := Sum.elim
    (fun i => Finset.univ.filter (fun y => i ∉ y))
    (fun p => Finset.univ.filter (fun y =>
      yᶜ ⊆ f p.1 ∧ yᶜ.sum Fin.val = p.2.val))
  let label : I → Fin n := Sum.elim id (fun _ => ⟨0, by omega⟩)
  let e := Fintype.equivFin I
  refine ⟨Fintype.card I, A ∘ e.symm, B ∘ e.symm, label ∘ e.symm, ?_, ?_, ?_⟩
  · simpa [I, T, k, Fintype.card_sum, Fintype.card_prod] using
      PEqualNP.Outside.L_clb_634.size_bound n k hn hk
  · intro x y hx hy
    by_cases hxy : x ⊆ y
    · have hxc : xᶜ.card = k := by simp [Finset.card_compl, hx, k]
      have hsub := Finset.compl_subset_compl.mpr hxy
      obtain ⟨j, hj⟩ := hf xᶜ yᶜ hxc hsub
      have hsum := yᶜ.sum_le_card_nsmul Fin.val (n-1) (fun i _ => by have := i.isLt; omega)
      have hlt : yᶜ.sum Fin.val < k*n := by
        apply lt_of_le_of_lt hsum
        change yᶜ.card * (n-1) < _
        apply lt_of_le_of_lt (Nat.mul_le_mul_right _ ((Finset.card_le_card hsub).trans_eq hxc))
        exact Nat.mul_lt_mul_of_pos_left (by omega) hk
      let p : Fin T × Fin (k*n) := ⟨j, ⟨_, hlt⟩⟩
      refine ⟨e (Sum.inr p), ?_⟩
      have hsub' : yᶜ ⊆ f j := hj ▸ Finset.inter_subset_right
      simp [Function.comp_apply, A, B, p, hj, Finset.card_compl, hy, hsub']
    · obtain ⟨i, hi, hi'⟩ := Finset.not_subset.mp hxy
      exact ⟨e (Sum.inl i), by simp [Function.comp_apply, A, B, hi, hi']⟩
  · intro j x hx y hy _ hcy hone
    cases h : e.symm j with
    | inl i =>
      simpa [Function.comp_apply, h, A, B, label] using And.intro hx hy
    | inr p =>
      have ha : (xᶜ ∩ f p.1).card = n-(l+g) ∧ (xᶜ ∩ f p.1).sum Fin.val = p.2.val := by
        simpa [Function.comp_apply, h, A] using hx
      have hb : yᶜ ⊆ f p.1 ∧ yᶜ.sum Fin.val = p.2.val := by
        simpa [Function.comp_apply, h, B] using hy
      have heq : yᶜ \ (xᶜ ∩ f p.1) = x \ y := by
        ext i
        have hh := @hb.1 i
        simp only [Finset.mem_sdiff, Finset.mem_compl, Finset.mem_inter] at hh ⊢
        tauto
      exfalso
      apply PEqualNP.Outside.L_clb_634.diff_ne_one yᶜ (xᶜ ∩ f p.1) _ (hb.2.trans ha.2.symm)
      · rwa [heq]
      · simp [Finset.card_compl, hcy, ha.1]
