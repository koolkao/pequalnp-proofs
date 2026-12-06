import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination
import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
import Mathlib.Algebra.Group.Action.Pointwise.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25601

open Finset

private theorem halfSelector {α : Type*} [DecidableEq α] (s : Finset α)
    (f : Finset (Finset α)) (hs : ∀ x ∈ f, x ⊆ s)
    (he : ∀ x ∈ f, x.card % 2 = 0)
    (hc : ∀ x ∈ f, ∀ y ∈ f, x ∩ y ∈ f) :
    ∃ d ⊆ s, d.card ≤ s.card / 2 ∧
      (∀ x ∈ f, 2 * (x ∩ d).card = x.card) ∧
      ∀ x ∈ f, ∀ y ∈ f, x ∩ d = y ∩ d → x = y := by
  classical
  by_cases split : ∃ t ∈ f, t.Nonempty ∧ t ≠ s
  · obtain ⟨t, ht, htne, hts⟩ := split
    let u := s \ t
    have htsub := hs t ht
    have hudis : Disjoint t u := disjoint_sdiff
    have hu : t ∪ u = s := union_sdiff_of_subset htsub
    have hsum : t.card + u.card = s.card := by rw [← card_union_of_disjoint hudis, hu]
    have htlt : t.card < s.card := card_lt_card (ssubset_of_subset_of_ne htsub hts)
    have hult : u.card < s.card := by have := htne.card_pos; omega
    let g (a : Finset α) := f.image (fun x => x ∩ a)
    have sub (a) : ∀ x ∈ g a, x ⊆ a := by simp [g]
    have closed (a) : ∀ x ∈ g a, ∀ y ∈ g a, x ∩ y ∈ g a := by
      intro x hx y hy
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨v ∩ w, hc v hv w hw, by ext; simp⟩
    have part (x : Finset α) (hx : x ⊆ s) : (x ∩ t) ∪ (x ∩ u) = x := by
      rw [← inter_union_distrib_left, hu, inter_eq_left.mpr hx]
    have parts (x : Finset α) (hx : x ⊆ s) : (x ∩ t).card + (x ∩ u).card = x.card := by
      rw [← card_union_of_disjoint (hudis.mono inter_subset_right inter_subset_right), part x hx]
    have ev₁ : ∀ x ∈ g t, x.card % 2 = 0 := by
      intro x hx
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
      exact he _ (hc _ hv _ ht)
    have ev₂ : ∀ x ∈ g u, x.card % 2 = 0 := by
      intro x hx
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
      have := parts v (hs _ hv)
      have := he v hv
      have := he _ (hc v hv t ht)
      omega
    obtain ⟨a, ha, hca, hea, hia⟩ := halfSelector t (g t) (sub t) ev₁ (closed t)
    obtain ⟨b, hb, hcb, heb, hib⟩ := halfSelector u (g u) (sub u) ev₂ (closed u)
    have hds := hudis.mono ha hb
    have sel (x v z : Finset α) (hz : z ⊆ v) : (x ∩ v) ∩ z = x ∩ z := by
      rw [inter_assoc, inter_eq_right.mpr hz]
    have pick (x : Finset α) (hx : x ∈ f) (v : Finset α) : x ∩ v ∈ g v :=
      mem_image_of_mem _ hx
    refine ⟨a ∪ b, union_subset (ha.trans htsub) (hb.trans sdiff_subset), ?_, ?_, ?_⟩
    · rw [card_union_of_disjoint hds]; omega
    · intro x hx
      have h₁ := hea _ (pick x hx t)
      have h₂ := heb _ (pick x hx u)
      rw [sel _ _ _ ha] at h₁
      rw [sel _ _ _ hb] at h₂
      rw [inter_union_distrib_left, card_union_of_disjoint (hds.mono inter_subset_right inter_subset_right)]
      have := parts x (hs _ hx)
      omega
    · intro x hx y hy hxy
      have eqSel (z : Finset α) (hz : z ⊆ a ∪ b) : x ∩ z = y ∩ z := by
        simpa only [sel _ _ _ hz] using congrArg (· ∩ z) hxy
      have et := hia _ (pick x hx t) _ (pick y hy t) (by
        simpa only [sel _ _ _ ha] using eqSel a subset_union_left)
      have eu := hib _ (pick x hx u) _ (pick y hy u) (by
        simpa only [sel _ _ _ hb] using eqSel b subset_union_right)
      rw [← part x (hs _ hx), et, eu, part y (hs _ hy)]
  · obtain ⟨d, hd, hcd⟩ := exists_subset_card_eq (s := s) (Nat.div_le_self s.card 2)
    have cases' (x) (hx : x ∈ f) : x = ∅ ∨ x = s := by
      by_contra! h
      exact split ⟨x, hx, h.1, h.2⟩
    have eqc (hx : s ∈ f) : 2 * d.card = s.card := by have := he s hx; omega
    refine ⟨d, hd, hcd.le, ?_, ?_⟩
    · intro x hx
      rcases cases' x hx with rfl | rfl
      · simp
      · simpa [inter_eq_right.mpr hd] using eqc hx
    · intro x hx y hy hh
      rcases cases' x hx with rfl | rfl <;> rcases cases' y hy with rfl | rfl <;> try rfl
      all_goals
        simp only [empty_inter, inter_eq_right.mpr hd] at hh
        have h := eqc (by assumption)
        have hd0 : d.card = 0 := by rw [show d = ∅ by first | exact hh | exact hh.symm]; rfl
        first | exact (card_eq_zero.mp (by omega)).symm | exact card_eq_zero.mp (by omega)
termination_by s.card

private theorem sliceBound {α : Type*} [DecidableEq α] {s : Finset α}
    (f : Finset (Finset α)) (hs : ∀ x ∈ f, x ⊆ s)
    (he : ∀ x ∈ f, x.card % 2 = 0)
    (hc : ∀ x ∈ f, ∀ y ∈ f, x ∩ y ∈ f) (k : ℕ) :
    (f.filter (fun x => x.card = 2*k)).card ≤ (s.card/2).choose k := by
  obtain ⟨d, _, hcd, hbal, hinj⟩ := halfSelector s f hs he hc
  calc
    _ ≤ (d.powersetCard k).card := by
      apply card_le_card_of_injOn (fun x => x ∩ d)
      · intro x hx
        obtain ⟨hx, hh⟩ := mem_filter.mp hx
        have := hbal x hx
        exact mem_powersetCard.mpr ⟨inter_subset_right, by change (x ∩ d).card = k; omega⟩
      · intro x hx y hy h
        exact hinj x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 h
    _ ≤ _ := by rw [card_powersetCard]; exact Nat.choose_le_choose k hcd

private def flip {α : Type*} [DecidableEq α] (p x : Finset α) := (x \ p) ∪ (p \ x)

private theorem flip_twice {α : Type*} [DecidableEq α] (p x : Finset α) :
    flip p (flip p x) = x := by ext; simp [flip]; tauto

private theorem flip_par {α : Type*} [DecidableEq α] (p x : Finset α) :
    (flip p x).card % 2 = (p.card + x.card) % 2 := by
  have h : Disjoint (x \ p) (p \ x) := disjoint_left.mpr (by simp +contextual)
  rw [flip, card_union_of_disjoint h]
  have h₁ := card_sdiff_add_card_inter x p
  have h₂ := card_sdiff_add_card_inter p x
  rw [inter_comm] at h₂
  omega

private def small (n : ℕ) := n - (1 - n % 2)
private def mid (n : ℕ) := (n/2+1)/2
private def level (n : ℕ) := if n % 2 = 1 then mid n else n/2 - mid n

private theorem small_odd {n : ℕ} (hn : 0 < n) : small n % 2 = 1 := by unfold small; omega

private theorem ratio_small {n : ℕ} (hn : 0 < n) :
    (small n).choose (2*level n) * (n/2).choose (mid n) =
    n.choose (2*mid n) * (small n/2).choose (level n) := by
  by_cases h : n % 2 = 1
  · simp [small, level, h]
  · let m := n/2
    let j := mid n
    let k := m-j
    have hn' : n = 2*m := by dsimp [m]; omega
    have hm : 0 < m := by omega
    have hj : j ≤ m := by dsimp [j, mid, m]; omega
    have hjp : 0 < j := by dsimp [j, mid, m]; omega
    have hsn : small n = n-1 := by unfold small; omega
    have hl : level n = k := by simp [level, h, k, m, j]
    rw [hsn, hl]
    change (n-1).choose (2*k) * m.choose j = n.choose (2*j) * ((n-1)/2).choose k
    have h₁ := Nat.choose_mul_succ_eq (n-1) (2*k)
    have h₂ := Nat.choose_mul_succ_eq (m-1) k
    rw [show n-1+1=n by omega, show n-2*k=2*j by omega,
        show n.choose (2*k) = n.choose (2*j) by
          rw [← Nat.choose_symm (show 2*j ≤ n by omega)]; congr 1; omega] at h₁
    rw [show m-1+1=m by omega, show m-k=j by omega,
        show m.choose k = m.choose j by exact Nat.choose_symm hj] at h₂
    rw [show (n-1)/2 = m-1 by omega]
    apply Nat.eq_of_mul_eq_mul_right hm
    calc
      _ = ((n-1).choose (2*k)*m) * m.choose j := by ring
      _ = (n.choose (2*j)*j) * m.choose j := by
        congr 1
        rw [hn'] at h₁ ⊢
        nlinarith only [h₁]
      _ = _ := by rw [mul_assoc, ← Nat.mul_comm (m.choose j) j, ← h₂]; ring

private def lo {α : Type*} [DecidableEq α] (p x y : Finset α) :=
  ((x ∩ y) \ p) ∪ ((x ∪ y) ∩ p)
private def hi {α : Type*} [DecidableEq α] (p x y : Finset α) :=
  ((x ∪ y) \ p) ∪ ((x ∩ y) ∩ p)

private def encode {α : Type*} [DecidableEq α] (s p : Finset α) (z : Bool) (x : Finset α) :=
  flip p (if decide (p.card % 2 = 1) = z then x else s \ x)

private theorem encode_legal {α : Type*} [DecidableEq α] {s : Finset α} (ho : s.card % 2 = 1)
    (p : Finset α) (z : Bool) {x : Finset α} (hx : x ⊆ s) :
    (decide ((encode s p z x).card % 2 = 1) = z) ↔ x.card % 2 = 0 := by
  have hle := card_le_card hx
  cases z <;> by_cases h : p.card % 2 = 1 <;>
    simp [encode, h, flip_par, card_sdiff_of_subset hx] <;> omega

private theorem encode_inter {α : Type*} [DecidableEq α] (s p : Finset α) (z : Bool)
    (x y : Finset α) :
    encode s p z (x ∩ y) =
      (if decide (p.card % 2 = 1) = z then lo else hi) p (encode s p z x) (encode s p z y) := by
  unfold encode
  split <;> ext a <;> by_cases hp : a ∈ p <;> by_cases hs : a ∈ s <;> simp [lo, hi, flip, hp, hs]
  all_goals tauto

private theorem blockSlice {n : ℕ} {s : Finset (Fin n)} (ho : s.card % 2 = 1)
    (p : Finset (Fin n)) (z : Bool) (f : Finset (Finset (Fin n)))
    (he : ∀ x ∈ f, decide (x.card % 2 = 1) = z)
    (hc : ∀ x ∈ f, ∀ y ∈ f, lo p x y ∈ f ∧ hi p x y ∈ f) (k : ℕ) :
    ((s.powersetCard (2*k)).filter (fun x => encode s p z x ∈ f)).card ≤
    (s.card/2).choose k := by
  classical
  let g := s.powerset.filter (fun x => encode s p z x ∈ f)
  have hg (x) : x ∈ g ↔ x ⊆ s ∧ encode s p z x ∈ f := by simp [g]
  have hh := sliceBound g (fun x hx => ((hg x).mp hx).1) (fun x hx =>
    (encode_legal ho p z ((hg x).mp hx).1).mp (he _ ((hg x).mp hx).2)) (by
      intro x hx y hy
      have h := hc _ ((hg x).mp hx).2 _ ((hg y).mp hy).2
      apply (hg _).mpr
      refine ⟨inter_subset_left.trans ((hg x).mp hx).1, ?_⟩
      rw [encode_inter]; split <;> tauto) k
  convert hh using 2
  ext x
  simp [g, and_assoc, and_comm, and_left_comm]

private theorem count_cover {α : Type*} [DecidableEq α] (s : Finset α) {r l : ℕ}
    (f : Fin r → Finset α) (hl : ∀ x ∈ s, l ≤ (univ.filter (fun j => x ∈ f j)).card)
    {c : ℕ} (hc : ∀ j, (s.filter (fun x => x ∈ f j)).card ≤ c) :
    l*s.card ≤ r*c := by
  classical
  calc
    _ = ∑ _x ∈ s, l := by simp [mul_comm]
    _ ≤ ∑ x ∈ s, (univ.filter fun j => x ∈ f j).card := sum_le_sum hl
    _ = ∑ j, (s.filter fun x => x ∈ f j).card := by simp_rw [card_filter]; rw [sum_comm]
    _ ≤ ∑ _j : Fin r, c := sum_le_sum (fun j _ => hc j)
    _ = _ := by simp

private theorem lower {b r l : ℕ} (w : Fin b → ℕ) (z : Fin b → Bool) (hw : ∀ i, 0 < w i)
    (p : ∀ i, Finset (Fin (w i))) (f : Fin r → Finset (∀ i, Finset (Fin (w i))))
    (he : ∀ j, ∀ x ∈ f j, ∀ i, decide ((x i).card % 2 = 1) = z i)
    (hc : ∀ j, ∀ x ∈ f j, ∀ y ∈ f j,
      (fun i => lo (p i) (x i) (y i)) ∈ f j ∧ (fun i => hi (p i) (x i) (y i)) ∈ f j)
    (hl : ∀ x : ∀ i, Finset (Fin (w i)), (∀ i, decide ((x i).card % 2 = 1) = z i) →
      l ≤ (univ.filter fun j => x ∈ f j).card) :
    l * ∏ i, (w i).choose (2 * mid (w i)) ≤ r * ∏ i, (w i/2).choose (mid (w i)) := by
  classical
  have hex (i : Fin b) : ∃ s : Finset (Fin (w i)), s.card = small (w i) := by
    have h : small (w i) ≤ (univ : Finset (Fin (w i))).card := by simp [small]
    obtain ⟨s, _, hs⟩ := exists_subset_card_eq h
    exact ⟨s, hs⟩
  choose s hs using hex
  let k (i : Fin b) := level (w i)
  let box := Fintype.piFinset fun i => (s i).powersetCard (2*k i)
  let E (x : ∀ i, Finset (Fin (w i))) := fun i => encode (s i) (p i) (z i) (x i)
  let g (j : Fin r) := box.filter (fun x => E x ∈ f j)
  have oddS (i) : (s i).card % 2 = 1 := hs i ▸ small_odd (hw i)
  have hh := count_cover box g (l := l) (by
    intro x hx
    have hm := Fintype.mem_piFinset.mp hx
    have hleg (i) : decide (((E x) i).card % 2 = 1) = z i := by
      have ha := mem_powersetCard.mp (hm i)
      apply (encode_legal (oddS i) _ _ ha.1).mpr
      rw [ha.2]; omega
    simpa [g, hx] using hl (E x) hleg) (c := ∏ i, ((s i).card/2).choose (k i)) (by
      intro j
      let q (i : Fin b) := (f j).image fun x => x i
      let t (i : Fin b) := ((s i).powersetCard (2*k i)).filter
        (fun x => encode (s i) (p i) (z i) x ∈ q i)
      have hsub : (box.filter (fun x => x ∈ g j)) ⊆ Fintype.piFinset t := by
        intro x hx
        obtain ⟨hb, hg⟩ := mem_filter.mp hx
        have hmem := (mem_filter.mp hg).2
        exact Fintype.mem_piFinset.mpr fun i => mem_filter.mpr
          ⟨Fintype.mem_piFinset.mp hb i, mem_image_of_mem (fun x => x i) hmem⟩
      refine (card_le_card hsub).trans ?_
      rw [Fintype.card_piFinset]
      apply prod_le_prod
      intro i _
      apply blockSlice (oddS i)
      · intro x hx
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
        exact he j a ha i
      · intro x hx y hy
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
        obtain ⟨d, hd, rfl⟩ := mem_image.mp hy
        have hb := hc j a ha d hd
        exact ⟨mem_image_of_mem (fun x => x i) hb.1, mem_image_of_mem (fun x => x i) hb.2⟩)
  simp only [box, Fintype.card_piFinset, card_powersetCard, hs, k] at hh
  let D := ∏ i, (small (w i)/2).choose (level (w i))
  have hD : 0 < D := by
    apply prod_pos
    intro i _
    apply Nat.choose_pos
    have := hw i
    dsimp [level, small, mid]; split <;> omega
  have hr := prod_congr (s₁ := (univ : Finset (Fin b))) rfl (fun i _ => ratio_small (hw i))
  simp only [prod_mul_distrib] at hr
  refine Nat.le_of_mul_le_mul_right ?_ hD
  dsimp [D]
  rw [mul_assoc, ← hr, ← mul_assoc]
  exact Nat.mul_le_mul_right _ hh |>.trans_eq (by ring)

open scoped Pointwise

private def score (n k : ℕ) : ℚ := (n.choose (2*k) : ℚ) / (n/2).choose k

private theorem choose_next (n k : ℕ) (h : k ≤ n) :
    (n.choose (k+1) : ℚ) = n.choose k * ((n:ℚ)-k) / (k+1) := by
  apply (eq_div_iff (by positivity)).mpr
  have hh := Nat.choose_succ_right_eq n k
  simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub h] using
    congrArg (Nat.cast : ℕ → ℚ) hh

private theorem score_step (n k : ℕ) (hk : k < n/2) :
    score n (k+1) = score n k * ((2*(n/2 : ℕ) : ℕ) + 2*(n % 2 : ℕ) - 2*(k:ℚ) - 1) / (2*k+1) := by
  let m := n/2
  have hm : 0 < (m.choose k : ℚ) := by exact_mod_cast Nat.choose_pos hk.le
  have hd : (m : ℚ) - k ≠ 0 := by exact sub_ne_zero.mpr (ne_of_gt (by exact_mod_cast hk))
  unfold score
  rw [show 2*(k+1) = (2*k+1)+1 by omega, choose_next n (2*k+1) (by omega),
      choose_next n (2*k) (by omega), choose_next (n/2) k hk.le]
  change _ = _ * (((2*m : ℕ) : ℚ) + 2*(n % 2 : ℕ) - 2*(k:ℚ) - 1) / _
  push_cast
  change _ / ((m.choose k : ℚ) * ((m:ℚ)-k) / (k+1)) = _
  have hne : (k:ℚ) + 1 ≠ 0 := by positivity
  have h2 : 2*(k:ℚ)+1 ≠ 0 := by positivity
  have h3 : 2*(k:ℚ)+1+1 ≠ 0 := by positivity
  have hn : (n:ℚ) = 2*(m:ℚ)+(n % 2 : ℕ) := by exact_mod_cast (show n=2*m+n % 2 by dsimp [m]; omega)
  rw [show n/2 = m by rfl]
  field_simp [hm.ne', hd, hne, h2, h3]
  rw [hn]
  rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with h | h <;> rw [h] <;> push_cast <;> ring

private theorem score_max (n k : ℕ) (hk : k ≤ n/2) : score n k ≤ score n (mid n) := by
  have inc (i : ℕ) (hi : i < mid n) : score n i ≤ score n (i+1) := by
    have h : i < n/2 := by unfold mid at hi; omega
    rw [score_step n i h, le_div_iff₀ (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by unfold score; positivity)
    push_cast
    have : 2*i+1+2*i+1 ≤ 2*(n/2)+2*(n % 2) := by unfold mid at hi; omega
    linarith only [show (2*(i:ℚ)+1+2*i+1) ≤ 2*(n/2 : ℕ) + 2*(n % 2 : ℕ) by exact_mod_cast this]
  have dec (i : ℕ) (hi : mid n ≤ i) (hj : i < n/2) : score n (i+1) ≤ score n i := by
    rw [score_step n i hj, div_le_iff₀ (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by unfold score; positivity)
    push_cast
    have : 2*(n/2)+2*(n % 2) ≤ 2*i+1+2*i+1 := by unfold mid at hi; omega
    linarith only [show 2*(n/2 : ℕ) + 2*((n % 2 : ℕ):ℚ) ≤ 2*(i:ℚ)+1+2*i+1 by exact_mod_cast this]
  by_cases hh : k ≤ mid n
  · exact Nat.le_induction (motive := fun j _ => j ≤ mid n → score n k ≤ score n j)
      (fun _ => le_rfl) (fun j _ ih hj => (ih (by omega)).trans (inc j (by omega))) _ hh le_rfl
  · exact Nat.le_induction (motive := fun j _ => j ≤ n/2 → score n j ≤ score n (mid n))
      (fun _ => le_rfl) (fun j hh ih hj => (dec j hh (by omega)).trans (ih (by omega))) _ (show mid n ≤ k by omega) hk

private def pairEmb (n : ℕ) : Fin (n/2) × Fin 2 ↪ Fin n where
  toFun v := ⟨2*v.1.val + v.2.val, by have := v.1.isLt; have := v.2.isLt; omega⟩
  inj' := by
    intro a b h
    have eq := congrArg Fin.val h
    change 2*a.1.val+a.2.val = 2*b.1.val+b.2.val at eq
    have := a.2.isLt
    have := b.2.isLt
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

private def pairs {n : ℕ} (x : Finset (Fin (n/2))) :=
  (x ×ˢ (univ : Finset (Fin 2))).map (pairEmb n)

private theorem pairs_card {n : ℕ} (x : Finset (Fin (n/2))) : (pairs x).card = 2*x.card := by
  simp [pairs, mul_comm]

private theorem pairs_inj (n : ℕ) : Function.Injective (pairs (n := n)) := by
  intro x y h
  have hh := Finset.map_injective (pairEmb n) h
  ext i
  simpa using (Finset.ext_iff.mp hh (i, (0 : Fin 2)))

private def base (n : ℕ) : Finset (Finset (Fin n)) := univ.image (pairs (n := n))

private theorem base_even {n : ℕ} {x : Finset (Fin n)} (hx : x ∈ base n) : x.card % 2 = 0 := by
  obtain ⟨t, _, rfl⟩ := mem_image.mp hx
  rw [pairs_card]; omega

private theorem base_closed {n : ℕ} {x y : Finset (Fin n)} (hx : x ∈ base n) (hy : y ∈ base n) :
    x ∩ y ∈ base n ∧ x ∪ y ∈ base n := by
  obtain ⟨a, _, rfl⟩ := mem_image.mp hx
  obtain ⟨b, _, rfl⟩ := mem_image.mp hy
  constructor
  · exact mem_image.mpr ⟨a ∩ b, mem_univ _, by simp [pairs, inter_product, map_inter]⟩
  · exact mem_image.mpr ⟨a ∪ b, mem_univ _, by simp [pairs, union_product, map_union]⟩

private theorem base_slice (n k : ℕ) :
    (((univ : Finset (Fin n)).powersetCard (2*k)).filter fun x => x ∈ base n).card =
    (n/2).choose k := by
  have hh : ((univ : Finset (Fin n)).powersetCard (2*k)).filter (fun x => x ∈ base n) =
      ((univ : Finset (Fin (n/2))).powersetCard k).image pairs := by
    ext x
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, base, mem_image, mem_univ]
    constructor
    · rintro ⟨h, a, rfl⟩
      exact ⟨a, by rw [pairs_card] at h; omega, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨by rw [pairs_card, ha], a, rfl⟩
  rw [hh, card_image_of_injective _ (pairs_inj n), card_powersetCard]
  simp

private noncomputable def degree {n : ℕ} (x : Finset (Fin n)) : ℕ := by
  classical
  exact (univ.filter fun g : Equiv.Perm (Fin n) => g • x ∈ base n).card

private theorem degree_eq {n : ℕ} (x y : Finset (Fin n)) (h : x.card = y.card) :
    degree x = degree y := by
  classical
  let _ := Set.powersetCard.isPretransitive (α := Fin n) (n := x.card)
  obtain ⟨a, ha⟩ := MulAction.exists_smul_eq (Equiv.Perm (Fin n))
    (⟨y, h.symm⟩ : Set.powersetCard (Fin n) x.card) (⟨x, rfl⟩ : Set.powersetCard (Fin n) x.card)
  have he : a • y = x := congrArg Subtype.val ha
  apply card_equiv (Equiv.mulRight a)
  intro i
  simp [mul_smul, he]

private theorem degree_mass {n k : ℕ} (x : Finset (Fin n)) (hx : x.card = 2*k) :
    degree x * n.choose (2*k) = Fintype.card (Equiv.Perm (Fin n)) * (n/2).choose k := by
  classical
  let s := (univ : Finset (Fin n)).powersetCard (2*k)
  have hh (g : Equiv.Perm (Fin n)) :
      (s.filter fun y => g • y ∈ base n).card = (n/2).choose k := by
    rw [← base_slice]
    apply card_equiv (MulAction.toPerm g)
    intro y
    simp [s]
  calc
    _ = ∑ _y ∈ s, degree x := by simp [s, card_powersetCard, mul_comm]
    _ = ∑ y ∈ s, degree y := sum_congr rfl fun y hy =>
      degree_eq x y (hx.trans (mem_powersetCard.mp hy).2.symm)
    _ = ∑ g : Equiv.Perm (Fin n), (s.filter fun y => g • y ∈ base n).card := by
      simp only [degree, card_filter]; rw [sum_comm]
    _ = _ := by simp [hh]

private theorem best_degree (n : ℕ) :
    ∃ L : ℕ, 0 < L ∧
      Fintype.card (Equiv.Perm (Fin n)) * (n/2).choose (mid n) = L * n.choose (2*mid n) ∧
      ∀ x : Finset (Fin n), x.card % 2 = 0 → L ≤ degree x := by
  have hj : mid n ≤ n/2 := by unfold mid; omega
  have h2j : 2*mid n ≤ n := by omega
  have h : 2*mid n ≤ (univ : Finset (Fin n)).card := by simpa using h2j
  obtain ⟨s, _, hs⟩ := exists_subset_card_eq h
  have hm := degree_mass s hs
  have hp := Nat.choose_pos hj
  have hg : 0 < Fintype.card (Equiv.Perm (Fin n)) := Fintype.card_pos
  refine ⟨degree s, ?_, hm.symm, ?_⟩
  · have := Nat.mul_pos hg hp
    by_contra! he
    rw [show degree s = 0 by omega, zero_mul] at hm
    omega
  · intro x hx
    let k := x.card/2
    have he : x.card = 2*k := by dsimp [k]; omega
    have hle := card_le_univ x
    simp only [Fintype.card_fin] at hle
    have hk : k ≤ n/2 := by omega
    have eq (u : Finset (Fin n)) (v : ℕ) (hv : v ≤ n/2) (hu : u.card = 2*v) :
        (degree u : ℚ) * score n v = (Fintype.card (Equiv.Perm (Fin n)) : ℚ) := by
      have hh := degree_mass u hu
      unfold score
      rw [← mul_div_assoc, div_eq_iff (by exact_mod_cast (Nat.choose_pos hv).ne')]
      exact_mod_cast hh
    have h₁ := eq s _ hj hs
    have h₂ := eq x _ hk he
    have hpos : 0 < score n (mid n) := div_pos (by exact_mod_cast Nat.choose_pos h2j)
      (by exact_mod_cast hp)
    have hh := mul_le_mul_of_nonneg_left (score_max n k hk) (Nat.cast_nonneg (α := ℚ) (degree x))
    rw [h₂, ← h₁] at hh
    exact_mod_cast (le_of_mul_le_mul_right hh hpos)

private abbrev Word {b : ℕ} (w : Fin b → ℕ) := ∀ i, Finset (Fin (w i))

private def legal {b : ℕ} {w : Fin b → ℕ} (z : Fin b → Bool) (x : Word w) :=
  ∀ i, decide ((x i).card % 2 = 1) = z i

private def Cover {b : ℕ} (w : Fin b → ℕ) (z : Fin b → Bool) (r l : ℕ) : Prop :=
  ∃ (p : Word w) (f : Fin r → Finset (Word w)), (∀ j, ∀ x ∈ f j, legal z x) ∧
    (∀ j, ∀ x ∈ f j, ∀ y ∈ f j,
      (fun i => lo (p i) (x i) (y i)) ∈ f j ∧ (fun i => hi (p i) (x i) (y i)) ∈ f j) ∧
    ∀ x : Word w, legal z x → l ≤ (univ.filter (fun j => x ∈ f j)).card

private theorem flip_lo {α : Type*} [DecidableEq α] (p x y : Finset α) :
    flip p (lo p x y) = flip p x ∩ flip p y := by
  ext a
  by_cases h : a ∈ p <;> simp [flip, lo, h]
private theorem flip_hi {α : Type*} [DecidableEq α] (p x y : Finset α) :
    flip p (hi p x y) = flip p x ∪ flip p y := by
  ext a
  by_cases h : a ∈ p <;> simp [flip, hi, h]
  tauto

private theorem attain {b : ℕ} (w : Fin b → ℕ) (z : Fin b → Bool) (hw : ∀ i, 0 < w i) :
    ∃ r l : ℕ, 0 < l ∧ Cover w z r l ∧
      r*(∏ i, (w i/2).choose (mid (w i))) = l*(∏ i, (w i).choose (2*mid (w i))) := by
  classical
  choose L hpos hmass hmin using fun i => best_degree (w i)
  let G := (i : Fin b) → Equiv.Perm (Fin (w i))
  let e := (Fintype.equivFin G).symm
  let p : Word w := fun i => if z i then {⟨0, hw i⟩} else ∅
  have hpar (i) (x : Finset (Fin (w i))) :
      decide (x.card % 2 = 1) = z i ↔ (flip (p i) x).card % 2 = 0 := by
    rw [flip_par]
    cases hz : z i <;> simp [p, hz]
    omega
  let f (g : G) := univ.filter (fun x : Word w => ∀ i, g i • flip (p i) (x i) ∈ base (w i))
  have hf (g : G) (x : Word w) : x ∈ f g ↔ ∀ i, g i • flip (p i) (x i) ∈ base (w i) := by simp [f]
  refine ⟨Fintype.card G, ∏ i, L i, prod_pos (fun i _ => hpos i), ⟨p, fun j => f (e j), ?_, ?_, ?_⟩, ?_⟩
  · intro j x hx i
    apply (hpar i _).mpr
    simpa using base_even ((hf _ _).mp hx i)
  · intro j x hx y hy
    have hh i := base_closed ((hf _ _).mp hx i) ((hf _ _).mp hy i)
    constructor
    · exact (hf _ _).mpr fun i => by simpa only [flip_lo, smul_finset_inter] using (hh i).1
    · exact (hf _ _).mpr fun i => by simpa only [flip_hi, smul_finset_union] using (hh i).2
  · intro x hx
    let t (i : Fin b) := univ.filter (fun g : Equiv.Perm (Fin (w i)) => g • flip (p i) (x i) ∈ base (w i))
    have hh : (univ.filter fun j => x ∈ f (e j)).card = (Fintype.piFinset t).card := by
      apply card_equiv e
      intro j
      constructor
      · intro hj
        exact Fintype.mem_piFinset.mpr fun i => mem_filter.mpr ⟨mem_univ _, (hf _ _).mp (mem_filter.mp hj).2 i⟩
      · intro hj
        exact mem_filter.mpr ⟨mem_univ _, (hf _ _).mpr fun i => (mem_filter.mp (Fintype.mem_piFinset.mp hj i)).2⟩
    rw [hh, Fintype.card_piFinset]
    exact prod_le_prod fun i _ => hmin i _ ((hpar i _).mp (hx i))
  · change Fintype.card ((i : Fin b) → Equiv.Perm (Fin (w i))) * _ = _
    rw [Fintype.card_pi, ← prod_mul_distrib, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => hmass i

private theorem miss_bound {n r l q : ℕ} (hl : 0 < l) (hlr : l ≤ r) (hq : n*r < q*l) :
    2^n * (r-l)^q < r^q := by
  have hr : 0 < (r : ℝ) := by exact_mod_cast hl.trans_le hlr
  have ht : (n : ℝ) * r < (q : ℝ)*l := by exact_mod_cast hq
  have he : (2 : ℝ)^n ≤ Real.exp n := by
    calc
      _ ≤ (Real.exp 1)^n := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le _
      _ = _ := by rw [← Real.exp_nat_mul, mul_one]
  have hd : ((r-l : ℕ) : ℝ) / r ≤ Real.exp (-(l:ℝ)/r) := by
    rw [Nat.cast_sub hlr, sub_div, div_self hr.ne', neg_div]
    exact Real.one_sub_le_exp_neg _
  have hprod : (2 : ℝ)^n * (((r-l : ℕ) : ℝ)/r)^q < 1 := calc
    _ ≤ Real.exp n * (Real.exp (-(l:ℝ)/r))^q := by
      apply mul_le_mul he (pow_le_pow_left₀ (by positivity) hd _) (by positivity) (Real.exp_pos _).le
    _ < 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_lt_one_iff]
      have := (lt_div_iff₀ hr).mpr ht
      linarith only [show (n:ℝ) < (q:ℝ) * l / r from this,
        show (q:ℝ) * (-(l:ℝ)/r) = -((q:ℝ)*l/r) by ring]
  rw [div_pow, ← mul_div_assoc, div_lt_one (pow_pos hr _)] at hprod
  exact_mod_cast hprod

private theorem sample_cover {α : Type*} [DecidableEq α] (s : Finset α)
    {n r l : ℕ} (f : Fin r → Finset α) (hs : s.card ≤ 2^n) (hl : 0 < l)
    (hc : ∀ x ∈ s, l ≤ (univ.filter (fun j => x ∈ f j)).card) :
    ∃ q : ℕ, q*l ≤ (n+1)*r ∧ ∃ a : Fin q → Fin r, ∀ x ∈ s, ∃ j, x ∈ f (a j) := by
  classical
  by_cases hne : s.Nonempty
  · obtain ⟨v, hv⟩ := hne
    have hlr : l ≤ r := (hc v hv).trans (by simpa using card_le_univ (univ.filter (fun j => v ∈ f j)))
    let q := (n+1)*r/l
    have h₁ : q*l ≤ (n+1)*r := Nat.div_mul_le_self _ _
    have h₂ : n*r < q*l := by
      have hmod := Nat.mod_lt ((n+1)*r) hl
      have hsum := Nat.mod_add_div ((n+1)*r) l
      change (n+1)*r % l + l*q = (n+1)*r at hsum
      rw [Nat.mul_comm l q, Nat.add_mul, one_mul] at hsum
      rw [Nat.add_mul, one_mul] at hmod
      omega
    let bad (x : α) : Finset (Fin q → Fin r) :=
      Fintype.piFinset fun _ => univ.filter (fun j => x ∉ f j)
    have badCard (x) (hx : x ∈ s) : (bad x).card ≤ (r-l)^q := by
      have hh := card_filter_add_card_filter_not (s := (univ : Finset (Fin r))) (fun j => x ∈ f j)
      have h := hc x hx
      simp only [card_univ, Fintype.card_fin] at hh
      simp only [bad, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
      exact Nat.pow_le_pow_left (by omega) _
    have hb : (s.biUnion bad).card < (univ : Finset (Fin q → Fin r)).card := calc
      _ ≤ ∑ x ∈ s, (bad x).card := card_biUnion_le
      _ ≤ ∑ _x ∈ s, (r-l)^q := sum_le_sum badCard
      _ ≤ 2^n*(r-l)^q := by simpa using Nat.mul_le_mul_right ((r-l)^q) hs
      _ < _ := by simpa using miss_bound hl hlr h₂
    obtain ⟨a, _, ha⟩ := exists_mem_notMem_of_card_lt_card hb
    refine ⟨q, h₁, a, ?_⟩
    intro x hx
    by_contra! h
    exact ha (mem_biUnion.mpr ⟨x, hx, Fintype.mem_piFinset.mpr fun j => mem_filter.mpr ⟨mem_univ _, h j⟩⟩)
  · use 0
    simp only [zero_mul, zero_le, true_and]
    exact ⟨Fin.elim0, fun x hx => (hne ⟨x, hx⟩).elim⟩

private theorem round_cover {b : ℕ} {w : Fin b → ℕ} {z : Fin b → Bool} {r l A B : ℕ}
    (hl : 0 < l) (hc : Cover w z r l) (he : r*B = l*A) :
    ∃ q : ℕ, Cover w z q 1 ∧ q*B ≤ ((∑ i, w i)+1)*A := by
  classical
  obtain ⟨p, f, hleg, hcl, hcov⟩ := hc
  let s := univ.filter (legal (w := w) z)
  have hs : s.card ≤ 2^(∑ i, w i) := by
    apply (card_le_univ s).trans_eq
    simp [Word, Fintype.card_pi, ← prod_pow_eq_pow_sum]
  obtain ⟨q, hq, a, ha⟩ := sample_cover s f hs hl (fun x hx => hcov x (mem_filter.mp hx).2)
  refine ⟨q, ⟨p, fun j => f (a j), fun j => hleg (a j), fun j => hcl (a j), ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨j,hj⟩ := ha x (mem_filter.mpr ⟨mem_univ _, hx⟩)
    exact card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  · refine Nat.le_of_mul_le_mul_right ?_ hl
    calc
      q * B * l = q*l*B := by ring
      _ ≤ ((∑ i, w i)+1)*r*B := Nat.mul_le_mul_right _ hq
      _ = _ := by rw [mul_assoc, he]; ring

end PEqualNP.Outside.L_lib_25601

theorem PEqualNP.Outside.L_lib_25601 : letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ (b : Nat) (width : Fin b → Nat) (syndrome : Fin b → Bool), (∀ i, 0 < width i) →
let W := (i : Fin b) → Finset (Fin (width i))
let legal := fun (X : W) => ∀ i, decide ((X i).card % 2 = 1) = syndrome i
let cover := fun (r l : Nat) => ∃ (P : W) (F : Fin r → Finset W),
  (∀ j, ∀ X ∈ F j, legal X) ∧
  (∀ j, ∀ X ∈ F j, ∀ Y ∈ F j,
    (fun i => (((X i ∩ Y i) \ P i) ∪ ((X i ∪ Y i) ∩ P i))) ∈ F j ∧
    (fun i => (((X i ∪ Y i) \ P i) ∪ ((X i ∩ Y i) ∩ P i))) ∈ F j) ∧
  ∀ X : W, legal X → l ≤ (Finset.univ.filter (fun j : Fin r => X ∈ F j)).card
let middle := fun (n : Nat) => (n/2+1)/2
let A := ∏ i : Fin b, Nat.choose (width i) (2*middle (width i))
let B := ∏ i : Fin b, Nat.choose (width i/2) (middle (width i))
let N := ∑ i : Fin b, width i
(∀ r l : Nat, 0 < l → cover r l → l*A ≤ r*B) ∧
(∃ r l : Nat, 0 < l ∧ cover r l ∧ r*B = l*A) ∧
∃ r : Nat, cover r 1 ∧ r*B ≤ (N+1)*A := by
  intro b width syndrome hw
  extract_lets W law cov middle A B N
  have hcov : cov = PEqualNP.Outside.L_lib_25601.Cover width syndrome := by
    funext r l
    dsimp only [cov, W, law, PEqualNP.Outside.L_lib_25601.Cover, PEqualNP.Outside.L_lib_25601.legal,
      PEqualNP.Outside.L_lib_25601.lo, PEqualNP.Outside.L_lib_25601.hi]
    congr!
  rw [hcov]
  obtain ⟨r, l, hl, hc, he⟩ := PEqualNP.Outside.L_lib_25601.attain width syndrome hw
  refine ⟨?_, ⟨r, l, hl, hc, he⟩, ?_⟩
  · intro u v _ h
    obtain ⟨p, f, hf, hcl, hv⟩ := h
    exact PEqualNP.Outside.L_lib_25601.lower width syndrome hw p f hf hcl hv
  · obtain ⟨q, hq, hbound⟩ := PEqualNP.Outside.L_lib_25601.round_cover hl hc he
    exact ⟨q, hq, hbound⟩
