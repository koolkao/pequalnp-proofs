import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_685

namespace Single


open Finset

variable {α : Type*} [DecidableEq α]

private noncomputable def lev (V : Finset α) (p : Finset α → Prop) (r : ℕ) :=
  @Finset.filter _ p (Classical.decPred p) (V.powersetCard r)

omit [DecidableEq α] in
private lemma memL {V : Finset α} {p : Finset α → Prop} {r : ℕ} {s : Finset α} :
    s ∈ lev V p r ↔ s ⊆ V ∧ s.card = r ∧ p s := by
  simp [lev, and_assoc]

private lemma linkEq (V : Finset α) (p : Finset α → Prop) (r : ℕ) {v : α} (hv : v ∈ V) :
    (lev (V.erase v) (fun s => p (insert v s)) r).card =
    ((lev V p (r+1)).filter (v ∈ ·)).card := by
  classical
  apply card_nbij' (insert v) (fun s => s.erase v)
  · intro s hs
    obtain ⟨hs, hc, hp⟩ := memL.mp hs
    obtain ⟨hs, hn⟩ := subset_erase.mp hs
    exact mem_filter.mpr ⟨memL.mpr ⟨insert_subset hv hs, by simp [hn, hc], hp⟩, mem_insert_self ..⟩
  · intro s hs
    obtain ⟨h, hv'⟩ := mem_filter.mp hs
    obtain ⟨hs, hc, hp⟩ := memL.mp h
    exact memL.mpr ⟨erase_subset_erase v hs, by simp [card_erase_of_mem hv', hc], by simpa [hv']⟩
  · intro s hs
    exact erase_insert (subset_erase.mp (memL.mp hs).1).2
  · intro s hs
    exact insert_erase (mem_filter.mp hs).2

private lemma sumLink (V : Finset α) (p : Finset α → Prop) (r : ℕ) :
    (∑ v ∈ V, (lev (V.erase v) (fun s => p (insert v s)) r).card) =
      (lev V p (r+1)).card * (r+1) := by
  classical
  calc
    _ = ∑ v ∈ V, ∑ s ∈ lev V p (r+1), if v ∈ s then 1 else 0 := by
      apply sum_congr rfl
      intro v hv
      rw [linkEq _ _ _ hv, sum_boole, Nat.cast_id]
    _ = _ := by
      rw [sum_comm]
      apply Eq.trans (sum_congr rfl (g := fun _ => r+1) ?_)
      · simp
      · intro s hs
        rw [sum_boole, Nat.cast_id, filter_mem_eq_inter, inter_eq_right.mpr (memL.mp hs).1]
        exact (memL.mp hs).2.1

private lemma splitLe (V : Finset α) (p : Finset α → Prop)
    (down : ∀ {s t}, s ⊆ t → p t → p s) (r : ℕ) {v : α} (hv : v ∈ V) :
    (lev (V.erase v) (fun s => p (insert v s)) (r+1)).card +
    (lev (V.erase v) (fun s => p (insert v s)) r).card ≤ (lev V p (r+1)).card := by
  classical
  rw [linkEq _ _ r hv, add_comm, ← card_filter_add_card_filter_not (s := lev V p (r+1)) (v ∈ ·)]
  apply Nat.add_le_add_left
  apply card_le_card
  intro s hs
  obtain ⟨hs, hc, hp⟩ := memL.mp hs
  obtain ⟨hs, hn⟩ := subset_erase.mp hs
  exact mem_filter.mpr ⟨memL.mpr ⟨hs, hc, down (subset_insert ..) hp⟩, hn⟩

private lemma stepBound (r t : ℕ) (hrt : r ≤ t) (V : Finset α) (p : Finset α → Prop)
    (down : ∀ {s u}, s ⊆ u → p u → p s)
    (h : (lev V p r).card < t.choose r) :
    (lev V p (r+1)).card * (r+1) ≤ (lev V p r).card * (t-r) := by
  classical
  induction r generalizing t V p with
  | zero =>
    have hz : lev V p 0 = ∅ := card_eq_zero.mp (by simpa using h)
    have he : lev V p 1 = ∅ := eq_empty_iff_forall_notMem.mpr fun s hs => by
      have hm : ∅ ∈ lev V p 0 := memL.mpr ⟨empty_subset _, card_empty, down (empty_subset _) (memL.mp hs).2.2⟩
      simp [hz] at hm
    simp [he]
  | succ r ih =>
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    have le' : r ≤ t := by omega
    have localBound (v : α) (hv : v ∈ V) :
        (lev (V.erase v) (fun s => p (insert v s)) (r+1)).card * (r+1) ≤
        (lev (V.erase v) (fun s => p (insert v s)) r).card * (t-r) := by
      by_cases hl : (lev (V.erase v) (fun s => p (insert v s)) r).card < t.choose r
      · exact ih t le' _ _ (fun hs hp => down (insert_subset_insert _ hs) hp) hl
      · have hh := splitLe V p down r hv
        rw [Nat.choose_succ_succ] at h
        change (lev V p (r+1)).card < t.choose r + t.choose (r+1) at h
        have hh' : (lev (V.erase v) (fun s => p (insert v s)) (r+1)).card ≤ t.choose (r+1) := by omega
        exact (Nat.mul_le_mul_right _ hh').trans ((Nat.choose_succ_right_eq t r).le.trans
          (Nat.mul_le_mul_right _ (Nat.le_of_not_gt hl)))
    have hh := sum_le_sum localBound
    simp only [← sum_mul, sumLink, Nat.succ_sub_succ_eq_sub] at hh ⊢
    nlinarith


private lemma layerBound (s t : ℕ) (V : Finset α) (p : Finset α → Prop)
    (down : ∀ {x y}, x ⊆ y → p y → p x)
    (h : (lev V p s).card < t.choose s) (j : ℕ) (hj : s ≤ j) :
    (lev V p j).card ≤ t.choose j := by
  classical
  suffices H : (lev V p j).card = 0 ∨ (lev V p j).card < t.choose j by omega
  induction j, hj using Nat.le_induction with
  | base => exact Or.inr h
  | succ j _ ih =>
    rcases ih with hz | hl
    · left
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro u hu
      obtain ⟨huV, hc, hp⟩ := memL.mp hu
      obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < u.card)
      have hm : u.erase v ∈ lev V p j := memL.mpr
        ⟨(erase_subset ..).trans huV, by simp [card_erase_of_mem hv, hc], down (erase_subset ..) hp⟩
      simp [card_eq_zero.mp hz] at hm
    · have hjt : j ≤ t := by
        by_contra! ht
        simp [Nat.choose_eq_zero_of_lt ht] at hl
      have hb := stepBound j t hjt V p down hl
      by_cases he : j = t
      · subst j
        simp at hb
        exact Or.inl (card_eq_zero.mpr hb)
      · right
        have ht : 0 < t-j := by omega
        have hh := lt_of_le_of_lt hb (Nat.mul_lt_mul_of_pos_right hl ht)
        rw [← Nat.choose_succ_right_eq] at hh
        exact Nat.lt_of_mul_lt_mul_right hh

private lemma dropChoose (n r m : ℕ) :
    n.choose (r+1) ≤ (n-m).choose (r+1) + m * (n-1).choose r := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul]
    by_cases hm : m < n
    · obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n-m ≠ 0)
      have he : n-(m+1) = d := by omega
      rw [hd, Nat.choose_succ_succ] at ih
      have hh := Nat.choose_le_choose r (by omega : d ≤ n-1)
      rw [he]
      change d.choose r + d.choose (r+1) + _ ≥ _ at ih
      omega
    · have h₁ : n-m = 0 := by omega
      have h₂ : n-(m+1) = 0 := by omega
      rw [h₁] at ih
      rw [h₂]
      omega

private lemma binSum (b t n : ℕ) (ht : t ≤ n) :
    (∑ j ∈ range (n+1), t.choose j * b^j) = (b+1)^t := by
  classical
  rw [add_pow]
  simp only [one_pow, mul_one, Nat.cast_id]
  rw [← sum_subset (s₁ := range (t+1)) (s₂ := range (n+1)) (f := fun j => t.choose j * b^j)
    (range_mono (by omega)) (by
      intro j _ hj
      simp only [mem_range, not_lt] at hj
      simp [Nat.choose_eq_zero_of_lt (by omega : t < j)])]
  simp [mul_comm]

private lemma weightBound (V : Finset α) (p : Finset α → Prop) (n s t b : ℕ)
    (hn : V.card = n) (hs : s ≤ n) (ht : t ≤ n)
    (down : ∀ {x y}, x ⊆ y → p y → p x) (h : (lev V p s).card < t.choose s) :
    (∑ j ∈ range (n+1), (lev V p j).card * b^j) ≤
      (b+1)^t + n.choose s * (b+1)^s := by
  classical
  rw [← binSum b t n ht, ← binSum b s n hs, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [← mul_assoc, ← Nat.add_mul]
  apply Nat.mul_le_mul_right
  by_cases hj : s ≤ j
  · exact (layerBound s t V p down h j hj).trans (Nat.le_add_right ..)
  · have hj' : j ≤ s := by omega
    have h₁ : (lev V p j).card ≤ n.choose j := by
      simpa [lev, hn] using (card_filter_le (V.powersetCard j) p)
    have h₂ : 0 < (n-j).choose (s-j) := Nat.choose_pos (by omega)
    rw [Nat.choose_mul hj']
    exact h₁.trans (by nlinarith)

private def diff {q c : ℕ} (a : Fin q) (f : Fin q → Fin c) :=
  univ.filter (fun v => f v ≠ f a)

private lemma fiber {q c : ℕ} (a : Fin q) (D : Finset (Fin q)) (B : Finset (Fin q → Fin c)) :
    (B.filter (fun f => diff a f = D)).card ≤ c * (c-1)^D.card := by
  classical
  let F := B.filter (fun f => diff a f = D)
  let code (f : F) : (b : Fin c) × (D → {u : Fin c // u ≠ b}) :=
    ⟨f.val a, fun v => ⟨f.val v, by
      have hd := (mem_filter.mp f.property).2
      have hv : v.val ∈ diff a f.val := by rw [hd]; exact v.property
      exact (mem_filter.mp hv).2⟩⟩
  have hinj : Function.Injective code := by
    intro f g he
    have hb : f.val a = g.val a := congrArg Sigma.fst he
    apply Subtype.ext
    funext v
    by_cases hv : v ∈ D
    · exact congrArg (fun z : (b : Fin c) × (D → {u : Fin c // u ≠ b}) =>
        (z.2 ⟨v,hv⟩).val) he
    · have eqA (l : F) : l.val v = l.val a := by
        have hd := (mem_filter.mp l.property).2
        rw [← hd] at hv
        simpa [diff] using hv
      rw [eqA f, eqA g, hb]
  have hc (b : Fin c) : Fintype.card {u : Fin c // u ≠ b} = c-1 := by
    simp
  change F.card ≤ _
  simpa only [Fintype.card_coe, Fintype.card_sigma, Fintype.card_fun, hc, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] using Fintype.card_le_of_injective code hinj

private lemma countMaps {q c : ℕ} (a : Fin q) (V : Finset (Fin q)) (p : Finset (Fin q) → Prop)
    (B : Finset (Fin q → Fin c)) (hB : ∀ f ∈ B, diff a f ⊆ V ∧ p (diff a f)) :
    B.card ≤ c * ∑ j ∈ range (V.card+1), (lev V p j).card * (c-1)^j := by
  classical
  let F := V.powerset.filter p
  have hF (f) (hf : f ∈ B) : diff a f ∈ F :=
    mem_filter.mpr ⟨mem_powerset.mpr (hB f hf).1, (hB f hf).2⟩
  calc
    _ = ∑ D ∈ F, (B.filter (fun f => diff a f = D)).card := card_eq_sum_card_fiberwise hF
    _ ≤ ∑ D ∈ F, c * (c-1)^D.card := sum_le_sum fun D _ => fiber a D B
    _ = _ := by
      rw [← mul_sum]
      congr 1
      rw [← sum_fiberwise_of_maps_to (s := F) (t := range (V.card+1)) (g := Finset.card)
        (fun D hD => mem_range.mpr (Nat.lt_succ_of_le (card_le_card (mem_powerset.mp (mem_filter.mp hD).1))))
        (fun D => (c-1)^D.card)]
      apply sum_congr rfl
      intro j _
      have he : F.filter (fun D => D.card = j) = lev V p j := by
        ext D
        simp [F, lev, and_comm, and_left_comm]
      rw [he]
      calc
        _ = ∑ _D ∈ lev V p j, (c-1)^j := sum_congr rfl fun D hD => by rw [(memL.mp hD).2.1]
        _ = _ := by simp

private lemma initial {q : ℕ} (a : Fin q) (V : Finset (Fin q)) (hV : V = univ.erase a)
    (n r m : ℕ) (hn : V.card = n) (A : Finset (Finset (Fin q)))
    (hA : ∀ K ∈ A, a ∈ K ∧ K.card = r+2)
    (hsize : m * (n-1).choose r < A.card) :
    (lev V (fun s => ∀ K ∈ A, ¬K ⊆ insert a s) (r+1)).card < (n-m).choose (r+1) := by
  classical
  let p (s : Finset (Fin q)) := ∀ K ∈ A, ¬K ⊆ insert a s
  let W := V.powersetCard (r+1)
  have hle : A.card ≤ (W.filter (fun s => ¬p s)).card := by
    apply card_le_card_of_injOn (fun K => K.erase a)
    · intro K hK
      obtain ⟨ha, hc⟩ := hA K hK
      apply mem_filter.mpr
      refine ⟨mem_powersetCard.mpr ⟨?_, by simp [card_erase_of_mem ha, hc]⟩, ?_⟩
      · rw [hV]
        exact erase_subset_erase _ (subset_univ _)
      · intro h
        exact h K hK (by rw [insert_erase ha])
    · intro K hK L hL he
      simpa [insert_erase (hA K hK).1, insert_erase (hA L hL).1] using congrArg (insert a) he
  have split := card_filter_add_card_filter_not (s := W) p
  have hw : W.card = n.choose (r+1) := by simp [W, hn]
  have he : lev V p (r+1) = W.filter p := by
    ext u
    simp [lev, W]
  change (lev V p (r+1)).card < _
  rw [he]
  have hd := dropChoose n r m
  omega

private lemma countGood {q k c m : ℕ} (a : Fin q) (A : Finset (Finset (Fin q)))
    (B : Finset (Fin q → Fin c)) (hc : 1 ≤ c) (hk : 2 ≤ k) (hkq : k ≤ q)
    (hA : ∀ K ∈ A, a ∈ K ∧ K.card = k)
    (hsize : m * (q-2).choose (k-2) < A.card)
    (hB : ∀ f ∈ B, ∀ K ∈ A, ¬K ⊆ insert a (diff a f)) :
    m ≤ q ∧ B.card ≤ c^(q-m) + q.choose k * c^k := by
  classical
  let V := (univ : Finset (Fin q)).erase a
  let n := q-1
  let r := k-2
  let p (s : Finset (Fin q)) := ∀ K ∈ A, ¬K ⊆ insert a s
  have hq : q = n+1 := by dsimp [n]; omega
  have hek : k = r+2 := by dsimp [r]; omega
  have hn : V.card = n := by simp [V, n, card_erase_of_mem]
  have h₀ : (lev V p (r+1)).card < (n-m).choose (r+1) := by
    apply initial a V rfl n r m hn A
    · intro K hK
      simpa only [← hek] using hA K hK
    · have he : n-1 = q-2 := by omega
      simpa only [he, r] using hsize
  have hrm : r+1 ≤ n-m := by
    by_contra! he
    simp [Nat.choose_eq_zero_of_lt he] at h₀
  have hm : m ≤ q := by omega
  refine ⟨hm, ?_⟩
  have hh := countMaps a V p B (fun f hf => ⟨?_, hB f hf⟩)
  case refine_1 =>
    intro v hv
    simp only [V, mem_erase, mem_univ, and_true]
    rintro rfl
    simp [diff] at hv
  rw [hn] at hh
  have hw := weightBound V p n (r+1) (n-m) (c-1) hn (by omega) (by omega)
    (fun hxy hy K hK he => hy K hK (he.trans (insert_subset_insert _ hxy))) h₀
  rw [Nat.sub_add_cancel hc] at hw
  have hb : n.choose (r+1) ≤ q.choose k := by
    conv_rhs => rw [hq, hek, Nat.choose_succ_succ]
    omega
  have he₁ : q-m = n-m+1 := by omega
  calc
    _ ≤ c * (c^(n-m) + n.choose (r+1)*c^(r+1)) := hh.trans (Nat.mul_le_mul_left _ hw)
    _ ≤ c * (c^(n-m) + q.choose k*c^(r+1)) := by gcongr
    _ = _ := by rw [he₁, hek, pow_succ c (n-m), pow_succ c (r+1)]; ring


theorem bound : ∀ (q k c m : ℕ) (U : Finset (Finset (Fin q))) (P : Finset (Fin q × Fin q)) (a : Fin q),
  1 ≤ c → (∀ K ∈ U, K.card = k) → (∀ e ∈ P, e.1 < e.2) →
  m * (q - 2).choose (k - 2) <
    (U.filter (fun K : Finset (Fin q) => a ∈ K ∧ ∀ e ∈ P, e.1 ∈ K → e.2 ∈ K → e.1 = a ∨ e.2 = a)).card →
  ({χ : Fin q → Fin c | ∀ K ∈ U, ∃ i ∈ K, ∃ j ∈ K, i < j ∧ χ i = χ j ∧ (i, j) ∈ P}.ncard : ℝ) ≤
    (c : ℝ) ^ q / (c : ℝ) ^ m + (q.choose k : ℝ) * (c : ℝ) ^ q / (c : ℝ) ^ (q - k) := by
  classical
  intro q k c m U P a hc hU _hP hsize
  let A := U.filter (fun K : Finset (Fin q) => a ∈ K ∧
    ∀ e ∈ P, e.1 ∈ K → e.2 ∈ K → e.1 = a ∨ e.2 = a)
  let B := Finset.univ.filter (fun χ : Fin q → Fin c =>
    ∀ K ∈ U, ∃ i ∈ K, ∃ j ∈ K, i < j ∧ χ i = χ j ∧ (i,j) ∈ P)
  change _ < A.card at hsize
  have hset : {χ : Fin q → Fin c | ∀ K ∈ U, ∃ i ∈ K, ∃ j ∈ K,
      i < j ∧ χ i = χ j ∧ (i,j) ∈ P} = (B : Set (Fin q → Fin c)) := by ext; simp [B]
  rw [hset, Set.ncard_coe_finset]
  by_cases hbe : B = ∅
  · simp only [hbe, Finset.card_empty, Nat.cast_zero]
    positivity
  obtain ⟨f, hf⟩ := Finset.nonempty_iff_ne_empty.mpr hbe
  obtain ⟨K, hK⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  have hKU := (Finset.mem_filter.mp hK).1
  obtain ⟨i, hi, j, hj, hij, -⟩ := (Finset.mem_filter.mp hf).2 K hKU
  have htwo := Finset.card_le_card (Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj))
  have hk : 2 ≤ k := by simpa [Finset.card_pair hij.ne, hU K hKU] using htwo
  have hkq : k ≤ q := by simpa [hU K hKU] using Finset.card_le_univ K
  obtain ⟨hm, hcount⟩ := Single.countGood a A B hc hk hkq
    (fun L hL => ⟨(Finset.mem_filter.mp hL).2.1, hU L (Finset.mem_filter.mp hL).1⟩) hsize (by
      intro g hg L hL hsub
      obtain ⟨hLU, _, hstar⟩ := Finset.mem_filter.mp hL
      obtain ⟨x, hx, y, hy, hxy, heq, hp⟩ := (Finset.mem_filter.mp hg).2 L hLU
      rcases hstar (x,y) hp hx hy with h | h
      · change x = a at h
        subst x
        rcases Finset.mem_insert.mp (hsub hy) with h | h
        · exact hxy.ne h.symm
        · exact (Finset.mem_filter.mp h).2 heq.symm
      · change y = a at h
        subst y
        rcases Finset.mem_insert.mp (hsub hx) with h | h
        · exact hxy.ne h
        · exact (Finset.mem_filter.mp h).2 heq)
  have hc' : 0 < (c : ℝ) := by exact_mod_cast (show 0 < c by omega)
  have hr : (B.card : ℝ) ≤ (c : ℝ)^(q-m) + (q.choose k : ℝ) * (c : ℝ)^k := by exact_mod_cast hcount
  have hdiv (t : ℕ) (ht : t ≤ q) : (c : ℝ)^q / (c : ℝ)^t = (c : ℝ)^(q-t) := by
    apply (div_eq_iff (pow_ne_zero _ hc'.ne')).mpr
    rw [← pow_add, Nat.sub_add_cancel ht]
  rw [mul_div_assoc, hdiv m hm, hdiv (q-k) (Nat.sub_le ..), Nat.sub_sub_self hkq]
  exact hr

end Single

open Finset

def degree {q : ℕ} (A : Finset (Finset (Fin q))) (S : Finset (Fin q)) :=
  (A.filter (S ⊆ ·)).card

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

private theorem reduceCover (single : ∀ (q k c m : ℕ) (U : Finset (Finset (Fin q))) (P : Finset (Fin q × Fin q)) (a : Fin q),
  1 ≤ c → (∀ K ∈ U, K.card = k) → (∀ e ∈ P, e.1 < e.2) →
  m * (q - 2).choose (k - 2) <
    (U.filter (fun K : Finset (Fin q) => a ∈ K ∧ ∀ e ∈ P, e.1 ∈ K → e.2 ∈ K → e.1 = a ∨ e.2 = a)).card →
  ({χ : Fin q → Fin c | ∀ K ∈ U, ∃ i ∈ K, ∃ j ∈ K, i < j ∧ χ i = χ j ∧ (i, j) ∈ P}.ncard : ℝ) ≤
    (c : ℝ) ^ q / (c : ℝ) ^ m + (q.choose k : ℝ) * (c : ℝ) ^ q / (c : ℝ) ^ (q - k)) : ∀ (q k c m : ℕ) (U : Finset (Finset (Fin q))) (P : Finset (Fin q × Fin q)) (T : Finset (Fin q)),
  1 ≤ c → (∀ K ∈ U, K.card = k) → (∀ e ∈ P, e.1 < e.2) → (∀ e ∈ P, e.1 ∈ T ∨ e.2 ∈ T) →
  (T.card.choose 2 + T.card * m) * (q - 2).choose (k - 2) < U.card →
  ({χ : Fin q → Fin c | ∀ K ∈ U, ∃ i ∈ K, ∃ j ∈ K, i < j ∧ χ i = χ j ∧ (i, j) ∈ P}.ncard : ℝ) ≤
    (c : ℝ) ^ q / (c : ℝ) ^ m + (q.choose k : ℝ) * (c : ℝ) ^ q / (c : ℝ) ^ (q - k) := by
  classical
  intro q k c m U P T hc hU hP hT hsize
  let B := {χ : Fin q → Fin c | ∀ K ∈ U, ∃ i ∈ K, ∃ j ∈ K,
    i < j ∧ χ i = χ j ∧ (i, j) ∈ P}
  change (B.ncard : ℝ) ≤ _
  by_cases hn : B.Nonempty
  · obtain ⟨χ, hχ⟩ := hn
    let F (a : Fin q) := U.filter (fun K => a ∈ K ∧
      ∀ e ∈ P, e.1 ∈ K → e.2 ∈ K → e.1 = a ∨ e.2 = a)
    by_cases ha : ∃ a ∈ T, m * (q-2).choose (k-2) < (F a).card
    · obtain ⟨a, _, h⟩ := ha
      exact single q k c m U P a hc hU hP h
    push Not at ha
    have hsub : U.filter (fun K => (K ∩ T).card ≤ 1) ⊆ T.biUnion F := by
      intro K hK
      obtain ⟨hK, hsmall⟩ := mem_filter.mp hK
      obtain ⟨i, hi, j, hj, _, _, hp⟩ := hχ K hK
      have hne : (K ∩ T).Nonempty := by
        rcases hT (i,j) hp with ht | ht
        · exact ⟨i, mem_inter.mpr ⟨hi, ht⟩⟩
        · exact ⟨j, mem_inter.mpr ⟨hj, ht⟩⟩
      obtain ⟨a, ha⟩ := hne
      refine mem_biUnion.mpr ⟨a, (mem_inter.mp ha).2, mem_filter.mpr ⟨hK, (mem_inter.mp ha).1, ?_⟩⟩
      intro e he h₁ h₂
      rcases hT e he with ht | ht
      · exact Or.inl (card_le_one.mp hsmall _ (mem_inter.mpr ⟨h₁, ht⟩) _ ha)
      · exact Or.inr (card_le_one.mp hsmall _ (mem_inter.mpr ⟨h₂, ht⟩) _ ha)
    have hbound := ((card_le_card hsub).trans card_biUnion_le).trans (sum_le_sum ha)
    simp only [sum_const, smul_eq_mul] at hbound
    have htotal := deletePairs U T hU
    rw [Nat.add_mul, Nat.mul_assoc] at hsize
    omega
  · rw [Set.not_nonempty_iff_eq_empty.mp hn]
    simp only [Set.ncard_empty, Nat.cast_zero]
    positivity

end PEqualNP.Outside.L_clb_685

theorem PEqualNP.Outside.L_clb_685 : ∀ (q k c m : ℕ) (U : Finset (Finset (Fin q))) (P : Finset (Fin q × Fin q)) (T : Finset (Fin q)),
  1 ≤ c → (∀ K ∈ U, K.card = k) → (∀ e ∈ P, e.1 < e.2) → (∀ e ∈ P, e.1 ∈ T ∨ e.2 ∈ T) →
  (T.card.choose 2 + T.card * m) * (q - 2).choose (k - 2) < U.card →
  ({χ : Fin q → Fin c | ∀ K ∈ U, ∃ i ∈ K, ∃ j ∈ K, i < j ∧ χ i = χ j ∧ (i, j) ∈ P}.ncard : ℝ) ≤
    (c : ℝ) ^ q / (c : ℝ) ^ m + (q.choose k : ℝ) * (c : ℝ) ^ q / (c : ℝ) ^ (q - k) := by
  exact PEqualNP.Outside.L_clb_685.reduceCover PEqualNP.Outside.L_clb_685.Single.bound
