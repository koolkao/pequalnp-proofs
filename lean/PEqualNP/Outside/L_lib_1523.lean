import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1523_aux

abbrev V (n : Nat) := Finset (Fin n)
variable {n : Nat}
abbrev weights (n : Nat) := V n → Nat

def sides (i : Fin n) := Finset.univ.filter fun x : V n => i ∉ x

theorem paired (i : Fin n) (f : weights n) :
    ∑ x, f x = ∑ x ∈ sides i, (f x + f (insert i x)) := by
  classical
  rw [Finset.sum_add_distrib]
  have h := Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : V n => i ∉ x) f
  simp only [not_not] at h
  rw [← h]
  apply congrArg (_ + ·)
  refine Finset.sum_bij' (fun x _ => x.erase i) (fun x _ => insert i x) ?_ ?_ ?_ ?_ ?_
  · simp [sides]
  · simp
  · intro a ha
    exact Finset.insert_erase (Finset.mem_filter.mp ha).2
  · intro a ha
    exact Finset.erase_insert (Finset.mem_filter.mp ha).2
  · intro a ha
    rw [Finset.insert_erase (Finset.mem_filter.mp ha).2]

def sortAt (i : Fin n) (w : weights n) (x : V n) :=
  if i ∈ x then min (w (x.erase i)) (w x) else max (w x) (w (insert i x))

theorem sortPair (i : Fin n) (w : weights n) {x : V n} (hx : i ∉ x) :
    sortAt i w x = max (w x) (w (insert i x)) ∧
    sortAt i w (insert i x) = min (w x) (w (insert i x)) := by simp [sortAt, hx]

def quota (w : weights n) (i : Fin n) :=
  ∑ x ∈ sides i, min (w x) (w (insert i x))

def edge (w : weights n) (i : Fin n) (x : V n) :=
  if i ∈ x then 0 else min (w x) (w (insert i x))

theorem quota_eq (w : weights n) (i : Fin n) : quota w i = ∑ x, edge w i x := by
  simp [quota, sides, Finset.sum_filter, edge, ite_not]

theorem quota_sort (i j : Fin n) (w : weights n) : quota w j ≤ quota (sortAt i w) j := by
  classical
  by_cases h : j = i
  · subst j
    apply Finset.sum_le_sum
    intro x hx
    obtain ⟨a,b⟩ := sortPair i w (Finset.mem_filter.mp hx).2
    rw [a,b]
    omega
  · rw [quota_eq, quota_eq, paired i, paired i (edge (sortAt i w) j)]
    apply Finset.sum_le_sum
    intro x hx
    have hi := (Finset.mem_filter.mp hx).2
    by_cases hj : j ∈ x
    · simp [edge, hj]
    · have hh : i ∉ insert j x := by simp [Ne.symm h, hi]
      obtain ⟨a,b⟩ := sortPair i w hi
      obtain ⟨c,d⟩ := sortPair i w hh
      simp only [edge, hj, Finset.mem_insert, h, or_self, ↓reduceIte]
      rw [Finset.insert_comm j i, a,b,c,d]
      omega

def ordered (i : Fin n) (w : weights n) := ∀ x, w (insert i x) ≤ w x

theorem sort_order (i : Fin n) (w : weights n) : ordered i (sortAt i w) := by
  intro x
  by_cases hi : i ∈ x
  · simp [hi]
  · obtain ⟨a,b⟩ := sortPair i w hi
    rw [a,b]
    omega

theorem sort_keeps {i j : Fin n} {w : weights n} (hw : ordered j w) :
    ordered j (sortAt i w) := by
  by_cases hij : i = j
  · subst j
    exact sort_order i w
  intro x
  have h₁ := hw x
  by_cases hi : i ∈ x
  · have h₂ := hw (x.erase i)
    simpa only [sortAt, Finset.mem_insert, hi, or_true, ↓reduceIte,
      Finset.erase_insert_of_ne (Ne.symm hij)] using min_le_min h₂ h₁
  · have h₂ := hw (insert i x)
    rw [Finset.insert_comm] at h₂
    simp [sortAt, hi, hij, max_le_max h₁ h₂]

def ok (t : Nat) (w : weights n) := (∀ x, w x ≤ t) ∧ (∃ x, w x = t) ∧ ∀ i, 2 ≤ quota w i

theorem flatten {t : Nat} (w : weights n) (hw : ok t w) (s : Finset (Fin n)) :
    ∃ u : weights n, ok t u ∧ (∑ x, u x) = ∑ x, w x ∧ ∀ i ∈ s, ordered i u := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨w, hw, rfl, by simp⟩
  | insert i s _ ih =>
    obtain ⟨v,hv,he,ho⟩ := ih
    refine ⟨sortAt i v, ⟨?_, ?_, fun j => (hv.2.2 j).trans (quota_sort i j v)⟩, ?_, ?_⟩
    · intro x
      unfold sortAt
      split
      · exact (min_le_right _ _).trans (hv.1 x)
      · exact max_le (hv.1 _) (hv.1 _)
    · obtain ⟨x,hx⟩ := hv.2.1
      refine ⟨x.erase i, ?_⟩
      by_cases h : i ∈ x
      · simp [sortAt, Finset.insert_erase h, hx, hv.1]
      · simp [sortAt, h, hx, hv.1]
    · rw [← he, paired i, paired i v]
      apply Finset.sum_congr rfl
      intro x hx
      obtain ⟨a,b⟩ := sortPair i v (Finset.mem_filter.mp hx).2
      rw [a,b]
      omega
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact sort_order _ _
      · exact sort_keeps (ho j hj)

theorem anti {u : weights n} (h : ∀ i, ordered i u) {x y : V n} (hs : x ⊆ y) : u y ≤ u x := by
  have key (z : V n) : u (z ∪ x) ≤ u x := by
    induction z using Finset.induction_on with
    | empty => simp
    | insert i s _ ih =>
      rw [Finset.insert_union]
      exact (h i _).trans ih
  simpa [Finset.union_eq_left.mpr hs] using key y

def incid (u : weights n) (i : Fin n) (x : V n) :=
  if x.card = 2 ∧ i ∈ x then u x else 0

theorem localBound {u : weights n} (h : ∀ i, ordered i u) (i : Fin n) (hq : 2 ≤ quota u i) :
    3 ≤ 2 * u {i} + ∑ x, incid u i x := by
  have lone : 0 < u {i} := by
    by_contra! he
    have hz : quota u i = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      have := anti h (show ({i} : V n) ⊆ insert i x by simp)
      omega
    omega
  by_cases hc : (∑ x, incid u i x) = 0
  · have hn := Finset.sum_eq_zero_iff.mp hc
    have hq' : quota u i ≤ u {i} := by
      unfold quota
      rw [Finset.sum_eq_single_of_mem ∅ (by simp [sides])]
      · simp
      · intro x hx hne
        obtain ⟨j,hj⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have hi := (Finset.mem_filter.mp hx).2
        have hij : i ≠ j := by rintro rfl; contradiction
        have hp := hn {i,j} (Finset.mem_univ _)
        simp [incid, Finset.card_pair hij] at hp
        have hh := anti h (show ({i,j} : V n) ⊆ insert i x by simp [hj])
        omega
    omega
  · omega

theorem lower {t : Nat} (w : weights n) (hw : ok t w) :
    t + n + (n + 1) / 2 ≤ ∑ x, w x := by
  classical
  obtain ⟨u,hu,he,hs⟩ := flatten w hw Finset.univ
  have ho (i) := hs i (Finset.mem_univ i)
  obtain ⟨y,hy⟩ := hu.2.1
  have htop : u ∅ = t := le_antisymm (hu.1 _) (hy ▸ anti ho (Finset.empty_subset y))
  have hloc := Finset.sum_le_sum (s := Finset.univ) (fun i _ => localBound ho i (hu.2.2 i))
  rw [Finset.sum_add_distrib, Finset.sum_comm (f := incid u)] at hloc
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hloc
  have singles : (∑ i, 2 * u {i}) = ∑ x : V n, if x.card = 1 then 2*u x else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun i _ => {i}) ?_ ?_ ?_ ?_
    · simp
    · simp
    · intro x hx
      obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hx).2
      exact ⟨i, Finset.mem_univ _, rfl⟩
    · simp
  have incidSum (x : V n) :
      (∑ i, incid u i x) = if x.card = 2 then 2 * u x else 0 := by
    by_cases hx : x.card = 2
    · simp [incid, hx]
    · simp [incid, hx]
  simp_rw [incidSum] at hloc
  rw [singles, ← Finset.sum_add_distrib] at hloc
  have bound : (∑ x : V n, ((if x.card = 1 then 2*u x else 0) +
      (if x.card = 2 then 2*u x else 0))) + 2*t ≤ 2 * ∑ x, u x := by
    rw [show 2*t = ∑ x : V n, if x = ∅ then 2*u x else 0 by simp [htop],
      ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    split_ifs <;> simp_all only [Finset.card_empty] <;> omega
  omega

theorem upper (hn : 2 ≤ n) {t : Nat} (ht : 0 < t) :
    ∃ w : weights n, ok t w ∧ (∑ x, w x) = t + n + (n+1)/2 := by
  classical
  let a (j : Fin ((n+1)/2)) : Fin n := ⟨min (2*j.val) (n-2), by omega⟩
  let b (j : Fin ((n+1)/2)) : Fin n := ⟨(a j).val+1, by dsimp [a]; omega⟩
  let bank : Finset (V n) :=
    Finset.univ.image (fun i : Fin n => {i}) ∪ Finset.univ.image (fun j => {a j, b j})
  let w : weights n := fun x => if x = ∅ then t else if x ∈ bank then 1 else 0
  have emptyVal : w ∅ = t := by simp [w]
  have singleVal (i : Fin n) : w {i} = 1 := by simp [w, bank]
  have covered (i : Fin n) : ∃ k : Fin n, i ≠ k ∧ w {i,k} = 1 := by
    let j : Fin ((n+1)/2) := ⟨i.val/2, by have := i.isLt; omega⟩
    have hab : a j ≠ b j := by
      intro h
      have hh := congrArg Fin.val h
      dsimp [b] at hh
      omega
    have habVal : w {a j,b j} = 1 := by
      have hm : {a j,b j} ∈ bank := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      simp [w, hm]
    have hor : i.val = (a j).val ∨ i.val = (b j).val := by
      dsimp [a,b,j]
      have := i.isLt
      omega
    rcases hor with hp | hp
    · rw [Fin.ext hp]
      exact ⟨b j, hab, habVal⟩
    · rw [Fin.ext hp]
      exact ⟨a j, hab.symm, by rw [Finset.pair_comm (b j) (a j)]; exact habVal⟩
  have hw : ok t w := by
    refine ⟨?_, ⟨∅,emptyVal⟩, ?_⟩
    · intro x
      dsimp [w]
      split_ifs <;> omega
    · intro i
      obtain ⟨k,hik,hikVal⟩ := covered i
      have hsub : ({∅, {k}} : Finset (V n)) ⊆ sides i := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [sides, hik]
      have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x => min (w x) (w (insert i x)))
        hsub (by intros; omega)
      unfold quota
      refine le_trans ?_ hs
      simp [emptyVal, singleVal, hikVal]
      omega
  refine ⟨w, hw, le_antisymm ?_ (lower w hw)⟩
  have hsum : (∑ x, w x) ≤ ∑ x : V n, ((if x = ∅ then t else 0) + (if x ∈ bank then 1 else 0)) := by
    apply Finset.sum_le_sum
    intro x _
    dsimp [w]
    split_ifs <;> omega
  rw [Finset.sum_add_distrib] at hsum
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_boole,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id] at hsum
  have hcard := Finset.card_union_le (Finset.univ.image (fun i : Fin n => ({i} : V n)))
    (Finset.univ.image (fun j => ({a j, b j} : V n)))
  have h₁ := Finset.card_image_le (s := Finset.univ) (f := fun i : Fin n => ({i} : V n))
  have h₂ := Finset.card_image_le (s := Finset.univ) (f := fun j => ({a j,b j} : V n))
  simp only [Finset.card_univ, Fintype.card_fin] at h₁ h₂
  change bank.card ≤ _ at hcard
  omega

theorem recorded_statement :
∀ (n t : ℕ), 2 ≤ n → 0 < t →
  let W := Finset (Fin n)
  let admissible := fun (w : W → ℕ) =>
    (∀ x, w x ≤ t) ∧ (∃ x, w x = t) ∧
    ∀ i : Fin n, 2 ≤ ∑ x ∈ (Finset.univ.filter (fun x : W => i ∉ x)),
      min (w x) (w (insert i x))
  let total := fun (w : W → ℕ) => ∑ x, w x
  (∀ w, admissible w → t + n + (n + 1) / 2 ≤ total w) ∧
  (∃ w, admissible w ∧ total w = t + n + (n + 1) / 2) := by
  intro n t hn ht
  exact ⟨fun w hw => lower w hw, upper hn ht⟩

end PEqualNP.Outside.L_lib_1523_aux

theorem PEqualNP.Outside.L_lib_1523 :
∀ (n t : ℕ), 2 ≤ n → 0 < t →
  let W := Finset (Fin n)
  let admissible := fun (w : W → ℕ) =>
    (∀ x, w x ≤ t) ∧ (∃ x, w x = t) ∧
    ∀ i : Fin n, 2 ≤ ∑ x ∈ (Finset.univ.filter (fun x : W => i ∉ x)),
      min (w x) (w (insert i x))
  let total := fun (w : W → ℕ) => ∑ x, w x
  (∀ w, admissible w → t + n + (n + 1) / 2 ≤ total w) ∧
  (∃ w, admissible w ∧ total w = t + n + (n + 1) / 2) :=
  PEqualNP.Outside.L_lib_1523_aux.recorded_statement
