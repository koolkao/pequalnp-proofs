import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25608

private abbrev Pt (m q : ℕ) := Bool × Bool × Fin m × Fin q
private abbrev Vert (m q n : ℕ) := Pt m q ⊕ Fin n

private def turn (s x : Bool) := if s then !x else x

private theorem twice (s x : Bool) : turn s (turn s x) = x := by
  cases s <;> cases x <;> rfl

variable {m q n e : ℕ}

private noncomputable def seen (E : Finset (Vert m q n × Vert m q n))
    (b d : Bool) (i : Fin m) : Finset (Fin q) := by
  classical
  exact Finset.univ.filter fun k => ∃ edge ∈ E,
    edge.1 = Sum.inl (b,d,i,k) ∨ edge.2 = Sum.inl (b,d,i,k)

private def good (E : Finset (Vert m q n × Vert m q n)) (pal : Fin 3 ↪ Fin n)
    (π : Bool → Equiv.Perm (Fin m)) (s : Bool → Fin m → Bool)
    (D : Bool → Fin m → Finset (Fin q)) : Prop :=
  ∃ (v : Pt m q → Bool) (c : Vert m q n → Fin 3),
    (∀ h, c (Sum.inr (pal h)) = h) ∧ (∀ p ∈ E, c p.1 ≠ c p.2) ∧
    (∀ p, c (Sum.inl p) = if v p then (1 : Fin 3) else 0) ∧
    ∀ b i k, k ∉ D b i → v (b,true,π b i,k) = turn (s b i) (v (b,false,i,k))

private noncomputable def bad (L : Bool → Bool → Fin m → Finset (Fin q))
    (w : Bool → Fin m → Fin q → Bool) (b : Bool) (i j : Fin m) (s : Bool) := by
  classical
  exact (L b false i ∩ L b true j).filter fun k => turn s (w b i k) ≠ w b j k

private theorem repair (E : Finset (Vert m q n × Vert m q n)) (pal : Fin 3 ↪ Fin n)
    (w : Bool → Fin m → Fin q → Bool) (c : Vert m q n → Fin 3)
    (hp : ∀ h, c (.inr (pal h)) = h) (hc : ∀ p ∈ E, c p.1 ≠ c p.2)
    (hw : ∀ b d i k, c (.inl (b,d,i,k)) = if w b i k then 1 else 0)
    (π : Bool → Equiv.Perm (Fin m)) (s : Bool → Fin m → Bool) :
    good E pal π s (fun b i => bad (seen E) w b i (π b i) (s b i)) := by
  classical
  let left := fun b i k => if k ∈ seen E b false i then w b i k
    else turn (s b i) (w b (π b i) k)
  let v : Pt m q → Bool := fun (b,d,j,k) => if d then
    (if k ∈ seen E b true j then w b j k else
      turn (s b ((π b).symm j)) (left b ((π b).symm j) k)) else left b j k
  let c' : Vert m q n → Fin 3 := Sum.elim (fun p => if v p then 1 else 0)
    (fun z => c (.inr z))
  have heq (z : Vert m q n) (hz : ∃ p ∈ E, p.1 = z ∨ p.2 = z) : c' z = c z := by
    rcases z with ⟨b,d,i,k⟩ | z
    · have h : k ∈ seen E b d i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
      rw [hw]
      cases d <;> simp [c', v, left, h]
    · rfl
  refine ⟨v, c', hp, ?_, fun _ => rfl, ?_⟩
  · intro p h
    rw [heq _ ⟨p,h,Or.inl rfl⟩, heq _ ⟨p,h,Or.inr rfl⟩]
    exact hc p h
  · intro b i k hk
    by_cases hr : k ∈ seen E b true (π b i)
    · by_cases hl : k ∈ seen E b false i
      · have hh : turn (s b i) (w b i k) = w b (π b i) k := by
          by_contra hn
          exact hk (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hl,hr⟩, hn⟩)
        simp [v, left, hl, hr, hh]
      · simp [v, left, hl, hr, twice]
    · simp [v, hr]

private theorem getWords (E : Finset (Vert m q n × Vert m q n)) (pal : Fin 3 ↪ Fin n)
    (H : ∀ π s D, (∀ b i, (D b i).card ≤ e) → (good E pal π s D ↔ π false = π true)) :
    ∃ w, ∀ b (i j : Fin m), i ≠ j →
      (∀ a, e < (bad (seen E) w b i j a).card) ∨
      (∀ a, e < (bad (seen E) w b j i a).card) := by
  classical
  obtain ⟨v,c,hp,hc,hv,hm⟩ := (H (fun _ => Equiv.refl _) (fun _ _ => false)
    (fun _ _ => ∅) (by simp)).2 rfl
  let w := fun b i k => v (b,false,i,k)
  have hw (b d i k) : c (.inl (b,d,i,k)) = if w b i k then 1 else 0 := by
    rw [hv]
    cases d with
    | false => rfl
    | true => rw [show v (b,true,i,k) = w b i k from hm b i k (by simp)]
  refine ⟨w, ?_⟩
  intro b i j hij
  by_contra! hn
  obtain ⟨⟨a,ha⟩,⟨a',ha'⟩⟩ := hn
  let π := fun d => if d = b then Equiv.swap i j else Equiv.refl _
  let s := fun d k => if d = b ∧ k = i then a else if d = b ∧ k = j then a' else false
  have diag (d k) : (bad (seen E) w d k k false).card ≤ e := by simp [bad, turn]
  have bound (d k) : (bad (seen E) w d k (π d k) (s d k)).card ≤ e := by
    by_cases hd : d = b
    · subst d
      by_cases hi : k = i
      · subst k
        simpa [π, s] using ha
      · by_cases hj : k = j
        · subst k
          simpa [π, s, Ne.symm hij] using ha'
        · simpa [π, s, hi, hj, Equiv.swap_apply_of_ne_of_ne hi hj] using diag b k
    · simpa [π, s, hd] using diag d k
  have eqp := (H π s _ bound).1 (repair E pal w c hp hc hw π s)
  have he := Equiv.congr_fun eqp i
  cases b <;> simp [π] at he <;> exact hij (by first | exact he | exact he.symm)


private noncomputable def small (T : Finset (Fin q)) (r : ℕ) :=
  (Finset.range (r+1)).biUnion (fun a => T.powersetCard a)

private theorem mem_small {T : Finset (Fin q)} {r : ℕ} {u : Finset (Fin q)} :
    u ∈ small T r ↔ u ⊆ T ∧ u.card ≤ r := by
  simp only [small, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
  constructor
  · rintro ⟨a,ha,hu,rfl⟩
    exact ⟨hu, by omega⟩
  · rintro ⟨hu,ha⟩
    exact ⟨_, by omega, hu, rfl⟩

private theorem card_small (T : Finset (Fin q)) (r : ℕ) :
    (small T r).card = ∑ a ∈ Finset.range (r+1), T.card.choose a := by
  unfold small
  rw [Finset.card_biUnion]
  · simp
  · intro a _ b _ hab
    apply Finset.disjoint_left.mpr
    intro z hza hzb
    exact hab ((Finset.mem_powersetCard.mp hza).2.symm.trans (Finset.mem_powersetCard.mp hzb).2)

private def mask (w : Fin q → Bool) (u : Finset (Fin q) × Finset (Fin q)) (k : Fin q) :=
  if k ∈ u.1 ∪ u.2 then !(w k) else w k

private noncomputable def ball (T : Finset (Fin q)) (w : Fin q → Bool) (r : ℕ) :=
  ((small T r) ×ˢ (Finset.univ \ T).powerset).image (mask w)

private theorem err_iff (w : Fin q → Bool) (u : Finset (Fin q) × Finset (Fin q)) (k : Fin q) :
    mask w u k ≠ w k ↔ k ∈ u.1 ∪ u.2 := by
  by_cases h : k ∈ u.1 ∪ u.2 <;> cases ha : w k <;> simp [mask, h, ha]

private theorem card_ball (T : Finset (Fin q)) (w : Fin q → Bool) (r : ℕ) :
    (ball T w r).card = 2^(q-T.card) * ∑ a ∈ Finset.range (r+1), T.card.choose a := by
  unfold ball
  rw [Finset.card_image_of_injOn]
  · simp [Finset.card_product, card_small, Finset.card_sdiff_of_subset (Finset.subset_univ T),
      Nat.mul_comm]
  · intro x hx y hy eqw
    obtain ⟨hx₁,hx₂⟩ := Finset.mem_product.mp hx
    obtain ⟨hy₁,hy₂⟩ := Finset.mem_product.mp hy
    have hxT := (mem_small.mp hx₁).1
    have hyT := (mem_small.mp hy₁).1
    have hxC := Finset.mem_powerset.mp hx₂
    have hyC := Finset.mem_powerset.mp hy₂
    have hu (k) : k ∈ x.1 ∪ x.2 ↔ k ∈ y.1 ∪ y.2 := by
      rw [← err_iff w x, ← err_iff w y, eqw]
    apply Prod.ext <;> apply Finset.ext <;> intro k
    · by_cases hk : k ∈ T
      · have hn (u : Finset (Fin q)) (h : u ⊆ Finset.univ \ T) : k ∉ u :=
          fun hk' => (Finset.mem_sdiff.mp (h hk')).2 hk
        simpa [hn _ hxC, hn _ hyC] using hu k
      · exact iff_of_false (fun h => hk (hxT h)) (fun h => hk (hyT h))
    · by_cases hk : k ∈ T
      · exact iff_of_false (fun h => (Finset.mem_sdiff.mp (hxC h)).2 hk)
          (fun h => (Finset.mem_sdiff.mp (hyC h)).2 hk)
      · simpa [show k ∉ x.1 from fun h => hk (hxT h),
          show k ∉ y.1 from fun h => hk (hyT h)] using hu k

private theorem near_ball {T : Finset (Fin q)} {w z : Fin q → Bool} {r : ℕ}
    (hz : z ∈ ball T w r) : (T.filter (fun k => z k ≠ w k)).card ≤ r := by
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hu
  apply le_trans (Finset.card_le_card (t := u.1) ?_) (mem_small.mp h₁).2
  intro k hk
  obtain ⟨hT,hne⟩ := Finset.mem_filter.mp hk
  rcases Finset.mem_union.mp ((err_iff w u k).mp hne) with h | h
  · exact h
  · exact False.elim ((Finset.mem_sdiff.mp (Finset.mem_powerset.mp h₂ h)).2 hT)

private theorem balls_disjoint {T U : Finset (Fin q)} {w v : Fin q → Bool}
    (hd : e < ((T ∩ U).filter (fun k => w k ≠ v k)).card) :
    Disjoint (ball T w (e/2)) (ball U v (e/2)) := by
  apply Finset.disjoint_left.mpr
  intro z hz hz'
  have h₁ := near_ball hz
  have h₂ := near_ball hz'
  have sub : (T ∩ U).filter (fun k => w k ≠ v k) ⊆
      T.filter (fun k => z k ≠ w k) ∪ U.filter (fun k => z k ≠ v k) := by
    intro k hk
    obtain ⟨h,hne⟩ := Finset.mem_filter.mp hk
    obtain ⟨hT,hU⟩ := Finset.mem_inter.mp h
    by_cases he : z k = w k
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hU, he ▸ hne⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hT, he⟩)
  have h := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  omega

private def used (L : Bool → Bool → Fin m → Finset (Fin q)) (b : Bool) (i : Fin m) :=
  L b false i ∪ L b true i

private theorem hard_size {L : Bool → Bool → Fin m → Finset (Fin q)}
    {w : Bool → Fin m → Fin q → Bool} {b : Bool} {i j : Fin m}
    (hh : ∀ a, e < (bad L w b i j a).card) :
    2*(e+1) ≤ (L b false i ∩ L b true j).card := by
  have dis : Disjoint (bad L w b i j false) (bad L w b i j true) := by
    apply Finset.disjoint_left.mpr
    intro k h h'
    have hf := (Finset.mem_filter.mp h).2
    have ht := (Finset.mem_filter.mp h').2
    cases h₁ : w b i k <;> cases h₂ : w b j k <;> simp_all [turn]
  have hsub : bad L w b i j false ∪ bad L w b i j true ⊆ L b false i ∩ L b true j :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint dis] at hc
  have := hh false
  have := hh true
  omega

private theorem all_size (hm : 2 ≤ m) {L : Bool → Bool → Fin m → Finset (Fin q)}
    {w : Bool → Fin m → Fin q → Bool} {b : Bool}
    (H : ∀ i j, i ≠ j → (∀ a, e < (bad L w b i j a).card) ∨
      (∀ a, e < (bad L w b j i a).card)) (i : Fin m) : 2*(e+1) ≤ (used L b i).card := by
  have hj : ∃ j : Fin m, i ≠ j := by
    by_cases h : i.val = 0
    · exact ⟨⟨1,by omega⟩, fun he => by have := congrArg Fin.val he; simp_all⟩
    · exact ⟨⟨0,by omega⟩, fun he => h (congrArg Fin.val he)⟩
  obtain ⟨j,hj⟩ := hj
  rcases H i j hj with h | h
  · exact (hard_size h).trans (Finset.card_le_card
      (Finset.Subset.trans Finset.inter_subset_left Finset.subset_union_left))
  · exact (hard_size h).trans (Finset.card_le_card
      (Finset.Subset.trans Finset.inter_subset_right Finset.subset_union_right))

private theorem hard_gap {L : Bool → Bool → Fin m → Finset (Fin q)}
    {w : Bool → Fin m → Fin q → Bool} {b : Bool} {i j : Fin m} (u v : Bool)
    (hh : ∀ a, e < (bad L w b i j a).card) :
    e < ((used L b i ∩ used L b j).filter
      (fun k => turn u (w b i k) ≠ turn v (w b j k))).card := by
  apply lt_of_lt_of_le (hh (u != v)) (Finset.card_le_card ?_)
  intro k hk
  obtain ⟨hl,hn⟩ := Finset.mem_filter.mp hk
  obtain ⟨hi,hj⟩ := Finset.mem_inter.mp hl
  refine Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr
    ⟨Finset.mem_union_left _ hi, Finset.mem_union_right _ hj⟩, ?_⟩
  cases u <;> cases v <;> cases ha : w b i k <;> cases hb : w b j k <;> simp_all [turn]

private theorem packing (hm : 2 ≤ m) {L : Bool → Bool → Fin m → Finset (Fin q)}
    {w : Bool → Fin m → Fin q → Bool} {b : Bool}
    (H : ∀ i j, i ≠ j → (∀ a, e < (bad L w b i j a).card) ∨
      (∀ a, e < (bad L w b j i a).card)) :
    (∑ i, 2^(q-(used L b i).card+1) *
      (∑ a ∈ Finset.range (e/2+1), (used L b i).card.choose a)) ≤ 2^q := by
  classical
  let B := fun (x : Fin m × Bool) =>
    ball (used L b x.1) (fun k => turn x.2 (w b x.1 k)) (e/2)
  have dis : (↑(Finset.univ : Finset (Fin m × Bool)) : Set _).PairwiseDisjoint B := by
    rintro ⟨i,u⟩ _ ⟨j,v⟩ _ hn
    by_cases he : i = j
    · subst j
      have huv : u ≠ v := fun h => hn (h ▸ rfl)
      apply balls_disjoint
      have hcard := all_size hm H i
      have hall (k) : turn u (w b i k) ≠ turn v (w b i k) := by
        cases u <;> cases v <;> cases ha : w b i k <;> simp_all [turn]
      simpa [hall] using (show e < (used L b i).card by omega)
    · rcases H i j he with h | h
      · exact balls_disjoint (hard_gap u v h)
      · exact (balls_disjoint (hard_gap v u h)).symm
  have hc := Finset.card_le_univ (Finset.univ.biUnion B)
  rw [Finset.card_biUnion dis, Fintype.sum_prod_type] at hc
  simp [B, card_ball, pow_succ, Nat.add_mul,
    Nat.mul_two] at hc ⊢
  simpa only [two_mul] using hc

private theorem tangent (t q l : ℕ) (ht : t ≤ q) :
    (l+2)*2^q ≤ 2^(q-t+1)*2^l + t*2^q := by
  by_cases h : t ≤ l+1
  · have hd : l+1-t+1 ≤ 2^(l+1-t) := Nat.lt_two_pow_self
    have he : q-t+1+l = (l+1-t)+q := by omega
    rw [← pow_add, he, pow_add, ← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  · exact le_trans (Nat.mul_le_mul_right _ (by omega : l+2 ≤ t)) (Nat.le_add_left _ _)

private theorem log_bound (hm : 2 ≤ m) (t : Fin m → ℕ) (ht : ∀ i, t i ≤ q)
    (hp : (∑ i, 2^(q-t i+1) * (∑ a ∈ Finset.range (e/2+1), (t i).choose a)) ≤ 2^q) :
    m*(1+Nat.log 2 m) ≤ ∑ i, t i := by
  have hk : (∑ i, 2^(q-t i+1)) ≤ 2^q := by
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) hp
    have h := Finset.single_le_sum (f := fun a => (t i).choose a)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega : 0 < e/2+1))
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2^(q-t i+1)) (by simpa using h :
      1 ≤ ∑ a ∈ Finset.range (e/2+1), (t i).choose a)
  let l := Nat.log 2 m
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin m) _ => tangent (t i) q l (ht i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_add_distrib, ← Finset.sum_mul] at hsum
  have hl : 2^l ≤ m := Nat.pow_log_le_self _ (by omega)
  have hprod := Nat.mul_le_mul hk hl
  have hfinal : (m*(1+l))*2^q ≤ (∑ i, t i)*2^q := by
    nlinarith only [hsum, hprod]
  exact Nat.le_of_mul_le_mul_right hfinal (by positivity)


private def tag (p : Vert m q n) : Finset ((_ : Bool) × (_ : Fin m) × Fin q) :=
  match p with
  | .inl (b,_,i,k) => {⟨b,i,k⟩}
  | .inr _ => ∅

private theorem tag_size (p : Vert m q n) : (tag p).card ≤ 1 := by
  rcases p with ⟨b,d,i,k⟩ | z <;> simp [tag]

private theorem edges (E : Finset (Vert m q n × Vert m q n)) :
    (∑ b, ∑ i, (used (seen E) b i).card) ≤ 2*E.card := by
  classical
  let A := Finset.univ.sigma fun (b : Bool) => Finset.univ.sigma fun i => used (seen E) b i
  let F := fun p : Vert m q n × Vert m q n => tag p.1 ∪ tag p.2
  have sub : A ⊆ E.biUnion F := by
    rintro ⟨b,i,k⟩ hk
    have h : k ∈ used (seen E) b i := (Finset.mem_sigma.mp (Finset.mem_sigma.mp hk).2).2
    have aux (d : Bool) (hs : k ∈ seen E b d i) :
        (⟨b,i,k⟩ : (_ : Bool) × (_ : Fin m) × Fin q) ∈ E.biUnion F := by
      obtain ⟨p,hp,he⟩ := (Finset.mem_filter.mp hs).2
      apply Finset.mem_biUnion.mpr
      refine ⟨p,hp,?_⟩
      rcases he with he | he
      · apply Finset.mem_union_left
        simp [he, tag]
      · apply Finset.mem_union_right
        simp [he, tag]
    exact (Finset.mem_union.mp h).elim (aux false) (aux true)
  have h₁ := (Finset.card_le_card sub).trans Finset.card_biUnion_le
  have h₂ : ∑ p ∈ E, (F p).card ≤ ∑ _ ∈ E, 2 := by
    apply Finset.sum_le_sum
    intro p _
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add (tag_size p.1) (tag_size p.2))
  simpa [A, Finset.card_sigma, Nat.mul_comm] using h₁.trans h₂

end PEqualNP.Outside.L_lib_25608

theorem PEqualNP.Outside.L_lib_25608 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (m q e n : Nat), 2 ≤ m →
  let I := Fin m
  let J := Fin q
  let Port := Bool × Bool × I × J
  let V := Port ⊕ Fin n
  let flip := fun (s x : Bool) => if s then !x else x
  ∀ (E : Finset (V × V)) (pal : Fin 3 ↪ Fin n),
    let live := fun (b side : Bool) (i : I) =>
      (Finset.univ : Finset J).filter (fun k =>
        ∃ edge ∈ E, edge.1 = Sum.inl (b,side,i,k) ∨ edge.2 = Sum.inl (b,side,i,k))
    let t := fun b i => (live b false i ∪ live b true i).card
    let ok := fun (π : Bool → Equiv.Perm I) (s : Bool → I → Bool)
        (D : Bool → I → Finset J) =>
      ∃ (v : Port → Bool) (c : V → Fin 3),
        (∀ h, c (Sum.inr (pal h)) = h) ∧ (∀ p ∈ E, c p.1 ≠ c p.2) ∧
        (∀ p, c (Sum.inl p) = if v p then (1 : Fin 3) else 0) ∧
        ∀ b i k, k ∉ D b i → v (b,true,π b i,k) = flip (s b i) (v (b,false,i,k))
    (∀ π s D, (∀ b i, (D b i).card ≤ e) → (ok π s D ↔ π false = π true)) →
    (∀ b : Bool, ∃ w : I → J → Bool,
      let hard := fun i j => ∀ a : Bool,
        e < ((live b false i ∩ live b true j).filter
          (fun k => flip a (w i k) ≠ w j k)).card
      ∀ i j : I, i ≠ j → hard i j ∨ hard j i) ∧
    (∀ b : Bool, (∑ i : I, 2^(q-t b i+1) *
      (∑ a ∈ Finset.range (e/2+1), Nat.choose (t b i) a)) ≤ 2^q) ∧
    m * max (1 + Nat.log 2 m) (2*(e+1)) ≤ E.card := by
  classical
  intro m q e n hm I J Port V flip E pal live t ok H
  have hseen (b d i) : live b d i = PEqualNP.Outside.L_lib_25608.seen E b d i := by
    ext k
    simp only [live, PEqualNP.Outside.L_lib_25608.seen, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  have ht (b i) : t b i = (PEqualNP.Outside.L_lib_25608.used
      (PEqualNP.Outside.L_lib_25608.seen E) b i).card := by
    simp only [t, hseen, PEqualNP.Outside.L_lib_25608.used]
    apply congrArg Finset.card
    ext k
    simp only [Finset.mem_union]
  have hgood (π s D) : PEqualNP.Outside.L_lib_25608.good E pal π s D ↔ ok π s D := by
    unfold PEqualNP.Outside.L_lib_25608.good ok PEqualNP.Outside.L_lib_25608.turn flip
    congr!
  obtain ⟨w,hw⟩ := PEqualNP.Outside.L_lib_25608.getWords E pal (e := e)
    (fun π s D h => (hgood π s D).trans (H π s D h))
  have pack := fun b => PEqualNP.Outside.L_lib_25608.packing hm (hw b)
  refine ⟨?_, ?_, ?_⟩
  · intro b
    refine ⟨w b, ?_⟩
    dsimp only
    simp only [hseen]
    unfold PEqualNP.Outside.L_lib_25608.bad PEqualNP.Outside.L_lib_25608.turn at hw
    unfold flip
    convert! hw b using 1
    congr!
  · simpa only [ht] using pack
  have bound (b : Bool) : m * max (1 + Nat.log 2 m) (2*(e+1)) ≤ ∑ i, t b i := by
    rw [mul_max_of_nonneg _ _ (Nat.zero_le m)]
    apply max_le
    · apply PEqualNP.Outside.L_lib_25608.log_bound hm (t b) (q := q) (e := e) _ (by simpa only [ht] using pack b)
      intro i
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin q)
    · have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
        PEqualNP.Outside.L_lib_25608.all_size hm (hw b) i
      simpa [ht] using h
  have total : (∑ b, ∑ i, t b i) ≤ 2*E.card := by
    simpa only [ht] using PEqualNP.Outside.L_lib_25608.edges E
  rw [Fintype.sum_bool] at total
  have := bound false
  have := bound true
  omega
