import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_850

open Finset

def scale : ℕ := 10000000000

private theorem binom (n t : ℕ) (ht : 0 < t) :
    (n.choose t : ℚ) ≤ (4 * n / t : ℚ)^t := by
  have h := Nat.pow_sub_le_descFactorial (2*t) t
  have h' := Nat.pow_le_pow_left (show t ≤ 2*t + 1 - t by omega) t
  have hlt := h'.trans h
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hlt
  have a := Nat.descFactorial_le_pow n t
  rw [Nat.descFactorial_eq_factorial_mul_choose] at a
  have b := Nat.choose_le_two_pow (2*t) t
  rw [pow_mul] at b
  have b' : (2*t).choose t ≤ 4^t := b
  have d : t^t * n.choose t ≤ 4^t * n^t := calc
    _ ≤ (t.factorial * (2*t).choose t) * n.choose t := Nat.mul_le_mul_right _ hlt
    _ = (2*t).choose t * (t.factorial * n.choose t) := by ring
    _ ≤ _ := Nat.mul_le_mul b' a
  rw [div_pow, le_div_iff₀ (by positivity), mul_pow]
  exact_mod_cast (Nat.mul_comm _ _ ▸ d : n.choose t * t ^ t ≤ 4 ^ t * n ^ t)

private theorem ratioBound (n t : ℕ) (ht : 0 < t) (hn : scale*t ≤ n) :
    (((n+1).choose t : ℕ) : ℚ) * (n.choose (2*t+t/2) : ℚ) *
      (((2*t+t/2 : ℕ) : ℚ) / n)^(4*t) ≤ (1/2 : ℚ)^t := by
  let b := 2*t+t/2
  let d := 3*t-b
  have htb : t ≤ b := by dsimp [b]; omega
  have hb3 : b ≤ 3*t := by dsimp [b]; omega
  have hd : t+b+d = 4*t := by dsimp [d]; omega
  have htd : t ≤ 2*d := by dsimp [b,d]; omega
  have hs : 10000000000*t ≤ n := hn
  have hn0 : 0 < n := by omega
  let x : ℚ := n / t
  have hx : (10000000000 : ℚ) ≤ x := by
    apply (le_div_iff₀ (by positivity)).2
    exact_mod_cast hs
  have hx0 : 0 < x := by linarith
  have htq : (0:ℚ) < t := by exact_mod_cast ht
  have hnq : (0:ℚ) < n := by exact_mod_cast hn0
  have ha : (4*(n+1:ℕ) / t : ℚ) ≤ 8*x := by
    dsimp [x]; push_cast; rw [← mul_div_assoc]; apply div_le_div_of_nonneg_right _ htq.le
    have : (1:ℚ) ≤ n := by exact_mod_cast hn0
    linarith
  have hb : (4*n/b:ℚ) ≤ 4*x := by
    dsimp [x]; rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) htq (by exact_mod_cast htb)
  have hc : (b/n:ℚ) ≤ 3/x := by
    dsimp [x]; rw [div_div_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hnq.le
    exact_mod_cast hb3
  have hp : (2*8*4^3*3^4 : ℚ)^t ≤ x^d := calc
    _ ≤ (100000:ℚ)^t := by gcongr; norm_num
    _ ≤ (100000:ℚ)^(2*d) := pow_le_pow_right₀ (by norm_num) htd
    _ = (10000000000:ℚ)^d := by rw [pow_mul]; norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) hx _
  have hf : (4:ℚ)^b ≤ (4^3:ℚ)^t := by
    rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) hb3
  change _ * (n.choose b : ℚ) * (b/n : ℚ)^(4*t) ≤ _
  calc
    _ ≤ (8*x)^t * (4*x)^b * (3/x)^(4*t) := by
      gcongr
      · exact (binom _ _ ht).trans (pow_le_pow_left₀ (by positivity) ha _)
      · exact (binom _ _ (by omega)).trans (pow_le_pow_left₀ (by positivity) hb _)
    _ ≤ (1/2:ℚ)^t := by
      rw [mul_pow 8 x, mul_pow 4 x, div_pow 3 x, ← mul_div_assoc,
        div_pow 1 (2:ℚ), one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have he : x^(4*t) = x^t*x^b*x^d := by rw [← pow_add, ← pow_add, hd]
      rw [he, one_mul, pow_mul 3]
      calc
        _ = x^t*x^b * (2^t*8^t*4^b*(3^4)^t) := by ring
        _ ≤ x^t*x^b * ((2*8*4^3*3^4)^t) := by
          simp only [mul_pow]; gcongr
        _ ≤ _ := by gcongr

private def box {n : ℕ} (A : Finset (Fin (n+1))) (B : Finset (Fin n)) :=
  Fintype.piFinset fun i : Fin (n+1) =>
    if i ∈ A then Fintype.piFinset (fun _ : Fin 4 => B) else univ

private theorem boxCard {n : ℕ} (A : Finset (Fin (n+1))) (B : Finset (Fin n)) :
    (box A B).card = B.card^(4*A.card)*n^(4*(n+1-A.card)) := by
  classical
  simp only [box, Fintype.card_piFinset, apply_ite Finset.card, prod_const,
    card_univ, Fintype.card_fin, Fintype.card_fun, Finset.prod_ite]
  have hh : (univ.filter fun i => i ∉ A) = Aᶜ := by ext; simp
  simp [hh, card_compl, ← pow_mul]

private def bad {n : ℕ} (t : ℕ) :=
  ((univ : Finset (Fin (n+1))).powersetCard t).biUnion fun A =>
    ((univ : Finset (Fin n)).powersetCard (2*t+t/2)).biUnion fun B => box A B

private theorem badCard {n t : ℕ} :
    (bad (n := n) t).card ≤ (n+1).choose t * n.choose (2*t+t/2) *
      ((2*t+t/2)^(4*t)*n^(4*(n+1-t))) := by
  classical
  let b := 2*t+t/2
  let c := b^(4*t)*n^(4*(n+1-t))
  calc
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _A ∈ (univ : Finset (Fin (n+1))).powersetCard t, n.choose b * c := by
      apply sum_le_sum
      intro A hA
      calc
        _ ≤ _ := card_biUnion_le
        _ = ∑ _B ∈ (univ : Finset (Fin n)).powersetCard b, c := by
          apply sum_congr rfl
          intro B hB
          rw [boxCard, (mem_powersetCard.mp hA).2, (mem_powersetCard.mp hB).2]
        _ = _ := by simp
    _ = _ := by simp [b,c,Nat.mul_assoc]

private theorem graphExists (n s : ℕ) (hs : scale*s ≤ n) (hn : 4 ≤ n) :
    ∃ g : Fin (n+1) → Fin 4 → Fin n, ∀ A : Finset (Fin (n+1)),
      0 < A.card → A.card ≤ s →
      2*A.card+A.card/2 < (A.biUnion (fun i => univ.image (g i))).card := by
  classical
  let allBad := (range s).biUnion fun j => bad (n := n) (j+1)
  let N : ℕ := n^(4*(n+1))
  have hN : (0:ℚ) < N := by dsimp [N]; positivity
  have bd (j : ℕ) (hj : j < s) :
      ((bad (n := n) (j+1)).card : ℚ) ≤ (1/2:ℚ)^(j+1) * N := by
    let t := j+1
    let b := 2*t+t/2
    have ht : scale*t ≤ n := (Nat.mul_le_mul_left _ (show t ≤ s by omega)).trans hs
    have hsl : 4*t + 4*(n+1-t) = 4*(n+1) := by
      change 10000000000*t ≤ n at ht; omega
    have r := ratioBound n t (by dsimp [t]; omega) ht
    have ex : (N:ℚ) = (n:ℚ)^(4*t) * (n:ℚ)^(4*(n+1-t)) := by
      rw [← pow_add, hsl]; simp [N]
    have hnq : (0:ℚ) < n := by positivity
    calc
      _ ≤ (((n+1).choose t : ℕ):ℚ) * (n.choose b : ℚ) *
          ((b:ℚ)^(4*t)*(n:ℚ)^(4*(n+1-t))) := by exact_mod_cast badCard
      _ = ((((n+1).choose t : ℕ):ℚ) * (n.choose b : ℚ) * ((b:ℚ)/n)^(4*t)) * N := by
        rw [ex, div_pow]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right r hN.le
  have small : (allBad.card : ℚ) < N := calc
    _ ≤ ((∑ j ∈ range s, (bad (n := n) (j+1)).card : ℕ) : ℚ) := by
      exact_mod_cast (card_biUnion_le (s := range s) (t := fun j => bad (n := n) (j+1)))
    _ ≤ ∑ j ∈ range s, ((1/2:ℚ)^(j+1) * N) := by
      push_cast; exact sum_le_sum fun j hj => bd j (mem_range.mp hj)
    _ < _ := by
      simp only [pow_succ, mul_assoc, ← sum_mul]
      have hg := geom_sum_mul_neg (1/2:ℚ) s
      have hp : (0:ℚ) < (1/2:ℚ)^s := by positivity
      have hsum : (∑ j ∈ range s, (1/2:ℚ)^j) * (1/2) < 1 := by linarith
      rw [← mul_assoc]; simpa using (mul_lt_mul_of_pos_right hsum hN)
  have ne : allBad ≠ univ := by
    intro he
    rw [he] at small
    simp [N, ← pow_mul] at small
  obtain ⟨g, -, hg⟩ := Finset.exists_of_ssubset (Finset.ssubset_univ_iff.mpr ne)
  refine ⟨g, fun A ha hle => ?_⟩
  by_contra! h
  have hB : 2*A.card + A.card/2 ≤ Fintype.card (Fin n) := by
    simp only [Fintype.card_fin]; change 10000000000*s ≤ n at hs; omega
  obtain ⟨B, hAB, hcard⟩ := exists_superset_card_eq h hB
  apply hg
  refine mem_biUnion.mpr ⟨A.card-1, mem_range.mpr (by omega), ?_⟩
  rw [Nat.sub_add_cancel (by omega : 1 ≤ A.card)]
  refine mem_biUnion.mpr ⟨A, mem_powersetCard.mpr ⟨subset_univ _, rfl⟩, ?_⟩
  refine mem_biUnion.mpr ⟨B, mem_powersetCard.mpr ⟨subset_univ _, hcard⟩, ?_⟩
  apply Fintype.mem_piFinset.mpr
  intro i
  split_ifs with hi
  · apply Fintype.mem_piFinset.mpr
    intro u
    exact hAB (mem_biUnion.mpr ⟨i, hi, mem_image_of_mem _ (mem_univ u)⟩)
  · exact mem_univ _

def neighbors {k n : ℕ} (h : Fin k → Fin 4 → Fin n) (i : Fin k) :=
  univ.image (h i)

private theorem privateHole {k n : ℕ} (h : Fin k → Fin 4 → Fin n)
    (S : Finset (Fin k)) (T : Finset (Fin n))
    (hG : 2*S.card+S.card/2 < (S.biUnion (neighbors h)).card)
    (hT : T.card ≤ S.card) :
    ∃ j, j ∉ T ∧ ∃ i ∈ S, j ∈ neighbors h i ∧
      ∀ i' ∈ S, j ∈ neighbors h i' → i' = i := by
  classical
  let V := S.biUnion (neighbors h)
  let F (j : Fin n) := S.filter fun i => j ∈ neighbors h i
  have hf : ∑ j ∈ V, (F j).card ≤ 4*S.card := calc
    _ = ∑ j ∈ V, ∑ i ∈ S, if j ∈ neighbors h i then 1 else 0 := by simp [F]
    _ = ∑ i ∈ S, ∑ j ∈ V, if j ∈ neighbors h i then 1 else 0 := sum_comm
    _ ≤ ∑ _i ∈ S, 4 := by
      apply sum_le_sum
      intro i _
      simp only [sum_boole]
      have inc : (V.filter (fun j => j ∈ neighbors h i)) ⊆ neighbors h i :=
        fun j hj => (mem_filter.mp hj).2
      exact (card_le_card inc).trans (card_image_le.trans (by simp))
    _ = _ := by simp [Nat.mul_comm]
  by_contra! hfails
  have two (j) (hj : j ∈ V) : 2 ≤ (F j).card + (if j ∈ T then 1 else 0) := by
    obtain ⟨i, hi, hji⟩ := mem_biUnion.mp hj
    have hiF : i ∈ F j := mem_filter.mpr ⟨hi,hji⟩
    have hpos := card_pos.mpr ⟨i, hiF⟩
    split_ifs with ht
    · omega
    · obtain ⟨i', hi', hj', hne⟩ := hfails j ht i hi hji
      have hsub : ({i, i'} : Finset (Fin k)) ⊆ F j :=
        insert_subset hiF (singleton_subset_iff.mpr (mem_filter.mpr ⟨hi',hj'⟩))
      have H := card_le_card hsub
      simpa [hne.symm] using H
  have tot := sum_le_sum two
  simp only [sum_const, smul_eq_mul, sum_add_distrib, sum_boole] at tot
  have hc : (V.filter (fun j => j ∈ T)).card ≤ T.card :=
    card_le_card fun j hj => (mem_filter.mp hj).2
  norm_cast at tot
  change 2*S.card + S.card/2 < V.card at hG
  omega

private theorem holesExist (n s : ℕ) (hs : scale*s ≤ n) (hn : 4 ≤ n) :
    ∃ h : Fin (n+1) → Fin 4 → Fin n, (∀ i, Function.Injective (h i)) ∧
      ∀ S : Finset (Fin (n+1)), 0 < S.card → S.card ≤ s →
        ∀ T : Finset (Fin n), T.card ≤ S.card →
          ∃ j, j ∉ T ∧ ∃ i ∈ S, j ∈ neighbors h i ∧
            ∀ i' ∈ S, j ∈ neighbors h i' → i' = i := by
  classical
  obtain ⟨g, hg⟩ := graphExists n s hs hn
  have big (i) : ∃ B : Finset (Fin n), neighbors g i ⊆ B ∧ B.card = 4 :=
    exists_superset_card_eq (card_image_le.trans (by simp)) (by simpa using hn)
  choose B hsub hcard using big
  let e (i) : Fin 4 ≃ B i := (Fintype.equivFinOfCardEq (by simpa using hcard i)).symm
  let h i (u : Fin 4) : Fin n := (e i u).val
  refine ⟨h, fun i => Subtype.val_injective.comp (e i).injective, ?_⟩
  intro S hp hs' T hT
  apply privateHole h S T _ hT
  apply (hg S hp hs').trans_le
  apply card_le_card
  intro j hj
  obtain ⟨i, hi, hji⟩ := mem_biUnion.mp hj
  let v : B i := ⟨j, hsub i hji⟩
  exact mem_biUnion.mpr ⟨i, hi, mem_image.mpr ⟨(e i).symm v, mem_univ _,
    congrArg Subtype.val ((e i).apply_symm_apply v)⟩⟩

abbrev Owner (k n : ℕ) := Fin n → Fin k
abbrev Field := ZMod 2

def missed {k n : ℕ} (h : Fin k → Fin 4 → Fin n) (y : Owner k n) (i : Fin k) :=
  ∀ j ∈ neighbors h i, y j ≠ i

noncomputable def mass {k n : ℕ} (h : Fin k → Fin 4 → Fin n)
    (S : Finset (Fin k)) (f : Owner k n → Field) : Field := by
  classical
  exact ∑ y, if ∀ i ∈ S, missed h y i then f y else 0

noncomputable def test {k n : ℕ} (h : Fin k → Fin 4 → Fin n)
    (s : ℕ) (f : Owner k n → Field) : Field :=
  ∑ S ∈ (univ : Finset (Fin k)).powerset, if S.card ≤ s then mass h S f else 0

def localOn {k n : ℕ} (T : Finset (Fin n)) (f : Owner k n → Field) :=
  ∀ y y', (∀ j ∈ T, y j = y' j) → f y = f y'

private theorem omitSum {k : ℕ} (hk : (k : Field) = 1) (i : Fin k) (c : Field) :
    (∑ a : Fin k, if a ≠ i then c else 0) = 0 := by
  classical
  have eqn (a : Fin k) : (if a ≠ i then c else 0) = c - (if a = i then c else 0) := by
    split_ifs <;> simp_all
  simp [eqn, sum_sub_distrib, hk, nsmul_eq_mul]

private theorem massZero {k n : ℕ} (h : Fin k → Fin 4 → Fin n) (hk : (k : Field) = 1)
    (S : Finset (Fin k)) (T : Finset (Fin n)) (f : Owner k n → Field)
    (hlocal : localOn T f) (j : Fin n) (ht : j ∉ T) (i : Fin k)
    (hi : i ∈ S) (hj : j ∈ neighbors h i)
    (hu : ∀ p ∈ S, j ∈ neighbors h p → p = i) : mass h S f = 0 := by
  classical
  let e := Equiv.piSplitAt j (fun _ : Fin n => Fin k)
  unfold mass
  rw [← e.symm.sum_comp, Fintype.sum_prod_type_right]
  apply sum_eq_zero
  intro z _
  let y (a : Fin k) := e.symm (a,z)
  have same (a b : Fin k) (v : Fin n) (hv : v ≠ j) : y a v = y b v := by
    simp [y, e, Equiv.piSplitAt_symm_apply, hv]
  have atj (a : Fin k) : y a j = a := by simp [y,e,Equiv.piSplitAt_symm_apply]
  let P := ∀ p ∈ S, ∀ v ∈ neighbors h p, v ≠ j → y i v ≠ p
  have he (a : Fin k) : (∀ p ∈ S, missed h (y a) p) ↔ (a ≠ i ∧ P) := by
    constructor
    · intro H
      refine ⟨fun ha => H i hi j hj ((atj a).trans ha), ?_⟩
      intro p hp v hv hvj
      rw [same i a v hvj]
      exact H p hp v hv
    · rintro ⟨ha, H⟩ p hp v hv
      by_cases hvj : v = j
      · subst v
        rwa [atj, hu p hp hv]
      · rw [same a i v hvj]
        exact H p hp v hv hvj
  have val (a : Fin k) : f (y a) = f (y i) :=
    hlocal _ _ fun v hv => same _ _ _ fun heq => ht (heq ▸ hv)
  change (∑ a : Fin k, if ∀ p ∈ S, missed h (y a) p then f (y a) else 0) = 0
  by_cases hP : P
  · simpa only [he, hP, and_true, val] using (omitSum hk i (f (y i)))
  · simp [he, hP]

def expands {k n : ℕ} (h : Fin k → Fin 4 → Fin n) (s : ℕ) :=
  ∀ S : Finset (Fin k), 0 < S.card → S.card ≤ s →
    ∀ T : Finset (Fin n), T.card ≤ S.card →
      ∃ j, j ∉ T ∧ ∃ i ∈ S, j ∈ neighbors h i ∧
        ∀ i' ∈ S, j ∈ neighbors h i' → i' = i

private theorem vanish {k n s : ℕ} (h : Fin k → Fin 4 → Fin n) (hk : (k : Field) = 1)
    (hG : expands h s) (S : Finset (Fin k)) (hp : 0 < S.card) (hs : S.card ≤ s)
    (T : Finset (Fin n)) (hT : T.card ≤ S.card) (f) (hf : localOn T f) :
    mass h S f = 0 := by
  obtain ⟨j, ht, i, hi, hj, hu⟩ := hG S hp hs T hT
  exact massZero h hk S T f hf j ht i hi hj hu

private theorem unitTest {k n s : ℕ} (h : Fin k → Fin 4 → Fin n) (hk : (k : Field) = 1)
    (hG : expands h s) : test h s (fun _ => 1) = 1 := by
  classical
  unfold test
  rw [sum_eq_single (∅ : Finset (Fin k))]
  · simp [mass, hk, nsmul_eq_mul]
  · intro S _ hne
    split_ifs with hle
    · exact vanish h hk hG S (card_pos.mpr (nonempty_iff_ne_empty.mpr hne)) hle ∅
        (by simp) _ (fun _ _ _ => rfl)
    · rfl
  · simp

private theorem killed {k n s : ℕ} (h : Fin k → Fin 4 → Fin n) (hk : (k : Field) = 1)
    (hG : expands h s) (hs : 0 < s) (T : Finset (Fin n)) (ht : T.card ≤ s)
    (f : Owner k n → Field) (hf : localOn T f) (i : Fin k)
    (hz : ∀ y, ¬missed h y i → f y = 0) : test h s f = 0 := by
  classical
  have ins (S : Finset (Fin k)) : mass h (insert i S) f = mass h S f := by
    unfold mass
    apply sum_congr rfl
    intro y _
    by_cases hy : missed h y i
    · simp [hy]
    · simp [hy, hz y hy]
  let V := (univ : Finset (Fin k)).erase i
  have hi : i ∉ V := notMem_erase _ _
  have he : insert i V = univ := insert_erase (mem_univ _)
  unfold test
  rw [← he, sum_powerset_insert hi, ← sum_add_distrib]
  apply sum_eq_zero
  intro S hS
  have his : i ∉ S := fun hh => hi ((mem_powerset.mp hS) hh)
  rw [card_insert_of_notMem his, ins]
  rcases lt_trichotomy S.card s with hlt | heq | hgt
  · simp [hlt.le, Nat.succ_le_of_lt hlt, CharTwo.add_self_eq_zero]
  · have hz' := vanish h hk hG S (by omega) heq.le T (by omega) f hf
    simp [hz']
  · simp [show ¬S.card ≤ s by omega, show ¬S.card+1 ≤ s by omega]

private theorem testAdd {k n : ℕ} (h : Fin k → Fin 4 → Fin n) (s : ℕ)
    (f g : Owner k n → Field) :
    test h s (fun y => f y + g y) = test h s f + test h s g := by
  classical
  unfold test mass
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro S _
  split_ifs with hs
  · rw [← sum_add_distrib]
    apply sum_congr rfl
    intro y _
    split_ifs <;> simp
  · simp

private theorem testSum {k n : ℕ} (h : Fin k → Fin 4 → Fin n) (s : ℕ)
    {α : Type} (Q : Finset α) (f : α → Owner k n → Field) :
    test h s (fun y => ∑ a ∈ Q, f a y) = ∑ a ∈ Q, test h s (f a) := by
  classical
  induction Q using Finset.induction_on with
  | empty => simp [test, mass]
  | insert a Q ha ih => simp only [sum_insert ha, testAdd, ih]

noncomputable def pick (p : Fin 4 → Prop) : Fin 4 := by
  classical
  exact if hp : ∃ u, p u then hp.choose else 0

private theorem pick_spec (p : Fin 4 → Prop) (hp : ∃ u, p u) : p (pick p) := by
  classical
  simpa [pick, hp] using hp.choose_spec

noncomputable def slot {k n : ℕ} (h : Fin k → Fin 4 → Fin n)
    (y : Owner k n) (i : Fin k) : Fin 4 := pick fun u => y (h i u) = i

private theorem slot_owns {k n : ℕ} (h : Fin k → Fin 4 → Fin n)
    (y : Owner k n) (i : Fin k) (hp : ¬missed h y i) : y (h i (slot h y i)) = i := by
  classical
  unfold missed at hp
  push Not at hp
  obtain ⟨j, hj, hji⟩ := hp
  obtain ⟨u, -, rfl⟩ := mem_image.mp hj
  exact pick_spec (fun a => y (h i a) = i) ⟨u,hji⟩

private theorem slot_congr {k n : ℕ} (h : Fin k → Fin 4 → Fin n)
    (y y' : Owner k n) (i : Fin k) (ha : ∀ j ∈ neighbors h i, y j = y' j) :
    slot h y i = slot h y' i := by
  unfold slot
  apply congrArg pick
  funext u
  rw [ha _ (mem_image_of_mem _ (mem_univ u))]

def bit (u : Fin 4) (b : Fin 2) :=
  if b = 0 then decide ((u : ℕ) % 2 = 1) else decide (2 ≤ (u : ℕ))

private theorem bit_inj (u u' : Fin 4)
    (h0 : bit u 0 = bit u' 0) (h1 : bit u 1 = bit u' 1) : u = u' := by
  revert h0 h1
  fin_cases u <;> fin_cases u' <;> decide

abbrev Cube (k : ℕ) := Fin k × Fin 2 → Option Bool

def bits {k : ℕ} (ρ : Cube k) := univ.filter fun v => ρ v ≠ none

def scope {k n : ℕ} (h : Fin k → Fin 4 → Fin n) (ρ : Cube k) :=
  (bits ρ).biUnion fun v => neighbors h v.1

private theorem scopeCard {k n : ℕ} (h : Fin k → Fin 4 → Fin n) (ρ : Cube k) :
    (scope h ρ).card ≤ 4 * (bits ρ).card := calc
  _ ≤ _ := card_biUnion_le
  _ ≤ ∑ _v ∈ bits ρ, 4 := by
    apply sum_le_sum
    intro v _
    exact card_image_le.trans (by simp)
  _ = _ := by simp [Nat.mul_comm]

noncomputable def point {k n : ℕ} (h : Fin k → Fin 4 → Fin n) (y : Owner k n)
    (v : Fin k × Fin 2) := bit (slot h y v.1) v.2

def fits {k : ℕ} (ρ : Cube k) (z : Fin k × Fin 2 → Bool) :=
  ∀ v, ρ v = none ∨ ρ v = some (z v)

private theorem scope_local {k n : ℕ} (h : Fin k → Fin 4 → Fin n) (ρ : Cube k)
    (y y' : Owner k n) (he : ∀ j ∈ scope h ρ, y j = y' j) :
    fits ρ (point h y) ↔ fits ρ (point h y') := by
  have heq (v : Fin k × Fin 2) (hv : ρ v ≠ none) : point h y v = point h y' v := by
    apply congrArg (fun u => bit u v.2)
    apply slot_congr
    intro j hj
    exact he _ (mem_biUnion.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hv⟩, hj⟩)
  constructor <;> intro hv v <;> by_cases hn : ρ v = none
  · exact Or.inl hn
  · rw [← heq v hn]
    exact hv v
  · exact Or.inl hn
  · rw [heq v hn]
    exact hv v

private theorem fixed_slot {k n : ℕ} (h : Fin k → Fin 4 → Fin n) (ρ : Cube k)
    (y : Owner k n) (hy : fits ρ (point h y)) (i : Fin k) (u : Fin 4)
    (hx : ρ (i,0) = some (bit u 0)) (hz : ρ (i,1) = some (bit u 1)) :
    slot h y i = u := by
  apply bit_inj
  · have H := hy (i,0)
    rw [hx] at H
    exact (Option.some.inj (H.resolve_left (by simp))).symm
  · have H := hy (i,1)
    rw [hz] at H
    exact (Option.some.inj (H.resolve_left (by simp))).symm

noncomputable def cubeVal {k n : ℕ} (h : Fin k → Fin 4 → Fin n) (ρ : Cube k)
    (y : Owner k n) : Field := by
  classical
  exact if fits ρ (point h y) then 1 else 0

private theorem cubeZero {k n s : ℕ} (h : Fin k → Fin 4 → Fin n) (hk : (k : Field) = 1)
    (hG : expands h s) (hs : 0 < s) (ρ : Cube k) (hw : 4*(bits ρ).card ≤ s)
    (i i' : Fin k) (u u' : Fin 4) (hne : i ≠ i') (hc : h i u = h i' u')
    (hx : ρ (i, 0) = some (bit u 0)) (hz : ρ (i, 1) = some (bit u 1))
    (hx' : ρ (i', 0) = some (bit u' 0)) (hz' : ρ (i', 1) = some (bit u' 1)) :
    test h s (cubeVal h ρ) = 0 := by
  classical
  let T := scope h ρ
  have hT : T.card ≤ s := (scopeCard h ρ).trans hw
  have hmiss (y y' : Owner k n) (he : ∀ j ∈ T, y j = y' j) :
      missed h y i ↔ missed h y' i := by
    have HE (j) (hj : j ∈ neighbors h i) : y j = y' j := by
      apply he
      exact mem_biUnion.mpr ⟨(i,0), mem_filter.mpr ⟨mem_univ _, by simp [hx]⟩, hj⟩
    constructor
    · intro hy j hj
      rw [← HE j hj]
      exact hy j hj
    · intro hy j hj
      rw [HE j hj]
      exact hy j hj
  let f := fun y => if missed h y i then cubeVal h ρ y else 0
  let g := fun y => if missed h y i then 0 else cubeVal h ρ y
  have decomp : cubeVal h ρ = fun y => f y + g y := by
    funext y
    by_cases hm : missed h y i <;> simp [f,g,hm]
  have vf : localOn T f := by
    intro y y' he
    simp only [f,cubeVal,hmiss y y' he,scope_local h ρ y y' he]
  have vg : localOn T g := by
    intro y y' he
    simp only [g,cubeVal,hmiss y y' he,scope_local h ρ y y' he]
  have zf := killed h hk hG hs T hT f vf i (by intro y hy; simp [f,hy])
  have zg : test h s g = 0 := by
    apply killed h hk hG hs T hT g vg i'
    intro y hy'
    by_cases hy : missed h y i
    · simp [g, hy]
    · have impossible : ¬fits ρ (point h y) := by
        intro fit
        have H := slot_owns h y i hy
        have H' := slot_owns h y i' hy'
        rw [fixed_slot h ρ y fit i u hx hz, hc] at H
        rw [fixed_slot h ρ y fit i' u' hx' hz'] at H'
        exact hne (H.symm.trans H')
      simp [g,hy,cubeVal,impossible]
  rw [decomp, testAdd, zf, zg, zero_add]

private theorem oddSum {k n : ℕ} (h : Fin k → Fin 4 → Fin n) (Q : Finset (Cube k))
    (y : Owner k n) (hQ : Odd (Q.filter fun ρ => ∀ v : Fin k × Fin 2,
      ρ v = none ∨ ρ v = some (point h y v)).card) :
    ∑ ρ ∈ Q, cubeVal h ρ y = 1 := by
  let dec (ρ : Cube k) : Decidable (∀ v : Fin k × Fin 2,
      ρ v = none ∨ ρ v = some (point h y v)) := inferInstance
  classical
  obtain ⟨a,ha⟩ := hQ
  simp only [cubeVal, sum_boole]
  have eqc : (Q.filter fun ρ => fits ρ (point h y)).card = 2*a+1 := by
    refine Eq.trans (congrArg Finset.card ?_) ha
    exact @Finset.filter_congr_decidable _ Q (fun ρ => fits ρ (point h y)) _ dec
  rw [eqc]
  push_cast
  have htwo : (2 : Field) = 0 := by decide
  rw [htwo, zero_mul, zero_add]

end PEqualNP.Outside.L_clb_850

theorem PEqualNP.Outside.L_clb_850 : ∃ D : ℕ, 1 ≤ D ∧ ∀ k0 : ℕ, ∃ k : ℕ, k0 ≤ k ∧
  ∃ holes : Fin k → Fin 4 → Fin (k - 1),
    (∀ i : Fin k, Function.Injective (holes i)) ∧
    ¬ ∃ Q : Finset (Fin k × Fin 2 → Option Bool),
      (∀ ρ ∈ Q,
        (Finset.univ.filter (fun v : Fin k × Fin 2 => ρ v ≠ none)).card * D ≤ k ∧
        ∃ (i i' : Fin k) (u u' : Fin 4), i ≠ i' ∧ holes i u = holes i' u' ∧
          ρ (i, 0) = some (decide ((u : ℕ) % 2 = 1)) ∧
          ρ (i, 1) = some (decide (2 ≤ (u : ℕ))) ∧
          ρ (i', 0) = some (decide ((u' : ℕ) % 2 = 1)) ∧
          ρ (i', 1) = some (decide (2 ≤ (u' : ℕ)))) ∧
      ∀ z : Fin k × Fin 2 → Bool,
        Odd (Q.filter (fun ρ => ∀ v : Fin k × Fin 2, ρ v = none ∨ ρ v = some (z v))).card := by
  classical
  refine ⟨80000000000, by decide, ?_⟩
  intro k0
  let s := k0+1
  obtain ⟨n, hnval⟩ : ∃ n : ℕ, n = 20000000000*s := ⟨_, rfl⟩
  have hs : 0 < s := Nat.succ_pos _
  have hn : 4 ≤ n := by omega
  obtain ⟨h, hi, he⟩ := PEqualNP.Outside.L_clb_850.holesExist n s
    (by change 10000000000*s ≤ n; omega) hn
  refine ⟨n+1, by dsimp [s] at hnval; omega, h, hi, ?_⟩
  rintro ⟨Q, hQ, hodd⟩
  have hk : ((n+1 : ℕ) : ZMod 2) = 1 := by
    rw [hnval]
    push_cast
    have hzero : (20000000000 : ZMod 2) = 0 := by decide
    rw [hzero, zero_mul, zero_add]
  have hz (ρ) (hr : ρ ∈ Q) :
      PEqualNP.Outside.L_clb_850.test h s (PEqualNP.Outside.L_clb_850.cubeVal h ρ) = 0 := by
    obtain ⟨hw, i, i', u, u', hne, hc, hx, hb, hx', hb'⟩ := hQ ρ hr
    apply PEqualNP.Outside.L_clb_850.cubeZero h hk he hs ρ _ i i' u u' hne hc
    · simpa [PEqualNP.Outside.L_clb_850.bit] using hx
    · simpa [PEqualNP.Outside.L_clb_850.bit] using hb
    · simpa [PEqualNP.Outside.L_clb_850.bit] using hx'
    · simpa [PEqualNP.Outside.L_clb_850.bit] using hb'
    · change (PEqualNP.Outside.L_clb_850.bits ρ).card * 80000000000 ≤ n+1 at hw
      omega
  have hone : (fun y => ∑ ρ ∈ Q, PEqualNP.Outside.L_clb_850.cubeVal h ρ y) = fun _ => 1 := by
    funext y
    exact PEqualNP.Outside.L_clb_850.oddSum h Q y (hodd (PEqualNP.Outside.L_clb_850.point h y))
  have H := PEqualNP.Outside.L_clb_850.testSum h s Q (PEqualNP.Outside.L_clb_850.cubeVal h)
  rw [hone, PEqualNP.Outside.L_clb_850.unitTest h hk he, Finset.sum_eq_zero hz] at H
  exact one_ne_zero H
