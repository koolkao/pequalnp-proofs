import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_861

open Finset
open scoped BigOperators

variable {I A T : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

def cube (U : Finset I) (x : I → A) : Finset (I → A) :=
  Fintype.piFinset fun i => if i ∈ U then univ else {x i}

omit [DecidableEq A] in
theorem in_cube {U : Finset I} {x y : I → A} :
    y ∈ cube U x ↔ ∀ i ∉ U, y i = x i := by
  simp only [cube,Fintype.mem_piFinset]
  constructor
  · intro h i hi; simpa [hi] using h i
  · intro h i; by_cases hi : i ∈ U <;> simp [hi,h]

omit [DecidableEq A] in
theorem card_cube (U : Finset I) (x : I → A) :
    (cube U x).card = (Fintype.card A)^U.card := by
  simp [cube,Fintype.card_piFinset,apply_ite,prod_ite_mem]

def box (B : I → Finset A) := Fintype.piFinset B

def support (B : I → Finset A) : Finset I := univ.filter fun i => B i ≠ univ

theorem box_congr {B : I → Finset A} {x y : I → A} (hx : x ∈ box B)
    (hy : ∀ i ∈ support B, y i = x i) : y ∈ box B := by
  apply Fintype.mem_piFinset.mpr
  intro i
  by_cases h : B i = univ
  · simp [h]
  · rw [hy i (by simpa [support] using h)]
    exact Fintype.mem_piFinset.mp hx i

theorem reject_bound (R : Finset (I → A)) (W : ℕ) (q : ℕ) (hq : Fintype.card A = q)
    (hqpos : 1 ≤ q)
    (H : ∀ (U : Finset I) (x : I → A), U.Nonempty →
      ∃ (D : Finset I) (z : I → A), D ⊆ U ∧ D.card ≤ W ∧ z ∈ cube U x ∧
        Disjoint (cube (U \ D) z) R)
    (t : ℕ) (U : Finset I) (x : I → A) (hu : W*t ≤ U.card) (hw : 0 < W) :
    ((cube U x ∩ R).card : ℝ) ≤ (q : ℝ)^U.card * (1 - 1/(q:ℝ)^W)^t := by
  classical
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hqpos
  have hn : 0 ≤ 1 - 1/(q:ℝ)^W := by
    have h1 := one_le_pow₀ hq' (n := W)
    exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr h1)
  induction t generalizing U x with
  | zero =>
    simpa [card_cube,hq] using (Nat.cast_le (α := ℝ)).mpr (card_le_card (inter_subset_left (s₁ := cube U x) (s₂ := R)))
  | succ t ih =>
    have hu' : U.Nonempty := card_pos.mp (by rw [Nat.mul_succ] at hu; omega)
    obtain ⟨D,z,hD,hd,hz,hdis⟩ := H U x hu'
    let V := U \ D
    have hcard : V.card + D.card = U.card := card_sdiff_add_card_eq_card hD
    have hv : W*t ≤ V.card := by rw [Nat.mul_succ] at hu; omega
    let index := cube D x
    let mix := fun (a : I → A) i => if i ∈ D then a i else x i
    let a0 := mix z
    have ha0 : a0 ∈ index := in_cube.mpr fun i hi => by simp [a0,mix,hi]
    have hsub : cube U x ∩ R ⊆ (index.erase a0).biUnion (fun a => cube V a ∩ R) := by
      intro y hy
      obtain ⟨hy,hr⟩ := mem_inter.mp hy
      let a := mix y
      have ha : a ∈ index := in_cube.mpr fun i hi => by simp [a,mix,hi]
      have hya : y ∈ cube V a := by
        apply in_cube.mpr
        intro i hi
        by_cases h : i ∈ D
        · simp [a,mix,h]
        · exact (in_cube.mp hy i (fun hu => hi (mem_sdiff.mpr ⟨hu,h⟩))).trans (by simp [a,mix,h])
      have hne : a ≠ a0 := by
        intro he
        refine (disjoint_left.mp hdis) ?_ hr
        apply in_cube.mpr
        intro i hi
        by_cases hh : i ∈ D
        · simpa [a,a0,mix,hh] using congrFun he i
        · have out := fun (hu : i ∈ U) => hi (mem_sdiff.mpr ⟨hu,hh⟩)
          exact (in_cube.mp hy i out).trans (in_cube.mp hz i out).symm
      exact mem_biUnion.mpr ⟨a,mem_erase.mpr ⟨hne,ha⟩,mem_inter.mpr ⟨hya,hr⟩⟩
    have Hcard : ((index.erase a0).card : ℝ) = (q:ℝ)^D.card - 1 := by
      have hh := card_erase_add_one ha0
      change (index.erase a0).card + 1 = (cube D x).card at hh
      rw [card_cube,hq] at hh
      have hh' : ((index.erase a0).card : ℝ) + 1 = (q:ℝ)^D.card := by exact_mod_cast hh
      linarith
    calc
      _ ≤ ∑ a ∈ index.erase a0, ((cube V a ∩ R).card : ℝ) := by
        exact_mod_cast (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ _a ∈ index.erase a0, ((q:ℝ)^V.card * (1 - 1/(q:ℝ)^W)^t) :=
        sum_le_sum fun a _ => ih V a hv
      _ = ((q:ℝ)^D.card - 1) * ((q:ℝ)^V.card * (1 - 1/(q:ℝ)^W)^t) := by simp [Hcard]
      _ ≤ _ := by
        have hpow : (q:ℝ)^D.card ≤ (q:ℝ)^W := pow_le_pow_right₀ hq' hd
        have hfrac : (q:ℝ)^D.card / (q:ℝ)^W ≤ 1 := (div_le_one (by positivity)).mpr hpow
        have hle : (q:ℝ)^D.card - 1 ≤ (q:ℝ)^D.card * (1 - 1/(q:ℝ)^W) := by
          rw [mul_sub,mul_one,mul_one_div]; linarith
        have hh := mul_le_mul_of_nonneg_right hle (show 0 ≤ (q:ℝ)^V.card * (1 - 1/(q:ℝ)^W)^t by positivity)
        convert hh using 1
        rw [← hcard,pow_add,pow_succ]; ring

variable {J : Type} [Fintype J] [DecidableEq J]

def outsideOK (B : J → Finset A) (j : J) (y : J → A) :=
  ∀ i, i ≠ j → y i ∈ B i

noncomputable def wt (B : J → Finset A) (d : ℕ) (s : J × (J → A)) : ℕ := by
  classical
  exact if outsideOK B s.1 s.2 then (if B s.1 = univ then 1 else d) else 0

theorem group_sum (B : J → Finset A) (d : ℕ) (hb : Fintype.card A * d ≤ Fintype.card J) :
    ∑ s, wt B d s ≤ Fintype.card (J × (J → A)) := by
  classical
  let good := box B
  let fail := fun j => Fintype.piFinset (Function.update B j (univ \ B j))
  let allBut := fun j => Fintype.piFinset (Function.update B j univ)
  have memA (j : J) (y : J → A) : y ∈ allBut j ↔ outsideOK B j y := by
    simp only [allBut,Fintype.mem_piFinset,outsideOK]
    constructor
    · intro h i hi; simpa [Function.update_of_ne hi] using h i
    · intro h i; by_cases hi : i = j
      · subst i; simp
      · simpa [Function.update_of_ne hi] using h i hi
  have memF {j : J} {y : J → A} (h : y ∈ fail j) :
      outsideOK B j y ∧ y j ∉ B j := by
    have hh := Fintype.mem_piFinset.mp h
    exact ⟨fun i hi => by simpa [Function.update_of_ne hi] using hh i,by simpa using hh j⟩
  have sc (j : J) : ∑ y : J → A, wt B d (j,y) =
      (if B j = univ then 1 else d) * (allBut j).card := by
    by_cases h : B j = univ <;> simp [wt,← memA,h,Nat.mul_comm]
  have bound (j : J) : ∑ y : J → A, wt B d (j,y) ≤ good.card + Fintype.card J * (fail j).card := by
    rw [sc]
    by_cases h : B j = univ
    · have hh : Function.update B j univ = B := by rw [← h,Function.update_eq_self]
      simp [h,allBut,hh,good,box]
    · have pos : 1 ≤ (univ \ B j).card := card_pos.mpr (by
        by_contra! he
        apply h
        apply eq_univ_iff_forall.mpr
        intro a
        by_contra ha
        have hh : a ∈ univ \ B j := by simp [ha]
        rw [he] at hh
        exact notMem_empty a hh)
      have e (S : Finset A) : (Fintype.piFinset (Function.update B j S)).card =
          S.card * ∏ i ∈ univ.erase j, (B i).card := by
        rw [Fintype.card_piFinset,← mul_prod_erase univ (fun i => (Function.update B j S i).card) (mem_univ j)]
        simp only [Function.update_self]
        congr 1
        apply prod_congr rfl
        intro i hi
        rw [Function.update_of_ne (ne_of_mem_erase hi)]
      simp only [h,ite_false,allBut,fail,e,card_univ]
      have hh : d * Fintype.card A ≤ Fintype.card J * (univ \ B j).card :=
        (Nat.mul_comm d _ ▸ hb).trans (Nat.le_mul_of_pos_right _ pos)
      exact le_add_of_le_right (by simpa [Nat.mul_assoc] using Nat.mul_le_mul_right (∏ i ∈ univ.erase j, (B i).card) hh)
  have dis : (↑(univ : Finset J) : Set J).PairwiseDisjoint fail := by
    intro i _ j _ hne
    exact disjoint_left.mpr fun y hi hj => (memF hj).2 ((memF hi).1 j hne.symm)
  have dd : Disjoint good (univ.biUnion fail) := by
    apply disjoint_left.mpr
    intro y hy hh
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hh
    exact (memF hj).2 (Fintype.mem_piFinset.mp hy j)
  have tot : good.card + ∑ j, (fail j).card ≤ Fintype.card (J → A) := by
    rw [← card_biUnion dis,← card_union_of_disjoint dd]
    exact card_le_univ _
  rw [Fintype.sum_prod_type,Fintype.card_prod]
  apply (sum_le_sum (fun j _ => bound j)).trans
  simpa [sum_add_distrib,← mul_sum,Nat.mul_add] using Nat.mul_le_mul_left (Fintype.card J) tot

theorem thin [Fintype T] (B : T → I → J → Finset A) (d W : ℕ)
    (hb : Fintype.card A * d ≤ Fintype.card J) (hd : 1 ≤ d)
    (ht : Fintype.card T < d^W) [Nonempty J] [Nonempty A] :
    ∃ s : I → J × (J → A), ∀ t, (∀ i, outsideOK (B t i) (s i).1 (s i).2) →
      (support fun i => B t i (s i).1).card < W := by
  classical
  let weight := fun (s : I → J × (J → A)) t => ∏ i, wt (B t i) d (s i)
  have hh (t : T) : ∑ s, weight s t ≤ Fintype.card (I → J × (J → A)) := by
    simp only [weight, ← Fintype.prod_sum, Fintype.card_pi]
    exact prod_le_prod fun i _ => group_sum (B t i) d hb
  have htot : ∑ s, ∑ t, weight s t ≤ ∑ _s : I → J × (J → A), Fintype.card T := by
    rw [sum_comm]
    simpa [Nat.mul_comm] using sum_le_sum (fun t (_ : t ∈ univ) => hh t)
  obtain ⟨s,_,hs⟩ := exists_le_of_sum_le univ_nonempty htot
  refine ⟨s, fun t h => ?_⟩
  have hl := (single_le_sum (f := weight s) (fun _ _ => Nat.zero_le _) (mem_univ t)).trans hs
  have he : weight s t = d^(support fun i => B t i (s i).1).card := by
    simp [weight,wt,h,prod_ite,support]
  rw [he] at hl
  by_contra! hn
  exact (not_lt_of_ge (Nat.pow_le_pow_right hd hn)) (hl.trans_lt ht)

theorem rectangle_bound {M : Type} [Fintype M] [Fintype T] [DecidableEq T]
    [Nonempty J] [Nonempty A]
    (B : T → I → J → Finset A) (rows : M → Finset T)
    (miss : ∀ x : I → J → A, ∃ a, ∀ t ∈ rows a, ¬ ∀ i j, x i j ∈ B t i j)
    (repair : ∀ (x : I → J → A) (i : I) (j : J) (a : M), ∃ t ∈ rows a,
      (B t i j).Nonempty ∧ ∀ h l, (h,l) ≠ (i,j) → x h l ∈ B t h l)
    (d W r : ℕ) (hw : 0 < W) (hd : 1 ≤ d)
    (hb : Fintype.card A * d ≤ Fintype.card J)
    (ht : Fintype.card T < d^W) (hr : W*r ≤ Fintype.card I) :
    1 ≤ (Fintype.card M : ℝ) * (1 - 1 / (Fintype.card A : ℝ)^W)^r := by
  classical
  let q := Fintype.card A
  obtain ⟨s,hs⟩ := thin B d W hb hd ht
  let fill := fun (x : I → A) i j => if j = (s i).1 then x i else (s i).2 j
  let live := fun t => ∀ i, outsideOK (B t i) (s i).1 (s i).2
  let cols := fun t i => B t i (s i).1
  let R := fun a => univ.filter fun y : I → A => ∀ t ∈ rows a, live t → y ∉ box (cols t)
  have covers : (univ : Finset (I → A)) ⊆ univ.biUnion R := by
    intro y _
    obtain ⟨a,ha⟩ := miss (fill y)
    refine mem_biUnion.mpr ⟨a,mem_univ _, mem_filter.mpr ⟨mem_univ _,fun t ht hl hh => ha t ht ?_⟩⟩
    intro i j
    by_cases h : j = (s i).1
    · subst j; simpa [fill,cols] using Fintype.mem_piFinset.mp hh i
    · simpa [fill,h] using hl i j h
  have small (a : M) (U : Finset I) (x : I → A) (hU : U.Nonempty) :
      ∃ D : Finset I, ∃ z : I → A, D ⊆ U ∧ D.card ≤ W ∧ z ∈ cube U x ∧
        Disjoint (cube (U \ D) z) (R a) := by
    obtain ⟨i,hi⟩ := hU
    obtain ⟨t,ht,⟨v,hv⟩,hy⟩ := repair (fill x) i (s i).1 a
    have hl : live t := by
      intro h l hne
      have hh : (h,l) ≠ (i,(s i).1) := by
        rintro he; obtain ⟨rfl,rfl⟩ := Prod.mk.inj he; exact hne rfl
      simpa [fill,hne] using hy h l hh
    let z := Function.update x i v
    have hz : z ∈ cube U x := in_cube.mpr fun j hj => Function.update_of_ne (fun (he : j = i) => hj (he.symm ▸ hi)) _ _
    have hzB : z ∈ box (cols t) := by
      apply Fintype.mem_piFinset.mpr
      intro h
      by_cases he : h = i
      · subst h; simpa [z,cols] using hv
      · simpa [z,cols,fill,Function.update_of_ne he] using hy h (s h).1 (by simp [he])
    let D := U ∩ support (cols t)
    refine ⟨D,z,inter_subset_left,(card_le_card inter_subset_right).trans (hs t hl).le,hz,?_⟩
    apply disjoint_left.mpr
    intro y hy hh
    apply (mem_filter.mp hh).2 t ht hl
    apply box_congr hzB
    intro h hH
    exact in_cube.mp hy h (fun hmem => (mem_sdiff.mp hmem).2 (mem_inter.mpr ⟨(mem_sdiff.mp hmem).1,hH⟩))
  have hR (a : M) : ((R a).card : ℝ) ≤ (q:ℝ)^(Fintype.card I) * (1-1/(q:ℝ)^W)^r := by
    let x : I → A := fun _ => Classical.arbitrary A
    have he : cube univ x = univ := eq_univ_iff_forall.mpr fun y => in_cube.mpr (by simp)
    simpa [he] using reject_bound (R a) W q rfl Fintype.card_pos (small a) r univ x (by simpa using hr) hw
  have hh : ((Fintype.card (I → A)):ℝ) ≤ ∑ a, ((R a).card : ℝ) := by
    exact_mod_cast (show Fintype.card (I → A) ≤ ∑ a, (R a).card by simpa using (card_le_card covers).trans card_biUnion_le)
  have h := hh.trans (sum_le_sum (fun a _ => hR a))
  simp only [Fintype.card_fun,Nat.cast_pow,sum_const,card_univ,nsmul_eq_mul] at h
  have hpos : 0 < (q:ℝ)^(Fintype.card I) := pow_pos (by exact_mod_cast Fintype.card_pos (α := A)) _
  change (q:ℝ)^_ ≤ _ at h
  apply (le_of_mul_le_mul_left _ hpos)
  convert h using 1 <;> ring



open Finset
open PEqualNP.CircuitLowerBounds

abbrev tri (j : ℕ) := j * (j - 1) / 2
abbrev E (N : ℕ) := ↥((univ : Finset (Fin N)).powersetCard 2)

theorem tri_succ (j : ℕ) : tri (j+1) = tri j + j := by
  simp only [tri, Nat.add_sub_cancel]
  cases j <;> simp [Nat.add_mul, Nat.mul_add]; omega

theorem tri_mono {i j : ℕ} (h : i ≤ j) : tri i ≤ tri j := by
  induction h with
  | refl => rfl
  | step _ ih => rw [tri_succ]; omega

def edge {N : ℕ} (i j : Fin N) (h : i ≠ j) : E N :=
  ⟨{i,j}, by simp [mem_powersetCard, h]⟩

theorem edge_comm {N : ℕ} {i j : Fin N} (h : i ≠ j) :
    edge i j h = edge j i h.symm := Subtype.ext (pair_comm i j)

theorem sorted {N : ℕ} (e : E N) :
    ∃ i j : Fin N, ∃ h : i < j, e = edge i j (ne_of_lt h) := by
  obtain ⟨i,j,h,he⟩ := card_eq_two.mp (mem_powersetCard.mp e.2).2
  rcases lt_or_gt_of_ne h with hij | hji
  · exact ⟨i,j,hij,Subtype.ext he⟩
  · exact ⟨j,i,hji,Subtype.ext (he.trans (pair_comm i j))⟩

def code {N : ℕ} (i j : Fin N) (h : i < j) : Fin (tri N) :=
  ⟨tri j.val + i.val, by
    have := tri_mono (show j.val + 1 ≤ N from j.isLt)
    rw [tri_succ] at this
    exact lt_of_lt_of_le (Nat.add_lt_add_left h _) this⟩

theorem sorted_unique {N : ℕ} {i j a b : Fin N} (h : i < j) (g : a < b)
    (he : edge i j h.ne = edge a b g.ne) : i = a ∧ j = b := by
  have eqs : ({i,j} : Finset _) = {a,b} := congrArg Subtype.val he
  have hi : i ∈ ({a,b} : Finset _) := eqs ▸ mem_insert_self _ _
  have hj : j ∈ ({a,b} : Finset _) := eqs ▸ mem_insert_of_mem (mem_singleton_self _)
  simp only [mem_insert, mem_singleton] at hi hj
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> omega

noncomputable def rank {N : ℕ} (e : E N) : Fin (tri N) :=
  code _ _ (sorted e).choose_spec.choose_spec.choose

theorem rank_edge {N : ℕ} {i j : Fin N} (h : i < j) :
    rank (edge i j h.ne) = code i j h := by
  let e := edge i j h.ne
  obtain ⟨hi,hj⟩ := sorted_unique (sorted e).choose_spec.choose_spec.choose h
    (sorted e).choose_spec.choose_spec.choose_spec.symm
  exact Fin.ext (congrArg₂ (fun (b a : Fin N) => tri b.val + a.val) hj hi)

noncomputable def numbering (N : ℕ) : E N ≃ Fin (tri N) :=
  Equiv.ofBijective rank ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
    intro e f he
    obtain ⟨i,j,h,rfl⟩ := sorted e
    obtain ⟨a,b,g,rfl⟩ := sorted f
    rw [rank_edge h, rank_edge g] at he
    have eqv : tri j.val + i.val = tri b.val + a.val := congrArg Fin.val he
    have hb : j = b := by
      rcases lt_trichotomy j b with hj | hj | hj
      · have := tri_mono (show j.val+1 ≤ b.val from hj)
        rw [tri_succ] at this
        omega
      · exact hj
      · have := tri_mono (show b.val+1 ≤ j.val from hj)
        rw [tri_succ] at this
        omega
    subst b
    have : i = a := Fin.ext (by omega)
    subst a
    rfl, by simp [E, Nat.choose_two_right]⟩)

theorem pack {n k b : ℕ} (F : Finset (Finset (Fin n))) (U : Finset (Fin n))
    (h : F.card < (U.card-b*k).choose k) :
    ∃ S : Fin b → Finset (Fin n), (∀ i, S i ⊆ U ∧ (S i).card = k ∧ S i ∉ F) ∧
      ∀ i j, i ≠ j → Disjoint (S i) (S j) := by
  induction b generalizing U with
  | zero => exact ⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0⟩
  | succ b ih =>
    have hc : F.card < (U.powersetCard k).card := by
      rw [card_powersetCard]
      exact h.trans_le (Nat.choose_le_choose k (Nat.sub_le _ _))
    have hn : ¬ U.powersetCard k ⊆ F := fun h => (card_le_card h).not_gt hc
    obtain ⟨A,ha,hf⟩ := Finset.not_subset.mp hn
    obtain ⟨ha,hk⟩ := mem_powersetCard.mp ha
    have hh : (U \ A).card - b*k = U.card - (b+1)*k := by
      rw [card_sdiff_of_subset ha,hk,Nat.succ_mul]; omega
    obtain ⟨S,hs,hd⟩ := ih (U \ A) (hh ▸ h)
    refine ⟨Fin.cons A S,Fin.forall_fin_succ.mpr ⟨⟨ha,hk,hf⟩,fun i => ⟨(hs i).1.trans sdiff_subset,(hs i).2⟩⟩,?_⟩
    intro i j
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun c => ?_) j
    · simp
    · intro _; exact disjoint_left.mpr fun x hx hy => (mem_sdiff.mp ((hs c).1 hy)).2 hx
    · intro _; exact disjoint_left.mpr fun x hx hy => (mem_sdiff.mp ((hs a).1 hx)).2 hy
    · intro hne; exact hd a c (fun he => hne (congrArg Fin.succ he))

variable {n k : ℕ}
abbrev Term := List ℕ
noncomputable def posSet (t : Term) : Finset (E n) :=
  univ.filter fun e => (rank e).val ∈ t

def containsK (t : Term) (S : Finset (Fin n)) : Prop :=
  ∀ e : E n, e.val ⊆ S → e ∈ posSet t

noncomputable def marks {T : Type} [Fintype T] (L : T → Term) (n k : ℕ) : Finset (Finset (Fin n)) := by
  classical
  exact univ.biUnion fun t => if h : ∃ S : Finset (Fin n), S.card = k ∧ containsK (L t) S then {h.choose} else ∅

theorem marks_card {T : Type} [Fintype T] (L : T → Term) :
    (marks L n k).card ≤ Fintype.card T := by
  classical
  unfold marks
  apply card_biUnion_le.trans
  convert (sum_le_sum (s := (univ : Finset T)) (g := fun _ => 1) (fun t _ => ?_)) using 1
  · simp
  · split <;> simp

abbrev edgeType (S : Finset (Fin n)) := ↥(S.powersetCard 2)

theorem all_in_one {P : Type} (S : P → Finset (Fin n))
    (hd : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (K : Finset (Fin n)) (hK : 2 ≤ K.card)
    (h : ∀ e : E n, e.val ⊆ K → ∃ p, e.val ⊆ S p) : ∃ p, K ⊆ S p := by
  obtain ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp (show 1 < K.card from hK)
  obtain ⟨p,hp⟩ := h (edge u v huv) (by simpa [edge] using (Finset.insert_subset hu (singleton_subset_iff.mpr hv)))
  have hup : u ∈ S p := hp (by simp [edge])
  refine ⟨p,fun w hw => ?_⟩
  by_cases he : u = w
  · rwa [← he]
  obtain ⟨q,hq⟩ := h (edge u w he) (by simpa [edge] using (Finset.insert_subset hu (singleton_subset_iff.mpr hw)))
  have hpq : p = q := by
    by_contra hn
    exact disjoint_left.mp (hd p q hn) hup (hq (by simp [edge]))
  rw [hpq]
  exact hq (by simp [edge])

noncomputable def rawG (G : Finset (E n)) : List Bool :=
  List.ofFn fun i => decide ((numbering n).symm i ∈ G)
noncomputable def fullG (G : Finset (E n)) := rawG G ++ (rawG G).map (!·)

theorem raw_len (G : Finset (E n)) : (rawG G).length = tri n := by simp [rawG]
theorem full_len (G : Finset (E n)) : (fullG G).length = 2 * tri n := by simp [fullG,raw_len,two_mul]

theorem read_rank (G : Finset (E n)) (e : E n) :
    (rawG G).getD (rank e).val false = true ↔ e ∈ G := by
  change (rawG G).getD ((numbering n) e).val false = true ↔ _
  simp [rawG,List.getD_eq_getElem?_getD]

theorem expand_lit (G : Finset (E n)) (e : E n) :
    ((fullG G).getD (rank e).val false = true ↔ e ∈ G) ∧
    ((fullG G).getD (tri n + (rank e).val) false = true ↔ e ∉ G) := by
  constructor
  · rw [fullG,List.getD_append _ _ _ _ (by simp [raw_len])]
    exact read_rank G e
  · rw [fullG,List.getD_append_right _ _ _ _ (by rw [raw_len]; omega),raw_len,Nat.add_sub_cancel_left]
    change ((rawG G).map (!·)).getD ((numbering n) e).val false = true ↔ _
    simp [rawG,List.getD_eq_getElem?_getD]

noncomputable def negSet (t : Term) : Finset (E n) := by
  classical
  exact univ.filter fun e => tri n + (rank e).val ∈ t

def fits (t : Term) (G : Finset (E n)) := ∀ w ∈ t, (fullG G).getD w false = true

theorem fits_iff (t : Term) (G : Finset (E n)) :
    fits t G ↔ (∀ w ∈ t, w < 2*tri n) ∧ posSet t ⊆ G ∧ Disjoint (negSet t) G := by
  constructor
  · intro h
    refine ⟨fun w hw => ?_,fun e he => (expand_lit G e).1.mp (h _ (mem_filter.mp he).2),?_⟩
    · by_contra! ho
      have hh := h _ hw
      rw [List.getD_eq_default _ _ (by simpa [full_len] using ho)] at hh
      contradiction
    · exact disjoint_left.mpr fun e he => (expand_lit G e).2.mp (h _ (mem_filter.mp he).2)
  · rintro ⟨h,hp,hn⟩ w hw
    have hh := h w hw
    by_cases h' : w < tri n
    · let e := (numbering n).symm ⟨w,h'⟩
      have he : (rank e).val = w := congrArg Fin.val ((numbering n).apply_symm_apply _)
      rw [← he]; exact (expand_lit G e).1.mpr (hp (mem_filter.mpr ⟨mem_univ _,he ▸ hw⟩))
    · let e := (numbering n).symm ⟨w-tri n,by omega⟩
      have he : (rank e).val = w-tri n := congrArg Fin.val ((numbering n).apply_symm_apply _)
      have he' : tri n + (rank e).val = w := by omega
      rw [← he']; exact (expand_lit G e).2.mpr (disjoint_left.mp hn (mem_filter.mpr ⟨mem_univ _,he' ▸ hw⟩))

def Kgraph (G : Finset (E n)) (k : ℕ) := ∃ S : Finset (Fin n), S.card = k ∧ ∀ e : E n, e.val ⊆ S → e ∈ G

theorem clq_iff (G : Finset (E n)) :
    (∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
      (rawG G).getD (tri j.val + i.val) false = true) ↔ Kgraph G k := by
  constructor
  · rintro ⟨S,hs,h⟩
    refine ⟨S,hs,fun e he => ?_⟩
    obtain ⟨i,j,hij,rfl⟩ := sorted e
    apply (read_rank _ _).mp
    rw [rank_edge hij]
    exact h i (he (by simp [edge])) j (he (by simp [edge])) hij
  · rintro ⟨S,hs,h⟩
    refine ⟨S,hs,fun i hi j hj hij => ?_⟩
    let e := edge i j (show i ≠ j from Fin.ne_of_lt hij)
    have hh := (read_rank G e).mpr (h e (Finset.insert_subset hi (singleton_subset_iff.mpr hj)))
    simpa only [e,rank_edge (show i < j from hij),code] using hh

variable {P : Type} [Fintype P] [DecidableEq P]
variable (S : P → Finset (Fin n)) (sc : ∀ p, (S p).card = k)

noncomputable def pickEdge (p : P) (a : Fin (k.choose 2)) : E n := by
  let num : edgeType (S p) ≃ Fin (k.choose 2) := Fintype.equivFinOfCardEq (by rw [show Fintype.card (edgeType (S p)) = ((S p).powersetCard 2).card from Fintype.card_coe _, card_powersetCard, sc])
  let e := num.symm a
  exact ⟨e.val,mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp e.property).2⟩⟩

omit [Fintype P] [DecidableEq P] in
theorem pick_sub (p : P) (a : Fin (k.choose 2)) : (pickEdge S sc p a).val ⊆ S p :=
  by
    let num : edgeType (S p) ≃ Fin (k.choose 2) := Fintype.equivFinOfCardEq (by rw [show Fintype.card (edgeType (S p)) = ((S p).powersetCard 2).card from Fintype.card_coe _, card_powersetCard, sc])
    exact (mem_powersetCard.mp (num.symm a).property).1

omit [Fintype P] [DecidableEq P] in
theorem pick_all (p : P) (e : E n) (he : e.val ⊆ S p) : ∃ a, pickEdge S sc p a = e := by
  let num : edgeType (S p) ≃ Fin (k.choose 2) := Fintype.equivFinOfCardEq (by rw [show Fintype.card (edgeType (S p)) = ((S p).powersetCard 2).card from Fintype.card_coe _, card_powersetCard, sc])
  let z : edgeType (S p) := ⟨e.val,mem_powersetCard.mpr ⟨he,(mem_powersetCard.mp e.property).2⟩⟩
  exact ⟨num z,Subtype.ext (congrArg (fun t : edgeType (S p) => t.val) (num.symm_apply_apply z))⟩

variable (hd : ∀ i j, i ≠ j → Disjoint (S i) (S j))

include hd in
omit [Fintype P] [DecidableEq P] in
theorem pick_inj {p q : P} {a b : Fin (k.choose 2)} (he : pickEdge S sc p a = pickEdge S sc q b) :
    p = q ∧ a = b := by
  have hp : p = q := by
    by_contra h
    let e := pickEdge S sc p a
    have hc := (mem_powersetCard.mp e.property).2
    obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0 < e.val.card)
    exact disjoint_left.mp (hd p q h) (pick_sub S sc p a hv) (pick_sub S sc q b (he ▸ hv))
  subst q
  let num : edgeType (S p) ≃ Fin (k.choose 2) := Fintype.equivFinOfCardEq (by rw [show Fintype.card (edgeType (S p)) = ((S p).powersetCard 2).card from Fintype.card_coe _, card_powersetCard, sc])
  exact ⟨rfl,num.symm.injective (Subtype.ext (congrArg (fun t : E n => t.val) he))⟩

noncomputable def sampleG (f : P → Option (Fin (k.choose 2))) : Finset (E n) := by
  classical
  exact univ.filter fun e => ∃ p a, pickEdge S sc p a = e ∧ f p ≠ some a

include hd in
omit [DecidableEq P] in
theorem sample_read (f : P → Option (Fin (k.choose 2))) p a :
    pickEdge S sc p a ∈ sampleG S sc f ↔ f p ≠ some a := by
  constructor
  · intro h
    obtain ⟨q,b,he,hf⟩ := (mem_filter.mp h).2
    obtain ⟨rfl,rfl⟩ := pick_inj S sc hd he
    exact hf
  · exact fun h => mem_filter.mpr ⟨mem_univ _,p,a,rfl,h⟩

include hd in
omit [DecidableEq P] in
theorem sample_clique (hk : 2 ≤ k) (f : P → Option (Fin (k.choose 2))) :
    Kgraph (sampleG S sc f) k ↔ ∃ p, f p = none := by
  constructor
  · rintro ⟨K,hK,h⟩
    obtain ⟨p,hp⟩ := all_in_one S hd K (by omega) (fun e he => by
      obtain ⟨p,a,rfl,_⟩ := (mem_filter.mp (h e he)).2
      exact ⟨p,pick_sub S sc p a⟩)
    have he := eq_of_subset_of_card_le hp (by rw [hK,sc])
    subst K
    refine ⟨p,?_⟩
    cases hf : f p with
    | none => rfl
    | some a => exact False.elim ((sample_read S sc hd f p a).mp (h _ (pick_sub S sc p a)) hf)
  · rintro ⟨p,hp⟩
    refine ⟨S p,sc p,fun e he => ?_⟩
    obtain ⟨a,rfl⟩ := pick_all S sc p e he
    exact (sample_read S sc hd f p a).mpr (by simp [hp])

noncomputable def allowed (t : Term) (p : P) : Finset (Fin (k.choose 2)) := by
  classical
  exact univ.filter fun a => pickEdge S sc p a ∉ posSet t ∧
    ∀ b, pickEdge S sc p b ∈ negSet t → b = a

def admissible (t : Term) := (∀ w ∈ t, w < 2*tri n) ∧
  ∀ e ∈ posSet t, ∃ p a, pickEdge S sc p a = e

omit [DecidableEq P] in
theorem valid_of_fits {f : P → Option (Fin (k.choose 2))} {t : Term} (h : fits t (sampleG S sc f)) :
    admissible S sc t := by
  obtain ⟨ho,hp,_⟩ := (fits_iff _ _).mp h
  refine ⟨ho,fun e he => ?_⟩
  obtain ⟨p,a,hh,_⟩ := (mem_filter.mp (hp he)).2
  exact ⟨p,a,hh⟩

include hd in
omit [DecidableEq P] in
theorem allowed_of_fits {f : P → Option (Fin (k.choose 2))} {t : Term} (h : fits t (sampleG S sc f))
    {p : P} {a} (ha : f p = some a) : a ∈ allowed S sc t p := by
  obtain ⟨_,hp,hn⟩ := (fits_iff _ _).mp h
  refine mem_filter.mpr ⟨mem_univ _,fun hh => (sample_read S sc hd f p a).mp (hp hh) ha,fun b hb => ?_⟩
  by_contra he
  apply disjoint_left.mp hn hb
  exact (sample_read S sc hd f p b).mpr (by simpa [ha] using Ne.symm he)

omit [DecidableEq P] in
theorem fits_of_allowed (x : P → Fin (k.choose 2)) (t : Term) (h : admissible S sc t)
    (hh : ∀ p, x p ∈ allowed S sc t p) : fits t (sampleG S sc fun p => some (x p)) := by
  refine (fits_iff _ _).mpr ⟨h.1,fun e he => ?_,?_⟩
  · obtain ⟨p,a,rfl⟩ := h.2 e he
    have hn := (mem_filter.mp (hh p)).2.1
    refine mem_filter.mpr ⟨mem_univ _,p,a,rfl,?_⟩
    intro eqv
    exact hn ((Option.some.inj eqv).symm ▸ he)
  · apply disjoint_left.mpr
    intro e he hg
    obtain ⟨p,a,rfl,hne⟩ := (mem_filter.mp hg).2
    exact hne (congrArg some ((mem_filter.mp (hh p)).2.2 a he).symm)

include hd in
omit [DecidableEq P] in
theorem repair_allowed {T : Type} [Fintype T] (L : T → Term)
    (avoid : ∀ p, S p ∉ marks L n k) (hk : 2 ≤ k)
    (f : P → Option (Fin (k.choose 2))) (p : P) (hfp : f p = none) (t : T)
    (hf : fits (L t) (sampleG S sc f)) : (allowed S sc (L t) p).Nonempty := by
  classical
  have ha := valid_of_fits S sc hf
  have hnot : ¬∃ K : Finset (Fin n), K.card = k ∧ containsK (L t) K := by
    intro hh
    let K := hh.choose
    have hK := hh.choose_spec
    obtain ⟨q,hq⟩ := all_in_one S hd K (hK.1 ▸ hk) (fun e he => by
      obtain ⟨r,a,eqr⟩ := ha.2 e (hK.2 e he)
      exact ⟨r,eqr ▸ pick_sub S sc r a⟩)
    have he := eq_of_subset_of_card_le hq (by rw [sc]; exact hK.1.ge)
    apply avoid q
    apply mem_biUnion.mpr
    refine ⟨t,mem_univ _,?_⟩
    simp only [dite_eq_left hh,mem_singleton]
    exact he.symm
  have ex : ∃ a, pickEdge S sc p a ∉ posSet (L t) := by
    by_contra! hall
    apply hnot
    refine ⟨S p,sc p,fun e he => ?_⟩
    obtain ⟨a,rfl⟩ := pick_all S sc p e he
    exact hall a
  obtain ⟨a,ha⟩ := ex
  refine ⟨a,mem_filter.mpr ⟨mem_univ _,ha,fun b hb => False.elim ?_⟩⟩
  exact disjoint_left.mp ((fits_iff _ _).mp hf).2.2 hb ((sample_read S sc hd f p b).mpr (by simp [hfp]))



open Finset
open PEqualNP.CircuitLowerBounds

def run {α : Type} (f : Gate → (ℕ → α) → α) (d : α) (gs : List Gate) (x : List α) :=
  gs.foldl (fun z g => z ++ [f g (fun i => z.getD i d)]) x

theorem run_len {α : Type} (f : Gate → (ℕ → α) → α) (d : α) (gs : List Gate) (x : List α) :
    (run f d gs x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp [run]
  | cons g gs ih => change (run _ _ gs _).length = _; rw [ih]; simp; omega

theorem run_input {α : Type} (f : Gate → (ℕ → α) → α) (d : α) (gs : List Gate)
    (x : List α) (i : ℕ) (hi : i < x.length) : (run f d gs x).getD i d = x.getD i d := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    change (run _ _ gs _).getD i d = _
    rw [ih _ (by simp; omega),List.getD_append _ _ _ _ hi]

theorem run_gate {α : Type} (f : Gate → (ℕ → α) → α) (d : α) (gs : List Gate)
    (x : List α) (k : ℕ) (g : Gate) (hg : gs[k]? = some g) :
    (run f d gs x).getD (x.length+k) d =
      f g (fun i => if i < x.length+k then (run f d gs x).getD i d else d) := by
  obtain ⟨hk,he⟩ := List.getElem?_eq_some_iff.mp hg
  let a := gs.take k
  let b := gs.drop (k+1)
  have hgs : gs = a ++ g :: b := by
    conv_lhs => rw [← List.take_append_drop k gs]
    rw [List.drop_eq_getElem_cons hk,he]
  let z := run f d a x
  have hz : z.length = x.length+k := by simp [z,run_len,a,Nat.le_of_lt hk]
  let v := f g (fun i => z.getD i d)
  have hr : run f d gs x = run f d b (z ++ [v]) := by
    rw [hgs]; simp [run,List.foldl_append,z,v]
  have h1 (i : ℕ) (hi : i ≤ x.length+k) :
      (run f d gs x).getD i d = (z ++ [v]).getD i d := by
    rw [hr,run_input _ _ _ _ _ (by simp [hz]; omega)]
  rw [h1 _ le_rfl,List.getD_append_right _ _ _ _ (by omega),hz,Nat.sub_self]
  change f g _ = _
  congr 1
  funext i
  split_ifs with h
  · rw [h1 _ h.le,List.getD_append _ _ _ _ (by omega)]
  · exact List.getD_eq_default _ _ (by omega)

abbrev val (C : Circuit) (w : ℕ) (x : List Bool) := (C.wires x).getD w false = true
abbrev depthAt (C : Circuit) (m w : ℕ) := (C.depths m).getD w 0
abbrev Width (C : Circuit) (m : ℕ) := Fin (m + C.size)
def termAt (C : Circuit) (m : ℕ) (i : Width C m) : List ℕ :=
  if i.val < m then [i.val] else (C.gates[i.val-m]?.map Gate.inputs).getD []

theorem inputVal {C : Circuit} {m w : ℕ} {x : List Bool} (hx : x.length = m) (hw : w < m) :
    val C w x ↔ x.getD w false = true := by
  rw [val,show (C.wires x).getD w false = _ from run_input
    (fun g v => g.op.eval (g.inputs.map v)) false C.gates x w (hx ▸ hw)]

theorem gateVal {C : Circuit} {m j : ℕ} {g : Gate} (hg : C.gates[j]? = some g)
    {x : List Bool} (hx : x.length = m) :
    (g.op = .and → (val C (m+j) x ↔ ∀ w ∈ g.inputs, w < m+j ∧ val C w x)) ∧
    (g.op = .or → (val C (m+j) x ↔ ∃ w ∈ g.inputs, w < m+j ∧ val C w x)) := by
  have hh := run_gate (fun (g : Gate) (v : ℕ → Bool) => g.op.eval (g.inputs.map v)) false C.gates x j g hg
  change (C.wires x).getD (x.length+j) false = _ at hh
  rw [hx] at hh
  constructor <;> intro op <;> rw [val,hh,op] <;> simp [GateOp.eval,val,Circuit.wires,run]

theorem dep_rule {m : ℕ} (C : Circuit) {j : ℕ} {g : Gate} (hg : C.gates[j]? = some g) :
    0 < depthAt C m (m+j) ∧ ∀ i ∈ g.inputs, i < m+j → depthAt C m i < depthAt C m (m+j) := by
  let f := fun (g : Gate) (v : ℕ → ℕ) => (g.inputs.map v).foldr max 0 + 1
  have h := run_gate f 0 C.gates (List.replicate (m) 0) j g hg
  simp only [List.length_replicate] at h
  change 0 < (run f 0 _ _).getD _ _ ∧ _
  constructor
  · rw [h]; exact Nat.succ_pos _
  · intro i hi hp
    change _ < (run f 0 _ _).getD _ _
    rw [h]
    apply Nat.lt_succ_of_le
    let v := fun i => if i < m+j then depthAt C m i else 0
    have hb : v i ≤ (g.inputs.map v).foldr max 0 := by
      have mem := List.mem_map_of_mem (f := v) hi
      generalize g.inputs.map v = l at *
      induction l with
      | nil => simp at mem
      | cons a l ih =>
        rcases List.mem_cons.mp mem with he | hm
        · exact he ▸ Nat.le_max_left _ _
        · exact (ih hm).trans (Nat.le_max_right _ _)
    change depthAt C m i ≤ (g.inputs.map v).foldr max 0
    simpa only [v,ite_eq_left hp] using hb

def represented (C : Circuit) (m w : ℕ) (D : Finset (Width C m)) : Prop :=
  ∀ x : List Bool, x.length = m → (val C w x ↔ ∃ t ∈ D, ∀ i ∈ termAt C m t, x.getD i false = true)

theorem inputRep {C : Circuit} {m w : ℕ} (hw : w < m) : ∃ D, represented C m w D := by
  let t : Width C m := ⟨w,by omega⟩
  exact ⟨{t},fun x hx => by simpa [termAt,t,hw] using (inputVal (C := C) hx hw)⟩

theorem locate {C : Circuit} {m w : ℕ} (h : m ≤ w) (hw : w < m+C.size) :
    ∃ j g, w = m+j ∧ C.gates[j]? = some g := by
  have hh : w-m < C.gates.length := by change w-m < C.size; omega
  exact ⟨w-m,_,by omega,List.getElem?_eq_getElem hh⟩

theorem repOr {C : Circuit} {m j : ℕ} {g : Gate} (hg : C.gates[j]? = some g) (hop : g.op = .or)
    (H : ∀ i ∈ g.inputs, i < m+j → ∃ D, represented C m i D) : ∃ D, represented C m (m+j) D := by
  classical
  let children := g.inputs.toFinset.filter fun i => i < m+j
  have h (i) (hi : i ∈ children) := H i (List.mem_toFinset.mp (Finset.mem_filter.mp hi).1) (Finset.mem_filter.mp hi).2
  let D := children.attach.biUnion fun z => (h z.val z.property).choose
  refine ⟨D,fun x hx => ?_⟩
  rw [(gateVal hg hx).2 hop]
  constructor
  · rintro ⟨i,hi,hlt,hv⟩
    have hm : i ∈ children := mem_filter.mpr ⟨List.mem_toFinset.mpr hi,hlt⟩
    obtain ⟨t,ht,hh⟩ := ((h i hm).choose_spec x hx).mp hv
    exact ⟨t,mem_biUnion.mpr ⟨⟨i,hm⟩,mem_attach _ _,ht⟩,hh⟩
  · rintro ⟨t,ht,hh⟩
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp ht
    obtain ⟨hm,hlt⟩ := mem_filter.mp i.property
    exact ⟨i,List.mem_toFinset.mp hm,hlt,((h i i.property).choose_spec x hx).mpr ⟨t,hi,hh⟩⟩

theorem shallowRep {C : Circuit} {m w : ℕ} (hw : w < m+C.size) (hd : depthAt C m w ≤ 1)
    (ops : ∀ g ∈ C.gates, g.op = .and ∨ g.op = .or) : ∃ D, represented C m w D := by
  by_cases hi : w < m
  · exact inputRep hi
  obtain ⟨j,g,rfl,hg⟩ := locate (by omega : m ≤ w) hw
  have dr := dep_rule (m := m) C hg
  have hh (i) (h : i ∈ g.inputs) (hv : i < m+j) : i < m := by
    by_contra! hh
    obtain ⟨l,a,rfl,ha⟩ := locate hh (by omega : i < m+C.size)
    have := (dep_rule (m := m) C ha).1
    have := dr.2 _ h hv
    omega
  rcases ops g (List.mem_of_getElem? hg) with op | op
  · let t : Width C m := ⟨m+j,hw⟩
    have et : termAt C m t = g.inputs := by simp [termAt,t,hg]
    refine ⟨{t},fun x hx => ?_⟩
    rw [(gateVal hg hx).1 op]
    simp only [mem_singleton,exists_eq_left,et]
    apply forall₂_congr
    intro i hi
    by_cases hv : i < m+j
    · simp [hv,inputVal (C := C) hx (hh i hi hv)]
    · rw [List.getD_eq_default x false (show x.length ≤ i by omega)]; simp [hv]
  · exact repOr hg op fun i hi hv => inputRep (hh i hi hv)

def necessary (C : Circuit) (m w : ℕ) : Prop :=
  ∀ x : List Bool, x.length = m → val C C.output x → val C w x

theorem witness {C : Circuit} {m : ℕ} (ops : ∀ g ∈ C.gates, g.op = .and ∨ g.op = .or)
    (pos : ∃ x, x.length = m ∧ val C C.output x)
    {y : List Bool} (hy : y.length = m) (w : ℕ) (hw : w < m+C.size) (hn : necessary C m w)
    (hf : ¬ val C w y)
    (hd : depthAt C m w ≤ 3)
    (ho : ∀ j g, w = m+j → C.gates[j]? = some g → g.op = .or → depthAt C m w ≤ 2) :
    ∃ z : Width C m, necessary C m z ∧ ¬val C z y ∧ ∃ D, represented C m z D := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases h : w < m
    · exact ⟨⟨w,hw⟩,hn,hf,inputRep h⟩
    obtain ⟨j,g,rfl,hg⟩ := locate (by omega : m ≤ w) hw
    have dr := (dep_rule (m := m) C hg).2
    rcases ops g (List.mem_of_getElem? hg) with op | op
    · have hneg := mt ((gateVal hg hy).1 op).mpr hf
      push Not at hneg
      obtain ⟨i,hi,hf⟩ := hneg
      obtain ⟨x,hx,htrue⟩ := pos
      have hp := (((gateVal hg hx).1 op).mp (hn x hx htrue) i hi).1
      have hd' := dr i hi hp
      exact ih i hp (by omega) (fun x hx htrue => (((gateVal hg hx).1 op).mp (hn x hx htrue) i hi).2)
        (by simpa [hp] using hf) (by omega) (fun _ _ _ _ _ => by omega)
    · have hh := ho j g rfl hg op
      exact ⟨⟨m+j,hw⟩,hn,hf, repOr hg op fun i hi hv =>
        shallowRep (by omega) (by have := dr i hi hv; omega) ops⟩

noncomputable def rowsAt (C : Circuit) (m : ℕ) : Finset (Width C m) := by
  classical
  exact univ.filter fun w => necessary C m w ∧ ∃ D, represented C m w D

open PEqualNP.CircuitLowerBounds

theorem obstruct {n k : ℕ} (C : Circuit) (hk : 2 ≤ k)
    (ops : ∀ g ∈ C.gates, g.op = .and ∨ g.op = .or)
    (hd : C.depth (2*tri n) ≤ 3)
    (hout : 2*tri n ≤ C.output ∧ ∃ g : Gate, C.gates[C.output-2*tri n]? = some g ∧ g.op = .and)
    (spec : ∀ G : Finset (E n), val C C.output (fullG G) ↔ Kgraph G k)
    (d W r : ℕ) (hW : 0 < W) (hr : 0 < r) (hD : 1 ≤ d)
    (packBound : 2*tri n+C.size < (n - (W*r*(k.choose 2*d))*k).choose k)
    (termBound : 2*tri n+C.size < d^W) :
    1 ≤ ((2*tri n+C.size : ℕ):ℝ) * (1-1/(k.choose 2 : ℝ)^W)^r := by
  classical
  let m := 2*tri n
  let T := Width C m
  let L := termAt C m
  let q := k.choose 2
  let I := Fin (W*r)
  let J := Fin (q*d)
  let P := I × J
  have hq : 0 < q := Nat.choose_pos hk
  let : NeZero (q*d) := ⟨by positivity⟩
  let : NeZero (W*r) := ⟨by positivity⟩
  let : NeZero (k.choose 2) := ⟨hq.ne'⟩
  obtain ⟨S',hs',hd'⟩ := pack (k := k) (marks L n k) (univ : Finset (Fin n))
    (b := W*r*(q*d)) (by
      simpa [q,m,L] using (marks_card (n := n) (k := k) L).trans_lt (show Fintype.card T < (n-W*r*(q*d)*k).choose k by simpa [T,m] using packBound))
  let S := fun p : P => S' (finProdFinEquiv p)
  have sc (p : P) : (S p).card = k := (hs' _).2.1
  have avoid (p : P) : S p ∉ marks L n k := (hs' _).2.2
  have dis (i j : P) (h : i ≠ j) : Disjoint (S i) (S j) := hd' _ _ (fun he => h (finProdFinEquiv.injective he))
  let G := sampleG S sc
  let M := ↥(rowsAt C m)
  have prop (a : M) : necessary C m a.val ∧ ∃ D, represented C m a.val D := (mem_filter.mp a.property).2
  let rows := fun a : M => (prop a).2.choose.filter fun t => admissible S sc (L t)
  let B := fun (t : T) (i : I) (j : J) => allowed S sc (L t) (i,j)
  have isPos (f : P → Option (Fin q)) : val C C.output (fullG (G f)) ↔ ∃ p, f p = none :=
    (spec _).trans (sample_clique S sc dis hk f)
  have pos : ∃ x, x.length = m ∧ val C C.output x :=
    ⟨_,full_len _,(isPos (fun _ => none)).mpr ⟨Classical.arbitrary P,rfl⟩⟩
  obtain ⟨hout,gg,hgg,op⟩ := hout
  have hidx : C.output = m+(C.output-m) := by dsimp [m]; omega
  have houtlt : C.output < m+C.size := by
    have h := (List.getElem?_eq_some_iff.mp hgg).1
    change C.output < m+C.gates.length
    dsimp [m] at *; omega
  have miss (x : I → J → Fin q) : ∃ a, ∀ t ∈ rows a, ¬∀ i j, x i j ∈ B t i j := by
    let y := fun p : P => x p.1 p.2
    let f := fun p => some (y p)
    have hf : ¬ val C C.output (fullG (G f)) := by simp [isPos,f]
    obtain ⟨z,hnec,hz,D,hD⟩ := witness ops pos (full_len _) C.output houtlt (fun _ _ h => h) hf hd (by
      intro j g he hg hgop
      have hj : j = C.output-m := by omega
      subst j
      have heq : g = gg := Option.some.inj (hg.symm.trans hgg)
      subst g
      simp [op] at hgop)
    let a : M := ⟨z,mem_filter.mpr ⟨mem_univ _,hnec,D,hD⟩⟩
    refine ⟨a,fun t ht hh => hz (((prop a).2.choose_spec _ (full_len _)).mpr ?_)⟩
    obtain ⟨ht,hA⟩ := mem_filter.mp ht
    exact ⟨t,ht,fits_of_allowed S sc y (L t) hA (fun p => hh p.1 p.2)⟩
  have rep (x : I → J → Fin q) (i : I) (j : J) (a : M) : ∃ t ∈ rows a,
      (B t i j).Nonempty ∧ ∀ h l, (h,l) ≠ (i,j) → x h l ∈ B t h l := by
    let p : P := (i,j)
    let f := Function.update (fun v : P => some (x v.1 v.2)) p none
    have hp : f p = none := Function.update_self ..
    have hv := (prop a).1 _ (full_len _) ((isPos f).mpr ⟨p,hp⟩)
    obtain ⟨t,ht,hf⟩ := ((prop a).2.choose_spec _ (full_len _)).mp hv
    have hh : fits (L t) (G f) := hf
    exact ⟨t,mem_filter.mpr ⟨ht,valid_of_fits S sc hh⟩,repair_allowed S sc dis L avoid hk f p hp t hh,
      fun h l hne => allowed_of_fits S sc dis hh (Function.update_of_ne hne ..)⟩
  have hrb := rectangle_bound B rows miss rep d W r hW hD (by simp [J,q])
    (by simpa [T] using termBound) (by simp [I])
  have hc : Fintype.card M ≤ m+C.size := by simpa [M] using card_le_univ (rowsAt C m)
  have hq' : 1 ≤ (k.choose 2 : ℝ) := by exact_mod_cast hq
  have hnon : 0 ≤ 1-1/(k.choose 2:ℝ)^W := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (one_le_pow₀ hq'))
  calc
    1 ≤ (Fintype.card M : ℝ) * (1-1/(k.choose 2:ℝ)^W)^r := by simpa [q] using hrb
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (pow_nonneg hnon _)


theorem small_geom (Q : ℝ) (hQ : 1 ≤ Q) (D e : ℕ) : ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
    (D:ℝ)*(r:ℝ)^e*(1-1/Q)^r < 1 := by
  let l := e+1
  have hQp : 0 < Q := by linarith
  let C := (2*Q)^l * (l.factorial : ℝ)
  obtain ⟨R,hR⟩ := exists_nat_gt ((D:ℝ)*C)
  refine ⟨max R (2*l+1),fun r hr => ?_⟩
  have hh : (D:ℝ)*C < r := hR.trans_le (by exact_mod_cast (le_max_left R (2*l+1)).trans hr)
  have hr' : 2*l+1 ≤ r := (le_max_right _ _).trans hr
  have hl : l < r+1 := by omega
  have hterm := single_le_sum (s := range (r+1)) (f := fun j => (1/Q)^j * (1:ℝ)^(r-j) * (r.choose j : ℝ))
    (fun i _ => by positivity) (mem_range.mpr hl)
  rw [← add_pow] at hterm
  simp only [one_pow,mul_one] at hterm
  have hc := Nat.pow_le_choose (α := ℝ) l r
  have hc' := (div_le_iff₀ (by positivity : (0:ℝ) < l.factorial)).mp hc
  have h2 : (r:ℝ) ≤ 2*((r+1-l:ℕ):ℝ) := by exact_mod_cast (show r ≤ 2*(r+1-l) by omega)
  have hp := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ r) h2 l
  rw [mul_pow] at hp
  have hlow : (r:ℝ)^l ≤ C*(1/Q+1)^r := by
    have h3 := (mul_le_mul_of_nonneg_left hc' (by positivity : (0:ℝ) ≤ 2^l))
    have h4 := mul_le_mul_of_nonneg_left hterm (by positivity : (0:ℝ) ≤ C)
    refine (hp.trans h3).trans (le_trans (le_of_eq ?_) h4)
    dsimp [C]
    rw [mul_pow,div_pow,one_pow]
    field_simp
  have hpos : 0 < (r:ℝ)^e := by
    have : 0 < r := by omega
    positivity
  have hs := mul_lt_mul_of_pos_right hh hpos
  have hC : 0 < C := by dsimp [C]; positivity
  have hlt : (D:ℝ)*(r:ℝ)^e < (1/Q+1)^r := by
    apply (lt_of_mul_lt_mul_left (a := C) _ hC.le)
    calc
      C * ((D:ℝ)*(r:ℝ)^e) < (r:ℝ)^l := by simpa [l,pow_succ,mul_comm,mul_assoc,mul_left_comm] using hs
      _ ≤ _ := hlow
  have hnon : 0 ≤ 1-1/Q := sub_nonneg.mpr ((div_le_one hQp).mpr hQ)
  have hbase : (1/Q+1)*(1-1/Q) ≤ 1 := by nlinarith [sq_nonneg (1/Q)]
  have hprod : (1/Q+1)^r*(1-1/Q)^r ≤ 1 := by
    rw [← mul_pow]; exact pow_le_one₀ (by positivity) hbase
  by_cases hz : (1-1/Q)^r = 0
  · rw [hz,mul_zero]; exact zero_lt_one
  · exact (mul_lt_mul_of_pos_right hlt (lt_of_le_of_ne (pow_nonneg hnon _) (Ne.symm hz))).trans_le hprod

theorem size_budget (k : ℕ) (hk : 4 ≤ k) : ∃ c : ℝ, 0 < c ∧ ∀ (n s : ℕ), 0 < s →
    (∀ d W r : ℕ, 0 < W → 0 < r → 1 ≤ d →
      2*tri n+s < (n - (W*r*(k.choose 2*d))*k).choose k → 2*tri n+s < d^W →
      1 ≤ ((2*tri n+s : ℕ):ℝ) * (1-1/(k.choose 2 : ℝ)^W)^r) →
    c*(n:ℝ)^k ≤ (s:ℝ) := by
  let W := 2*k+1
  let q := k.choose 2
  let F := 2^k*k.factorial
  let H := 2*F
  let K := 4*(W*q*k+k+1)
  let D := 2*(4*K)^k
  have hW : 0 < W := Nat.succ_pos _
  have hq : 0 < q := Nat.choose_pos (by omega)
  have hF : 0 < F := by dsimp [F]; positivity
  have hH : 0 < H := by dsimp [H]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hQ : (1:ℝ) ≤ (q:ℝ)^W := one_le_pow₀ (by exact_mod_cast hq)
  obtain ⟨R,hR⟩ := small_geom ((q:ℝ)^W) hQ D (2*k)
  let R' := max (max R (D+1)) 1
  let N := max (R'^2*K) (H+4*k+1)
  let M := max H (N^k)
  have hM : 0 < M := hH.trans_le (le_max_left _ _)
  refine ⟨1/(M:ℝ),by positivity,fun n s hs hc => ?_⟩
  suffices hn : n^k ≤ M*s by
    rw [one_div,inv_mul_eq_div,div_le_iff₀ (by exact_mod_cast hM)]
    exact_mod_cast (hn.trans_eq (Nat.mul_comm M s))
  by_cases hn : n < N
  · exact (Nat.pow_le_pow_left hn.le _).trans ((le_max_right _ _).trans (Nat.le_mul_of_pos_right _ hs))
  have nbig : N ≤ n := by omega
  have nlb := (le_max_right (R'^2*K) (H+4*k+1)).trans nbig
  have hnpos : 0 < n := by omega
  let r := (n/K).sqrt
  have hr' : R' ≤ r := by
    by_contra! hh
    have h1 := Nat.sqrt_lt.mp (show (n/K).sqrt < R' from hh)
    have h2 := (Nat.le_div_iff_mul_le hK).mpr ((le_max_left (R'^2*K) (H+4*k+1)).trans nbig)
    nlinarith only [h1,h2]
  have hr : 0 < r := (le_max_right _ _).trans hr'
  have hrR : R ≤ r := ((le_max_left _ _).trans (le_max_left _ _)).trans hr'
  have hrD : D < r := ((le_max_right _ _).trans (le_max_left _ _)).trans hr'
  have hnr : r^2*K ≤ n := (Nat.mul_le_mul_right K (Nat.sqrt_le' (n/K))).trans (Nat.div_mul_le_self _ _)
  have hnr' : n ≤ (4*K)*r^2 := by
    have hlt := Nat.lt_mul_of_div_lt (Nat.lt_succ_sqrt' (n/K)) hK
    change n < (r+1)^2*K at hlt
    have hsq : (r+1)^2 ≤ 4*r^2 := by
      have hh := Nat.pow_le_pow_left (by omega : r+1 ≤ 2*r) 2
      simpa [mul_pow] using hh
    exact hlt.le.trans (by simpa [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using Nat.mul_le_mul_right K hsq)
  by_contra! hsmall
  have hsize : H*s < n^k := lt_of_le_of_lt (Nat.mul_le_mul_right s (le_max_left H (N^k))) hsmall
  have hs' : s ≤ n^k := (Nat.le_mul_of_pos_left _ hH).trans hsize.le
  have hm : 2*tri n ≤ n^2 := by
    unfold tri
    calc
      _ ≤ n*(n-1) := by omega
      _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul_left _ (Nat.sub_le ..)
  have he : n^2 ≤ n^k := Nat.pow_le_pow_right hnpos (by omega)
  have hp : n^k ≤ (4*K)^k*r^(2*k) := by
    simpa [mul_pow,← pow_mul] using Nat.pow_le_pow_left hnr' k
  have total : 2*tri n+s ≤ D*r^(2*k) := by
    dsimp [D]; nlinarith only [hm.trans he,hs',hp]
  have terms : 2*tri n+s < r^W := by
    rw [show W = 2*k+1 from rfl,pow_succ]
    exact total.trans_lt (by simpa [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_right hrD (pow_pos hr (2*k)))
  let b := W*r*(q*r)*k
  have hblk : 4*b ≤ n := by
    apply le_trans _ hnr
    dsimp [b,K]; ring_nf; omega
  have hremain : n ≤ 2*(n-b+1-k) := by omega
  have hch := (div_le_iff₀ (by positivity : (0:ℝ) < k.factorial)).mp (Nat.pow_le_choose (α := ℝ) k (n-b))
  have hch' : (n-b+1-k)^k ≤ (n-b).choose k * k.factorial := by exact_mod_cast hch
  have lower : n^k ≤ F*(n-b).choose k := by
    apply (Nat.pow_le_pow_left hremain k).trans
    rw [mul_pow]
    exact (Nat.mul_le_mul_left _ hch').trans_eq (by dsimp [F]; ring)
  have hm' : H*(2*tri n) < n^k := by
    have ht : H < n := by omega
    have h3 : n^3 ≤ n^k := Nat.pow_le_pow_right hnpos (by omega)
    calc
      _ ≤ H*n^2 := Nat.mul_le_mul_left _ hm
      _ < n^3 := by simpa [pow_succ,Nat.mul_comm] using Nat.mul_lt_mul_of_pos_right ht (pow_pos hnpos 2)
      _ ≤ _ := h3
  have packBound : 2*tri n+s < (n-b).choose k := by
    have hlt : F*(2*tri n+s) < F*(n-b).choose k := by
      dsimp [H] at hm' hsize
      nlinarith only [hm',hsize,lower]
    exact Nat.lt_of_mul_lt_mul_left hlt
  have bad := hc r W r hW hr hr packBound terms
  have hnon : 0 ≤ 1-1/(q:ℝ)^W := sub_nonneg.mpr ((div_le_one (by positivity)).mpr hQ)
  have hcast : ((2*tri n+s : ℕ):ℝ) ≤ (D:ℝ)*(r:ℝ)^(2*k) := by exact_mod_cast total
  exact bad.not_gt ((mul_le_mul_of_nonneg_right hcast (pow_nonneg hnon r)).trans_lt (hR r hrR))

end PEqualNP.Outside.L_clb_861

theorem PEqualNP.Outside.L_clb_861 : ∀ (k : ℕ), 4 ≤ k → ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), k ≤ n →
  (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) →
  C.depth (2 * n.choose 2) ≤ 3 →
  (2 * n.choose 2 ≤ C.output ∧ ∃ g : PEqualNP.CircuitLowerBounds.Gate, C.gates[C.output - 2 * n.choose 2]? = some g ∧ g.op = PEqualNP.CircuitLowerBounds.GateOp.and) →
  (∀ x : List Bool, x.length = n.choose 2 →
    (C.eval (x ++ x.map (fun b => !b)) = true ↔
      ∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
        x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) →
  c * (n : ℝ) ^ k ≤ (C.size : ℝ) := by
  intro k hk
  obtain ⟨c,hc,h⟩ := PEqualNP.Outside.L_clb_861.size_budget k hk
  refine ⟨c,hc,fun n C _ ops hd hout spec => ?_⟩
  apply h n C.size
  · obtain ⟨_,g,hg,_⟩ := hout
    exact Nat.zero_lt_of_lt (List.getElem?_eq_some_iff.mp hg).1
  · intro d W r hW hr hD hpack hterm
    apply PEqualNP.Outside.L_clb_861.obstruct C (by omega) ops
      (by simpa only [Nat.choose_two_right] using hd)
      (by simpa only [Nat.choose_two_right] using hout) _ d W r hW hr hD hpack hterm
    intro G
    exact (spec (PEqualNP.Outside.L_clb_861.rawG G) (by rw [PEqualNP.Outside.L_clb_861.raw_len,Nat.choose_two_right])).trans
      (PEqualNP.Outside.L_clb_861.clq_iff G)
