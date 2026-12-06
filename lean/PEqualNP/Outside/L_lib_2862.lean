import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2862_aux

theorem median {α : Type} [DecidableEq α] (F : Finset α) (hn : F.Nonempty) (f : α → ℤ) :
    ∃ t : ℤ, 2*(F.filter (fun i => f i < t)).card ≤ F.card ∧
      2*(F.filter (fun i => t < f i)).card ≤ F.card := by
  classical
  let count (t : ℤ) := (F.filter (fun i => f i ≤ t)).card
  let G := F.filter (fun i => F.card ≤ 2*count (f i))
  obtain ⟨z,hz,hmax⟩ := F.exists_max_image f hn
  have cz : count (f z) = F.card := congrArg Finset.card (Finset.filter_true_of_mem hmax)
  have gz : z ∈ G := Finset.mem_filter.mpr ⟨hz,by omega⟩
  obtain ⟨a,ha,least⟩ := G.exists_min_image f ⟨z,gz⟩
  refine ⟨f a,?_,?_⟩
  · let B := F.filter (fun i => f i < f a)
    by_contra! bad
    have hb : B.Nonempty := Finset.card_pos.mp (by change 0 < (F.filter _).card; omega)
    obtain ⟨b,hb,hbig⟩ := B.exists_max_image f hb
    have hsub : B ⊆ F.filter (fun i => f i ≤ f b) := fun i hi =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,hbig i hi⟩
    have cb : B.card ≤ count (f b) := Finset.card_le_card hsub
    have bf := Finset.mem_filter.mp hb
    have bg : b ∈ G := Finset.mem_filter.mpr ⟨bf.1,by change F.card < 2*B.card at bad; omega⟩
    exact (not_lt_of_ge (least b bg)) bf.2
  · have h := F.card_filter_add_card_filter_not (fun i => f i ≤ f a)
    simp only [not_le] at h
    have hh : F.card ≤ 2*count (f a) := (Finset.mem_filter.mp ha).2
    dsimp only [count] at hh
    omega

abbrev Cell := ℤ × ℤ

def cut (lo hi r : ℤ) (p : Cell) := p.1 = lo ∨ p.1 = hi ∨ (lo < p.1 ∧ p.1 < hi ∧ p.2 = r)

def region (lo hi r : ℤ) (p : Cell) : Nat :=
  if p.1 < lo then 0 else if hi < p.1 then 1 else if p.2 < r then 2 else 3

theorem nearRegion {lo hi r : ℤ} {p q : Cell} (hp : ¬cut lo hi r p) (hq : ¬cut lo hi r q)
    (adj : (p.1-q.1).natAbs + (p.2-q.2).natAbs = 1) :
    region lo hi r p = region lo hi r q := by
  unfold cut at hp hq
  have near (x y : ℤ) (hh : (x-y).natAbs ≤ 1) : x ≤ y+1 ∧ y ≤ x+1 := by omega
  have := near _ _ (show (p.1-q.1).natAbs ≤ 1 by omega)
  have := near _ _ (show (p.2-q.2).natAbs ≤ 1 by omega)
  unfold region
  repeat' split
  all_goals omega

theorem sparse (U : Finset Cell) (t : Nat) (ht : U.card < t*t) (a : ℤ) :
    ∃ x ∈ Finset.Ico a (a+t), (U.filter (fun p => p.1 = x)).card ≤ t := by
  classical
  let I := Finset.Ico a (a+t)
  have hI : I.card = t := by simp [I,Int.card_Ico]
  by_contra! h
  have sum := Finset.sum_le_sum (s := I) (fun x hx => (h x hx).le)
  rw [Finset.sum_card_fiberwise_eq_card_filter,Finset.sum_const,Nat.nsmul_eq_mul,hI] at sum
  exact (not_le_of_gt ht) (sum.trans (Finset.card_filter_le _ _))

theorem balanced (m : Nat) (hm : 2 ≤ m) (key : Nat → Nat) (B : Nat)
    (hB : ∀ i < m, key i < B)
    (fib : ∀ k, 2*((Finset.range m).filter (fun i => key i = k)).card ≤ m) :
    ∃ t, let a := ((Finset.range m).filter (fun i => key i < t)).card
      m ≤ 4*a ∧ m ≤ 4*(m-a) := by
  classical
  let F := Finset.range m
  let A (t : Nat) := F.filter (fun i => key i < t)
  let P (t : Nat) := m ≤ 4*(A t).card
  have ex : ∃ t, P t := by
    refine ⟨B,?_⟩
    have he : A B = F := Finset.filter_true_of_mem (fun i hi => hB i (Finset.mem_range.mp hi))
    dsimp [P]
    rw [he,Finset.card_range]
    omega
  let t := Nat.find ex
  have high : m ≤ 4*(A t).card := Nat.find_spec ex
  have nz : t ≠ 0 := by
    intro eq
    simp [eq,A] at high
    omega
  have low : ¬P (t-1) := Nat.find_min ex (show t-1 < t by omega)
  change ¬m ≤ 4*(A (t-1)).card at low
  have sub : A t ⊆ A (t-1) ∪ F.filter (fun i => key i = t-1) := by
    intro i hi
    obtain ⟨hf,hk⟩ := Finset.mem_filter.mp hi
    by_cases he : key i = t-1
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hf,he⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hf,by omega⟩)
  have size := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have small : 2*(F.filter (fun i => key i = t-1)).card ≤ m := fib _
  exact ⟨t,high,by change m ≤ 4*(m-(A t).card); omega⟩

theorem fiberBound (m : Nat) (hm : 2 ≤ m) (place : Nat → Cell)
    (lo hi mid row : ℤ) (hl : lo ≤ mid) (hh : mid ≤ hi)
    (hx : 2*((Finset.range m).filter (fun i => (place i).1 < mid)).card ≤ m)
    (hx' : 2*((Finset.range m).filter (fun i => mid < (place i).1)).card ≤ m)
    (hy : 2*((Finset.range m).filter (fun i => (place i).2 < row)).card ≤ m)
    (hy' : 2*((Finset.range m).filter (fun i => row < (place i).2)).card ≤ m) :
    let key := fun i => if @decide (cut lo hi row (place i)) (Classical.propDecidable _) then
      4+i else region lo hi row (place i)
    ∀ k, 2*((Finset.range m).filter (fun i => key i = k)).card ≤ m := by
  classical
  intro key k
  let F := Finset.range m
  let A := F.filter (fun i => key i = k)
  have fw {p : Nat → Prop} [DecidablePred p] (h : ∀ i ∈ A, p i) (hs : 2*(F.filter p).card ≤ m) :
      2*A.card ≤ m := by
    have hsub : A ⊆ F.filter p := fun i hi => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,h i hi⟩
    exact (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub)).trans hs
  have spec (i) (ha : i ∈ A) :
      (4+i = k) ∨ (¬ cut lo hi row (place i) ∧ region lo hi row (place i) = k) := by
    have he := (Finset.mem_filter.mp ha).2
    change (if decide (cut lo hi row (place i)) then 4+i else region lo hi row (place i)) = k at he
    by_cases hc : cut lo hi row (place i) <;> simp [hc] at he <;> tauto
  have reg (i) (hc : ¬cut lo hi row (place i)) :
      (region lo hi row (place i) = 0 ∧ (place i).1 < mid) ∨
      (region lo hi row (place i) = 1 ∧ mid < (place i).1) ∨
      (region lo hi row (place i) = 2 ∧ (place i).2 < row) ∨
      (region lo hi row (place i) = 3 ∧ row < (place i).2) := by
    unfold region cut at *
    repeat' split
    all_goals omega
  by_cases h0 : k = 0
  · apply fw _ hx
    intro i hi
    rcases spec i hi with h | ⟨hc,he⟩
    · omega
    · have := reg i hc
      omega
  by_cases h1 : k = 1
  · apply fw _ hx'
    intro i hi
    rcases spec i hi with h | ⟨hc,he⟩
    · omega
    · have := reg i hc
      omega
  by_cases h2 : k = 2
  · apply fw _ hy
    intro i hi
    rcases spec i hi with h | ⟨hc,he⟩
    · omega
    · have := reg i hc
      omega
  by_cases h3 : k = 3
  · apply fw _ hy'
    intro i hi
    rcases spec i hi with h | ⟨hc,he⟩
    · omega
    · have := reg i hc
      omega
  have only (i) (hi : i ∈ A) : 4+i = k := by
    rcases spec i hi with h | ⟨hc,he⟩
    · exact h
    · have := reg i hc
      omega
  have one : A.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj => by
    have := only i hi
    have := only j hj
    omega
  change 2*A.card ≤ m
  omega

theorem main (m W : Nat) (hm : 2 ≤ m) (_hw : m ≤ W)
    (U : Finset Cell) (place : Nat → Cell) (_hp : ∀ u < W, place u ∈ U) :
    ∃ lo hi row : ℤ, lo < hi ∧ (hi-lo).natAbs ≤ 2*(Nat.sqrt U.card+1) ∧
      let Z := U.filter (fun x => x.1 = lo ∨ x.1 = hi ∨
        (lo < x.1 ∧ x.1 < hi ∧ x.2 = row))
      Z.card ≤ 4*(Nat.sqrt U.card+1) ∧ ∃ side : Nat → Bool,
      let left := ((Finset.range m).filter (fun i => side i = true)).card
      m ≤ 4*left ∧ m ≤ 4*(m-left) ∧
      ∀ u < W, ∀ v < W, side u ≠ side v →
        ∀ net ⊆ U, place u ∈ net → place v ∈ net →
          Relation.ReflTransGen (fun x y : Cell => x ∈ net ∧ y ∈ net ∧
            (x.1-y.1).natAbs + (x.2-y.2).natAbs = 1)
            (place u) (place v) → ¬ Disjoint net Z := by
  classical
  let t := Nat.sqrt U.card+1
  have ht : U.card < t*t := Nat.lt_succ_sqrt _
  have nonempty : (Finset.range m).Nonempty := ⟨0,Finset.mem_range.mpr (by omega)⟩
  obtain ⟨mid,hx,hx'⟩ := median _ nonempty (fun i => (place i).1)
  obtain ⟨row,hy,hy'⟩ := median _ nonempty (fun i => (place i).2)
  obtain ⟨lo,hlo,loSize⟩ := sparse U t ht (mid-t)
  obtain ⟨hi,hhi,hiSize⟩ := sparse U t ht mid
  obtain ⟨loL,loR⟩ := Finset.mem_Ico.mp hlo
  obtain ⟨hiL,hiR⟩ := Finset.mem_Ico.mp hhi
  have lh : lo < hi := by omega
  have width : (hi-lo).natAbs ≤ 2*t := by omega
  refine ⟨lo,hi,row,lh,width,?_,?_⟩
  · let L := U.filter (fun p => p.1 = lo)
    let H := U.filter (fun p => p.1 = hi)
    let R := U.filter (fun p => lo < p.1 ∧ p.1 < hi ∧ p.2 = row)
    have rcard : R.card ≤ (Finset.Ioo lo hi).card := by
      apply Finset.card_le_card_of_injOn Prod.fst
      · intro p hp
        have h := (Finset.mem_filter.mp hp).2
        exact Finset.mem_Ioo.mpr ⟨h.1,h.2.1⟩
      · intro p hp q hq eq
        exact Prod.ext eq ((Finset.mem_filter.mp hp).2.2.2.trans (Finset.mem_filter.mp hq).2.2.2.symm)
    rw [Int.card_Ioo] at rcard
    have sub : U.filter (fun x => x.1 = lo ∨ x.1 = hi ∨ (lo < x.1 ∧ x.1 < hi ∧ x.2 = row)) ⊆
        L ∪ H ∪ R := by
      intro p hp
      obtain ⟨hu,hl | hh | hr⟩ := Finset.mem_filter.mp hp
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu,hl⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu,hh⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu,hr⟩)
    apply (Finset.card_le_card sub).trans
    have := Finset.card_union_le (L ∪ H) R
    have := Finset.card_union_le L H
    change L.card ≤ t at loSize
    change H.card ≤ t at hiSize
    change (L ∪ H ∪ R).card ≤ 4*t
    omega
  · let key (i : Nat) := if decide (cut lo hi row (place i)) then 4+i else region lo hi row (place i)
    simp only [Finset.card_range] at hx hx' hy hy'
    have fib := fiberBound m hm place lo hi mid row (by omega) hiL hx hx' hy hy'
    obtain ⟨k,hk,hk'⟩ := balanced m hm key (m+4) (by
      intro i hi
      unfold key region
      repeat' split
      all_goals omega) fib
    refine ⟨fun i => decide (key i < k),?_,?_,?_⟩
    · simpa only [decide_eq_true_eq] using hk
    · simpa only [decide_eq_true_eq] using hk'
    · intro u _ v _ diff net sub hu hv path dis
      have off {p} (h : p ∈ net) : ¬cut lo hi row p :=
        fun hc => Finset.disjoint_left.mp dis h (Finset.mem_filter.mpr ⟨sub h,hc⟩)
      have unchanged {a b : Cell}
          (path : Relation.ReflTransGen (fun x y : Cell => x ∈ net ∧ y ∈ net ∧
            (x.1-y.1).natAbs+(x.2-y.2).natAbs = 1) a b) : region lo hi row a = region lo hi row b := by
        induction path with
        | refl => rfl
        | tail _ h ih => exact ih.trans (nearRegion (off h.1) (off h.2.1) h.2.2)
      exact diff (by simp only [key,decide_eq_false (off hu),decide_eq_false (off hv),Bool.false_eq_true,
        ite_false,unchanged path])

noncomputable def canonical {α : Type} (p : α → Prop) (U : Finset α) :=
  @Finset.filter α p (fun x => Classical.propDecidable (p x)) U

theorem canonical_eq {α : Type} (p : α → Prop) [d : DecidablePred p] (U : Finset α) :
    U.filter p = canonical p U := by
  unfold canonical
  rw [Subsingleton.elim d (fun x => Classical.propDecidable (p x))]

end PEqualNP.Outside.L_lib_2862_aux

theorem PEqualNP.Outside.L_lib_2862 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ m W : Nat, 2 ≤ m → m ≤ W →
  let Cell := ℤ × ℤ
  let adj := fun (x y : Cell) => (x.1-y.1).natAbs + (x.2-y.2).natAbs = 1
  ∀ (U : Finset Cell) (place : Nat → Cell), (∀ u < W, place u ∈ U) →
    ∃ lo hi row : ℤ, lo < hi ∧ (hi-lo).natAbs ≤ 2*(Nat.sqrt U.card+1) ∧
      let Z := U.filter (fun x => x.1 = lo ∨ x.1 = hi ∨
        (lo < x.1 ∧ x.1 < hi ∧ x.2 = row))
      Z.card ≤ 4*(Nat.sqrt U.card+1) ∧ ∃ side : Nat → Bool,
      let left := ((Finset.range m).filter (fun i => side i = true)).card
      m ≤ 4*left ∧ m ≤ 4*(m-left) ∧
      ∀ u < W, ∀ v < W, side u ≠ side v →
        ∀ net ⊆ U, place u ∈ net → place v ∈ net →
          Relation.ReflTransGen (fun x y : Cell => x ∈ net ∧ y ∈ net ∧ adj x y)
            (place u) (place v) → ¬ Disjoint net Z := by
  intro m W hm hw
  dsimp only
  intro U place hp
  obtain ⟨lo,hi,r,lh,wid,hz,side,hl,hr,hnet⟩ := L_lib_2862_aux.main m W hm hw U place hp
  simp only [L_lib_2862_aux.canonical_eq] at hz hl hr hnet ⊢
  exact ⟨lo,hi,r,lh,wid,hz,side,hl,hr,hnet⟩
