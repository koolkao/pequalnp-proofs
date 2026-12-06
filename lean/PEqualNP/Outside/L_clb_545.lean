import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_545

private abbrev Vert (n : ℕ) := Finset (Fin n)
private abbrev fam (n : ℕ) := Finset (Vert n)
private abbrev Col (N m : ℕ) := Fin N → Fin m

private def rainbow {N m} (a : Vert N) (c : Col N m) := Set.InjOn c (a : Set (Fin N))

private theorem rainPair {N m} (i j : Fin N) (h : i ≠ j) (c : Col N m) :
    rainbow {i,j} c ↔ c i ≠ c j := by
  constructor
  · intro hr he
    exact h (hr (by simp) (by simp) he)
  · intro hn x hx y hy he
    simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> grind

private theorem colCount {N m} (S : Finset (Col N m)) (u v : Fin N) (huv : u ≠ v)
    (stable : ∀ c ∈ S, ∀ z, Function.update c u z ∈ S) :
    (S.filter (fun c => c u = c v)).card * m ≤ S.card := by
  classical
  let T := S.filter (fun c => c u = c v)
  let f (x : T × Fin m) : S := ⟨Function.update x.1.val u x.2,
    stable _ (Finset.mem_filter.mp x.1.property).1 _⟩
  have hf : Function.Injective f := by
    rintro ⟨⟨a,ha⟩,i⟩ ⟨⟨b,hb⟩,j⟩ he
    have he' : Function.update a u i = Function.update b u j := congrArg Subtype.val he
    have hv : a v = b v := by simpa [Function.update_of_ne huv.symm] using congrFun he' v
    refine Prod.ext (Subtype.ext (funext fun w => ?_)) (by simpa using congrFun he' u)
    by_cases hw : w = u
    · subst w
      exact (Finset.mem_filter.mp ha).2.trans (hv.trans (Finset.mem_filter.mp hb).2.symm)
    · simpa [Function.update_of_ne hw] using congrFun he' w
  simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,T] using Fintype.card_le_of_injective f hf

open Classical in
private theorem failCount {N m} (S : Finset (Col N m)) (a C : Vert N)
    (hC : ∀ c ∈ S, rainbow C c)
    (stable : ∀ u ∈ a, u ∉ C → ∀ c ∈ S, ∀ z, Function.update c u z ∈ S) :
    (S.filter (fun c => ¬rainbow a c)).card * m ≤ (a.card.choose 2)*S.card := by
  classical
  let bad (e : Vert N) := S.filter fun c => ¬rainbow e c
  have he (e) (he : e ∈ a.powersetCard 2) : (bad e).card * m ≤ S.card := by
    obtain ⟨hes,hec⟩ := Finset.mem_powersetCard.mp he
    obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp hec
    have hi : i ∈ a := hes (by simp)
    have hj : j ∈ a := hes (by simp)
    by_cases hiC : i ∈ C
    · by_cases hjC : j ∈ C
      · have hh : bad {i,j} = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro c hc
          obtain ⟨hS,hn⟩ := Finset.mem_filter.mp hc
          exact hn ((hC c hS).mono (Finset.insert_subset hiC (Finset.singleton_subset_iff.mpr hjC)))
        simp [hh]
      · simpa [bad,rainPair i j hij,eq_comm] using colCount S j i hij.symm (stable j hj hjC)
    · simpa [bad,rainPair i j hij] using colCount S i j hij (stable i hi hiC)
  have hs : S.filter (fun c => ¬rainbow a c) ⊆ (a.powersetCard 2).biUnion bad := by
    intro c hc
    obtain ⟨hm,hn⟩ := Finset.mem_filter.mp hc
    unfold rainbow Set.InjOn at hn
    push Not at hn
    obtain ⟨i,hi,j,hj,heq,hij⟩ := hn
    exact Finset.mem_biUnion.mpr ⟨{i,j},Finset.mem_powersetCard.mpr
      ⟨Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj),Finset.card_pair hij⟩,
        Finset.mem_filter.mpr ⟨hm,fun h => (rainPair i j hij c).mp h heq⟩⟩
  calc
    _ ≤ (∑ e ∈ a.powersetCard 2, (bad e).card) * m :=
      Nat.mul_le_mul_right _ ((Finset.card_le_card hs).trans Finset.card_biUnion_le)
    _ ≤ ∑ _e ∈ a.powersetCard 2, S.card := by rw [Finset.sum_mul]; exact Finset.sum_le_sum he
    _ = _ := by simp

private theorem rainUpdate {N m} {a : Vert N} {u : Fin N} (h : u ∉ a) (c : Col N m) (z : Fin m) :
    rainbow a (Function.update c u z) ↔ rainbow a c := by
  have eq (i : Fin N) (hi : i ∈ a) : Function.update c u z i = c i :=
    Function.update_of_ne (show i ≠ u from fun he => h (he ▸ hi)) _ _
  constructor <;> intro H i hi j hj he
  · exact H hi hj (by simpa only [eq i hi,eq j hj] using he)
  · exact H hi hj (by simpa only [eq i hi,eq j hj] using he)

private noncomputable def failing {N m} (C : Vert N) (P : fam N) : Finset (Col N m) := by
  classical
  exact Finset.univ.filter (fun c => rainbow C c ∧ ∀ a ∈ P, ¬rainbow a c)

private theorem flowerCount {N m l} (C : Vert N) (P : fam N)
    (ha : ∀ a ∈ P, a.card ≤ l)
    (hI : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → a ∩ b = C) :
    (failing (m := m) C P).card * m^P.card ≤ (l.choose 2)^P.card * m^N := by
  classical
  induction P using Finset.induction_on with
  | empty => simpa [Col] using Finset.card_le_univ (failing (m := m) C ∅)
  | insert a P haP ih =>
    let S := failing (m := m) C P
    have h (p) (hp : p ∈ P) := Finset.mem_insert_of_mem (b := a) hp
    have hb := ih (fun p hp => ha p (h p hp)) (fun p hp q hq => hI p (h p hp) q (h q hq))
    have hi : failing (m := m) C (insert a P) = S.filter (fun c => ¬rainbow a c) := by
      ext c
      simp [failing,S,and_left_comm,and_comm]
    rw [hi,Finset.card_insert_of_notMem haP,pow_succ, pow_succ]
    have hf := failCount S a C
      (fun _ hc => (Finset.mem_filter.mp hc).2.1) (by
        intro u hu huC c hc z
        obtain ⟨hcC,hcP⟩ := (Finset.mem_filter.mp hc).2
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _,(rainUpdate huC c z).mpr hcC,fun p hp hr => hcP p hp ?_⟩
        apply (rainUpdate _ c z).mp hr
        intro hup
        apply huC
        rw [← hI a (Finset.mem_insert_self ..) p (h p hp) (fun he => haP (he ▸ hp))]
        exact Finset.mem_inter.mpr ⟨hu,hup⟩)
    calc
      _ = ((S.filter (fun c => ¬rainbow a c)).card*m)*m^P.card := by ring
      _ ≤ (a.card.choose 2 * S.card)*m^P.card := Nat.mul_le_mul_right _ hf
      _ ≤ (l.choose 2)*(S.card*m^P.card) := by
        rw [← Nat.mul_assoc]
        gcongr
        exact ha a (Finset.mem_insert_self ..)
      _ ≤ _ := by
        rw [Nat.mul_right_comm _ (l.choose 2), Nat.mul_comm _ (l.choose 2)]
        exact Nat.mul_le_mul_left _ hb


private def petals {n} (C : Vert n) (P : fam n) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, a ≠ b → a ∩ b = C

private def strong {n} (F : fam n) (C : Vert n) (d : ℕ) : Prop :=
  C ∈ F ∨ ∃ P ⊆ F, d ≤ P.card ∧ petals C P ∧ ∀ a ∈ P, C ⊆ a

private theorem coverCore {n l d} (F : fam n) (C : Vert n)
    (hsize : ∀ a ∈ F, a.card ≤ l) (h : ¬ strong F C d) :
    ∃ V : Vert n, V.card ≤ (d-1)*(l-C.card) ∧ Disjoint V C ∧
      ∀ a ∈ F, C ⊆ a → ∃ x ∈ V, x ∈ a := by
  classical
  let pool := F.powerset.filter fun P => petals C P ∧ ∀ a ∈ P, C ⊆ a
  obtain ⟨P,hP,hmax⟩ := Finset.exists_max_image pool Finset.card
    (show pool.Nonempty from ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp [petals]⟩⟩)
  obtain ⟨hPs,hPet,hsub⟩ := Finset.mem_filter.mp hP
  have hs := Finset.mem_powerset.mp hPs
  have hlt : P.card < d := lt_of_not_ge fun hd => h (Or.inr ⟨P,hs,hd,hPet,hsub⟩)
  let V := P.biUnion fun a => a \ C
  refine ⟨V,?_,?_,?_⟩
  · calc
      V.card ≤ ∑ a ∈ P, (a \ C).card := Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ P, (l-C.card) := Finset.sum_le_sum fun a ha => by
        rw [Finset.card_sdiff_of_subset (hsub a ha)]
        exact Nat.sub_le_sub_right (hsize a (hs ha)) _
      _ ≤ _ := by simp; gcongr; omega
  · exact Finset.disjoint_left.mpr fun x hx hc => by
      obtain ⟨a,_,ha⟩ := Finset.mem_biUnion.mp hx
      exact (Finset.mem_sdiff.mp ha).2 hc
  · intro a ha hCa
    by_contra! hm
    have hi (b) (hb : b ∈ P) : a ∩ b = C := by
      apply Finset.Subset.antisymm _ (Finset.subset_inter hCa (hsub b hb))
      intro x hx
      obtain ⟨hxa,hxb⟩ := Finset.mem_inter.mp hx
      by_contra hn
      exact hm x (Finset.mem_biUnion.mpr ⟨b,hb,Finset.mem_sdiff.mpr ⟨hxb,hn⟩⟩) hxa
    have hn : a ∉ P := by
      intro ham
      have eq : a = C := by simpa using hi a ham
      exact h (Or.inl (eq ▸ ha))
    have hin : insert a P ∈ pool := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset ha hs),?_,?_⟩
      · intro b hb z hz hne
        rcases Finset.mem_insert.mp hb with he | hb
        · subst b
          rcases Finset.mem_insert.mp hz with he | hz
          · exact (hne he.symm).elim
          · exact hi _ hz
        · rcases Finset.mem_insert.mp hz with he | hz
          · subst z
            simpa [Finset.inter_comm] using hi _ hb
          · exact hPet b hb z hz hne
      · exact fun b hb => (Finset.mem_insert.mp hb).elim (fun he => he ▸ hCa) (hsub b)
    have := hmax _ hin
    rw [Finset.card_insert_of_notMem hn] at this
    omega

private theorem smallCover {n l r} (F : fam n) (hl : 2 ≤ l)
    (hsize : ∀ a ∈ F, a.card ≤ l)
    (hweak : ∀ C : Vert n, C.card ≤ 1 → ¬strong F C (r+1)) :
    ∃ V : Vert n, V.card ≤ (r*l)^2 ∧ ∀ a ∈ F, 2 ≤ (a ∩ V).card := by
  classical
  obtain ⟨T,hT,_,hhit⟩ := coverCore F ∅ hsize (hweak ∅ (by simp))
  simp only [Nat.add_sub_cancel, Finset.card_empty, Nat.sub_zero] at hT
  have hsing (x : Fin n) := coverCore F {x} hsize (hweak {x} (by simp))
  choose S hSc hSd hSh using hsing
  let V := T.biUnion fun x => insert x (S x)
  refine ⟨V,?_,?_⟩
  · by_cases hr : r = 0
    · have : T = ∅ := Finset.card_eq_zero.mp (by simpa [hr] using hT)
      simp [V,this,hr]
    calc
      V.card ≤ ∑ x ∈ T, (insert x (S x)).card := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ T, (r*l) := Finset.sum_le_sum fun x _ => by
        have h := hSc x
        simp only [Nat.add_sub_cancel,Finset.card_singleton] at h
        have h1 := Finset.card_insert_le x (S x)
        have h2 : r*(l-1) + r = r*l := by rw [← Nat.mul_succ]; congr 1; omega
        omega
      _ ≤ _ := by simpa [pow_two] using Nat.mul_le_mul_right (r*l) hT
  · intro a ha
    obtain ⟨x,hx,hxa⟩ := hhit a ha (Finset.empty_subset _)
    obtain ⟨y,hy,hya⟩ := hSh x a ha (Finset.singleton_subset_iff.mpr hxa)
    have hxy : x ≠ y := by
      rintro rfl
      exact Finset.disjoint_left.mp (hSd x) hy (by simp)
    have hs : {x,y} ⊆ a ∩ V := Finset.insert_subset
      (Finset.mem_inter.mpr ⟨hxa,Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_insert_self ..⟩⟩)
      (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hya,
        Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_insert_of_mem hy⟩⟩))
    simpa [Finset.card_pair hxy] using Finset.card_le_card hs

private theorem monoPairs {n m} (hn : 0 < n) (B : Finset (Col n m)) (E : fam n)
    (hs : ∀ p ∈ E, p.card = 2)
    (hmono : ∀ χ ∈ B, ∀ p ∈ E, ¬rainbow p χ) :
    ∃ s ≤ n, B.card ≤ m^(n-s) ∧ E.card ≤ (s+1).choose 2 := by
  classical
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let sig (i : Fin n) (χ : B) := χ.val i
  let rep (i : Fin n) := Function.invFunOn sig Set.univ (sig i)
  have he (i : Fin n) : sig (rep i) = sig i := by
    unfold rep
    exact Function.invFunOn_eq ⟨i,Set.mem_univ _,rfl⟩
  let base := (Finset.univ : Vert n).image rep
  let U := (Finset.univ : Vert n) \ base
  have hfix {i : Fin n} (hi : i ∈ base) : rep i = i := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact congrArg (Function.invFunOn sig Set.univ) (he j)
  have hcard : U.card = n-base.card := by simp [U,Finset.card_sdiff_of_subset]
  have hbase : base.card ≤ n := by simpa using Finset.card_le_univ base
  refine ⟨U.card,by omega,?_,?_⟩
  · let f (χ : B) (j : base) := χ.val j.val
    have hf : Function.Injective f := by
      intro χ ψ hh
      apply Subtype.ext
      funext i
      have hr : rep i ∈ base := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
      exact (congrFun (he i) χ).symm.trans ((congrFun hh ⟨rep i,hr⟩).trans (congrFun (he i) ψ))
    have h := Fintype.card_le_of_injective f hf
    have hn : n - U.card = base.card := by omega
    simpa [hn] using h
  · let extra := U.image fun i => ({i,rep i} : Vert n)
    have covers : E ⊆ U.powersetCard 2 ∪ extra := by
      intro p hp
      obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp (hs p hp)
      have heq : sig i = sig j := by
        funext χ
        exact not_not.mp (fun hc => hmono χ χ.property _ hp ((rainPair i j hij χ.val).mpr hc))
      have hr : rep i = rep j := congrArg (Function.invFunOn sig Set.univ) heq
      by_cases hi : i ∈ base
      · have hj : j ∉ base := fun hj => hij ((hfix hi).symm.trans (hr.trans (hfix hj)))
        apply Finset.mem_union_right
        apply Finset.mem_image.mpr
        exact ⟨j,by simpa [U] using hj,by rw [← hr,hfix hi,Finset.pair_comm]⟩
      · by_cases hj : j ∈ base
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨i,by simpa [U] using hi,by rw [hr,hfix hj]⟩)
        · apply Finset.mem_union_left
          exact Finset.mem_powersetCard.mpr ⟨Finset.insert_subset (by simpa [U] using hi) (Finset.singleton_subset_iff.mpr (by simpa [U] using hj)),Finset.card_pair hij⟩
    calc
      E.card ≤ (U.powersetCard 2 ∪ extra).card := Finset.card_le_card covers
      _ ≤ (U.powersetCard 2).card + extra.card := Finset.card_union_le _ _
      _ ≤ U.card.choose 2 + U.card := by rw [Finset.card_powersetCard]; gcongr; exact Finset.card_image_le
      _ = _ := by rw [Nat.choose_succ_succ]; simp [Nat.add_comm]

open Classical in
private theorem strongBound {n c l d} (F : fam n) (B : Finset (Col n c))
    (hsize : ∀ a ∈ F, a.card ≤ l) (hfail : ∀ χ ∈ B, ∀ a ∈ F, ¬rainbow a χ)
    (C : Vert n) (hC : strong F C d) :
    (B.filter (rainbow C)).card * c^d ≤ (l.choose 2)^d * c^n := by
  classical
  rcases hC with hc | ⟨P,hP,hcard,hI,_⟩
  · have he : B.filter (rainbow C) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun χ h =>
      hfail χ (Finset.mem_filter.mp h).1 _ hc (Finset.mem_filter.mp h).2
    simp [he]
  · obtain ⟨Q,hQ,hQc⟩ := Finset.exists_subset_card_eq hcard
    have hs : B.filter (rainbow C) ⊆ failing C Q := by
      intro χ hχ
      obtain ⟨hb,hr⟩ := Finset.mem_filter.mp hχ
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr,fun a ha => hfail χ hb a (hP (hQ ha))⟩
    rw [← hQc]
    exact (Nat.mul_le_mul_right _ (Finset.card_le_card hs)).trans (flowerCount C Q
      (fun a ha => hsize a (hP (hQ ha))) (fun a ha b hb => hI a (hQ ha) b (hQ hb)))

private theorem noSmall {n c l r b e} (F : fam n) (B : Finset (Col n c))
    (hsize : ∀ a ∈ F, a.card ≤ l) (hfail : ∀ χ ∈ B, ∀ a ∈ F, ¬rainbow a χ)
    (hc : 0 < c) (hb : b*c^n ≤ B.card*e)
    (hr : e*(l.choose 2)^(r+1) < b*c^(r+1)) :
    ∀ C : Vert n, C.card ≤ 1 → ¬strong F C (r+1) := by
  classical
  intro C hC hs
  have h := strongBound F B hsize hfail C hs
  have he : B.filter (rainbow C) = B := Finset.filter_true_of_mem fun χ _ =>
    fun _ hi _ hj _ => (Finset.card_le_one.mp hC) _ hi _ hj
  rw [he] at h
  have hc' := Nat.pow_pos hc (n := n)
  nlinarith only [Nat.mul_le_mul_right (c^(r+1)) hb,Nat.mul_le_mul_left e h,
    Nat.mul_lt_mul_of_pos_right hr hc']

private theorem coreEdges {n c l d b e R t} (F : fam n) (B : Finset (Col n c))
    (E : fam n) (hsize : ∀ a ∈ F, a.card ≤ l) (hfail : ∀ χ ∈ B, ∀ a ∈ F, ¬rainbow a χ)
    (hn : 0 < n) (hc : 0 < c) (hb : b*c^n ≤ B.card*e)
    (hE : ∀ p ∈ E, p.card = 2 ∧ strong F p d) (ht : E.card ≤ t)
    (hd : 2*t*e*(l.choose 2)^d ≤ b*c^d) (hR : 2*e < b*c^(R+1)) :
    E.card ≤ (R+1).choose 2 := by
  classical
  let bad := E.biUnion fun p => B.filter (rainbow p)
  have hbad : bad.card*c^d ≤ t*((l.choose 2)^d*c^n) := calc
    _ ≤ (∑ p ∈ E, (B.filter (rainbow p)).card)*c^d := Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ E, (l.choose 2)^d*c^n := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun p hp => strongBound F B hsize hfail p (hE p hp).2
    _ ≤ _ := by simpa using Nat.mul_le_mul_right _ ht
  let good := B \ bad
  obtain ⟨s,hs,hg,hEc⟩ := monoPairs hn good E (fun p hp => (hE p hp).1) (by
    intro χ hχ p hp hr
    obtain ⟨hB,hnot⟩ := Finset.mem_sdiff.mp hχ
    exact hnot (Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_filter.mpr ⟨hB,hr⟩⟩))
  have hgood : b*c^n ≤ 2*e*good.card := by
    have hu : B ⊆ good ∪ bad := by intro χ hχ; by_cases h : χ ∈ bad <;> simp [good,h,hχ]
    have hs' := (Finset.card_le_card hu).trans (Finset.card_union_le _ _)
    have hcd := Nat.pow_pos hc (n := d)
    have hbad' : 2*e*bad.card ≤ b*c^n := Nat.le_of_mul_le_mul_right (c := c^d) (by
      nlinarith only [Nat.mul_le_mul_left (2*e) hbad, Nat.mul_le_mul_right (c^n) hd]) hcd
    nlinarith only [hb,Nat.mul_le_mul_right e hs',hbad']
  apply hEc.trans
  apply Nat.choose_le_choose
  by_contra! hx
  have hp : c^(R+1) ≤ c^s := Nat.pow_le_pow_right hc (by omega)
  have hf : c^(n-s)*c^s = c^n := by rw [← pow_add,Nat.sub_add_cancel hs]
  have hpow := Nat.pow_pos hc (n := n-s)
  nlinarith only [hgood,Nat.mul_le_mul_left (2*e) hg,
    Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le hR (Nat.mul_le_mul_left b hp)) hpow,hf,
    congrArg (fun x => b*x) hf]
private def above {n} (k : ℕ) (a : Vert n) :=
  ((Finset.univ : Vert n).powersetCard k).filter fun K => a ⊆ K

private theorem above_bound {n k j} (a : Vert n) (ha : a.card = j) :
    (above k a).card ≤ (n-j).choose (k-j) := by
  let s := ((Finset.univ : Vert n) \ a).powersetCard (k-j)
  have hc : s.card = (n-j).choose (k-j) := by
    simp [s,Finset.card_sdiff_of_subset (Finset.subset_univ a),ha]
  rw [← hc]
  apply Finset.card_le_card_of_injOn (fun K => K \ a)
  · intro K hK
    obtain ⟨hm,hs⟩ := Finset.mem_filter.mp hK
    refine Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) (by rfl), ?_⟩
    rw [Finset.card_sdiff_of_subset hs,(Finset.mem_powersetCard.mp hm).2,ha]
  · intro K hK L hL he
    have hbK := (Finset.mem_filter.mp hK).2
    have hbL := (Finset.mem_filter.mp hL).2
    simpa [Finset.sdiff_union_of_subset hbK, Finset.sdiff_union_of_subset hbL] using congrArg (fun t : Vert n => t ∪ a) he

private theorem unionBound {α β : Type} [DecidableEq β] (S : Finset α) (f : α → Finset β)
    {u : ℕ} (h : ∀ x ∈ S, (f x).card ≤ u) : (S.biUnion f).card ≤ S.card*u :=
  Finset.card_biUnion_le.trans (by simpa using Finset.sum_le_sum h)

private theorem familyBound {n c k l r d b e R t} (F : fam n) (B : Finset (Col n c))
    (hsize : ∀ a ∈ F, a.card ≤ l) (hfail : ∀ χ ∈ B, ∀ a ∈ F, ¬rainbow a χ)
    (hn : 0 < n) (hc : 0 < c) (hl : 2 ≤ l) (hb : b*c^n ≤ B.card*e)
    (hr : e*(l.choose 2)^(r+1) < b*c^(r+1))
    (ht : (r*l)^2 ≤ t) (hd : 2*t^2*e*(l.choose 2)^d ≤ b*c^d)
    (hR : 2*e < b*c^(R+1)) :
    (F.biUnion (above k)).card ≤ (R+1).choose 2 * (n-2).choose (k-2) +
      t.choose 2 * (d-1)*(l-2) * (n-3).choose (k-3) := by
  classical
  obtain ⟨V,hVc,hV⟩ := smallCover F hl hsize (noSmall F B hsize hfail hc hb hr)
  let pairs := V.powersetCard 2
  let E := pairs.filter fun p => strong F p d
  have hP : pairs.card ≤ t.choose 2 := by
    exact (Finset.card_powersetCard ..).le.trans (Nat.choose_le_choose _ (hVc.trans ht))
  have he : E.card ≤ (R+1).choose 2 := coreEdges F B E hsize hfail hn hc hb (fun p hp =>
    ⟨(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hp).1).2,(Finset.mem_filter.mp hp).2⟩)
    ((Finset.card_filter_le ..).trans (hP.trans (Nat.choose_le_pow ..))) hd hR
  have existsH (p : Vert n) : ∃ H : Vert n, H.card ≤ (d-1)*(l-2) ∧ Disjoint H p ∧
      (p ∈ pairs → ¬strong F p d → ∀ a ∈ F, p ⊆ a → ∃ x ∈ H, x ∈ a) := by
    by_cases h : p ∈ pairs ∧ ¬strong F p d
    · obtain ⟨H,hc,hd,hh⟩ := coverCore F p hsize h.2
      exact ⟨H,by simpa [(Finset.mem_powersetCard.mp h.1).2] using hc,hd,fun _ _ => hh⟩
    · exact ⟨∅,by simp,by simp,fun ha hb => (h ⟨ha,hb⟩).elim⟩
  choose H hH hdisj hhit using existsH
  let W (p : Vert n) := (H p).biUnion fun v => above k (insert v p)
  have hcover : F.biUnion (above k) ⊆ E.biUnion (above k) ∪ pairs.biUnion W := by
    intro K hK
    obtain ⟨a,ha,hKa⟩ := Finset.mem_biUnion.mp hK
    obtain ⟨hcard,has⟩ := Finset.mem_filter.mp hKa
    obtain ⟨p,hpa,hpc⟩ := Finset.exists_subset_card_eq (hV a ha)
    have hp : p ∈ pairs := Finset.mem_powersetCard.mpr ⟨hpa.trans Finset.inter_subset_right,hpc⟩
    have hsa := hpa.trans Finset.inter_subset_left
    by_cases hs : strong F p d
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,hs⟩,
        Finset.mem_filter.mpr ⟨hcard,hsa.trans has⟩⟩)
    · obtain ⟨v,hv,hva⟩ := hhit p hp hs a ha hsa
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_biUnion.mpr
        ⟨v,hv,Finset.mem_filter.mpr ⟨hcard,Finset.insert_subset (has hva) (hsa.trans has)⟩⟩⟩)
  apply (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans _)
  apply Nat.add_le_add
  · apply (unionBound E (above k) (fun p hp => above_bound p (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hp).1).2)).trans
    exact Nat.mul_le_mul_right _ he
  · rw [Nat.mul_assoc (t.choose 2),Nat.mul_assoc (t.choose 2)]
    apply (unionBound pairs W _).trans (Nat.mul_le_mul_right _ hP)
    intro p hp
    apply (unionBound (H p) _ _).trans (Nat.mul_le_mul_right _ (hH p))
    intro v hv
    apply above_bound
    rw [Finset.card_insert_of_notMem (fun ha => Finset.disjoint_left.mp (hdisj p) hv ha),
      (Finset.mem_powersetCard.mp hp).2]

private theorem scaleChoose {n k j : ℕ} (h : j ≤ k) :
    (n-j).choose (k-j) * n.descFactorial j = k.descFactorial j * n.choose k := by
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose]
  have he := Nat.choose_mul (n := n) h
  nlinarith only [congrArg (fun x => j.factorial*x) he]

private theorem scaleBound {n k A B val : ℕ} (hk : 3 ≤ k)
    (h : val ≤ A*(n-2).choose (k-2) + B*(n-3).choose (k-3)) :
    val * (n*(n-1)*(n-2)) ≤
      (A*(k*(k-1)*(n-2)) + B*(k*(k-1)*(k-2))) * n.choose k := by
  have e2 := scaleChoose (n := n) (k := k) (j := 2) (by omega)
  have e3 := scaleChoose (n := n) (k := k) (j := 3) hk
  simp [Nat.descFactorial_succ] at e2 e3
  calc
    _ ≤ (A*(n-2).choose (k-2) + B*(n-3).choose (k-3))*(n*(n-1)*(n-2)) :=
      Nat.mul_le_mul_right _ h
    _ = _ := by
      linear_combination (norm := ring_nf) A*(n-2)*e2 + B*e3

private abbrev vec (d : ℕ) := Fin d → ZMod 2

private def rows {q a} (lab : Fin a → Fin q × Fin q) (K : Vert q) :=
  {j : Fin a | (lab j).1 ∈ K ∧ (lab j).2 ∈ K ∧ (lab j).1 ≠ (lab j).2}

private theorem witness {q a d} (w : Fin a → vec d) (t : vec d)
    (lab : Fin a → Fin q × Fin q) (K : Vert q)
    (h : t ∈ Submodule.span (ZMod 2) (w '' rows lab K)) :
    ∃ X ⊆ K, X.card ≤ 2 * Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range w)) ∧
      t ∈ Submodule.span (ZMod 2) (w '' rows lab X) := by
  classical
  let U := Submodule.span (ZMod 2) (Set.range w)
  obtain ⟨P,hP,hspan,hind⟩ := exists_linearIndependent (ZMod 2) (w '' rows lab K)
  have lift (i : P) := hP i.property
  choose j hj he using lift
  let v (i : P) : U := ⟨i.val,Submodule.subset_span ⟨j i,he i⟩⟩
  have hv : LinearIndependent (ZMod 2) v := LinearIndependent.of_comp U.subtype hind
  let X := Finset.univ.biUnion fun i : P => ({(lab (j i)).1,(lab (j i)).2} : Vert q)
  have hm (i : P) : {(lab (j i)).1,(lab (j i)).2} ⊆ X :=
    Finset.subset_biUnion_of_mem (fun z : P => ({(lab (j z)).1,(lab (j z)).2} : Vert q)) (Finset.mem_univ i)
  refine ⟨X,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact (hj i).1
    · rw [Finset.mem_singleton.mp hi]
      exact (hj i).2.1
  · have hbound := unionBound (Finset.univ : Finset P)
      (fun i => ({(lab (j i)).1,(lab (j i)).2} : Vert q)) (u := 2)
      (fun i _ => (Finset.card_pair (hj i).2.2).le)
    rw [Nat.mul_comm 2]
    exact hbound.trans (Nat.mul_le_mul_right 2 (by simpa using hv.fintype_card_le_finrank))
  · rw [← hspan] at h
    apply Submodule.span_mono (s := P) _ h
    intro x hx
    let i : P := ⟨x,hx⟩
    exact ⟨j i,⟨hm i (by simp),hm i (by simp),(hj i).2.2⟩,he i⟩

private theorem parameters (p : ℕ) : ∃ C r d : ℕ, 2 ≤ C ∧
    ∀ c q l : ℕ, C ≤ c → q ≤ (2*c)^3 → l^3 ≤ 2*c → 2 ≤ l →
      q^p*(l.choose 2)^(r+1) < 2*c^(r+1) ∧
      2*((r*l)^2)^2*q^p*(l.choose 2)^d ≤ 2*c^d ∧
      q^p < c^(3*p+1) ∧
      ((r*l)^2).choose 2*(d-1)*(l-2) < c^2 := by
  let M := 3*p+4
  let d := 3*M
  let r := d-1
  let A := 4*r^4*8^p*4^M
  let B := r^4*d
  have aux (x y z c : ℕ) (h : 2+x+y+z ≤ c) : 2 ≤ c ∧ x < c ∧ y < c ∧ z < c := by omega
  refine ⟨2+A+8^p+32*B^3,r,d,(aux _ _ _ _ le_rfl).1,?_⟩
  intro c q l hc hq hl h2
  obtain ⟨hlow,hAc,h8c,hBc⟩ := aux _ _ _ _ hc
  have hc0 : 0 < c := by omega
  have hM : M = 3*p+4 := rfl
  have hd : d = 3*M := rfl
  have hr : r+1 = d := by dsimp [r,d,M]; omega
  have hr0 : 0 < r := by omega
  have he : q^p ≤ 8^p*c^(3*p) := calc
    _ ≤ ((2*c)^3)^p := Nat.pow_le_pow_left hq _
    _ = _ := by rw [mul_pow,mul_pow,pow_mul]; norm_num
  have h6 : l^6 ≤ 4*c^2 := calc
    _ = (l^3)^2 := by ring
    _ ≤ (2*c)^2 := Nat.pow_le_pow_left hl _
    _ = _ := by ring
  have hf : (l.choose 2)^d ≤ 4^M*c^(2*M) := calc
    _ ≤ (l^2)^d := Nat.pow_le_pow_left (Nat.choose_le_pow ..) _
    _ = (l^6)^M := by rw [hd,pow_mul]; congr 1; ring
    _ ≤ (4*c^2)^M := Nat.pow_le_pow_left h6 _
    _ = _ := by rw [mul_pow,← pow_mul]
  have ht : ((r*l)^2)^2 ≤ (4*r^4)*c^2 := calc
    _ = r^4*l^4 := by ring
    _ ≤ r^4*(4*c^2) := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by omega : 0 < l) (by decide : 4 ≤ 6)).trans h6)
    _ = _ := by ring
  have hall : ((r*l)^2)^2*q^p*(l.choose 2)^d < c^d := calc
    _ ≤ (4*r^4*c^2)*(8^p*c^(3*p))*(4^M*c^(2*M)) := Nat.mul_le_mul (Nat.mul_le_mul ht he) hf
    _ = A*c^(2+3*p+2*M) := by dsimp [A]; simp only [pow_add]; ring
    _ < c*c^(2+3*p+2*M) := Nat.mul_lt_mul_of_pos_right hAc (Nat.pow_pos hc0)
    _ ≤ c^d := by
      rw [← Nat.pow_succ']
      exact Nat.pow_le_pow_right hc0 (by omega)
  refine ⟨?_,by nlinarith only [hall],?_,?_⟩
  · rw [hr]
    have hz : 0 < ((r*l)^2)^2 := by positivity
    have h := Nat.le_mul_of_pos_left (q^p*(l.choose 2)^d) hz
    rw [← Nat.mul_assoc] at h
    exact (h.trans_lt hall).trans_le (by omega)
  · exact he.trans_lt (by rw [Nat.pow_succ']; exact Nat.mul_lt_mul_of_pos_right h8c (Nat.pow_pos hc0))
  · have hup : ((r*l)^2).choose 2*(d-1)*(l-2) ≤ B*l^5 := calc
      _ ≤ ((r*l)^2)^2*d*l := Nat.mul_le_mul (Nat.mul_le_mul (Nat.choose_le_pow ..) (Nat.sub_le ..)) (Nat.sub_le ..)
      _ = _ := by dsimp [B]; ring
    apply hup.trans_lt
    apply (Nat.pow_lt_pow_iff_left (n := 3) (by decide)).mp
    calc
      (B*l^5)^3 = B^3*(l^3)^5 := by ring
      _ ≤ B^3*(2*c)^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _)
      _ = (32*B^3)*c^5 := by ring
      _ < c*c^5 := Nat.mul_lt_mul_of_pos_right hBc (Nat.pow_pos hc0)
      _ = (c^2)^3 := by ring

end PEqualNP.Outside.L_clb_545

theorem PEqualNP.Outside.L_clb_545 : ∀ G N : ℕ, 10 ≤ N → ∃ q₀ : ℕ, ∀ (q k a d : ℕ) (w : Fin a → (Fin d → ZMod 2)) (t : Fin d → ZMod 2)
  (lab : Fin a → Fin q × Fin q),
  q₀ ≤ q → k ^ 3 ≤ q → q < (k + 1) ^ 3 →
  (2 * Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range w))) ^ (9 * N) ≤ q ^ (N - 9) →
  ¬ (((3 * G + 4).choose 2 + 1) * (k * (k - 1)) * q.choose k ≤
        {K : Finset (Fin q) | K.card = k ∧ t ∈ Submodule.span (ZMod 2)
          (Set.image w {j : Fin a | (lab j).1 ∈ K ∧ (lab j).2 ∈ K ∧ (lab j).1 ≠ (lab j).2})}.ncard *
          (q * (q - 1)) ∧
      2 * (k - 1) ^ q ≤
        {χ : Fin q → Fin (k - 1) | t ∉ Submodule.span (ZMod 2)
          (Set.image w {j : Fin a | χ (lab j).1 ≠ χ (lab j).2})}.ncard * q ^ (G + 1)) := by
  open PEqualNP.Outside.L_clb_545 in
  classical
  intro G N hN
  let p := G+1
  obtain ⟨C,r,D,hC,hpar⟩ := parameters p
  refine ⟨(C+10)^3,?_⟩
  intro q k a dim w t lab hq hk hqk hdim hh
  have hlarge : C+10 < k+1 := (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mp (hq.trans_lt hqk)
  have hk3 : 3 ≤ k := by omega
  have hkq : k ≤ q := le_trans (by simpa using Nat.pow_le_pow_right (n := k) (by omega) (by decide : 1 ≤ 3)) hk
  let c := k-1
  have hc : 2 ≤ c := by dsimp [c]; omega
  let l := max 2 (2 * Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range w)))
  have hl2 : 2 ≤ l := le_max_left .. 
  have hqbound : q ≤ (2*c)^3 := hqk.le.trans (Nat.pow_le_pow_left (by dsimp [c]; omega) 3)
  have h9 : l^9 ≤ q := by
    unfold l
    rcases max_cases 2 (2 * Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range w))) with ⟨he,_⟩ | ⟨he,_⟩ <;> rw [he]
    ·
      have hx : 8 ≤ C+10 := by omega
      exact (Nat.pow_le_pow_left hx 3).trans hq
    · apply (Nat.pow_le_pow_iff_left (n := N) (by omega)).mp
      rw [← pow_mul]
      exact hdim.trans (Nat.pow_le_pow_right (by omega) (Nat.sub_le ..))
  have hl3 : l^3 ≤ 2*c := (Nat.pow_le_pow_iff_left (n := 3) (by decide)).mp (by
    simpa only [← pow_mul] using h9.trans hqbound)
  obtain ⟨hr,hd,hR,htrip⟩ := hpar c q l (by dsimp [c]; omega) hqbound hl3 hl2
  let B := Finset.univ.filter fun χ : Col q c => t ∉ Submodule.span (ZMod 2)
    (w '' {j : Fin a | χ (lab j).1 ≠ χ (lab j).2})
  let F := Finset.univ.filter fun X : Vert q => X.card ≤ l ∧
    t ∈ Submodule.span (ZMod 2) (w '' rows lab X)
  have hb : 2*c^q ≤ B.card*q^p := by
    have eq : (↑B : Set (Col q c)) = {χ | t ∉ Submodule.span (ZMod 2)
        (w '' {j : Fin a | χ (lab j).1 ≠ χ (lab j).2})} := by ext; simp [B]
    rw [← Set.ncard_coe_finset B,eq]
    exact hh.2
  have hfail (χ) (hχ : χ ∈ B) (a) (ha : a ∈ F) : ¬rainbow a χ := by
    intro hrain
    apply (Finset.mem_filter.mp hχ).2
    apply Submodule.span_mono _ (Finset.mem_filter.mp ha).2.2
    rintro _ ⟨j,hj,rfl⟩
    exact ⟨j,fun he => hj.2.2 (hrain hj.1 hj.2.1 he),rfl⟩
  have bound := familyBound (k := k) (t := (r*l)^2) (R := 3*p) F B
    (fun a ha => (Finset.mem_filter.mp ha).2.1) hfail (by omega) (by omega) hl2 hb hr le_rfl hd (by omega)
  let A := {K : Vert q | K.card = k ∧ t ∈ Submodule.span (ZMod 2) (w '' rows lab K)}
  have hA : A ⊆ ↑(F.biUnion (above k)) := by
    intro K hK
    obtain ⟨hKcard,ht⟩ := hK
    obtain ⟨X,hX,hsize,hspan⟩ := witness w t lab K ht
    exact Finset.mem_biUnion.mpr ⟨X,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hsize.trans (le_max_right ..),hspan⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hKcard⟩,hX⟩⟩
  have hncard := Set.ncard_le_ncard hA
  rw [Set.ncard_coe_finset] at hncard
  have hscaled := scaleBound hk3 (hncard.trans bound)
  have hpeq : 3*p+1 = 3*G+4 := by dsimp [p]; omega
  rw [hpeq] at hscaled
  have hcoef : ((r*l)^2).choose 2*(D-1)*(l-2)*(k-2) < q-2 := by
    have he : k = c+1 := by dsimp [c]; omega
    have hx := Nat.mul_le_mul htrip.le (Nat.sub_le k 2)
    apply hx.trans_lt
    rw [he] at hk ⊢
    have hqpos : 2 ≤ q := by omega
    have hsub := Nat.sub_add_cancel hqpos
    nlinarith only [hk,hsub,hc]
  have hpos : 0 < (k*(k-1))*q.choose k := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.choose_pos hkq)
  have hacc : ((3*G+4).choose 2+1)*(k*(k-1))*q.choose k ≤ A.ncard*(q*(q-1)) := hh.1
  nlinarith only [hscaled,Nat.mul_le_mul_right (q-2) hacc,Nat.mul_lt_mul_of_pos_right hcoef hpos]
