import Mathlib.Analysis.SpecialFunctions.Log.Base
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_546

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

private theorem logBound {x b c v s : ℕ} (hb : 0 < b) (hv : 0 < v) (hc : v < c)
    (hs : s = ⌊Real.log ((x : ℝ)/b) / Real.log ((c : ℝ)/v)⌋₊ + 1) :
    x*v^s < b*c^s := by
  have hc0 : 0 < c := by omega
  by_cases hx : x = 0
  · subst x
    simp only [Nat.zero_mul]
    positivity
  have hx0 : 0 < x := by omega
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  have hvr : (0 : ℝ) < v := by exact_mod_cast hv
  have hcr : (1 : ℝ) < (c : ℝ)/v := (one_lt_div hvr).mpr (by exact_mod_cast hc)
  have hf : Real.log ((x : ℝ)/b) / Real.log ((c : ℝ)/v) < (s : ℝ) := by
    rw [hs,Nat.cast_add,Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have hp := (div_lt_iff₀ (Real.log_pos hcr)).mp hf
  rw [← Real.log_pow] at hp
  have hab := (Real.log_lt_log_iff (by positivity) (by positivity)).mp hp
  rw [div_pow] at hab
  have h := (div_lt_div_iff₀ hbr (pow_pos hvr s)).mp hab
  rw [Nat.mul_comm b]
  exact_mod_cast h

end PEqualNP.Outside.L_clb_546

theorem PEqualNP.Outside.L_clb_546 : ∀ (q c k l b e r' t D R : ℕ) (g : (Fin q → Fin q → Bool) → Bool),
  (∀ G H : Fin q → Fin q → Bool, (∀ i j : Fin q, G i j ≤ H i j) → g G ≤ g H) →
  2 ≤ l → 3 ≤ k → l * (l - 1) < 2 * c → 0 < b →
  b * c ^ q ≤ {χ : Fin q → Fin c | g (fun i j => decide (χ i ≠ χ j)) = false}.ncard * e →
  r' = ⌊Real.log ((e : ℝ) / b) / Real.log ((c : ℝ) / l.choose 2)⌋₊ →
  t = (r' * l) ^ 2 →
  D = ⌊Real.log (2 * (t : ℝ) ^ 2 * e / b) / Real.log ((c : ℝ) / l.choose 2)⌋₊ + 1 →
  R = ⌊Real.log (2 * (e : ℝ) / b) / Real.log (c : ℝ)⌋₊ →
  {K : Finset (Fin q) | K.card = k ∧ ∃ X : Finset (Fin q), X ⊆ K ∧ 2 ≤ X.card ∧ X.card ≤ l ∧
      g (fun i j => decide (i ∈ X ∧ j ∈ X ∧ i ≠ j)) = true}.ncard * (q * (q - 1) * (q - 2)) ≤
    ((R + 1).choose 2 * (k * (k - 1) * (q - 2)) +
      (t.choose 3 + t.choose 2 * (D - 1) * (l - 2)) * (k * (k - 1) * (k - 2))) * q.choose k := by
  open PEqualNP.Outside.L_clb_546 in
  classical
  intro q c k l b e r t D R g hmono hl hk hlc hb hcnt hr ht hd hR
  by_cases hq : q = 0
  · subst q
    simp
  have hv := Nat.choose_pos hl
  have hcv : l.choose 2 < c := by rw [Nat.choose_two_right]; omega
  have hc : 0 < c := by omega
  have hr' : e * (l.choose 2)^(r+1) < b*c^(r+1) := logBound hb hv hcv (by rw [hr])
  have hd' : 2*t^2*e*(l.choose 2)^D ≤ b*c^D := (logBound hb hv hcv (by
    push_cast
    exact hd)).le
  have hR' : 2*e < b*c^(R+1) := by
    have he := logBound (x := 2*e) (v := 1) (s := R+1) hb (by decide) (by omega : 1 < c) (by
      simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,div_one,hR])
    simpa using he
  let B := Finset.univ.filter fun χ : Col q c => g (fun i j => decide (χ i ≠ χ j)) = false
  let F := Finset.univ.filter fun X : Vert q => 2 ≤ X.card ∧ X.card ≤ l ∧
    g (fun i j => decide (i ∈ X ∧ j ∈ X ∧ i ≠ j)) = true
  have hcnt' : b*c^q ≤ B.card*e := by
    have eq : (↑B : Set (Col q c)) = {χ | g (fun i j => decide (χ i ≠ χ j)) = false} := by
      ext; simp [B]
    rw [← Set.ncard_coe_finset B,eq]
    exact hcnt
  have hfail (χ) (hχ : χ ∈ B) (a) (ha : a ∈ F) : ¬rainbow a χ := by
    intro hinj
    obtain ⟨_,_,hyes⟩ := (Finset.mem_filter.mp ha).2
    have h := hmono (fun i j => decide (i ∈ a ∧ j ∈ a ∧ i ≠ j))
      (fun i j => decide (χ i ≠ χ j)) (by
        intro i j
        simp only [Bool.le_iff_imp,decide_eq_true_eq]
        rintro ⟨hi,hj,hne⟩ eq
        exact hne (hinj hi hj eq))
    rw [hyes,(Finset.mem_filter.mp hχ).2] at h
    contradiction
  have h := scaleBound hk (familyBound (k := k) F B (fun a ha => (Finset.mem_filter.mp ha).2.2.1)
    hfail (by omega) hc hl hcnt' hr' ht.ge hd' hR')
  have eq : {K : Vert q | K.card = k ∧ ∃ X : Vert q, X ⊆ K ∧ 2 ≤ X.card ∧ X.card ≤ l ∧
      g (fun i j => decide (i ∈ X ∧ j ∈ X ∧ i ≠ j)) = true} = ↑(F.biUnion (above k)) := by
    ext K
    constructor
    · rintro ⟨hcard,X,hX,hf⟩
      exact Finset.mem_biUnion.mpr ⟨X,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hcard⟩,hX⟩⟩
    · intro hK
      obtain ⟨X,hX,hp⟩ := Finset.mem_biUnion.mp hK
      obtain ⟨hm,hs⟩ := Finset.mem_filter.mp hp
      exact ⟨(Finset.mem_powersetCard.mp hm).2,X,hs,(Finset.mem_filter.mp hX).2⟩
  rw [eq,Set.ncard_coe_finset]
  apply h.trans
  gcongr
  exact Nat.le_add_left _ _
