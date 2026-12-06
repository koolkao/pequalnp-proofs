import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_665

open Finset
open scoped Classical

private def Rel {n : ℕ} (C F : Finset (Fin n) → Finset (Fin n)) (T W : Finset (Fin n)) :=
  ∃ Γ Φ : Finset (Fin n), Γ ⊆ T ∧ Γ.card = 2 ∧ (Γ ∩ C T).Nonempty ∧
    Disjoint Φ T ∧ Φ.card = 2 ∧ (Φ ∩ F T).Nonempty ∧ W = (T \ Γ) ∪ Φ

private theorem diffs {n : ℕ} {T G P : Finset (Fin n)} (hg : G ⊆ T) (hp : Disjoint P T) :
    T \ ((T \ G) ∪ P) = G ∧ ((T \ G) ∪ P) \ T = P := by
  have h := disjoint_left.mp hp
  have hg' : ∀ x ∈ G, x ∈ T := fun _ hx => hg hx
  constructor <;> ext x <;> simp only [mem_sdiff, mem_union] <;> grind

private theorem marked {n : ℕ} {G C : Finset (Fin n)} (h : G.card = 2)
    (hm : (G ∩ C).Nonempty) : ∃ c a, c ∈ C ∧ c ≠ a ∧ G = {c,a} := by
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp h
  obtain ⟨c,hc⟩ := hm
  obtain ⟨h₁,h₂⟩ := mem_inter.mp hc
  rcases (show c = x ∨ c = y by simpa using h₁) with rfl | rfl
  · exact ⟨c,y,h₂,hxy,rfl⟩
  · exact ⟨c,x,h₂,hxy.symm,pair_comm _ _⟩

private theorem reducePair {n : ℕ} {D C F : Finset (Fin n)} {c f : Fin n}
    (hc : c ∈ C) (hf : f ∈ F) (hne : c ≠ f) (hC : 2 ≤ C.card) (hF : 2 ≤ F.card)
    (hh : ∀ x ∈ C, ∀ y ∈ F, (D \ {x,y}).card ≠ 1)
    (hs : (D \ {c,f}).card ≤ 1) : D = ∅ := by
  have hz := hh c hc f hf
  have hsub := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (show (D \ {c,f}).card = 0 by omega))
  obtain ⟨x,hx,hxc⟩ := exists_mem_ne hC c
  obtain ⟨y,hy,hyf⟩ := exists_mem_ne hF f
  have hn (z) (hzD : z ∈ D) : False := by
    have hzcf := hsub hzD
    rcases (show z = c ∨ z = f by simpa using hzcf) with rfl | rfl
    · apply hh x hx f hf
      have he : D \ {x,f} = {z} := by
        ext v
        have hv (hm : v ∈ D) : v = z ∨ v = f := by simpa using hsub hm
        simp only [mem_sdiff, mem_insert, mem_singleton]
        grind
      simp [he]
    · apply hh c hc y hy
      have he : D \ {c,y} = {z} := by
        ext v
        have hv (hm : v ∈ D) : v = c ∨ v = z := by simpa using hsub hm
        simp only [mem_sdiff, mem_insert, mem_singleton]
        grind
      simp [he]
  exact eq_empty_iff_forall_notMem.mpr hn

set_option maxHeartbeats 800000 in
private theorem fiber {n L : ℕ} {S : Finset (Finset (Fin n))}
    {C F : Finset (Fin n) → Finset (Fin n)} (hL : 2 ≤ L) (hn : L + 2 ≤ n)
    (info : ∀ T ∈ S, T.card = L ∧ C T ⊆ T ∧ Disjoint (F T) T ∧ 2 ≤ (C T).card ∧ 2 ≤ (F T).card)
    (cross : ∀ T ∈ S, ∀ U ∈ S, ∀ c ∈ C T, ∀ f ∈ F U, ((T \ U) \ {c,f}).card ≠ 1)
    (W : Finset (Fin n)) :
    (S.filter (fun T => Rel C F T W)).card + 1 ≤ min L (n-L) := by
  classical
  let E := S.filter (fun T => Rel C F T W)
  change E.card + 1 ≤ _
  by_cases h : E.Nonempty
  · obtain ⟨V,hV⟩ := h
    have choices (T : {T // T ∈ E}) :
        ∃ c a f b, c ∈ C T ∧ f ∈ F T ∧ c ≠ a ∧ f ≠ b ∧
          T.val \ W = {c,a} ∧ W \ T.val = {f,b} := by
      obtain ⟨G,P,hG,hGc,hCm,hP,hPc,hFm,he⟩ := (mem_filter.mp T.property).2
      obtain ⟨c,a,hc,hca,hga⟩ := marked hGc hCm
      obtain ⟨f,b,hf,hfb,hpb⟩ := marked hPc hFm
      obtain ⟨h₁,h₂⟩ := diffs hG hP
      exact ⟨c,a,f,b,hc,hf,hca,hfb,by simpa only [he] using h₁.trans hga,by simpa only [he] using h₂.trans hpb⟩
    choose c a f b hc hf hca hfb hG hP using choices
    have loc (T : {T // T ∈ E}) : c T ∉ W ∧ a T ∉ W ∧ f T ∈ W ∧ b T ∈ W := by
      have hg (x) : x ∈ T.val ∧ x ∉ W ↔ x = c T ∨ x = a T := by
        simpa using (Finset.ext_iff.mp (hG T) x)
      have hp (x) : x ∈ W ∧ x ∉ T.val ↔ x = f T ∨ x = b T := by
        simpa using (Finset.ext_iff.mp (hP T) x)
      exact ⟨((hg _).2 (Or.inl rfl)).2,((hg _).2 (Or.inr rfl)).2,
        ((hp _).2 (Or.inl rfl)).1,((hp _).2 (Or.inr rfl)).1⟩
    have uniq (T U : {T // T ∈ E})
        (hh : a T ∈ U.val \ W ∨ b U ∈ W \ T.val) : T = U := by
      have hT := (mem_filter.mp T.property).1
      have hU := (mem_filter.mp U.property).1
      have bound : ((T.val \ U.val) \ {c T, f U}).card ≤ 1 := by
        apply card_le_one.mpr
        intro x hx y hy
        have classify (v) (hv : v ∈ (T.val \ U.val) \ {c T, f U}) :
            (v = a T ∧ v ∉ U.val) ∨ (v = b U ∧ v ∈ T.val) := by
          have hg := Finset.ext_iff.mp (hG T) v
          have hp := Finset.ext_iff.mp (hP U) v
          simp only [mem_sdiff, mem_insert, mem_singleton] at hg hp hv
          clear * - hg hp hv
          grind
        have hx' := classify x hx
        have hy' := classify y hy
        simp only [mem_sdiff] at hh
        clear * - hx' hy' hh
        grind
      have hzero := reducePair (hc T) (hf U) (fun he => (loc T).1 (he ▸ (loc U).2.2.1))
        (info _ hT).2.2.2.1 (info _ hU).2.2.2.2 (cross _ hT _ hU) bound
      exact Subtype.ext (eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.mp hzero)
        (by rw [(info _ hT).1, (info _ hU).1]))
    let v : {T // T ∈ E} := ⟨V,hV⟩
    have hsz : W.card = L := by
      obtain ⟨G,P,hG,hGc,_,hP,hPc,_,he⟩ := (mem_filter.mp hV).2
      rw [he, card_union_of_disjoint (hP.symm.mono_left sdiff_subset), card_sdiff_of_subset hG,
        (info _ (mem_filter.mp hV).1).1, hGc,hPc]
      omega
    have hbound (g : {T // T ∈ E} → Fin n) (D : Finset (Fin n))
        (hm : ∀ i, g i ∈ D) (hi : Function.Injective g) : E.card ≤ D.card := by
      simpa using card_le_card_of_injOn (s := (univ : Finset {T // T ∈ E})) (t := D) g
        (fun i _ => hm i) hi.injOn
    have haMem (T : {T // T ∈ E}) : a T ∈ T.val \ W := by simp [hG]
    have hbMem (T : {T // T ∈ E}) : b T ∈ W \ T.val := by simp [hP]
    have ha := hbound a (Wᶜ.erase (c v)) (by
      intro T
      apply mem_erase.mpr
      refine ⟨?_, mem_compl.mpr (loc T).2.1⟩
      intro he
      have heq := uniq T v (Or.inl (by simp [he,hG]))
      exact hca v (by simpa [heq] using he.symm))
      (fun T U he => uniq T U (Or.inl (he ▸ haMem U)))
    have hb := hbound b (W.erase (f v)) (by
      intro U
      apply mem_erase.mpr
      refine ⟨?_, (loc U).2.2.2⟩
      intro he
      have heq := uniq v U (Or.inr (by simp [he,hP]))
      exact hfb v (by simpa [← heq] using he.symm))
      (fun T U he => (uniq U T (Or.inr (he ▸ hbMem U))).symm)
    rw [card_erase_of_mem (mem_compl.mpr (loc v).1), card_compl, Fintype.card_fin, hsz] at ha
    rw [card_erase_of_mem (loc v).2.2.1, hsz] at hb
    omega
  · rw [not_nonempty_iff_eq_empty.mp h]
    simp only [card_empty]
    omega


private def pairs {n : ℕ} (T C : Finset (Fin n)) :=
  (T.powersetCard 2).filter (fun G => (G ∩ C).Nonempty)

private theorem pairCount {n : ℕ} (T C : Finset (Fin n)) (h : C ⊆ T) :
    C.card * (T.card - 1) ≤ 2 * (pairs T C).card := by
  classical
  let A := pairs T C
  have row (c) (hc : c ∈ C) : T.card - 1 ≤ (A.filter (fun G => c ∈ G)).card := by
    rw [← card_erase_of_mem (h hc)]
    apply card_le_card_of_injOn (fun x => {c,x})
    · intro x hx
      obtain ⟨hne,hxT⟩ := mem_erase.mp hx
      apply mem_filter.mpr
      refine ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, card_pair hne.symm⟩, ?_⟩, by simp⟩
      · exact insert_subset (h hc) (singleton_subset_iff.mpr hxT)
      · exact ⟨c,mem_inter.mpr ⟨by simp,hc⟩⟩
    · intro x hx y _ he
      change ({c,x} : Finset (Fin n)) = {c,y} at he
      have hm : x ∈ ({c,y} : Finset (Fin n)) := by rw [← he]; simp
      simpa [(mem_erase.mp hx).1] using hm
  have col (G) (hG : G ∈ A) : (C.filter (fun c => c ∈ G)).card ≤ 2 := by
    rw [← (mem_powersetCard.mp (mem_filter.mp hG).1).2]
    exact card_le_card (fun _ hx => (mem_filter.mp hx).2)
  calc
    _ = ∑ _c ∈ C, (T.card - 1) := by simp
    _ ≤ ∑ c ∈ C, (A.filter (fun G => c ∈ G)).card := sum_le_sum row
    _ = ∑ G ∈ A, (C.filter (fun c => c ∈ G)).card := by simp only [card_filter]; apply sum_comm
    _ ≤ ∑ _G ∈ A, 2 := sum_le_sum col
    _ = _ := by simp [A,Nat.mul_comm]

private theorem result : ∀ (n L : ℕ) (S : Finset (Finset (Fin n))) (C F : Finset (Fin n) → Finset (Fin n)),
  2 ≤ L → L + 2 ≤ n →
  (∀ T ∈ S, T.card = L ∧ C T ⊆ T ∧ Disjoint (F T) T ∧ 2 ≤ (C T).card ∧ 2 ≤ (F T).card) →
  (∀ T ∈ S, ∀ T' ∈ S, ∀ c ∈ C T, ∀ f ∈ F T', ((T \ T') \ {c, f}).card ≠ 1) →
  (∀ W : Finset (Fin n),
    {T : Finset (Fin n) | T ∈ S ∧ ∃ Γ Φ : Finset (Fin n), Γ ⊆ T ∧ Γ.card = 2 ∧ (Γ ∩ C T).Nonempty ∧
      Disjoint Φ T ∧ Φ.card = 2 ∧ (Φ ∩ F T).Nonempty ∧ W = (T \ Γ) ∪ Φ}.ncard + 1 ≤ min L (n - L)) ∧
  S.sum (fun T : Finset (Fin n) => (C T).card * (F T).card) * (max L (n - L) - 1) ≤ 4 * Nat.choose n L := by
  classical
  intro n L S C F hL hn info cross
  have col := fiber hL hn info cross
  constructor
  · intro W
    have he : {T | T ∈ S ∧ Rel C F T W} = ↑(S.filter (fun T => Rel C F T W)) := by ext; simp
    change {T | T ∈ S ∧ Rel C F T W}.ncard + 1 ≤ _
    rw [he, Set.ncard_coe_finset]
    exact col W
  let B : Finset (Finset (Fin n)) := univ.powersetCard L
  let r (T : Finset (Fin n)) := (B.filter (Rel C F T)).card
  have row (T) (ht : T ∈ S) :
      ((C T).card * (F T).card) * ((L-1) * (n-L-1)) ≤ 4 * r T := by
    obtain ⟨hl,hc,hf,_,_⟩ := info T ht
    have hx := pairCount T (C T) hc
    have hy := pairCount Tᶜ (F T) (fun x hx => mem_compl.mpr (disjoint_left.mp hf hx))
    rw [hl] at hx
    rw [card_compl,Fintype.card_fin,hl] at hy
    let D := pairs T (C T) ×ˢ pairs Tᶜ (F T)
    have data {p : Finset (Fin n) × Finset (Fin n)} (hp : p ∈ D) :
        p.1 ⊆ T ∧ p.1.card = 2 ∧ (p.1 ∩ C T).Nonempty ∧
        Disjoint p.2 T ∧ p.2.card = 2 ∧ (p.2 ∩ F T).Nonempty := by
      obtain ⟨hg,hp⟩ := mem_product.mp hp
      obtain ⟨hgs,hgc⟩ := mem_filter.mp hg
      obtain ⟨hps,hpf⟩ := mem_filter.mp hp
      obtain ⟨h₁,h₂⟩ := mem_powersetCard.mp hgs
      obtain ⟨h₃,h₄⟩ := mem_powersetCard.mp hps
      exact ⟨h₁,h₂,hgc,disjoint_left.mpr (fun _ hm => mem_compl.mp (h₃ hm)),h₄,hpf⟩
    let w (p : Finset (Fin n) × Finset (Fin n)) := (T \ p.1) ∪ p.2
    have hd : D.card ≤ r T := by
      apply card_le_card_of_injOn w
      · intro p hp
        obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := data hp
        apply mem_filter.mpr
        refine ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩,p.1,p.2,h₁,h₂,h₃,h₄,h₅,h₆,rfl⟩
        dsimp only [w]
        rw [card_union_of_disjoint (h₄.symm.mono_left sdiff_subset),card_sdiff_of_subset h₁,h₂,h₅,hl]
        omega
      · intro p hp q hq he
        have u := diffs (data hp).1 (data hp).2.2.2.1
        have v := diffs (data hq).1 (data hq).2.2.2.1
        change T \ w p = p.1 ∧ w p \ T = p.2 at u
        change T \ w q = q.1 ∧ w q \ T = q.2 at v
        rw [he] at u
        exact Prod.ext (u.1.symm.trans v.1) (u.2.symm.trans v.2)
    dsimp only [D] at hd
    rw [card_product] at hd
    have hh := Nat.mul_le_mul hx hy
    calc
      _ = ((C T).card * (L-1)) * ((F T).card * (n-L-1)) := by ring
      _ ≤ _ := hh
      _ = 4 * ((pairs T (C T)).card * (pairs Tᶜ (F T)).card) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hd
  have total : (∑ T ∈ S, r T) ≤ n.choose L * (min L (n-L) - 1) := by
    calc
      _ = ∑ W ∈ B, (S.filter (fun T => Rel C F T W)).card := by
        simp only [r,card_filter]
        apply sum_comm
      _ ≤ ∑ _W ∈ B, (min L (n-L) - 1) := sum_le_sum (fun W _ => by have := col W; omega)
      _ = _ := by simp [B,card_powersetCard]
  have hs := sum_le_sum row
  rw [← sum_mul, ← mul_sum] at hs
  have fac : (L-1) * (n-L-1) = (max L (n-L) - 1) * (min L (n-L) - 1) := by
    rcases le_total L (n-L) with h | h
    · rw [max_eq_right h,min_eq_left h,Nat.mul_comm]
    · rw [max_eq_left h,min_eq_right h]
  rw [fac, ← Nat.mul_assoc] at hs
  apply Nat.le_of_mul_le_mul_right (c := min L (n-L) - 1) _ (by omega)
  exact hs.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 4 total)

end PEqualNP.Outside.L_clb_665

theorem PEqualNP.Outside.L_clb_665 : ∀ (n L : ℕ) (S : Finset (Finset (Fin n))) (C F : Finset (Fin n) → Finset (Fin n)),
  2 ≤ L → L + 2 ≤ n →
  (∀ T ∈ S, T.card = L ∧ C T ⊆ T ∧ Disjoint (F T) T ∧ 2 ≤ (C T).card ∧ 2 ≤ (F T).card) →
  (∀ T ∈ S, ∀ T' ∈ S, ∀ c ∈ C T, ∀ f ∈ F T', ((T \ T') \ {c, f}).card ≠ 1) →
  (∀ W : Finset (Fin n),
    {T : Finset (Fin n) | T ∈ S ∧ ∃ Γ Φ : Finset (Fin n), Γ ⊆ T ∧ Γ.card = 2 ∧ (Γ ∩ C T).Nonempty ∧
      Disjoint Φ T ∧ Φ.card = 2 ∧ (Φ ∩ F T).Nonempty ∧ W = (T \ Γ) ∪ Φ}.ncard + 1 ≤ min L (n - L)) ∧
  S.sum (fun T : Finset (Fin n) => (C T).card * (F T).card) * (max L (n - L) - 1) ≤ 4 * Nat.choose n L := by
  exact PEqualNP.Outside.L_clb_665.result
