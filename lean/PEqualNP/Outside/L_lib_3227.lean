import PEqualNP.Defs
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.ExponentialBounds

import Mathlib.NumberTheory.Bertrand

namespace PEqualNP.Outside.L_lib_3227_aux

def GadgetStatement : Prop :=
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n d g b : Nat), 1 ≤ d → 1 ≤ g → 1 ≤ b → g*2^b ≤ 2*d → 3072*d+3 ≤ n →
  let V := Fin n
  let E := {p : V × V // p.1 ≠ p.2}
  let I := Fin d × Fin g × Fin b
  ∀ (s t u : V), s ≠ t → s ≠ u → t ≠ u →
    ∀ red : Finset E, Fintype.card E ≤ 3*red.card →
      Fintype.card E ≤ 3*((Finset.univ : Finset E) \ red).card →
      ∃ (fixed : Finset E) (data : (I → Bool) → Finset E) (query : I → Finset E)
        (layer : V → Fin 8), fixed.card ≤ 50*d+1 ∧
        (∀ x, data x ⊆ red ∧ Disjoint fixed (data x) ∧ (data x).card = d*g) ∧
        (∀ i, Disjoint red (query i) ∧ Disjoint fixed (query i) ∧
          (query i).card = 1 + 2^(b-1)) ∧
        ∀ x i, let active := fixed ∪ data x ∪ query i
               let arc := fun a c : V => ∃ e ∈ active, (e : E).val = (a,c)
               active.card ≤ 54*d+d*g ∧ (∀ a c, arc a c → layer a < layer c) ∧
                 Relation.ReflTransGen arc s u ∧ (Relation.ReflTransGen arc s t ↔ x i = true)

def FoldStatement : Prop :=
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n M q : Nat),
  let K := min n (6*(2*M+q+1)^2)
  ∃ (seeds : Nat) (h : Fin seeds → Fin n → Fin K), 0 < seeds ∧ seeds ≤ 2*(n+1) ∧
    let foldEdges := fun (z : Fin seeds) (G : Finset (Fin n × Fin n)) =>
      G.image (fun e => (h z e.1, h z e.2))
    let reaches := fun {k : Nat} (G : Finset (Fin k × Fin k)) =>
      Relation.ReflTransGen (fun a c : Fin k => (a,c) ∈ G)
    (∀ z A B, foldEdges z (A ∪ B) = foldEdges z A ∪ foldEdges z B) ∧
    (∀ z G a c, reaches G a c → reaches (foldEdges z G) (h z a) (h z c)) ∧
    ∀ (G : Finset (Fin n × Fin n)) (pins : Fin q → Fin n), G.card ≤ M →
      2*seeds ≤ 3*((Finset.univ : Finset (Fin seeds)).filter (fun z =>
        ∀ H ⊆ G, ∀ i j, reaches (foldEdges z H) (h z (pins i)) (h z (pins j)) ↔
          reaches H (pins i) (pins j))).card

section

variable {n p K : ℕ} [Fact p.Prime]

def raw (z : Fin p) (a : Fin n) : ZMod p := ZMod.finEquiv p z * (a.val : ZMod p)

def collision (K : ℕ) (e : Fin n × Fin n) : Finset (Fin p) :=
  Finset.univ.filter fun z => e.1 ≠ e.2 ∧ (raw z e.2).val ≤ (raw z e.1).val ∧
    (raw z e.1).val % K = (raw z e.2).val % K

theorem single (hn : n ≤ p) (e : Fin n × Fin n) :
    (collision (p := p) K e).card ≤ p/K+1 := by
  let g (z : Fin p) := (raw z e.1).val / K - (raw z e.2).val / K
  have hg (z : Fin p) (hz : z ∈ collision K e) :
      raw z e.1 - raw z e.2 = ((K * g z : ℕ) : ZMod p) := by
    obtain ⟨_, hle, hm⟩ := (Finset.mem_filter.mp hz).2
    have hdiv := Nat.div_le_div_right (c := K) hle
    have heq : K * g z + (raw z e.2).val = (raw z e.1).val := by
      dsimp [g]
      rw [Nat.mul_sub]
      have h1 := Nat.mod_add_div (raw z e.1).val K
      have h2 := Nat.mod_add_div (raw z e.2).val K
      omega
    have hc := congrArg (fun a : ℕ => (a : ZMod p)) heq
    simp only [Nat.cast_add, ZMod.natCast_zmod_val] at hc
    exact sub_eq_iff_eq_add.mpr hc.symm
  rw [← Finset.card_range (p/K+1)]
  apply Finset.card_le_card_of_injOn g
  · intro z _
    apply Finset.mem_range.mpr
    have hv := ZMod.val_lt (raw z e.1)
    have h := Nat.div_le_div_right (c := K) (show (raw z e.1).val ≤ p by omega)
    exact Nat.lt_succ_of_le ((Nat.sub_le ..).trans h)
  · intro z hz w hw hgw
    have he := (Finset.mem_filter.mp hz).2.1
    have hne : (e.1.val : ZMod p) ≠ (e.2.val : ZMod p) := by
      intro h
      have hh := congrArg ZMod.val h
      simp only [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le e.1.isLt hn),
        Nat.mod_eq_of_lt (lt_of_lt_of_le e.2.isLt hn)] at hh
      exact he (Fin.ext hh)
    have h := (hg z hz).trans ((congrArg (fun j : ℕ => ((K*j : ℕ) : ZMod p)) hgw).trans (hg w hw).symm)
    simp only [raw, ← mul_sub] at h
    exact (ZMod.finEquiv p).injective (mul_right_cancel₀ (sub_ne_zero.mpr hne) h)

theorem family (n t : ℕ) :
    ∃ (s : ℕ) (h : Fin s → Fin n → Fin (min n (6*(t+1)^2))), 0 < s ∧ s ≤ 2*(n+1) ∧
      ∀ S : Finset (Fin n), S.card ≤ t →
        2*s ≤ 3*(Finset.univ.filter (fun z => Set.InjOn (h z) (S : Set (Fin n)))).card := by
  classical
  by_cases hn : n ≤ 6*(t+1)^2
  · rw [min_eq_left hn]
    refine ⟨1, fun _ a => a, by decide, by omega, ?_⟩
    intro S _
    simp
  · rw [min_eq_right (by omega)]
    let K := 6*(t+1)^2
    have hK : 0 < K := by dsimp [K]; positivity
    obtain ⟨p, hp, hnp, hpn⟩ := Nat.bertrand n (by omega)
    let : Fact p.Prime := ⟨hp⟩
    let h (z : Fin p) (a : Fin n) : Fin K := ⟨(raw z a).val % K, Nat.mod_lt _ hK⟩
    refine ⟨p, h, by omega, by omega, ?_⟩
    intro S hs
    let bad := (S ×ˢ S).biUnion (collision (p := p) K)
    have hbad := Finset.card_biUnion_le_card_mul (S ×ˢ S) (collision (p := p) K)
      (p/K+1) (fun e _ => single hnp.le e)
    rw [Finset.card_product] at hbad
    change bad.card ≤ _ at hbad
    have hg : Finset.univ \ bad ⊆ Finset.univ.filter
        (fun z => Set.InjOn (h z) (S : Set (Fin n))) := by
      intro z hz
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      intro a ha b hb he
      by_contra hne
      apply (Finset.mem_sdiff.mp hz).2
      have hm := congrArg Fin.val he
      rcases le_total (raw z b).val (raw z a).val with hle | hle
      · exact Finset.mem_biUnion.mpr ⟨(a,b), Finset.mem_product.mpr ⟨ha,hb⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hle, hm⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨(b,a), Finset.mem_product.mpr ⟨hb,ha⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hne, hle, hm.symm⟩⟩
    have hgc := Finset.card_le_card hg
    have hcount := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ bad)
    simp only [Finset.card_univ, Fintype.card_fin] at hcount
    have ht : 6*(S.card*S.card) ≤ K := by
      dsimp [K]
      have := Nat.mul_le_mul hs hs
      nlinarith
    have hm := Nat.mul_le_mul_right (p/K+1) ht
    have hh := Nat.div_mul_le_self p K
    have hk : K ≤ p := by dsimp [K]; omega
    have hpay : 3*bad.card ≤ p := by nlinarith
    omega

noncomputable def folded {n K : ℕ} (h : Fin n → Fin K) (H : Finset (Fin n × Fin n)) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  H.image (fun e => (h e.1, h e.2))

def path {n : ℕ} (H : Finset (Fin n × Fin n)) :=
  Relation.ReflTransGen (fun a b : Fin n => (a,b) ∈ H)

theorem forward {n K : ℕ} (h : Fin n → Fin K) {H : Finset (Fin n × Fin n)}
    {a b : Fin n} (hp : path H a b) : path (folded h H) (h a) (h b) := by
  let _ : ∀ P : Prop, Decidable P := Classical.propDecidable
  apply Relation.ReflTransGen.lift (r := fun v w => (v,w) ∈ H) (p := fun v w => (v,w) ∈ folded h H) h _ a b hp
  intro a b hab
  exact Finset.mem_image_of_mem _ hab

theorem backward {n K : ℕ} (h : Fin n → Fin K) {H : Finset (Fin n × Fin n)}
    (S : Finset (Fin n)) (hi : Set.InjOn h (S : Set (Fin n)))
    (he : ∀ e ∈ H, e.1 ∈ S ∧ e.2 ∈ S)
    {a b : Fin n} (ha : a ∈ S) (hb : b ∈ S)
    (hp : path (folded h H) (h a) (h b)) : path H a b := by
  classical
  let _ : ∀ P : Prop, Decidable P := Classical.propDecidable
  let : Nonempty (Fin n) := ⟨a⟩
  let f := Function.invFunOn h (S : Set (Fin n))
  have hf (v : Fin n) (hv : v ∈ S) : f (h v) = v := hi.leftInvOn_invFunOn hv
  have hm : ∀ {x y : Fin K}, (x,y) ∈ folded h H → (f x,f y) ∈ H := by
    intro x y hxy
    obtain ⟨⟨v,w⟩, hvw, heq⟩ := Finset.mem_image.mp hxy
    cases heq
    simpa only [hf v (he _ hvw).1, hf w (he _ hvw).2] using hvw
  have hh : path H (f (h a)) (f (h b)) := Relation.ReflTransGen.lift (r := fun v w => (v,w) ∈ folded h H) (p := fun v w => (v,w) ∈ H) f (fun _ _ he => hm he) _ _ hp
  rwa [hf a ha, hf b hb] at hh

end

theorem shortSeeds : FoldStatement := by
  unfold FoldStatement
  classical
  let _ : ∀ P : Prop, Decidable P := Classical.propDecidable
  dsimp only
  intro n M q
  obtain ⟨s, h, hpos, hlen, hgood⟩ := family n (2*M+q)
  refine ⟨s, h, hpos, hlen, fun z A B => Finset.image_union ..,
    fun z G a c hp => forward (h z) hp, ?_⟩
  intro G pins hG
  let S := (G.image Prod.fst ∪ G.image Prod.snd) ∪ Finset.univ.image pins
  have hcard : S.card ≤ 2*M+q := by
    have h1 := Finset.card_union_le (G.image Prod.fst) (G.image Prod.snd)
    have h2 := Finset.card_union_le (G.image Prod.fst ∪ G.image Prod.snd) (Finset.univ.image pins)
    have h3 := Finset.card_image_le (s := G) (f := Prod.fst)
    have h4 := Finset.card_image_le (s := G) (f := Prod.snd)
    have h5 := Finset.card_image_le (s := Finset.univ) (f := pins)
    simp only [Finset.card_univ, Fintype.card_fin] at h5
    exact h2.trans ((Nat.add_le_add (h1.trans (Nat.add_le_add (h3.trans hG) (h4.trans hG))) h5).trans (by rw [two_mul]))
  apply (hgood S hcard).trans
  apply Nat.mul_le_mul_left
  apply Finset.card_le_card
  intro z hz
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  simp only [Finset.mem_filter] at hz
  intro H hH i j
  refine ⟨backward (h z) S hz.2 ?_ ?_ ?_,
    forward (h z)⟩
  · intro e he
    exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (hH he))),
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hH he)))⟩
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))

section

abbrev Arc (V : Type) := {p : V × V // p.1 ≠ p.2}

theorem edgeCount (n : ℕ) : Fintype.card (Arc (Fin n)) = n*n-n := by
  rw [Fintype.card_subtype_compl (fun e : Fin n × Fin n => e.1 = e.2)]
  let eqv : {e : Fin n × Fin n // e.1 = e.2} ≃ Fin n :=
    ⟨fun e => e.val.1,fun i => ⟨(i,i),rfl⟩,fun ⟨⟨_,_⟩,h⟩ => by cases h; rfl,fun _ => rfl⟩
  simp [Fintype.card_congr eqv]

theorem sample {V : Type} [DecidableEq V] (D : Finset V) (w : V → ℕ) (k : ℕ)
    (hk : k ≤ D.card) : ∃ B ⊆ D, B.card = k ∧
    k*(∑ i ∈ D, w i) ≤ D.card*(∑ i ∈ B, w i) := by
  induction D using Finset.strongInduction with
  | H D ih =>
    by_cases he : k = D.card
    · exact ⟨D, Finset.Subset.rfl, he.symm, by rw [he]⟩
    have hne : D.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a,ha,hm⟩ := Finset.exists_min_image D w hne
    have hcard := Finset.card_erase_of_mem ha
    obtain ⟨B,hB,hkB,hw⟩ := ih (D.erase a) (Finset.erase_ssubset ha) (by omega)
    have hs := Finset.sum_erase_add _ w ha
    have hl := Finset.card_nsmul_le_sum B w (w a) (fun x hx => hm x (Finset.erase_subset _ _ (hB hx)))
    rw [hkB, nsmul_eq_mul] at hl
    have hc : (D.erase a).card + 1 = D.card := by omega
    exact ⟨B,hB.trans (Finset.erase_subset _ _),hkB,by rw [← hs,← hc,Nat.mul_add,Nat.add_mul,one_mul]; exact Nat.add_le_add hw hl⟩

theorem deleteCost {n : ℕ} (R : Finset (Fin n × Fin n)) (H : Finset (Fin n)) :
    R.card ≤ (R.filter (fun e => e.1 ∉ H ∧ e.2 ∉ H)).card + 2*n*H.card := by
  classical
  let B := (H ×ˢ Finset.univ) ∪ (Finset.univ ×ˢ H)
  have hs : R ⊆ R.filter (fun e => e.1 ∉ H ∧ e.2 ∉ H) ∪ B := by
    intro e he
    by_cases h : e.1 ∈ H <;> by_cases h' : e.2 ∈ H <;> simp [B,he,h,h']
  have h1 := Finset.card_le_card hs
  have h2 := Finset.card_union_le (R.filter (fun e => e.1 ∉ H ∧ e.2 ∉ H)) B
  have h3 := Finset.card_union_le (H ×ˢ (Finset.univ : Finset (Fin n))) (Finset.univ ×ˢ H)
  change B.card ≤ _ at h3
  simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin] at h3
  nlinarith

theorem square {n k : ℕ} (hn : 128*k+3 ≤ n) (hsmall : 131 ≤ n)
    (R : Finset (Fin n × Fin n)) (hR : n*n-n ≤ 3*R.card)
    (T : Finset (Fin n)) (hT : T.card ≤ 3) :
    ∃ A B : Finset (Fin n), A.card = k ∧ B.card = k ∧
      A ⊆ Tᶜ ∧ B ⊆ Tᶜ ∧ Disjoint A B ∧
      k*k ≤ 4*(R.filter (fun e => e.1 ∈ A ∧ e.2 ∈ B)).card := by
  classical
  let U := R.filter (fun e => e.1 ∉ T ∧ e.2 ∉ T)
  have hd := deleteCost R T
  change R.card ≤ U.card + _ at hd
  have huc : Tᶜ.card ≤ n := by simp [Finset.card_compl]
  have hlarge : k ≤ Tᶜ.card := by simp [Finset.card_compl]; omega
  obtain ⟨A,hA,ha,hs⟩ := sample Tᶜ (fun a => (U.filter (fun e => e.1 = a)).card) k hlarge
  let L := U.filter (fun e => e.1 ∈ A)
  rw [Finset.sum_card_fiberwise_eq_card_filter, Finset.sum_card_fiberwise_eq_card_filter] at hs
  have hall : U.filter (fun e => e.1 ∈ Tᶜ) = U := by
    apply Finset.filter_true_of_mem
    intro e he
    exact Finset.mem_compl.mpr (Finset.mem_filter.mp he).2.1
  rw [hall] at hs
  change k*U.card ≤ Tᶜ.card*L.card at hs
  have hL := hs.trans (Nat.mul_le_mul_right L.card huc)
  let D := Tᶜ \ A
  have hcD : k ≤ D.card := by
    dsimp [D]
    rw [Finset.card_sdiff_of_subset hA,Finset.card_compl,Fintype.card_fin,ha]
    omega
  obtain ⟨B,hB,hb,hsB⟩ := sample D (fun b => (L.filter (fun e => e.2 = b)).card) k hcD
  rw [Finset.sum_card_fiberwise_eq_card_filter, Finset.sum_card_fiberwise_eq_card_filter] at hsB
  let C := L.filter (fun e => e.2 ∈ D)
  let E := R.filter (fun e => e.1 ∈ A ∧ e.2 ∈ B)
  have hdis : Disjoint A B := Finset.disjoint_left.mpr (fun x hx hy => (Finset.mem_sdiff.mp (hB hy)).2 hx)
  refine ⟨A,B,ha,hb,hA,hB.trans (Finset.sdiff_subset),hdis,?_⟩
  have hBC : L.filter (fun e => e.2 ∈ B) ⊆ E := by
    intro e he
    obtain ⟨hl,hb'⟩ := Finset.mem_filter.mp he
    obtain ⟨hu,ha'⟩ := Finset.mem_filter.mp hl
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, ha',hb'⟩
  have hdD : D.card ≤ n := (Finset.card_le_card Finset.sdiff_subset).trans huc
  have hE : k*C.card ≤ n*E.card := hsB.trans (Nat.mul_le_mul hdD (Finset.card_le_card hBC))
  have hcover : L ⊆ C ∪ A ×ˢ A := by
    intro e he
    obtain ⟨hu,ha'⟩ := Finset.mem_filter.mp he
    by_cases he' : e.2 ∈ A
    · exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨ha',he'⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he,Finset.mem_sdiff.mpr
        ⟨Finset.mem_compl.mpr (Finset.mem_filter.mp hu).2.2,he'⟩⟩)
  have hLC := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  rw [Finset.card_product,ha] at hLC
  have ht := Nat.mul_le_mul_left (2*n) hT
  have hn2 : n ≤ n*n := Nat.le_mul_self n
  have hdens : n*n + 12*n*k ≤ 4*U.card := by
    have hnk := Nat.mul_le_mul_left n hn
    have hns := Nat.mul_le_mul_left n hsmall
    have heq : n*n-n+n = n*n := Nat.sub_add_cancel hn2
    nlinarith
  change k*k ≤ 4*E.card
  have h1 := Nat.mul_le_mul_left k hdens
  have h2 := Nat.mul_le_mul_left n hLC
  have h3 : k*n*n ≤ 4*n*C.card := by nlinarith
  have h4 := Nat.mul_le_mul_left k h3
  have h5 := Nat.mul_le_mul_left n hE
  by_contra! hh
  have := Nat.mul_lt_mul_of_pos_left hh (show 0 < n*n by positivity)
  nlinarith

theorem matching {n : ℕ} (B : Finset (Fin n × Fin n)) (hB : n*n-n ≤ 3*B.card)
    (hloop : ∀ e ∈ B, e.1 ≠ e.2) (k : ℕ) (H : Finset (Fin n)) (hc : 8*(H.card+2*k)+1 ≤ n) :
    ∃ f : Fin k → Bool → Fin n, (∀ i, (f i false,f i true) ∈ B) ∧
      (∀ i b, f i b ∉ H) ∧ ∀ i j b c, f i b = f j c → i = j ∧ b = c := by
  classical
  induction k generalizing H with
  | zero => exact ⟨Fin.elim0,by intro i; exact i.elim0,by intro i; exact i.elim0,by intro i; exact i.elim0⟩
  | succ k ih =>
    have hpos : (B.filter (fun e => e.1 ∉ H ∧ e.2 ∉ H)).Nonempty := by
      apply Finset.card_pos.mp
      have hdel := deleteCost B H
      have h1 := Nat.mul_le_mul_left n hc
      have h2 := Nat.sub_add_cancel (Nat.le_mul_self n)
      by_contra! hn
      nlinarith
    obtain ⟨⟨a,b⟩,hab⟩ := hpos
    obtain ⟨hab,ha,hb⟩ := Finset.mem_filter.mp hab
    have hne := hloop (a,b) hab
    let D := insert a (insert b H)
    have hcD : D.card ≤ H.card+2 :=
      (Finset.card_insert_le ..).trans (by have := Finset.card_insert_le b H; omega)
    obtain ⟨f,hf,hout,hinj⟩ := ih D (by omega)
    let v (c : Bool) := if c then b else a
    let g : Fin (k+1) → Bool → Fin n := Fin.cases v f
    refine ⟨g,?_,?_,?_⟩
    · intro i
      exact Fin.cases hab hf i
    · intro i
      refine Fin.cases ?_ ?_ i
      · intro c
        cases c <;> assumption
      · intro j c hj
        exact hout j c (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hj))
    · have hsep (i : Fin k) (c d : Bool) : v c ≠ f i d := by
        intro h
        apply hout i d
        rw [← h]
        cases c <;> simp [D,v]
      intro i j
      induction i using Fin.cases <;> induction j using Fin.cases
      · intro c d
        cases c <;> cases d <;> simp [g,v,hne,Ne.symm hne]
      · intro c d he
        exact False.elim (hsep _ _ _ he)
      · intro c d he
        exact False.elim (hsep _ _ _ he.symm)
      · intro c d he
        obtain ⟨hi,hb⟩ := hinj _ _ _ _ he
        exact ⟨congrArg Fin.succ hi,hb⟩

abbrev Tag (L R : Type) := Fin 3 ⊕ ((L ⊕ R) ⊕ ((L ⊕ R) × Bool))

def term {L R : Type} (i : Fin 3) : Tag L R := .inl i
def mid {L R : Type} (i : L ⊕ R) : Tag L R := .inr (.inl i)
def tip {L R : Type} (i : L ⊕ R) (b : Bool) : Tag L R := .inr (.inr (i,b))

theorem sumInj {L R V : Type} {f : L → V} {g : R → V} (hf : Function.Injective f)
    (hg : Function.Injective g) (hd : ∀ i j, f i ≠ g j) : Function.Injective (Sum.elim f g) := by
  rintro (i|i) (j|j) h
  · exact congrArg Sum.inl (hf h)
  · exact (hd _ _ h).elim
  · exact (hd _ _ h.symm).elim
  · exact congrArg Sum.inr (hg h)

theorem layout {n : ℕ} (s t u : Fin n) (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u)
    (A B : Finset (Fin n)) (hA : A ⊆ ({s,t,u} : Finset _)ᶜ)
    (hB : B ⊆ ({s,t,u} : Finset _)ᶜ) (hd : Disjoint A B)
    (blue : Finset (Fin n × Fin n)) (hc : n*n-n ≤ 3*blue.card)
    (hnl : ∀ e ∈ blue, e.1 ≠ e.2) (hn : 8*(3+3*(A.card+B.card))+1 ≤ n) :
    ∃ f : Tag (↥A) (↥B) ↪ Fin n,
      f (term 0) = s ∧ f (term 1) = t ∧ f (term 2) = u ∧
      (∀ a : ↥A, f (mid (.inl a)) = a.val) ∧ (∀ b : ↥B, f (mid (.inr b)) = b.val) ∧
      ∀ i, (f (tip i false), f (tip i true)) ∈ blue := by
  classical
  let T : Finset (Fin n) := {s,t,u}
  let H := T ∪ (A ∪ B)
  have hT : T.card ≤ 3 := by simp [T,hst,hsu,htu]
  have hH : H.card ≤ 3+(A.card+B.card) :=
    (Finset.card_union_le ..).trans (Nat.add_le_add hT (Finset.card_union_le ..))
  let e := Fintype.equivFin (↥A ⊕ ↥B)
  have he : Fintype.card (↥A ⊕ ↥B) = A.card+B.card := by simp
  obtain ⟨g,hg,hout,hgI⟩ := matching blue hc hnl (Fintype.card (↥A ⊕ ↥B)) H (by rw [he]; omega)
  let l : Fin 3 → Fin n := ![s,t,u]
  let m : ↥A ⊕ ↥B → Fin n := Sum.elim Subtype.val Subtype.val
  let v (p : (↥A ⊕ ↥B) × Bool) := g (e p.1) p.2
  have hl (i : Fin 3) : l i ∈ T := by fin_cases i <;> simp [l,T]
  have hlI : Function.Injective l := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [l, Ne.symm hst, Ne.symm hsu, Ne.symm htu]
  have hmI : Function.Injective m := sumInj Subtype.val_injective Subtype.val_injective
    (fun a b heq => Finset.disjoint_left.mp hd a.property (heq ▸ b.property))
  have hvI : Function.Injective v := by
    intro i j hh
    obtain ⟨h1,h2⟩ := hgI _ _ _ _ hh
    exact Prod.ext (e.injective h1) h2
  have hm (j : ↥A ⊕ ↥B) : m j ∈ A ∪ B := by
    cases j with
    | inl j => exact Finset.mem_union_left _ j.property
    | inr j => exact Finset.mem_union_right _ j.property
  have hmt (j : ↥A ⊕ ↥B) : m j ∉ T := by
    cases j with
    | inl j => exact Finset.mem_compl.mp (hA j.property)
    | inr j => exact Finset.mem_compl.mp (hB j.property)
  have hv (j : (↥A ⊕ ↥B) × Bool) : v j ∉ H := hout _ _
  let f := Sum.elim l (Sum.elim m v)
  have hI : Function.Injective f := by
    apply sumInj hlI (sumInj hmI hvI (fun i j h => hv j (h ▸ Finset.mem_union_right _ (hm i))))
    intro i j hh
    cases j with
    | inl j => change l i = m j at hh; exact hmt j (hh ▸ hl i)
    | inr j => change l i = v j at hh; exact hv j (hh ▸ Finset.mem_union_left _ (hl i))
  exact ⟨⟨f,hI⟩,rfl,rfl,rfl,fun _ => rfl,fun _ => rfl,fun i => hg (e i)⟩

abbrev Key (L R : Type) := (Fin 3 × L) ⊕ ((Fin 3 × R) ⊕ ((L × R) ⊕ Unit))
variable {L R V : Type}

abbrev leftE (k : Fin 3) (i : L) : Key L R := .inl (k,i)
abbrev rightE (k : Fin 3) (j : R) : Key L R := .inr (.inl (k,j))
abbrev jump (i : L) (j : R) : Key L R := .inr (.inr (.inl (i,j)))
abbrev direct : Key L R := .inr (.inr (.inr ()))

def ends : Key L R → Tag L R × Tag L R
  | .inl (k,i) => ![(term 0,tip (.inl i) false), (tip (.inl i) false,tip (.inl i) true),
      (tip (.inl i) true,mid (.inl i))] k
  | .inr (.inl (k,j)) => ![(mid (.inr j),tip (.inr j) false), (tip (.inr j) false,tip (.inr j) true),
      (tip (.inr j) true,term 1)] k
  | .inr (.inr (.inl (i,j))) => (mid (.inl i),mid (.inr j))
  | .inr (.inr (.inr _)) => (term 0,term 2)

def level : Tag L R → Fin 8
  | .inl i => if i = 0 then 0 else 7
  | .inr (.inl (.inl _)) => 3
  | .inr (.inl (.inr _)) => 4
  | .inr (.inr (.inl _, b)) => if b then 2 else 1
  | .inr (.inr (.inr _, b)) => if b then 6 else 5

theorem rises (e : Key L R) : level (ends e).1 < level (ends e).2 := by
  rcases e with ⟨k,i⟩ | ⟨k,j⟩ | ⟨i,j⟩ | u
  · fin_cases k <;> exact of_decide_eq_true rfl
  · fin_cases k <;> exact of_decide_eq_true rfl
  · exact of_decide_eq_true rfl
  · exact of_decide_eq_true rfl

def edge (f : Tag L R ↪ V) (e : Key L R) : Arc V :=
  ⟨(f (ends e).1, f (ends e).2), fun h => (rises e).ne (congrArg level (f.injective h))⟩

def allowed (i : L) (Q : R → Prop) (D : L → R → Prop) : Key L R → Prop
  | .inl (k,j) => k = 1 → j = i
  | .inr (.inl (k,j)) => k = 1 → Q j
  | .inr (.inr (.inl (j,b))) => D j b
  | .inr (.inr (.inr _)) => True

def seen (i : L) (Q : R → Prop) (D : L → R → Prop) : Tag L R → Prop
  | .inl k => k = 1 → ∃ j, D i j ∧ Q j
  | .inr (.inl (.inl j)) => j = i
  | .inr (.inl (.inr j)) => D i j
  | .inr (.inr (.inl j, b)) => b = true → j = i
  | .inr (.inr (.inr j, b)) => D i j ∧ (b = true → Q j)

theorem stepSeen {i : L} {Q : R → Prop} {D : L → R → Prop} (e : Key L R) :
    allowed i Q D e → seen i Q D (ends e).1 → seen i Q D (ends e).2 := by
  rcases e with ⟨k,j⟩ | ⟨k,j⟩ | ⟨j,b⟩ | u
  · fin_cases k <;> simp [allowed,seen,ends,term,tip,mid]
  · fin_cases k <;> simp [allowed,seen,ends,term,tip,mid] <;> aesop
  · simp [allowed,seen,ends,mid]
    rintro h rfl
    exact h
  · simp [seen,ends,term]

def arc (H : Finset (Arc V)) (a b : V) := ∃ e ∈ H, e.val = (a,b)

noncomputable def layer (f : Tag L R ↪ V) (a : V) : Fin 8 :=
  level (Function.invFun f a)

theorem inc [DecidableEq V] (f : Tag L R ↪ V) (H : Finset (Key L R)) :
    ∀ a b, arc (H.image (edge f)) a b → layer f a < layer f b := by
  rintro a b ⟨_,he,hab⟩
  obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp he
  cases hab
  simpa [layer,edge,Function.leftInverse_invFun f.injective _] using rises e

theorem necessary [DecidableEq V] (f : Tag L R ↪ V) (H : Finset (Key L R))
    {i : L} {Q : R → Prop} {D : L → R → Prop} (h : ∀ e ∈ H, allowed i Q D e)
    (hr : Relation.ReflTransGen (arc (H.image (edge f))) (f (term 0)) (f (term 1))) :
    ∃ j, D i j ∧ Q j := by
  let v := Function.invFun f
  have hv (j : Tag L R) : v (f j) = j := Function.leftInverse_invFun f.injective j
  have step {a b} (he : arc (H.image (edge f)) a b) :
      seen i Q D (v a) → seen i Q D (v b) := by
    obtain ⟨e,he,hab⟩ := he
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp he
    cases hab
    simpa only [edge,hv] using stepSeen k (h k hk)
  have run {b} (hh : Relation.ReflTransGen (arc (H.image (edge f))) (f (term 0)) b) :
      seen i Q D (v b) := by
    induction hh with
    | refl => rw [hv]; simp [term, seen]
    | tail _ he ih => exact step he ih
  have result := run hr
  rw [hv] at result
  exact result rfl

theorem hasStep [DecidableEq V] (f : Tag L R ↪ V) {H : Finset (Key L R)}
    (e : Key L R) (he : e ∈ H) : arc (H.image (edge f)) (f (ends e).1) (f (ends e).2) :=
  ⟨edge f e, Finset.mem_image_of_mem _ he, rfl⟩

theorem pathU [DecidableEq V] (f : Tag L R ↪ V) {H : Finset (Key L R)} (he : direct ∈ H) :
    Relation.ReflTransGen (arc (H.image (edge f))) (f (term 0)) (f (term 2)) :=
  .single (hasStep f direct he)

theorem enough [DecidableEq V] (f : Tag L R ↪ V) {H : Finset (Key L R)} (i : L) (j : R)
    (hl : ∀ k, leftE k i ∈ H) (hm : jump i j ∈ H) (hr : ∀ k, rightE k j ∈ H) :
    Relation.ReflTransGen (arc (H.image (edge f))) (f (term 0)) (f (term 1)) := by
  have h0 := hasStep f _ (hl 0)
  have h1 := hasStep f _ (hl 1)
  have h2 := hasStep f _ (hl 2)
  have h3 := hasStep f _ hm
  have h4 := hasStep f _ (hr 0)
  have h5 := hasStep f _ (hr 1)
  have h6 := hasStep f _ (hr 2)
  exact ((((((Relation.ReflTransGen.single h0).tail h1).tail h2).tail h3).tail h4).tail h5).tail h6


def decode : Tag L R × Tag L R → Option (Key L R)
  | (.inl _, .inl _) => some direct
  | (.inl _, .inr (.inr (.inl i,_))) => some (leftE 0 i)
  | (.inr (.inr (.inl i,_)), .inr (.inr (.inl _,_))) => some (leftE 1 i)
  | (.inr (.inr (.inl i,_)), .inr (.inl (.inl _))) => some (leftE 2 i)
  | (.inr (.inl (.inl i)), .inr (.inl (.inr j))) => some (jump i j)
  | (.inr (.inl (.inr j)), .inr (.inr (.inr _,_))) => some (rightE 0 j)
  | (.inr (.inr (.inr j,_)), .inr (.inr (.inr _,_))) => some (rightE 1 j)
  | (.inr (.inr (.inr j,_)), .inl _) => some (rightE 2 j)
  | _ => none

theorem edgeInj (f : Tag L R ↪ V) : Function.Injective (edge f) := by
  have hd (e : Key L R) : decode (ends e) = some e := by
    rcases e with ⟨k,i⟩|⟨k,j⟩|⟨i,j⟩|j
    · fin_cases k <;> rfl
    · fin_cases k <;> rfl
    · rfl
    · rfl
  intro e d hh
  have he : ends e = ends d := Prod.ext
    (f.injective (congrArg (fun x : Arc V => x.val.1) hh))
    (f.injective (congrArg (fun x : Arc V => x.val.2) hh))
  exact Option.some.inj ((hd e).symm.trans ((congrArg decode he).trans (hd d)))

variable [DecidableEq L] [DecidableEq R]

def fixedL [Fintype L] [Fintype R] : Finset (Key L R) :=
  insert direct (((Finset.univ.image (leftE 0)) ∪ (Finset.univ.image (leftE 2))) ∪
    ((Finset.univ.image (rightE 0)) ∪ (Finset.univ.image (rightE 2))))

theorem fixedCount [Fintype L] [Fintype R] :
    (fixedL (L := L) (R := R)).card ≤ 2*Fintype.card L + 2*Fintype.card R + 1 := by
  unfold fixedL
  apply (Finset.card_insert_le ..).trans
  apply Nat.add_le_add_right
  apply (Finset.card_union_le ..).trans
  apply Nat.add_le_add <;> apply (Finset.card_union_le ..).trans <;>
    apply (Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans <;>
    simp [two_mul]

theorem fixedSpec [Fintype L] [Fintype R] (e : Key L R) : e ∈ fixedL ↔
    e = direct ∨ (∃ i, e = leftE 0 i ∨ e = leftE 2 i) ∨ (∃ j, e = rightE 0 j ∨ e = rightE 2 j) := by
  simp only [fixedL,Finset.mem_insert,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and]
  simp_rw [eq_comm (a := e)]
  grind

omit [DecidableEq L] [DecidableEq R] in
theorem imageDisjoint [DecidableEq V] (f : Tag L R ↪ V) {S T : Finset (Key L R)}
    (hd : Disjoint S T) : Disjoint (S.image (edge f)) (T.image (edge f)) := by
  apply Finset.disjoint_left.mpr
  intro e hs ht
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨j,hj,he⟩ := Finset.mem_image.mp ht
  exact Finset.disjoint_left.mp hd hi (edgeInj f he ▸ hj)

theorem rows {n d : ℕ} (A B : Finset (Fin n)) (hA : A.card = 16*d) (hB : B.card = 16*d)
    (R : Finset (Fin n × Fin n)) (hR : (16*d)*(16*d) ≤ 4*(R.filter
      (fun e => e.1 ∈ A ∧ e.2 ∈ B)).card) (hd : 0 < d) :
    ∃ S ⊆ A, S.card = d ∧ ∀ a ∈ S, 2*d ≤ (B.filter (fun b => (a,b) ∈ R)).card := by
  classical
  let U := R.filter (fun e => e.1 ∈ A ∧ e.2 ∈ B)
  let w (a : Fin n) := (B.filter (fun b => (a,b) ∈ R)).card
  have hf (a) : (U.filter (fun e => e.1 = a)).card ≤ w a := by
    apply Finset.card_le_card_of_injOn Prod.snd
    · rintro ⟨i,j⟩ h
      obtain ⟨hu,rfl⟩ := Finset.mem_filter.mp h
      obtain ⟨hr,_,hb⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨hb,hr⟩
    · rintro ⟨i,j⟩ hx ⟨i',j'⟩ hy he
      exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) he
  have htot : U.card ≤ ∑ a ∈ A, w a := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := A)
      (fun _ he => (Finset.mem_filter.mp he).2.1)]
    exact Finset.sum_le_sum (fun a _ => hf a)
  let G := A.filter (fun a => 2*d ≤ w a)
  have hn : d ≤ G.card := by
    by_contra! hh
    have hsum := Finset.sum_sdiff (f := w) (Finset.filter_subset (fun a => 2*d ≤ w a) A)
    change (∑ a ∈ A \ G, w a) + (∑ a ∈ G, w a) = _ at hsum
    have h1 := Finset.sum_le_card_nsmul G w B.card (fun _ _ => Finset.card_filter_le ..)
    have h2 := Finset.sum_le_card_nsmul (A \ G) w (2*d) (by
      intro a ha
      have ⟨ha,hg⟩ := Finset.mem_sdiff.mp ha
      by_contra! hh
      exact hg (Finset.mem_filter.mpr ⟨ha,hh.le⟩))
    have hg := Nat.mul_le_mul_right B.card hh.le
    have hsmall := Nat.mul_le_mul_right (2*d) (Finset.card_le_card (Finset.sdiff_subset (s := A) (t := G)))
    change (16*d)*(16*d) ≤ 4*U.card at hR
    simp only [nsmul_eq_mul,hB,hA] at h1 h2 hg hsmall
    nlinarith [Nat.mul_pos hd hd]
  obtain ⟨S,hS,hs⟩ := Finset.exists_subset_card_eq hn
  exact ⟨S,hS.trans (Finset.filter_subset ..),hs,fun a ha => (Finset.mem_filter.mp (hS ha)).2⟩

set_option maxHeartbeats 1500000 in
theorem storage [DecidableEq V] [Fintype L] [Fintype R] {d g c : ℕ} (fa : Fin d ≃ L)
    (code : Fin d → (Fin g × (Fin (c+1) → Bool)) ↪ R)
    (hcard : Fintype.card R = 16*d) (hpow : 2^c ≤ 2*d) (hd : 1 ≤ d)
    (f : Tag L R ↪ V) (red : Finset (Arc V))
    (hJ : ∀ i j w, edge f (jump (fa i) (code i (j,w))) ∈ red)
    (hL : ∀ i, edge f (leftE 1 (fa i)) ∉ red)
    (hR : ∀ j, edge f (rightE 1 j) ∉ red) :
    let I := Fin d × Fin g × Fin (c+1)
    ∃ (fixed : Finset (Arc V)) (data : (I → Bool) → Finset (Arc V)) (query : I → Finset (Arc V)),
      fixed.card ≤ 50*d+1 ∧
      (∀ x, data x ⊆ red ∧ Disjoint fixed (data x) ∧ (data x).card = d*g) ∧
      (∀ i, Disjoint red (query i) ∧ Disjoint fixed (query i) ∧ (query i).card = 1+2^c) ∧
      ∀ x i, let H := fixed ∪ data x ∪ query i
             H.card ≤ 54*d+d*g ∧ (∀ a b, arc H a b → layer f a < layer f b) ∧
               Relation.ReflTransGen (arc H) (f (term 0)) (f (term 2)) ∧
               (Relation.ReflTransGen (arc H) (f (term 0)) (f (term 1)) ↔ x i = true) := by
  classical
  let I := Fin d × Fin g × Fin (c+1)
  let pat (x : I → Bool) (i : Fin d) (j : Fin g) (k : Fin (c+1)) := x (i,j,k)
  let val (x : I → Bool) (p : Fin d × Fin g) := jump (fa p.1) (code p.1 (p.2,pat x p.1 p.2))
  let D (x : I → Bool) := Finset.univ.image (val x)
  let sel (i : I) (w : Fin c → Bool) := rightE (L := L) 1
    (code i.1 (i.2.1, i.2.2.insertNth true w))
  let Q (i : I) := insert (leftE 1 (fa i.1)) (Finset.univ.image (sel i))
  let F := fixedL (L := L) (R := R)
  have hdC x : (D x).card = d*g := by
    have hinj : Function.Injective (val x) := by
      rintro ⟨i,j⟩ ⟨i',j'⟩ he
      change jump _ _ = jump _ _ at he
      simp only [jump,Sum.inr.injEq,Sum.inl.injEq,Prod.mk.injEq] at he
      obtain ⟨hi,hv⟩ := he
      obtain rfl := fa.injective hi
      exact Prod.ext rfl (congrArg Prod.fst ((code i).injective hv))
    simp [D,Finset.card_image_of_injective _ hinj]
  have hqC i : (Q i).card = 1+2^c := by
    have hinj : Function.Injective (sel i) := by
      intro u v h
      have hh : code i.1 (i.2.1, i.2.2.insertNth true u) =
          code i.1 (i.2.1, i.2.2.insertNth true v) := by simpa [sel,rightE] using h
      have hv := congrArg Prod.snd ((code i.1).injective hh)
      funext j
      simpa using congrFun hv (i.2.2.succAbove j)
    have hn : leftE 1 (fa i.1) ∉ Finset.univ.image (sel i) := by simp [sel,leftE,rightE]
    simp [Q,hn,Finset.card_image_of_injective _ hinj,Nat.add_comm]
  have hFC := fixedCount (L := L) (R := R)
  have hCL := Fintype.card_congr fa
  simp only [Fintype.card_fin] at hCL
  change F.card ≤ _ at hFC
  rw [← hCL,hcard] at hFC
  have fixedNo (i : L) (j : R) : jump i j ∉ F := by simp [F,fixedSpec,jump,leftE,rightE,direct]
  have fixedLG (i : L) : leftE (R := R) 1 i ∉ F := by simp [F,fixedSpec,leftE,rightE,direct]
  have fixedRG (j : R) : rightE (L := L) 1 j ∉ F := by simp [F,fixedSpec,leftE,rightE,direct]
  refine ⟨F.image (edge f),fun x => (D x).image (edge f),fun i => (Q i).image (edge f),?_,?_,?_,?_⟩
  · apply Finset.card_image_le.trans
    omega
  · intro x
    refine ⟨?_,imageDisjoint f (Finset.disjoint_left.mpr ?_),?_⟩
    · intro e he
      obtain ⟨key,hkey,rfl⟩ := Finset.mem_image.mp he
      obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp hkey
      exact hJ _ _ _
    · intro e he he'
      obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp he'
      exact fixedNo _ _ he
    · rw [Finset.card_image_of_injective _ (edgeInj f),hdC]
  · intro i
    refine ⟨Finset.disjoint_left.mpr ?_,imageDisjoint f (Finset.disjoint_left.mpr ?_),?_⟩
    · intro e he he'
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp he'
      rcases Finset.mem_insert.mp hk with rfl|hm
      · exact hL _ he
      · obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hm
        exact hR _ he
    · intro e he he'
      rcases Finset.mem_insert.mp he' with rfl|hm
      · exact fixedLG _ he
      · obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hm
        exact fixedRG _ he
    · rw [Finset.card_image_of_injective _ (edgeInj f),hqC]
  · intro x i
    dsimp only
    rw [← Finset.image_union,← Finset.image_union]
    let H := F ∪ D x ∪ Q i
    have addF {e} (he : e ∈ F) : e ∈ H := Finset.mem_union_left _ (Finset.mem_union_left _ he)
    have addD {e} (he : e ∈ D x) : e ∈ H := Finset.mem_union_left _ (Finset.mem_union_right _ he)
    have addQ {e} (he : e ∈ Q i) : e ∈ H := Finset.mem_union_right _ he
    have hCard := Finset.card_union_le (F ∪ D x) (Q i)
    have hCard' := Finset.card_union_le F (D x)
    rw [hdC] at hCard'
    rw [hqC] at hCard
    refine ⟨Finset.card_image_le.trans (by omega),inc f H,pathU f (addF ((fixedSpec _).2 (Or.inl rfl))),?_,?_⟩
    · intro hpath
      let has (l : L) (r : R) := ∃ p : Fin d × Fin g, fa p.1 = l ∧ code p.1 (p.2,pat x p.1 p.2) = r
      let check (r : R) := ∃ w : Fin c → Bool, code i.1 (i.2.1,i.2.2.insertNth true w) = r
      have hal (e : Key L R) (he : e ∈ H) : allowed (fa i.1) check has e := by
        rcases Finset.mem_union.mp he with he|he
        · rcases Finset.mem_union.mp he with he|he
          · rcases (fixedSpec e).1 he with rfl|⟨j,hj⟩|⟨j,hj⟩
            · trivial
            · rcases hj with rfl|rfl <;> simp [allowed]
            · rcases hj with rfl|rfl <;> simp [allowed]
          · obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp he
            exact ⟨p,rfl,rfl⟩
        · rcases Finset.mem_insert.mp he with rfl|he
          · exact fun _ => rfl
          · obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp he
            exact fun _ => ⟨w,rfl⟩
      obtain ⟨j,⟨⟨row,col⟩,hrow,hcode⟩,⟨w,hw⟩⟩ := necessary f H hal hpath
      have hr : row = i.1 := fa.injective hrow
      subst row
      have hp := (code i.1).injective (hcode.trans hw.symm)
      have hc : col = i.2.1 := congrArg Prod.fst hp
      subst col
      have hh := congrFun (congrArg Prod.snd hp) i.2.2
      simpa [pat] using hh
    · intro hbit
      apply enough f (fa i.1) (code i.1 (i.2.1,pat x i.1 i.2.1))
      · intro k
        fin_cases k
        · exact addF ((fixedSpec _).2 (Or.inr (Or.inl ⟨_,Or.inl rfl⟩)))
        · exact addQ (Finset.mem_insert_self ..)
        · exact addF ((fixedSpec _).2 (Or.inr (Or.inl ⟨_,Or.inr rfl⟩)))
      · exact addD (Finset.mem_image_of_mem (val x) (Finset.mem_univ (i.1,i.2.1)))
      · intro k
        fin_cases k
        · exact addF ((fixedSpec _).2 (Or.inr (Or.inr ⟨_,Or.inl rfl⟩)))
        · apply addQ
          apply Finset.mem_insert_of_mem
          apply Finset.mem_image.mpr
          refine ⟨i.2.2.removeNth (pat x i.1 i.2.1),Finset.mem_univ _,?_⟩
          have hb : pat x i.1 i.2.1 i.2.2 = true := hbit
          simp [sel, ← hb]
        · exact addF ((fixedSpec _).2 (Or.inr (Or.inr ⟨_,Or.inr rfl⟩)))

end

theorem arcStorage : GadgetStatement := by
  unfold GadgetStatement
  classical
  dsimp only
  intro n d g b hd hgp hb hsize hn s t u hst hsu htu red hred hblue
  cases b with
  | zero => omega
  | succ c =>
    let C := (Finset.univ : Finset (Arc (Fin n))) \ red
    let U := red.image Subtype.val
    let W := C.image Subtype.val
    have hu : U.card = red.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hw : W.card = C.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hr : n*n-n ≤ 3*U.card := by
      rw [hu, ← edgeCount]
      convert hred using 2
    have hblue' : n*n-n ≤ 3*W.card := by
      rw [hw, ← edgeCount]
      convert hblue using 3
      congr!
    obtain ⟨A,B,hA,hB,hAt,hBt,hdis,hcount⟩ := square
      (k := 16*d) (by omega) (by omega) U hr {s,t,u} (by simp [hst,hsu,htu])
    obtain ⟨S,hSA,hS,hdeg⟩ := rows A B hA hB U hcount hd
    obtain ⟨f,hs,ht,hU,hl,hr',hg⟩ := layout s t u hst hsu htu S B
      (hSA.trans hAt) hBt (Finset.disjoint_of_subset_left hSA hdis) W hblue'
      (by intro e he; obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp he; exact j.property)
      (by rw [hS,hB]; omega)
    let fa := (S.equivFinOfCardEq hS).symm
    let N (i : Fin d) := B.filter (fun v => ((fa i).val,v) ∈ U)
    have emb (i : Fin d) : Nonempty ((Fin g × (Fin (c+1) → Bool)) ↪ ↥(N i)) := by
      apply Function.Embedding.nonempty_iff_card_le.mpr
      simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe]
      exact hsize.trans (hdeg _ (fa i).property)
    let sel (i : Fin d) := (emb i).some
    let code (i : Fin d) : (Fin g × (Fin (c+1) → Bool)) ↪ ↥B :=
      (sel i).trans ⟨fun v => ⟨v.val,(Finset.mem_filter.mp v.property).1⟩,
        fun _ _ h => Subtype.ext (congrArg (fun v : ↥B => v.val) h)⟩
    have hj (i : Fin d) (j : Fin g) (w : Fin (c+1) → Bool) :
        edge f (jump (fa i) (code i (j,w))) ∈ red := by
      have h := (Finset.mem_filter.mp (sel i (j,w)).property).2
      obtain ⟨e,he,heq⟩ := Finset.mem_image.mp h
      have eqe : edge f (jump (fa i) (code i (j,w))) = e := by
        apply Subtype.ext
        change (f (mid (.inl (fa i))), f (mid (.inr (code i (j,w))))) = _
        rw [hl, hr', heq]
        rfl
      exact eqe ▸ he
    have hgate (j : ↥S ⊕ ↥B) (e : Arc (Fin n))
        (h : e.val = (f (tip j false),f (tip j true))) : e ∉ red := by
      obtain ⟨v,hv,he⟩ := Finset.mem_image.mp (hg j)
      have heq : v = e := Subtype.ext (he.trans h.symm)
      exact heq ▸ (Finset.mem_sdiff.mp hv).2
    have hp : 2^c ≤ 2*d := by
      have := Nat.mul_le_mul_right (2^(c+1)) hgp
      rw [one_mul] at this
      rw [pow_succ] at this
      rw [pow_succ] at hsize
      omega
    obtain ⟨fix,data,query,hfix,hdata,hq,hact⟩ := storage fa code
      (by simpa using hB) hp hd f red hj (fun i => hgate (.inl (fa i)) _ rfl)
      (fun j => hgate (.inr j) _ rfl)
    refine ⟨fix,data,query,layer f,hfix,hdata,?_,?_⟩
    · simpa only [Nat.add_sub_cancel] using hq
    · intro x i
      have h := hact x i
      dsimp only at h
      rw [hs,ht,hU] at h
      unfold arc at h
      convert h using 3 <;> congr!

section

open scoped BigOperators
variable {V : Type} [Fintype V]

theorem sparseCount (M B : ℕ) (hB : 1 ≤ B) (hn : Fintype.card V ≤ B*M) :
    Fintype.card {s : Finset V // s.card ≤ M} ≤ (4*B)^M := by
  classical
  let F := Finset.univ.filter (fun s : Finset V => s.card ≤ M)
  let w := (B : ℝ)⁻¹
  have hb : 1 ≤ (B : ℝ) := by exact_mod_cast hB
  have hw : 0 < w := by dsimp [w]; positivity
  have hw1 : w ≤ 1 := inv_le_one_of_one_le₀ hb
  have hsum : (F.card : ℝ) * w^M ≤ (1+w)^Fintype.card V := by
    have hh := Finset.card_nsmul_le_sum F (fun s : Finset V => w^s.card) (w^M)
      (fun s hs => pow_le_pow_of_le_one hw.le hw1 (Finset.mem_filter.mp hs).2)
    rw [nsmul_eq_mul] at hh
    have hs : F ⊆ (Finset.univ : Finset V).powerset := fun _ _ => Finset.mem_powerset.mpr (Finset.subset_univ _)
    have hh' := Finset.sum_le_sum_of_subset_of_nonneg (f := fun s : Finset V => w^s.card)
      hs (by intros; positivity)
    have h := Finset.prod_one_add (f := fun _ : V => w) Finset.univ
    simpa using (hh.trans hh').trans_eq (by simpa using h.symm)
  have hpow : (1+w)^Fintype.card V ≤ (4 : ℝ)^M := by
    calc
      _ ≤ (Real.exp w)^Fintype.card V := by
        apply pow_le_pow_left₀ (by positivity)
        linarith [Real.add_one_le_exp w]
      _ = Real.exp (Fintype.card V * w) := (Real.exp_nat_mul w _).symm
      _ ≤ Real.exp M := by
        apply Real.exp_le_exp.mpr
        dsimp [w]
        rw [← div_eq_mul_inv, div_le_iff₀ (by positivity : (0:ℝ) < B)]
        exact_mod_cast (hn.trans_eq (Nat.mul_comm ..))
      _ = (Real.exp 1)^M := by rw [← Real.exp_nat_mul]; simp
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_three]) _
  have hh := mul_le_mul_of_nonneg_right (hsum.trans hpow) (pow_nonneg (zero_le_one.trans hb) M)
  rw [Fintype.card_subtype]
  change F.card ≤ _
  exact_mod_cast (show (F.card : ℝ) ≤ (4*(B:ℝ))^M by
    simpa [w,mul_pow,mul_assoc,ne_of_gt (lt_of_lt_of_le zero_lt_one hb)] using hh)

end

section

open scoped Classical

variable {E : Type} [Fintype E] [DecidableEq E] {d : ℕ}

def up (leaf : Fin d → Option E) (l r : Fin d → Fin d) (v a : Fin d) :=
  leaf a = none ∧ (l a = v ∨ r a = v)

noncomputable def support (leaf : Fin d → Option E) (l r : Fin d → Fin d) (a : Fin d) : Finset E := by
  classical
  exact Finset.univ.filter (fun e => ∃ j, leaf j = some e ∧ Relation.ReflTransGen (up leaf l r) j a)

theorem memSupport {leaf : Fin d → Option E} {l r : Fin d → Fin d} {a e} :
    e ∈ support leaf l r a ↔ ∃ j, leaf j = some e ∧ Relation.ReflTransGen (up leaf l r) j a := by
  classical
  simp [support]

theorem leafSup {leaf : Fin d → Option E} {l r : Fin d → Fin d} {a e} (ha : leaf a = some e) :
    support leaf l r a = {e} := by
  ext w
  rw [memSupport, Finset.mem_singleton]
  constructor
  · rintro ⟨j,hj,h⟩
    cases h with
    | refl => simpa [ha] using hj.symm
    | tail _ h => simp [up,ha] at h
  · rintro rfl
    exact ⟨a,ha,.refl⟩

theorem nodeSup {leaf : Fin d → Option E} {l r : Fin d → Fin d} {a} (ha : leaf a = none) :
    support leaf l r a = support leaf l r (l a) ∪ support leaf l r (r a) := by
  ext w
  simp only [memSupport,Finset.mem_union]
  constructor
  · rintro ⟨j,hj,h⟩
    cases h with
    | refl => simp [ha] at hj
    | tail h h' =>
      rcases h'.2 with h''|h''
      · exact Or.inl ⟨_,hj,h'' ▸ h⟩
      · exact Or.inr ⟨_,hj,h'' ▸ h⟩
  · rintro (⟨j,hj,h⟩|⟨j,hj,h⟩)
    · exact ⟨j,hj,h.tail ⟨ha,Or.inl rfl⟩⟩
    · exact ⟨j,hj,h.tail ⟨ha,Or.inr rfl⟩⟩

theorem treeFacts (root : Fin d) (leaf : Fin d → Option E) (l r : Fin d → Fin d)
    (hlt : ∀ a, leaf a = none → l a < a ∧ r a < a ∧ l a ≠ r a)
    (hcnt : ∀ a, (Finset.univ.filter (fun v => up leaf l r a v)).card =
        (if a = root then 0 else 1))
    (hall : ∀ e, ∃! a, leaf a = some e) :
    support leaf l r root = Finset.univ ∧
    ∀ v a b, up leaf l r v a → up leaf l r v b → a = b := by
  classical
  have upLt {v a} (h : up leaf l r v a) : v < a := by
    rcases h with ⟨ha,h|h⟩ <;> subst v
    · exact (hlt a ha).1
    · exact (hlt a ha).2.1
  have parent (a : Fin d) (ha : a ≠ root) : ∃ v, up leaf l r a v := by
    obtain ⟨v,h⟩ := Finset.card_pos.mp (show 0 < (Finset.univ.filter
      (fun v => up leaf l r a v)).card by simp [hcnt,ha])
    exact ⟨v,(Finset.mem_filter.mp h).2⟩
  let rec top (a : Fin d) : Relation.ReflTransGen (up leaf l r) a root := by
    by_cases he : a = root
    · subst a; exact .refl
    · obtain ⟨v,hv⟩ := parent a he
      have hltv := upLt hv
      exact .head hv (top v)
  termination_by d-a.val
  decreasing_by omega
  refine ⟨Finset.eq_univ_of_forall (fun e => ?_),?_⟩
  · obtain ⟨a,ha,_⟩ := hall e
    exact memSupport.mpr ⟨a,ha,top a⟩
  · intro v a b ha hb
    apply (Finset.card_le_one (s := Finset.univ.filter (up leaf l r v))).mp ?_
        a (Finset.mem_filter.mpr ⟨Finset.mem_univ a,ha⟩) b (Finset.mem_filter.mpr ⟨Finset.mem_univ b,hb⟩)
    rw [hcnt]
    split <;> decide

theorem balanced (root : Fin d) (leaf : Fin d → Option E) (l r : Fin d → Fin d)
    (hlt : ∀ a, leaf a = none → l a < a ∧ r a < a ∧ l a ≠ r a)
    (ht : support leaf l r root = Finset.univ) (hsize : 3 ≤ Fintype.card E) :
    ∃ a, Fintype.card E ≤ 3*(support leaf l r a).card ∧
         Fintype.card E ≤ 3*((support leaf l r a)ᶜ).card := by
  let S := support leaf l r
  let n := Fintype.card E
  let rec descend (a : Fin d) (ha : n ≤ 3*(S a).card) : ∃ b, n ≤ 3*(S b).card ∧ 3*(S b).card ≤ 2*n := by
    by_cases hh : 3*(S a).card ≤ 2*n
    · exact ⟨a,ha,hh⟩
    · cases he : leaf a with
      | some e =>
        have hc : (S a).card = 1 := by simp [S,leafSup he]
        dsimp [n] at hh
        omega
      | none =>
        have hchild := hlt a he
        have hu : (S a).card ≤ (S (l a)).card + (S (r a)).card := by
          change (support leaf l r a).card ≤ _
          rw [nodeSup he]
          exact Finset.card_union_le .. 
        by_cases hL : n ≤ 3*(S (l a)).card
        · exact descend (l a) hL
        · exact descend (r a) (by omega)
  termination_by a.val
  decreasing_by all_goals first | exact hchild.1 | exact hchild.2.1
  obtain ⟨b,h1,h2⟩ := descend root (by simp [S,ht,n]; omega)
  refine ⟨b,h1,?_⟩
  rw [Finset.card_compl]
  change n ≤ 3*(n-(S b).card)
  omega

theorem subtreeSame {leaf : Fin d → Option E} {l r : Fin d → Fin d}
    (hlt : ∀ a, leaf a = none → l a < a ∧ r a < a ∧ l a ≠ r a)
    {W : Type} (read : Fin d → Bool → W) (join : Fin d → W → W → W)
    (run : (E → Bool) → Fin d → W)
    (hs : ∀ x a e, leaf a = some e → run x a = read a (x e))
    (hn : ∀ x a, leaf a = none → run x a = join a (run x (l a)) (run x (r a)))
    (x y : E → Bool) (a : Fin d) (h : ∀ e ∈ support leaf l r a, x e = y e) :
    run x a = run y a := by
  cases he : leaf a with
  | some e =>
    rw [hs _ _ _ he,hs _ _ _ he,h e (memSupport.mpr ⟨a,he,.refl⟩)]
  | none =>
    rw [hn _ _ he, hn _ _ he]
    congr 1
    · exact subtreeSame hlt read join run hs hn x y (l a) (fun e hm =>
        h e (by rw [nodeSup he]; exact Finset.mem_union_left _ hm))
    · exact subtreeSame hlt read join run hs hn x y (r a) (fun e hm =>
        h e (by rw [nodeSup he]; exact Finset.mem_union_right _ hm))
termination_by a.val
decreasing_by all_goals first | exact (hlt _ he).1 | exact (hlt _ he).2.1

theorem cutSame {leaf : Fin d → Option E} {l r : Fin d → Fin d}
    (hlt : ∀ a, leaf a = none → l a < a ∧ r a < a ∧ l a ≠ r a)
    (uniqueParent : ∀ v a b, up leaf l r v a → up leaf l r v b → a = b)
    (uniqueLeaf : ∀ e, ∃! a, leaf a = some e) {W : Type}
    (read : Fin d → Bool → W) (join : Fin d → W → W → W) (run : (E → Bool) → Fin d → W)
    (hs : ∀ x a e, leaf a = some e → run x a = read a (x e))
    (hn : ∀ x a, leaf a = none → run x a = join a (run x (l a)) (run x (r a)))
    (x y : E → Bool) (a : Fin d) (h : ∀ e ∉ support leaf l r a, x e = y e) (ha : run x a = run y a)
    (root : Fin d) (hroot : ¬ Relation.TransGen (up leaf l r) root a) : run x root = run y root := by
  by_cases heq : root = a
  · simpa only [heq] using ha
  cases he : leaf root with
  | some e =>
    rw [hs _ _ _ he,hs _ _ _ he]
    apply congrArg
    apply h
    intro hm
    obtain ⟨j,hj,hpath⟩ := memSupport.mp hm
    have hj' := (uniqueLeaf e).unique hj he
    subst j
    rcases hpath.cases_head with he'|⟨v,hv,hv'⟩
    · exact heq he'
    · exact hroot (Relation.TransGen.head'_iff.mpr ⟨v,hv,hv'⟩)
  | none =>
    have outside {j} (hj : up leaf l r j root) : ¬ Relation.TransGen (up leaf l r) j a := by
      intro hp
      obtain ⟨v,hv,hp'⟩ := Relation.TransGen.head'_iff.mp hp
      have hv' := uniqueParent _ _ _ hv hj
      subst v
      rcases hp'.cases_head with h|⟨b,hb,hb'⟩
      · exact heq h
      · exact hroot (Relation.TransGen.head'_iff.mpr ⟨b,hb,hb'⟩)
    rw [hn _ _ he,hn _ _ he]
    congr 1
    · exact cutSame hlt uniqueParent uniqueLeaf read join run hs hn x y a h ha (l root)
        (outside ⟨he,Or.inl rfl⟩)
    · exact cutSame hlt uniqueParent uniqueLeaf read join run hs hn x y a h ha (r root)
        (outside ⟨he,Or.inr rfl⟩)
termination_by root.val
decreasing_by all_goals first | exact (hlt _ he).1 | exact (hlt _ he).2.1

end


section

open scoped Classical

abbrev Small (U : Type) (M : ℕ) := {s : Finset U // s.card ≤ M}

def clip {U : Type} (M : ℕ) (s : Finset U) : Option (Small U M) :=
  if h : s.card ≤ M then some ⟨s,h⟩ else none

def merge {U : Type} [DecidableEq U] {M : ℕ} : Option (Small U M) → Option (Small U M) → Option (Small U M)
  | some s, some t => clip M (s.val ∪ t.val)
  | _,_ => none

theorem mergeClip {U : Type} [DecidableEq U] (M : ℕ) (s t : Finset U) :
    clip M (s ∪ t) = merge (clip M s) (clip M t) := by
  by_cases hs : s.card ≤ M <;> by_cases ht : t.card ≤ M
  · simp [clip,hs,ht,merge]
  all_goals
    have hu : ¬ (s ∪ t).card ≤ M := by
      have := Finset.card_le_card (Finset.subset_union_left (s₁ := s) (s₂ := t))
      have := Finset.card_le_card (Finset.subset_union_right (s₁ := s) (s₂ := t))
      omega
    simp [clip,hu,hs,ht,merge]

theorem bitSize (n M K : ℕ) (hM : 1 ≤ M) 
    (hK : K ≤ n) (hp : K ≤ 6*(2*M+3+1)^2) :
    let B := K*K/M+1
    let z := (min n M)^2/M
    1+M*(3+B.log2) ≤ 32*(M*(1+z.log2)) := by
  let B := K*K/M+1
  let z := (min n M)^2/M
  change 1+M*(3+B.log2) ≤ 32*(M*(1+z.log2))
  have hB : B ≠ 0 := Nat.succ_ne_zero _
  have hlog : B.log2 ≤ 20+4*z.log2 := by
    apply Nat.le_of_lt_succ
    apply (Nat.log2_lt hB).2
    by_cases h : M ≤ n
    · have he : z = M := by simp [z,min_eq_right h,pow_two,Nat.ne_of_gt hM]
      rw [he]
      have h0 : K ≤ 216*M^2 := by
        have hh : 2*M+3+1 ≤ 6*M := by omega
        have := Nat.pow_le_pow_left hh 2
        nlinarith
      have h1 := Nat.mul_le_mul h0 h0
      have hmul : B ≤ 65536*M^4 := by
        have hh := Nat.div_le_self (K*K) M
        dsimp [B]
        have hM4 : 1 ≤ M^4 := Nat.one_le_pow _ _ hM
        nlinarith
      have h3 := Nat.pow_lt_pow_left (Nat.lt_log2_self (n := M)) (by decide : 4 ≠ 0)
      calc
        B ≤ 65536*M^4 := hmul
        _ < 2^16*(2^(M.log2+1))^4 := Nat.mul_lt_mul_of_pos_left h3 (by decide)
        _ = 2^(16+(M.log2+1)*4) := by rw [← pow_mul,← pow_add]
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
    · have he : z = n*n/M := by simp [z,min_eq_left (by omega : n ≤ M),pow_two]
      have hBz : B ≤ z+1 := by rw [he]; exact Nat.add_le_add_right (Nat.div_le_div_right (Nat.mul_le_mul hK hK)) 1
      have hz := Nat.lt_log2_self (n := z)
      have hh : B ≤ 2^(z.log2+1) := by omega
      exact hh.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  have hm := Nat.mul_le_mul_left M hlog
  nlinarith

open scoped Classical

theorem stream {E U : Type} [Fintype E] [DecidableEq E] [Fintype U] [DecidableEq U]
    {d seeds M bits : ℕ} (leaf : Fin d → Option E) (l r : Fin d → Fin d)
    (root : Fin d) (hroot : support leaf l r root = Finset.univ)
    (hcap : Fintype.card (Option (Small U M)) ≤ 2^bits)
    (φ : Fin seeds → E → U) (eval : Fin seeds → Finset U → Bool) :
    ∃ (read : Fin seeds → Fin d → Bool → Fin (2^bits))
      (join : Fin seeds → Fin d → Fin (2^bits) → Fin (2^bits) → Fin (2^bits))
      (answer : Fin seeds → Fin (2^bits) → Bool)
      (run : Fin seeds → (E → Bool) → Fin d → Fin (2^bits)),
      (∀ z x a e, leaf a = some e → run z x a = read z a (x e)) ∧
      (∀ z x a, leaf a = none → run z x a = join z a (run z x (l a)) (run z x (r a))) ∧
      ∀ z x, let X := Finset.univ.filter (fun e => x e = false)
             X.card ≤ M → answer z (run z x root) = eval z (X.image (φ z)) := by
  classical
  obtain ⟨enc⟩ := (Function.Embedding.nonempty_iff_card_le (α := Option (Small U M))
    (β := Fin (2^bits))).2 (by simpa using hcap)
  let dec := Function.invFun enc
  have hid (v) : dec (enc v) = v := Function.leftInverse_invFun enc.injective v
  let X (x : E → Bool) := Finset.univ.filter (fun e => x e = false)
  let sub (z : Fin seeds) (x : E → Bool) (a : Fin d) := ((support leaf l r a ∩ X x).image (φ z))
  refine ⟨fun z a b => enc (clip M (if b then ∅ else (leaf a).toFinset.image (φ z))),
    fun _ _ w v => enc (merge (dec w) (dec v)),
    fun z w => (dec w).elim false (fun s => eval z s.val),
    fun z x a => enc (clip M (sub z x a)),?_,?_,?_⟩
  · intro z x a e he
    cases h : x e <;> simp [sub,leafSup (l := l) (r := r) he,he,X,h]
  · intro z x a he
    simp only [hid]
    apply congrArg enc
    simp [sub,nodeSup (l := l) (r := r) he,Finset.union_inter_distrib_right,Finset.image_union,mergeClip]
  · intro z x
    dsimp only
    intro hx
    have hs : sub z x root = (X x).image (φ z) := by simp [sub,hroot]
    have hle : ((X x).image (φ z)).card ≤ M := Finset.card_image_le.trans hx
    simp [hs,hid,clip,hle,X]

theorem cap {K M : ℕ} (hM : 0 < M) :
    Fintype.card (Option (Small (Fin K × Fin K) M)) ≤ 2^(1+M*(3+(K*K/M+1).log2)) := by
  let B := K*K/M+1
  have hN : Fintype.card (Fin K × Fin K) ≤ B*M := by
    simp only [Fintype.card_prod,Fintype.card_fin]
    dsimp [B]
    have h := Nat.mod_add_div (K*K) M
    have hm := Nat.mod_lt (K*K) hM
    rw [Nat.add_mul,one_mul,Nat.mul_comm (K*K/M)] 
    omega
  have hc := sparseCount (V := Fin K × Fin K) M B (Nat.succ_le_succ (Nat.zero_le _)) hN
  have hp : 4*B ≤ 2^(3+B.log2) := by
    calc
      _ ≤ 4*2^(B.log2+1) := Nat.mul_le_mul_left 4 (Nat.lt_log2_self.le)
      _ = 2^(3+B.log2) := by rw [show 3+B.log2 = 2+(B.log2+1) by omega, pow_add 2 2]; rfl
  have hpow := Nat.pow_le_pow_left hp M
  rw [← pow_mul, Nat.mul_comm (3+B.log2)] at hpow
  have h1 : 1 ≤ 2^(M*(3+B.log2)) := Nat.one_le_pow _ _ (by decide) 
  rw [Fintype.card_option, pow_add, pow_one]
  change Fintype.card {s : Finset (Fin K × Fin K) // s.card ≤ M}+1 ≤ 2*2^(M*(3+B.log2))
  omega

end

section

theorem tangent (q t : ℕ) : 2^q*(t+2) ≤ 2*2^t + 2^q*q := by
  by_cases h : q ≤ t
  · obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add]
    have h0 := Nat.lt_two_pow_self (n := a)
    have h1 := Nat.mul_le_mul_left (2^q) (show a+2 ≤ 2*2^a by omega)
    nlinarith
  · by_cases h' : t+1 = q
    · subst q
      rw [pow_succ]
      ring_nf
      omega
    · have := Nat.mul_le_mul_left (2^q) (show t+2 ≤ q by omega)
      omega

theorem average {A : Type} [Fintype A] (f : A → ℕ) (q : ℕ)
    (h : q*Fintype.card A ≤ ∑ a, f a) :
    2^q*Fintype.card A ≤ ∑ a, 2^(f a) := by
  have hh := Finset.sum_le_sum (s := (Finset.univ : Finset A)) (fun a _ => tangent q (f a))
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul] at hh
  have hh' := Nat.mul_le_mul_left (2^q) h
  nlinarith

theorem rac {I : Type} [Fintype I] {seeds bits : ℕ} (hz : 0 < seeds)
    (enc : Fin seeds → (I → Bool) → Fin (2^bits))
    (guess : Fin seeds → Fin (2^bits) → I → Bool)
    (h : ∀ x i, 2*seeds ≤ 3*(Finset.univ.filter
      (fun z => guess z (enc z x) i = x i)).card) : Fintype.card I ≤ 15*bits+15 := by
  classical
  let k := Fintype.card I
  let score (x y : I → Bool) := (Finset.univ.filter (fun i => x i = y i)).card
  have mass (y : I → Bool) : (∑ x : I → Bool, 2^(score x y)) = 3^k := by
    let w (i : I) (b : Bool) : ℕ := if b = y i then 2 else 1
    have hprod (x : I → Bool) : (∏ i, w i (x i)) = 2^(score x y) := by
      simp [w,score,Finset.prod_ite]
    have hsum (i : I) : (∑ b, w i b) = 3 := by cases he : y i <;> simp [w,he]
    simpa only [hprod,hsum,Finset.prod_const,Finset.card_univ] using (Fintype.prod_sum w).symm
  let sc (x : I → Bool) (z : Fin seeds) := score (guess z (enc z x)) x
  have lower (x : I → Bool) : 2^(2*k/3)*seeds ≤ ∑ z, 2^(sc x z) := by
    suffices hmean : (2*k/3)*Fintype.card (Fin seeds) ≤ ∑ z, sc x z by
      simpa only [Fintype.card_fin] using average (sc x) (2*k/3) hmean
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h x i)
    simp only [Finset.card_filter,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum] at hh
    rw [Finset.sum_comm] at hh
    have hs : 2*seeds*k ≤ 3*∑ z, sc x z := by
      simpa only [sc,score,Finset.card_filter,k,Nat.mul_comm (2*seeds),Nat.cast_id] using hh
    have hq := Nat.div_mul_le_self (2*k) 3
    have hq' := Nat.mul_le_mul_right seeds hq
    simp only [Fintype.card_fin]
    nlinarith
  have upper (z : Fin seeds) : (∑ x, 2^(sc x z)) ≤ 2^bits*3^k := by
    have hh (x : I → Bool) : 2^(sc x z) ≤ ∑ w : Fin (2^bits), 2^(score (guess z w) x) :=
      Finset.single_le_sum (f := fun w => 2^(score (guess z w) x)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (enc z x))
    have hu := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hh x)
    rw [Finset.sum_comm] at hu
    have hsym (y x : I → Bool) : score y x = score x y := by simp only [score,eq_comm]
    have hsum (y : I → Bool) : (∑ x, 2^(score y x)) = 3^k := by
      simpa only [hsym y] using mass y
    simpa [hsum] using hu
  have hl := Finset.sum_le_sum (s := Finset.univ) (fun x _ => lower x)
  rw [Finset.sum_comm] at hl
  have hu := Finset.sum_le_sum (s := Finset.univ) (fun z _ => upper z)
  have hh := hl.trans hu
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    nsmul_eq_mul] at hh
  have hcancel : 2^k*2^(2*k/3) ≤ 2^bits*3^k := by
    apply Nat.le_of_mul_le_mul_right (c := seeds) _ hz
    simpa [k,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hh
  have hpow := Nat.pow_le_pow_left hcancel 15
  have h3 : 3^15 ≤ 2^24 := by decide
  have h3k := Nat.pow_le_pow_left h3 k
  have htop : 2^((k+2*k/3)*15) ≤ 2^(bits*15+24*k) := by
    rw [← pow_add, mul_pow,← pow_mul,← pow_mul, ← pow_mul, Nat.mul_comm k 15,pow_mul 3] at hpow
    rw [← pow_mul 2] at h3k
    rw [pow_add]
    exact hpow.trans (Nat.mul_le_mul_left _ h3k)
  have hex := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp htop
  change k ≤ _
  omega

end

section

theorem params (n M : ℕ) (hl : 6144000 ≤ min n M) (hu : M ≤ n*(n-1)) :
    ∃ d g b : ℕ, 1000 ≤ d ∧ 1 ≤ g ∧ 1 ≤ b ∧ g*2^b ≤ 2*d ∧ 3072*d+3 ≤ n ∧
      54*d+d*g ≤ M ∧ M*(1+Nat.log2 ((min n M)^2/M)) ≤ 8100000000*(d*g*b) := by
  let D := min n M
  let d := D/6144
  let g := min d (M/(2*d))
  let b := (d/g).log2+1
  have hD : 6144000 ≤ D := hl
  have hdn : D ≤ n := min_le_left .. 
  have hdm : D ≤ M := min_le_right .. 
  have hd : 1000 ≤ d := by dsimp [d]; omega
  have hD1 : 6144*d ≤ D := by dsimp [d]; omega
  have hD2 : D ≤ 12288*d := by dsimp [d]; omega
  have hg : 1 ≤ g := by
    apply le_min (by omega)
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 2*d)).2
    omega
  have hgd : g ≤ d := min_le_left .. 
  have hgM : g ≤ M/(2*d) := min_le_right .. 
  have hdg := (Nat.le_div_iff_mul_le (by omega : 0 < 2*d)).1 hgM
  have hb : 1 ≤ b := by dsimp [b]; omega
  have hq : 1 ≤ d/g := (Nat.le_div_iff_mul_le (by omega)).2 (by simpa using hgd)
  have hpg : g * 2^b ≤ 2*d := by
    have hlog := (Nat.le_log2 (by omega : d/g ≠ 0)).1 (le_refl (d/g).log2)
    have h1 := Nat.mul_le_mul_left g hlog
    have h2 := Nat.div_mul_le_self d g
    dsimp [b]
    rw [pow_succ]
    nlinarith
  refine ⟨d,g,b,hd,hg,hb,hpg,by omega,by nlinarith,?_⟩
  have hm2 : M ≤ D*D := by
    dsimp [D]
    rcases le_total n M with h|h
    · rw [min_eq_left h]
      exact hu.trans (Nat.mul_le_mul_left n (Nat.sub_le ..))
    · rw [min_eq_right h]
      exact Nat.le_mul_self M
  have hbig : M ≤ 268435456*(d*g) := by
    by_cases he : g = d
    · rw [he]
      have hh := Nat.mul_le_mul hD2 hD2
      nlinarith
    · have he' : g = M/(2*d) := by dsimp [g] at he ⊢; omega
      have hh := Nat.mod_add_div M (2*d)
      have hr := Nat.mod_lt M (by omega : 0 < 2*d)
      rw [← he'] at hh
      have hg' := Nat.mul_le_mul_left d hg
      nlinarith
  let z := D^2/M
  have hbound : z < 2^(28+b) := by
    have hDb := Nat.mul_le_mul hD2 hD2
    have hp : d/g < 2^b := Nat.lt_log2_self
    have hdiv := Nat.mod_add_div d g
    have hmod := Nat.mod_lt d (by omega : 0 < g)
    have hm := Nat.mul_le_mul_left g (Nat.succ_le_of_lt hp)
    have hd' : d < g*2^b := by nlinarith
    have h1 := Nat.mul_lt_mul_of_pos_left hd' (by omega : 0 < d)
    have h2 := Nat.mul_le_mul_right (2^b) (show d*g ≤ M by nlinarith)
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < M)).2
    rw [pow_add]
    norm_num
    nlinarith
  have hz : z.log2 ≤ 28+b := by
    by_cases h : z = 0
    · simp [h]
    · exact ((Nat.log2_lt h).2 hbound).le
  have hcoef : 1+z.log2 ≤ 30*b := by omega
  have hh := Nat.mul_le_mul hbig hcoef
  change M*(1+z.log2) ≤ _
  nlinarith

theorem recover {E I : Type} [Fintype E] [DecidableEq E] [Fintype I]
    {d bits seeds : ℕ} (root a : Fin d) (leaf : Fin d → Option E) (l r : Fin d → Fin d)
    (hlt : ∀ a, leaf a = none → l a < a ∧ r a < a ∧ l a ≠ r a)
    (uniqueParent : ∀ v a b, up leaf l r v a → up leaf l r v b → a = b)
    (uniqueLeaf : ∀ e, ∃! a, leaf a = some e)
    (hroot : ¬ Relation.TransGen (up leaf l r) root a)
    (read : Fin seeds → Fin d → Bool → Fin (2^bits))
    (join : Fin seeds → Fin d → Fin (2^bits) → Fin (2^bits) → Fin (2^bits))
    (ans : Fin seeds → Fin (2^bits) → Bool) (run : Fin seeds → (E → Bool) → Fin d → Fin (2^bits))
    (hs : ∀ z x a e, leaf a = some e → run z x a = read z a (x e))
    (hn : ∀ z x a, leaf a = none → run z x a = join z a (run z x (l a)) (run z x (r a)))
    (fixed : Finset E) (data : (I → Bool) → Finset E) (ask : I → Finset E)
    (hdata : ∀ x, data x ⊆ support leaf l r a)
    (hask : ∀ i, Disjoint (support leaf l r a) (ask i))
    (hz : 0 < seeds)
    (good : ∀ x i, 2*seeds ≤ 3*(Finset.univ.filter (fun z =>
      (!ans z (run z (fun e => decide (e ∉ fixed ∪ data x ∪ ask i)) root)) = x i)).card) :
    Fintype.card I ≤ 15*bits+15 := by
  classical
  let base (x : I → Bool) (e : E) := decide (e ∉ fixed ∪ data x)
  let full (x : I → Bool) (i : I) (e : E) := decide (e ∉ fixed ∪ data x ∪ ask i)
  let enc z (x : I → Bool) := run z (base x) a
  let rep z := Function.invFun (enc z)
  let guess z w i := !ans z (run z (full (rep z w) i) root)
  have localEq z x i : run z (full x i) a = enc z x := by
    apply subtreeSame hlt (read z) (join z) (run z) (hs z) (hn z)
    intro e he
    have he' : e ∉ ask i := Finset.disjoint_left.mp (hask i) he
    simp [full,base,he']
  apply rac hz enc guess
  intro x i
  apply (good x i).trans
  apply Nat.mul_le_mul_left
  apply Finset.card_le_card
  intro z hh
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  have hr : run z (full (rep z (enc z x)) i) root = run z (full x i) root := by
    apply cutSame hlt uniqueParent uniqueLeaf (read z) (join z) (run z) (hs z) (hn z)
      _ _ a _ _ root hroot
    · intro e he
      have he' (y) : e ∉ data y := fun h => he (hdata y h)
      simp [full,he']
    · rw [localEq,localEq]
      exact Function.apply_invFun_apply
  change (!ans z (run z (full (rep z (enc z x)) i) root)) = _
  rw [hr]
  exact (Finset.mem_filter.mp hh).2

abbrev Edge (n : ℕ) := {p : Fin n × Fin n // p.1 ≠ p.2}

def Fits {n d : ℕ} (M : ℕ) (s t u : Fin n) (root : Fin d) (leaf : Fin d → Option (Edge n)) (l r : Fin d → Fin d) (bits : Nat) (upper : Bool) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let V := Fin n
  let E := Edge n
  let W := Fin (2^bits)
  ∃ (seeds : Nat) (read : Fin seeds → Fin d → Bool → W)
    (join : Fin seeds → Fin d → W → W → W) (answer : Fin seeds → W → Bool)
    (run : Fin seeds → (E → Bool) → Fin d → W), 0 < seeds ∧
    (upper = true → seeds ≤ 2*(n+1)) ∧
    (∀ z x a e, leaf a = some e → run z x a = read z a (x e)) ∧
    (∀ z x a, leaf a = none → run z x a = join z a (run z x (l a)) (run z x (r a))) ∧
    ∀ x, ((Finset.univ : Finset E).filter (fun e => x e = false)).card ≤ M →
      let arc := fun a c : V => ∃ e : E, e.val = (a,c) ∧ x e = false
      let yes := (¬ Relation.ReflTransGen arc s t) ∨ (¬ Relation.ReflTransGen arc s u)
      (upper = false → ∃ layer : V → Fin 8, ∀ a c, arc a c → layer a < layer c) →
        (upper = true → ∀ z, answer z (run z x root) = true → yes) ∧
        2*seeds ≤ 3*((Finset.univ : Finset (Fin seeds)).filter
          (fun z => answer z (run z x root) = decide yes)).card

abbrev Reach {n : ℕ} (G : Finset (Fin n × Fin n)) :=
  Relation.ReflTransGen (fun a b : Fin n => (a,b) ∈ G)

theorem upperBound (folding : FoldStatement) (n M : ℕ) (hM : 1 ≤ M)
    (s t u : Fin n) {d : ℕ} (root : Fin d) (leaf : Fin d → Option (Edge n)) (l r : Fin d → Fin d)
    (hroot : support leaf l r root = Finset.univ) :
    ∃ bits, bits ≤ 32*(M*(1+Nat.log2 ((min n M)^2/M))) ∧ Fits M s t u root leaf l r bits true := by
  classical
  let K := min n (6*(2*M+3+1)^2)
  let bits := 1+M*(3+(K*K/M+1).log2)
  obtain ⟨seeds,h,hpos,hseed,_,_,hg⟩ := folding n M 3
  let φ (z : Fin seeds) (e : Edge n) : Fin K × Fin K := (h z e.val.1,h z e.val.2)
  let eval (z : Fin seeds) (G : Finset (Fin K × Fin K)) := decide
    (¬ Reach G (h z s) (h z t) ∨ ¬ Reach G (h z s) (h z u))
  obtain ⟨read,join,ans,run,hread,hjoin,hval⟩ := stream leaf l r root hroot (cap (K := K) hM) φ eval
  refine ⟨bits,bitSize n M K hM (min_le_left ..) (min_le_right ..),seeds,read,join,ans,run,hpos,
    fun _ => hseed,hread,hjoin,?_⟩
  intro x hx
  dsimp only
  intro _
  let X := Finset.univ.filter (fun e : Edge n => x e = false)
  let G := X.image Subtype.val
  let Gf (z : Fin seeds) := G.image (fun e => (h z e.1,h z e.2))
  have hx' : X.card ≤ M := by convert hx using 2; congr!
  have hgM : G.card ≤ M := Finset.card_image_le.trans hx'
  have ha (z : Fin seeds) : ans z (run z x root) = eval z (Gf z) := by
    have hw := hval z x hx'
    simpa [Gf,G,X,Finset.image_image,φ,Function.comp_def] using hw
  have he (a b : Fin n) : (a,b) ∈ G ↔ ∃ e : Edge n, e.val = (a,b) ∧ x e = false := by
    simp [G,X,and_comm]
  have hy (a b : Fin n) : Reach G a b ↔ Relation.ReflTransGen
      (fun a b : Fin n => ∃ e : Edge n, e.val = (a,b) ∧ x e = false) a b := by
    apply Iff.intro <;> apply Relation.ReflTransGen.mono <;> intro v w
    · exact (he v w).mp
    · exact (he v w).mpr
  have forward (z : Fin seeds) (a b : Fin n) (hr : Reach G a b) : Reach (Gf z) (h z a) (h z b) := by
    exact Relation.ReflTransGen.lift (r := fun v w => (v,w) ∈ G)
      (p := fun v w => (v,w) ∈ Gf z) (h z) (fun _ _ hh => Finset.mem_image_of_mem _ hh) a b hr
  let pins : Fin 3 → Fin n := ![s,t,u]
  have good := hg G pins hgM
  constructor
  · intro _ z hz
    rw [ha] at hz
    change decide _ = true at hz
    have hh := of_decide_eq_true hz
    exact hh.elim (fun hn => Or.inl (fun hh => hn (forward z _ _ ((hy _ _).mpr hh))))
      (fun hn => Or.inr (fun hh => hn (forward z _ _ ((hy _ _).mpr hh))))
  · apply good.trans
    apply Nat.mul_le_mul_left
    apply Finset.card_le_card
    intro z hz
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hz ⊢
    rw [ha]
    have hpair (i j : Fin 3) : Reach (Gf z) (h z (pins i)) (h z (pins j)) ↔ Reach G (pins i) (pins j) := by
      convert hz G Finset.Subset.rfl i j using 3
    have hst : Reach (Gf z) (h z s) (h z t) ↔ _ := (hpair 0 1).trans (hy s t)
    have hsu : Reach (Gf z) (h z s) (h z u) ↔ _ := (hpair 0 2).trans (hy s u)
    unfold eval
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact or_congr (not_congr hst) (not_congr hsu)

open scoped Classical in
theorem lowerBound (gadget : GadgetStatement) (n M : ℕ) (hlarge : 6144000 ≤ min n M)
    (hu : M ≤ n*(n-1)) (s t u : Fin n) (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u)
    {d : ℕ} (root : Fin d) (leaf : Fin d → Option (Edge n)) (l r : Fin d → Fin d)
    (hlt : ∀ a, leaf a = none → l a < a ∧ r a < a ∧ l a ≠ r a)
    (hcount : ∀ a, (Finset.univ.filter (fun v => up leaf l r a v)).card = if a = root then 0 else 1)
    (uniqueLeaf : ∀ e, ∃! a, leaf a = some e)
    (htop : support leaf l r root = Finset.univ)
    (uniqueParent : ∀ v a b, up leaf l r v a → up leaf l r v b → a = b)
    (hE : 3 ≤ Fintype.card (Edge n)) (bits : ℕ) (hf : Fits M s t u root leaf l r bits false) :
    M*(1+Nat.log2 ((min n M)^2/M)) ≤ 243000000000*bits := by
  classical
  obtain ⟨k,g,b,hk,hg,hb,hsize,hn,hbudget,hprice⟩ := params n M hlarge hu
  obtain ⟨a,hred,hblue⟩ := balanced root leaf l r hlt htop hE
  let red := support leaf l r a
  have hred' : Fintype.card (Edge n) ≤ 3*red.card := hred
  have hblue' : Fintype.card (Edge n) ≤ 3*((Finset.univ : Finset (Edge n)) \ red).card := hblue
  have gad := gadget n k g b (by omega) hg hb hsize hn s t u hst hsu htu red
  obtain ⟨fixed,data,ask,layer,_,hdata,hask,hpath⟩ := gad (by convert hred' using 2)
    (by convert hblue' using 3; congr!)
  obtain ⟨seeds,read,join,ans,run,hpos,_,hs,hj,hgood⟩ := hf
  have hnone : ¬ Relation.TransGen (up leaf l r) root a := by
    intro h
    obtain ⟨v,hv,_⟩ := Relation.TransGen.head'_iff.mp h
    have hzero := Finset.card_eq_zero.mp ((hcount root).trans (by simp : (if root = root then 0 else 1) = 0))
    have hm : v ∈ Finset.univ.filter (up leaf l r root) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩
    rw [hzero] at hm
    exact Finset.notMem_empty _ hm
  have he := recover root a leaf l r hlt uniqueParent uniqueLeaf hnone read join ans run hs hj
    fixed data ask (fun x => (hdata x).1) (fun i => (hask i).1) hpos
  have hlen : k*g*b ≤ 15*bits+15 := by
    simp only [Fintype.card_prod,Fintype.card_fin] at he
    rw [Nat.mul_assoc]
    apply he
    intro x i
    let A := fixed ∪ data x ∪ ask i
    let y (e : Edge n) := decide (e ∉ A)
    have hy (e) : y e = false ↔ e ∈ A := by simp [y]
    have hset : Finset.univ.filter (fun e => y e = false) = A := by ext; simp [hy]
    obtain ⟨hbound,hlayer,hU,hT⟩ := hpath x i
    have hbudget' : A.card ≤ M := by convert hbound.trans hbudget using 2; congr!
    let rel (v w : Fin n) := ∃ e : Edge n, e.val = (v,w) ∧ y e = false
    have hrel : rel = fun v w => ∃ e ∈ fixed ∪ data x ∪ ask i, (e : Edge n).val = (v,w) := by
      funext v w
      simp [rel,hy,A,and_comm]
    have hyl (v w) (h : rel v w) : layer v < layer w := by
      apply hlayer v w
      rw [hrel] at h
      convert h using 3; congr!
    have hcap' : (Finset.univ.filter (fun e => y e = false)).card ≤ M := by rwa [hset]
    have hgy := hgood y (by convert hcap' using 2; congr!)
    dsimp only at hgy
    have ok := (hgy (fun _ => ⟨layer,hyl⟩)).2
    have hU' : Relation.ReflTransGen rel s u := by rw [hrel]; convert hU using 3; congr!
    have hT' : Relation.ReflTransGen rel s t ↔ x i = true := by rw [hrel]; convert hT using 3; congr!
    apply ok.trans
    apply Nat.mul_le_mul_left
    apply Finset.card_le_card
    intro z hz
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hz ⊢
    change ans z (run z y root) = @decide (¬ Relation.ReflTransGen rel s t ∨ ¬ Relation.ReflTransGen rel s u) (Classical.propDecidable _) at hz
    change (!ans z (run z y root)) = x i
    rw [hz]
    cases h : x i <;> simp [hT',hU',h]
  have hkg : k ≤ k*g := by simpa using Nat.mul_le_mul_left k hg
  have hkgb : k*g ≤ k*g*b := by simpa using Nat.mul_le_mul_left (k*g) hb
  have hbits : 0 < bits := by omega
  nlinarith


theorem finish (folding : FoldStatement) (gadget : GadgetStatement) :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∃ C N : Nat, 0 < C ∧ ∀ (n M : Nat), N ≤ min n M → M ≤ n*(n-1) →
  let V := Fin n
  let E := {p : V × V // p.1 ≠ p.2}
  let price := M*(1+Nat.log2 ((min n M)^2/M))
  ∀ s t u : V, s ≠ t → s ≠ u → t ≠ u →
    ∀ (d : Nat) (root : Fin d) (leaf : Fin d → Option E) (l r : Fin d → Fin d),
      (∀ a, leaf a = none → l a < a ∧ r a < a ∧ l a ≠ r a) →
      (∀ a, ((Finset.univ : Finset (Fin d)).filter (fun v =>
        leaf v = none ∧ (l v = a ∨ r v = a))).card = (if a = root then 0 else 1)) →
      (∀ e : E, ∃! a, leaf a = some e) →
      let fits := fun (bits : Nat) (upper : Bool) =>
        let W := Fin (2^bits)
        ∃ (seeds : Nat) (read : Fin seeds → Fin d → Bool → W)
          (join : Fin seeds → Fin d → W → W → W) (answer : Fin seeds → W → Bool)
          (run : Fin seeds → (E → Bool) → Fin d → W), 0 < seeds ∧
          (upper = true → seeds ≤ 2*(n+1)) ∧
          (∀ z x a e, leaf a = some e → run z x a = read z a (x e)) ∧
          (∀ z x a, leaf a = none → run z x a = join z a (run z x (l a)) (run z x (r a))) ∧
          ∀ x, ((Finset.univ : Finset E).filter (fun e => x e = false)).card ≤ M →
            let arc := fun a c : V => ∃ e : E, e.val = (a,c) ∧ x e = false
            let yes := (¬ Relation.ReflTransGen arc s t) ∨ (¬ Relation.ReflTransGen arc s u)
            (upper = false → ∃ layer : V → Fin 8, ∀ a c, arc a c → layer a < layer c) →
              (upper = true → ∀ z, answer z (run z x root) = true → yes) ∧
              2*seeds ≤ 3*((Finset.univ : Finset (Fin seeds)).filter
                (fun z => answer z (run z x root) = decide yes)).card
      (∀ bits, fits bits false → price ≤ C*bits) ∧ ∃ bits, bits ≤ C*price ∧ fits bits true := by
  classical
  dsimp only
  refine ⟨243000000000,6144000,by decide,?_⟩
  intro n M hlarge hu s t u hst hsu htu d root leaf l r hlt hcnt hleaf
  have hc (a : Fin d) : (Finset.univ.filter (fun v => up leaf l r a v)).card =
      if a = root then 0 else 1 := by
    convert hcnt a using 2; congr!
  obtain ⟨htop,hp⟩ := treeFacts root leaf l r hlt hc hleaf
  have hsize : 3 ≤ Fintype.card (Edge n) := by
    let a : Edge n := ⟨(s,t),hst⟩
    let b : Edge n := ⟨(s,u),hsu⟩
    let c : Edge n := ⟨(t,u),htu⟩
    have ha : a ≠ b := fun hh => htu (congrArg (fun e : Edge n => e.val.2) hh)
    have hb : a ≠ c := fun hh => hst (congrArg (fun e : Edge n => e.val.1) hh)
    have hc : b ≠ c := fun hh => hst (congrArg (fun e : Edge n => e.val.1) hh)
    simpa [ha,hb,hc] using Finset.card_le_univ ({a,b,c} : Finset (Edge n))
  constructor
  · exact lowerBound gadget n M hlarge hu s t u hst hsu htu root leaf l r hlt hc hleaf htop hp hsize
  · obtain ⟨bits,hb,hf⟩ := upperBound folding n M (by omega) s t u root leaf l r htop
    exact ⟨bits,hb.trans (Nat.mul_le_mul_right _ (by decide : 32 ≤ 243000000000)),hf⟩

end

end PEqualNP.Outside.L_lib_3227_aux

theorem PEqualNP.Outside.L_lib_3227 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∃ C N : Nat, 0 < C ∧ ∀ (n M : Nat), N ≤ min n M → M ≤ n*(n-1) →
  let V := Fin n
  let E := {p : V × V // p.1 ≠ p.2}
  let price := M*(1+Nat.log2 ((min n M)^2/M))
  ∀ s t u : V, s ≠ t → s ≠ u → t ≠ u →
    ∀ (d : Nat) (root : Fin d) (leaf : Fin d → Option E) (l r : Fin d → Fin d),
      (∀ a, leaf a = none → l a < a ∧ r a < a ∧ l a ≠ r a) →
      (∀ a, ((Finset.univ : Finset (Fin d)).filter (fun v =>
        leaf v = none ∧ (l v = a ∨ r v = a))).card = (if a = root then 0 else 1)) →
      (∀ e : E, ∃! a, leaf a = some e) →
      let fits := fun (bits : Nat) (upper : Bool) =>
        let W := Fin (2^bits)
        ∃ (seeds : Nat) (read : Fin seeds → Fin d → Bool → W)
          (join : Fin seeds → Fin d → W → W → W) (answer : Fin seeds → W → Bool)
          (run : Fin seeds → (E → Bool) → Fin d → W), 0 < seeds ∧
          (upper = true → seeds ≤ 2*(n+1)) ∧
          (∀ z x a e, leaf a = some e → run z x a = read z a (x e)) ∧
          (∀ z x a, leaf a = none → run z x a = join z a (run z x (l a)) (run z x (r a))) ∧
          ∀ x, ((Finset.univ : Finset E).filter (fun e => x e = false)).card ≤ M →
            let arc := fun a c : V => ∃ e : E, e.val = (a,c) ∧ x e = false
            let yes := (¬ Relation.ReflTransGen arc s t) ∨ (¬ Relation.ReflTransGen arc s u)
            (upper = false → ∃ layer : V → Fin 8, ∀ a c, arc a c → layer a < layer c) →
              (upper = true → ∀ z, answer z (run z x root) = true → yes) ∧
              2*seeds ≤ 3*((Finset.univ : Finset (Fin seeds)).filter
                (fun z => answer z (run z x root) = decide yes)).card
      (∀ bits, fits bits false → price ≤ C*bits) ∧ ∃ bits, bits ≤ C*price ∧ fits bits true := by
  exact L_lib_3227_aux.finish L_lib_3227_aux.shortSeeds L_lib_3227_aux.arcStorage
