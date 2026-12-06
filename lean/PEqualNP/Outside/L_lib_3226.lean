import PEqualNP.Defs
import Mathlib.NumberTheory.Bertrand

namespace PEqualNP.Outside.L_lib_3226_aux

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

end PEqualNP.Outside.L_lib_3226_aux

theorem PEqualNP.Outside.L_lib_3226 :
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
          reaches H (pins i) (pins j))).card := by
  classical
  let _ : ∀ P : Prop, Decidable P := Classical.propDecidable
  dsimp only
  intro n M q
  obtain ⟨s, h, hpos, hlen, hgood⟩ := L_lib_3226_aux.family n (2*M+q)
  refine ⟨s, h, hpos, hlen, fun z A B => Finset.image_union ..,
    fun z G a c hp => L_lib_3226_aux.forward (h z) hp, ?_⟩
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
  refine ⟨L_lib_3226_aux.backward (h z) S hz.2 ?_ ?_ ?_,
    L_lib_3226_aux.forward (h z)⟩
  · intro e he
    exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (hH he))),
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hH he)))⟩
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
