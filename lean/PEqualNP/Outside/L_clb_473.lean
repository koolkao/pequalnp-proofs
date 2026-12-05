import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_473

private theorem castMod {a b n : ℕ} (h : a % n = b % n) :
    (a : ZMod n) = (b : ZMod n) := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).2
  exact h

private theorem finCastInj {n : ℕ} {a b : Fin n}
    (h : (a.val : ZMod n) = (b.val : ZMod n)) : a = b := by
  have hm := (ZMod.natCast_eq_natCast_iff _ _ _).1 h
  change a.val % n = b.val % n at hm
  apply Fin.ext
  simpa only [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] using hm

private theorem smallCoprime {d n : ℕ} (hd : 0 < d)
    (hlt : d < n.minFac) : Nat.Coprime d n := by
  change d.gcd n = 1
  have hpos : 0 < d.gcd n := by
    first
    | exact Nat.gcd_pos_of_pos_left n hd
    | exact?
  have hle : d.gcd n ≤ d :=
    Nat.le_of_dvd hd (Nat.gcd_dvd_left d n)
  by_contra h
  have htwo : 2 ≤ d.gcd n := by omega
  have hmin : n.minFac ≤ d.gcd n :=
    Nat.minFac_le_of_dvd htwo (Nat.gcd_dvd_right d n)
  omega

private abbrev value {n : ℕ} (l : Fin n × Fin n) (x : ℕ) : ℕ :=
  (l.1.val + l.2.val * x) % n

private theorem orderedLines {n x y : ℕ} (hn : 2 ≤ n)
    (hxy : x < y) (hy : y < n.minFac)
    {a b : Fin n × Fin n}
    (hxv : value a x = value b x) (hyv : value a y = value b y) :
    a = b := by
  letI : NeZero n := ⟨by omega⟩
  have hd : 0 < y - x := by omega
  have hlt : y - x < n.minFac := by omega
  have hcop := smallCoprime hd hlt
  have hunit : IsUnit ((y - x : ℕ) : ZMod n) := by
    first
    | exact ⟨ZMod.unitOfCoprime (y - x) hcop, by simp⟩
    | exact (ZMod.isUnit_iff_coprime _ _).2 hcop
  obtain ⟨u, hu⟩ := hunit
  have h₁ := castMod (n := n) (a := a.1.val + a.2.val * x)
    (b := b.1.val + b.2.val * x) hxv
  have h₂ := castMod (n := n) (a := a.1.val + a.2.val * y)
    (b := b.1.val + b.2.val * y) hyv
  push_cast at h₁ h₂
  have hsum : x + (y - x) = y := by omega
  have hz := congrArg (fun t : ℕ => (t : ZMod n)) hsum
  change ((x + (y - x) : ℕ) : ZMod n) = (y : ZMod n) at hz
  rw [Nat.cast_add] at hz
  rw [← hz] at h₂
  have hmul : (a.2.val : ZMod n) * (u : ZMod n) =
      (b.2.val : ZMod n) * (u : ZMod n) := by
    rw [hu]
    linear_combination h₂ - h₁
  have hs : (a.2.val : ZMod n) = (b.2.val : ZMod n) := by
    have he := congrArg (fun z : ZMod n => z * (↑u⁻¹ : ZMod n)) hmul
    simpa [mul_assoc] using he
  have hi : (a.1.val : ZMod n) = (b.1.val : ZMod n) := by
    rw [hs] at h₁
    exact add_right_cancel h₁
  exact Prod.ext (finCastInj hi) (finCastInj hs)

private theorem linesEq {q n : ℕ} (hn : 2 ≤ n) (hq : q ≤ n.minFac)
    {x y : Fin q} (hne : x ≠ y) {a b : Fin n × Fin n}
    (hx : value a x.val = value b x.val)
    (hy : value a y.val = value b y.val) : a = b := by
  have hv : x.val ≠ y.val := fun he => hne (Fin.ext he)
  rcases lt_or_gt_of_ne hv with hlt | hgt
  · exact orderedLines hn hlt (lt_of_lt_of_le y.isLt hq) hx hy
  · exact orderedLines hn hgt (lt_of_lt_of_le x.isLt hq) hy hx

private theorem chooseStep (t : ℕ) :
    (t + 1).choose 2 = t.choose 2 + t := by
  simpa [Nat.add_comm] using (Nat.choose_succ_succ t 1)

private theorem oneFactor (c : ℕ) (hc : 1 ≤ c) (t : ℕ) :
    (c - t) * c ^ t ≤ c * (c - 1) ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    by_cases ht : t + 1 ≤ c
    · have hd : c - (t + 1) + 1 = c - t := by omega
      have he : c - 1 + 1 = c := by omega
      have hle : c - (t + 1) ≤ c - 1 := by omega
      have hm : (c - (t + 1)) * c ≤ (c - t) * (c - 1) := by
        have h₁ := congrArg (fun z : ℕ => (c - (t + 1)) * z) he
        have h₂ := congrArg (fun z : ℕ => z * (c - 1)) hd
        nlinarith only [h₁, h₂, hle]
      calc
        (c - (t + 1)) * c ^ (t + 1) =
            ((c - (t + 1)) * c) * c ^ t := by rw [pow_succ]; ring
        _ ≤ ((c - t) * (c - 1)) * c ^ t := Nat.mul_le_mul_right _ hm
        _ = ((c - t) * c ^ t) * (c - 1) := by ring
        _ ≤ c * (c - 1) ^ (t + 1) := by
          simpa only [pow_succ, Nat.mul_assoc] using
            (Nat.mul_le_mul_right (c - 1) ih)
    · have hz : c - (t + 1) = 0 := by omega
      simp only [Nat.succ_eq_add_one, hz, zero_mul, Nat.zero_le]

private theorem distinctBound (c : ℕ) (hc : 1 ≤ c) (t : ℕ) :
    c.descFactorial t * c ^ (t.choose 2) ≤
      (c - 1) ^ (t.choose 2) * c ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    calc
      c.descFactorial (t + 1) * c ^ ((t + 1).choose 2) =
          (c.descFactorial t * c ^ (t.choose 2)) * ((c - t) * c ^ t) := by
            rw [Nat.descFactorial_succ, chooseStep, pow_add]
            ring
      _ ≤ ((c - 1) ^ (t.choose 2) * c ^ t) * (c * (c - 1) ^ t) :=
        Nat.mul_le_mul ih (oneFactor c hc t)
      _ = (c - 1) ^ ((t + 1).choose 2) * c ^ (t + 1) := by
        rw [chooseStep, pow_add, pow_succ]
        ring

private theorem lineBound (c m s : ℕ) (hc : 1 ≤ c) (hs : s ≤ m) :
    (c.descFactorial s * c ^ (m - s)) * c ^ (s.choose 2) ≤
      (c - 1) ^ (s.choose 2) * c ^ m := by
  have he : s + (m - s) = m := by omega
  calc
    (c.descFactorial s * c ^ (m - s)) * c ^ (s.choose 2) =
        (c.descFactorial s * c ^ (s.choose 2)) * c ^ (m - s) := by ring
    _ ≤ ((c - 1) ^ (s.choose 2) * c ^ s) * c ^ (m - s) :=
      Nat.mul_le_mul_right _ (distinctBound c hc s)
    _ = (c - 1) ^ (s.choose 2) * c ^ m := by
      rw [Nat.mul_assoc, ← pow_add, he]

private theorem powerProduct {I : Type*} (T : Finset I) (a : ℕ)
    (e : I → ℕ) : (∏ i ∈ T, a ^ e i) = a ^ (∑ i ∈ T, e i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih => simp [hi, ih, pow_add]

-- Inserting x adds one pair for every old vertex on a line through x.
private theorem pairMass {L X : Type*} [Fintype L] [DecidableEq X]
    (A : L → Finset X) (S : Finset X)
    (hp : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      ∃! l : L, x ∈ A l ∧ y ∈ A l) :
    (∑ l : L, ((S.filter (fun x => x ∈ A l)).card).choose 2) =
      S.card.choose 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    have hold := ih (fun y hy z hz hne =>
      hp y (Finset.mem_insert_of_mem hy) z (Finset.mem_insert_of_mem hz) hne)
    have hone (y : X) (hy : y ∈ S) :
        (∑ l : L, if x ∈ A l ∧ y ∈ A l then 1 else 0) = (1 : ℕ) := by
      have hne : x ≠ y := by
        intro he
        exact hx (he.symm ▸ hy)
      obtain ⟨l, hl, hu⟩ := hp x (Finset.mem_insert_self x S)
        y (Finset.mem_insert_of_mem hy) hne
      rw [Finset.sum_eq_single l]
      · simp [hl]
      · intro j hj hjl
        exact if_neg (fun h => hjl (hu j h))
      · intro hl'
        exact (hl' (Finset.mem_univ l)).elim
    have hcross :
        (∑ l : L, ∑ y ∈ S, if x ∈ A l ∧ y ∈ A l then 1 else 0) =
          S.card := by
      rw [Finset.sum_comm]
      calc
        _ = ∑ _y ∈ S, (1 : ℕ) := Finset.sum_congr rfl hone
        _ = S.card := by simp
    have hstep (l : L) :
        (((insert x S).filter (fun y => y ∈ A l)).card).choose 2 =
          ((S.filter (fun y => y ∈ A l)).card).choose 2 +
          ∑ y ∈ S, (if x ∈ A l ∧ y ∈ A l then 1 else 0 : ℕ) := by
      by_cases hl : x ∈ A l
      · have hnot : x ∉ S.filter (fun y => y ∈ A l) := by simp [hx]
        have hcard : (S.filter (fun y => y ∈ A l)).card =
            ∑ y ∈ S, (if y ∈ A l then 1 else 0 : ℕ) := by
          rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        simp [Finset.filter_insert, hl, hnot, chooseStep, ← hcard]
      · simp [Finset.filter_insert, hl]
    simp_rw [hstep]
    rw [Finset.sum_add_distrib, hold, hcross]
    simp [hx, chooseStep]

-- For each line, record an embedding on its selected columns and an
-- unrestricted function on the remaining columns.
set_option maxHeartbeats 1600000 in
private theorem fixedCount {L X : Type*} [Fintype L] [Fintype X]
    [DecidableEq X] (c : ℕ) (hc : 1 ≤ c)
    (S : Finset X) (A : L → Finset X)
    (hu : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ a b : L,
      x ∈ A a → y ∈ A a → x ∈ A b → y ∈ A b → a = b)
    (G : Finset (L → X → Fin c))
    (hg : ∀ g ∈ G, ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      ∃ l : L, x ∈ A l ∧ y ∈ A l ∧ g l x ≠ g l y) :
    G.card * c ^ (S.card.choose 2) ≤
      (c - 1) ^ (S.card.choose 2) * (c ^ Fintype.card X) ^ Fintype.card L := by
  classical
  by_cases hG : G.Nonempty
  · obtain ⟨g₀, hg₀⟩ := hG
    let B (l : L) := S.filter (fun x => x ∈ A l)
    let C (l : L) := (Finset.univ : Finset X) \ B l
    let e (l : L) := (B l).card.choose 2
    let m (l : L) := c.descFactorial (B l).card * c ^ (Fintype.card X - (B l).card)
    have he : (∑ l : L, e l) = S.card.choose 2 := by
      apply pairMass A S
      intro x hx y hy hne
      obtain ⟨l, hlx, hly, hcol⟩ := hg g₀ hg₀ x hx y hy hne
      exact ⟨l, ⟨hlx, hly⟩, fun j hj =>
        hu x hx y hy hne j l hj.1 hj.2 hlx hly⟩
    have hinj {g : L → X → Fin c} (hmem : g ∈ G) (l : L) :
        Set.InjOn (g l) (↑(B l) : Set X) := by
      intro x hx y hy hsame
      obtain ⟨hxs, hxa⟩ := Finset.mem_filter.mp (show x ∈ B l from hx)
      obtain ⟨hys, hya⟩ := Finset.mem_filter.mp (show y ∈ B l from hy)
      by_contra hne
      obtain ⟨j, hjx, hjy, hjc⟩ := hg g hmem x hxs y hys hne
      have hj : j = l := hu x hxs y hys hne j l hjx hjy hxa hya
      subst j
      exact hjc hsame
    let Code := (l : L) → ((↥(B l) ↪ Fin c) × (↥(C l) → Fin c))
    let pack : ↥G → Code := fun g l =>
      (⟨fun x => g.val l x.val, fun x y h =>
        Subtype.ext (hinj g.property l x.property y.property h)⟩,
       fun x => g.val l x.val)
    have hpack : Function.Injective pack := by
      intro g f h
      apply Subtype.ext
      funext l x
      by_cases hx : x ∈ B l
      · exact congrArg (fun z : Code => (z l).1 ⟨x, hx⟩) h
      · have hc' : x ∈ C l := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
        exact congrArg (fun z : Code => (z l).2 ⟨x, hc'⟩) h
    have hcount : G.card ≤ ∏ l : L, m l := by
      calc
        G.card = Fintype.card ↥G := (Fintype.card_coe G).symm
        _ ≤ Fintype.card Code := Fintype.card_le_of_injective pack hpack
        _ = ∏ l : L, m l := by
          dsimp only [Code]
          rw [Fintype.card_pi]
          apply Finset.prod_congr rfl
          intro l hl
          have hc' : (C l).card = Fintype.card X - (B l).card := by
            dsimp only [C]
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
          have hem : Fintype.card (↥(B l) ↪ Fin c) =
              (Fintype.card (Fin c)).descFactorial (Fintype.card ↥(B l)) := by
            first
            | apply Fintype.card_embedding_eq
            | exact?
          simp only [Fintype.card_prod, hem, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_coe, hc', m]
    calc
      G.card * c ^ (S.card.choose 2) ≤ (∏ l : L, m l) * c ^ (S.card.choose 2) :=
        Nat.mul_le_mul_right _ hcount
      _ = ∏ l : L, (m l * c ^ e l) := by
        conv_rhs => rw [Finset.prod_mul_distrib]
        rw [powerProduct Finset.univ c e, he]
      _ ≤ ∏ l : L, ((c - 1) ^ e l * c ^ Fintype.card X) := by
        apply Finset.prod_le_prod'
        intro l hl
        exact lineBound c (Fintype.card X) (B l).card hc (Finset.card_le_univ _)
      _ = (c - 1) ^ (S.card.choose 2) * (c ^ Fintype.card X) ^ Fintype.card L := by
        rw [Finset.prod_mul_distrib, powerProduct Finset.univ (c - 1) e, he]
        simp
  · have hz : G = ∅ := Finset.not_nonempty_iff_eq_empty.mp hG
    simp [hz]

set_option maxHeartbeats 2400000 in
theorem countAll (q n k c : ℕ) (hn : 2 ≤ n) (hq : q ≤ n.minFac)
    (hc : 1 ≤ c) (bad : Finset (Fin n × Fin n → Fin q → Fin c))
    (hb : ∀ g ∈ bad, ∃ K : Finset (Fin q × Fin n), K.card = k ∧
      ∀ u ∈ K, ∀ v ∈ K, u ≠ v → ∃ l : Fin n × Fin n,
        u.2.val = value l u.1.val ∧ v.2.val = value l v.1.val ∧
        g l u.1 ≠ g l v.1) :
    bad.card * c ^ (k.choose 2) ≤
      q.choose k * n ^ k * (c - 1) ^ (k.choose 2) * (c ^ q) ^ (n * n) := by
  classical
  let D := (Finset.univ : Finset (Fin q)).powersetCard k
  let W := Σ s : ↥D, (↥s.val → Fin n)
  let row (w : W) (x : Fin q) : Fin n :=
    if hx : x ∈ w.1.val then w.2 ⟨x, hx⟩ else ⟨0, by omega⟩
  let A (w : W) (l : Fin n × Fin n) : Finset (Fin q) :=
    Finset.univ.filter (fun x => (row w x).val = value l x.val)
  let G (w : W) : Finset (Fin n × Fin n → Fin q → Fin c) :=
    Finset.univ.filter (fun g => ∀ x ∈ w.1.val, ∀ y ∈ w.1.val, x ≠ y →
      ∃ l : Fin n × Fin n, x ∈ A w l ∧ y ∈ A w l ∧ g l x ≠ g l y)
  have hsize (s : ↥D) : s.val.card = k :=
    (Finset.mem_powersetCard.mp s.property).2
  have hwcard : Fintype.card W = q.choose k * n ^ k := by
    dsimp only [W]
    rw [Fintype.card_sigma]
    calc
      _ = ∑ _s : ↥D, n ^ k := by
        apply Finset.sum_congr rfl
        intro s hs
        simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, hsize]
      _ = q.choose k * n ^ k := by simp [D, Finset.card_powersetCard]
  have hfixed (w : W) :
      (G w).card * c ^ (k.choose 2) ≤
        (c - 1) ^ (k.choose 2) * (c ^ q) ^ (n * n) := by
    have hu : ∀ x ∈ w.1.val, ∀ y ∈ w.1.val, x ≠ y → ∀ a b : Fin n × Fin n,
        x ∈ A w a → y ∈ A w a → x ∈ A w b → y ∈ A w b → a = b := by
      intro x hx y hy hne a b hxa hya hxb hyb
      have ha₁ := (Finset.mem_filter.mp hxa).2
      have ha₂ := (Finset.mem_filter.mp hya).2
      have hb₁ := (Finset.mem_filter.mp hxb).2
      have hb₂ := (Finset.mem_filter.mp hyb).2
      exact linesEq hn hq hne (ha₁.symm.trans hb₁) (ha₂.symm.trans hb₂)
    have hh := fixedCount c hc w.1.val (A w) hu (G w)
      (fun g hg => (Finset.mem_filter.mp hg).2)
    simpa only [hsize, Fintype.card_prod, Fintype.card_fin] using hh
  have hcover : bad ⊆ Finset.univ.biUnion G := by
    intro g hgb
    obtain ⟨K, hk, hK⟩ := hb g hgb
    let S : Finset (Fin q) := K.image Prod.fst
    have hi : Set.InjOn Prod.fst (↑K : Set (Fin q × Fin n)) := by
      intro u hu v hv he
      by_contra hne
      obtain ⟨l, hlu, hlv, hcol⟩ := hK u hu v hv hne
      exact hcol (congrArg (g l) he)
    have hsc : S.card = k := (Finset.card_image_of_injOn hi).trans hk
    have hs : S ∈ D := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hsc⟩
    have hrow (i : ↥S) : ∃ v : Fin n, (i.val, v) ∈ K := by
      obtain ⟨p, hp, he⟩ := Finset.mem_image.mp i.property
      obtain ⟨x, v⟩ := p
      change x = i.val at he
      exact ⟨v, he ▸ hp⟩
    let r (i : ↥S) := Classical.choose (hrow i)
    have hr (i : ↥S) : (i.val, r i) ∈ K := Classical.choose_spec (hrow i)
    let w : W := ⟨⟨S, hs⟩, r⟩
    have hval (x : Fin q) (hx : x ∈ S) : row w x = r ⟨x, hx⟩ := by
      simp [row, w, hx]
    apply Finset.mem_biUnion.mpr
    refine ⟨w, Finset.mem_univ w, Finset.mem_filter.mpr ⟨Finset.mem_univ g, ?_⟩⟩
    intro x hx y hy hne
    have hpne : (x, r ⟨x, hx⟩) ≠ (y, r ⟨y, hy⟩) :=
      fun he => hne (congrArg Prod.fst he)
    obtain ⟨l, hlx, hly, hlc⟩ := hK _ (hr ⟨x, hx⟩) _ (hr ⟨y, hy⟩) hpne
    refine ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ y, ?_⟩, hlc⟩
    · change (row w x).val = value l x.val
      rw [hval x hx]
      exact hlx
    · change (row w y).val = value l y.val
      rw [hval y hy]
      exact hly
  have htotal : bad.card ≤ ∑ w : W, (G w).card := by
    apply (Finset.card_le_card hcover).trans
    apply Finset.card_biUnion_le
  calc
    bad.card * c ^ (k.choose 2) ≤ (∑ w : W, (G w).card) * c ^ (k.choose 2) :=
      Nat.mul_le_mul_right _ htotal
    _ = ∑ w : W, (G w).card * c ^ (k.choose 2) := by rw [Finset.sum_mul]
    _ ≤ ∑ _w : W, ((c - 1) ^ (k.choose 2) * (c ^ q) ^ (n * n)) :=
      Finset.sum_le_sum (fun w hw => hfixed w)
    _ = q.choose k * n ^ k * (c - 1) ^ (k.choose 2) * (c ^ q) ^ (n * n) := by
      simp [hwcard, Nat.mul_assoc]

end PEqualNP.Outside.L_clb_473

theorem PEqualNP.Outside.L_clb_473 :
∀ q q' k c : ℕ, 2 ≤ q' → q ≤ Nat.minFac q' → 1 ≤ c →
  (Finset.univ.filter (fun ω : Fin q' × Fin q' → Fin q → Fin c =>
    ∃ K : Finset (Fin q × Fin q'), K.card = k ∧ ∀ u ∈ K, ∀ v ∈ K, u ≠ v →
      ∃ ab : Fin q' × Fin q',
        (u.2 : ℕ) = ((ab.1 : ℕ) + (ab.2 : ℕ) * (u.1 : ℕ)) % q' ∧
        (v.2 : ℕ) = ((ab.1 : ℕ) + (ab.2 : ℕ) * (v.1 : ℕ)) % q' ∧
        ω ab u.1 ≠ ω ab v.1)).card * c ^ (k * (k - 1) / 2) ≤
    q.choose k * q' ^ k * (c - 1) ^ (k * (k - 1) / 2) * (c ^ q) ^ (q' * q') := by
  classical
  intro q q' k c hn hq hc
  rw [← Nat.choose_two_right]
  apply PEqualNP.Outside.L_clb_473.countAll q q' k c hn hq hc
  intro g hg
  exact (Finset.mem_filter.mp hg).2
