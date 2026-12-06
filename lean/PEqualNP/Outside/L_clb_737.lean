import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_737

universe u v
variable {X : Type u} {Z : Type v}

private def Owned (f : X → X → Bool) :=
  (∀ x y y', f x y = f x y') ∨ (∀ x x' y, f x y = f x' y)

private def Game (W : X → X → Z → Prop) : ℕ → (X → X → Prop) → Prop
  | 0, G => ∃ z, ∀ x y, G x y → W x y z
  | k+1, G => ∃ f, Owned f ∧ ∀ b, Game W k (fun x y => G x y ∧ f x y = b)

private theorem weaken {W : X → X → Z → Prop} {k : ℕ} {G G' : X → X → Prop}
    (h : ∀ x y, G' x y → G x y) (p : Game W k G) : Game W k G' := by
  induction k generalizing G G' with
  | zero =>
    obtain ⟨z, hz⟩ := p
    exact ⟨z, fun x y h' => hz x y (h x y h')⟩
  | succ k ih =>
    obtain ⟨f, hf, p⟩ := p
    exact ⟨f, hf, fun b => ih (fun x y hx => ⟨h x y hx.1, hx.2⟩) (p b)⟩

private theorem bitQuery {W : X → X → Z → Prop} {k : ℕ} {G : X → X → Prop}
    (f : X → X → Bool) (hf : Owned f)
    (cont : ∀ b, Game W k (fun x y => G x y ∧ f x y = b)) :
    Game W (k+1) G := ⟨f, hf, cont⟩

private theorem numQuery {W : X → X → Z → Prop} {k : ℕ} {G : X → X → Prop}
    (a : ℕ) (f : X → X → ℕ)
    (hf : (∀ x y y', f x y = f x y') ∨ (∀ x x' y, f x y = f x' y))
    (bound : ∀ x y, G x y → f x y < 2^a)
    (cont : ∀ r, Game W k (fun x y => G x y ∧ f x y = r)) : Game W (k+a) G := by
  induction a generalizing G f with
  | zero =>
    exact weaken (fun x y h => ⟨h, by have := bound x y h; simpa using this⟩) (cont 0)
  | succ a ih =>
    apply bitQuery (fun x y => decide (f x y % 2 = 1))
    · rcases hf with h | h
      · left; intro x y y'; dsimp only; rw [h x y y']
      · right; intro x x' y; dsimp only; rw [h x x' y]
    intro b
    apply ih (f := fun x y => f x y / 2)
    · rcases hf with h | h
      · left; intro x y y'; rw [h x y y']
      · right; intro x x' y; rw [h x x' y]
    · intro x y hx
      have hh := bound x y hx.1
      rw [pow_succ] at hh
      omega
    · intro r
      apply weaken _ (cont (2*r + (if b then 1 else 0)))
      rintro x y ⟨⟨hg, hb⟩, hr⟩
      refine ⟨hg, ?_⟩
      change f x y / 2 = r at hr
      cases b <;> simp_all <;> omega

private def Local {d : ℕ} (τ : X → X → Fin d → Bool) :=
  ∀ t : Fin d, ∀ w : Fin d → Bool,
    (∀ x y y', (∀ u < t, τ x y u = w u) → (∀ u < t, τ x y' u = w u) →
        τ x y t = τ x y' t) ∨
    (∀ x x' y, (∀ u < t, τ x y u = w u) → (∀ u < t, τ x' y u = w u) →
        τ x y t = τ x' y t)

private theorem realize {W : X → X → Z → Prop} {k : ℕ} {G : X → X → Prop}
    (p : Game W k G) : ∃ (τ : X → X → Fin k → Bool) (o : (Fin k → Bool) → Z),
      Local τ ∧ ∀ x y, G x y → W x y (o (τ x y)) := by
  classical
  induction k generalizing G with
  | zero =>
    obtain ⟨z, hz⟩ := p
    exact ⟨fun _ _ => Fin.elim0, fun _ => z, fun t => t.elim0, hz⟩
  | succ k ih =>
    obtain ⟨f, hf, hp⟩ := p
    choose τ o hloc hw using fun b => ih (hp b)
    let tr : X → X → Fin (k+1) → Bool := fun x y => Fin.cons (f x y) (τ (f x y) x y)
    refine ⟨tr, fun w => o (w 0) (Fin.tail w), ?_, ?_⟩
    · intro t
      refine Fin.cases ?_ (fun i => ?_) t
      · intro w
        rcases hf with h | h
        · exact Or.inl (fun x y y' _ _ => h x y y')
        · exact Or.inr (fun x x' y _ _ => h x x' y)
      · intro w
        have past {x y : X} (h : ∀ u < i.succ, tr x y u = w u) :
            f x y = w 0 ∧ ∀ u < i, τ (w 0) x y u = Fin.tail w u := by
          have he := h 0 (by simp)
          change f x y = w 0 at he
          refine ⟨he, fun u hu => ?_⟩
          simpa [tr, he, Fin.tail] using h u.succ (Fin.succ_lt_succ_iff.mpr hu)
        rcases hloc (w 0) i (Fin.tail w) with h | h
        · left
          intro x y y' h₁ h₂
          simpa [tr, (past h₁).1, (past h₂).1] using h x y y' (past h₁).2 (past h₂).2
        · right
          intro x x' y h₁ h₂
          simpa [tr, (past h₁).1, (past h₂).1] using h x x' y (past h₁).2 (past h₂).2
    · intro x y hg
      simpa [tr, Fin.tail] using hw (f x y) x y ⟨hg, rfl⟩

private def checksum {n : ℕ} (x : Finset (Fin n)) : Fin (n+1) :=
  ∑ i ∈ x, i.castSucc

private theorem splitSum {n : ℕ} {x y : Finset (Fin n)} {a : Fin n}
    (h : x \ y = {a}) : checksum x = a.castSucc + checksum (x ∩ y) := by
  unfold checksum
  conv_lhs => rw [← Finset.sdiff_union_inter x y, Finset.sum_union (Finset.disjoint_sdiff_inter x y)]
  simp [h]

private def Fits {n : ℕ} (T : Finset (Fin n × Bool)) (x : Finset (Fin n)) :=
  ∀ p ∈ T, (p.1 ∈ x ↔ p.2 = true)

private theorem uniquePoint {n l : ℕ} {T : Finset (Fin n × Bool)}
    {x z y : Finset (Fin n)} {a b : Fin n}
    (hx : x.card = l) (hz : z.card = l)
    (hx' : Fits T x) (hz' : Fits T z)
    (bad : ∀ u ⊆ y, l ≤ u.card → ¬ Fits T u)
    (ha : x \ y = {a}) (hb : z \ y = {b})
    (hs : checksum x = checksum z) : a = b := by
  classical
  by_contra hn
  let u := (x ∩ y) ∪ (z ∩ y)
  have hu : u ⊆ y := Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
  have cx := Finset.card_sdiff_add_card_inter x y
  have cz := Finset.card_sdiff_add_card_inter z y
  rw [ha, Finset.card_singleton] at cx
  rw [hb, Finset.card_singleton] at cz
  have hsize : l ≤ u.card := by
    by_contra! h
    have e₁ : x ∩ y = u := Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
    have e₂ : z ∩ y = u := Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)
    rw [splitSum ha, splitSum hb, e₁, e₂] at hs
    exact hn (Fin.castSucc_injective _ (add_right_cancel hs))
  apply bad u hu hsize
  intro p hp
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · exact (hx' p hp).mp (Finset.mem_inter.mp h).1
    · exact (hz' p hp).mp (Finset.mem_inter.mp h).1
  · intro h
    have h₁ := (hx' p hp).mpr h
    have h₂ := (hz' p hp).mpr h
    by_cases hy : p.1 ∈ y
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h₁, hy⟩)
    · have h₃ : p.1 ∈ x \ y := Finset.mem_sdiff.mpr ⟨h₁, hy⟩
      have h₄ : p.1 ∈ z \ y := Finset.mem_sdiff.mpr ⟨h₂, hy⟩
      rw [ha, Finset.mem_singleton] at h₃
      rw [hb, Finset.mem_singleton] at h₄
      exact (hn (h₃.symm.trans h₄)).elim

private theorem termProtocol : ∀ (n l g M : ℕ) (f : Finset (Fin n) → Prop) (tm : Fin M → Finset (Fin n × Bool)), 1 ≤ n → 1 ≤ g →
  (∀ s s' : Finset (Fin n), s ⊆ s' → l ≤ s.card → s'.card ≤ l + g → f s → f s') →
  (∀ S : Finset (Fin n), l ≤ S.card → S.card ≤ l + g →
    (f S ↔ ∃ a : Fin M, ∀ p ∈ tm a, (p.1 ∈ S ↔ p.2 = true))) →
  ∃ (d : ℕ) (τ : Finset (Fin n) → Finset (Fin n) → Fin d → Bool) (o : (Fin d → Bool) → Fin n),
    d ≤ Nat.clog 2 M + 1 + 2 * Nat.clog 2 (n + 1) ∧
    (∀ t : Fin d, ∀ w : Fin d → Bool,
      (∀ x y y' : Finset (Fin n), (∀ u < t, τ x y u = w u) → (∀ u < t, τ x y' u = w u) →
        τ x y t = τ x y' t) ∨
      (∀ x x' y : Finset (Fin n), (∀ u < t, τ x y u = w u) → (∀ u < t, τ x' y u = w u) →
        τ x y t = τ x' y t)) ∧
    ∀ x y : Finset (Fin n), x.card = l → y.card = l + g → f x → ¬ f y → (x \ y).card = 1 →
      o (τ x y) ∈ x ∧ o (τ x y) ∉ y := by
  classical
  intro n l g M f tm hn _ hm hf
  let G := fun (x y : Finset (Fin n)) =>
    x.card = l ∧ y.card = l+g ∧ f x ∧ ¬ f y ∧ (x \ y).card = 1
  let W := fun (x y : Finset (Fin n)) (a : Fin n) => a ∈ x ∧ a ∉ y
  let term := fun x => if h : ∃ a, L_clb_737.Fits (tm a) x then h.choose.val else 0
  have termOK {x y} (h : G x y) : ∃ a, term x = a.val ∧ L_clb_737.Fits (tm a) x := by
    have ex := (hf x h.1.ge (by have := h.1; omega)).mp h.2.2.1
    exact ⟨ex.choose, dite_eq_left ex, ex.choose_spec⟩
  let k := Nat.clog 2 (n+1)
  have bits := Nat.le_pow_clog (b := 2) (by decide) (n+1)
  have game : L_clb_737.Game W (0+k+k+Nat.clog 2 M) G := by
    apply L_clb_737.numQuery _ (fun x _ => term x) (Or.inl (by intros; rfl))
    · intro x y hg
      obtain ⟨a, he, _⟩ := termOK hg
      exact he ▸ a.isLt.trans_le (Nat.le_pow_clog (by decide) M)
    intro t
    apply L_clb_737.numQuery _ (fun x _ => (L_clb_737.checksum x).val) (Or.inl (by intros; rfl))
    · exact fun x _ _ => (L_clb_737.checksum x).isLt.trans_le bits
    intro s
    let C := fun (y : Finset (Fin n)) (a : Fin n) => ∃ x, G x y ∧ term x = t ∧
      (L_clb_737.checksum x).val = s ∧ x \ y = {a}
    let out := fun y => if h : ∃ a, C y a then h.choose else (⟨0, by omega⟩ : Fin n)
    apply L_clb_737.numQuery _ (fun _ y => (out y).val) (Or.inr (by intros; rfl))
    · exact fun _ y _ => (out y).isLt.trans_le ((Nat.le_succ n).trans bits)
    intro v
    refine ⟨if h : v < n then ⟨v, h⟩ else ⟨0, by omega⟩, ?_⟩
    rintro x y ⟨⟨⟨hg, ht⟩, hs⟩, hv⟩
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hg.2.2.2.2
    have ex : ∃ a, C y a := ⟨a, x, hg, ht, hs, ha⟩
    have hc : C y (out y) := by simpa only [out, dite_eq_left ex] using ex.choose_spec
    obtain ⟨z, hzg, hzt, hzs, hz⟩ := hc
    obtain ⟨i, hi, hix⟩ := termOK hg
    obtain ⟨j, hj, hjz⟩ := termOK hzg
    have hij : i = j := Fin.ext (hi.symm.trans (ht.trans (hzt.symm.trans hj)))
    subst j
    have he := L_clb_737.uniquePoint hg.1 hzg.1 hix hjz (y := y) (fun u hu hlo hfit =>
      hg.2.2.2.1 (hm u y hu hlo hg.2.1.le ((hf u hlo
        ((Finset.card_le_card hu).trans hg.2.1.le)).mpr ⟨i, hfit⟩))) ha hz
        (Fin.ext (hs.trans hzs.symm))
    have hval : v < n := hv ▸ (out y).isLt
    have he' : (⟨v, hval⟩ : Fin n) = a := (Fin.ext hv.symm).trans he.symm
    simp only [dite_eq_left hval, he']
    exact Finset.mem_sdiff.mp (ha ▸ Finset.mem_singleton_self a)
  obtain ⟨τ, o, ht, ho⟩ := L_clb_737.realize game
  exact ⟨_, τ, o, by dsimp [k]; omega, ht, fun x y h₁ h₂ h₃ h₄ h₅ =>
    ho x y ⟨h₁, h₂, h₃, h₄, h₅⟩⟩

end PEqualNP.Outside.L_clb_737

theorem PEqualNP.Outside.L_clb_737 : ∀ (n l g M : ℕ) (f : Finset (Fin n) → Prop) (cl : Fin M → Finset (Fin n × Bool)), 1 ≤ n → 1 ≤ g →
  (∀ s s' : Finset (Fin n), s ⊆ s' → l ≤ s.card → s'.card ≤ l + g → f s → f s') →
  (∀ S : Finset (Fin n), l ≤ S.card → S.card ≤ l + g →
    (f S ↔ ∀ c : Fin M, ∃ p ∈ cl c, (p.1 ∈ S ↔ p.2 = true))) →
  ∃ (d : ℕ) (τ : Finset (Fin n) → Finset (Fin n) → Fin d → Bool) (o : (Fin d → Bool) → Fin n),
    d ≤ Nat.clog 2 M + 1 + 2 * Nat.clog 2 (n + 1) ∧
    (∀ t : Fin d, ∀ w : Fin d → Bool,
      (∀ x y y' : Finset (Fin n), (∀ u < t, τ x y u = w u) → (∀ u < t, τ x y' u = w u) →
        τ x y t = τ x y' t) ∨
      (∀ x x' y : Finset (Fin n), (∀ u < t, τ x y u = w u) → (∀ u < t, τ x' y u = w u) →
        τ x y t = τ x' y t)) ∧
    ∀ x y : Finset (Fin n), x.card = l → y.card = l + g → f x → ¬ f y → (x \ y).card = 1 →
      o (τ x y) ∈ x ∧ o (τ x y) ∉ y := by
  classical
  intro n l g M f cl hn hg hm hf
  by_cases hle : l+g ≤ n
  · let L := n - (l+g)
    have cc (s : Finset (Fin n)) : sᶜ.card = n - s.card := by simp [Finset.card_compl]
    have band (s : Finset (Fin n)) (h₁ : L ≤ s.card) (h₂ : s.card ≤ L+g) :
        l ≤ sᶜ.card ∧ sᶜ.card ≤ l+g := by
      dsimp [L] at h₁ h₂
      rw [cc]
      omega
    obtain ⟨d, tr, o, hd, loc, win⟩ := L_clb_737.termProtocol n L g M
      (fun s => ¬ f sᶜ) cl hn hg (by
        intro s t hst hs ht hsf htf
        have hc := Finset.card_le_card hst
        exact hsf (hm _ _ (Finset.compl_subset_compl.mpr hst) (band t (hs.trans hc) ht).1
          (band s hs (hc.trans ht)).2 htf)) (by
        intro s hs ht
        rw [hf _ (band s hs ht).1 (band s hs ht).2]
        push Not
        apply exists_congr
        intro c
        apply forall_congr'
        intro p
        apply forall_congr'
        intro _
        simp only [Finset.mem_compl]
        tauto)
    refine ⟨d, fun x y => tr yᶜ xᶜ, o, hd, ?_, ?_⟩
    · intro t w
      rcases loc t w with h | h
      · exact Or.inr fun x x' y => h yᶜ xᶜ x'ᶜ
      · exact Or.inl fun x y y' => h yᶜ y'ᶜ xᶜ
    · intro x y hx hy hfx hfy hxy
      have cy : yᶜ.card = L := by rw [cc, hy]
      have cx : xᶜ.card = L+g := by rw [cc, hx]; dsimp [L]; omega
      have win' := win yᶜ xᶜ cy cx (by simpa only [compl_compl] using hfy)
        (by simpa only [compl_compl, not_not] using hfx) (by rwa [compl_sdiff_compl])
      simpa only [Finset.mem_compl, not_not, and_comm] using win'
  · refine ⟨0, fun _ _ => Fin.elim0, fun _ => ⟨0, by omega⟩, by omega, fun t => t.elim0, ?_⟩
    intro x y _ hy
    have h := y.card_le_univ
    simp only [Fintype.card_fin] at h
    omega
