import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_769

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

private theorem valueQuery {W : X → X → Z → Prop} {k : ℕ} {G : X → X → Prop}
    {A : Type*} [Fintype A] [Inhabited A] (a : ℕ) (hA : Fintype.card A ≤ 2^a)
    (f : X → X → A)
    (hf : (∀ x y y', f x y = f x y') ∨ (∀ x x' y, f x y = f x' y))
    (cont : ∀ r, Game W k (fun x y => G x y ∧ f x y = r)) : Game W (k+a) G := by
  classical
  let enc := Fintype.equivFin A
  let dec (i : ℕ) := if h : i < Fintype.card A then enc.symm ⟨i,h⟩ else default
  have inv (z : A) : dec (enc z).val = z := by simp [dec, (enc z).isLt]
  apply numQuery a (fun x y => (enc (f x y)).val)
  · rcases hf with hl | hr
    · left; intro x y y'; rw [hl x y y']
    · right; intro x x' y; rw [hr x x' y]
  · intro x y _; exact (enc (f x y)).isLt.trans_le hA
  · intro r
    apply weaken _ (cont (dec r))
    rintro x y ⟨hg, he⟩
    exact ⟨hg, (inv _).symm.trans (congrArg dec he)⟩

private abbrev SSet (n : ℕ) := Finset (Fin n)

private abbrev Gates {n D : ℕ} (op : ℕ → Prop) (v : SSet n → ℕ → Prop) :=
  ∀ S j, 1 ≤ j → j < 2^D → (v S j ↔
    (op j ∧ v S (2*j) ∧ v S (2*j+1)) ∨ (¬op j ∧ (v S (2*j) ∨ v S (2*j+1))))

private theorem walk {n D} {op : ℕ → Prop} {v : SSet n → ℕ → Prop}
    (hg : Gates (D := D) op v) (a b : SSet n → SSet n)
    (G : SSet n → SSet n → Prop) (W : SSet n → SSet n → Fin n → Prop)
    (leaf : ∀ j, 2^D ≤ j → j < 2^(D+1) →
      ∃ z, ∀ x y, G x y → v (a x) j → ¬v (b y) j → W x y z)
    (r k j : ℕ) (dep : k+r = D) (lo : 2^k ≤ j) (hi : j < 2^(k+1)) :
    Game W r (fun x y => G x y ∧ v (a x) j ∧ ¬v (b y) j) := by
  classical
  induction r generalizing k j with
  | zero =>
    simp only [Nat.add_zero] at dep
    subst k
    obtain ⟨z,hz⟩ := leaf j lo hi
    exact ⟨z,fun x y h => hz x y h.1 h.2.1 h.2.2⟩
  | succ r ih =>
    have small : j < 2^D := hi.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have pos := Nat.two_pow_pos k
    have gates (s) := hg s j (by omega) small
    let bit (x y : SSet n) := if op j then decide (v (b y) (2*j)) else decide (¬v (a x) (2*j))
    apply bitQuery bit
    · by_cases ho : op j
      · right; simp [bit, ho]
      · left; simp [bit, ho]
    intro t
    let j' := 2*j + (if t then 1 else 0)
    apply weaken _ (ih (k+1) j' (by omega) (by dsimp [j']; rw [pow_succ]; split <;> omega)
      (by dsimp [j']; rw [pow_succ (2:ℕ) (k+1)]; split <;> omega))
    rintro x y ⟨⟨h,hx,hy⟩,ht⟩
    have h₁ := (gates _).mp hx
    have h₂ := fun h => hy ((gates _).mpr h)
    refine ⟨h, ?_⟩
    cases t <;> by_cases ho : op j <;> simp_all [bit,j'] 

private theorem transfer {n D} {op : ℕ → Prop} {v : SSet n → ℕ → Prop}
    (hg : Gates (D := D) op v) {a b : SSet n}
    (leaf : ∀ j, 2^D ≤ j → j < 2^(D+1) → v a j → v b j)
    (r k j : ℕ) (dep : k+r = D) (lo : 2^k ≤ j) (hi : j < 2^(k+1)) :
    v a j → v b j := by
  induction r generalizing k j with
  | zero => simpa only [Nat.add_zero] using leaf j (by simpa [← dep] using lo) (by simpa [← dep] using hi)
  | succ r ih =>
    have small : j < 2^D := hi.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have pos := Nat.two_pow_pos k
    rw [hg a j (by omega) small, hg b j (by omega) small]
    have h₁ := ih (k+1) (2*j) (by omega) (by rw [pow_succ]; omega)
      (by rw [pow_succ (2:ℕ) (k+1)]; omega)
    have h₂ := ih (k+1) (2*j+1) (by omega) (by rw [pow_succ]; omega)
      (by rw [pow_succ (2:ℕ) (k+1)]; omega)
    tauto

private theorem connectBand {n l g} (hg : 0 < g) (Q : SSet n) (f : SSet n → Prop)
    (step : ∀ s i, i ∈ Q → l ≤ s.card → s.card < l+g → (f s ↔ f (insert i s)))
    (s t : SSet n) (same : s \ Q = t \ Q) (sl : l ≤ s.card) (sh : s.card ≤ l+g)
    (tl : l ≤ t.card) (th : t.card ≤ l+g) : f s ↔ f t := by
  classical
  by_cases eq : s = t
  · rw [eq]
  by_cases can : s.card < l+g ∧ ∃ i ∈ t, i ∉ s
  · obtain ⟨hcap,i,hit,his⟩ := can
    have hiq : i ∈ Q := by
      by_contra hn
      have h := Finset.mem_sdiff.mpr ⟨hit,hn⟩
      rw [← same] at h
      exact his (Finset.mem_sdiff.mp h).1
    have hc := Finset.card_insert_of_notMem his
    apply (step s i hiq sl hcap).trans
    apply connectBand hg Q f step (insert i s) t (by simpa [Finset.insert_sdiff_of_mem _ hiq] using same)
      (by omega) (by omega) tl th
  · have hex : ∃ i ∈ s, i ∉ t := by
      by_contra! hs
      have sub : s ⊆ t := hs
      have lt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,eq⟩)
      exact can ⟨by omega,Finset.exists_mem_notMem_of_card_lt_card lt⟩
    obtain ⟨i,his,hit⟩ := hex
    have hiq : i ∈ Q := by
      by_contra hn
      have h := Finset.mem_sdiff.mpr ⟨his,hn⟩
      rw [same] at h
      exact hit (Finset.mem_sdiff.mp h).1
    have hlow : l < s.card := by
      by_contra! h
      have le : s.card ≤ t.card := by omega
      have nex : ¬ ∃ i ∈ t, i ∉ s := fun hh => can ⟨by omega,hh⟩
      push Not at nex
      exact eq (Finset.Subset.antisymm (Finset.eq_of_subset_of_card_le nex le ▸ Finset.Subset.rfl) nex)
    let u := s.erase i
    have hc : u.card = s.card-1 := Finset.card_erase_of_mem his
    have he : insert i u = s := Finset.insert_erase his
    apply (show f s ↔ f u by simpa only [he] using (step u i hiq (by omega) (by omega)).symm).trans
    apply connectBand hg Q f step u t (by rw [← same, ← he, Finset.insert_sdiff_of_mem _ hiq])
      (by omega) (by omega) tl th
termination_by (s \ t).card + (t \ s).card
decreasing_by
  · rw [Finset.insert_sdiff_of_mem _ hit, Finset.sdiff_insert,
        Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hit,his⟩)]
    have := Finset.card_pos.mpr ⟨i,Finset.mem_sdiff.mpr ⟨hit,his⟩⟩
    omega
  · have ha : u \ t = (s \ t).erase i := by ext a; simp [u]; tauto
    have hb : t \ u = t \ s := by ext a; simp [u]; grind
    rw [ha,hb,Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨his,hit⟩)]
    have := Finset.card_pos.mpr ⟨i,Finset.mem_sdiff.mpr ⟨his,hit⟩⟩
    omega

private noncomputable def part {n} (Q : SSet n) (k : ℕ) : SSet n :=
  Finset.univ.map ((Fin.castLEEmb (min_le_left Q.card k)).trans
    (Q.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)))

private lemma partcard {n} (Q : SSet n) (k) : (part Q k).card = min Q.card k := by simp [part]

private lemma partsub {n} (Q : SSet n) (k) : part Q k ⊆ Q := by
  intro i hi
  obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hi
  exact (Q.equivFin.symm _).property

private lemma partmono {n} (Q : SSet n) {i j : ℕ} (h : i ≤ j) : part Q i ⊆ part Q j := by
  intro x hx
  obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hx
  exact Finset.mem_map.mpr ⟨⟨a.val,lt_of_lt_of_le a.isLt (min_le_min_left _ h)⟩,Finset.mem_univ _,rfl⟩

private noncomputable def normSet {n} (Q s : SSet n) (k : ℕ) : SSet n :=
  (s \ Q) ∪ part Q (k - (s \ Q).card)

private lemma normOutside {n} (Q s : SSet n) (k) : normSet Q s k \ Q = s \ Q := by
  ext i
  simp only [normSet,Finset.mem_sdiff,Finset.mem_union]
  have := @partsub n Q (k-(s\Q).card) i
  tauto

private lemma normCard {n} (Q s : SSet n) (k) :
    (normSet Q s k).card = (s\Q).card + min Q.card (k-(s\Q).card) := by
  rw [normSet,Finset.card_union_of_disjoint,partcard]
  apply Finset.disjoint_left.mpr
  exact fun i hi hp => (Finset.mem_sdiff.mp hi).2 (partsub _ _ hp)

private lemma normBounds {n l g} (Q s : SSet n) (k)
    (hs : l ≤ s.card) (ht : s.card ≤ l+g) (hk : l ≤ k) (hk' : k ≤ l+g) :
    l ≤ (normSet Q s k).card ∧ (normSet Q s k).card ≤ l+g := by
  have h₁ := Finset.card_le_card_sdiff_add_card (s := s) (t := Q)
  have h₂ := Finset.card_le_card (Finset.sdiff_subset (s := s) (t := Q))
  rw [normCard]
  omega

private lemma normLeaf {n l g} (Q x y : SSet n) (hg : 1 ≤ g) (hd : (x\y).card ≤ 1)
    (i : Fin n) (hi : i ∈ Q) :
    i ∈ normSet Q y l → i ∈ normSet Q x (l+g) := by
  have hs : (x\Q)\(y\Q) ⊆ x\y := by
    intro a; simp only [Finset.mem_sdiff]; tauto
  have hc := Finset.card_le_card hs
  have hb := Finset.card_le_card_sdiff_add_card (s := x\Q) (t := y\Q)
  intro h
  rcases Finset.mem_union.mp h with h | h
  · exact ((Finset.mem_sdiff.mp h).2 hi).elim
  · exact Finset.mem_union_right _ (partmono Q (by omega : l-(y\Q).card ≤ l+g-(x\Q).card) h)

end PEqualNP.Outside.L_clb_769

open PEqualNP.Outside.L_clb_769 in
theorem PEqualNP.Outside.L_clb_769 : ∀ (n l g D : ℕ) (f : Finset (Fin n) → Prop) (op sgn : ℕ → Prop) (lit : ℕ → Fin n)
    (val : Finset (Fin n) → ℕ → Prop), 1 ≤ n → 1 ≤ g →
  (∀ s s' : Finset (Fin n), s ⊆ s' → l ≤ s.card → s'.card ≤ l + g → f s → f s') →
  (∀ S : Finset (Fin n), ∀ j : ℕ, 1 ≤ j → j < 2 ^ D →
    (val S j ↔ ((op j ∧ val S (2 * j) ∧ val S (2 * j + 1)) ∨
      (¬ op j ∧ (val S (2 * j) ∨ val S (2 * j + 1)))))) →
  (∀ S : Finset (Fin n), ∀ j : ℕ, 2 ^ D ≤ j → j < 2 ^ (D + 1) → (val S j ↔ (lit j ∈ S ↔ sgn j))) →
  (∀ j j' : ℕ, 2 ^ D ≤ j → j < 2 ^ (D + 1) → 2 ^ D ≤ j' → j' < 2 ^ (D + 1) → lit j = lit j' →
    (sgn j ↔ sgn j')) →
  (∀ S : Finset (Fin n), l ≤ S.card → S.card ≤ l + g → (val S 1 ↔ f S)) →
  ∃ (d : ℕ) (τ : Finset (Fin n) → Finset (Fin n) → Fin d → Bool) (o : (Fin d → Bool) → Fin n),
    d ≤ D + Nat.clog 2 (g + 2) + 1 ∧
    (∀ t : Fin d, ∀ w : Fin d → Bool,
      (∀ x y y' : Finset (Fin n), (∀ u < t, τ x y u = w u) → (∀ u < t, τ x y' u = w u) →
        τ x y t = τ x y' t) ∨
      (∀ x x' y : Finset (Fin n), (∀ u < t, τ x y u = w u) → (∀ u < t, τ x' y u = w u) →
        τ x y t = τ x' y t)) ∧
    ∀ x y : Finset (Fin n), x.card = l → y.card = l + g → f x → ¬ f y → (x \ y).card = 1 →
      o (τ x y) ∈ x ∧ o (τ x y) ∉ y := by
  classical
  intro n l g D f op sgn lit val _ hg mono gates leaves signs root
  let Q : SSet n := Finset.univ.filter fun i =>
    ∃ j, 2^D ≤ j ∧ j < 2^(D+1) ∧ lit j = i ∧ ¬sgn j
  have neg j (jl : 2^D ≤ j) (jh : j < 2^(D+1)) : lit j ∈ Q ↔ ¬sgn j := by
    simp only [Q,Finset.mem_filter, Finset.mem_univ,true_and]
    constructor
    · rintro ⟨b,bl,bh,he,hn⟩ hj
      exact hn ((signs b j bl bh jl jh he).mpr hj)
    · exact fun h => ⟨j,jl,jh,rfl,h⟩
  have step (s : SSet n) (i : Fin n) (hi : i ∈ Q) (hl : l ≤ s.card) (hh : s.card < l+g) :
      f s ↔ f (insert i s) := by
    have hc := Finset.card_insert_le i s
    have hd := Finset.card_le_card (Finset.subset_insert i s)
    refine ⟨mono _ _ (Finset.subset_insert _ _) hl (by omega), ?_⟩
    rw [← root _ hl (by omega), ← root _ (by omega) (by omega)]
    apply transfer (D := D) gates _ D 0 1 (by omega) (by decide) (by decide)
    intro j jl jh
    rw [leaves _ _ jl jh, leaves _ _ jl jh, Finset.mem_insert]
    by_cases eq : lit j = i
    · have hn := (neg j jl jh).mp (eq ▸ hi)
      tauto
    · tauto
  let G (x y : SSet n) := x.card = l ∧ y.card = l+g ∧ f x ∧ ¬ f y ∧ (x\y).card = 1
  let W (x y : SSet n) (i : Fin n) := i ∈ x ∧ i ∉ y
  have game := walk gates (fun x => normSet Q x (l+g)) (fun y => normSet Q y l) G W
    (fun j jl jh => ⟨lit j,by
      intro x y h hx hy
      rw [leaves _ _ jl jh] at hx hy
      by_cases hn : lit j ∈ Q
      · have ns := (neg j jl jh).mp hn
        have imp := normLeaf (l := l) Q x y hg h.2.2.2.2.le (lit j) hn
        tauto
      · have ps := not_not.mp (fun hh => hn ((neg j jl jh).mpr hh))
        have eqs (s : SSet n) (k : ℕ) : lit j ∈ normSet Q s k ↔ lit j ∈ s := by
          have he := congrArg (fun v : SSet n => lit j ∈ v) (normOutside Q s k)
          simpa [hn] using he
        exact ⟨(eqs _ _).mp (hx.mpr ps),fun hmem => hy ⟨fun _ => ps,fun _ => (eqs _ _).mpr hmem⟩⟩⟩)
    D 0 1 (by omega) (by decide) (by decide)
  obtain ⟨τ,o,loc,win⟩ := realize game
  refine ⟨D,τ,o,by omega,loc,?_⟩
  intro x y hx hy fx fy hd
  have same (s : SSet n) (k) (sl : l ≤ s.card) (sh : s.card ≤ l+g) (kl : l ≤ k) (kh : k ≤ l+g) :
      val (normSet Q s k) 1 ↔ f s := by
    obtain ⟨lb,ub⟩ := normBounds Q s k sl sh kl kh
    exact (root _ lb ub).trans (connectBand hg Q f step _ _ (normOutside Q s k) lb ub sl sh)
  exact win x y ⟨⟨hx,hy,fx,fy,hd⟩,(same x _ (by omega) (by omega) (by omega) (by omega)).mpr fx,
    fun h => fy ((same y _ (by omega) (by omega) (by omega) (by omega)).mp h)⟩
