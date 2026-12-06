import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25521

abbrev K := Fin 3

def bit (b : Bool) : K := if b then 1 else 0

private theorem spare : ∀ a b z : K, (a = b → z = a) →
    ∃ p q : K, p ≠ a ∧ q ≠ b ∧ p ≠ q ∧ z ≠ p ∧ z ≠ q := by decide

private theorem clash : ∀ a z p q : K, p ≠ a → q ≠ a → p ≠ q → z ≠ p → z ≠ q → z = a := by
  decide

private theorem two : ∀ a b c z : K, a ≠ b → a ≠ c → b ≠ c → z ≠ c → z = a ∨ z = b := by
  decide

-- If two tables have the same colour, so does any table agreeing with them
-- wherever their entries coincide. The two witnesses are chosen one row at a time.
private theorem fill {A : Type} (C : (A → K) → K)
    (hC : ∀ f g, (∀ x, f x ≠ g x) → C f ≠ C g)
    (f g z : A → K) (hz : ∀ x, f x = g x → z x = f x)
    (he : C f = C g) : C z = C f := by
  choose p q hp hq hpq hzp hzq using fun x => spare (f x) (g x) (z x) (hz x)
  apply clash (C f) (C z) (C p) (C q) (hC _ _ hp)
  · rw [he]
    exact hC _ _ hq
  · exact hC _ _ hpq
  · exact hC _ _ hzp
  · exact hC _ _ hzq

-- If every singleton mask had the colour of zero, closure under unions
-- would give the full mask that colour too. A singleton of colour one
-- determines the colour of every Boolean mask.
private theorem readTable {A : Type} [Fintype A] (C : (A → K) → K)
    (hC : ∀ f g, (∀ x, f x ≠ g x) → C f ≠ C g) :
    ∃ a : A, ∀ P : A → Bool, C (fun x => bit (P x)) = C (fun _ => bit (P a)) := by
  classical
  let k (i : K) := C (fun _ => i)
  have hk {i j : K} (h : i ≠ j) : k i ≠ k j := hC _ _ fun _ => h
  let mask (s : Finset A) (x : A) := bit (decide (x ∈ s))
  have binary (s : Finset A) : C (mask s) = k 0 ∨ C (mask s) = k 1 := by
    apply two _ _ (k 2) _ (hk (by decide)) (hk (by decide)) (hk (by decide))
    apply hC
    intro x
    by_cases hx : x ∈ s <;> simp [mask, bit, hx]
  have found : ∃ a : A, C (mask {a}) = k 1 := by
    by_contra! h
    have allzero (s : Finset A) : C (mask s) = k 0 := by
      induction s using Finset.induction_on with
      | empty => simp [mask, bit, k]
      | insert a s _ ih =>
        have ha := (binary {a}).resolve_right (h a)
        rw [← ha]
        apply fill C hC (mask {a}) (mask s) _ _ (ha.trans ih.symm)
        intro x eqn
        by_cases hxa : x = a <;> by_cases hxs : x ∈ s <;>
          simp_all [mask, bit]
    have bad := allzero Finset.univ
    simp [mask, bit] at bad
    exact hk (by decide : (1 : K) ≠ 0) bad
  obtain ⟨a, ha⟩ := found
  refine ⟨a, fun P => ?_⟩
  let pos := fun x => bit (P x)
  let neg := fun x => bit (!(P x))
  have opp : C pos ≠ C neg := hC _ _ fun x => by cases h : P x <;> simp [pos, neg, h, bit]
  have yes (Q : A → Bool) (hq : Q a = true) : C (fun x => bit (Q x)) = k 1 := by
    rw [← ha]
    apply fill C hC (mask {a}) (fun _ => 1) _ _ ha
    intro x hx
    by_cases hxa : x = a
    · subst x
      simp [mask, bit, hq]
    · simp [mask, bit, hxa] at hx
  cases h : P a with
  | false =>
    have hn : C neg = k 1 := yes (fun x => !(P x)) (by simp [h])
    have hb : C pos = k 0 ∨ C pos = k 1 := by
      apply two _ _ (k 2) _ (hk (by decide)) (hk (by decide)) (hk (by decide))
      apply hC
      intro x
      cases e : P x <;> simp [pos, bit, e]
    exact hb.resolve_right fun e => opp (e.trans hn.symm)
  | true => exact yes P h

-- Two further tables separate a table from the other colours. This lets
-- us read a vertex through any scope giving it the same values on assignments.
private theorem scopeRead {S V A : Type} [Fintype A]
    (val : V → S → K) (C : V → K) (hC : ∀ v w, (∀ s, val v s ≠ val w s) → C v ≠ C w)
    (pal : K → V) (hpal : ∀ i s, val (pal i) s = i)
    (proj : S → A) (L : (A → K) → V) (hL : ∀ f s, val (L f) s = f (proj s)) :
    ∃ a : A, ∀ (v : V) (P : A → Bool), (∀ s, val v s = bit (P (proj s))) →
      C v = C (pal (bit (P a))) := by
  have sep (f g : A → K) (h : ∀ a, f a ≠ g a) : C (L f) ≠ C (L g) := by
    exact hC _ _ fun s => by simpa only [hL] using h (proj s)
  have align (v : V) (f : A → K) (h : ∀ s, val v s = f (proj s)) : C v = C (L f) := by
    choose p q hp hq hpq _ _ using fun x => spare (f x) (f x) (f x) (fun _ => rfl)
    apply clash _ _ _ _ (sep _ _ hp) (sep _ _ hq) (sep _ _ hpq)
    · exact hC _ _ fun s => by simpa only [h, hL] using (hp (proj s)).symm
    · exact hC _ _ fun s => by simpa only [h, hL] using (hq (proj s)).symm
  obtain ⟨a, ha⟩ := readTable (fun f => C (L f)) sep
  exact ⟨a, fun v P h => (align v _ h).trans ((ha P).trans
    (align (pal _) (fun _ => bit (P a)) (hpal _)).symm)⟩

abbrev Slot {q : ℕ} (ar : Fin q → ℕ) (n : ℕ) := Σ j, Fin (ar j) → Fin n

abbrev Vertex (D : ℕ) {q : ℕ} (ar : Fin q → ℕ) (n : ℕ) :=
  Fin 4 ⊕ ((Fin n × (Fin D → K)) ⊕
    (Σ j, (Fin (ar j) → Fin n) × ((Fin (ar j) → Fin D) → K)))

variable {D q n : ℕ} {ar : Fin q → ℕ}

private def pal (k : K) : Vertex D ar n := .inl (Fin.castLE (by decide) k)

private def varV (i : Fin n) (f : Fin D → K) : Vertex D ar n := .inr (.inl (i, f))

private def tabV (c : Slot ar n) (f : (Fin (ar c.1) → Fin D) → K) : Vertex D ar n :=
  .inr (.inr ⟨c.1, c.2, f⟩)

private def val : Vertex D ar n → (Fin n → Fin D) → K
  | .inl i, _ => Fin.ofNat 3 i.val
  | .inr (.inl (i, f)), s => f (s i)
  | .inr (.inr ⟨_, t, f⟩), s => f (fun i => s (t i))

private theorem val_pal (k : K) (s : Fin n → Fin D) : val (ar := ar) (pal k) s = k := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt k.isLt

private def terminal (Rel : (j : Fin q) → (Fin (ar j) → Fin D) → Bool)
    (c : Slot ar n) : Vertex D ar n := tabV c (fun a => bit (Rel c.1 a))

private theorem decode (Rel : (j : Fin q) → (Fin (ar j) → Fin D) → Bool)
    (y : Fin (Fintype.card (Slot ar n)) → Bool)
    (C : Vertex D ar n → K)
    (hC : ∀ v w, (∀ s, val v s ≠ val w s) → C v ≠ C w)
    (gate : ∀ c : Slot ar n, y (Fintype.equivFin _ c) = true → C (terminal Rel c) ≠ C (pal 0)) :
    ∃ σ : Fin n → Fin D, ∀ c : Slot ar n,
      y (Fintype.equivFin _ c) = true → Rel c.1 (fun t => σ (c.2 t)) = true := by
  classical
  have hp : Function.Injective (fun k : K => C (pal k)) := by
    intro i j e
    by_contra h
    exact hC _ _ (fun s => by simpa only [val_pal] using h) e
  choose σ hσ using fun i : Fin n => scopeRead val C hC pal val_pal
    (fun s => s i) (varV i) (fun _ _ => rfl)
  refine ⟨σ, fun c hc => ?_⟩
  obtain ⟨a, ha⟩ := scopeRead val C hC pal val_pal
    (fun s t => s (c.2 t)) (tabV c) (fun _ _ => rfl)
  have eqn : a = fun t => σ (c.2 t) := by
    funext t
    let P (d : Fin D) := decide (d = σ (c.2 t))
    let v := varV (ar := ar) (c.2 t) (fun d => bit (P d))
    have e := (ha v (fun u => P (u t)) (fun _ => rfl)).symm.trans
      (hσ (c.2 t) v P (fun _ => rfl))
    have b := hp e
    by_contra ne
    simp [P, bit, ne] at b
  have e := ha (terminal Rel c) (Rel c.1) (fun _ => rfl)
  rw [← eqn]
  cases hr : Rel c.1 a with
  | true => rfl
  | false =>
    rw [hr] at e
    exact (gate c hc e).elim

private def owner : Vertex D ar n → Option (Slot ar n)
  | .inr (.inr ⟨j, t, _⟩) => some ⟨j, t⟩
  | _ => none

private theorem term_inj (Rel : (j : Fin q) → (Fin (ar j) → Fin D) → Bool) :
    Function.Injective (terminal (n := n) Rel) := by
  intro c d e
  exact Option.some.inj (congrArg owner e)

private def contact (Rel : (j : Fin q) → (Fin (ar j) → Fin D) → Bool)
    (v w : Vertex D ar n) (c : Slot ar n) :=
  (v = pal 0 ∧ w = terminal Rel c) ∨ (w = pal 0 ∧ v = terminal Rel c)

private theorem contact_unique {Rel : (j : Fin q) → (Fin (ar j) → Fin D) → Bool}
    {v w : Vertex D ar n} {c d : Slot ar n} (hc : contact Rel v w c)
    (hd : contact Rel v w d) : c = d := by
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hd with hd | hd
  · exact term_inj Rel hd.2
  · exact nomatch hd.1
  · exact nomatch hd.1
  · exact term_inj Rel hd.2

-- Fixed edges join vertices whose values disagree on every assignment.
-- Each presence bit can also join its relation table to the zero vertex.
private def active (Rel : (j : Fin q) → (Fin (ar j) → Fin D) → Bool)
    (y : Fin (Fintype.card (Slot ar n)) → Bool) (v w : Vertex D ar n) : Prop :=
  (∀ s, val v s ≠ val w s) ∨ ∃ c, contact Rel v w c ∧ y (Fintype.equivFin _ c) = true

private noncomputable def wire (Rel : (j : Fin q) → (Fin (ar j) → Fin D) → Bool)
    (v w : Vertex D ar n) : Fin (Fintype.card (Slot ar n)) ⊕ Bool := by
  classical
  exact if ∀ s, val v s ≠ val w s then .inr true
    else if h : ∃ c, contact Rel v w c then .inl (Fintype.equivFin _ h.choose)
    else .inr false

private theorem wire_spec (Rel : (j : Fin q) → (Fin (ar j) → Fin D) → Bool)
    (y : Fin (Fintype.card (Slot ar n)) → Bool) (v w : Vertex D ar n) :
    Sum.elim y id (wire Rel v w) = true ↔ active Rel y v w := by
  classical
  unfold wire active
  split
  next h => simp [h]
  next h =>
    simp only [h, false_or]
    split
    next g =>
      change y (Fintype.equivFin _ g.choose) = true ↔ _
      exact ⟨fun e => ⟨_, g.choose_spec, e⟩, fun ⟨_, hc, e⟩ =>
        contact_unique g.choose_spec hc ▸ e⟩
    next g =>
      simp only [Sum.elim_inr, id_eq, Bool.false_eq_true, false_iff]
      exact fun ⟨c, hc, _⟩ => g ⟨c, hc⟩

private def Colourable (N : ℕ) (x : Fin (N * N) → Bool) :=
  ∃ C : Fin N → K, ∀ u v : Fin N, u < v →
    x (finProdFinEquiv (u, v)) = true → C u ≠ C v

private theorem reindex {V : Type} {N : ℕ} (e : V ≃ Fin N) (E : V → V → Prop)
    (sym : ∀ v w, E v w → E w v) (x : Fin (N * N) → Bool)
    (hx : ∀ v w, x (finProdFinEquiv (e v, e w)) = true ↔ E v w) :
    Colourable N x ↔ ∃ C : V → K, ∀ v w, v ≠ w → E v w → C v ≠ C w := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨fun v => C (e v), fun v w hne h => ?_⟩
    rcases lt_or_gt_of_ne (e.injective.ne hne) with hlt | hgt
    · exact hC _ _ hlt ((hx v w).2 h)
    · exact (hC _ _ hgt ((hx w v).2 (sym v w h))).symm
  · rintro ⟨C, hC⟩
    refine ⟨fun v => C (e.symm v), fun u v huv h => ?_⟩
    apply hC _ _ (e.symm.injective.ne huv.ne)
    apply (hx _ _).1
    simpa using h

private abbrev size (D : ℕ) {q : ℕ} (ar : Fin q → ℕ) (n : ℕ) :=
  Fintype.card (Vertex D ar n)

private noncomputable def project (Rel : (j : Fin q) → (Fin (ar j) → Fin D) → Bool)
    (i : Fin (size D ar n * size D ar n)) : Fin (Fintype.card (Slot ar n)) ⊕ Bool :=
  let uv := finProdFinEquiv.symm i
  let e := Fintype.equivFin (Vertex D ar n)
  wire Rel (e.symm uv.1) (e.symm uv.2)

private theorem reduction (Rel : (j : Fin q) → (Fin (ar j) → Fin D) → Bool)
    (y : Fin (Fintype.card (Slot ar n)) → Bool) :
    Colourable (size D ar n) (fun i => Sum.elim y id (project Rel i)) ↔
    ∃ σ : Fin n → Fin D, ∀ c : Slot ar n,
      y (Fintype.equivFin _ c) = true → Rel c.1 (fun t => σ (c.2 t)) = true := by
  classical
  rw [reindex (Fintype.equivFin _) (active Rel y)]
  · constructor
    · rintro ⟨C, hC⟩
      -- With no assignments all four palette vertices are pairwise adjacent.
      have inh : Nonempty (Fin n → Fin D) := by
        by_contra h
        have inject : Function.Injective (fun i : Fin 4 => C (Sum.inl i)) := by
          intro i j e
          by_contra ne
          exact hC _ _ (fun g => ne (Sum.inl.inj g)) (.inl fun s => (h ⟨s⟩).elim) e
        have impossible := Fintype.card_le_of_injective _ inject
        simp at impossible
      apply decode Rel y C
      · intro v w hs
        exact hC _ _ (fun he => hs inh.some (congrArg (fun u => val u inh.some) he)) (.inl hs)
      · intro c hc
        exact hC _ _ (by intro h; cases h) (.inr ⟨c, .inr ⟨rfl, rfl⟩, hc⟩)
    · rintro ⟨σ, hσ⟩
      refine ⟨fun v => val v σ, fun v w _ h => ?_⟩
      rcases h with h | ⟨c, h, hy⟩
      · exact h σ
      · have ne : val (terminal Rel c) σ ≠ val (pal (ar := ar) 0) σ := by
          rw [val_pal]
          change bit (Rel c.1 (fun t => σ (c.2 t))) ≠ 0
          simp [hσ c hy, bit]
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ne.symm
        · exact ne
  · intro v w h
    rcases h with h | ⟨c, hc, hy⟩
    · exact .inl fun s => (h s).symm
    · exact .inr ⟨c, hc.symm, hy⟩
  · intro v w
    simpa only [project, Equiv.symm_apply_apply] using wire_spec Rel y v w

private noncomputable def countPoly (D : ℕ) {q : ℕ} (ar : Fin q → ℕ) : Polynomial ℕ :=
  Polynomial.C 4 + (Polynomial.X * Polynomial.C (3 ^ D) +
    ∑ j, Polynomial.X ^ ar j * Polynomial.C (3 ^ (D ^ ar j)))

private theorem count_eval : (countPoly D ar).eval n = size D ar n := by
  have hs (f : Fin q → Polynomial ℕ) :
      (∑ j, f j).eval n = ∑ j, (f j).eval n := map_sum (Polynomial.evalRingHom n) f _
  simp [countPoly, size, Vertex, K, Fintype.card_sigma, hs]

private abbrev binaryAr (_ : Fin 1) := 2

private def binaryRel (_ : Fin 1) (a : Fin 2 → Fin 3) := decide (a 0 ≠ a 1)

private def orderedPair (N : ℕ) (c : Slot binaryAr N) : Fin (N * N) ⊕ Bool :=
  if c.2 0 < c.2 1 then .inl (finProdFinEquiv (c.2 0, c.2 1)) else .inr false

private noncomputable def ordered (N : ℕ) (i : Fin (Fintype.card (Slot binaryAr N))) :
    Fin (N * N) ⊕ Bool := orderedPair N ((Fintype.equivFin (Slot binaryAr N)).symm i)

private theorem ordered_idx (N : ℕ) (c : Slot binaryAr N) :
    ordered N (Fintype.equivFin _ c) = orderedPair N c :=
  congrArg (orderedPair N) ((Fintype.equivFin _).symm_apply_apply c)

private theorem binary_spec (N : ℕ) (x : Fin (N * N) → Bool) :
    (∃ σ : Fin N → Fin 3, ∀ c : Slot binaryAr N,
      Sum.elim x id (ordered N (Fintype.equivFin _ c)) = true →
        binaryRel c.1 (fun t => σ (c.2 t)) = true) ↔ Colourable N x := by
  constructor
  · rintro ⟨σ, h⟩
    refine ⟨σ, fun u v huv hx => ?_⟩
    let c : Slot binaryAr N := ⟨0, fun k => if k = 0 then u else v⟩
    have h0 : c.2 0 = u := by simp [c]
    have h1 : c.2 1 = v := by simp [c]
    have hc := h c (by rw [ordered_idx]; simpa [orderedPair, h0, h1, huv] using hx)
    simpa only [binaryRel, h0, h1, decide_eq_true_eq] using hc
  · rintro ⟨σ, h⟩
    refine ⟨σ, fun c hc => ?_⟩
    rw [ordered_idx] at hc
    unfold orderedPair at hc
    split at hc
    next huv => exact decide_eq_true (h _ _ huv hc)
    next => contradiction

end PEqualNP.Outside.L_lib_25521

theorem PEqualNP.Outside.L_lib_25521 : ∀ Xs : (m : ℕ) → ((Fin m → Bool) → Bool) → ℕ → Prop,
  (∀ (m : ℕ) (f : (Fin m → Bool) → Bool) (s s' : ℕ), Xs m f s → s ≤ s' → Xs m f s') →
  (∀ (m m' : ℕ) (f : (Fin m → Bool) → Bool) (s : ℕ) (ρ : Fin m → Fin m' ⊕ Bool),
      Xs m f s → Xs m' (fun y => f (fun i => Sum.elim y id (ρ i))) s) →
  ((∃ p : Polynomial ℕ, ∀ N : ℕ,
      Xs (N * N)
        (fun x => decide (¬ ∃ c : Fin N → Fin 3, ∀ u v : Fin N, u < v →
          x (finProdFinEquiv (u, v)) = true → c u ≠ c v))
        (p.eval N)) ↔
    ∀ (D q : ℕ) (ar : Fin q → ℕ) (Rel : (j : Fin q) → (Fin (ar j) → Fin D) → Bool),
      ∃ p : Polynomial ℕ, ∀ n : ℕ,
        Xs (Fintype.card (Σ j : Fin q, Fin (ar j) → Fin n))
          (fun y => decide (¬ ∃ σ : Fin n → Fin D,
            ∀ c : (Σ j : Fin q, Fin (ar j) → Fin n),
              y (Fintype.equivFin _ c) = true → Rel c.1 (fun t => σ (c.2 t)) = true))
          (p.eval n)) := by
  classical
  intro Xs _ H2
  constructor
  · rintro ⟨p, hp⟩ D q ar Rel
    refine ⟨p.comp (PEqualNP.Outside.L_lib_25521.countPoly D ar), fun n => ?_⟩
    rw [Polynomial.eval_comp, PEqualNP.Outside.L_lib_25521.count_eval]
    have h := H2 _ _ _ _ (PEqualNP.Outside.L_lib_25521.project (n := n) Rel) (hp _)
    convert h using 1
    funext y
    simp only [decide_eq_decide]
    exact not_congr (PEqualNP.Outside.L_lib_25521.reduction Rel y).symm
  · intro allCsp
    obtain ⟨p, hp⟩ := allCsp 3 1 PEqualNP.Outside.L_lib_25521.binaryAr
      PEqualNP.Outside.L_lib_25521.binaryRel
    refine ⟨p, fun N => ?_⟩
    have h := H2 _ _ _ _ (PEqualNP.Outside.L_lib_25521.ordered N) (hp N)
    convert h using 1
    funext x
    simp only [decide_eq_decide]
    exact not_congr (PEqualNP.Outside.L_lib_25521.binary_spec N x).symm
