import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3208_aux

abbrev Proper {V : Type} (G : SimpleGraph V) (f : V → Fin 3) :=
  ∀ i j : V, G.Adj i j → f i ≠ f j

abbrev Shatter {V : Type} (H : SimpleGraph V) :=
  ∀ S : SimpleGraph V, S ≤ H → ∃ G : SimpleGraph V,
    (∃ f : V → Fin 3, Proper G f) ∧ ∀ x y : V, H.Adj x y →
      ((∃ f : V → Fin 3, Proper G f ∧ f x = f y) ↔ ¬ S.Adj x y)

theorem third (a b x y : Fin 3) (h : a ≠ b) (h₁ : a ≠ x) (h₂ : b ≠ x)
    (h₃ : a ≠ y) (h₄ : b ≠ y) : x = y := by
  omega

theorem obstruction {V : Type} {H : SimpleGraph V} (hs : Shatter H)
    {a b t x y : V} (hab : H.Adj a b) (hta : t ≠ a) (htb : t ≠ b)
    (ax : H.Adj a x) (bx : H.Adj b x) (tx : H.Adj t x)
    (ay : H.Adj a y) (by' : H.Adj b y) (ty : H.Adj t y) : x = y := by
  classical
  by_contra hxy
  let D : Set (Sym2 V) := {s(t, y)}
  obtain ⟨G, _, hG⟩ := hs (H.deleteEdges D) (H.deleteEdges_le D)
  have hd : ¬ (H.deleteEdges D).Adj t y := by simp [SimpleGraph.deleteEdges_adj, D]
  obtain ⟨f, hf, he⟩ := (hG t y ty).2 hd
  have force {i j : V} (hij : H.Adj i j) (h : s(i,j) ≠ s(t,y)) : f i ≠ f j := by
    intro e
    exact ((hG i j hij).1 ⟨f, hf, e⟩) ((SimpleGraph.deleteEdges_adj).2 ⟨hij, h⟩)
  have ea := ay.ne
  have eb := by'.ne
  have et := tx.ne
  have fxy : f x = f y := third _ _ _ _ (force hab (by simp; tauto))
    (force ax (by simp; tauto)) (force bx (by simp; tauto))
    (force ay (by simp; tauto)) (force by' (by simp; tauto))
  exact force tx (by simp; tauto) (he.trans fxy.symm)

theorem count_three {V : Type} (T : Finset V) (P Q R : V → Prop)
    [DecidablePred P] [DecidablePred Q] [DecidablePred R] :
    (T.filter P).card + (T.filter Q).card + (T.filter R).card ≤ T.card +
      (T.filter (fun i => P i ∧ Q i)).card + (T.filter (fun i => Q i ∧ R i)).card +
      (T.filter (fun i => R i ∧ P i)).card := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    by_cases hp : P i <;> by_cases hq : Q i <;> by_cases hr : R i <;>
      simp [Finset.filter_insert, hp, hq, hr, hi] <;> omega

theorem degree_of_small {V : Type} {H : SimpleGraph V} [DecidableRel H.Adj]
    {T : Finset V} {a b c : V} (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T)
    (h₁ : (T.filter (fun i => H.Adj a i ∧ H.Adj b i)).card ≤ 2)
    (h₂ : (T.filter (fun i => H.Adj b i ∧ H.Adj c i)).card ≤ 2)
    (h₃ : (T.filter (fun i => H.Adj c i ∧ H.Adj a i)).card ≤ 2) :
    ∃ v ∈ T, 3 * (T.filter (H.Adj v)).card ≤ T.card + 6 := by
  have h := count_three T (H.Adj a) (H.Adj b) (H.Adj c)
  by_contra! hn
  have := hn a ha
  have := hn b hb
  have := hn c hc
  omega

theorem degree {V : Type} {H : SimpleGraph V} [DecidableRel H.Adj]
    (hs : Shatter H) (T : Finset V) {a b c : V} (ha : a ∈ T) (hb : b ∈ T)
    (hc : c ∈ T) (hab : H.Adj a b) (hbc : H.Adj b c) (hca : H.Adj c a) :
    ∃ v ∈ T, 3 * (T.filter (H.Adj v)).card ≤ T.card + 6 := by
  classical
  by_cases hall : ∀ p q, H.Adj p q → (T.filter (fun i => H.Adj p i ∧ H.Adj q i)).card ≤ 2
  · exact degree_of_small ha hb hc (hall _ _ hab) (hall _ _ hbc) (hall _ _ hca)
  push Not at hall
  obtain ⟨p, q, hpq, hm⟩ := hall
  obtain ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩ := Finset.two_lt_card.mp hm
  simp only [Finset.mem_filter] at hi hj hk
  have aux {u w : V} (hu : H.Adj p u ∧ H.Adj q u) (hw : H.Adj p w ∧ H.Adj q w)
      (huw : u ≠ w) : (T.filter (fun z => H.Adj u z ∧ H.Adj w z)).card ≤ 2 := by
    have sub : T.filter (fun z => H.Adj u z ∧ H.Adj w z) ⊆ {p,q} := by
      intro z hz
      obtain ⟨_, hzu, hzw⟩ := Finset.mem_filter.mp hz
      by_contra hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      exact huw (obstruction hs hpq hn.1 hn.2 hu.1 hu.2 hzu.symm hw.1 hw.2 hzw.symm)
    exact (Finset.card_le_card sub).trans (Finset.card_le_two)
  exact degree_of_small hi.1 hj.1 hk.1 (aux hi.2 hj.2 hij)
    (aux hj.2 hk.2 hjk) (aux hk.2 hi.2 hik.symm)

end PEqualNP.Outside.L_lib_3208_aux

theorem PEqualNP.Outside.L_lib_3208 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : Nat,
  let V := Fin n
  let U := (Finset.univ : Finset V)
  let proper := fun (G : SimpleGraph V) (f : V → Fin 3) =>
    ∀ i j : V, G.Adj i j → f i ≠ f j
  let shatter := fun H : SimpleGraph V =>
    ∀ S : SimpleGraph V, S ≤ H → ∃ G : SimpleGraph V,
      (∃ f : V → Fin 3, proper G f) ∧ ∀ x y : V, H.Adj x y →
        ((∃ f : V → Fin 3, proper G f ∧ f x = f y) ↔ ¬ S.Adj x y)
  ∀ H : SimpleGraph V, shatter H →
    (∀ a b t : V, H.Adj a b → t ≠ a → t ≠ b →
      (U.filter (fun x => H.Adj a x ∧ H.Adj b x ∧ H.Adj t x)).card ≤ 1) ∧
    ∀ T : Finset V,
      (∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T, H.Adj a b ∧ H.Adj b c ∧ H.Adj c a) →
      ∃ v ∈ T, 3 * (T.filter (H.Adj v)).card ≤ T.card + 6 := by
  classical
  intro n V U proper shatter H hs
  constructor
  · intro a b t hab hta htb
    apply Finset.card_le_one.mpr
    intro x hx y hy
    simp only [Finset.mem_filter] at hx hy
    obtain ⟨_, ax, bx, tx⟩ := hx
    obtain ⟨_, ay, by', ty⟩ := hy
    exact L_lib_3208_aux.obstruction hs hab hta htb ax bx tx ay by' ty
  · rintro T ⟨a, ha, b, hb, c, hc, hab, hbc, hca⟩
    exact L_lib_3208_aux.degree hs T ha hb hc hab hbc hca
