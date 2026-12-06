import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25518

def Proper (k : ℕ) (c : (Fin k → Fin 3) → Fin 3) : Prop :=
  ∀ p q : Fin k → Fin 3, (∀ i : Fin k, p i ≠ q i) → c p ≠ c q

private theorem third : ∀ x y : Fin 3, ∃ z : Fin 3, x ≠ z ∧ y ≠ z := by
  decide

private theorem unique_third : ∀ x y u v : Fin 3, x ≠ y →
    x ≠ u → y ≠ u → x ≠ v → y ≠ v → u = v := by
  decide

private def Adj {k : ℕ} (p q : Fin k → Fin 3) : Prop := ∀ i, p i ≠ q i

private theorem common {k : ℕ} (p q : Fin k → Fin 3) :
    ∃ r, Adj p r ∧ Adj q r := by
  choose r hr using fun i => third (p i) (q i)
  exact ⟨r, fun i => (hr i).1, fun i => (hr i).2⟩

private def Cross (f g : Fin 3 → Fin 3) : Prop := ∀ a b, a ≠ b → f a ≠ g b

private theorem propagate {f g : Fin 3 → Fin 3} (hf : Function.Injective f)
    (h : Cross f g) : g = f := by
  have hs : Function.Surjective f := Finite.surjective_of_injective hf
  funext b
  obtain ⟨a, ha⟩ := hs (g b)
  have hab : a = b := by
    by_contra hn
    exact h a b hn ha
  simpa [hab] using ha.symm

private theorem constant_of_triangle {f g h : Fin 3 → Fin 3}
    (hfg : Cross f g) (hfh : Cross f h) (hgh : Cross g h)
    (hf : ¬ Function.Injective f) : ∀ a, f a = f 0 := by
  classical
  obtain ⟨i, j, hij, hne⟩ : ∃ i j, f i = f j ∧ i ≠ j := by
    by_contra! hn
    exact hf (fun {i j} he => hn i j he)
  have hall (a : Fin 3) : f a = f i := by
    by_contra ha
    have hai : a ≠ i := fun e => ha (congrArg f e)
    have haj : a ≠ j := fun e => ha ((congrArg f e).trans hij.symm)
    apply hgh i j hne
    exact unique_third (f i) (f a) (g i) (h j) (Ne.symm ha)
      (hij.trans_ne (hfg j i hne.symm)) (hfg a i hai) (hfh i j hne) (hfh a j haj)
  exact fun a => (hall a).trans (hall 0).symm

private theorem classify (k : ℕ) : ∀ c : (Fin k → Fin 3) → Fin 3,
    (∀ p q, Adj p q → c p ≠ c q) →
    ∃ (i : Fin k) (σ : Equiv.Perm (Fin 3)), c = fun p => σ (p i) := by
  classical
  induction k with
  | zero =>
    intro c hc
    let p : Fin 0 → Fin 3 := Fin.elim0
    exact (hc p p (fun i => i.elim0) rfl).elim
  | succ k ih =>
    intro c hc
    let F (p : Fin k → Fin 3) (a : Fin 3) := c (Fin.cons a p)
    have edge {p q : Fin k → Fin 3} (h : Adj p q) : Cross (F p) (F q) := by
      intro a b hab
      apply hc
      intro j
      exact Fin.cases (by simpa using hab) (fun i => by simpa using h i) j
    have rebuild (x : Fin (k+1) → Fin 3) : Fin.cons (x 0) (Fin.tail x) = x := by
      funext j
      exact Fin.cases (by rfl) (fun i => by rfl) j
    by_cases hex : ∃ p, Function.Injective (F p)
    · obtain ⟨p, hp⟩ := hex
      let σ := Equiv.ofBijective (F p) ⟨hp, Finite.surjective_of_injective hp⟩
      refine ⟨0, σ, ?_⟩
      funext x
      let q := Fin.tail x
      obtain ⟨r, hpr, hqr⟩ := common p q
      have hr : F r = F p := propagate hp (edge hpr)
      have hq : F q = F r := propagate (hr.symm ▸ hp) (edge (fun i => (hqr i).symm))
      calc
        c x = F q (x 0) := congrArg c (rebuild x).symm
        _ = F p (x 0) := congrFun (hq.trans hr) (x 0)
        _ = σ (x 0) := rfl
    · have hconst (p : Fin k → Fin 3) : ∀ a, F p a = F p 0 := by
        obtain ⟨q, hpq, _⟩ := common p p
        obtain ⟨r, hpr, hqr⟩ := common p q
        exact constant_of_triangle (edge hpq) (edge hpr) (edge hqr) (fun h => hex ⟨p, h⟩)
      let d (p : Fin k → Fin 3) := F p 0
      have hd (p q : Fin k → Fin 3) (h : Adj p q) : d p ≠ d q := by
        change F p 0 ≠ F q 0
        rw [← hconst q 1]
        exact edge h 0 1 (by decide)
      obtain ⟨i, σ, he⟩ := ih d hd
      refine ⟨i.succ, σ, ?_⟩
      funext x
      calc
        c x = F (Fin.tail x) (x 0) := congrArg c (rebuild x).symm
        _ = d (Fin.tail x) := hconst _ _
        _ = σ (x i.succ) := congrFun he (Fin.tail x)

theorem gl (k : ℕ) (_hk : 1 ≤ k) (c : (Fin k → Fin 3) → Fin 3) (hc : Proper k c) :
    ∃ (i : Fin k) (σ : Equiv.Perm (Fin 3)), c = fun p => σ (p i) :=
  classify k c hc

end PEqualNP.Outside.L_lib_25518

theorem PEqualNP.Outside.L_lib_25518 : ∀ (k : ℕ), 1 ≤ k →
  ∀ (I E : Finset ((Fin k → Fin 3) × (Fin k → Fin 3))),
    (∃ c : (Fin k → Fin 3) → Fin 3,
        (∀ x y : Fin k → Fin 3, (∀ i, x i ≠ y i) → c x ≠ c y) ∧
        (∀ p ∈ I, c p.1 = c p.2) ∧ (∀ p ∈ E, c p.1 ≠ c p.2)) ↔
      ∃ i : Fin k, (∀ p ∈ I, p.1 i = p.2 i) ∧ (∀ p ∈ E, p.1 i ≠ p.2 i) := by
  intro k hk I E
  constructor
  · rintro ⟨c, hc, hI, hE⟩
    obtain ⟨i, σ, rfl⟩ := PEqualNP.Outside.L_lib_25518.gl k hk c hc
    exact ⟨i, fun p hp => σ.injective (hI p hp),
      fun p hp he => hE p hp (congrArg σ he)⟩
  · rintro ⟨i, hI, hE⟩
    exact ⟨fun p => p i, fun _ _ h => h i, hI, hE⟩
