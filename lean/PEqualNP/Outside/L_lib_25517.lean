import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25517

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

private theorem fresh {N : ℕ} (T : Finset (Fin N)) (h : T.card < N) :
    ∃ w : Fin N, w ∉ T := by
  classical
  by_contra! hall
  have hsub : Finset.univ ⊆ T := fun w _ => hall w
  have hle := Finset.card_le_card hsub
  simp at hle
  omega

private theorem uniform {N k : ℕ} (hN : 4 ≤ N)
    (F : Fin N → (Fin k → Fin 3) → Fin 3)
    (crossing : ∀ u v, u ≠ v → ∀ x y, Adj x y → F u x ≠ F v y)
    (u v : Fin N) (x : Fin k → Fin 3) : F u x = F v x := by
  classical
  let T : Finset (Fin N) := {u, v}
  have hT : T.card ≤ 2 := by
    simpa [T] using Finset.card_insert_le u ({v} : Finset (Fin N))
  obtain ⟨w, hw⟩ := fresh T (by omega)
  have hW := Finset.card_insert_le w T
  obtain ⟨s, hs⟩ := fresh (insert w T) (by omega)
  simp [T] at hw hs
  obtain ⟨y, hxy, _⟩ := common x x
  obtain ⟨z, hxz, hyz⟩ := common x y
  exact unique_third (F w y) (F s z) _ _
    (crossing w s (Ne.symm hs.1) y z hyz)
    (crossing u w (Ne.symm hw.1) x y hxy).symm
    (crossing u s (Ne.symm hs.2.1) x z hxz).symm
    (crossing v w (Ne.symm hw.2) x y hxy).symm
    (crossing v s (Ne.symm hs.2.2) x z hxz).symm

private def GraphProper {N : ℕ} (V : Finset (Fin N)) (E : SimpleGraph (Fin N))
    (c : Fin N → Fin 3) : Prop :=
  ∀ u ∈ V, ∀ v ∈ V, E.Adj u v → c u ≠ c v

end PEqualNP.Outside.L_lib_25517

theorem PEqualNP.Outside.L_lib_25517 : ∀ (N k : ℕ), 4 ≤ N → 1 ≤ k →
  let Proper : Finset (Fin N) → SimpleGraph (Fin N) → (Fin N → Fin 3) → Prop :=
    fun V E c => ∀ u ∈ V, ∀ v ∈ V, E.Adj u v → c u ≠ c v
  ∀ Φ : Finset (Fin N) → SimpleGraph (Fin N) → (Fin k → Fin N → Fin 3) → Fin N → Fin 3,
    (∀ (V : Finset (Fin N)) (E : SimpleGraph (Fin N)) (c c' : Fin k → Fin N → Fin 3),
        (∀ j, ∀ v ∈ V, c j v = c' j v) → ∀ v ∈ V, Φ V E c v = Φ V E c' v) →
    (∀ (V : Finset (Fin N)) (E : SimpleGraph (Fin N)) (c : Fin k → Fin N → Fin 3),
        (∀ j, Proper V E (c j)) → Proper V E (Φ V E c)) →
    (∀ (V V' : Finset (Fin N)) (E E' : SimpleGraph (Fin N)) (c : Fin k → Fin N → Fin 3),
        V' ⊆ V → E' ≤ E → (∀ j, Proper V E (c j)) → ∀ v ∈ V', Φ V' E' c v = Φ V E c v) →
    ∃ (i : Fin k) (π : Equiv.Perm (Fin 3)),
      ∀ (V : Finset (Fin N)) (E : SimpleGraph (Fin N)) (c : Fin k → Fin N → Fin 3),
        (∀ j, Proper V E (c j)) → ∀ v ∈ V, Φ V E c v = π (c i v) := by
  classical
  intro N k hN hk
  dsimp only
  intro Φ hl hp hs
  let F (v : Fin N) (x : Fin k → Fin 3) := Φ {v} ⊥ (fun j _ => x j) v
  have point (V : Finset (Fin N)) (E : SimpleGraph (Fin N))
      (c : Fin k → Fin N → Fin 3) (hc : ∀ j, L_lib_25517.GraphProper V E (c j))
      (v : Fin N) (hv : v ∈ V) : Φ V E c v = F v (fun j => c j v) := by
    have hm : v ∈ ({v} : Finset (Fin N)) := by simp
    refine (hs V {v} E ⊥ c (Finset.singleton_subset_iff.mpr hv) bot_le hc v hm).symm.trans ?_
    apply hl
    · intro j w hw
      obtain rfl := Finset.mem_singleton.mp hw
      rfl
    · exact hm
  have crossing (u v : Fin N) (huv : u ≠ v) (x y : Fin k → Fin 3)
      (hxy : ∀ j, x j ≠ y j) : F u x ≠ F v y := by
    let V : Finset (Fin N) := {u, v}
    let E : SimpleGraph (Fin N) := ⊤
    let c (j : Fin k) (w : Fin N) := if w = u then x j else y j
    have hc (j : Fin k) : L_lib_25517.GraphProper V E (c j) := by
      intro a ha b hb hab
      have hn : a ≠ b := hab.ne
      simp only [V, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        simp_all [c, Ne.symm huv, Ne.symm (hxy j)]
    have hu : u ∈ V := by simp [V]
    have hv : v ∈ V := by simp [V]
    have he : E.Adj u v := huv
    have h := hp V E c hc u hu v hv he
    rw [point V E c hc u hu, point V E c hc v hv] at h
    simpa [c, Ne.symm huv] using h
  let a : Fin N := ⟨0, by omega⟩
  let b : Fin N := ⟨1, by omega⟩
  have hab : a ≠ b := fun h => by have := congrArg Fin.val h; simp [a, b] at this
  have same := L_lib_25517.uniform hN F crossing
  have hF : L_lib_25517.Proper k (F a) := by
    intro x y hxy
    rw [same a b y]
    exact crossing a b hab x y hxy
  obtain ⟨i, π, hi⟩ := L_lib_25517.gl k hk (F a) hF
  refine ⟨i, π, ?_⟩
  intro V E c hc v hv
  exact (point V E c hc v hv).trans
    ((same v a _).trans (congrFun hi (fun j => c j v)))
