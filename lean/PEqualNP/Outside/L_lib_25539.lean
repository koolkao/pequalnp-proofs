import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25539

private abbrev V (n : ℕ) := Option (Bool × Fin n)

private def near (k a b : ℕ) : Prop :=
  a + 1 = b ∨ b + 1 = a ∨ (a = 0 ∧ b + 1 = k) ∨ (b = 0 ∧ a + 1 = k)

private def spoke (k t : ℕ) (s : Bool) (a : ℕ) : Prop :=
  a < k ∧ (if s then a < t else t ≤ a)

private def rim (k t : ℕ) (s : Bool) (a : ℕ) (r : Bool) (b : ℕ) : Prop :=
  a < k ∧ b < k ∧ near k a b ∧ (s = true → a < t) ∧
    (r = true → b < t) ∧ (s = false ∨ r = false)

private def W {n : ℕ} (k t : ℕ) : V n → V n → Prop
  | none, none => False
  | none, some (s,a) | some (s,a), none => spoke k t s a
  | some (s,a), some (r,b) => rim k t s a r b

private theorem symW {n k t} (u v : V n) : W k t u v → W k t v u := by
  rcases u with _ | ⟨s,a⟩ <;> rcases v with _ | ⟨r,b⟩ <;>
    simp only [W, rim, near] <;> tauto

private theorem irrW {n k t} (hk : 2 ≤ k) (u : V n) : ¬ W k t u u := by
  rcases u with _ | ⟨s,a⟩
  · exact id
  · simp [W, rim, near] ; omega

private def Join {α : Type} (A B C : α → α → Prop) : Prop :=
  ∃ (f g : α → α) (x y p q : α), A x y ∧ B p q ∧ f x = g p ∧
    (∀ u v, A u v → ¬ (u = x ∧ v = y) → ¬ (u = y ∧ v = x) → C (f u) (f v)) ∧
    (∀ u v, B u v → ¬ (u = p ∧ v = q) → ¬ (u = q ∧ v = p) → C (g u) (g v)) ∧
    C (f y) (g q)

private def o {n} (a : Fin n) : V n := some (false,a)

private def flipAt {n} (i : ℕ) : V n → V n
  | none => none
  | some (s,a) => some (if a.val = i then true else s, a)

private theorem grow {n t : ℕ} (ht : t + 1 < n) :
    Join (W n t) (W n (t-1)) (@W n n (t+1)) := by
  let a : Fin n := ⟨t, by omega⟩
  let b : Fin n := ⟨if t = 0 then 1 else t-1, by split <;> omega⟩
  have hb : (t = 0 ∧ b.val = 1) ∨ (0 < t ∧ b.val = t-1) := by
    by_cases h : t = 0 <;> simp [b,h] ; omega
  have hba : b.val ≠ t := by omega
  refine ⟨id, flipAt t, none, o a, none, o b, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · simp [W, o, spoke, a] ; omega
  · simp only [W, o, spoke, Bool.false_eq_true, ite_false, Fin.is_lt, true_and]
    omega
  · intro u v h h₁ h₂
    rcases u with _ | ⟨s,c⟩ <;> rcases v with _ | ⟨r,d⟩
    · exact h
    · cases r <;> simp_all [W, o, spoke, Fin.ext_iff, a] <;> omega
    · cases s <;> simp_all [W, o, spoke, Fin.ext_iff, a] <;> omega
    · simp only [id_eq, W, rim] at *; grind
  · intro u v h h₁ h₂
    rcases u with _ | ⟨s,c⟩ <;> rcases v with _ | ⟨r,d⟩
    · exact h
    · cases r <;> simp_all [W, flipAt, o, spoke, Fin.ext_iff] <;> omega
    · cases s <;> simp_all [W, flipAt, o, spoke, Fin.ext_iff] <;> omega
    · simp only [W, flipAt, rim, near] at *
      cases s <;> cases r <;> split_ifs <;> simp_all <;> omega
  · simp [flipAt, o, hba, W, rim, near, a]
    omega

private def revV {n} : V n → V n
  | none => none
  | some (s,a) => some (s, a.rev)

private theorem closeCycle {n : ℕ} (hn : 3 ≤ n) :
    Join (W n (n-1)) (W n (n-1)) (@W n n n) := by
  let a : Fin n := ⟨n-1, by omega⟩
  refine ⟨id, revV, none, o a, none, o a, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · simp [o,W,spoke,a] ; omega
  · simp [o,W,spoke,a] ; omega
  · intro u v h h₁ h₂
    rcases u with _ | ⟨s,c⟩ <;> rcases v with _ | ⟨r,d⟩
    · exact h
    · cases r <;> simp_all [W, o, spoke, Fin.ext_iff, a] ; omega
    · cases s <;> simp_all [W, o, spoke, Fin.ext_iff, a] ; omega
    · simp only [id_eq, W, rim] at *; grind
  · intro u v h h₁ h₂
    rcases u with _ | ⟨s,c⟩ <;> rcases v with _ | ⟨r,d⟩
    · exact h
    · cases r <;> simp_all [revV, W, o, spoke, Fin.ext_iff, a] <;> omega
    · cases s <;> simp_all [revV, W, o, spoke, Fin.ext_iff, a] <;> omega
    · simp only [revV, W, rim, near, Fin.val_rev] at *; grind
  · simp [revV, o, W, rim, near, Fin.val_rev, a] ; omega

private def triMap {n : ℕ} (b c : Fin n) : V n → V n
  | none => none
  | some (s,a) => some (s, if a.val = 1 then b else if a.val = 2 then c else a)

private theorem wheelStep {k n : ℕ} (hk : 3 ≤ k) (hn : k+2 ≤ n) :
    Join (W k 0) (W 3 0) (@W n (k+2) 0) := by
  let z : Fin n := ⟨0, by omega⟩
  let a : Fin n := ⟨k-1, by omega⟩
  let b : Fin n := ⟨k, by omega⟩
  let c : Fin n := ⟨k+1, by omega⟩
  let one : Fin n := ⟨1, by omega⟩
  refine ⟨id, triMap b c, o z, o a, o z, o one, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [W,o,rim,near,z,a] ; omega
  · simp [W,o,rim,near,z,one]
  · simp [triMap,o,z]
  · intro u v h h₁ h₂
    rcases u with _ | ⟨s,i⟩ <;> rcases v with _ | ⟨r,j⟩
    · exact h
    · cases r <;> simp_all [W,spoke] ; omega
    · cases s <;> simp_all [W,spoke] ; omega
    · cases s <;> cases r <;> simp_all [W,o,rim,near,z,a,Fin.ext_iff] ; omega
  · intro u v h h₁ h₂
    rcases u with _ | ⟨s,i⟩ <;> rcases v with _ | ⟨r,j⟩
    · exact h
    · cases r <;> simp_all [triMap,W,spoke,b,c] ; split_ifs <;> (try simp_all) ; omega
    · cases s <;> simp_all [triMap,W,spoke,b,c] ; split_ifs <;> (try simp_all) ; omega
    · cases s <;> cases r <;> simp_all [triMap,W,o,rim,near,z,one,Fin.ext_iff] ;
        split_ifs <;> simp_all [b,c] <;> omega
  · simp [W,o,triMap,rim,near,a,b,one] ; omega

private def row {j : ℕ} (i : ℕ) : V (2*j+1) → V (2*j+1) → Prop :=
  if i < j then W (2*i+3) 0 else W (2*j+1) (i+1-j)

private theorem rowJoin {j i : ℕ} (hj : 2 ≤ j) (hi : 0 < i) (hl : i < j+(2*j+1)) :
    ∃ p q, p < i ∧ q < i ∧ Join (@row j p) (row q) (row i) := by
  by_cases h : i < j
  · refine ⟨i-1, 0, by omega, hi, ?_⟩
    have hw := wheelStep (k := 2*(i-1)+3) (n := 2*j+1) (by omega) (by omega)
    simpa only [row, ite_eq_left h, ite_eq_left (show i-1 < j by omega), ite_eq_left (show 0 < j by omega),
      Nat.mul_zero, Nat.zero_add, show 2*(i-1)+3+2 = 2*i+3 by omega] using hw
  · have hr (d : ℕ) (hd : j-1 ≤ d) : @row j d = W (2*j+1) (d+1-j) := by
      unfold row
      split_ifs with hh
      · rw [show 2*d+3=2*j+1 by omega, show d+1-j=0 by omega]
      · rfl
    by_cases he : i+1-j = 2*j+1
    · refine ⟨i-1, i-1, by omega, by omega, ?_⟩
      rw [hr _ (by omega), hr _ (by omega), he, show i-1+1-j = 2*j+1-1 by omega]
      exact closeCycle (by omega)
    · refine ⟨i-1, max (j-1) (i-2), by omega, by omega, ?_⟩
      rw [hr _ (by omega), hr _ (by omega), hr _ (by omega)]
      have hw := grow (n := 2*j+1) (t := i-1+1-j) (by omega)
      convert hw using 1 <;> congr 1 <;> omega

private def baseF {n : ℕ} (hn : 3 ≤ n) (a : Fin 4) : V n :=
  if h : a.val < 3 then o ⟨a.val, by omega⟩ else none

private theorem baseOk {j : ℕ} (hj : 2 ≤ j) (a b : Fin 4) (h : a ≠ b) :
    row (j := j) 0 (baseF (by omega) a) (baseF (by omega) b) := by
  have hab : a.val ≠ b.val := fun e => h (Fin.ext e)
  simp only [row, ite_eq_left (show 0 < j by omega), Nat.mul_zero, Nat.zero_add, baseF]
  split_ifs <;> simp [o,W,rim,near,spoke] <;> omega

private def target {n : ℕ} : V n → Fin (2*n+1)
  | none => ⟨2*n, by omega⟩
  | some (false,a) => ⟨a.val, by omega⟩
  | some (true,a) => ⟨n+a.val, by omega⟩

private theorem nearMod {n a b : ℕ} (ha : a < n) (hb : b < n) (h : near n a b) :
    (a+1)%n = b ∨ (b+1)%n = a := by
  rcases h with h | h | ⟨rfl,h⟩ | ⟨rfl,h⟩
  · exact Or.inl (by rw [h, Nat.mod_eq_of_lt hb])
  · exact Or.inr (by rw [h, Nat.mod_eq_of_lt ha])
  · simp [h]
  · simp [h]


private theorem transport {α β : Type} (e : α ≃ β) {A B C : α → α → Prop}
    (h : Join A B C) : Join (fun u v => A (e.symm u) (e.symm v))
      (fun u v => B (e.symm u) (e.symm v)) (fun u v => C (e.symm u) (e.symm v)) := by
  obtain ⟨f,g,x,y,p,q,ha,hb,he,hf,hg,hc⟩ := h
  refine ⟨fun u => e (f (e.symm u)), fun u => e (g (e.symm u)), e x, e y, e p, e q,
    by simpa, by simpa, by simpa, ?_, ?_, by simpa⟩
  · intro u v h huv hvu
    simpa using hf _ _ h (by simpa [Equiv.symm_apply_eq] using huv)
      (by simpa [Equiv.symm_apply_eq] using hvu)
  · intro u v h huv hvu
    simpa using hg _ _ h (by simpa [Equiv.symm_apply_eq] using huv)
      (by simpa [Equiv.symm_apply_eq] using hvu)

private theorem solve : ∀ j : ℕ, 2 ≤ j →
  let n : ℕ := 2 * j + 1
  let M : Fin (2 * n + 1) → Fin (2 * n + 1) → Bool := fun (u v : Fin (2 * n + 1)) =>
      if (u.val < n ∧ v.val < n ∧ ((u.val + 1) % n = v.val ∨ (v.val + 1) % n = u.val)) ∨
        (u.val < n ∧ n ≤ v.val ∧ v.val < 2 * n ∧ ((u.val + 1) % n = v.val - n ∨ (v.val - n + 1) % n = u.val)) ∨
        (v.val < n ∧ n ≤ u.val ∧ u.val < 2 * n ∧ ((v.val + 1) % n = u.val - n ∨ (u.val - n + 1) % n = v.val)) ∨
        (u.val = 2 * n ∧ n ≤ v.val ∧ v.val < 2 * n) ∨ (v.val = 2 * n ∧ n ≤ u.val ∧ u.val < 2 * n) then true else false
  ∃ (len : ℕ) (sz : ℕ → ℕ) (G : (i : ℕ) → Fin (sz i) → Fin (sz i) → Bool) (kind : ℕ → Bool),
    0 < len ∧
    (∀ i, i < len → (∀ u v, G i u v = G i v u) ∧ (∀ u, G i u u = false)) ∧
    (∀ i, i < len → kind i = true → ∃ f : Fin 4 → Fin (sz i), ∀ a b, a ≠ b → G i (f a) (f b) = true) ∧
    (∀ i, i < len → kind i = false → ∃ i1 i2 : ℕ, i1 < i ∧ i2 < i ∧
      ∃ (f1 : Fin (sz i1) → Fin (sz i)) (f2 : Fin (sz i2) → Fin (sz i)) (x1 y1 : Fin (sz i1)) (x2 y2 : Fin (sz i2)),
        G i1 x1 y1 = true ∧ G i2 x2 y2 = true ∧ f1 x1 = f2 x2 ∧
        (∀ u v, G i1 u v = true → ¬ (u = x1 ∧ v = y1) → ¬ (u = y1 ∧ v = x1) → G i (f1 u) (f1 v) = true) ∧
        (∀ u v, G i2 u v = true → ¬ (u = x2 ∧ v = y2) → ¬ (u = y2 ∧ v = x2) → G i (f2 u) (f2 v) = true) ∧
        G i (f1 y1) (f2 y2) = true) ∧
    (∃ g : Fin (sz (len - 1)) → Fin (2 * n + 1), ∀ u v, G (len - 1) u v = true → M (g u) (g v) = true) ∧
    ((Finset.range len).filter (fun i => kind i = false)).card ≤ 7 * j - 8 ∧
    ((Finset.range len).filter (fun i => kind i = true)).card ≤ 3 * j - 2 := by
  classical
  intro j hj n M
  let len := j+n
  let size := Fintype.card (V n)
  let e := Fintype.equivFin (V n)
  let G (i : ℕ) (u v : Fin size) := decide (row (j := j) i (e.symm u) (e.symm v))
  refine ⟨len, fun _ => size, G, fun i => decide (i=0), by dsimp [len,n]; omega,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i _
    constructor
    · intro u v
      simp only [G, decide_eq_decide]
      unfold row
      split <;> exact ⟨symW _ _, symW _ _⟩
    · intro u
      simp only [G, decide_eq_false_iff_not]
      unfold row
      split <;> exact irrW (by omega) _
  · intro i _ hi
    have he : i=0 := of_decide_eq_true hi
    subst i
    refine ⟨fun a => e (baseF (by dsimp [n]; omega) a), ?_⟩
    intro a b hab
    simpa [G] using baseOk hj a b hab
  · intro i hl hi
    obtain ⟨p,q,hp,hq,h⟩ := rowJoin hj (i := i) (by
      have := of_decide_eq_false hi
      omega) hl
    obtain ⟨f,g,x,y,z,w,ha,hb,he,hf,hg,hc⟩ := transport e h
    exact ⟨p,q,hp,hq,f,g,x,y,z,w,decide_eq_true ha,decide_eq_true hb,he,
      fun u v h₁ h₂ h₃ => decide_eq_true (hf u v (of_decide_eq_true h₁) h₂ h₃),
      fun u v h₁ h₂ h₃ => decide_eq_true (hg u v (of_decide_eq_true h₁) h₂ h₃),
      decide_eq_true hc⟩
  · refine ⟨fun u => target (e.symm u), ?_⟩
    intro u v h
    have hr := of_decide_eq_true h
    change row (j := j) (len-1) (e.symm u) (e.symm v) at hr
    rw [row, ite_eq_right (by dsimp [len,n]; omega), show len-1+1-j=n by dsimp [len,n]; omega] at hr
    change M (target (e.symm u)) (target (e.symm v)) = true
    generalize e.symm u = x at hr ⊢
    generalize e.symm v = y at hr ⊢
    rcases x with _ | ⟨s,a⟩ <;> rcases y with _ | ⟨r,b⟩
    · exact hr.elim
    · cases r <;> simp_all [W,spoke,M,target] <;> omega
    · cases s <;> simp_all [W,spoke,M,target] <;> omega
    · have hm := nearMod a.isLt b.isLt hr.2.2.1
      cases s <;> cases r <;> simp_all [W,rim,M,target] <;> omega
  · have hs : ((Finset.range len).filter (fun i => decide (i=0) = false)) ⊆ Finset.Ico 1 len := by
      intro i hi
      simp at hi ⊢
      omega
    have := Finset.card_le_card hs
    rw [Nat.card_Ico] at this
    exact this.trans (by dsimp [len,n]; omega)
  · have hs : ((Finset.range len).filter (fun i => decide (i=0) = true)) ⊆ {0} := by simp
    have := Finset.card_le_card hs
    simp only [Finset.card_singleton] at this
    exact this.trans (by omega)

end PEqualNP.Outside.L_lib_25539

theorem PEqualNP.Outside.L_lib_25539 : ∀ j : ℕ, 2 ≤ j →
  let n : ℕ := 2 * j + 1
  let M : Fin (2 * n + 1) → Fin (2 * n + 1) → Bool := fun (u v : Fin (2 * n + 1)) =>
      if (u.val < n ∧ v.val < n ∧ ((u.val + 1) % n = v.val ∨ (v.val + 1) % n = u.val)) ∨
        (u.val < n ∧ n ≤ v.val ∧ v.val < 2 * n ∧ ((u.val + 1) % n = v.val - n ∨ (v.val - n + 1) % n = u.val)) ∨
        (v.val < n ∧ n ≤ u.val ∧ u.val < 2 * n ∧ ((v.val + 1) % n = u.val - n ∨ (u.val - n + 1) % n = v.val)) ∨
        (u.val = 2 * n ∧ n ≤ v.val ∧ v.val < 2 * n) ∨ (v.val = 2 * n ∧ n ≤ u.val ∧ u.val < 2 * n) then true else false
  ∃ (len : ℕ) (sz : ℕ → ℕ) (G : (i : ℕ) → Fin (sz i) → Fin (sz i) → Bool) (kind : ℕ → Bool),
    0 < len ∧
    (∀ i, i < len → (∀ u v, G i u v = G i v u) ∧ (∀ u, G i u u = false)) ∧
    (∀ i, i < len → kind i = true → ∃ f : Fin 4 → Fin (sz i), ∀ a b, a ≠ b → G i (f a) (f b) = true) ∧
    (∀ i, i < len → kind i = false → ∃ i1 i2 : ℕ, i1 < i ∧ i2 < i ∧
      ∃ (f1 : Fin (sz i1) → Fin (sz i)) (f2 : Fin (sz i2) → Fin (sz i)) (x1 y1 : Fin (sz i1)) (x2 y2 : Fin (sz i2)),
        G i1 x1 y1 = true ∧ G i2 x2 y2 = true ∧ f1 x1 = f2 x2 ∧
        (∀ u v, G i1 u v = true → ¬ (u = x1 ∧ v = y1) → ¬ (u = y1 ∧ v = x1) → G i (f1 u) (f1 v) = true) ∧
        (∀ u v, G i2 u v = true → ¬ (u = x2 ∧ v = y2) → ¬ (u = y2 ∧ v = x2) → G i (f2 u) (f2 v) = true) ∧
        G i (f1 y1) (f2 y2) = true) ∧
    (∃ g : Fin (sz (len - 1)) → Fin (2 * n + 1), ∀ u v, G (len - 1) u v = true → M (g u) (g v) = true) ∧
    ((Finset.range len).filter (fun i => kind i = false)).card ≤ 7 * j - 8 ∧
    ((Finset.range len).filter (fun i => kind i = true)).card ≤ 3 * j - 2 := by
  exact PEqualNP.Outside.L_lib_25539.solve
