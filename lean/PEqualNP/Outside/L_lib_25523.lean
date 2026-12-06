import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25523

private def step {V : Type} (o : V → V → Bool) (u v : V) : ℤ := if o u v then 1 else -1

private def total {V : Type} (s : V → V → ℤ) (w : Nat → V) (k : Nat) :=
  ∑ i ∈ Finset.range k, s (w i) (w (i+1))

private theorem forward {V : Type} (col : V → Fin 3) (adj : V → V → Bool)
    (hc : ∀ u v, adj u v = true → col u ≠ col v) :
    ∃ o : V → V → Bool, (∀ u v, adj u v = true → (o u v = true ↔ o v u = false)) ∧
      ∀ L (w : Nat → V), w L = w 0 → (∀ i < L, adj (w i) (w (i+1)) = true) →
        total (step o) w L % 3 = 0 := by
  let c (x : V) := ((col x).val : ℤ)
  let o (u v : V) := decide ((c v - c u) % 3 = 1)
  have hd (u v : V) (h : adj u v = true) : c u ≠ c v := by
    intro he
    exact hc u v h (Fin.ext (by dsimp [c] at he; exact_mod_cast he))
  refine ⟨o,?_,?_⟩
  · intro u v h
    have hu := (col u).isLt
    have hv := (col v).isLt
    have he := hd u v h
    simp only [o,decide_eq_true_eq,decide_eq_false_iff_not]
    dsimp [c] at *
    omega
  · intro L w he ha
    have hsum (k) (hk : k ≤ L) :
        total (step o) w k % 3 = (c (w k) - c (w 0)) % 3 := by
      induction k with
      | zero => simp [total]
      | succ k ih =>
        have hi := ih (by omega)
        have hdif := hd _ _ (ha k (by omega))
        have hu := (col (w k)).isLt
        have hv := (col (w (k+1))).isLt
        rw [total,Finset.sum_range_succ]
        change (total (step o) w k + step o (w k) (w (k+1))) % 3 = _
        have hs : step o (w k) (w (k+1)) ≡ c (w (k+1)) - c (w k) [ZMOD 3] := by
          simp only [step,o,decide_eq_true_eq,Int.ModEq]
          split <;> dsimp [c] at * <;> omega
        have hh := Int.ModEq.add (show total (step o) w k ≡ c (w k) - c (w 0) [ZMOD 3] from hi) hs
        rwa [show c (w k) - c (w 0) + (c (w (k+1)) - c (w k)) = c (w (k+1)) - c (w 0) by ring] at hh
    simpa [he] using hsum L le_rfl

private theorem total_add {V : Type} (s : V → V → ℤ) (w : Nat → V) (i k : Nat) :
    total s w (i+k) = total s w i + total s (fun h => w (i+h)) k := by
  simp [total,Finset.sum_range_add,Nat.add_assoc]

private theorem total_congr {V : Type} (s : V → V → ℤ) {v w : Nat → V} {k : Nat}
    (h : ∀ i ≤ k, v i = w i) : total s v k = total s w k := by
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [h i (by omega),h (i+1) (by omega)]

private theorem closed {V : Type} (A : V → V → Prop) (s : V → V → ℤ)
    (hl : ∀ v, ¬A v v) (hs : ∀ u v, A u v → s u v = -s v u)
    (hcycle : ∀ L (w : Nat → V), 3 ≤ L → w L = w 0 →
      (∀ i j, i < L → j < L → w i = w j → i = j) →
      (∀ i < L, A (w i) (w (i+1))) → total s w L % 3 = 0)
    (L : Nat) (w : Nat → V) (he : w L = w 0)
    (ha : ∀ i < L, A (w i) (w (i+1))) : total s w L % 3 = 0 := by
  induction L using Nat.strong_induction_on generalizing w with
  | ind L ih =>
    by_cases hL : 3 ≤ L
    · by_cases hj : ∀ i j, i < j → j < L → w i ≠ w j
      · apply hcycle L w hL he _ ha
        intro i j hi hj' e
        rcases lt_trichotomy i j with h | h | h
        · exact (hj i j h hj' e).elim
        · exact h
        · exact (hj j i h hi e.symm).elim
      · push Not at hj
        obtain ⟨i,j,hij,hj,eqv⟩ := hj
        obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hij.le
        obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hj.le
        let v (k : Nat) := if k < i then w k else w (d+k)
        have left (k) (hk : k ≤ i) : v k = w k := by
          by_cases hh : k < i
          · simp [v,hh]
          · have : k = i := by omega
            subst k
            simpa [v,Nat.add_comm] using eqv.symm
        have right (k) (hk : i ≤ k) : v k = w (d+k) := by simp [v,show ¬ k < i by omega]
        have hmid := ih d (by omega) (fun k => w (i+k)) (by simpa using eqv.symm)
          (fun k hk => by simpa [Nat.add_assoc] using ha (i+k) (by omega))
        have hrest := ih (i+b) (by omega) v (by
          rw [right _ (by omega),left _ (by omega),show d+(i+b) = i+d+b by omega]; exact he)
          (by
            intro k hk
            by_cases hki : k < i
            · rw [left _ (by omega),left _ (by omega)]
              exact ha _ (by omega)
            · rw [right _ (by omega),right _ (by omega)]
              exact ha _ (by omega))
        have hh : total s v (i+b) = total s w i + total s (fun k => w (i+d+k)) b := by
          rw [total_add, total_congr s left]
          congr 1
          apply total_congr
          intro k _
          rw [right _ (by omega),show d+(i+k) = i+d+k by omega]
        rw [hh] at hrest
        rw [total_add s w (i+d) b,total_add s w i d]
        omega
    · interval_cases L
      · simp [total]
      · exact (hl _ (he ▸ ha 0 (by decide))).elim
      · have h := hs _ _ (ha 0 (by decide))
        simp [total,Finset.sum_range_succ,he,h]

private def weight {V : Type} {G : SimpleGraph V} (s : V → V → ℤ) {u v : V} :
    G.Walk u v → ℤ
  | .nil => 0
  | .cons (u := x) (v := y) _ p => s x y + weight s p

private theorem weight_total {V : Type} {G : SimpleGraph V} (s : V → V → ℤ)
    {u v : V} (p : G.Walk u v) : weight s p = total s p.getVert p.length := by
  induction p with
  | nil => simp [total,weight]
  | cons h p ih =>
    simp [weight,total,Finset.sum_range_succ',ih,Int.add_comm]

private theorem weight_append {V : Type} {G : SimpleGraph V} (s : V → V → ℤ)
    {u v z : V} (p : G.Walk u v) (q : G.Walk v z) :
    weight s (p.append q) = weight s p + weight s q := by
  induction p with
  | nil => simp [weight]
  | cons h p ih => simp [weight,ih,Int.add_assoc]

private theorem weight_rev {V : Type} {G : SimpleGraph V} (s : V → V → ℤ)
    (hs : ∀ u v, G.Adj u v → s u v = -s v u) {u v : V} (p : G.Walk u v) :
    weight s p.reverse = -weight s p := by
  induction p with
  | nil => simp [weight]
  | cons h p ih =>
    rw [SimpleGraph.Walk.reverse_cons,weight_append,ih]
    simp only [weight]
    have hh := hs _ _ h
    omega

private theorem potential {V : Type} (G : SimpleGraph V) (s : V → V → ℤ)
    (hs : ∀ u v, G.Adj u v → s u v = -s v u)
    (hc : ∀ u (p : G.Walk u u), weight s p % 3 = 0) :
    ∃ col : V → Fin 3, ∀ u v, G.Adj u v → (col u = col v → s u v % 3 = 0) := by
  classical
  let R : Setoid V := {
    r := fun x y => Nonempty (G.Walk x y)
    iseqv := ⟨fun _ => ⟨.nil⟩, fun ⟨p⟩ => ⟨p.reverse⟩, fun ⟨p⟩ ⟨q⟩ => ⟨p.append q⟩⟩ }
  let c (x : V) := Quotient.mk R x
  have path (x : V) : Nonempty (G.Walk (c x).out x) := Quotient.exact (Quotient.out_eq (c x))
  let p (x : V) := (path x).some
  let col (x : V) : Fin 3 := ⟨(weight s (p x) % 3).toNat, by omega⟩
  refine ⟨col,?_⟩
  intro u v huv he
  have valEq := congrArg Fin.val he
  change (weight s (p u) % 3).toNat = (weight s (p v) % 3).toNat at valEq
  have modEq : weight s (p u) % 3 = weight s (p v) % 3 := by omega
  have same : c u = c v := Quotient.sound (show Nonempty (G.Walk u v) from ⟨huv.toWalk⟩)
  have cmp {x y : V} (q : G.Walk x u) (t : G.Walk y v) (e : x = y)
      (h : weight s q % 3 = weight s t % 3) : s u v % 3 = 0 := by
    subst y
    have hloop := hc x (q.append (.cons huv t.reverse))
    rw [weight_append,weight,weight_rev s hs] at hloop
    omega
  exact cmp (p u) (p v) (congrArg Quotient.out same) modEq

private theorem backward {V : Type} (adj : V → V → Bool)
    (sym : ∀ u v, adj u v = adj v u) (loop : ∀ u, adj u u = false) (o : V → V → Bool)
    (ori : ∀ u v, adj u v = true → (o u v = true ↔ o v u = false))
    (hc : ∀ L (w : Nat → V), 3 ≤ L → w L = w 0 →
      (∀ i j, i < L → j < L → w i = w j → i = j) →
      (∀ i < L, adj (w i) (w (i+1)) = true) → total (step o) w L % 3 = 0) :
    ∃ col : V → Fin 3, ∀ u v, adj u v = true → col u ≠ col v := by
  let G : SimpleGraph V := {
    Adj := fun u v => adj u v = true
    symm := ⟨fun {u v} h => (sym u v) ▸ h⟩
    loopless := ⟨fun u h => by simp [loop u] at h⟩ }
  have hs (u v) (h : G.Adj u v) : step o u v = -step o v u := by
    have ho := ori u v h
    cases h1 : o u v <;> cases h2 : o v u <;> simp_all [step]
  have hw (u) (p : G.Walk u u) : weight (step o) p % 3 = 0 := by
    rw [weight_total]
    apply closed G.Adj (step o) (fun v => G.loopless.irrefl v) hs hc
    · simp
    · exact fun _ h => p.adj_getVert_succ h
  obtain ⟨col,hcol⟩ := potential G (step o) hs hw
  refine ⟨col,?_⟩
  intro u v h he
  have hh := hcol u v h he
  cases h1 : o u v <;> simp [step,h1] at hh

end PEqualNP.Outside.L_lib_25523

theorem PEqualNP.Outside.L_lib_25523 : ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
  (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
  ((∃ col : Fin n → Fin 3, ∀ u v, adj u v = true → col u ≠ col v) ↔
    ∃ o : Fin n → Fin n → Bool,
      (∀ u v, adj u v = true → (o u v = true ↔ o v u = false)) ∧
      ∀ (L : ℕ) (w : ℕ → Fin n), 3 ≤ L → w L = w 0 →
        (∀ i j : ℕ, i < L → j < L → w i = w j → i = j) →
        (∀ i : ℕ, i < L → adj (w i) (w (i + 1)) = true) →
        (∑ i ∈ Finset.range L, (if o (w i) (w (i + 1)) = true then (1 : ℤ) else -1)) % 3 = 0) := by
  intro n adj sym loop
  constructor
  · rintro ⟨col,h⟩
    obtain ⟨o,ho,hc⟩ := PEqualNP.Outside.L_lib_25523.forward col adj h
    exact ⟨o,ho,fun L w _ he _ ha => hc L w he ha⟩
  · rintro ⟨o,ho,hc⟩
    exact PEqualNP.Outside.L_lib_25523.backward adj sym loop o ho hc
