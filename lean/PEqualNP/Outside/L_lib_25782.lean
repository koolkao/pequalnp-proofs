import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25782

private abbrev K := ZMod 2

private theorem nullBound {I J : Type} [Fintype I] (L : (I → K) →ₗ[K] (J → K))
    (h : ∀ x ∈ L.ker, ∀ i j, x i = x j) : Module.finrank K L.ker ≤ 1 := by
  classical
  cases isEmpty_or_nonempty I with
  | inl he =>
    have hh := L.finrank_range_add_finrank_ker
    rw [Module.finrank_pi, Fintype.card_eq_zero] at hh
    omega
  | inr he =>
    let i := Classical.choice he
    let f : L.ker →ₗ[K] K := (LinearMap.proj i).comp L.ker.subtype
    have hf : Function.Injective f := by
      intro x y hxy
      change x.val i = y.val i at hxy
      exact Subtype.ext (funext fun j => (h x x.property j i).trans
        (hxy.trans (h y y.property i j)))
    simpa using LinearMap.finrank_le_finrank_of_injective hf

private theorem exactSpace {V E B : Type} [Fintype V] [Fintype E] [Fintype B]
    (D : (V → K) →ₗ[K] (E → K)) (M : Matrix B E K)
    (hd : ∀ x ∈ D.ker, ∀ i j, x i = x j)
    (hm : ∀ x ∈ M.transpose.mulVecLin.ker, ∀ i j, x i = x j)
    (hz : D.range ≤ M.mulVecLin.ker)
    (hc : Fintype.card V + Fintype.card B = Fintype.card E + 2) :
    D.range = M.mulVecLin.ker := by
  apply Submodule.eq_of_le_of_finrank_le hz
  have d := D.finrank_range_add_finrank_ker
  have t := M.transpose.mulVecLin.finrank_range_add_finrank_ker
  have r := M.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at d t r
  change M.transpose.rank + _ = _ at t
  change M.rank + _ = _ at r
  rw [Matrix.rank_transpose] at t
  have := nullBound D hd
  have := nullBound M.transpose.mulVecLin hm
  omega

private abbrev Corn {m : ℕ} (l : ℕ → ℕ) := (c : Fin m) × Fin (l c)

private theorem cornExt {m : ℕ} {l : ℕ → ℕ} {x y : Corn (m := m) l}
    (h : x.1.val = y.1.val) (k : x.2.val = y.2.val) : x = y := by
  obtain ⟨c,p⟩ := x
  obtain ⟨d,q⟩ := y
  have hh : c = d := Fin.ext h
  subst d
  congr 1
  exact Fin.ext k

private def mat {m f : ℕ} {l s : ℕ → ℕ}
    (d : Corn (m := f) s ≃ Corn (m := m) l) :
    Matrix (Fin m ⊕ Fin f) (Corn (m := m) l) K :=
  fun i e => match i with
  | Sum.inl c => if e.1 = c then 1 else 0
  | Sum.inr a => if (d.symm e).1 = a then 1 else 0

private theorem matT {m f : ℕ} {l s : ℕ → ℕ}
    (d : Corn (m := f) s ≃ Corn (m := m) l)
    (x : Fin m ⊕ Fin f → K) (e : Corn (m := m) l) :
    (mat d).transpose.mulVecLin x e = x (.inl e.1) + x (.inr (d.symm e).1) := by
  classical
  change (∑ i, mat d i e * x i) = _
  simp [Fintype.sum_sum_type, mat, ite_mul]

private theorem groupSum {m : ℕ} {l : ℕ → ℕ} (x : Corn (m := m) l → K) (c : Fin m) :
    (∑ e : Corn (m := m) l, (if e.1 = c then (1 : K) else 0) * x e) =
    ∑ p, x ⟨c,p⟩ := by
  classical
  rw [Fintype.sum_sigma]
  simp [ite_mul, Finset.sum_ite_irrel]

private theorem matL {m f : ℕ} {l s : ℕ → ℕ}
    (d : Corn (m := f) s ≃ Corn (m := m) l) (x : Corn (m := m) l → K) (c : Fin m) :
    (mat d).mulVecLin x (.inl c) = ∑ p, x ⟨c,p⟩ := groupSum x c

private theorem matR {m f : ℕ} {l s : ℕ → ℕ}
    (d : Corn (m := f) s ≃ Corn (m := m) l) (x : Corn (m := m) l → K) (a : Fin f) :
    (mat d).mulVecLin x (.inr a) = ∑ t, x (d ⟨a,t⟩) := by
  change (∑ e, (if (d.symm e).1 = a then (1 : K) else 0) * x e) = _
  rw [← d.sum_comp]
  simpa using groupSum (fun e => x (d e)) a

private def grad {V E : Type} (u v : E → V) : (V → K) →ₗ[K] (E → K) where
  toFun x e := x (u e) + x (v e)
  map_add' x y := by ext e; simp; abel
  map_smul' k x := by ext e; simp [mul_add]

private theorem rotSum (n : ℕ) (x : ℕ → K) :
    (∑ i : Fin n, (x i + x ((i.val + 1) % n))) = 0 := by
  have hh (i : Fin n) : (finRotate n i).val = (i.val + 1) % n := by
    cases n with
    | zero => exact i.elim0
    | succ n =>
      rw [finRotate_apply, Fin.val_add]
      simp [Nat.add_mod_mod]
  simp_rw [← hh]
  rw [Finset.sum_add_distrib, Equiv.sum_comp (finRotate n) (fun i => x i.val), CharTwo.add_self_eq_zero]

private def bit (b : Bool) : K := if b then 1 else 0

private def unbit (x : K) : Bool := decide (x = 1)

private theorem bit_unbit : ∀ x : K, bit (unbit x) = x := by decide

private theorem unbit_inj {x y : K} (h : unbit x = unbit y) : x = y := by
  simpa only [bit_unbit] using congrArg bit h

private theorem bit_inj : Function.Injective bit := by decide

private theorem bit_ne (a b : Bool) : bit (a != b) = bit a + bit b := by
  cases a <;> cases b <;> decide

private def sign (x : ℕ) := bit (x % 2 == 1)

private theorem sameBit (x y : ℕ) :
    (if x % 2 = y % 2 then (1 : K) else 0) = 1 + sign x + sign y := by
  unfold sign
  rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with h | h <;>
    rcases (show y % 2 = 0 ∨ y % 2 = 1 by omega) with k | k <;> rw [h,k] <;> decide

private theorem twoEq (a b : K) : (if a = b then (1 : K) else 0) = 1 + a + b := by
  revert a b
  decide

private def mark (l k p : ℕ) : K := if l = 3 ∧ k = p then 1 else 0

private theorem chooseMark {l : ℕ} (hl : l = 2 ∨ l = 3) (b : ℕ → K)
    (hn : ∃ p < l, ∃ q < l, b p ≠ b q) :
    ∃ k < 3, ∀ p < l, mark l k p = 1 + b p + b ((p + 1) % l) := by
  have tab : ∀ b : Fin l → K, (∃ p q, b p ≠ b q) → ∃ k : Fin 3, ∀ p : Fin l,
      mark l k p = 1 + b p + b ⟨(p.val + 1) % l, Nat.mod_lt _ (Fin.pos p)⟩ := by
    rcases hl with rfl | rfl <;> decide
  obtain ⟨p,hp,q,hq,hne⟩ := hn
  obtain ⟨k,hk⟩ := tab (fun i => b i) ⟨⟨p,hp⟩,⟨q,hq⟩,hne⟩
  exact ⟨k,k.isLt,fun i hi => hk ⟨i,hi⟩⟩

private theorem markSum {l k : ℕ} (hl : l = 2 ∨ l = 3) (hk : k < 3) :
    (∑ p : Fin l, (mark l k p + 1)) = 0 := by
  rcases hl with rfl | rfl <;> interval_cases k <;> decide

private theorem offMark {l k : ℕ} (hl : l = 2 ∨ l = 3) (hk : k < 3) :
    ∃ p < l, mark l k p = 0 := by
  rcases hl with rfl | rfl <;> interval_cases k <;> first
    | exact ⟨0, by decide, by decide⟩
    | exact ⟨1, by decide, by decide⟩

private theorem parity {s : ℕ} (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q] :
    ((∑ t ∈ Finset.range s, if P t then 1 else 0) % 2 =
     (∑ t ∈ Finset.range s, if Q t then 1 else 0) % 2) ↔
    (∑ t : Fin s, ((if P t then (1 : K) else 0) + (if Q t then 1 else 0))) = 0 := by
  rw [Finset.sum_add_distrib, CharTwo.add_eq_zero]
  change Nat.ModEq 2 _ _ ↔ _
  rw [← ZMod.natCast_eq_natCast_iff]
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [Fin.sum_univ_eq_sum_range (fun i => if P i then (1 : K) else 0),
    Fin.sum_univ_eq_sum_range (fun i => if Q i then (1 : K) else 0)]

private theorem along {l : ℕ} (x : ℕ → K)
    (h : ∀ p < l, x p = x ((p + 1) % l)) : ∀ p < l, x p = x 0 := by
  intro p
  induction p with
  | zero => simp
  | succ p ih =>
    intro hp
    have he := h p (by omega)
    rw [Nat.mod_eq_of_lt hp] at he
    exact he.symm.trans (ih (by omega))

private theorem liftGrad (m n f : ℕ) (l s : ℕ → ℕ) (w k i : ℕ → ℕ → ℕ)
    (hl : ∀ c < m, 0 < l c)
    (hw : ∀ c < m, ∀ p < l c, w c p < n)
    (ho : ∀ v < n, ∃ c < m, ∃ p < l c, w c p = v)
    (hs : ∀ a < f, 0 < s a)
    (hk : ∀ a < f, ∀ t < s a, k a t < m ∧ i a t < l (k a t))
    (ht : ∀ a < f, ∀ t < s a, w (k a t) ((i a t + 1) % l (k a t)) =
      w (k a ((t + 1) % s a)) (i a ((t + 1) % s a)))
    (hc : ∀ c < m, ∀ p < l c, ∃ a < f, ∃ t < s a, k a t = c ∧ i a t = p)
    (hu : ∀ a < f, ∀ t < s a, ∀ b < f, ∀ u < s b,
      k a t = k b u → i a t = i b u → a = b ∧ t = u)
    (hg : ∀ g : ℕ → ℕ → Bool,
      (∀ a < f, ∀ t < s a, g (k a t) ((i a t + 1) % l (k a t)) =
        g (k a ((t + 1) % s a)) (i a ((t + 1) % s a))) →
      ∀ c < m, ∀ p < l c, ∀ d < m, ∀ q < l d, w c p = w d q → g c p = g d q)
    (hn : ∀ g : ℕ → Bool,
      (∀ c < m, ∀ p < l c, g (w c p) = g (w c 0)) → ∀ v < n, g v = g 0)
    (he : m + n + f = (∑ c ∈ Finset.range m, l c) + 2)
    (z : ℕ → ℕ → K)
    (zc : ∀ c < m, (∑ p : Fin (l c), z c p) = 0)
    (zf : ∀ a < f, (∑ t : Fin (s a), z (k a t) (i a t)) = 0) :
    ∃ A : ℕ → K, ∀ c < m, ∀ p < l c, A (w c p) + A (w c ((p + 1) % l c)) = z c p := by
  classical
  let mapE (e : Corn (m := f) s) : Corn (m := m) l :=
    ⟨⟨k e.1 e.2, (hk _ e.1.isLt _ e.2.isLt).1⟩, ⟨i e.1 e.2, (hk _ e.1.isLt _ e.2.isLt).2⟩⟩
  have hb : Function.Bijective mapE := by
    constructor
    · intro x y h
      have hh := hu _ x.1.isLt _ x.2.isLt _ y.1.isLt _ y.2.isLt
        (congrArg (fun e => e.1.val) h) (congrArg (fun e => e.2.val) h)
      exact cornExt hh.1 hh.2
    · intro e
      obtain ⟨a,ha,t,ht',h1,h2⟩ := hc _ e.1.isLt _ e.2.isLt
      exact ⟨⟨⟨a,ha⟩,⟨t,ht'⟩⟩, cornExt h1 h2⟩
  let d := Equiv.ofBijective mapE hb
  let u (e : Corn (m := m) l) : Fin n := ⟨w e.1 e.2, hw _ e.1.isLt _ e.2.isLt⟩
  let v (e : Corn (m := m) l) : Fin n :=
    ⟨w e.1 ((e.2.val + 1) % l e.1), hw _ e.1.isLt _ (Nat.mod_lt _ (hl _ e.1.isLt))⟩
  let D := grad u v
  have conn (g : ℕ → K) (h : ∀ c < m, ∀ p < l c, g (w c p) = g (w c 0)) (v' : ℕ) (hv : v' < n) :
      g v' = g 0 := unbit_inj (hn (fun j => unbit (g j))
        (fun c hc' p hp => congrArg unbit (h c hc' p hp)) v' hv)
  have hd : ∀ x ∈ D.ker, ∀ a b, x a = x b := by
    intro x hx
    let g (j : ℕ) := if h : j < n then x ⟨j,h⟩ else 0
    have hh (c : ℕ) (hmc : c < m) : ∀ p < l c, g (w c p) = g (w c 0) := by
      apply along
      intro p hp
      have h := congrFun (LinearMap.mem_ker.mp hx) (⟨⟨c,hmc⟩,⟨p,hp⟩⟩ : Corn l)
      apply CharTwo.add_eq_zero.mp
      simp only [g, dite_eq_left (hw c hmc p hp), dite_eq_left (hw c hmc _ (Nat.mod_lt _ (hl c hmc)))]
      exact h
    intro a b
    simpa [g] using (conn g hh a a.isLt).trans (conn g hh b b.isLt).symm
  have hm : ∀ x ∈ (mat d).transpose.mulVecLin.ker, ∀ a b, x a = x b := by
    intro x hx
    let C (c : ℕ) := if h : c < m then x (.inl ⟨c,h⟩) else 0
    let F (a : ℕ) := if h : a < f then x (.inr ⟨a,h⟩) else 0
    have inc (a : ℕ) (ha : a < f) (t : ℕ) (htt : t < s a) : C (k a t) = F a := by
      let e : Corn (m := f) s := ⟨⟨a,ha⟩,⟨t,htt⟩⟩
      have hh := congrFun (LinearMap.mem_ker.mp hx) (d e)
      rw [matT, d.symm_apply_apply] at hh
      simp only [C,F,dite_eq_left (hk a ha t htt).1,dite_eq_left ha]
      exact CharTwo.add_eq_zero.mp hh
    have agree := hg (fun c _ => unbit (C c)) (fun a ha t htt =>
      congrArg unbit ((inc a ha t htt).trans (inc a ha _ (Nat.mod_lt _ (hs a ha))).symm))
    let g (j : ℕ) := if h : j < n then C (Classical.choose (ho j h)) else 0
    have occ (c : ℕ) (hmc : c < m) (p : ℕ) (hp : p < l c) : g (w c p) = C c := by
      have h := hw c hmc p hp
      dsimp only [g]
      rw [dite_eq_left h]
      obtain ⟨hcm,q,hq,hv⟩ := Classical.choose_spec (ho (w c p) h)
      exact unbit_inj (agree _ hcm q hq c hmc p hp hv)
    have allC (c : Fin m) : x (.inl c) = g 0 := by
      have h0 := hl c c.isLt
      have hh := (occ c c.isLt 0 h0).symm.trans (conn g (fun b hmb p hp =>
        (occ b hmb p hp).trans (occ b hmb 0 (hl b hmb)).symm) _ (hw c c.isLt 0 h0))
      simpa [C] using hh
    have allX (j : Fin m ⊕ Fin f) : x j = g 0 := by
      cases j with
      | inl c => exact allC c
      | inr a =>
        have h0 := hs a a.isLt
        have hh := inc a a.isLt 0 h0
        have hh' := allC ⟨k a 0,(hk a a.isLt 0 h0).1⟩
        simp only [F,C,dite_eq_left a.isLt,dite_eq_left (hk a a.isLt 0 h0).1] at hh
        exact hh.symm.trans hh'
    exact fun a b => (allX a).trans (allX b).symm
  have hz : D.range ≤ (mat d).mulVecLin.ker := by
    rintro _ ⟨x,rfl⟩
    let g (j : ℕ) := if h : j < n then x ⟨j,h⟩ else 0
    have edge (e : Corn (m := m) l) :
        D x e = g (w e.1 e.2) + g (w e.1 ((e.2.val + 1) % l e.1)) := by
      simp only [g, dite_eq_left (hw _ e.1.isLt _ e.2.isLt),
        dite_eq_left (hw _ e.1.isLt _ (Nat.mod_lt _ (hl _ e.1.isLt)))]
      rfl
    apply LinearMap.mem_ker.mpr
    funext j
    cases j with
    | inl c =>
      rw [matL]
      simp_rw [edge]
      exact rotSum (l c) (fun p => g (w c p))
    | inr a =>
      rw [matR]
      change (∑ t : Fin (s a), D x (d ⟨a,t⟩)) = 0
      simp_rw [edge]
      change (∑ t : Fin (s a), (g (w (k a t) (i a t)) +
        g (w (k a t) ((i a t + 1) % l (k a t))))) = 0
      simp_rw [fun t : Fin (s a) => ht a a.isLt t t.isLt]
      exact rotSum (s a) (fun t => g (w (k a t) (i a t)))
  have hcard : Fintype.card (Fin n) + Fintype.card (Fin m ⊕ Fin f) =
      Fintype.card (Corn (m := m) l) + 2 := by
    simp only [Corn, Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma, Fin.sum_univ_eq_sum_range]
    omega
  have hspace := exactSpace D (mat d) hd hm hz hcard
  let Z (e : Corn (m := m) l) := z e.1 e.2
  have hZ : Z ∈ D.range := by
    rw [hspace, LinearMap.mem_ker]
    funext j
    cases j with
    | inl c => exact (matL d Z c).trans (zc c c.isLt)
    | inr a => exact (matR d Z a).trans (zf a a.isLt)
  obtain ⟨x,hx⟩ := hZ
  refine ⟨fun j => if h : j < n then x ⟨j,h⟩ else 0, ?_⟩
  intro c hmc p hp
  simp only [dite_eq_left (hw c hmc p hp), dite_eq_left (hw c hmc _ (Nat.mod_lt _ (hl c hmc)))]
  exact congrFun hx (⟨⟨c,hmc⟩,⟨p,hp⟩⟩ : Corn l)

private theorem edgeCalc : ∀ a b s t : K,
    (1 + (a + s) + (b + t)) + (1 + s + t) = a + b := by decide

private theorem diffCalc : ∀ a b s t : K,
    a + b = 1 + s + t → a + s ≠ b + t := by decide

end PEqualNP.Outside.L_lib_25782

theorem PEqualNP.Outside.L_lib_25782 : ∀ (Cl : List (List ℕ)) (n : ℕ) (Fa : List (List (List ℕ))),
  let m : ℕ := Cl.length
  let len : ℕ → ℕ := fun c => (Cl.getD c []).length
  let lit : ℕ → ℕ → ℕ := fun c p => (Cl.getD c []).getD p 0
  let nae : (ℕ → Bool) → ℕ → Prop := fun A c =>
    ∃ p : ℕ, p < len c ∧ ∃ q : ℕ, q < len c ∧
      (A (lit c p / 2) != (lit c p % 2 == 1)) ≠ (A (lit c q / 2) != (lit c q % 2 == 1))
  let fl : ℕ → ℕ := fun a => (Fa.getD a []).length
  let fk : ℕ → ℕ → ℕ := fun a t => ((Fa.getD a []).getD t []).getD 0 0
  let fi : ℕ → ℕ → ℕ := fun a t => ((Fa.getD a []).getD t []).getD 1 0
  let fj : ℕ → ℕ → ℕ := fun a t => ((Fa.getD a []).getD t []).getD 2 0
  let nx : ℕ → ℕ → ℕ := fun a t => (t + 1) % fl a
  let same : ℕ → ℕ := fun a =>
    ∑ t ∈ Finset.range (fl a), (if lit (fk a t) (fi a t) % 2 = lit (fk a t) (fj a t) % 2 then (1 : ℕ) else 0)
  (∀ c : ℕ, c < m → ((len c = 2 ∨ len c = 3) ∧
     (∀ p : ℕ, p < len c → (lit c p / 2 < n ∧ (∀ q : ℕ, q < p → lit c q / 2 ≠ lit c p / 2))))) →
  (∀ v : ℕ, v < n → ∃ c : ℕ, c < m ∧ ∃ p : ℕ, p < len c ∧ lit c p / 2 = v) →
  (∀ a : ℕ, a < Fa.length → (0 < fl a ∧ (∀ t : ℕ, t < fl a →
     (fk a t < m ∧ fi a t < len (fk a t) ∧ fj a t = (fi a t + 1) % len (fk a t) ∧
      lit (fk a t) (fj a t) / 2 = lit (fk a (nx a t)) (fi a (nx a t)) / 2)))) →
  (∀ c : ℕ, c < m → ∀ p : ℕ, p < len c → ∃ a : ℕ, a < Fa.length ∧ ∃ t : ℕ, t < fl a ∧ fk a t = c ∧ fi a t = p) →
  (∀ a : ℕ, a < Fa.length → ∀ t : ℕ, t < fl a → ∀ b : ℕ, b < Fa.length → ∀ s : ℕ, s < fl b →
     fk a t = fk b s → fi a t = fi b s → (a = b ∧ t = s)) →
  (∀ g : ℕ → ℕ → Bool,
     (∀ a : ℕ, a < Fa.length → ∀ t : ℕ, t < fl a → g (fk a t) (fj a t) = g (fk a (nx a t)) (fi a (nx a t))) →
     ∀ c : ℕ, c < m → ∀ p : ℕ, p < len c → ∀ d : ℕ, d < m → ∀ q : ℕ, q < len d →
       lit c p / 2 = lit d q / 2 → g c p = g d q) →
  (∀ f : ℕ → Bool,
     (∀ c : ℕ, c < m → ∀ p : ℕ, p < len c → f (lit c p / 2) = f (lit c 0 / 2)) →
     ∀ v : ℕ, v < n → f v = f 0) →
  (m + n + Fa.length = (∑ c ∈ Finset.range m, len c) + 2) →
  ((∃ A : ℕ → Bool, ∀ c : ℕ, c < m → nae A c) ↔
   (∃ pick : ℕ → ℕ, (∀ c : ℕ, c < m → pick c < 3) ∧
      (∀ a : ℕ, a < Fa.length →
        (∑ t ∈ Finset.range (fl a), (if len (fk a t) = 3 ∧ pick (fk a t) = fi a t then (1 : ℕ) else 0)) % 2 = same a % 2))) := by
  classical
  intro Cl n Fa m len lit nae fl fk fi fj nx same Hcl Ho Hfa Hcov Huniq Hgl Hconn HE
  clear_value m len lit fl fk fi fj
  let w (c p : ℕ) := lit c p / 2
  let next (c p : ℕ) := (p + 1) % len c
  have hl (c : ℕ) (hc : c < m) : 0 < len c := by rcases (Hcl c hc).1 with h | h <;> omega
  have jf (a : ℕ) (ha : a < Fa.length) (t : ℕ) (ht : t < fl a) :
      fj a t = next (fk a t) (fi a t) := ((Hfa a ha).2 t ht).2.2.1
  have wf (a : ℕ) (ha : a < Fa.length) (t : ℕ) (ht : t < fl a) :
      w (fk a t) (next (fk a t) (fi a t)) = w (fk a (nx a t)) (fi a (nx a t)) := by
    rw [← jf a ha t ht]
    exact ((Hfa a ha).2 t ht).2.2.2
  let z (pick : ℕ → ℕ) (c p : ℕ) := PEqualNP.Outside.L_lib_25782.mark (len c) (pick c) p +
    (if lit c p % 2 = lit c (next c p) % 2 then (1 : PEqualNP.Outside.L_lib_25782.K) else 0)
  have face (pick : ℕ → ℕ) (a : ℕ) (ha : a < Fa.length) :
      ((∑ t ∈ Finset.range (fl a), if len (fk a t) = 3 ∧ pick (fk a t) = fi a t then 1 else 0) % 2 = same a % 2) ↔
      (∑ t : Fin (fl a), z pick (fk a t) (fi a t)) = 0 := by
    dsimp only [same]
    rw [PEqualNP.Outside.L_lib_25782.parity]
    simp only [fun t : Fin (fl a) => jf a ha t t.isLt, z, PEqualNP.Outside.L_lib_25782.mark]
  constructor
  · rintro ⟨A,hA⟩
    let b (c p : ℕ) := PEqualNP.Outside.L_lib_25782.bit (A (w c p) != (lit c p % 2 == 1))
    have hb (c p : ℕ) : b c p = PEqualNP.Outside.L_lib_25782.bit (A (w c p)) + PEqualNP.Outside.L_lib_25782.sign (lit c p) := PEqualNP.Outside.L_lib_25782.bit_ne _ _
    have hchoice (c : ℕ) : ∃ k < 3, ∀ p < len c, c < m →
        PEqualNP.Outside.L_lib_25782.mark (len c) k p = 1 + b c p + b c (next c p) := by
      by_cases hc : c < m
      · obtain ⟨p,hp,q,hq,hne⟩ := hA c hc
        obtain ⟨k,hk,h⟩ := PEqualNP.Outside.L_lib_25782.chooseMark (Hcl c hc).1 (b c) ⟨p,hp,q,hq,fun he => hne (PEqualNP.Outside.L_lib_25782.bit_inj he)⟩
        exact ⟨k,hk,fun p hp _ => h p hp⟩
      · exact ⟨0, by decide, fun _ _ h => (hc h).elim⟩
    choose pick hp he using hchoice
    refine ⟨pick,fun c _ => hp c,fun a ha => (face pick a ha).mpr ?_⟩
    have hed (t : Fin (fl a)) : z pick (fk a t) (fi a t) =
        PEqualNP.Outside.L_lib_25782.bit (A (w (fk a t) (fi a t))) + PEqualNP.Outside.L_lib_25782.bit (A (w (fk a (nx a t)) (fi a (nx a t)))) := by
      obtain ⟨hc,hi,_⟩ := (Hfa a ha).2 t t.isLt
      dsimp only [z]
      rw [he _ _ hi hc, PEqualNP.Outside.L_lib_25782.sameBit, hb, hb, ← wf a ha t t.isLt]
      exact PEqualNP.Outside.L_lib_25782.edgeCalc _ _ _ _
    simp_rw [hed]
    exact PEqualNP.Outside.L_lib_25782.rotSum (fl a) (fun t => PEqualNP.Outside.L_lib_25782.bit (A (w (fk a t) (fi a t))))
  · rintro ⟨pick,hp,hface⟩
    have zc (c : ℕ) (hc : c < m) : (∑ p : Fin (len c), z pick c p) = 0 := by
      have eqn (p : Fin (len c)) : z pick c p =
          (PEqualNP.Outside.L_lib_25782.mark (len c) (pick c) p + 1) + (PEqualNP.Outside.L_lib_25782.sign (lit c p) + PEqualNP.Outside.L_lib_25782.sign (lit c (next c p))) := by
        dsimp only [z]
        rw [PEqualNP.Outside.L_lib_25782.sameBit]
        abel
      simp_rw [eqn]
      rw [Finset.sum_add_distrib, PEqualNP.Outside.L_lib_25782.markSum (Hcl c hc).1 (hp c hc), zero_add]
      exact PEqualNP.Outside.L_lib_25782.rotSum (len c) (fun p => PEqualNP.Outside.L_lib_25782.sign (lit c p))
    obtain ⟨A,hA⟩ := PEqualNP.Outside.L_lib_25782.liftGrad m n Fa.length len fl w fk fi hl
      (fun c hc p h => ((Hcl c hc).2 p h).1) Ho (fun a ha => (Hfa a ha).1)
      (fun a ha t ht => ⟨((Hfa a ha).2 t ht).1,((Hfa a ha).2 t ht).2.1⟩)
      wf Hcov Huniq (fun g h => Hgl g (fun a ha t ht => (jf a ha t ht).symm ▸ h a ha t ht))
      Hconn HE (z pick) zc (fun a ha => (face pick a ha).mp (hface a ha))
    refine ⟨fun v => PEqualNP.Outside.L_lib_25782.unbit (A v), ?_⟩
    intro c hc
    obtain ⟨p,hi,hm⟩ := PEqualNP.Outside.L_lib_25782.offMark (Hcl c hc).1 (hp c hc)
    refine ⟨p,hi,next c p,Nat.mod_lt _ (hl c hc),?_⟩
    intro he
    have h := congrArg PEqualNP.Outside.L_lib_25782.bit he
    simp only [PEqualNP.Outside.L_lib_25782.bit_ne, PEqualNP.Outside.L_lib_25782.bit_unbit] at h
    have hh := hA c hc p hi
    dsimp only [z] at hh
    rw [hm,zero_add,PEqualNP.Outside.L_lib_25782.sameBit] at hh
    exact PEqualNP.Outside.L_lib_25782.diffCalc _ _ _ _ hh h
