import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25536

variable {A : Type} {a : A → A → Bool} {w : A → A → ℤ}

private abbrev cost {k : ℕ} (f : A → A → ℤ) (p : Fin (k+1) → A) :=
  ∑ i : Fin k, f (p i.castSucc) (p i.succ)

private abbrev valid {k : ℕ} (g : A → A → Bool) (p : Fin (k+1) → A) :=
  ∀ i : Fin k, g (p i.castSucc) (p i.succ) = true

private def walks (g : A → A → Bool) (f : A → A → ℤ) (u v : A) : Set ℤ :=
  {z | ∃ (k : ℕ) (p : Fin (k+1) → A), p 0 = u ∧ p (Fin.last k) = v ∧ valid g p ∧ cost f p = z}

private lemma stay (u : A) : 0 ∈ walks a w u u :=
  ⟨0, fun _ => u, rfl, rfl, Fin.elim0, by simp [cost]⟩

private lemma step {u v t : A} {z : ℤ} (hz : z ∈ walks a w u v) (ht : a v t = true) :
    z + w v t ∈ walks a w u t := by
  obtain ⟨k,p,hp,hv,ha,rfl⟩ := hz
  let q : Fin (k+2) → A := Fin.snoc p t
  have hi (i : Fin (k+1)) : q i.castSucc = p i := Fin.snoc_castSucc .. 
  have hl : q (Fin.last (k+1)) = t := Fin.snoc_last ..
  refine ⟨k+1,q,(hi 0).trans hp,hl,?_,?_⟩
  · intro i
    induction i using Fin.lastCases with
    | last => simpa only [Fin.succ_last, hi, hl, hv] using ht
    | cast i => simpa only [Fin.succ_castSucc, hi] using ha i
  · unfold cost
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.succ_castSucc, Fin.succ_last, hi, hl, hv]

private lemma appendPath {u : A} {k : ℕ} (p : Fin (k+1) → A) (ha : valid a p)
    {z : ℤ} (hz : z ∈ walks a w u (p 0)) : z + cost w p ∈ walks a w u (p (Fin.last k)) := by
  induction k with
  | zero => simpa [cost] using hz
  | succ k ih =>
    let q : Fin (k+1) → A := fun i => p i.castSucc
    have hq : valid a q := fun i => ha i.castSucc
    have hh := step (ih q hq hz) (ha (Fin.last k))
    unfold cost
    rw [Fin.sum_univ_castSucc, ← add_assoc]
    exact hh

private lemma join {u v t : A} {x y : ℤ} (hx : x ∈ walks a w u v)
    (hy : y ∈ walks a w v t) : x+y ∈ walks a w u t := by
  obtain ⟨k,p,rfl,rfl,ha,rfl⟩ := hy
  exact appendPath p ha hx

private lemma reachable {u v : A} (hc : Relation.ReflTransGen (fun i j => a i j = true) u v) :
    (walks a w u v).Nonempty := by
  induction hc with
  | refl => exact ⟨0,stay _⟩
  | tail _ he ih =>
    obtain ⟨z,hz⟩ := ih
    exact ⟨_,step hz he⟩

private lemma telescope {k : ℕ} (f : A → ℤ) (p : Fin (k+1) → A) :
    cost (fun u v => f v - f u) p = f (p (Fin.last k)) - f (p 0) := by
  induction k with
  | zero => simp [cost]
  | succ k ih =>
    unfold cost
    rw [Fin.sum_univ_castSucc]
    have hh := ih (fun i => p i.castSucc)
    unfold cost at hh
    change _ + _ = _
    rw [show (∑ i : Fin k, (f (p i.castSucc.succ) - f (p i.castSucc.castSucc))) = _ from hh]
    simp only [Fin.succ_last, Fin.castSucc_zero]
    abel

private lemma colors (x y t : ℤ) (he : y-x+3*t = 1 ∨ y-x+3*t = -1) :
    (x : ZMod 3) ≠ (y : ZMod 3) ∧
    (if (y : ZMod 3) = (x : ZMod 3)+1 then (1 : ℤ) else -1) = y-x+3*t := by
  rcases he with h | h
  · have hc := congrArg (fun z : ℤ => (z : ZMod 3)) h
    norm_num at hc
    rw [show (3 : ZMod 3) = 0 by decide, zero_mul, add_zero] at hc
    have hs : (y : ZMod 3) = (x : ZMod 3)+1 := by linear_combination hc
    refine ⟨?_,by simp [hs,h]⟩
    intro heq
    rw [heq,sub_self] at hc
    exact zero_ne_one hc
  · have hc := congrArg (fun z : ℤ => (z : ZMod 3)) h
    norm_num at hc
    rw [show (3 : ZMod 3) = 0 by decide, zero_mul, add_zero] at hc
    constructor
    · intro heq
      rw [heq,sub_self] at hc
      exact (by decide : (0 : ZMod 3) ≠ -1) hc
    · suffices hn : (y : ZMod 3) ≠ (x : ZMod 3)+1 by simp [hn,h]
      intro hs
      rw [hs] at hc
      have hh : (1 : ZMod 3) = -1 := by linear_combination hc
      revert hh
      decide

private abbrev Tens {n : ℕ} (a : Fin n → Fin n → Bool) (h y : Fin n → Fin n → ℤ) :=
  (∀ u v, y v u = -y u v) ∧ (∀ u v, a u v = true → ¬(2 : ℤ) ∣ y u v) ∧
  ∀ k (p : Fin (k+1) → Fin n), valid a p → p 0 = p (Fin.last k) → cost y p = 3 * cost h p

private abbrev liftY {A : Type} (h : A → A → ℤ) (f : A → ℤ) (u v : A) :=
  f v - f u + 3*h u v

private lemma lifted {n : ℕ} {a : Fin n → Fin n → Bool} {h : Fin n → Fin n → ℤ}
    (ht : ∀ u v, h v u = -h u v) (f : Fin n → ℤ)
    (ho : ∀ u v, a u v = true → ¬ (2 : ℤ) ∣ liftY h f u v) : Tens a h (liftY h f) := by
  refine ⟨fun u v => ?_,ho,?_⟩
  · dsimp [liftY]
    rw [ht u v]
    ring
  · intro k p _ hl
    unfold cost liftY
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, show (∑ i : Fin k, (f (p i.succ) - f (p i.castSucc))) = _ from telescope f p,hl,sub_self,zero_add]

private lemma seed {n : ℕ} {a : Fin n → Fin n → Bool} {h : Fin n → Fin n → ℤ}
    (hc : ∀ u v, Relation.ReflTransGen (fun i j => a i j = true) u v)
    (hp : ∀ k (p : Fin (k+1) → Fin n), valid a p → p 0 = p (Fin.last k) → 2 ∣ (k : ℤ) - cost h p) :
    ∃ f : Fin n → ℤ, ∀ u v, a u v = true → ¬ (2 : ℤ) ∣ liftY h f u v := by
  cases n with
  | zero => exact ⟨Fin.elim0,fun u => u.elim0⟩
  | succ n =>
    let w (u v : Fin (n+1)) := 1 - 3*h u v
    have ev (z : ℤ) (hz : z ∈ walks a w 0 0) : 2 ∣ z := by
      obtain ⟨k,p,h0,hl,ha,rfl⟩ := hz
      have hh := hp k p ha (h0.trans hl.symm)
      simp only [cost,w,Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at *
      omega
    choose f hf using fun v => reachable (w := w) (hc 0 v)
    refine ⟨f,?_⟩
    intro u v he
    obtain ⟨z,hz⟩ := reachable (w := w) (hc v 0)
    have h1 := ev _ (join (hf v) hz)
    have h2 := ev _ (join (step (hf u) he) hz)
    dsimp [w] at h2
    dsimp [liftY]
    omega

private def pay (x : ℤ) := max 0 ((x-1)/2)

private abbrev bill {n : ℕ} (a : Fin n → Fin n → Bool) (y : Fin n → Fin n → ℤ) :=
  ∑ u, ∑ v, if u < v ∧ a u v = true then (|y u v|-1)/2 else 0

private abbrev amount {n : ℕ} (a : Fin n → Fin n → Bool) (y : Fin n → Fin n → ℤ)
    (e : Fin n × Fin n) := if a e.1 e.2 = true then pay (y e.1 e.2) else 0

private lemma payPair (x : ℤ) (hx : ¬2 ∣ x) : pay x + pay (-x) = (|x|-1)/2 := by
  unfold pay
  rw [abs_eq_max_neg]
  omega

private lemma billSum {n : ℕ} {a : Fin n → Fin n → Bool} {y h : Fin n → Fin n → ℤ}
    (hs : ∀ u v, a u v = a v u) (hy : Tens a h y) :
    bill a y = ∑ e, amount a y e := by
  let b (u v : Fin n) := if u < v then amount a y (u,v) else 0
  let d (u v : Fin n) := if u < v then amount a y (v,u) else 0
  have eq1 (u v : Fin n) : (if u < v ∧ a u v = true then (|y u v|-1)/2 else 0) = b u v + d u v := by
    by_cases hh : u < v <;> by_cases he : a u v = true <;>
      simp [b,d,amount,hh,← hs u v,he,hy.1 u v]; exact (payPair _ (hy.2.1 u v he)).symm
  have eq2 (u v : Fin n) : b u v + d v u = amount a y (u,v) := by
    rcases lt_trichotomy u v with hh | rfl | hh
    · simp [b,d,hh,not_lt_of_gt hh]
    · have he : a u u ≠ true := by
        have hh := hy.1 u u
        intro hz
        have := hy.2.1 u u hz
        omega
      simp [b,d,amount,he]
    · simp [b,d,hh,not_lt_of_gt hh]
  unfold bill
  simp_rw [eq1,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := d), ← Finset.sum_add_distrib, Fintype.sum_prod_type]
  simp_rw [← Finset.sum_add_distrib,eq2]

private abbrev Packed {n : ℕ} (a : Fin n → Fin n → Bool) {q : ℕ} (l : Fin q → ℕ)
    (p : (j : Fin q) → Fin (l j+1) → Fin n) :=
  (∀ j, 3 ≤ l j) ∧ (∀ j, p j 0 = p j (Fin.last (l j))) ∧
  (∀ j, valid a (p j)) ∧ (∀ j, Function.Injective (fun i : Fin (l j) => p j i.castSucc)) ∧
  ∀ j j' (i : Fin (l j)) (i' : Fin (l j')), ({p j i.castSucc,p j i.succ} : Finset _) =
    {p j' i'.castSucc,p j' i'.succ} → j = j' ∧ i.val = i'.val

private abbrev worth {n q : ℕ} (h : Fin n → Fin n → ℤ) (l : Fin q → ℕ)
    (p : (j : Fin q) → Fin (l j+1) → Fin n) :=
  ∑ j, (3 * |cost h (p j)| - (l j : ℤ))/2

private lemma cycleBound {A : Type} {k : ℕ} (h y : A → A → ℤ) (p : Fin (k+1) → A)
    (he : cost y p = 3*cost h p) (ho : ∀ i : Fin k, ¬2 ∣ y (p i.castSucc) (p i.succ)) :
    (3*|cost h p|-(k:ℤ))/2 ≤ cost (fun u v => (|y u v|-1)/2) p := by
  have hb := Finset.abs_sum_le_sum_abs (fun i : Fin k => y (p i.castSucc) (p i.succ)) Finset.univ
  change |cost y p| ≤ _ at hb
  rw [he,abs_mul,abs_of_nonneg (by decide : (0:ℤ) ≤ 3)] at hb
  have eq (i : Fin k) : |y (p i.castSucc) (p i.succ)| = 2*((|y (p i.castSucc) (p i.succ)|-1)/2)+1 := by
    have := ho i
    rw [abs_eq_max_neg]
    omega
  rw [Finset.sum_congr rfl (fun i _ => eq i)] at hb
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hb
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hb
  dsimp only [cost] at hb ⊢
  omega

private lemma weak {n : ℕ} {a : Fin n → Fin n → Bool} {h y : Fin n → Fin n → ℤ}
    (hs : ∀ u v, a u v = a v u) (hy : Tens a h y) {q : ℕ} {l : Fin q → ℕ}
    {p : (j : Fin q) → Fin (l j+1) → Fin n} (hp : Packed a l p) :
    worth h l p ≤ bill a y := by
  classical
  let I := (j : Fin q) × Fin (l j)
  let u (i : I) := p i.1 i.2.castSucc
  let v (i : I) := p i.1 i.2.succ
  let arc (i : I) := if 0 ≤ y (u i) (v i) then (u i,v i) else (v i,u i)
  have pair (i : I) : ({(arc i).1,(arc i).2} : Finset _) = {u i,v i} := by
    dsimp only [arc]
    split <;> simp [Finset.pair_comm]
  have hi : Function.Injective arc := by
    intro i j he
    have hh := (pair i).symm.trans ((congrArg (fun e : Fin n × Fin n => ({e.1,e.2} : Finset _)) he).trans (pair j))
    obtain ⟨a1,a2⟩ := hp.2.2.2.2 _ _ _ _ hh
    cases i with | mk i t =>
      cases j with | mk j t' =>
        dsimp at a1 a2
        subst j
        exact congrArg (Sigma.mk i) (Fin.ext a2)
  let g (i : I) := (|y (u i) (v i)|-1)/2
  have hle (i : I) : g i ≤ amount a y (arc i) := by
    have ha : a (u i) (v i) = true := hp.2.2.1 _ _
    dsimp only [arc,g]
    split
    · next ht => simp only [abs_of_nonneg ht,pay]; omega
    · next ht => simp only [amount,← hs (u i) (v i),ha,ite_true,hy.1 (u i) (v i),abs_of_neg (lt_of_not_ge ht),pay]; omega
  calc
    worth h l p ≤ ∑ j, ∑ i : Fin (l j), g ⟨j,i⟩ := Finset.sum_le_sum fun j _ =>
      cycleBound h y (p j) (hy.2.2 _ _ (hp.2.2.1 j) (hp.2.1 j)) (fun i => hy.2.1 _ _ (hp.2.2.1 j i))
    _ = ∑ i : I, g i := (Fintype.sum_sigma g).symm
    _ ≤ ∑ e, amount a y e := Finset.sum_le_sum_of_injOn arc hi.injOn (Finset.subset_univ _)
      (fun i _ => hle i) (fun e _ _ => by simp [amount,pay]; split <;> omega)
    _ = bill a y := (billSum hs hy).symm

private lemma matchSet {A B : Type} [DecidableEq A] [DecidableEq B] [Nonempty B]
    (s : Finset A) (N : A → Finset B)
    (h : ∀ t ⊆ s, t.card ≤ (t.biUnion N).card) :
    ∃ f : A → B, Set.InjOn f s ∧ ∀ i ∈ s, f i ∈ N i := by
  classical
  induction s using Finset.strongInductionOn generalizing N with
  | _ s ih =>
    by_cases tight : ∃ t : Finset A, t ⊂ s ∧ t.Nonempty ∧ t.card = (t.biUnion N).card
    · obtain ⟨t,ht,htn,htc⟩ := tight
      obtain ⟨f,hf,hN⟩ := ih t ht N (fun z hz => h z (hz.trans ht.le))
      let M i := N i \ t.biUnion N
      have hsd : s \ t ⊂ s := Finset.sdiff_ssubset ht.le htn
      have rem (z : Finset A) (hz : z ⊆ s \ t) : z.card ≤ (z.biUnion M).card := by
        have hh := h (t ∪ z) (Finset.union_subset ht.le ((hz.trans Finset.sdiff_subset)))
        have hd : Disjoint t z := Finset.disjoint_left.mpr (fun i hi hj => (Finset.mem_sdiff.mp (hz hj)).2 hi)
        rw [Finset.card_union_of_disjoint hd, Finset.union_biUnion] at hh
        have he : z.biUnion M = z.biUnion N \ t.biUnion N := by ext i; simp [M]; grind
        have eq : t.biUnion N ∪ z.biUnion N = t.biUnion N ∪ z.biUnion M := by rw [he]; ext i; simp
        rw [eq] at hh
        have := Finset.card_union_le (t.biUnion N) (z.biUnion M)
        omega
      obtain ⟨g,hg,hM⟩ := ih _ hsd M rem
      refine ⟨fun i => if i ∈ t then f i else g i,?_,?_⟩
      · intro i hi j hj
        have diff (x y : A) (hx : x ∈ t) (hy : y ∈ s \ t) : f x ≠ g y := by
          intro eq
          exact (Finset.mem_sdiff.mp (hM y hy)).2 (eq ▸ Finset.mem_biUnion.mpr ⟨x,hx,hN x hx⟩)
        dsimp only
        by_cases hi' : i ∈ t <;> by_cases hj' : j ∈ t <;> simp only [hi',hj',ite_true,ite_false]
        · exact hf hi' hj'
        · exact fun e => (diff i j hi' (Finset.mem_sdiff.mpr ⟨hj,hj'⟩) e).elim
        · exact fun e => (diff j i hj' (Finset.mem_sdiff.mpr ⟨hi,hi'⟩) e.symm).elim
        · exact hg (Finset.mem_sdiff.mpr ⟨hi,hi'⟩) (Finset.mem_sdiff.mpr ⟨hj,hj'⟩)
      · intro i hi
        dsimp only
        split
        · exact hN i ‹_›
        · exact (Finset.mem_sdiff.mp (hM i (Finset.mem_sdiff.mpr ⟨hi,‹_›⟩))).1
    · by_cases hs : s.Nonempty
      · obtain ⟨x,hx⟩ := hs
        have hh := h {x} (Finset.singleton_subset_iff.mpr hx)
        simp only [Finset.card_singleton,Finset.singleton_biUnion] at hh
        obtain ⟨b,hb⟩ := Finset.card_pos.mp hh
        let M i := (N i).erase b
        have rem (z : Finset A) (hz : z ⊆ s.erase x) : z.card ≤ (z.biUnion M).card := by
          by_cases zn : z.Nonempty
          · have hz' := Finset.ssubset_of_subset_of_ssubset hz (Finset.erase_ssubset hx)
            have hlt := lt_of_le_of_ne (h z hz'.le) (fun e => tight ⟨z,hz',zn,e⟩)
            have eq : z.biUnion M = (z.biUnion N).erase b := by ext i; simp [M]; grind
            rw [eq,Finset.card_erase_eq_ite]
            split <;> omega
          · simp [Finset.not_nonempty_iff_eq_empty.mp zn]
        obtain ⟨g,hg,hm⟩ := ih _ (Finset.erase_ssubset hx) M rem
        refine ⟨fun i => if i = x then b else g i,?_,?_⟩
        · intro i hi j hj
          dsimp only
          by_cases hi' : i = x <;> by_cases hj' : j = x <;> simp only [hi',hj',ite_true,ite_false]
          · simp
          · exact fun e => ((Finset.mem_erase.mp (hm j (Finset.mem_erase.mpr ⟨hj',hj⟩))).1 e.symm).elim
          · exact fun e => ((Finset.mem_erase.mp (hm i (Finset.mem_erase.mpr ⟨hi',hi⟩))).1 e).elim
          · exact hg (Finset.mem_erase.mpr ⟨hi',hi⟩) (Finset.mem_erase.mpr ⟨hj',hj⟩)
        · intro i hi
          dsimp only
          split
          · next he => simpa [he] using hb
          · exact (Finset.mem_erase.mp (hm i (Finset.mem_erase.mpr ⟨‹_›,hi⟩))).2
      · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

private def balanced {A : Type} (b : Finset (A × A)) :=
  ∀ f : A → ℤ, ∑ e ∈ b, (f e.1 - f e.2) = 0

private lemma selection {n : ℕ} {a : Fin n → Fin n → Bool} {h : Fin n → Fin n → ℤ}
    (f : Fin n → ℤ)
    (ho : ∀ u v, a u v = true → ¬2 ∣ liftY h f u v)
    (opt : ∀ d : Fin n → ℤ, (∑ e, amount a (liftY h f) e) ≤
      ∑ e, amount a (liftY h (fun v => f v + 2*d v)) e) :
    ∃ b : Finset (Fin n × Fin n), balanced b ∧
      (∀ e ∈ b, a e.1 e.2 = true ∧ 1 ≤ liftY h f e.1 e.2) ∧
      (∀ e : Fin n × Fin n, a e.1 e.2 = true → 1 < liftY h f e.1 e.2 → e ∈ b) := by
  classical
  cases isEmpty_or_nonempty (Fin n) with
  | inl hem => exact ⟨∅,by simp [balanced],by simp,fun e => isEmptyElim e.1⟩
  | inr hn =>
    let E := Fin n × Fin n
    let y := liftY h f
    let may (e : E) := a e.1 e.2 = true ∧ 1 ≤ y e.1 e.2
    let must (e : E) := a e.1 e.2 = true ∧ 1 < y e.1 e.2
    let N (e : E) := Finset.univ.filter fun j : E =>
      (may e ∧ j.2 = e.1) ∨ (¬must e ∧ j.2 = e.2)
    have hall (t : Finset E) (_ : t ⊆ Finset.univ) : t.card ≤ (t.biUnion N).card := by
      let s := t.biUnion N
      let d (v : Fin n) : ℤ := if (v,v) ∈ s then 1 else 0
      have equivS (e : E) : e ∈ s ↔ (e.2,e.2) ∈ s := by simp [s,N]
      have can (e : E) (he : e ∈ t) (hm : may e) : (e.1,e.1) ∈ s :=
        Finset.mem_biUnion.mpr ⟨e,he,by simp [N,hm]⟩
      have skip (e : E) (he : e ∈ t) (hm : ¬must e) : (e.2,e.2) ∈ s :=
        Finset.mem_biUnion.mpr ⟨e,he,by simp [N,hm]⟩
      have localLe (e : E) : amount a (liftY h (fun v => f v + 2*d v)) e + (if e ∈ t then 1 else 0) ≤
          amount a y e + (if e ∈ s then 1 else 0) := by
        have odd := ho e.1 e.2
        dsimp only [liftY] at odd
        have h1 := can e
        have h2 := skip e
        simp only [may,must,y,liftY] at h1 h2
        simp only [amount,y,liftY,pay,d,equivS e]
        by_cases he : a e.1 e.2 = true <;> by_cases hmem : e ∈ t <;>
          by_cases hi : (e.1,e.1) ∈ s <;> by_cases hj : (e.2,e.2) ∈ s <;>
          simp [he,hmem,hi,hj] at * <;> omega
      have hh := Finset.sum_le_sum (s := Finset.univ) (fun e _ => localLe e)
      have hh' := opt d
      simp only [Finset.sum_add_distrib,Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.univ_inter] at hh
      change (∑ e : E, amount a y e) ≤ ∑ e : E, amount a (liftY h (fun v => f v + 2*d v)) e at hh'
      change t.card ≤ s.card
      omega
    obtain ⟨g,hg,hm⟩ := matchSet Finset.univ N hall
    have bij := (Fintype.bijective_iff_injective_and_card g).mpr ⟨fun _ _ eq => hg (Finset.mem_univ _) (Finset.mem_univ _) eq,rfl⟩
    let b := Finset.univ.filter fun e : E => may e ∧ (g e).2 = e.1
    have prop (e : E) : (may e ∧ (g e).2 = e.1) ∨ (¬must e ∧ (g e).2 = e.2) :=
      (Finset.mem_filter.mp (hm e (Finset.mem_univ e))).2
    refine ⟨b,?_,fun e he => (Finset.mem_filter.mp he).2.1,?_⟩
    · intro z
      have eq (e : E) : (if e ∈ b then z e.1 - z e.2 else 0) = z (g e).2 - z e.2 := by
        by_cases he : e ∈ b
        · simp [he,(Finset.mem_filter.mp he).2.2]
        · have hh : ¬(may e ∧ (g e).2 = e.1) := by simpa [b] using he
          simp [he,((prop e).resolve_left hh).2]
      rw [← Fintype.sum_ite_mem]
      simp_rw [eq]
      rw [Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr ((Equiv.ofBijective g bij).sum_comp (fun e : E => z e.2))
    · intro e ha hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(prop e).resolve_right (fun hh => hh.1 ⟨ha,hy⟩)⟩

private lemma minimum {n : ℕ} {a : Fin n → Fin n → Bool} {h : Fin n → Fin n → ℤ}
    (f₀ : Fin n → ℤ) (ho : ∀ u v, a u v = true → ¬2 ∣ liftY h f₀ u v) :
    ∃ f : Fin n → ℤ, (∀ u v, a u v = true → ¬2 ∣ liftY h f u v) ∧
      ∀ d : Fin n → ℤ, (∑ e, amount a (liftY h f) e) ≤ ∑ e, amount a (liftY h (fun v => f v + 2*d v)) e := by
  let F (d : Fin n → ℤ) (v : Fin n) := f₀ v + 2*d v
  let val (d : Fin n → ℤ) := ∑ e, amount a (liftY h (F d)) e
  have hb : BddBelow (Set.range val) := by
    refine ⟨0,?_⟩
    rintro _ ⟨d,rfl⟩
    exact Finset.sum_nonneg fun e _ => by dsimp [amount,pay]; split <;> omega
  obtain ⟨d,hd⟩ := Int.csInf_mem (Set.range_nonempty val) hb
  refine ⟨F d,?_,?_⟩
  · intro u v he
    have hh := ho u v he
    dsimp [liftY,F] at *
    omega
  · intro c
    have hh := csInf_le hb (Set.mem_range_self (f := val) (d+c))
    rw [← hd] at hh
    convert hh using 1
    congr 1
    funext e
    simp [F,Pi.add_apply,mul_add,add_assoc]

private abbrev Loop (n : ℕ) := (k : ℕ) × (Fin (k+1) → Fin n)
private abbrev arcOf {n : ℕ} (c : Loop n) (i : Fin c.1) : Fin n × Fin n :=
  (c.2 i.castSucc,c.2 i.succ)
private def edges {n : ℕ} (c : Loop n) := Finset.univ.image (arcOf c)
private abbrev simple {n : ℕ} (c : Loop n) := 0 < c.1 ∧ c.2 0 = c.2 (Fin.last c.1) ∧
  Function.Injective (fun i : Fin c.1 => c.2 i.castSucc)

private lemma memEdges {n : ℕ} (c : Loop n) (i : Fin c.1) : arcOf c i ∈ edges c :=
  Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

private lemma loopSum {n : ℕ} {c : Loop n} (hc : simple c) (g : Fin n × Fin n → ℤ) :
    ∑ e ∈ edges c, g e = ∑ i, g (arcOf c i) := by
  apply Finset.sum_image
  intro i _ j _ he
  exact hc.2.2 (congrArg Prod.fst he)

private lemma loopBalanced {n : ℕ} {c : Loop n} (hc : simple c) : balanced (edges c) := by
  intro f
  rw [loopSum hc]
  have hh := telescope (fun v => -f v) c.2
  rw [hc.2.1,sub_self] at hh
  simpa [cost,arcOf,sub_eq_add_neg,add_comm] using hh

private lemma findLoop {n : ℕ} {b : Finset (Fin n × Fin n)} (hb : balanced b)
    (hne : b.Nonempty) : ∃ c : Loop n, simple c ∧ edges c ⊆ b := by
  classical
  let live (u : Fin n) := ∃ v, (u,v) ∈ b
  have nextLive {u v : Fin n} (he : (u,v) ∈ b) : live v := by
    by_contra hd
    let z (x : Fin n) : ℤ := if x = v then 1 else 0
    have hh := hb z
    have out (e : Fin n × Fin n) (hh' : e ∈ b) : e.1 ≠ v := by
      intro heq
      apply hd
      exact ⟨e.2,heq ▸ hh'⟩
    have hneg : (∑ e ∈ b, (z e.1 - z e.2)) < ∑ _e ∈ b, (0 : ℤ) := by
      apply Finset.sum_lt_sum
      · intro e he'
        simp [z,out e he']; split <;> decide
      · refine ⟨(u,v),he,?_⟩
        have hn := out (u,v) he
        simp [z,show u ≠ v from hn]
    simp [hh] at hneg
  let g (u : {u // live u}) : {u // live u} := ⟨u.2.choose,nextLive u.2.choose_spec⟩
  obtain ⟨⟨u,v⟩,he⟩ := hne
  let x : {u // live u} := ⟨u,v,he⟩
  let seq (i : ℕ) := (g^[i] x).val
  have stepSeq (i : ℕ) : (seq i,seq (i+1)) ∈ b := by
    dsimp only [seq]
    rw [Function.iterate_succ_apply']
    exact (g^[i] x).2.choose_spec
  have rep : ∃ j : ℕ, ∃ i < j, seq i = seq j := by
    obtain ⟨i,j,hn,hh⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (n+1) => seq k.val) (by simp)
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · exact ⟨j,i,hlt,hh⟩
    · exact ⟨i,j,hgt,hh.symm⟩
  let m := Nat.find rep
  obtain ⟨l,hl,heq⟩ := Nat.find_spec rep
  change l < m at hl
  let k := m-l
  let p (i : Fin (k+1)) := seq (l+i.val)
  refine ⟨⟨k,p⟩,⟨by dsimp [k]; omega,?_,?_⟩,?_⟩
  · simpa only [p,Fin.val_zero,add_zero,Fin.val_last,show l+k=m by dsimp [k]; omega] using heq
  · intro i j hh
    change seq (l+i.val) = seq (l+j.val) at hh
    have bad (a d : Fin k) (hlt : a < d) (eq : seq (l+a.val) = seq (l+d.val)) : False := by
      apply Nat.find_min rep (m := l+d.val) (by change _ < m; have := d.isLt; dsimp [k] at this; omega)
      exact ⟨l+a.val,by change a.val < d.val at hlt; omega,eq⟩
    by_contra hn
    rcases lt_or_gt_of_ne hn with hij | hji
    · exact bad i j hij hh
    · exact bad j i hji hh.symm
  · intro e hm
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hm
    exact stepSeq (l+i.val)

private lemma decompose {n : ℕ} (b : Finset (Fin n × Fin n)) (hb : balanced b) :
    ∃ s : Finset (Loop n), s.biUnion edges = b ∧ (∀ c ∈ s, simple c) ∧
      (↑s : Set (Loop n)).PairwiseDisjoint edges := by
  classical
  induction b using Finset.strongInductionOn with
  | _ b ih =>
    by_cases hn : b.Nonempty
    · obtain ⟨c,hc,he⟩ := findLoop hb hn
      have hne : (edges c).Nonempty := ⟨_,memEdges c ⟨0,hc.1⟩⟩
      have hbal : balanced (b \ edges c) := by
        intro f
        rw [Finset.sum_sdiff_eq_sub he,hb f,loopBalanced hc f,sub_zero]
      obtain ⟨s,hs,hsimple,hdis⟩ := ih _ (Finset.sdiff_ssubset he hne) hbal
      have dis (d : Loop n) (hd : d ∈ s) : Disjoint (edges c) (edges d) := by
        refine Finset.disjoint_left.mpr ?_
        intro e he1 he2
        have hh := Finset.mem_biUnion.mpr ⟨d,hd,he2⟩
        rw [hs] at hh
        exact (Finset.mem_sdiff.mp hh).2 he1
      refine ⟨insert c s,by rw [Finset.biUnion_insert,hs,Finset.union_sdiff_of_subset he],?_,?_⟩
      · intro d hd
        rcases Finset.mem_insert.mp hd with rfl | hd
        · exact hc
        · exact hsimple d hd
      · intro i hi j hj hij
        rcases Finset.mem_insert.mp hi with ei | his
        · subst i
          exact dis j ((Finset.mem_insert.mp hj).resolve_left (Ne.symm hij))
        · rcases Finset.mem_insert.mp hj with ej | hjs
          · subst j
            exact (dis i his).symm
          · exact hdis his hjs hij
    · exact ⟨∅,by simp [Finset.not_nonempty_iff_eq_empty.mp hn],by simp,by simp⟩

private lemma longLoop {n : ℕ} {b : Finset (Fin n × Fin n)}
    (orient : ∀ u v, (u,v) ∈ b → (v,u) ∉ b) {c : Loop n}
    (hc : simple c) (he : edges c ⊆ b) : 3 ≤ c.1 := by
  obtain ⟨k,p⟩ := c
  have arc (i : Fin k) : (p i.castSucc,p i.succ) ∈ b := he (memEdges ⟨k,p⟩ i)
  have hl : p 0 = p (Fin.last k) := hc.2.1
  have hk : 0 < k := hc.1
  change 3 ≤ k
  by_contra hh
  interval_cases k
  · have h1 := arc 0
    change (p 0,p (Fin.last 1)) ∈ b at h1
    rw [← hl] at h1
    exact orient _ _ h1 h1
  · have h1 := arc 0
    have h2 := arc 1
    change (p 0,p 1) ∈ b at h1
    change (p 1,p (Fin.last 2)) ∈ b at h2
    rw [← hl] at h2
    exact orient _ _ h1 h2

private lemma pairDirected {n : ℕ} {b : Finset (Fin n × Fin n)}
    (orient : ∀ u v, (u,v) ∈ b → (v,u) ∉ b) {e d : Fin n × Fin n}
    (he : e ∈ b) (hd : d ∈ b) (hh : ({e.1,e.2} : Finset _) = {d.1,d.2}) : e = d := by
  have h1 : e.1 ∈ ({d.1,d.2} : Finset _) := hh ▸ Finset.mem_insert_self ..
  have h2 : e.2 ∈ ({d.1,d.2} : Finset _) := hh ▸ (by simp)
  simp only [Finset.mem_insert,Finset.mem_singleton] at h1 h2
  have hne : e.1 ≠ e.2 := by
    intro hx
    have hswap : (e.2,e.1) = e := Prod.ext hx.symm hx
    exact orient _ _ he (hswap ▸ he)
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact (hne (h1.trans h2.symm)).elim
  · exact Prod.ext h1 h2
  · exact (orient _ _ he (by rwa [h1,h2])).elim
  · exact (hne (h1.trans h2.symm)).elim

private lemma gain {n : ℕ} {a : Fin n → Fin n → Bool} {y h : Fin n → Fin n → ℤ}
    (hy : Tens a h y) {c : Loop n} (hc : simple c)
    (he : ∀ e ∈ edges c, a e.1 e.2 = true ∧ 1 ≤ y e.1 e.2) :
    (3*|cost h c.2| - (c.1:ℤ))/2 = ∑ e ∈ edges c, amount a y e := by
  have ha (i : Fin c.1) := he _ (memEdges c i)
  have hh := hy.2.2 _ c.2 (fun i => (ha i).1) hc.2.1
  have pos : 0 ≤ cost y c.2 := Finset.sum_nonneg (fun i _ => (by have := (ha i).2; exact le_trans (by decide : (0:ℤ) ≤ 1) this))
  have nh : 0 ≤ cost h c.2 := by omega
  rw [abs_of_nonneg nh,loopSum hc]
  have eq (i : Fin c.1) : y (c.2 i.castSucc) (c.2 i.succ) = 2 * amount a y (arcOf c i) + 1 := by
    have hs := (ha i).2
    have ho := hy.2.1 _ _ (ha i).1
    simp only [amount,(ha i).1,ite_true,pay]
    dsimp only [arcOf] at *
    omega
  change (∑ i : Fin c.1, y (c.2 i.castSucc) (c.2 i.succ)) = _ at hh
  rw [Finset.sum_congr rfl (fun i _ => eq i),Finset.sum_add_distrib,← Finset.mul_sum] at hh
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hh
  omega

private lemma packedOpt {n : ℕ} {a : Fin n → Fin n → Bool} {h y : Fin n → Fin n → ℤ}
    (hs : ∀ u v, a u v = a v u) (hy : Tens a h y) (b : Finset (Fin n × Fin n)) (hb : balanced b)
    (allowed : ∀ e ∈ b, a e.1 e.2 = true ∧ 1 ≤ y e.1 e.2)
    (forced : ∀ e : Fin n × Fin n, a e.1 e.2 = true → 1 < y e.1 e.2 → e ∈ b) :
    ∃ (q : ℕ) (l : Fin q → ℕ) (p : (j : Fin q) → Fin (l j+1) → Fin n),
      Packed a l p ∧ worth h l p = bill a y := by
  classical
  obtain ⟨s,hunion,hc,hd⟩ := decompose b hb
  have orient (u v : Fin n) (he : (u,v) ∈ b) (he' : (v,u) ∈ b) : False := by
    have h1 : 1 ≤ y u v := (allowed _ he).2
    have h2 : 1 ≤ y v u := (allowed _ he').2
    rw [hy.1 u v] at h2
    omega
  let d := s.equivFin.symm
  let c (j : Fin s.card) : Loop n := (d j).val
  have inc (C : Loop n) (hC : C ∈ s) : edges C ⊆ b := by
    intro e he
    rw [← hunion]
    exact Finset.mem_biUnion.mpr ⟨C,hC,he⟩
  have member (j : Fin s.card) : c j ∈ s := (d j).property
  have ok (j : Fin s.card) := hc _ (member j)
  have inb (j : Fin s.card) (i : Fin (c j).1) : arcOf (c j) i ∈ b :=
    inc _ (member j) (memEdges _ i)
  refine ⟨s.card,fun j => (c j).1,fun j => (c j).2,?_,?_⟩
  · refine ⟨fun j => longLoop orient (ok j) (inc _ (member j)),fun j => (ok j).2.1,
        fun j i => (allowed _ (inb j i)).1,fun j => (ok j).2.2,?_⟩
    intro j j' i i' hh
    have eq := pairDirected orient (inb j i) (inb j' i') hh
    have eqC : c j = c j' := by
      by_contra hne
      exact Finset.disjoint_left.mp (hd (member j) (member j') hne) (memEdges _ i) (eq ▸ memEdges _ i')
    have eqJ := d.injective (Subtype.ext eqC)
    subst j'
    exact ⟨rfl,congrArg Fin.val ((ok j).2.2 (congrArg Prod.fst eq))⟩
  · let g (C : Loop n) := ∑ e ∈ edges C, amount a y e
    calc
      _ = ∑ j : Fin s.card, g (c j) := Finset.sum_congr rfl (fun j _ =>
        gain hy (ok j) (fun e he => allowed _ (inc _ (member j) he)))
      _ = ∑ C : s, g C.val := d.sum_comp (fun C : s => g C.val)
      _ = ∑ C ∈ s, g C := Finset.sum_attach s g
      _ = ∑ e ∈ b, amount a y e := by rw [← hunion,Finset.sum_biUnion hd]
      _ = ∑ e, amount a y e := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro e _ hn
        simp only [amount,pay]
        split
        · next he =>
            have hh : ¬1 < y e.1 e.2 := fun hgt => hn (forced e he hgt)
            omega
        · rfl
      _ = _ := (billSum hs hy).symm

private abbrev paints {n : ℕ} (a : Fin n → Fin n → Bool) (h : Fin n → Fin n → ℤ) :=
  ∃ c : Fin n → ZMod 3, (∀ u v, a u v = true → c u ≠ c v) ∧
    ∀ k (p : Fin (k+1) → Fin n), valid a p → p 0 = p (Fin.last k) →
      cost (fun u v => if c v = c u + 1 then (1 : ℤ) else -1) p = 3*cost h p

private lemma paintMin {n : ℕ} {a : Fin n → Fin n → Bool} {h : Fin n → Fin n → ℤ}
    (hs : ∀ u v, a u v = a v u) {f : Fin n → ℤ} (hy : Tens a h (liftY h f))
    (hz : bill a (liftY h f) ≤ 0) : paints a h := by
  let y := liftY h f
  change bill a y ≤ 0 at hz
  rw [billSum hs hy] at hz
  have hn (e : Fin n × Fin n) : 0 ≤ amount a y e := by dsimp [amount,pay]; split <;> omega
  have small (u v : Fin n) (he : a u v = true) : y u v ≤ 1 := by
    have hh := Finset.single_le_sum (s := Finset.univ) (f := amount a y) (fun e _ => hn e) (Finset.mem_univ (u,v))
    have ha : amount a y (u,v) ≤ 0 := hh.trans hz
    simp only [amount,he,ite_true,pay] at ha
    have ho : ¬2 ∣ y u v := hy.2.1 u v he
    omega
  have hh (u v : Fin n) (he : a u v = true) : y u v = 1 ∨ y u v = -1 := by
    have h1 := small u v he
    have h2 := small v u (by rwa [hs])
    have h3 : y v u = -y u v := hy.1 u v
    have h4 : ¬2 ∣ y u v := hy.2.1 u v he
    omega
  refine ⟨fun u => (f u : ZMod 3), fun u v he => (colors _ _ _ (hh u v he)).1,?_⟩
  intro k p ha hl
  apply Eq.trans _ (hy.2.2 k p ha hl)
  exact Finset.sum_congr rfl (fun i _ => (colors _ _ _ (hh _ _ (ha i))).2)

private def shade (u v : ZMod 3) : ℤ :=
  if u = v then 0 else if v = u+1 then 1 else -1

private lemma shadeNeg (u v : ZMod 3) : shade v u = -shade u v := by
  fin_cases u <;> fin_cases v <;> decide

private lemma fromPaint {n : ℕ} {a : Fin n → Fin n → Bool} {h : Fin n → Fin n → ℤ}
    (hc : paints a h) : ∃ y, Tens a h y ∧ bill a y = 0 := by
  obtain ⟨c,hp,hc⟩ := hc
  let y (u v : Fin n) := shade (c u) (c v)
  refine ⟨y,⟨fun u v => shadeNeg _ _,?_,?_⟩,?_⟩
  · intro u v he
    simp only [y,shade,hp u v he,ite_false]
    split <;> decide
  · intro k p ha hl
    apply Eq.trans _ (hc k p ha hl)
    exact Finset.sum_congr rfl (fun i _ => by simp only [y,shade,hp _ _ (ha i),ite_false])
  · apply Finset.sum_eq_zero
    intro u _
    apply Finset.sum_eq_zero
    intro v _
    split
    · next he =>
        simp only [y,shade,hp u v he.2,ite_false]
        split <;> decide
    · rfl

end PEqualNP.Outside.L_lib_25536

open PEqualNP.Outside.L_lib_25536 in
theorem PEqualNP.Outside.L_lib_25536 : ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (h : Fin n → Fin n → ℤ),
  (∀ u v, adj u v = adj v u) → (∀ u v, h v u = - h u v) →
  (∀ u v, Relation.ReflTransGen (fun a b => adj a b = true) u v) →
  (∀ (k : ℕ) (p : Fin (k + 1) → Fin n), (∀ i : Fin k, adj (p i.castSucc) (p i.succ) = true) → p 0 = p (Fin.last k) →
     (2 : ℤ) ∣ (k : ℤ) - ∑ i : Fin k, h (p i.castSucc) (p i.succ)) →
  let tens : (Fin n → Fin n → ℤ) → Prop := fun y =>
    (∀ u v, y v u = - y u v) ∧ (∀ u v, adj u v = true → ¬ (2 : ℤ) ∣ y u v) ∧
    ∀ (k : ℕ) (p : Fin (k + 1) → Fin n), (∀ i : Fin k, adj (p i.castSucc) (p i.succ) = true) → p 0 = p (Fin.last k) →
      ∑ i : Fin k, y (p i.castSucc) (p i.succ) = 3 * ∑ i : Fin k, h (p i.castSucc) (p i.succ)
  let cost : (Fin n → Fin n → ℤ) → ℤ := fun y =>
    ∑ u : Fin n, ∑ v : Fin n, if u < v ∧ adj u v = true then (|y u v| - 1) / 2 else 0
  let pack : (q : ℕ) → (len : Fin q → ℕ) → ((j : Fin q) → Fin (len j + 1) → Fin n) → Prop := fun q len P =>
    (∀ j, 3 ≤ len j) ∧ (∀ j, P j 0 = P j (Fin.last (len j))) ∧
    (∀ j (i : Fin (len j)), adj (P j i.castSucc) (P j i.succ) = true) ∧
    (∀ j (i i' : Fin (len j)), P j i.castSucc = P j i'.castSucc → i = i') ∧
    (∀ (j j' : Fin q) (i : Fin (len j)) (i' : Fin (len j')),
      ({P j i.castSucc, P j i.succ} : Finset (Fin n)) = {P j' i'.castSucc, P j' i'.succ} → j = j' ∧ i.val = i'.val)
  let val : (q : ℕ) → (len : Fin q → ℕ) → ((j : Fin q) → Fin (len j + 1) → Fin n) → ℤ := fun q len P =>
    ∑ j : Fin q, (3 * |∑ i : Fin (len j), h (P j i.castSucc) (P j i.succ)| - (len j : ℤ)) / 2;
  (∀ y : Fin n → Fin n → ℤ, tens y → ∀ (q : ℕ) (len : Fin q → ℕ) (P : (j : Fin q) → Fin (len j + 1) → Fin n),
    pack q len P → val q len P ≤ cost y) ∧
  (∃ y : Fin n → Fin n → ℤ, tens y ∧ ∃ (q : ℕ) (len : Fin q → ℕ) (P : (j : Fin q) → Fin (len j + 1) → Fin n),
    pack q len P ∧ val q len P = cost y) ∧
  ((∃ y : Fin n → Fin n → ℤ, tens y ∧ cost y = 0) ↔
    ∃ c : Fin n → ZMod 3, (∀ u v, adj u v = true → c u ≠ c v) ∧
      ∀ (k : ℕ) (p : Fin (k + 1) → Fin n), (∀ i : Fin k, adj (p i.castSucc) (p i.succ) = true) → p 0 = p (Fin.last k) →
        ∑ i : Fin k, (if c (p i.succ) = c (p i.castSucc) + 1 then (1 : ℤ) else -1) = 3 * ∑ i : Fin k, h (p i.castSucc) (p i.succ)) := by
  classical
  intro n a h hs ht hc hp
  obtain ⟨f₀,h₀⟩ := seed hc hp
  obtain ⟨f,ho,hmin⟩ := minimum f₀ h₀
  have htens := lifted ht f ho
  obtain ⟨b,hb,ha,hf⟩ := selection f ho hmin
  obtain ⟨q,l,p,pack,eq⟩ := packedOpt hs htens b hb ha hf
  refine ⟨?_,⟨liftY h f,htens,q,l,p,pack,eq⟩,⟨?_,?_⟩⟩
  · intro y hy q' l' p' hpack
    exact weak hs hy hpack
  · rintro ⟨y,hy,hz⟩
    apply paintMin hs htens
    have hh := weak hs (show Tens a h y from hy) pack
    rw [eq] at hh
    exact hh.trans_eq hz
  · exact fromPaint
