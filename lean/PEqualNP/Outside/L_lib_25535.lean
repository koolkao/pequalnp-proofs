import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25535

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

private lemma potential (hc : ∀ u v, Relation.ReflTransGen (fun i j => a i j = true) u v)
    (hn : ∀ u z, z ∈ walks a w u u → 0 ≤ z) (r : A) :
    ∃ f : A → ℤ, (∀ u v, a u v = true → f v ≤ f u + w u v) ∧ ∀ v, f v ∈ walks a w r v := by
  have hb (v : A) : BddBelow (walks a w r v) := by
    obtain ⟨z,hz⟩ := reachable (w := w) (hc v r)
    exact ⟨-z, fun x hx => by have := hn r _ (join hx hz); omega⟩
  let f (v : A) := sInf (walks a w r v)
  have hf (v : A) : f v ∈ walks a w r v := Int.csInf_mem (reachable (hc r v)) (hb v)
  exact ⟨f, fun u v he => csInf_le (hb v) (step (hf u) he), hf⟩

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

end PEqualNP.Outside.L_lib_25535

open PEqualNP.Outside.L_lib_25535 in
theorem PEqualNP.Outside.L_lib_25535 : ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (h : Fin n → Fin n → ℤ),
  (∀ u v, adj u v = adj v u) → (∀ u v, h v u = - h u v) →
  (∀ u v, Relation.ReflTransGen (fun a b => adj a b = true) u v) →
  (∀ (k : ℕ) (p : Fin (k + 1) → Fin n), (∀ i : Fin k, adj (p i.castSucc) (p i.succ) = true) → p 0 = p (Fin.last k) →
     (2 : ℤ) ∣ (k : ℤ) - ∑ i : Fin k, h (p i.castSucc) (p i.succ)) →
  let y : (Fin n → ZMod 3) → Fin n → Fin n → ℤ := fun c u v => if c v = c u + 1 then 1 else -1;
  ((∃ c : Fin n → ZMod 3, (∀ u v, adj u v = true → c u ≠ c v) ∧
      ∀ (k : ℕ) (p : Fin (k + 1) → Fin n), (∀ i : Fin k, adj (p i.castSucc) (p i.succ) = true) → p 0 = p (Fin.last k) →
        ∑ i : Fin k, y c (p i.castSucc) (p i.succ) = 3 * ∑ i : Fin k, h (p i.castSucc) (p i.succ)) ↔
    (∀ (k : ℕ) (p : Fin (k + 1) → Fin n), (∀ i : Fin k, adj (p i.castSucc) (p i.succ) = true) → p 0 = p (Fin.last k) →
        0 ≤ ∑ i : Fin k, (1 - 3 * h (p i.castSucc) (p i.succ)))) ∧
  ∀ r : Fin n,
    ((∀ (k : ℕ) (p : Fin (k + 1) → Fin n), (∀ i : Fin k, adj (p i.castSucc) (p i.succ) = true) → p 0 = p (Fin.last k) →
        0 ≤ ∑ i : Fin k, (1 - 3 * h (p i.castSucc) (p i.succ))) →
      ∃ φ : Fin n → ℤ, (∀ u v, adj u v = true → φ v ≤ φ u + 1 - 3 * h u v) ∧
        ∀ v, ∃ (k : ℕ) (p : Fin (k + 1) → Fin n), p 0 = r ∧ p (Fin.last k) = v ∧ (∀ i : Fin k, adj (p i.castSucc) (p i.succ) = true) ∧ ∑ i : Fin k, (1 - 3 * h (p i.castSucc) (p i.succ)) = φ v) ∧
    ∀ φ : Fin n → ℤ, (∀ u v, adj u v = true → φ v ≤ φ u + 1 - 3 * h u v) →
      (∀ v, ∃ (k : ℕ) (p : Fin (k + 1) → Fin n), p 0 = r ∧ p (Fin.last k) = v ∧ (∀ i : Fin k, adj (p i.castSucc) (p i.succ) = true) ∧ ∑ i : Fin k, (1 - 3 * h (p i.castSucc) (p i.succ)) = φ v) →
      ∀ u v, adj u v = true →
        (φ v - φ u + 3 * h u v = 1 ∨ φ v - φ u + 3 * h u v = -1) ∧
        y (fun x => (φ x : ZMod 3)) u v = φ v - φ u + 3 * h u v := by
  classical
  intro n a h hs ht hc hp
  dsimp only
  let w (u v : Fin n) := 1 - 3 * h u v
  have evenLoop (u : Fin n) (z : ℤ) (hz : z ∈ walks a w u u) : 2 ∣ z := by
    obtain ⟨k,p,h0,hl,ha,rfl⟩ := hz
    have hh := hp k p ha (h0.trans hl.symm)
    simp only [cost,w,Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    omega
  have pm (r : Fin n) (f : Fin n → ℤ)
      (hf : ∀ u v, a u v = true → f v ≤ f u + 1 - 3*h u v)
      (hw : ∀ v, f v ∈ walks a w r v) (u v : Fin n) (he : a u v = true) :
      f v - f u + 3*h u v = 1 ∨ f v - f u + 3*h u v = -1 := by
    have h1 := hf u v he
    have h2 := hf v u (by rwa [hs])
    rw [ht u v] at h2
    obtain ⟨z,hz⟩ := reachable (w := w) (hc v r)
    have h3 := evenLoop r _ (join (hw v) hz)
    have h4 := evenLoop r _ (join (step (hw u) he) hz)
    dsimp [w] at h4
    omega
  let good := ∀ (k : ℕ) (p : Fin (k+1) → Fin n), valid a p → p 0 = p (Fin.last k) → 0 ≤ cost w p
  have build (hn : good) (r : Fin n) :
      ∃ f : Fin n → ℤ, (∀ u v, a u v = true → f v ≤ f u + 1 - 3*h u v) ∧
        ∀ v, f v ∈ walks a w r v := by
    have nonneg (u : Fin n) (z : ℤ) (hz : z ∈ walks a w u u) : 0 ≤ z := by
      obtain ⟨k,p,h0,hl,ha,rfl⟩ := hz
      exact hn k p ha (h0.trans hl.symm)
    obtain ⟨f,hf,hw⟩ := potential hc nonneg r
    exact ⟨f,fun u v he => by simpa only [w,sub_eq_add_neg,add_assoc] using hf u v he,hw⟩
  constructor
  · constructor
    · rintro ⟨c,_,hh⟩ k p ha hl
      have hb := hh k p ha hl
      have hle : (∑ i : Fin k, (if c (p i.succ) = c (p i.castSucc)+1 then (1 : ℤ) else -1)) ≤
          ∑ _i : Fin k, (1 : ℤ) := by
        apply Finset.sum_le_sum
        intro i _
        split <;> decide
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      omega
    · intro hn
      cases n with
      | zero =>
        exact ⟨Fin.elim0, fun u => u.elim0, fun k p => (p 0).elim0⟩
      | succ n =>
        obtain ⟨f,hf,hw⟩ := build hn 0
        have col (u v : Fin (n+1)) (he : a u v = true) := colors _ _ _ (pm 0 f hf hw u v he)
        refine ⟨fun u => (f u : ZMod 3),fun u v he => (col u v he).1,?_⟩
        intro k p ha hl
        calc
          _ = ∑ i : Fin k, ((f (p i.succ) - f (p i.castSucc)) + 3*h (p i.castSucc) (p i.succ)) :=
            Finset.sum_congr rfl (fun i _ => (col _ _ (ha i)).2)
          _ = _ := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, show (∑ i : Fin k, (f (p i.succ) - f (p i.castSucc))) = _ from telescope f p, hl, sub_self, zero_add]
  · intro r
    refine ⟨fun hn => build hn r,?_⟩
    intro f hf hw u v he
    have hh := pm r f hf hw u v he
    exact ⟨hh,(colors _ _ _ hh).2⟩
