import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_481

theorem rank_gain {α : Type*} [DecidableEq α] (W : ℕ) (f : Finset α → ℕ)
    (hmono : ∀ a b : Finset α, a ⊆ b → f a ≤ f b)
    (hstep : ∀ a b : Finset α, a ⊆ b → a.card + W ≤ b.card → f a < f b) :
    ∀ (k : ℕ) (a b : Finset α), a ⊆ b →
      a.card + k * W ≤ b.card → f a + k ≤ f b := by
  intro k
  induction k with
  | zero =>
    intro a b hab hsize
    simpa only [Nat.add_zero] using hmono a b hab
  | succ k ih =>
    intro a b hab hsize
    rw [Nat.succ_mul] at hsize
    have hdiff : (b \ a).card = b.card - a.card :=
      Finset.card_sdiff_of_subset hab
    have hneed : k * W ≤ (b \ a).card := by omega
    obtain ⟨t, ht, htc⟩ := Finset.exists_subset_card_eq hneed
    have hdis : Disjoint a t := by
      apply Finset.disjoint_left.mpr
      intro i hia hit
      exact (Finset.mem_sdiff.mp (ht hit)).2 hia
    have ham : a ⊆ a ∪ t := by
      intro i hi
      exact Finset.mem_union.mpr (Or.inl hi)
    have hmb : a ∪ t ⊆ b := by
      intro i hi
      rcases Finset.mem_union.mp hi with hia | hit
      · exact hab hia
      · exact (Finset.mem_sdiff.mp (ht hit)).1
    have hcard : (a ∪ t).card = a.card + k * W := by
      rw [Finset.card_union_of_disjoint hdis, htc]
    have hfirst := ih a (a ∪ t) ham (le_of_eq hcard.symm)
    have hlastSize : (a ∪ t).card + W ≤ b.card := by omega
    have hlast := hstep (a ∪ t) b hmb hlastSize
    omega

end PEqualNP.Outside.L_clb_481

theorem PEqualNP.Outside.L_clb_481 :
∀ (n R W : ℕ) (r : (Fin n → Bool) → ℕ),
  1 ≤ W →
  (∀ x : Fin n → Bool, r x < R) →
  (∀ x y : Fin n → Bool, (∀ i : Fin n, x i = true → y i = true) → r x ≤ r y) →
  (∀ x y : Fin n → Bool, (∀ i : Fin n, x i = true → y i = true) → r x = r y →
    (Finset.univ.filter (fun i : Fin n => y i = true)).card
      ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card + (W - 1)) →
  ∀ x : Fin n → Bool,
    (Finset.univ.filter (fun i : Fin n => x i = true)).card / W ≤ r x ∧
    r x + (n - (Finset.univ.filter (fun i : Fin n => x i = true)).card + W) / W ≤ R := by
  intro n R W r hW hbound hmono hpin x
  classical
  let bits (t : Finset (Fin n)) : Fin n → Bool :=
    fun i => decide (i ∈ t)
  let f (t : Finset (Fin n)) : ℕ := r (bits t)
  let s : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => x i = true)
  have hsupport (t : Finset (Fin n)) :
      (Finset.univ.filter (fun i : Fin n => bits t i = true)) = t := by
    ext i
    simp [bits]
  have hxs : bits s = x := by
    funext i
    cases hv : x i <;> simp [bits, s, hv]
  have hfx : f s = r x := congrArg r hxs
  have hcomp (a b : Finset (Fin n)) (hab : a ⊆ b) :
      ∀ i : Fin n, bits a i = true → bits b i = true := by
    intro i hi
    have hia : i ∈ a := by simpa [bits] using hi
    have hib : i ∈ b := hab hia
    simpa [bits] using hib
  have hfm (a b : Finset (Fin n)) (hab : a ⊆ b) : f a ≤ f b :=
    hmono (bits a) (bits b) (hcomp a b hab)
  have hstep (a b : Finset (Fin n)) (hab : a ⊆ b)
      (hsize : a.card + W ≤ b.card) : f a < f b := by
    have hle : f a ≤ f b := hfm a b hab
    by_contra hnot
    have heq : f a = f b := by omega
    have hp := hpin (bits a) (bits b) (hcomp a b hab) heq
    rw [hsupport b, hsupport a] at hp
    omega
  change s.card / W ≤ r x ∧ r x + (n - s.card + W) / W ≤ R
  constructor
  · have hsize : (∅ : Finset (Fin n)).card + (s.card / W) * W ≤ s.card := by
      simpa only [Finset.card_empty, Nat.zero_add] using
        Nat.div_mul_le_self s.card W
    have hg := PEqualNP.Outside.L_clb_481.rank_gain W f hfm hstep
      (s.card / W) ∅ s (Finset.empty_subset s) hsize
    omega
  · have hall : s ⊆ (Finset.univ : Finset (Fin n)) := Finset.subset_univ s
    have hu : (Finset.univ : Finset (Fin n)).card = n := by simp
    have hsn : s.card ≤ n := by
      simpa only [hu] using Finset.card_le_card hall
    have hr : f (Finset.univ : Finset (Fin n)) < R :=
      hbound (bits Finset.univ)
    have hqle := Nat.div_mul_le_self (n - s.card + W) W
    cases hq : (n - s.card + W) / W with
    | zero =>
      have hx := hbound x
      omega
    | succ k =>
      rw [hq, Nat.succ_mul] at hqle
      have hsize : s.card + k * W ≤ (Finset.univ : Finset (Fin n)).card := by
        omega
      have hg := PEqualNP.Outside.L_clb_481.rank_gain W f hfm hstep
        k s Finset.univ hall hsize
      omega
