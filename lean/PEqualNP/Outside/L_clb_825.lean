import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_825

section

open PEqualNP.CircuitLowerBounds

abbrev Cube (m : ℕ) := Finset (Fin m)

variable {m p : ℕ} [Fact p.Prime] {α : Type}

def mon (v : α → Cube m) (s : Cube m) : α → ZMod p :=
  fun x => if s ⊆ v x then 1 else 0

noncomputable def space (v : α → Cube m) (k : ℕ) : Submodule (ZMod p) (α → ZMod p) :=
  Submodule.span _ ((mon v) '' {s | s.card ≤ k})

theorem mon_mem (v : α → Cube m) {s : Cube m} {k : ℕ} (h : s.card ≤ k) :
    mon v s ∈ space (p := p) v k :=
  Submodule.subset_span ⟨s, h, rfl⟩

theorem enlarge (v : α → Cube m) {k l : ℕ} (h : k ≤ l) :
    space (p := p) v k ≤ space v l :=
  Submodule.span_mono (Set.image_mono fun _ hs => le_trans hs h)

theorem one_mem (v : α → Cube m) (k : ℕ) : 1 ∈ space (p := p) v k := by
  have h : mon (p := p) v ∅ = 1 := by ext; simp [mon]
  rw [← h]
  exact mon_mem _ (by simp)

theorem mul_mem {v : α → Cube m} {a b : ℕ} {f g : α → ZMod p}
    (hf : f ∈ space v a) (hg : g ∈ space v b) : f * g ∈ space v (a+b) := by
  induction hf, hg using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨s, hs, rfl⟩ := hx
    obtain ⟨t, ht, rfl⟩ := hy
    have h : mon (p := p) v s * mon v t = mon v (s ∪ t) := by
      funext z
      simp only [mon, Pi.mul_apply, Finset.union_subset_iff]
      split_ifs <;> simp_all
    rw [h]
    exact mon_mem _ ((Finset.card_union_le s t).trans (Nat.add_le_add hs ht))
  | zero_left => simp
  | zero_right => simp
  | add_left _ _ _ _ _ _ h₁ h₂ => simpa [add_mul] using (space _ _).add_mem h₁ h₂
  | add_right _ _ _ _ _ _ h₁ h₂ => simpa [mul_add] using (space _ _).add_mem h₁ h₂
  | smul_left r _ _ _ _ h => simpa [smul_mul_assoc] using (space _ _).smul_mem r h
  | smul_right r _ _ _ _ h => simpa [mul_smul_comm] using (space _ _).smul_mem r h

theorem pow_mem {v : α → Cube m} {a : ℕ} {f : α → ZMod p}
    (hf : f ∈ space v a) (n : ℕ) : f ^ n ∈ space v (a*n) := by
  induction n with
  | zero => simpa using one_mem v 0
  | succ n ih => simpa [pow_succ, Nat.mul_succ] using mul_mem ih hf

theorem restrict_mem {β : Type} {v : α → Cube m} {a : ℕ} {f : α → ZMod p}
    (hf : f ∈ space v a) (q : β → α) : f ∘ q ∈ space (v ∘ q) a := by
  induction hf using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨s,hs,rfl⟩ := h
    exact mon_mem _ hs
  | zero => exact (space _ _).zero_mem
  | add _ _ _ _ h₁ h₂ => exact (space _ _).add_mem h₁ h₂
  | smul r _ _ h => exact (space _ _).smul_mem r h

theorem dimension (v : α → Cube m) (k : ℕ) :
    Module.finrank (ZMod p) (space (p := p) v k) ≤
      ∑ i ∈ Finset.range (k+1), m.choose i := by
  classical
  let B := (Finset.range (k+1)).biUnion fun i => (Finset.univ : Cube m).powersetCard i
  have hB : {s : Cube m | s.card ≤ k} = ↑B := by
    ext s
    simp [B]
  let A := B.image (mon (p := p) v)
  have hA : (space (p := p) v k) = Submodule.span _ (↑A : Set (α → ZMod p)) := by
    simp [space, hB, A]
  rw [hA]
  calc
    _ ≤ A.card := by simpa using finrank_span_le_card (R := ZMod p) (↑A : Set (α → ZMod p))
    _ ≤ B.card := Finset.card_image_le
    _ ≤ _ := by simpa using (Finset.card_biUnion_le (s := Finset.range (k+1))
        (t := fun i => (Finset.univ : Cube m).powersetCard i))


def negMon (v : α → Cube m) (s : Cube m) : α → ZMod p :=
  fun x => if Disjoint s (v x) then 1 else 0

theorem negMon_mem (v : α → Cube m) (s : Cube m) :
    negMon (p := p) v s ∈ space v s.card := by
  induction s using Finset.induction_on with
  | empty =>
    have h : negMon (p := p) v ∅ = 1 := by ext; simp [negMon]
    rw [h]
    exact one_mem _ _
  | insert i s his ih =>
    have h : negMon (p := p) v (insert i s) = negMon v s * (1 - mon v {i}) := by
      funext z
      simp only [negMon, mon, Finset.disjoint_insert_left, Pi.mul_apply, Pi.sub_apply,
        Pi.one_apply, Finset.singleton_subset_iff]
      split_ifs <;> simp_all
    rw [h, Finset.card_insert_of_notMem his]
    exact mul_mem ih ((space (p := p) v 1).sub_mem (one_mem _ 1) (mon_mem _ (by simp)))

theorem triangular {β : Type} [Fintype β] (V : Submodule (ZMod p) (β → ZMod p))
    (weight : β → ℕ) (h : ∀ x, ∃ f ∈ V, f x = 1 ∧
      ∀ y, y ≠ x → f y ≠ 0 → weight y < weight x) : V = ⊤ := by
  classical
  let e (x : β) : β → ZMod p := fun y => if x = y then 1 else 0
  have expand (f : β → ZMod p) : ∑ y, f y • e y = f := by
    funext z
    simp [Finset.sum_apply, e, mul_ite]
  have he (n : ℕ) (x : β) (hx : weight x = n) : e x ∈ V := by
    induction n using Nat.strong_induction_on generalizing x with
    | ind n ih =>
      obtain ⟨f, hf, hfx, hs⟩ := h x
      have hm : (∑ y ∈ Finset.univ.erase x, f y • e y) ∈ V := by
        apply V.sum_mem
        intro y hy
        by_cases h0 : f y = 0
        · simp [h0]
        · exact V.smul_mem _ (ih _ (hx ▸ hs y (Finset.ne_of_mem_erase hy) h0) _ rfl)
      have hh := Finset.sum_erase_add (s := Finset.univ) (fun y => f y • e y)
        (Finset.mem_univ x)
      rw [expand, hfx, one_smul] at hh
      exact (V.add_mem_iff_right hm).mp (by rw [hh]; exact hf)
  apply top_unique
  intro f _
  rw [← expand f]
  exact V.sum_mem (fun y _ => V.smul_mem _ (he _ y rfl))

theorem lower (T : Finset (Cube m)) (t D : ℕ)
    (Q : (↥T) → ZMod p) (hq : Q ∈ space Subtype.val D)
    (hQ : ∀ x, Q x = if t ≤ x.val.card then 1 else 0) :
    T.card ≤ ∑ i ∈ Finset.range (max (t-1) (m-t) + D + 1), m.choose i := by
  classical
  let K := max (t-1) (m-t)
  let w (x : ↥T) := if t ≤ x.val.card then x.val.card else m-x.val.card
  have htop : space (p := p) (Subtype.val : ↥T → _) (K+D) = ⊤ := by
    apply triangular _ w
    intro x
    by_cases h : t ≤ x.val.card
    · have hc : x.valᶜ.card ≤ K := by
        simp [Finset.card_compl, K]
        omega
      refine ⟨negMon Subtype.val x.valᶜ * Q, mul_mem (enlarge _ hc (negMon_mem _ _)) hq,
        ?_, ?_⟩
      · simp [negMon, hQ, h, disjoint_compl_left]
      · intro y hy hne
        have hh : t ≤ y.val.card := by
          by_contra! hn
          simp [hQ, Nat.not_le.mpr hn] at hne
        have hd : Disjoint x.valᶜ y.val := by
          by_contra hn
          simp [negMon, hn] at hne
        have hsub : y.val ⊆ x.val := by
          intro i hi
          by_contra hn
          exact Finset.disjoint_left.mp hd (Finset.mem_compl.mpr hn) hi
        have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hsub, fun heq => hy (Subtype.ext heq)⟩)
        simpa [w, hh, h] using hlt
    · have hc : x.val.card ≤ K := le_trans (by omega : x.val.card ≤ t-1) (le_max_left _ _)
      refine ⟨mon Subtype.val x.val * (1-Q), mul_mem (mon_mem _ hc)
        ((space (p := p) Subtype.val D).sub_mem (one_mem _ _) hq), ?_, ?_⟩
      · simp [mon, hQ, h]
      · intro y hy hne
        have hh : ¬t ≤ y.val.card := by
          intro hn
          simp [hQ, hn] at hne
        have hs : x.val ⊆ y.val := by
          by_contra hn
          simp [mon, hn] at hne
        have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hs, fun heq => hy (Subtype.ext heq.symm)⟩)
        have hm : y.val.card ≤ m := by simpa using Finset.card_le_univ y.val
        simp [w, hh, h]
        omega
  have hd := dimension (p := p) (Subtype.val : ↥T → _) (K+D)
  rw [htop] at hd
  simpa [Module.finrank_pi, K] using hd

open PEqualNP.CircuitLowerBounds

variable {m p : ℕ} [Fact p.Prime] {α : Type} {v : α → Cube m} {k : ℕ}

theorem half (fs : List (α → ZMod p)) (hf : ∀ f ∈ fs, f ∈ space v k)
    (S : Finset α) (hs : ∀ x ∈ S, ∃ f ∈ fs, f x ≠ 0) :
    ∃ q ∈ space (p := p) v k, (∀ x, (∀ f ∈ fs, f x = 0) → q x = 0) ∧
      2 * (S.filter (fun x => q x = 0)).card ≤ S.card := by
  classical
  induction fs generalizing S with
  | nil =>
    have he : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by simpa using hs)
    exact ⟨0, (space _ _).zero_mem, by simp, by simp [he]⟩
  | cons f fs ih =>
    let A := S.filter (fun x => f x = 0)
    let B := S.filter (fun x => f x ≠ 0)
    have hab : A.card + B.card = S.card := Finset.card_filter_add_card_filter_not _
    obtain ⟨q,hq,hzero,ha⟩ := ih (fun z hz => hf z (.tail _ hz)) A (by
      intro x hx
      obtain ⟨z,hz,hn⟩ := hs x (Finset.mem_filter.mp hx).1
      rcases List.mem_cons.mp hz with rfl | hz
      · exact (hn (Finset.mem_filter.mp hx).2).elim
      · exact ⟨z,hz,hn⟩)
    let bad (R : α → ZMod p) (U : Finset α) := U.filter (fun x => R x = 0)
    have part (R : α → ZMod p) : (bad R A).card + (bad R B).card = (bad R S).card := by
      simpa [bad, A, B, Finset.filter_filter, and_comm] using
        Finset.card_filter_add_card_filter_not (s := bad R S) (fun x => f x = 0)
    have eqA : bad (q+f) A = bad q A := by
      ext x
      simp [bad, A]
      grind
    have hd : Disjoint (bad q B) (bad (q+f) B) := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      simp [bad, B] at hx hy
      grind
    have hb : (bad q B).card + (bad (q+f) B).card ≤ B.card := by
      rw [← Finset.card_union_of_disjoint hd]
      exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    have ha' : 2 * (bad q A).card ≤ A.card := ha
    have h₁ := part q
    have h₂ := part (q+f)
    rw [eqA] at h₂
    have hz (x : α) (h : ∀ z ∈ f::fs, z x = 0) : q x = 0 :=
      hzero x fun z hh => h z (.tail _ hh)
    by_cases hh : 2 * (bad q S).card ≤ S.card
    · exact ⟨q,hq,hz,hh⟩
    · refine ⟨q+f, (space _ _).add_mem hq (hf _ (.head _)), ?_, ?_⟩
      · intro x h
        simp [hz x h, h f (.head _)]
      · change 2 * (bad (q+f) S).card ≤ S.card
        omega

theorem zeroTest (fs : List (α → ZMod p)) (hf : ∀ f ∈ fs, f ∈ space v k)
    (S : Finset α) (hs : ∀ x ∈ S, ∃ f ∈ fs, f x ≠ 0) (l : ℕ) :
    ∃ q ∈ space (p := p) v (k*((p-1)*l)), (∀ x, (∀ f ∈ fs, f x = 0) → q x = 1) ∧
      2^l * (S.filter (fun x => q x ≠ 0)).card ≤ S.card := by
  classical
  induction l generalizing S with
  | zero => exact ⟨1, one_mem _ _, by simp, by simp⟩
  | succ l ih =>
    obtain ⟨r,hr,hzero,hh⟩ := half fs hf S hs
    let A := S.filter (fun x => r x = 0)
    obtain ⟨q,hq,hqz,hA⟩ := ih A (fun x hx => hs x (Finset.mem_filter.mp hx).1)
    let u := q * (1-r^(p-1))
    have hp : 0 < p-1 := by have := (Fact.out : p.Prime).two_le; omega
    refine ⟨u, ?_, ?_, ?_⟩
    · rw [Nat.mul_succ, Nat.mul_add]
      exact mul_mem hq ((space (p := p) v (k*(p-1))).sub_mem (one_mem _ _) (pow_mem hr _))
    · intro x hx
      simp [u, hqz x hx, hzero x hx, zero_pow hp.ne']
    · have hsub : S.filter (fun x => u x ≠ 0) ⊆ A.filter (fun x => q x ≠ 0) := by
        intro x hx
        obtain ⟨hx,hn⟩ := Finset.mem_filter.mp hx
        have hz : r x = 0 := by
          by_contra hrx
          simp [u, ZMod.pow_card_sub_one_eq_one hrx] at hn
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hx,hz⟩, by
          intro h; simp [u,h] at hn⟩
      have hh' : 2*A.card ≤ S.card := hh
      calc
        _ = 2 * (2^l * (S.filter (fun x => u x ≠ 0)).card) := by ring
        _ ≤ 2 * (2^l * (A.filter (fun x => q x ≠ 0)).card) := by gcongr
        _ ≤ 2 * A.card := Nat.mul_le_mul_left _ hA
        _ ≤ _ := hh'

open PEqualNP.CircuitLowerBounds

variable {m p : ℕ} [Fact p.Prime] {α : Type} {v : α → Cube m} {k : ℕ}

def bit (b : Bool) : ZMod p := if b then 1 else 0

theorem bit_not (b : Bool) : bit (p := p) (!b) = 1-bit b := by cases b <;> simp [bit]

theorem bit_zero (b : Bool) : bit (p := p) b = 0 ↔ b = false := by cases b <;> simp [bit]

theorem bit_one (b : Bool) : bit (p := p) b = 1 ↔ b = true := by cases b <;> simp [bit]

def Fits (v : α → Cube m) (p k l : ℕ) [Fact p.Prime] (G : Finset α) (b : α → Bool) : Prop :=
  ∃ T ⊆ G, 2^l * (G.card - T.card) ≤ G.card ∧
    ∃ q ∈ space (p := p) v k, ∀ x ∈ T, q x = bit (b x)

theorem fitsExact (G : Finset α) (b : α → Bool) (l : ℕ)
    {q : α → ZMod p} (hq : q ∈ space v k) (he : ∀ x ∈ G, q x = bit (b x)) :
    Fits v p k l G b := ⟨G, Finset.Subset.rfl, by simp, q, hq, he⟩

theorem fitsNot {G : Finset α} {b : α → Bool} {l : ℕ} (h : Fits v p k l G b) :
    Fits v p k l G (fun x => !(b x)) := by
  obtain ⟨T,ht,hc,q,hq,he⟩ := h
  exact ⟨T,ht,hc,1-q,(space (p := p) v k).sub_mem (one_mem _ _) hq,fun x hx => by
    simp [he x hx, bit_not]⟩

theorem fitsZero (G : Finset α) (b : α → Bool) (fs : List (α → ZMod p))
    (hf : ∀ f ∈ fs, f ∈ space v k) (l : ℕ)
    (hz : ∀ x ∈ G, b x = true ↔ ∀ f ∈ fs, f x = 0) :
    Fits v p (k*((p-1)*l)) l G b := by
  classical
  let S := G.filter (fun x => b x = false)
  have hs : ∀ x ∈ S, ∃ f ∈ fs, f x ≠ 0 := by
    intro x hx
    obtain ⟨hm,hb⟩ := Finset.mem_filter.mp hx
    by_contra! hh
    have := (hz x hm).mpr hh
    simp_all
  obtain ⟨q,hq,hz',herr⟩ := zeroTest fs hf S hs l
  let E := S.filter (fun x => q x ≠ 0)
  have hE : E ⊆ G := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  refine ⟨G \ E, Finset.sdiff_subset, ?_, q, hq, ?_⟩
  · have hle := Finset.card_le_card hE
    rw [Finset.card_sdiff_of_subset hE, Nat.sub_sub_self hle]
    exact herr.trans (Finset.card_le_card (Finset.filter_subset _ _))
  · intro x hx
    obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp hx
    cases hb : b x with
    | true => simpa [bit] using hz' x ((hz x hm).mp hb)
    | false =>
      have h0 : q x = 0 := by
        by_contra hne
        exact hn (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hm,hb⟩,hne⟩)
      simpa [bit] using h0

theorem modBit (n : ℕ) :
    bit (p := p) (decide (n % p = 0)) = 1 - (n : ZMod p)^(p-1) := by
  have hz : (n : ZMod p) = 0 ↔ n % p = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).trans Nat.dvd_iff_mod_eq_zero
  by_cases h : n % p = 0
  · have hp : p-1 ≠ 0 := by have := (Fact.out : p.Prime).two_le; omega
    simp [bit,h,hz.mpr h,zero_pow hp]
  · simp [bit,h,ZMod.pow_card_sub_one_eq_one (fun hh => h (hz.mp hh))]

theorem sumBits (bits : List Bool) : (bits.map (bit (p := p))).sum = (bits.count true : ZMod p) := by
  induction bits with
  | nil => simp
  | cons b bs ih => cases b <;> simp [bit, ih, add_comm]

theorem sumApply (fs : List (α → ZMod p)) (x : α) :
    fs.sum x = (fs.map (fun f => f x)).sum := by induction fs <;> simp_all

theorem gateFits (op : GateOp) (hop : op ∈ ({GateOp.and, GateOp.or, GateOp.not,
    GateOp.mod p} : Set GateOp)) (G : Finset α) (l : ℕ) (hl : 1 ≤ l)
    (fs : List (α → ZMod p)) (bits : α → List Bool)
    (hf : ∀ f ∈ fs, f ∈ space v k)
    (he : ∀ x ∈ G, fs.map (fun f => f x) = (bits x).map bit) :
    Fits v p (k*((p-1)*l)) l G (fun x => op.eval (bits x)) := by
  have hp : 1 ≤ p-1 := by have := (Fact.out : p.Prime).two_le; omega
  have hk : k ≤ k*((p-1)*l) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hp hl)
  have ha (x : α) (hx : x ∈ G) (a : ZMod p) :
      (∀ f ∈ fs, f x = a) ↔ ∀ b ∈ bits x, bit b = a := by
    have h := congrArg (fun bs : List (ZMod p) => ∀ z ∈ bs, z = a) (he x hx)
    simpa only [List.forall_mem_map] using Iff.of_eq h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl | rfl | rfl
  · apply fitsZero G _ (fs.map fun f => 1-f)
    · simpa only [List.forall_mem_map] using fun f (h : f ∈ fs) => (space (p := p) v k).sub_mem (one_mem _ _) (hf f h)
    · intro x hx
      simp only [GateOp.eval, List.all_eq_true, id_eq, List.forall_mem_map,
        Pi.sub_apply, Pi.one_apply, sub_eq_zero, eq_comm (a := (1 : ZMod p))]
      simpa [bit_one] using (ha x hx 1).symm
  · have h : Fits v p (k*((p-1)*l)) l G (fun x => !((bits x).any id)) := by
      apply fitsZero G _ fs hf
      intro x hx
      simpa [bit_zero] using (ha x hx 0).symm
    simpa [GateOp.eval] using fitsNot h
  · have hh : fs.headD 0 ∈ space v k := by
      cases fs with
      | nil => exact (space _ _).zero_mem
      | cons f fs => exact hf f (.head _)
    apply fitsExact G _ l (q := 1 - fs.headD 0)
      (enlarge _ hk ((space (p := p) v k).sub_mem (one_mem _ _) hh))
    intro x hx
    have h := congrArg (fun bs : List (ZMod p) => bs.headD 0) (he x hx)
    have h₁ : (fs.map (fun f => f x)).headD 0 = fs.headD 0 x := by cases fs <;> rfl
    have h₂ : ((bits x).map (bit (p := p))).headD 0 = bit ((bits x).headD false) := by
      cases bits x <;> rfl
    change (fs.map _).headD 0 = _ at h
    rw [h₁,h₂] at h
    change 1 - fs.headD 0 x = bit (!((bits x).headD false))
    rw [bit_not,h]
  · have hh : fs.sum ∈ space v k := by
      clear he ha
      induction fs with
      | nil => exact (space _ _).zero_mem
      | cons f fs ih =>
        rw [List.sum_cons]
        exact (space _ _).add_mem (hf f (.head _)) (ih (fun z hz => hf z (.tail _ hz)))
    have hle : k*(p-1) ≤ k*((p-1)*l) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hl)
    apply fitsExact G _ l (q := 1 - fs.sum^(p-1))
      (enlarge _ hle ((space (p := p) v _).sub_mem (one_mem _ _) (pow_mem hh _)))
    intro x hx
    simp [GateOp.eval, modBit, sumApply, he x hx, sumBits]

open PEqualNP.CircuitLowerBounds

def dMax (ds : List ℕ) (g : Gate) := (g.inputs.map (fun i => ds.getD i 0)).foldr max 0

def dStep (ds : List ℕ) (g : Gate) := ds ++ [dMax ds g + 1]

def values (w : List Bool) (g : Gate) := g.inputs.map fun i => w.getD i false

def wStep (w : List Bool) (g : Gate) := w ++ [g.op.eval (values w g)]

theorem leFoldMax {k : ℕ} (L : List ℕ) (h : k ∈ L) : k ≤ L.foldr max 0 := by
  induction L with
  | nil => simp at h
  | cons n ns ih =>
    rcases List.mem_cons.mp h with rfl | hm
    · exact le_max_left _ _
    · exact (ih hm).trans (le_max_right _ _)

theorem getSnoc {β : Type} (a b : β) (L : List β) (i : ℕ) :
    (L ++ [a]).getD i b = if i = L.length then a else L.getD i b := by
  by_cases h : i < L.length
  · rw [List.getD_append _ _ _ _ h]
    simp [Nat.ne_of_lt h]
  · rw [List.getD_append_right _ _ _ _ (by omega)]
    by_cases he : i = L.length
    · simp [he]
    · rw [List.getD_eq_default L b (by omega), List.getD_eq_default [a] b (by simp; omega)]
      simp [he]

variable {m p : ℕ} [Fact p.Prime] {α : Type} {v : α → Cube m}

theorem walk (l : ℕ) (hl : 1 ≤ l) (gs : List Gate)
    (hb : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not, GateOp.mod p} : Set GateOp))
    (G : Finset α) (ds : List ℕ) (ws : α → List Bool) (q : ℕ → α → ZMod p)
    (hLen : ∀ x ∈ G, (ws x).length = ds.length)
    (hq : ∀ i, q i ∈ space v (((p-1)*l)^(ds.getD i 0)))
    (he : ∀ x ∈ G, ∀ i, q i x = bit ((ws x).getD i false)) :
    ∃ T ⊆ G, 2^l * (G.card-T.card) ≤ gs.length * G.card ∧
      ∃ r : ℕ → α → ZMod p,
        (∀ i, r i ∈ space v (((p-1)*l)^((gs.foldl dStep ds).getD i 0))) ∧
        ∀ x ∈ T, ∀ i, r i x = bit ((gs.foldl wStep (ws x)).getD i false) := by
  classical
  induction gs generalizing G ds ws q with
  | nil => exact ⟨G, Finset.Subset.rfl, by simp, q, hq, he⟩
  | cons g gs ih =>
    let K := ((p-1)*l)^(dMax ds g)
    have hpos : 0 < (p-1)*l := Nat.mul_pos (by have := (Fact.out : p.Prime).two_le; omega) hl
    have hfs : ∀ f ∈ g.inputs.map q, f ∈ space v K := by
      intro f hf
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hf
      exact enlarge _ (Nat.pow_le_pow_right hpos (leFoldMax _ (List.mem_map_of_mem hi))) (hq i)
    have hvals (x : α) (hx : x ∈ G) :
        (g.inputs.map q).map (fun f => f x) = (values (ws x) g).map bit := by
      simp only [values,List.map_map,Function.comp_def]
      exact List.map_congr_left (fun i _ => he x hx i)
    obtain ⟨A,hAG,hErr,f,hf,hEval⟩ :=
      gateFits g.op (hb g (.head _)) G l hl _ _ hfs hvals
    let qq := Function.update q ds.length f
    have hq' (i : ℕ) : qq i ∈ space v (((p-1)*l)^((dStep ds g).getD i 0)) := by
      rw [dStep, getSnoc]
      by_cases hh : i = ds.length
      · subst i
        simpa [qq, K, pow_succ] using hf
      · simpa [qq, hh] using hq i
    have he' (x : α) (hx : x ∈ A) (i : ℕ) :
        qq i x = bit ((wStep (ws x) g).getD i false) := by
      rw [wStep, getSnoc, hLen x (hAG hx)]
      by_cases hh : i = ds.length
      · subst i
        simpa [qq] using hEval x hx
      · simpa [qq,hh] using he x (hAG hx) i
    obtain ⟨T,hTA,hcost,r,hr,hre⟩ := ih (fun z hz => hb z (.tail _ hz)) A
      (dStep ds g) (fun x => wStep (ws x) g) qq
      (fun x hx => by simp [wStep,dStep,hLen x (hAG hx)]) hq' he'
    refine ⟨T,hTA.trans hAG,?_,r,hr,hre⟩
    have ha := Finset.card_le_card hAG
    have ht := Finset.card_le_card hTA
    have hdiff : G.card-T.card = (G.card-A.card) + (A.card-T.card) := by omega
    rw [hdiff,Nat.mul_add,List.length_cons,Nat.succ_mul]
    exact (Nat.add_le_add hErr (hcost.trans (Nat.mul_le_mul_left _ ha))).trans_eq (Nat.add_comm _ _)

def inputBits (x : Cube m) : List Bool := List.ofFn (fun i : Fin m => decide (i ∈ x))

theorem inputCount (x : Cube m) : (inputBits x).count true = x.card := by
  simp [inputBits, List.count_ofFn]

theorem circuitFit (C : Circuit) (l : ℕ) (hl : 1 ≤ l)
    (hb : ∀ g ∈ C.gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not, GateOp.mod p} : Set GateOp)) :
    ∃ T : Finset (Cube m), 2^l * (2^m-T.card) ≤ C.size * 2^m ∧
      ∃ f ∈ space (p := p) (id : Cube m → Cube m) (((p-1)*l)^(C.depth m)),
        ∀ x ∈ T, f x = bit (C.eval (inputBits x)) := by
  classical
  let q (i : ℕ) : Cube m → ZMod p := if h : i < m then mon id {⟨i,h⟩} else 0
  have hd (i : ℕ) : (List.replicate m 0).getD i 0 = 0 := by
    by_cases h : i < m
    · exact List.getD_replicate _ h
    · exact List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt h)
  have hq (i : ℕ) : q i ∈ space id (((p-1)*l)^((List.replicate m 0).getD i 0)) := by
    rw [hd,pow_zero]
    dsimp [q]
    split
    · exact mon_mem _ (by simp)
    · exact (space _ _).zero_mem
  have he (x : Cube m) (_ : x ∈ (Finset.univ : Finset (Cube m))) (i : ℕ) :
      q i x = bit ((inputBits x).getD i false) := by
    by_cases h : i < m
    · simp [inputBits, q,h, List.getD_eq_getElem?_getD, mon,bit]
    · simp [inputBits, q,h, List.getD_eq_getElem?_getD,bit]
  obtain ⟨T,_,hc,r,hr,hre⟩ := walk l hl C.gates hb Finset.univ (List.replicate m 0)
    inputBits q (fun x _ => by simp [inputBits]) hq he
  refine ⟨T,?_,r C.output,hr _,fun x hx => hre x hx _⟩
  simpa [Circuit.size,Fintype.card_finset] using hc

end

private theorem thrBound : ∀ (p m t d l : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), p.Prime → 1 ≤ l →
  (∀ g ∈ C.gates, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and, PEqualNP.CircuitLowerBounds.GateOp.or, PEqualNP.CircuitLowerBounds.GateOp.not, PEqualNP.CircuitLowerBounds.GateOp.mod p} : Set PEqualNP.CircuitLowerBounds.GateOp)) →
  C.depth m ≤ d →
  C.Decides ({x : List Bool | t ≤ x.count true} : Language Bool) m →
  2 ^ l * (2 ^ m - ∑ i ∈ Finset.range (max (t - 1) (m - t) + ((p - 1) * l) ^ d + 1), m.choose i) ≤ C.size * 2 ^ m := by
  intro p m t d l C hp hl hb hd hc
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨T,hcost,f,hf,he⟩ := circuitFit (m := m) C l hl hb
  have hpos : 0 < (p-1)*l := Nat.mul_pos (by have := hp.two_le; omega) hl
  have hf' := enlarge id (Nat.pow_le_pow_right hpos hd) hf
  have hr := restrict_mem hf' (Subtype.val : ↥T → _)
  have hlow := lower T t (((p-1)*l)^d) (f ∘ Subtype.val) hr (by
    intro x
    change f x.val = _
    rw [he _ x.property]
    have hh := hc (inputBits x.val) (by simp [inputBits])
    change C.eval _ = true ↔ t ≤ (inputBits x.val).count true at hh
    rw [inputCount] at hh
    simp [bit,hh])
  exact (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left hlow _)).trans hcost

open CircuitLowerBounds

private def wire (a b : ℕ) (p : ℕ → ℕ) (i : ℕ) :=
  if i < a then p i else b + (i - a)

private def gate (f : ℕ → ℕ) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map f⟩

private def project (f : ℕ → ℕ) (C : Circuit) : Circuit :=
  ⟨C.gates.map (gate f), f C.output⟩

private theorem readWire {α : Type} (z : α) {a b : ℕ} {p : ℕ → ℕ}
    {u v : List α} (hu : u.length = a) (hv : v.length = b)
    (hp : ∀ i < a, p i < b) (h : ∀ i < a, v.getD (p i) z = u.getD i z)
    (s : List α) (i : ℕ) :
    (v ++ s).getD (wire a b p i) z = (u ++ s).getD i z := by
  by_cases hi : i < a
  · simp only [wire, ite_eq_left hi]
    rw [List.getD_append _ _ _ _ (hv ▸ hp i hi), List.getD_append _ _ _ _ (hu ▸ hi)]
    exact h i hi
  · simp only [wire, ite_eq_right hi, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega : v.length ≤ b + (i-a)),
      List.getElem?_append_right (by omega : u.length ≤ i), hu, hv, Nat.add_sub_cancel_left]

private def step {α : Type} (z : α) (act : GateOp → List α → α) (w : List α) (g : Gate) :=
  w ++ [act g.op (g.inputs.map fun i => w.getD i z)]

private theorem simulate {α : Type} (z : α) (act : GateOp → List α → α)
    {a b : ℕ} {p : ℕ → ℕ} {u v : List α} (hu : u.length = a) (hv : v.length = b)
    (hp : ∀ i < a, p i < b) (h : ∀ i < a, v.getD (p i) z = u.getD i z)
    (gs : List Gate) (s : List α) (i : ℕ) :
    ((gs.map (gate (wire a b p))).foldl (step z act) (v ++ s)).getD (wire a b p i) z =
      (gs.foldl (step z act) (u ++ s)).getD i z := by
  induction gs generalizing s with
  | nil => exact readWire z hu hv hp h s i
  | cons g gs ih =>
    simp only [List.map_cons, List.foldl_cons, step, gate, List.map_map, Function.comp_def,
      readWire z hu hv hp h, List.append_assoc]
    apply ih

private def row : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m+1, q => if q < (m+1).choose 2 then row m q else m

private theorem triangle (j : ℕ) : (j+1).choose 2 = j + j.choose 2 := by
  simpa using Nat.choose_succ_succ j 1

private theorem rowBound {m q : ℕ} (h : q < (m+1).choose 2) : row m q < m := by
  induction m with
  | zero => simp at h
  | succ m ih =>
    simp only [row]
    split
    · exact Nat.lt_succ_of_lt (ih ‹_›)
    · omega

private theorem edgeBound {m i j : ℕ} (hij : i < j) (hj : j ≤ m) :
    j.choose 2 + i < (m+1).choose 2 := by
  have h := Nat.choose_le_choose 2 (Nat.succ_le_succ hj)
  change (j+1).choose 2 ≤ (m+1).choose 2 at h
  rw [triangle j] at h
  omega

private theorem edgeRow {m i j : ℕ} (hij : i < j) (hj : j ≤ m) :
    row m (j.choose 2 + i) = j-1 := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : j ≤ m
    · simp [row, edgeBound hij h, ih h]
    · have he : j = m+1 := by omega
      subst j
      simp [row]

private def edges (m : ℕ) (x : List Bool) :=
  List.ofFn fun q : Fin ((m+1).choose 2) => x.getD (row m q) false

private theorem lenEdges (m : ℕ) (x : List Bool) : (edges m x).length = (m+1).choose 2 := by
  simp [edges]

private theorem readEdge {m q : ℕ} (x : List Bool) (hq : q < (m+1).choose 2) :
    (edges m x).getD q false = x.getD (row m q) false := by
  simp [edges, List.getD_eq_getElem?_getD, hq]

private def good (m : ℕ) (x : List Bool) : Finset (Fin (m+1)) :=
  (Finset.univ.filter fun i : Fin m => x.getD i.val false = true).map (Fin.succEmb m)

private theorem goodCard {m : ℕ} {x : List Bool} (hx : x.length = m) :
    (good m x).card = x.count true := by
  have he : (List.ofFn fun i : Fin m => x.getD i.val false) = x := by
    apply List.ext_getElem
    · simpa using hx.symm
    · intro i hi hi'
      rw [List.getElem_ofFn]
      exact List.getD_eq_getElem _ _ hi'
  rw [← he, List.count_ofFn]
  simp [good]

private theorem memGood {m : ℕ} {x : List Bool} {j : Fin (m+1)} :
    j ∈ good m x ↔ j ≠ 0 ∧ x.getD (j.val-1) false = true := by
  rcases Fin.eq_zero_or_eq_succ j with hj | ⟨i, hi⟩
  · subst j
    simp [good, Finset.mem_map]
  · subst j
    simp [good, Finset.mem_map]

private theorem clique {m k : ℕ} {x : List Bool} (hx : x.length = m) (hk : 1 ≤ k) :
    (∃ S : Finset (Fin (m+1)), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, i.val < j.val →
      (edges m x).getD (j.val * (j.val-1) / 2 + i.val) false = true) ↔
        k-1 ≤ x.count true := by
  have bit (i j : Fin (m+1)) (hij : i.val < j.val) :
      (edges m x).getD (j.val * (j.val-1) / 2 + i.val) false = x.getD (j.val-1) false := by
    have hj : j.val ≤ m := Nat.le_of_lt_succ j.isLt
    rw [← Nat.choose_two_right, readEdge x (edgeBound hij hj), edgeRow hij hj]
  constructor
  · rintro ⟨S, hS, hcl⟩
    have hn : S.Nonempty := Finset.card_pos.mp (by omega)
    let a := S.min' hn
    have ha : a ∈ S := S.min'_mem hn
    have hs : S.erase a ⊆ good m x := by
      intro j hj
      obtain ⟨hne, hj⟩ := Finset.mem_erase.mp hj
      have hlt : a < j := lt_of_le_of_ne (S.min'_le j hj) (Ne.symm hne)
      have hv : a.val < j.val := hlt
      apply memGood.mpr
      refine ⟨?_, ?_⟩
      · intro hz
        subst j
        exact (Nat.not_lt_zero _) hv
      · rw [← bit a j hv]
        exact hcl a ha j hj hv
    have hcard := Finset.card_le_card hs
    rwa [Finset.card_erase_of_mem ha, hS, goodCard hx] at hcard
  · intro h
    have hzero : (0 : Fin (m+1)) ∉ good m x := fun hz => (memGood.mp hz).1 rfl
    have hcard : k ≤ (insert 0 (good m x)).card := by
      rw [Finset.card_insert_of_notMem hzero, goodCard hx]
      omega
    obtain ⟨S, hS, hc⟩ := Finset.exists_subset_card_eq hcard
    refine ⟨S, hc, ?_⟩
    intro i _ j hj hij
    rw [bit i j hij]
    rcases Finset.mem_insert.mp (hS hj) with hz | hg
    · subst j
      exact False.elim ((Nat.not_lt_zero _) hij)
    · exact (memGood.mp hg).2

private def reduceC (m : ℕ) (C : Circuit) :=
  project (wire ((m+1).choose 2) m (row m)) C

private theorem depthEq (m : ℕ) (C : Circuit) :
    (reduceC m C).depth m = C.depth ((m+1).choose 2) := by
  let a := (m+1).choose 2
  have h (i : ℕ) (hi : i < a) :
      (List.replicate m 0).getD (row m i) 0 = (List.replicate a 0).getD i (0 : ℕ) := by
    have hr : row m i < m := rowBound hi
    simp [List.getD_eq_getElem?_getD, hi, hr]
  have hs := simulate 0 (fun _ v => v.foldr max 0 + 1)
    (List.length_replicate (n := a) (a := (0 : ℕ)))
    (List.length_replicate (n := m) (a := (0 : ℕ))) (fun _ hi => rowBound hi) h C.gates [] C.output
  simp only [List.append_nil] at hs
  exact hs

private theorem evalEq {m : ℕ} (C : Circuit) {x : List Bool} (hx : x.length = m) :
    (reduceC m C).eval x = C.eval (edges m x) := by
  have hs := simulate false GateOp.eval (lenEdges m x) hx (fun _ hi => rowBound hi)
    (fun _ hi => (readEdge x hi).symm) C.gates [] C.output
  simp only [List.append_nil] at hs
  exact hs

private theorem ops (m : ℕ) (C : Circuit) :
    (reduceC m C).gates.map Gate.op = C.gates.map Gate.op := by
  simp [reduceC, project, gate, List.map_map, Function.comp_def]


private theorem toThreshold : ∀ (n k : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), 1 ≤ k → k ≤ n →
  C.Decides ({x : List Bool | ∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true} : Language Bool) (n * (n - 1) / 2) →
  ∃ P : PEqualNP.CircuitLowerBounds.Circuit, P.gates.map (fun g => g.op) = C.gates.map (fun g => g.op) ∧
    P.depth (n - 1) ≤ C.depth (n * (n - 1) / 2) ∧
    P.Decides ({x : List Bool | k - 1 ≤ x.count true} : Language Bool) (n - 1) := by
  intro n k C hk hkn hc
  cases n with
  | zero => omega
  | succ m =>
    rw [← Nat.choose_two_right] at hc ⊢
    refine ⟨reduceC m C, ops m C,
      (depthEq m C).le, ?_⟩
    intro x hx
    rw [evalEq C (show x.length = m from hx)]
    exact (hc _ (lenEdges m x)).trans (clique hx hk)

private def selectWire (a b cap i : ℕ) : ℕ :=
  if i < b then i else if i < a then b + cap else b + (i-a)

private theorem selectRead {α : Type} {a b cap : ℕ} (hab : b ≤ a)
    (z : α) (v s : List α) (hv : v.length = b) (hs : s.length ≤ cap) (i : ℕ) :
    (v ++ s).getD (selectWire a b cap i) z =
      ((v ++ List.replicate (a-b) z) ++ s).getD i z := by
  have hu : (v ++ List.replicate (a-b) z).length = a := by simp [hv]; omega
  by_cases hb : i < b
  · rw [selectWire, ite_eq_left hb, List.getD_append _ _ _ _ (by omega),
      List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
  · rw [selectWire, ite_eq_right hb]
    by_cases ha : i < a
    · rw [ite_eq_left ha, List.getD_append (v ++ List.replicate (a-b) z) s z i (by omega)]
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_none (by simp only [List.length_append, hv]; omega),
        List.getElem?_append_right (by omega), List.getElem?_replicate, ite_eq_left (by omega)]
      rfl
    · simp only [ite_eq_right ha, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega : v.length ≤ b + (i-a)),
        List.getElem?_append_right (by omega : (v ++ List.replicate (a-b) z).length ≤ i),
        hv, hu, Nat.add_sub_cancel_left]

private theorem selectSim {α : Type} {a b cap : ℕ} (hab : b ≤ a)
    (z : α) (act : GateOp → List α → α) (v : List α) (hv : v.length = b)
    (gs : List Gate) (s : List α) (hs : s.length + gs.length ≤ cap) (i : ℕ) :
    ((gs.map (gate (selectWire a b cap))).foldl (step z act) (v ++ s)).getD
      (selectWire a b cap i) z =
    (gs.foldl (step z act) ((v ++ List.replicate (a-b) z) ++ s)).getD i z := by
  induction gs generalizing s with
  | nil => exact selectRead hab z v s hv (by simpa using hs) i
  | cons g gs ih =>
    have hcap : s.length ≤ cap := by simp only [List.length_cons] at hs; omega
    simp only [List.map_cons, List.foldl_cons, step, gate, List.map_map, Function.comp_def,
      selectRead hab z v s hv hcap]
    rw [List.append_assoc v s, List.append_assoc (v ++ List.replicate (a-b) z) s]
    apply ih
    simp only [List.length_append, List.length_cons, List.length_nil] at hs ⊢
    omega

private def shrink (a b : ℕ) (C : Circuit) :=
  project (selectWire a b C.size) C

private theorem shrinkDepth {a b : ℕ} (hab : b ≤ a) (C : Circuit) :
    (shrink a b C).depth b = C.depth a := by
  have h := selectSim (cap := C.size) hab 0 (fun _ v => v.foldr max 0 + 1)
    (List.replicate b 0) (List.length_replicate) C.gates [] (by simp [Circuit.size]) C.output
  rw [← List.replicate_add, Nat.add_sub_of_le hab] at h
  simp only [List.append_nil] at h
  exact h

private theorem shrinkEval {a b : ℕ} (hab : b ≤ a) (C : Circuit) (x : List Bool)
    (hx : x.length = b) :
    (shrink a b C).eval x = C.eval (x ++ List.replicate (a-b) false) := by
  have h := selectSim (cap := C.size) hab false GateOp.eval x hx C.gates []
    (by simp [Circuit.size]) C.output
  simp only [List.append_nil] at h
  exact h


private theorem midpoint (s : ℕ) :
    (2*s+1)*s.centralBinom^2 ≤ (2^(2*s))^2 := by
  induction s with
  | zero => decide
  | succ s ih =>
    have hrec := congrArg (fun a : ℕ => a^2) (Nat.succ_mul_centralBinom_succ s)
    have hf : (2*s+3)*(2*s+1) ≤ 4*(s+1)^2 := by nlinarith
    have h₁ := Nat.mul_le_mul_right ((2*s+1)*s.centralBinom^2) hf
    have h₂ := Nat.mul_le_mul_left (4*(s+1)^2) ih
    apply Nat.le_of_mul_le_mul_right (c := (s+1)^2) _ (by positivity)
    rw [show 2*(s+1) = 2*s+2 by omega, pow_add]
    nlinarith only [h₁, h₂, congrArg (fun v : ℕ => (2*s+3)*v) hrec]

private theorem belowMid (s : ℕ) :
    2*(∑ i ∈ Finset.range s, (2*s).choose i) ≤ 2^(2*s) := by
  have h := Nat.sum_range_choose (2*s)
  rw [show 2*s+1 = (s+1)+s by omega, Finset.sum_range_add] at h
  have hsym : ∑ i ∈ Finset.range s, (2*s).choose (s+1+i) =
      ∑ i ∈ Finset.range s, (2*s).choose i := by
    rw [← Finset.sum_range_reflect (Nat.choose (2*s)) s]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [← Nat.choose_symm (n := 2*s) (k := s+1+i) (by omega)]
    congr 1
    omega
  rw [hsym, Finset.sum_range_succ] at h
  omega

private theorem evenTail (s D : ℕ) (h : 16*(1+D)^2 ≤ 2*s+1) :
    2^(2*s) ≤ 4*(2^(2*s) - ∑ i ∈ Finset.range (s+D+1), (2*s).choose i) := by
  have h₁ := Nat.mul_le_mul_right (s.centralBinom^2) h
  have h₂ := midpoint s
  have hsq : (4*((D+1)*s.centralBinom))^2 ≤ (2^(2*s))^2 := by nlinarith only [h₁,h₂]
  have hb := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hsq
  have hside := belowMid s
  rw [Nat.add_assoc, Finset.sum_range_add]
  have hsum := Finset.sum_le_sum (s := Finset.range (D+1))
    (fun i _ => Nat.choose_le_middle (s+i) (2*s))
  simp only [Nat.mul_div_cancel_left _ (by decide : 0 < 2), Finset.sum_const,
    Finset.card_range, smul_eq_mul] at hsum
  change 4*((D+1)*(2*s).choose s) ≤ 2^(2*s) at hb
  omega

private theorem cliqueBound : ∀ (p n k d l : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), p.Prime → 1 ≤ l → 2 * k ≤ n + 1 → 16 * (1 + ((p - 1) * l) ^ d) ^ 2 ≤ 2 * k - 1 →
  (∀ g ∈ C.gates, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and, PEqualNP.CircuitLowerBounds.GateOp.or, PEqualNP.CircuitLowerBounds.GateOp.not, PEqualNP.CircuitLowerBounds.GateOp.mod p} : Set PEqualNP.CircuitLowerBounds.GateOp)) →
  C.depth (n * (n - 1) / 2) ≤ d →
  C.Decides ({x : List Bool | ∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true} : Language Bool) (n * (n - 1) / 2) →
  2 ^ l ≤ 4 * C.size := by
  intro p n k d l C hp hl hkn hwidth hb hd hc
  have hk : 1 ≤ k := by
    by_contra! hn
    have : k = 0 := by omega
    simp [this] at hwidth
  obtain ⟨P, hmap, hdep, hdec⟩ := toThreshold n k C hk (by omega) hc
  let a := n-1
  let b := 2*(k-1)
  have hab : b ≤ a := by dsimp [a,b]; omega
  let Q := shrink a b P
  have hsize : Q.size = C.size := by
    have h := congrArg List.length hmap
    simpa [Q, shrink, project, Circuit.size] using h
  have hops : ∀ g ∈ Q.gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not, GateOp.mod p} : Set GateOp) := by
    intro g hg
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (show g ∈ P.gates.map _ from hg)
    have hm : u.op ∈ C.gates.map (fun v => v.op) := by
      rw [← hmap]
      exact List.mem_map.mpr ⟨u, hu, rfl⟩
    obtain ⟨v, hv, he⟩ := List.mem_map.mp hm
    exact he ▸ hb v hv
  have hqd := (shrinkDepth hab P).le.trans (hdep.trans hd)
  have hdecQ : Q.Decides ({x : List Bool | k-1 ≤ x.count true} : Language Bool) b := by
    intro x hx
    rw [show Q.eval x = _ from shrinkEval hab P x hx]
    have he : (x ++ List.replicate (a-b) false).length = a := by
      simp only [List.length_append, List.length_replicate, hx]
      omega
    rw [hdec _ he]
    change (k-1 ≤ (x ++ List.replicate (a-b) false).count true) ↔ k-1 ≤ x.count true
    simp [List.count_replicate]
  let D := ((p-1)*l)^d
  have hmax : max (k-1-1) (b-(k-1)) = k-1 := by dsimp [b]; omega
  have hw := thrBound p b (k-1) d l Q hp hl hops hqd hdecQ
  rw [hmax, hsize] at hw
  have htail := evenTail (k-1) D (by dsimp [D]; omega)
  apply Nat.le_of_mul_le_mul_right (c := 2^b) _ (by positivity)
  calc
    2^l * 2^b ≤ 2^l * (4*(2^b - ∑ i ∈ Finset.range (k-1+D+1), b.choose i)) :=
      Nat.mul_le_mul_left _ htail
    _ = 4*(2^l * (2^b - ∑ i ∈ Finset.range (k-1+D+1), b.choose i)) := by ring
    _ ≤ 4*(C.size*2^b) := Nat.mul_le_mul_left _ hw
    _ = 4*C.size*2^b := by rw [Nat.mul_assoc]

private theorem thresholdSize {m t : ℕ} (P : Circuit) (ht : t < m)
    (hc : P.Decides ({x : List Bool | t ≤ x.count true} : Language Bool) m) :
    1 ≤ P.size := by
  by_contra! hz
  have hg : P.gates = [] := List.length_eq_zero_iff.mp (show P.gates.length = 0 by
    change P.gates.length < 1 at hz
    omega)
  let j : Fin m := ⟨P.output % m, Nat.mod_lt _ (by omega)⟩
  let S := Finset.univ.erase j
  have hcard : t ≤ S.card := by
    simp [S, Finset.card_erase_of_mem, show t ≤ m-1 by omega]
  have hv := (hc (inputBits S) (by simp [inputBits])).2
    (show t ≤ (inputBits S).count true by rwa [inputCount])
  by_cases ho : P.output < m
  · have hj : j = ⟨P.output, ho⟩ := Fin.ext (Nat.mod_eq_of_lt ho)
    simp [Circuit.eval, Circuit.wires, hg, inputBits, S, List.getD_eq_getElem?_getD, ho, hj] at hv
  · simp [Circuit.eval, Circuit.wires, hg, inputBits, S, List.getD_eq_getElem?_getD, ho] at hv

private theorem widthBound {A n d : ℕ} (hd : 1 ≤ d) (hA : 1 ≤ A)
    (hroot : 16 * (A : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (2 * (d : ℝ)))) :
    16 * (1 + A ^ d) ^ 2 < n := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hpow := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 16 * (A : ℝ)) hroot (d*2)
  have hr : ((n : ℝ) ^ ((1 : ℝ) / (2 * (d : ℝ)))) ^ (d*2) = n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    push_cast
    rw [show 1 / (2 * (d : ℝ)) * ((d : ℝ) * 2) = 1 by field_simp, Real.rpow_one]
  rw [hr] at hpow
  have hN : (16*A)^(d*2) ≤ n := by exact_mod_cast hpow
  rw [pow_mul, mul_pow] at hN
  have h16 : 16 ≤ (16 : ℕ)^d := le_self_pow₀ (by decide) (by omega)
  have hsq := Nat.pow_le_pow_left (Nat.mul_le_mul_right (A^d) h16) 2
  have ha := one_le_pow₀ (n := d) hA
  have hab := le_self_pow₀ (n := 2) ha (by decide)
  nlinarith only [hsq, hN, ha, hab]

end PEqualNP.Outside.L_clb_825

theorem PEqualNP.Outside.L_clb_825 : ∀ (p d n : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), p.Prime → 1 ≤ d → 2 ≤ n →
  (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.mod p) →
  C.depth (n.choose 2) ≤ d →
  (∀ x : List Bool, x.length = n.choose 2 →
    (C.eval x = true ↔
      ∃ S : Finset (Fin n), S.card = ((n + 1) / 2) ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
        x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) →
  (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / (2 * (d : ℝ))) / (48 * ((p : ℝ) - 1))) ≤ 2 * (C.size : ℝ) := by
  intro p d n C hp hd hn hops hdepth hdec
  rw [Nat.choose_two_right] at hdepth hdec
  let x := (n : ℝ) ^ ((1 : ℝ) / (2 * (d : ℝ))) / (48 * ((p : ℝ) - 1))
  change (2 : ℝ) ^ x ≤ _
  have hpn := hp.two_le
  have hp' : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  by_cases hx : x ≤ 1
  · obtain ⟨P, hm, _, hc⟩ := L_clb_825.toThreshold n ((n+1)/2) C (by omega) (by omega) hdec
    have hs := L_clb_825.thresholdSize P (by omega) hc
    have he := congrArg List.length hm
    simp only [List.length_map] at he
    change 1 ≤ P.gates.length at hs
    rw [he] at hs
    have hs' : (1 : ℝ) ≤ C.size := by exact_mod_cast hs
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hx
    rw [Real.rpow_one] at h
    linarith
  · let l := ⌊x⌋₊ + 2
    have hfloor := Nat.floor_le (show 0 ≤ x by linarith)
    have hlu : (l : ℝ) ≤ 3*x := by dsimp [l]; push_cast; linarith
    have hxl : x+1 ≤ (l : ℝ) := by
      dsimp [l]
      push_cast
      linarith [Nat.lt_floor_add_one x]
    have hq : 0 < (p : ℝ) - 1 := by linarith
    have hxid : x * (48 * ((p : ℝ)-1)) = (n : ℝ) ^ ((1 : ℝ)/(2*(d : ℝ))) :=
      div_mul_cancel₀ _ (by positivity)
    have hsc := mul_le_mul_of_nonneg_left hlu hq.le
    have hr : 16 * (((p-1)*l : ℕ) : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ)/(2*(d : ℝ))) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
      nlinarith only [hxid, hsc]
    have hw := L_clb_825.widthBound hd (A := (p-1)*l)
      (Nat.mul_pos (by omega) (by dsimp [l]; omega)) hr
    have hb := L_clb_825.cliqueBound p n ((n+1)/2) d l C hp
      (by dsimp [l]; omega) (by omega) (by omega) hops hdepth hdec
    have hb' : (2 : ℝ)^l ≤ 4*(C.size : ℝ) := by exact_mod_cast hb
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hxl
    rw [Real.rpow_add (by norm_num), Real.rpow_one, Real.rpow_natCast] at h
    linarith
