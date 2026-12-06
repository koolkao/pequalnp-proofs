import Mathlib.Tactic
import Mathlib.Data.Rat.Floor
import Mathlib.Data.NNRat.Floor
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Combinatorics.SetFamily.Shadow
import Mathlib.Probability.ProbabilityMassFunction.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_526
private abbrev Sub (n : ℕ) := Finset (Fin n)
private def level (n a : ℕ) : Finset (Sub n) := Finset.univ.powersetCard a

private theorem mem_level {n a : ℕ} {s : Sub n} : s ∈ level n a ↔ s.card = a := by
  simp [level]

private theorem level_size (n a : ℕ) : (level n a).card = n.choose a := by
  simp [level]

private theorem downCount {n : ℕ} (s : Sub n) (a : ℕ) :
    ((level n a).filter (fun t => t ⊆ s)).card = s.card.choose a := by
  rw [← Finset.card_powersetCard]
  congr 1
  ext t
  simp [mem_level, Finset.mem_powersetCard, and_comm]

private theorem upCount {n : ℕ} (s : Sub n) {b : ℕ} (hb : b ≤ n) :
    ((level n b).filter (fun t => s ⊆ t)).card = (n-s.card).choose (n-b) := by
  rw [← show sᶜ.card = n-s.card by simp [Finset.card_compl], ← Finset.card_powersetCard]
  refine Finset.card_bij' (fun t _ => tᶜ) (fun t _ => tᶜ) ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨ht, h⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_powersetCard.mpr ⟨compl_le_compl h, by simp [Finset.card_compl, mem_level.mp ht]⟩
  · intro t ht
    obtain ⟨ht, h⟩ := Finset.mem_powersetCard.mp ht
    apply Finset.mem_filter.mpr
    refine ⟨mem_level.mpr ?_, ?_⟩
    · simp [Finset.card_compl, h, Nat.sub_sub_self hb]
    · simpa using compl_le_compl ht
  · intros; exact compl_compl _
  · intros; exact compl_compl _

private def family {n} (r : ℕ) (K : Sub n) := (level n r).filter (fun x => K ⊆ x)
private lemma memFam {n r} {K x : Sub n} : x ∈ family r K ↔ x.card = r ∧ K ⊆ x := by
  simp [family,mem_level]
private lemma famSize {n r} (K : Sub n) (hr : r ≤ n) (hk : K.card ≤ r) :
    (family r K).card = (n-K.card).choose (r-K.card) := by
  rw [family,upCount K hr,← Nat.choose_symm (k := n-r) (n := n-K.card) (by omega)]
  congr 1
  omega

private lemma factor {n r} (K : Sub n) (a : Fin n) (ha : a ∉ K) (hk : K.card < r) (hr : r ≤ n) :
    (family r (insert a K)).card * (n-K.card) = (family r K).card * (r-K.card) := by
  rw [famSize K hr hk.le,famSize _ hr (by simp [ha]; omega),Finset.card_insert_of_notMem ha]
  obtain ⟨N,hN⟩ := Nat.exists_eq_succ_of_ne_zero (show n-K.card ≠ 0 by omega)
  obtain ⟨R,hR⟩ := Nat.exists_eq_succ_of_ne_zero (show r-K.card ≠ 0 by omega)
  rw [show n-(K.card+1) = N by omega,show r-(K.card+1) = R by omega,hN,hR]
  rw [Nat.choose_succ_right_eq,Nat.choose_mul_succ_eq]

private lemma forceOne {n r} (K : Sub n) (a : Fin n) (ha : a ∉ K) (hk : K.card < r) (hr : r ≤ n)
    (E : Sub n → Prop) [DecidablePred E]
    (stable : ∀ x j, E x → E (insert a (x.erase j))) :
    ((family r K).filter E).card * (family r (insert a K)).card ≤
      ((family r (insert a K)).filter E).card * (family r K).card := by
  classical
  let G := (family r K).filter E
  let B := G.filter (fun x => a ∉ x)
  let A := (family r (insert a K)).filter E
  have splitG : B.card + A.card = G.card := by
    have eq : G.filter (fun x => a ∈ x) = A := by
      ext x
      simp [G,A,memFam,Finset.insert_subset_iff,and_assoc,and_comm]
    rw [← eq,Nat.add_comm]
    exact Finset.card_filter_add_card_filter_not ..
  let U := B.sigma (fun x => x \ K)
  let V := A.sigma (fun y => yᶜ)
  let f (p : (x : Sub n) × Fin n) : (y : Sub n) × Fin n := ⟨insert a (p.1.erase p.2),p.2⟩
  have info {x : Sub n} (hx : x ∈ B) : x.card = r ∧ K ⊆ x ∧ E x ∧ a ∉ x := by
    simpa [B,G,memFam,and_assoc] using hx
  have leUV : U.card ≤ V.card := by
    apply Finset.card_le_card_of_injOn f
    · rintro ⟨x,j⟩ h
      obtain ⟨hx,hj⟩ := Finset.mem_sigma.mp h
      obtain ⟨hc,hK,hE,hax⟩ := info hx
      obtain ⟨hjx,hjK⟩ := Finset.mem_sdiff.mp hj
      have haj : a ≠ j := by rintro rfl; exact hax hjx
      have hax' : a ∉ x.erase j := fun k => hax (Finset.mem_of_mem_erase k)
      apply Finset.mem_sigma.mpr
      constructor
      · refine Finset.mem_filter.mpr ⟨memFam.mpr ⟨?_,?_⟩,stable _ _ hE⟩
        · simp [f,hax',Finset.card_erase_of_mem hjx,hc]
          omega
        · exact Finset.insert_subset_insert _ (Finset.subset_erase.mpr ⟨hK,hjK⟩)
      · simp [f,haj.symm]
    · rintro ⟨x,j⟩ hx ⟨z,i⟩ hz he
      have hj : j = i := congrArg (fun p : (_ : Sub n) × Fin n => p.2) he
      subst i
      have eq := congrArg (fun p : (_ : Sub n) × Fin n => insert j (p.1.erase a)) he
      have h₁ := info (Finset.mem_sigma.mp hx).1
      have h₂ := info (Finset.mem_sigma.mp hz).1
      have hjx := (Finset.mem_sdiff.mp (Finset.mem_sigma.mp hx).2).1
      have hjz := (Finset.mem_sdiff.mp (Finset.mem_sigma.mp hz).2).1
      simpa [f,Finset.erase_insert,h₁.2.2.2,h₂.2.2.2,hjx,hjz] using eq
  have hU : U.card = B.card * (r-K.card) := by
    rw [Finset.card_sigma]
    calc
      _ = ∑ _x ∈ B, (r-K.card) := Finset.sum_congr rfl fun x hx => by
        rw [Finset.card_sdiff_of_subset (info hx).2.1,(info hx).1]
      _ = _ := by simp
  have hV : V.card = A.card * (n-r) := by
    rw [Finset.card_sigma]
    calc
      _ = ∑ _x ∈ A, (n-r) := Finset.sum_congr rfl fun x hx => by
        simp [Finset.card_compl,(memFam.mp (Finset.mem_filter.mp hx).1).1]
      _ = _ := by simp
  rw [hU,hV] at leUV
  have hG : G.card * (r-K.card) ≤ A.card * (n-K.card) := by
    rw [← splitG,Nat.add_mul,show n-K.card = (n-r)+(r-K.card) by omega,Nat.mul_add]
    omega
  change G.card * _ ≤ A.card * _
  apply Nat.le_of_mul_le_mul_right (c := n-K.card) _ (by omega)
  calc
    _ = G.card * ((family r (insert a K)).card * (n-K.card)) := by ring
    _ = (G.card * (r-K.card)) * (family r K).card := by rw [factor K a ha hk hr]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ hG
    _ = _ := by ring

private lemma forceMany {n r} (K P : Sub n) (hKP : K ⊆ P) (hr : r ≤ n)
    (E : Sub n → Prop) [DecidablePred E]
    (stable : ∀ a ∈ P \ K, ∀ x j, E x → E (insert a (x.erase j))) :
    ((family r K).filter E).card * (family r P).card ≤
      ((family r P).filter E).card * (family r K).card := by
  classical
  by_cases hp : P.card ≤ r
  · have pos (T : Sub n) (h : T ⊆ P) : 0 < (family r T).card := by
      rw [famSize _ hr ((Finset.card_le_card h).trans hp)]
      apply Nat.choose_pos
      omega
    have aux (S : Sub n) (hS : S ⊆ P \ K) :
        ((family r K).filter E).card * (family r (K ∪ S)).card ≤
          ((family r (K ∪ S)).filter E).card * (family r K).card := by
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        have h₁ := Finset.insert_subset_iff.mp hS
        have h₂ := ih h₁.2
        have hnot : a ∉ K ∪ S := by simp [ha,(Finset.mem_sdiff.mp h₁.1).2]
        have incl : insert a (K ∪ S) ⊆ P := by
          apply Finset.insert_subset_iff.mpr
          exact ⟨(Finset.mem_sdiff.mp h₁.1).1,Finset.union_subset hKP (h₁.2.trans Finset.sdiff_subset)⟩
        have hc := (Finset.card_le_card incl).trans hp
        rw [Finset.card_insert_of_notMem hnot] at hc
        have h₃ := forceOne (K ∪ S) a hnot (by omega) hr E (stable a h₁.1)
        rw [Finset.union_insert]
        apply Nat.le_of_mul_le_mul_right (c := (family r (K ∪ S)).card) _ (pos _ (Finset.union_subset hKP (h₁.2.trans Finset.sdiff_subset)))
        calc
          _ = (((family r K).filter E).card * (family r (K ∪ S)).card) * (family r (insert a (K ∪ S))).card := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ h₂
          _ = (((family r (K ∪ S)).filter E).card * (family r (insert a (K ∪ S))).card) * (family r K).card := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ h₃
          _ = _ := by ring
    have he : K ∪ (P \ K) = P := by ext; simp; grind
    simpa only [he] using aux (P \ K) (Finset.Subset.refl _)
  · have he : family r P = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have h := memFam.mp hx
      exact hp ((Finset.card_le_card h.2).trans h.1.le)
    simp [he]

private lemma petals {n r p} (K : Sub n) (P : Fin p → Sub n) (hr : r ≤ n)
    (hK : ∀ i, K ⊆ P i) (hI : ∀ i j, i ≠ j → P i ∩ P j = K) (s : Finset (Fin p)) :
    ((family r K).filter (fun x => ∀ i ∈ s, ¬ P i ⊆ x)).card * (family r K).card ^ s.card ≤
      (family r K).card * ∏ i ∈ s, ((family r K).filter (fun x => ¬ P i ⊆ x)).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let E (x : Sub n) := ∀ j ∈ s, ¬ P j ⊆ x
    have stable (a) (ha : a ∈ P i \ K) (x : Sub n) (j : Fin n) (hx : E x) : E (insert a (x.erase j)) := by
      intro q hq hsub
      apply hx q hq
      intro e he
      rcases Finset.mem_insert.mp (hsub he) with rfl|h
      · have hmem : e ∈ P i ∩ P q := Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp ha).1,he⟩
        rw [hI i q (fun heq => hi (heq ▸ hq))] at hmem
        exact ((Finset.mem_sdiff.mp ha).2 hmem).elim
      · exact Finset.mem_of_mem_erase h
    have hc := forceMany K (P i) (hK i) hr E stable
    let N := family r K
    let G := N.filter E
    have hP : N.filter (fun x => P i ⊆ x) = family r (P i) := by
      ext x
      simp [N,memFam]
      grind [Finset.Subset.trans]
    have hGP : G.filter (fun x => P i ⊆ x) = (family r (P i)).filter E := by
      rw [← hP]
      ext x
      simp [G,and_assoc,and_comm]
    have hNew : (N.filter (fun x => ∀ j ∈ insert i s, ¬ P j ⊆ x)) =
        G.filter (fun x => ¬ P i ⊆ x) := by ext; simp [G,E,and_comm,and_left_comm]
    have h₁ := Finset.card_filter_add_card_filter_not (s := N) (fun x => P i ⊆ x)
    have h₂ := Finset.card_filter_add_card_filter_not (s := G) (fun x => P i ⊆ x)
    rw [hP] at h₁
    rw [hGP] at h₂
    have one : (G.filter (fun x => ¬ P i ⊆ x)).card * N.card ≤
        G.card * (N.filter (fun x => ¬ P i ⊆ x)).card := by
      change G.card * _ ≤ _ * N.card at hc
      nlinarith only [hc,congrArg (· * G.card) h₁,congrArg (· * N.card) h₂]
    change (N.filter _).card * N.card ^ _ ≤ N.card * _
    rw [hNew,Finset.card_insert_of_notMem hi,pow_succ,Finset.prod_insert hi]
    calc
      _ = ((G.filter (fun x => ¬ P i ⊆ x)).card * N.card) * N.card ^ s.card := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ one
      _ = (G.card * N.card ^ s.card) * (N.filter (fun x => ¬ P i ⊆ x)).card := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ ih
      _ = _ := by ring

private lemma moment {n} (w : Sub n → ℝ) (l : ℕ) :
    (∑ L ∈ level n l, ∑ x : Sub n, if L ⊆ x then w x else 0) =
      ∑ x : Sub n, (x.card.choose l : ℝ) * w x := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [← downCount]
  simp [← Finset.sum_filter]

private lemma weights {n l a d} (ν π : Sub n → ℝ) (ε δ : ℝ)
    (hν : ∀ x, 0 ≤ ν x) (hπ : ∀ x, 0 ≤ π x)
    (sν : ∑ x, ν x = 1) (sπ : ∑ x, π x = 1)
    (szν : ∀ x, ν x ≠ 0 → x.card ≤ a+d) (szπ : ∀ x, π x ≠ 0 → a ≤ x.card)
    (lo : ∀ L : Sub n, L.card = l → 1-ε ≤ ∑ x : Sub n, if L ⊆ x then ν x else 0)
    (hi : ∀ L : Sub n, L.card = l+1 → (∑ x : Sub n, if L ⊆ x then π x else 0) ≤ δ) :
    (1-ε) * (n.choose l : ℝ) ≤ ((min n (a+d)).choose l : ℝ) ∧
    (a.choose (l+1) : ℝ) ≤ δ * (n.choose (l+1) : ℝ) ∧ a ≤ n := by
  classical
  constructor
  · calc
      _ = ∑ _L ∈ level n l, (1-ε) := by simp [level_size,mul_comm]; ring
      _ ≤ _ := Finset.sum_le_sum (fun L hL => lo L (mem_level.mp hL))
      _ = _ := moment ν l
      _ ≤ ∑ x : Sub n, ((min n (a+d)).choose l : ℝ) * ν x := by
        apply Finset.sum_le_sum
        intro x _
        by_cases h : ν x = 0
        · simp [h]
        · apply mul_le_mul_of_nonneg_right _ (hν x)
          exact_mod_cast Nat.choose_le_choose l (le_min (by simpa using x.card_le_univ) (szν x h))
      _ = _ := by rw [← Finset.mul_sum,sν,mul_one]
  constructor
  · calc
      _ = ∑ x : Sub n, (a.choose (l+1) : ℝ) * π x := by rw [← Finset.mul_sum,sπ,mul_one]
      _ ≤ _ := Finset.sum_le_sum (fun x _ => show (a.choose (l+1) : ℝ) * π x ≤ (x.card.choose (l+1) : ℝ) * π x by
        by_cases h : π x = 0
        · simp [h]
        · exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_choose _ (szπ x h)) (hπ x))
      _ = _ := (moment π (l+1)).symm
      _ ≤ ∑ _L ∈ level n (l+1), δ := Finset.sum_le_sum (fun L hL => hi L (mem_level.mp hL))
      _ = _ := by simp [level_size,mul_comm]
  · by_contra! bad
    have zero (x : Sub n) : π x = 0 := by
      by_contra h
      have hh := szπ x h
      have := x.card_le_univ
      simp at this
      omega
    simp [zero] at sπ

private lemma ratioTop {a n : ℕ} (h : a ≤ n) (l : ℕ) :
    a.choose l * n^l ≤ n.choose l * a^l := by
  induction l with
  | zero => simp
  | succ l ih =>
    by_cases hl : l < a
    · have hstep : (a-l)*n ≤ (n-l)*a := by
        nlinarith [Nat.sub_add_cancel (by omega : l ≤ a),Nat.sub_add_cancel (by omega : l ≤ n),
          Nat.mul_le_mul_left l h,congrArg (· * n) (Nat.sub_add_cancel (by omega : l ≤ a)),
          congrArg (· * a) (Nat.sub_add_cancel (by omega : l ≤ n))]
      apply Nat.le_of_mul_le_mul_right (c := l+1) _ (by omega)
      calc
        _ = (a.choose (l+1)*(l+1)) * (n^l*n) := by rw [pow_succ]; ring
        _ = (a.choose l*n^l)*((a-l)*n) := by rw [Nat.choose_succ_right_eq]; ring
        _ ≤ _ := Nat.mul_le_mul ih hstep
        _ = (n.choose (l+1)*(l+1)) * (a^l*a) := by rw [Nat.choose_succ_right_eq]; ring
        _ = _ := by rw [pow_succ]; ring
    · simp [Nat.choose_eq_zero_of_lt (by omega : a < l+1)]

private lemma ratioLow {a n : ℕ} (l : ℕ) :
    n.choose (l+1) * (a-l)^(l+1) ≤ a.choose (l+1) * n^(l+1) := by
  have aux (p : ℕ) (hp : p ≤ l+1) :
      n.choose p * (a-l)^p ≤ a.choose p * n^p := by
    induction p with
    | zero => simp
    | succ p ih =>
      have hstep : (n-p)*(a-l) ≤ (a-p)*n := by
        rw [mul_comm]
        exact Nat.mul_le_mul (Nat.sub_le_sub_left (by omega) _) (Nat.sub_le ..)
      apply Nat.le_of_mul_le_mul_right (c := p+1) _ (by omega)
      calc
        _ = (n.choose (p+1)*(p+1)) * ((a-l)^p*(a-l)) := by rw [pow_succ]; ring
        _ = (n.choose p*(a-l)^p)*((n-p)*(a-l)) := by rw [Nat.choose_succ_right_eq]; ring
        _ ≤ _ := Nat.mul_le_mul (ih (by omega)) hstep
        _ = (a.choose (p+1)*(p+1)) * (n^p*n) := by rw [Nat.choose_succ_right_eq]; ring
        _ = _ := by rw [pow_succ]; ring
  exact aux _ le_rfl

private lemma upperPower {n l A : ℕ} {z : ℝ} (hln : l ≤ n) (hA : A ≤ n)
    (h : z * (n.choose l : ℝ) ≤ (A.choose l : ℝ)) : z * (n : ℝ)^l ≤ (A : ℝ)^l := by
  have hp : (0:ℝ) < n.choose l := by exact_mod_cast Nat.choose_pos hln
  have ht : (A.choose l : ℝ) * (n : ℝ)^l ≤ (n.choose l : ℝ) * (A : ℝ)^l := by
    exact_mod_cast ratioTop hA l
  apply le_of_mul_le_mul_left (a := (n.choose l : ℝ)) _ hp
  nlinarith only [ht,mul_le_mul_of_nonneg_right h (show 0 ≤ (n : ℝ)^l by positivity)]

private lemma lowerPower {n l a : ℕ} {δ : ℝ} (hl : l+1 ≤ n)
    (h : (a.choose (l+1) : ℝ) ≤ δ * (n.choose (l+1) : ℝ)) :
    ((a-l : ℕ) : ℝ)^(l+1) ≤ δ * (n : ℝ)^(l+1) := by
  have hp : (0:ℝ) < n.choose (l+1) := by exact_mod_cast Nat.choose_pos hl
  have ht : (n.choose (l+1) : ℝ) * ((a-l : ℕ) : ℝ)^(l+1) ≤ (a.choose (l+1) : ℝ) * (n : ℝ)^(l+1) := by
    exact_mod_cast ratioLow (n := n) (a := a) l
  apply le_of_mul_le_mul_left (a := (n.choose (l+1) : ℝ)) _ hp
  nlinarith only [ht,mul_le_mul_of_nonneg_right h (show 0 ≤ (n : ℝ)^(l+1) by positivity)]

private lemma roots {n l a d : ℕ} {z δ : ℝ} (hl : 1 ≤ l) (hn : l+1 ≤ n) (hz : 0 ≤ z)
    (h₁ : z * (n : ℝ)^l ≤ ((a+d : ℕ) : ℝ)^l)
    (h₂ : ((a-l : ℕ) : ℝ)^(l+1) ≤ δ * (n : ℝ)^(l+1)) :
    (n : ℝ) * (z ^ ((1 : ℝ) / l) - δ ^ ((1 : ℝ) / ((l : ℝ)+1))) - l ≤ d := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hl' : 0 < (l : ℝ) := by exact_mod_cast hl
  have hp : 0 < (n : ℝ)^(l+1) := by positivity
  have hd : 0 ≤ δ := nonneg_of_mul_nonneg_left ((by positivity : 0 ≤ ((a-l : ℕ) : ℝ)^(l+1)).trans h₂) hp
  have h₃ : z ^ ((1:ℝ)/l) ≤ ((a+d : ℕ) : ℝ)/n := by
    rw [one_div,Real.rpow_inv_le_iff_of_pos hz (by positivity) hl',Real.rpow_natCast,div_pow]
    exact (le_div_iff₀ (by positivity)).mpr h₁
  have h₄ : ((a-l : ℕ) : ℝ)/n ≤ δ ^ ((1:ℝ)/((l:ℝ)+1)) := by
    rw [one_div,Real.le_rpow_inv_iff_of_pos (by positivity) hd (by positivity),
      ← Nat.cast_add_one,Real.rpow_natCast,div_pow]
    exact (div_le_iff₀ hp).mpr h₂
  have h₅ := (le_div_iff₀ hn').mp h₃
  have h₆ := (div_le_iff₀ hn').mp h₄
  have h₇ : (a:ℝ) ≤ (a-l : ℕ) + (l:ℝ) := by exact_mod_cast (by omega : a ≤ (a-l)+l)
  push_cast at h₅
  linarith

private lemma powerCap {n l A : ℕ} (hl : 1 ≤ l) (h : (n : ℝ)^l ≤ 2*(A : ℝ)^l) :
    (n : ℝ)^(l+1) ≤ 4*(A : ℝ)^(l+1) := by
  have two : (2 : ℝ) ≤ 2^l := by simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hl)
  have hle : (n : ℝ) ≤ 2*A := by
    by_contra! bad
    have hh := pow_lt_pow_left₀ bad (by positivity) (by omega : l ≠ 0)
    rw [mul_pow] at hh
    nlinarith only [hh,h,mul_le_mul_of_nonneg_right two (show 0 ≤ (A:ℝ)^l by positivity)]
  rw [pow_succ,pow_succ]
  nlinarith only [mul_le_mul h hle (by positivity) (by positivity)]

private lemma factorialSmall (l : ℕ) : 4*6^(l+1) ≤ 486*l.factorial^2 := by
  induction l with
  | zero => decide
  | succ l ih =>
    by_cases hl : l < 2
    · interval_cases l <;> decide
    · rw [pow_succ (a := 6),Nat.factorial_succ,mul_pow]
      have h : 6 ≤ (l+1)^2 := by nlinarith
      nlinarith only [Nat.mul_le_mul ih h]

private lemma cubeExp (d l : ℕ) :
    (2*(d : ℝ))^l ≤ (l.factorial : ℝ)^3 * Real.exp (6*(d : ℝ)^((1:ℝ)/3)) := by
  let x : ℝ := 2*(d : ℝ)^((1:ℝ)/3)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have he := (div_le_iff₀ (by positivity : 0 < (l.factorial : ℝ))).mp (Real.pow_div_factorial_le_exp x hx l)
  have hc : x^3 = 8*d := by
    dsimp [x]
    rw [mul_pow,← Real.rpow_natCast ((d:ℝ)^((1:ℝ)/3)) 3,← Real.rpow_mul (by positivity)]
    norm_num
  calc
    _ ≤ (x^3)^l := pow_le_pow_left₀ (by positivity) (by rw [hc]; linarith [show 0 ≤ (d:ℝ) by positivity]) _
    _ = (x^l)^3 := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
    _ ≤ (Real.exp x * l.factorial)^3 := pow_le_pow_left₀ (by positivity) he _
    _ = _ := by
      rw [mul_pow,← Real.exp_nat_mul]
      rw [mul_comm]
      congr 2
      dsimp [x]
      ring

private lemma factorialPower (p : ℕ) : (p : ℝ)^p ≤ 3^p * (p.factorial : ℝ) := by
  have h := (div_le_iff₀ (by positivity : 0 < (p.factorial : ℝ))).mp (Real.pow_div_factorial_le_exp p (by positivity) p)
  have e : Real.exp (p : ℝ) ≤ (3:ℝ)^p := by
    rw [← mul_one (p : ℝ),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.exp_one_lt_d9]) _
  exact h.trans (mul_le_mul_of_nonneg_right e (by positivity))

private lemma trade {n l a d m : ℕ} {δ : ℝ} (hl : 1 ≤ l) (hn : l+1 ≤ n) (ha : l+1 ≤ a)
    (hm : l.factorial ≤ m) (hcap : (n : ℝ)^l ≤ 2*((a+d : ℕ) : ℝ)^l)
    (hpi : (a.choose (l+1) : ℝ) ≤ δ * (n.choose (l+1) : ℝ)) :
    1 / ((m : ℝ)^2 * δ) ≤ max 486 (8*(d : ℝ)*Real.exp (6*(d : ℝ)^((1:ℝ)/3))) := by
  let p := l+1
  let A : ℝ := a.choose p
  let N : ℝ := n.choose p
  let T : ℝ := p.factorial
  let J : ℝ := l.factorial
  have hA : 1 ≤ A := by dsimp [A,p]; exact_mod_cast (Nat.choose_pos ha : 1 ≤ _)
  have hN : 0 < N := by dsimp [N,p]; exact_mod_cast Nat.choose_pos hn
  have hT : 0 < T := by dsimp [T]; positivity
  have hJ : 0 < J := by dsimp [J]; positivity
  have hJm : J ≤ m := by dsimp [J]; exact_mod_cast hm
  have hε : A ≤ δ*N := hpi
  have hδ : 0 < δ := pos_of_mul_pos_left (lt_of_lt_of_le (by linarith : 0 < A) hε) hN.le
  have hprod : 0 < (m:ℝ)^2 * δ := by have : 0 < (m:ℝ) := hJ.trans_le hJm; positivity
  have hNpow : N*T ≤ (n:ℝ)^p := by
    have h := Nat.descFactorial_le_pow n p
    rw [Nat.descFactorial_eq_factorial_mul_choose,mul_comm] at h
    dsimp [N,T]
    exact_mod_cast h
  have cap := powerCap hl hcap
  push_cast at cap
  have hJ₂ : J^2 ≤ (m:ℝ)^2 := pow_le_pow_left₀ hJ.le hJm _
  rw [div_le_iff₀ hprod]
  by_cases hda : d ≤ a
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left ..) hprod.le)
    have hs : (a:ℝ)^p ≤ A*(p:ℝ)^p := by
      have h := ratioTop ha p
      rw [Nat.choose_self,one_mul] at h
      dsimp [A]
      exact_mod_cast h
    have hda' : (d:ℝ) ≤ a := by exact_mod_cast hda
    have c : N*T ≤ 4*((2:ℝ)^p*(a:ℝ)^p) := by
      rw [← mul_pow]
      exact (hNpow.trans cap).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) p) (by norm_num))
    have bb : N ≤ (4*6^p)*A := by
      apply le_of_mul_le_mul_right _ hT
      calc
        _ ≤ _ := c
        _ ≤ 4*(2^p*(A*(p:ℝ)^p)) := by gcongr
        _ ≤ 4*(2^p*(A*(3^p*T))) := by
          have hh : (p:ℝ)^p ≤ 3^p*T := factorialPower p
          gcongr
        _ = _ := by rw [show (6:ℝ) = 2*3 by norm_num,mul_pow]; ring
    have h₁ : 1 ≤ δ*(4*6^p) := by
      apply le_of_mul_le_mul_right _ (by linarith : 0 < A)
      calc
        1*A = A := one_mul _
        _ ≤ _ := hε
        _ ≤ _ := mul_le_mul_of_nonneg_left bb hδ.le
        _ = _ := by ring
    have hsmall : (4:ℝ)*6^p ≤ 486*J^2 := by dsimp [p,J]; exact_mod_cast factorialSmall l
    nlinarith only [h₁,mul_le_mul_of_nonneg_left hsmall hδ.le,
      mul_le_mul_of_nonneg_right hJ₂ (by positivity : 0 ≤ 486*δ)]
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) hprod.le)
    let E := Real.exp (6*(d : ℝ)^((1:ℝ)/3))
    have hE : 0 ≤ E := (Real.exp_pos _).le
    have had : (a:ℝ) ≤ d := by exact_mod_cast (by omega : a ≤ d)
    have c : N*T ≤ 4*(2*(d:ℝ))^p :=
      (hNpow.trans cap).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) p) (by norm_num))
    have hJT : J ≤ T := by dsimp [J,T]; exact_mod_cast Nat.factorial_le (by omega : l ≤ p)
    have bb : N ≤ (8*d*E)*J^2 := by
      apply le_of_mul_le_mul_right _ hJ
      calc
        _ ≤ N*T := mul_le_mul_of_nonneg_left hJT hN.le
        _ ≤ _ := c
        _ = (8*d)*(2*(d:ℝ))^l := by dsimp [p]; rw [pow_succ]; ring
        _ ≤ (8*d)*(J^3*E) := mul_le_mul_of_nonneg_left (cubeExp d l) (by positivity)
        _ = _ := by ring
    change 1 ≤ (8*d*E)*((m:ℝ)^2*δ)
    calc
      _ ≤ _ := hA.trans hε
      _ ≤ δ*((8*d*E)*J^2) := mul_le_mul_of_nonneg_left bb hδ.le
      _ ≤ δ*((8*d*E)*(m:ℝ)^2) := by gcongr
      _ = _ := by ring
private lemma onePetal {n r l} (K P : Sub n) (hr : r ≤ n) (hl : l ≤ r) (hKP : K ⊆ P) (hP : P.card ≤ l) :
    ((family r K).filter (fun x => ¬ P ⊆ x)).card * n.choose r ≤
      (family r K).card * (n.choose r - (n-l).choose (r-l)) := by
  classical
  obtain ⟨L,hPL,hL⟩ := Finset.exists_superset_card_eq hP (by simpa using hl.trans hr)
  have sub {U V : Sub n} (h : U ⊆ V) : family r V ⊆ family r U := by
    intro x hx
    exact memFam.mpr ⟨(memFam.mp hx).1,h.trans (memFam.mp hx).2⟩
  have h₁ := Finset.card_le_card (sub hPL)
  rw [famSize L hr (hL ▸ hl),hL] at h₁
  have h₂ : (family r K).card ≤ n.choose r := by
    simpa only [family,level_size] using Finset.card_filter_le (level n r) (fun x => K ⊆ x)
  have h₃ := Finset.card_le_card (sub hKP)
  have eq : (family r K).filter (fun x => P ⊆ x) = family r P := by
    ext x
    simp [memFam]
    grind [Finset.Subset.trans]
  have hh := Finset.card_filter_add_card_filter_not (s := family r K) (fun x => P ⊆ x)
  rw [eq] at hh
  have hle := Nat.mul_le_mul h₁ h₂
  have h₄ := Nat.sub_add_cancel (h₁.trans (h₃.trans h₂))
  nlinarith only [hle,congrArg (· * n.choose r) hh,congrArg (· * (family r K).card) h₄]

end PEqualNP.Outside.L_clb_526

open PEqualNP.Outside.L_clb_526 in
theorem PEqualNP.Outside.L_clb_526 : (∀ (n r l p : ℕ) (K : Finset (Fin n)) (P : Fin p → Finset (Fin n)),
  0 < r → r < n → l ≤ r →
  (∀ i : Fin p, K ⊆ P i) → (∀ i j : Fin p, i ≠ j → P i ∩ P j = K) →
  (∀ L : Finset (Fin n), L.card = l →
    ((Finset.powersetCard r (Finset.univ : Finset (Fin n))).filter (fun x => L ⊆ x)).card =
      (n - l).choose (r - l)) ∧
  ((Finset.powersetCard r (Finset.univ : Finset (Fin n))).filter
      (fun x => K ⊆ x ∧ ∀ i : Fin p, ¬ P i ⊆ x)).card *
    ((Finset.powersetCard r (Finset.univ : Finset (Fin n))).filter (fun x => K ⊆ x)).card ^ p ≤
    ((Finset.powersetCard r (Finset.univ : Finset (Fin n))).filter (fun x => K ⊆ x)).card *
      ∏ i : Fin p, ((Finset.powersetCard r (Finset.univ : Finset (Fin n))).filter
        (fun x => K ⊆ x ∧ ¬ P i ⊆ x)).card ∧
  ∀ i : Fin p, (P i).card ≤ l →
    ((Finset.powersetCard r (Finset.univ : Finset (Fin n))).filter
        (fun x => K ⊆ x ∧ ¬ P i ⊆ x)).card * n.choose r ≤
      ((Finset.powersetCard r (Finset.univ : Finset (Fin n))).filter (fun x => K ⊆ x)).card *
        (n.choose r - (n - l).choose (r - l))) ∧
(∀ (n l a d : ℕ) (ν π : Finset (Fin n) → ℝ) (ε δ : ℝ),
  1 ≤ l → l + 1 ≤ n →
  (∀ x : Finset (Fin n), 0 ≤ ν x) → (∀ x : Finset (Fin n), 0 ≤ π x) →
  ∑ x : Finset (Fin n), ν x = 1 → ∑ x : Finset (Fin n), π x = 1 →
  (∀ x : Finset (Fin n), ν x ≠ 0 → x.card ≤ a + d) →
  (∀ y : Finset (Fin n), π y ≠ 0 → a ≤ y.card) →
  ε < 1 →
  (∀ L : Finset (Fin n), L.card = l → 1 - ε ≤ ∑ x : Finset (Fin n), (if L ⊆ x then ν x else 0)) →
  (∀ L : Finset (Fin n), L.card = l + 1 → ∑ y : Finset (Fin n), (if L ⊆ y then π y else 0) ≤ δ) →
  (1 - ε) * (n.choose l : ℝ) ≤ ((a + d).choose l : ℝ) ∧
  (a.choose (l + 1) : ℝ) ≤ δ * (n.choose (l + 1) : ℝ) ∧
  (n : ℝ) * ((1 - ε) ^ ((1 : ℝ) / (l : ℝ)) - δ ^ ((1 : ℝ) / ((l : ℝ) + 1))) - (l : ℝ) ≤ (d : ℝ)) ∧
(∀ (n l a d m : ℕ) (ν π : Finset (Fin n) → ℝ) (ε δ : ℝ),
  1 ≤ l → l + 1 ≤ n → l + 1 ≤ a → l.factorial ≤ m →
  (∀ x : Finset (Fin n), 0 ≤ ν x) → (∀ x : Finset (Fin n), 0 ≤ π x) →
  ∑ x : Finset (Fin n), ν x = 1 → ∑ x : Finset (Fin n), π x = 1 →
  (∀ x : Finset (Fin n), ν x ≠ 0 → x.card ≤ a + d) →
  (∀ y : Finset (Fin n), π y ≠ 0 → a ≤ y.card) →
  ε ≤ 1 / 2 →
  (∀ L : Finset (Fin n), L.card = l → 1 - ε ≤ ∑ x : Finset (Fin n), (if L ⊆ x then ν x else 0)) →
  (∀ L : Finset (Fin n), L.card = l + 1 → ∑ y : Finset (Fin n), (if L ⊆ y then π y else 0) ≤ δ) →
  1 / ((m : ℝ) ^ 2 * δ) ≤ max 486 (8 * (d : ℝ) * Real.exp (6 * (d : ℝ) ^ ((1 : ℝ) / 3)))) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro n r l p K P _ hr hl hK hI
    refine ⟨?_,?_,?_⟩
    · intro L hL
      simpa only [family,level,hL] using famSize L hr.le (hL ▸ hl)
    · have h := petals K P hr.le hK hI Finset.univ
      simpa only [family,level,Finset.filter_filter,Finset.mem_univ,forall_const,Finset.card_univ,Fintype.card_fin] using h
    · intro i hi
      simpa only [family,level,Finset.filter_filter] using onePetal K (P i) hr.le hl (hK i) hi
  · intro n l a d ν π ε δ hl hn hν hπ sν sπ szν szπ hε lo hi
    obtain ⟨h₁,h₂,_⟩ := weights ν π ε δ hν hπ sν sπ szν szπ lo hi
    have hle := min_le_right n (a+d)
    have hp := upperPower (by omega : l ≤ n) (min_le_left ..) h₁
    refine ⟨h₁.trans (by exact_mod_cast Nat.choose_le_choose l hle),h₂,?_⟩
    exact roots hl hn (by linarith) (hp.trans (by exact_mod_cast Nat.pow_le_pow_left hle l)) (lowerPower hn h₂)
  · intro n l a d m ν π ε δ hl hn ha hm hν hπ sν sπ szν szπ hε lo hi
    obtain ⟨h₁,h₂,_⟩ := weights ν π ε δ hν hπ sν sπ szν szπ lo hi
    have hp := upperPower (by omega : l ≤ n) (min_le_left ..) h₁
    have hle : ((min n (a+d) : ℕ) : ℝ)^l ≤ ((a+d : ℕ) : ℝ)^l := by
      exact_mod_cast Nat.pow_le_pow_left (min_le_right n (a+d)) l
    apply trade hl hn ha hm _ h₂
    nlinarith only [hp,hle,mul_le_mul_of_nonneg_right hε (show 0 ≤ (n:ℝ)^l by positivity)]
