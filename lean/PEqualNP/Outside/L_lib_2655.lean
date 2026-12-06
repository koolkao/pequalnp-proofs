import PEqualNP.Defs
import Mathlib.Analysis.SpecialFunctions.Exp

namespace PEqualNP.Outside.L_lib_2655_aux

variable {A J : Type} [Fintype A] [DecidableEq A] [Fintype J]

noncomputable def rate (T : Finset A) : ℝ := T.card / (4 * (Fintype.card A : ℝ))

noncomputable def score (T S : Finset A) (m : Nat) (b : ℝ) : ℝ :=
  if m ≤ (T ∩ S).card then 0 else (2:ℝ)^(m-(T ∩ S).card) * Real.exp (S.card * rate T - b)

theorem score_nn (T S : Finset A) (m : Nat) (b : ℝ) : 0 ≤ score T S m b := by
  unfold score
  split <;> positivity

theorem step_sum [Nonempty A] (T S : Finset A) (m : Nat) (b : ℝ) (hm : 2*m ≤ T.card) :
    ∑ x ∈ Sᶜ, score T (insert x S) m b ≤ Sᶜ.card * score T S m b := by
  classical
  have hcard (x : A) (hx : x ∉ S) : (T ∩ insert x S).card =
      (T ∩ S).card + (if x ∈ T then 1 else 0) := by
    by_cases h : x ∈ T
    · have heq : T ∩ insert x S = insert x (T ∩ S) := by ext y; simp; grind
      rw [heq,Finset.card_insert_of_notMem (show x ∉ T ∩ S by simp [hx])]
      simp [h]
    · have heq : T ∩ insert x S = T ∩ S := by ext y; simp; grind
      simp [heq,h]
  by_cases doneS : m ≤ (T ∩ S).card
  · have h0 (x : A) (hx : x ∈ Sᶜ) : score T (insert x S) m b = 0 := by
      have hh : m ≤ (T ∩ insert x S).card := by rw [hcard x (Finset.mem_compl.mp hx)]; omega
      simp [score,hh]
    rw [Finset.sum_eq_zero h0]
    exact mul_nonneg (by positivity) (score_nn ..)
  let W := (2:ℝ)^(m-(T ∩ S).card) * Real.exp ((S.card+1)*rate T-b)
  have wn : 0 ≤ W := by dsimp [W]; positivity
  have bound (x : A) (hx : x ∈ Sᶜ) :
      score T (insert x S) m b ≤ W - (if x ∈ T then W/2 else 0) := by
    have hx' := Finset.mem_compl.mp hx
    simp only [score,hcard x hx',Finset.card_insert_of_notMem hx',Nat.cast_add,Nat.cast_one]
    dsimp only [W]
    by_cases ht : x ∈ T
    · simp only [ht,ite_true]
      have he : m-(T ∩ S).card = (m-((T ∩ S).card+1))+1 := by omega
      split
      · linarith
      · rw [he,pow_succ]
        linarith
    · simp [ht,doneS]
  have hbound := Finset.sum_le_sum bound
  rw [Finset.sum_sub_distrib, Finset.sum_const,Finset.sum_ite_mem,Finset.sum_const] at hbound
  simp only [nsmul_eq_mul] at hbound
  have heq : Sᶜ ∩ T = T \ S := by ext x; simp [and_comm]
  rw [heq,Finset.card_sdiff,Finset.inter_comm S T] at hbound
  have hts : (T ∩ S).card ≤ T.card := Finset.card_le_card Finset.inter_subset_left
  have hsize : (Sᶜ.card : ℝ) * rate T ≤ (T.card - (T ∩ S).card : Nat) / (2 : ℝ) := by
    have hA : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
    have hle : (Sᶜ.card : ℝ) ≤ Fintype.card A := by exact_mod_cast Finset.card_le_univ Sᶜ
    have half : T.card ≤ 2*(T.card - (T ∩ S).card) := by omega
    unfold rate
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    have hhalf : (T.card : ℝ) ≤ 2*↑(T.card - (T ∩ S).card) := by exact_mod_cast half
    nlinarith [mul_le_mul_of_nonneg_right hle (show (0:ℝ) ≤ T.card by positivity),
      mul_le_mul_of_nonneg_left hhalf hA.le]
  have hdec : Sᶜ.card * W - ↑(T.card-(T ∩ S).card)*(W/2) ≤
      (Sᶜ.card : ℝ)*W*Real.exp (-rate T) := by
    have hx := Real.add_one_le_exp (-rate T)
    nlinarith [mul_le_mul_of_nonneg_right hsize wn,
      mul_le_mul_of_nonneg_left hx (show 0 ≤ (Sᶜ.card : ℝ)*W by positivity)]
  apply hbound.trans (hdec.trans ?_)
  apply le_of_eq
  simp only [W,score,doneS,ite_false]
  rw [mul_assoc, mul_assoc, ← Real.exp_add]
  rw [show ((S.card : ℝ)+1)*rate T - b + -rate T = S.card * rate T - b by ring]

theorem schedule [Nonempty A] (T : J → Finset A) (m : J → Nat) (b : J → ℝ)
    (hm : ∀ j, 2*m j ≤ (T j).card) (S : Finset A)
    (hs : ∑ j, score (T j) S (m j) (b j) < 1) :
    ∃ f : A → Nat,
      (∀ x ∉ S, S.card ≤ f x ∧ f x < Fintype.card A) ∧
      (∀ x ∉ S, ∀ y ∉ S, f x = f y → x = y) ∧
      ∀ j, m j ≤ ((T j).filter (fun x => x ∈ S ∨ (f x : ℝ)*rate (T j) < b j)).card := by
  classical
  by_cases hn : Sᶜ.Nonempty
  · have havg : (∑ x ∈ Sᶜ, ∑ j, score (T j) (insert x S) (m j) (b j)) ≤
        ∑ _x ∈ Sᶜ, ∑ j, score (T j) S (m j) (b j) := by
      rw [Finset.sum_comm,Finset.sum_const,nsmul_eq_mul,Finset.mul_sum]
      exact Finset.sum_le_sum (fun j _ => step_sum _ _ _ _ (hm j))
    obtain ⟨x,hx,hle⟩ := Finset.exists_le_of_sum_le hn havg
    have hx' := Finset.mem_compl.mp hx
    have hc := Finset.card_insert_of_notMem hx'
    have hcN : S.card < Fintype.card A := by have := Finset.card_le_univ (insert x S); omega
    obtain ⟨g,hg,hinj,hmeet⟩ := schedule T m b hm (insert x S) (hle.trans_lt hs)
    let f := fun y => if y = x then S.card else g y
    refine ⟨f,?_,?_,?_⟩
    · intro y hy
      by_cases hh : y = x
      · simp [f,hh,hcN]
      · have hb := hg y (by simp [hh,hy])
        simp only [f,hh,ite_false]
        omega
    · intro y hy z hz eq
      by_cases ey : y = x <;> by_cases ez : z = x
      · exact ey.trans ez.symm
      · have hb := hg z (by simp [ez,hz])
        simp [f,ey,ez] at eq
        omega
      · have hb := hg y (by simp [ey,hy])
        simp [f,ey,ez] at eq
        omega
      · exact hinj y (by simp [ey,hy]) z (by simp [ez,hz]) (by simpa [f,ey,ez] using eq)
    · intro j
      by_cases early : (S.card : ℝ)*rate (T j) < b j
      · apply (hmeet j).trans (Finset.card_le_card ?_)
        intro y hy
        obtain ⟨ht,hh⟩ := Finset.mem_filter.mp hy
        refine Finset.mem_filter.mpr ⟨ht,?_⟩
        by_cases ey : y = x
        · exact Or.inr (by simpa [f,ey] using early)
        · simpa [f,ey] using hh
      · have bound := (Finset.single_le_sum (f := fun j => score (T j) S (m j) (b j))
            (fun i _ => score_nn ..) (Finset.mem_univ j)).trans_lt hs
        have enough : m j ≤ (T j ∩ S).card := by
          by_contra h
          simp only [score,h,ite_false] at bound
          have h₁ : (1:ℝ) ≤ 2^(m j-(T j ∩ S).card) := one_le_pow₀ (by norm_num)
          have h₂ : 1 ≤ Real.exp ((S.card : ℝ)*rate (T j)-b j) := Real.one_le_exp (by linarith)
          nlinarith
        exact enough.trans (Finset.card_le_card (fun y hy => Finset.mem_filter.mpr
          ⟨(Finset.mem_inter.mp hy).1,Or.inl (Finset.mem_inter.mp hy).2⟩))
  · have hall (x : A) : x ∈ S := by by_contra h; exact hn ⟨x,Finset.mem_compl.mpr h⟩
    exact ⟨fun _ => 0,by simp [hall],by simp [hall],fun j => by have := hm j; simp [hall]; omega⟩
termination_by Fintype.card A - S.card
decreasing_by omega

abbrev Word (n : Nat) := Fin n → Bool

def shell {n : Nat} (S : Finset (Fin n)) (v : Word n) (e : Nat) :=
  Finset.univ.filter (fun x : Word n => (S.filter (fun i => x i ≠ v i)).card = e)

theorem shell_card {n : Nat} (S : Finset (Fin n)) (v : Word n) (e : Nat) :
    (shell S v e).card = 2^(n-S.card)*S.card.choose e := by
  classical
  let cut (x : Word n) (Z : Finset (Fin n)) := Z.filter (fun i => x i ≠ v i)
  let enc (x : ↥(shell S v e)) : ↥(S.powersetCard e) × ↥(Sᶜ.powerset) :=
    (⟨cut x S,Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _,(Finset.mem_filter.mp x.property).2⟩⟩,
      ⟨cut x Sᶜ,Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩)
  let decode (p : ↥(S.powersetCard e) × ↥(Sᶜ.powerset)) : Word n :=
    fun i => if i ∈ p.1.val ∨ i ∈ p.2.val then !(v i) else v i
  have hcut (p : ↥(S.powersetCard e) × ↥(Sᶜ.powerset)) :
      cut (decode p) S = p.1.val ∧ cut (decode p) Sᶜ = p.2.val := by
    have h₁ := (Finset.mem_powersetCard.mp p.1.property).1
    have h₂ := Finset.mem_powerset.mp p.2.property
    constructor <;> ext i <;> simp only [cut,decode,Finset.mem_filter,Finset.mem_compl]
    all_goals
      by_cases ha : i ∈ p.1.val <;> by_cases hb : i ∈ p.2.val <;> simp [ha,hb]
      all_goals first | exact h₁ ha | exact Finset.mem_compl.mp (h₂ hb)
  let dec (p : ↥(S.powersetCard e) × ↥(Sᶜ.powerset)) : ↥(shell S v e) :=
    ⟨decode p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(congrArg Finset.card (hcut p).1).trans
      (Finset.mem_powersetCard.mp p.1.property).2⟩⟩
  have hE : ↥(shell S v e) ≃ ↥(S.powersetCard e) × ↥(Sᶜ.powerset) :=
    ⟨enc,dec,by
      intro x
      apply Subtype.ext
      funext i
      change (if i ∈ cut x.val S ∨ i ∈ cut x.val Sᶜ then !(v i) else v i) = x.val i
      by_cases hs : i ∈ S <;> cases hv : v i <;> cases hx : x.val i <;> simp [cut,hs,hv,hx],
      fun p => Prod.ext (Subtype.ext (hcut p).1) (Subtype.ext (hcut p).2)⟩
  simpa only [Fintype.card_coe,Fintype.card_prod,Finset.card_powerset,Finset.card_compl,
    Fintype.card_fin,Finset.card_powersetCard,Nat.mul_comm] using Fintype.card_congr hE

abbrev Req (n : Nat) := Finset (Fin n) × Word n × Fin (n+1) × Fin (2^n+1)

theorem two_exp (k : Nat) : (2:ℝ)^k ≤ Real.exp k := by
  have hh := Real.add_one_le_exp (1:ℝ)
  calc
    (2:ℝ)^k ≤ (Real.exp 1)^k := pow_le_pow_left₀ (by norm_num) (by linarith) _
    _ = Real.exp k := by rw [← Real.exp_nat_mul,mul_one]

theorem count_req (n : Nat) : Fintype.card (Req n) < 2^(4*(n+1)) := by
  simp only [Req,Word,Fintype.card_prod,Fintype.card_finset,Fintype.card_fin,Fintype.card_fun,Fintype.card_bool]
  have h : n+1 ≤ 2^n := Nat.lt_two_pow_self
  have hp : 1 ≤ 2^n := Nat.one_le_two_pow
  calc
    _ ≤ 2^n*(2^n*(2^n*(2^n*2))) := by gcongr; omega
    _ = 2^(4*n+1) := by rw [pow_succ,show 4*n = n+n+n+n by omega]; simp only [pow_add]; ring
    _ < _ := Nat.pow_lt_pow_right (by decide) (by omega)

theorem shell_rate {n : Nat} (S : Finset (Fin n)) (v : Word n) (e : Nat) :
    rate (shell S v e) = (S.card.choose e : ℝ)/(4*2^S.card) := by
  have hs : S.card ≤ n := by simpa using Finset.card_le_univ S
  have hp : (2:ℝ)^n = 2^(n-S.card)*2^S.card := by rw [← pow_add,Nat.sub_add_cancel hs]
  unfold rate
  simp only [shell_card,Word,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,hp]
  field_simp

theorem main (n : Nat) : ∃ order : Fin (2^n) ≃ Word n,
  ∀ (S : Finset (Fin n)) (v : Word n) (e m : Nat), e ≤ S.card →
    m ≤ 2^(n-S.card)*S.card.choose e →
    m ≤ (Finset.univ.filter (fun j : Fin (2^n) =>
      j.val * S.card.choose e < 16*(m+n+1)*2^S.card ∧
      (S.filter (fun i => order j i ≠ v i)).card = e)).card := by
  classical
  let T (j : Req n) := shell j.1 j.2.1 j.2.2.1.val
  let M (j : Req n) := if 2*j.2.2.2.val ≤ (T j).card then j.2.2.2.val else 0
  let b (j : Req n) : ℝ := 4*((j.2.2.2.val : ℝ)+n+1)
  have hm (j : Req n) : 2*M j ≤ (T j).card := by dsimp [M]; split <;> omega
  have ini (j : Req n) : score (T j) ∅ (M j) (b j) ≤ Real.exp (-(4*((n:ℝ)+1))) := by
    simp only [score,Finset.inter_empty,Finset.card_empty,Nat.sub_zero,Nat.cast_zero,zero_mul,zero_sub]
    split
    · positivity
    · have hl : M j ≤ j.2.2.2.val := by dsimp [M]; split <;> omega
      have he := two_exp (M j)
      calc
        _ ≤ Real.exp (M j) * Real.exp (-b j) := mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
        _ ≤ _ := by rw [← Real.exp_add,Real.exp_le_exp]; unfold b; exact_mod_cast (by omega : (M j : Int) + -(4*((j.2.2.2.val : Int)+n+1)) ≤ -(4*((n : Int)+1)))
  have hsum : ∑ j, score (T j) ∅ (M j) (b j) < 1 := by
    apply (Finset.sum_le_sum (fun j _ => ini j)).trans_lt
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Real.exp_neg,← div_eq_mul_inv,div_lt_one (Real.exp_pos _)]
    have hh := two_exp (4*(n+1))
    push_cast at hh
    exact lt_of_lt_of_le (by exact_mod_cast count_req n) hh
  obtain ⟨f,hf,hinj,hmeet⟩ := schedule T M b hm ∅ hsum
  have cardW : Fintype.card (Word n) = 2^n := by simp [Word]
  let num (x : Word n) : Fin (2^n) := ⟨f x,by simpa [cardW] using (hf x (by simp)).2⟩
  have inj : Function.Injective num := fun x y h => hinj x (by simp) y (by simp) (congrArg Fin.val h)
  let ord := Equiv.ofBijective num ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,by simp [cardW]⟩)
  refine ⟨ord.symm,?_⟩
  intro S v e m he hM
  let B := S.card.choose e
  have hs : S.card ≤ n := by simpa using Finset.card_le_univ S
  have hk := shell_card S v e
  have hcard : (shell S v e).card ≤ 2^n := cardW ▸ Finset.card_le_univ _
  let j : Req n := (S,v,⟨e,by omega⟩,⟨m,by omega⟩)
  let good := (T j).filter (fun x => f x * B < 16*(m+n+1)*2^S.card)
  have early (x : Word n) : (f x : ℝ)*rate (T j) < b j ↔ f x * B < 16*(m+n+1)*2^S.card := by
    change (f x : ℝ)*rate (shell S v e) < 4*((m:ℝ)+n+1) ↔ _
    rw [shell_rate,←mul_div_assoc,div_lt_iff₀ (by positivity)]
    change _ ↔ f x * S.card.choose e < _
    have eq : 4*((m:ℝ)+n+1)*(4*2^S.card) = 16*(m+n+1)*2^S.card := by ring
    rw [eq]
    norm_cast
  have hg : m ≤ good.card := by
    by_cases hh : 2*m ≤ (T j).card
    · have h := hmeet j
      change (if 2*m ≤ (T j).card then m else 0) ≤ _ at h
      simpa only [good,hh,ite_true,Finset.notMem_empty,false_or,early] using h
    · have hk' : (T j).card = 2^(n-S.card)*B := hk
      have heq : 2^n = 2^(n-S.card)*2^S.card := by rw [←pow_add,Nat.sub_add_cancel hs]
      have hall (x : Word n) : f x * B < 16*(m+n+1)*2^S.card := by
        have hf' := (hf x (by simp)).2
        rw [cardW] at hf'
        have hle : f x * B ≤ (T j).card * 2^S.card := by
          rw [hk',← Nat.mul_right_comm,← heq]
          exact Nat.mul_le_mul_right _ hf'.le
        exact hle.trans_lt (Nat.mul_lt_mul_of_pos_right (by omega) (by positivity))
      simpa [good,hall,T] using (show m ≤ (shell S v e).card by omega)
  apply hg.trans
  apply Finset.card_le_card_of_injOn num _ inj.injOn
  intro x hx
  obtain ⟨ht,hearly⟩ := Finset.mem_filter.mp (show x ∈ good from hx)
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,hearly,?_⟩
  change (S.filter (fun i => ord.symm (ord x) i ≠ v i)).card = e
  rw [ord.symm_apply_apply]
  exact (Finset.mem_filter.mp ht).2

end PEqualNP.Outside.L_lib_2655_aux

theorem PEqualNP.Outside.L_lib_2655 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : Nat, ∃ order : Fin (2^n) ≃ (Fin n → Bool),
  ∀ (S : Finset (Fin n)) (v : Fin n → Bool) (e m : Nat), e ≤ S.card →
    let B := S.card.choose e
    m ≤ 2^(n-S.card)*B →
    m ≤ ((Finset.univ : Finset (Fin (2^n))).filter (fun j =>
      j.val * B < 16*(m+n+1)*2^S.card ∧
      (S.filter (fun i => order j i ≠ v i)).card = e)).card := by
  dsimp only
  intro n
  have hh := PEqualNP.Outside.L_lib_2655_aux.main n
  convert! hh using 0
  congr!
