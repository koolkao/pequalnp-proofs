import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1882_aux

abbrev I (m : Nat) := Fin m
abbrev Probe (m : Nat) := (I m → Fin 4) × (I m → Fin 4)
abbrev Hidden (m : Nat) := Equiv.Perm (I m) × (I m → Bool)

def fits (a : Fin 4) (v : Bool) := a = 3 ∨ a = (if v then 1 else 2)

open Classical

noncomputable def ans {m} (x : Hidden m) (p : Probe m) :=
  (Finset.univ.filter (fun s : I m → Bool => ∀ i,
    fits (p.1 i) (s i) ∧ fits (p.2 (x.1 i)) (if x.2 i then !(s i) else s i))).card

theorem countPi {α : Type*} [Fintype α] [DecidableEq α] (P : α → Bool → Prop) :
    (Finset.univ.filter (fun s : α → Bool => ∀ i, P i (s i))).card =
    ∏ i, (Finset.univ.filter (P i)).card := by
  simp only [Finset.card_filter]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.prod_ite_zero]
  simp

noncomputable def localCount (a b : Fin 4) (v : Bool) :=
  (Finset.univ.filter (fun s => fits a s ∧ fits b (if v then !s else s))).card

theorem productAns {m} (x : Hidden m) (p : Probe m) :
    ans x p = ∏ i, localCount (p.1 i) (p.2 (x.1 i)) (x.2 i) := by
  unfold ans localCount
  convert! countPi (α := I m) (fun i v => fits (p.1 i) v ∧ fits (p.2 (x.1 i)) (if x.2 i then !v else v)) using 1 <;> congr!

theorem localVal (a b : Fin 4) (v : Bool) :
    localCount a b v =
      if a = 0 ∨ b = 0 then 0 else if a = 3 ∧ b = 3 then 2 else
      if a = 3 ∨ b = 3 ∨ ((a = b) ↔ v = false) then 1 else 0 := by
  simp only [localCount,fits]
  fin_cases a <;> fin_cases b <;> cases v <;> simp +decide

def good (a b : Fin 4) (v : Bool) :=
  a ≠ 0 ∧ b ≠ 0 ∧ (a = 3 ∨ b = 3 ∨ ((a = b) ↔ v = false))

theorem normal {m} (x : Hidden m) (p : Probe m) :
    ans x p = if ∀ i, good (p.1 i) (p.2 (x.1 i)) (x.2 i) then
      2^((Finset.univ.filter fun i => p.1 i = 3 ∧ p.2 (x.1 i) = 3).card) else 0 := by
  rw [productAns]
  have he (i) : localCount (p.1 i) (p.2 (x.1 i)) (x.2 i) =
      if good (p.1 i) (p.2 (x.1 i)) (x.2 i) then
        (if p.1 i = 3 ∧ p.2 (x.1 i) = 3 then 2 else 1) else 0 := by
    rw [localVal]
    unfold good
    split_ifs <;> tauto
  simp only [he,Finset.prod_ite_zero, Finset.mem_univ, true_implies]
  simp [Finset.prod_ite]


noncomputable def overlap {m} (π : Equiv.Perm (I m)) (p : Probe m) :=
  (Finset.univ.filter fun i => p.1 i ≠ 3 ∧ p.2 (π i) ≠ 3).card

theorem goodBit (a b : Fin 4) :
    (Finset.univ.filter fun v => good a b v).card =
      if a = 0 ∨ b = 0 then 0 else if a ≠ 3 ∧ b ≠ 3 then 1 else 2 := by
  simp only [good]
  fin_cases a <;> fin_cases b <;> simp +decide

theorem orientationCount {m} (π : Equiv.Perm (I m)) (p : Probe m) :
    (Finset.univ.filter (fun s : I m → Bool => ∀ i, good (p.1 i) (p.2 (π i)) (s i))).card ≤
      2^(m-overlap π p) := by
  have hc := countPi (fun (i : I m) v => good (p.1 i) (p.2 (π i)) v)
  convert_to (∏ i, (Finset.univ.filter (fun v => good (p.1 i) (p.2 (π i)) v)).card) ≤ _
  · convert! hc using 1; congr!
  simp only [goodBit]
  let h := fun i => p.1 i ≠ 3 ∧ p.2 (π i) ≠ 3
  have hc := Finset.card_filter_add_card_filter_not (s := Finset.univ) h
  simp only [Finset.card_univ, Fintype.card_fin] at hc
  have he : m-overlap π p = (Finset.univ.filter (fun i => ¬h i)).card := by
    change m-(Finset.univ.filter h).card = _
    omega
  rw [he]
  calc
    _ ≤ ∏ i, (if h i then 1 else 2 : ℕ) := by
      apply Finset.prod_le_prod 
      intro i _
      dsimp [h]
      split <;> simp_all
    _ = _ := by simp [Finset.prod_ite]

def len {m : Nat} : Option (Fin (m+1)) → Nat
  | none => 1
  | some i => i.val+2

theorem kraft (m : Nat) : ∑ i : Option (Fin (m+1)), (1/2:ℚ)^(len i) ≤ 1 := by
  rw [Fintype.sum_option]
  have eqn (n : Nat) : ∑ i : Fin n, (1/2:ℚ)^(i.val+2) = 1/2 - (1/2)^(n+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc,Fin.val_last,ih]
      ring
  change (1/2:ℚ)^1 + (∑ i : Fin (m+1), (1/2:ℚ)^(i.val+2)) ≤ 1
  rw [eqn]
  have : 0 ≤ (1/2:ℚ)^(m+1+1) := by positivity
  linarith

theorem tangent (q l : Nat) :
    1 + ((2*q:Nat)- (l:ℚ))/2 ≤ (4:ℚ)^q * (1/2:ℚ)^l := by
  have hpow : (4:ℚ)^q = 2^(2*q) := by rw [pow_mul]; norm_num
  rw [hpow]
  by_cases h : l ≤ 2*q
  · obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le h
    rw [hz,pow_add]
    have h1 : (2:ℚ)^l * (1/2:ℚ)^l = 1 := by rw [← mul_pow]; norm_num
    have h2 : (1:ℚ)+z ≤ 2^z := by exact_mod_cast (show 1+z ≤ 2^z by have := Nat.lt_two_pow_self (n := z); omega)
    push_cast
    nlinarith [mul_assoc ((2:ℚ)^z) ((2:ℚ)^l) ((1/2:ℚ)^l)]
  · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge h)
    rw [pow_add]
    have h1 : (2:ℚ)^(2*q) * (1/2:ℚ)^(2*q) = 1 := by rw [← mul_pow]; norm_num
    rw [← mul_assoc,h1,one_mul]
    push_cast
    rcases z with _ | _ | z
    · norm_num
    · norm_num
    · have h0 : 0 ≤ (1/2:ℚ)^(z+2) := by positivity
      push_cast
      linarith [show (0:ℚ) ≤ z by positivity]

theorem packing {α : Type*} [Fintype α] {q m : Nat}
    (c : α → Fin q → Option (Fin (m+1))) (hc : Function.Injective c)
    (hl : ∑ x, ∑ j, len (c x j) ≤ Fintype.card α*(2*q)) : Fintype.card α ≤ 4^q := by
  classical
  let cost := fun (w : Fin q → Option (Fin (m+1))) => ∑ j, len (w j)
  let prob := fun w => (1/2:ℚ)^(cost w)
  have hmass : ∑ w, prob w ≤ 1 := by
    have he := Fintype.prod_sum (fun (_ : Fin q) (i : Option (Fin (m+1))) => (1/2:ℚ)^len i)
    simp only [Finset.prod_const, Finset.card_univ,Fintype.card_fin,Finset.prod_pow_eq_pow_sum] at he
    rw [show ∑ w, prob w = _ from he.symm]
    exact pow_le_one₀ (Finset.sum_nonneg fun i _ => by positivity) (kraft m)
  have hsub : ∑ x, prob (c x) ≤ 1 := by
    rw [← Finset.sum_image (f := prob) (g := c) (hc.injOn)]
    exact (Finset.sum_le_univ_sum_of_nonneg (fun w => (show 0 ≤ (1/2:ℚ)^(cost w) by positivity))).trans hmass
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun x _ => tangent q (cost (c x)))
  simp only [Finset.sum_add_distrib,div_eq_mul_inv,← Finset.sum_mul,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum] at ht
  have ha : ∑ x, (cost (c x):ℚ) ≤ (Fintype.card α:ℚ)*(2*q) := by exact_mod_cast hl
  have hh := mul_le_mul_of_nonneg_left hsub (show 0 ≤ (4:ℚ)^q by positivity)
  change (4:ℚ)^q * (∑ x, (1/2:ℚ)^(cost (c x))) ≤ _ at hh
  push_cast at ht
  rw [mul_one] at hh
  norm_num at ht
  exact_mod_cast (show (Fintype.card α:ℚ) ≤ 4^q by linarith)


noncomputable def code {m} (x : Hidden m) (p : Probe m) : Option (Fin (m+1)) :=
  if ∀ i, good (p.1 i) (p.2 (x.1 i)) (x.2 i) then
    some ⟨overlap x.1 p, by
      have h := Finset.card_filter_le Finset.univ (fun i => p.1 i ≠ 3 ∧ p.2 (x.1 i) ≠ 3)
      simpa [overlap,I,Nat.lt_succ_iff] using h⟩ else none

theorem freeEq {m} (π : Equiv.Perm (I m)) (p : Probe m) :
    (Finset.univ.filter (fun i => p.1 i = 3 ∧ p.2 (π i) = 3)).card +
    ((Finset.univ.filter fun i => p.1 i ≠ 3).card +
      (Finset.univ.filter fun i => p.2 i ≠ 3).card) = m + overlap π p := by
  unfold overlap
  simp only [Finset.card_filter]
  rw [← Equiv.sum_comp π (fun i => if p.2 i ≠ 3 then 1 else 0)]
  have hm : m = ∑ _ : I m, (1:Nat) := by simp [I]
  conv_rhs => lhs; rw [hm]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : p.1 i = 3 <;> by_cases h' : p.2 (π i) = 3 <;> simp [h,h']

theorem codeRefines {m} (x y : Hidden m) (p : Probe m) (hc : code x p = code y p) :
    ans x p = ans y p := by
  rw [normal,normal]
  unfold code at hc
  split_ifs at hc ⊢ <;> simp_all only [Option.some.injEq, Fin.mk.injEq]
  have h1 := freeEq x.1 p
  have h2 := freeEq y.1 p
  congr 1
  omega

theorem meanLen {m} (π : Equiv.Perm (I m)) (p : Probe m) :
    ∑ s : I m → Bool, len (code (π,s) p) ≤ Fintype.card (I m → Bool)*2 := by
  classical
  let goodS := fun s : I m → Bool => ∀ i, good (p.1 i) (p.2 (π i)) (s i)
  have he (s) : len (code (π,s) p) = 1 + if goodS s then overlap π p + 1 else 0 := by
    unfold code
    change len (if goodS s then _ else _) = _
    split <;> simp [len]
    omega
  simp only [he,Finset.sum_add_distrib, Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
    ← Finset.sum_filter]
  have ho : overlap π p ≤ m := by
    simpa [overlap,I] using Finset.card_filter_le Finset.univ
      (fun i => p.1 i ≠ 3 ∧ p.2 (π i) ≠ 3)
  have hh := Nat.mul_le_mul (orientationCount π p) (Nat.lt_two_pow_self (n := overlap π p))
  rw [← pow_add,Nat.sub_add_cancel ho] at hh
  simpa [I,Fintype.card_fun] using (show _ ≤ 2^m*2 from by
    change 2^m + (Finset.univ.filter goodS).card * (overlap π p + 1) ≤ _
    change (Finset.univ.filter goodS).card * (overlap π p + 1) ≤ 2^m at hh
    omega)

theorem lower {m q} (bank : Fin q → Probe m) :
    ((∀ x y : Hidden m, (∀ j, ans x (bank j) = ans y (bank j)) → x.1 = y.1) →
      m.factorial ≤ 4^q) ∧
    ((∀ x y : Hidden m, (∀ j, ans x (bank j) = ans y (bank j)) → x = y) →
      2^m*m.factorial ≤ 4^q) := by
  classical
  let c := fun (x : Hidden m) j => code x (bank j)
  let l := fun (x : Hidden m) => ∑ j, len (c x j)
  have he (π) : ∑ s, l (π,s) ≤ Fintype.card (I m → Bool)*(2*q) := by
    dsimp [l,c]
    rw [Finset.sum_comm]
    simpa [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using
      Finset.sum_le_sum (s := Finset.univ) (fun j _ => meanLen π (bank j))
  constructor
  · intro h
    have hh (π) : ∃ s, l (π,s) ≤ 2*q := by
      have h' : ∑ s, l (π,s) ≤ ∑ _ : I m → Bool, 2*q := by simpa using he π
      obtain ⟨s,_,hs⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty h'
      exact ⟨s,hs⟩
    choose s hs using hh
    have hi : Function.Injective (fun π => c (π,s π)) :=
      fun π ρ hh => h _ _ (fun j => codeRefines _ _ _ (congrFun hh j))
    have ha := packing _ hi (by simpa [l] using Finset.sum_le_sum (s := Finset.univ) (fun π _ => hs π))
    simpa [I,Fintype.card_perm] using ha
  · intro h
    have hi : Function.Injective c := fun x y hh => h _ _ (fun j => codeRefines _ _ _ (congrFun hh j))
    apply le_trans _ (packing c hi ?_)
    · simp [Hidden,I,Nat.mul_comm,Fintype.card_perm]
    · rw [Fintype.sum_prod_type]
      simpa [Hidden,l,Nat.mul_assoc] using Finset.sum_le_sum (s := Finset.univ)
        (fun π _ => he π)

def query {m} (i : I m) (T : Finset (I m)) : Probe m :=
  (fun j => if j = i then 1 else 3, fun j => if j ∈ T then 1 else 3)

theorem observation {m} (x : Hidden m) (i : I m) (T : Finset (I m)) :
    ans x (query i T) =
      if x.1 i ∈ T then (if x.2 i then 0 else 2^(Tᶜ.card)) else 2^(Tᶜ.card-1) := by
  classical
  rw [normal]
  have hg : (∀ j, good ((query i T).1 j) ((query i T).2 (x.1 j)) (x.2 j)) ↔
      (x.1 i ∈ T → x.2 i = false) := by
    constructor
    · intro h hm
      simpa [query,good,hm] using h i
    · intro h j
      by_cases hj : j = i
      · subst j
        by_cases hm : x.1 i ∈ T <;> simp [query,good,hm,h]
      · by_cases hm : x.1 j ∈ T <;> simp [query,good,hj,hm]
  let P := (Finset.univ.filter (fun j => x.1 j ∉ T))
  have hp : P.card = Tᶜ.card := by
    have he : P = Tᶜ.map x.1.symm.toEmbedding := by ext j; simp [P]
    simp [he]
  have hf : (Finset.univ.filter (fun j =>
      (query i T).1 j = 3 ∧ (query i T).2 (x.1 j) = 3)) = P.erase i := by
    ext j
    by_cases h : j = i <;> by_cases hm : x.1 j ∈ T <;> simp [query,P,h,hm] at *
  simp only [hg,hf]
  by_cases hm : x.1 i ∈ T
  · have hn : i ∉ P := by simp [P,hm]
    cases h : x.2 i <;> simp [hm,Finset.erase_eq_of_notMem hn,hp]
  · have hn : i ∈ P := by simp [P,hm]
    simp [hm,Finset.card_erase_of_mem hn,hp]

theorem membership {m} (x : Hidden m) (i : I m) (T : Finset (I m)) :
    x.1 i ∈ T ↔ ans x (query i T) = 0 ∨ ans x (query i T) = 2^Tᶜ.card := by
  rw [observation]
  by_cases hm : x.1 i ∈ T
  · cases x.2 i <;> simp [hm]
  · have hp : 0 < Tᶜ.card := Finset.card_pos.mpr ⟨x.1 i,Finset.mem_compl.mpr hm⟩
    have hl := Nat.pow_lt_pow_right (by decide : 1 < 2) (show Tᶜ.card-1 < Tᶜ.card by omega)
    simp [hm,hl.ne]

theorem build (m : Nat) :
    ∃ bank : Fin (m*(1+Nat.clog 2 m)) → Probe m,
      (∀ j i, ((bank j).1 i = 3 ∨ (bank j).1 i = 1) ∧
        ((bank j).2 i = 3 ∨ (bank j).2 i = 1)) ∧
      Function.Injective (fun x : Hidden m => fun j => ans x (bank j)) := by
  classical
  let L := Nat.clog 2 m
  let D := Fin L → Bool
  have hc : m ≤ Fintype.card D := by simpa [D,L,Fintype.card_fun] using Nat.le_pow_clog (by decide : 1 < 2) m
  let w : Fin m ↪ D := (Fin.castLEEmb hc).trans (Fintype.equivFin D).symm.toEmbedding
  let e : Fin (m*(1+L)) ≃ Fin m × Option (Fin L) := Fintype.equivOfCardEq (by simp [Nat.add_comm])
  let T : Option (Fin L) → Finset (I m) := fun h => h.elim Finset.univ
    (fun j => Finset.univ.filter (fun i => w i j = true))
  let bank := fun j => query (e j).1 (T (e j).2)
  refine ⟨bank,?_,?_⟩
  · intro j i
    simp only [bank,query]
    split <;> split <;> simp
  · intro x y hxy
    have he (i : Fin m) (o : Option (Fin L)) :
        ans x (query i (T o)) = ans y (query i (T o)) := by
      simpa [bank] using congrFun hxy (e.symm (i,o))
    apply Prod.ext
    · apply Equiv.ext
      intro i
      apply w.injective
      funext j
      have hh := (membership x i (T (some j))).trans
        ((he i (some j)) ▸ (membership y i (T (some j))).symm)
      simpa [T] using hh
    · funext i
      have hh := he i none
      cases hx : x.2 i <;> cases hy : y.2 i <;> simp_all [observation,T]

end PEqualNP.Outside.L_lib_1882_aux

theorem PEqualNP.Outside.L_lib_1882 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (m : Nat),
  let I := Fin m
  let Hidden := (Equiv.Perm I) × (I → Bool)
  let Probe := (I → Fin 4) × (I → Fin 4)
  let fits := fun (a : Fin 4) (v : Bool) => a = 3 ∨ a = (if v then 1 else 2)
  let ans := fun (x : Hidden) (p : Probe) =>
    (Finset.univ.filter (fun s : I → Bool => ∀ i,
      fits (p.1 i) (s i) ∧ fits (p.2 (x.1 i)) (if x.2 i then !(s i) else s i))).card
  let report := fun (q : Nat) (bank : Fin q → Probe) (x : Hidden) =>
    fun j : Fin q => ans x (bank j)
  (∀ (q : Nat) (bank : Fin q → Probe),
    ((∀ x y : Hidden, report q bank x = report q bank y → x.1 = y.1) →
      Nat.factorial m ≤ 4^q) ∧
    (Function.Injective (report q bank) → 2^m * Nat.factorial m ≤ 4^q)) ∧
  ∃ bank : Fin (m*(1+Nat.clog 2 m)) → Probe,
    (∀ j i, ((bank j).1 i = 3 ∨ (bank j).1 i = 1) ∧
      ((bank j).2 i = 3 ∨ (bank j).2 i = 1)) ∧
    Function.Injective (report _ bank) := by
  classical
  dsimp only
  intro m
  have main : (∀ (q : Nat) (bank : Fin q → PEqualNP.Outside.L_lib_1882_aux.Probe m),
      ((∀ x y : PEqualNP.Outside.L_lib_1882_aux.Hidden m,
        (fun j => PEqualNP.Outside.L_lib_1882_aux.ans x (bank j)) =
        (fun j => PEqualNP.Outside.L_lib_1882_aux.ans y (bank j)) → x.1 = y.1) →
        Nat.factorial m ≤ 4^q) ∧
      (Function.Injective (fun x => fun j => PEqualNP.Outside.L_lib_1882_aux.ans x (bank j)) →
        2^m * Nat.factorial m ≤ 4^q)) := by
    intro q bank
    have h := PEqualNP.Outside.L_lib_1882_aux.lower bank
    exact ⟨fun H => h.1 (fun x y e => H x y (funext e)),
      fun H => h.2 (fun _ _ e => H (funext e))⟩
  have hb := PEqualNP.Outside.L_lib_1882_aux.build m
  have hc := And.intro main hb
  unfold PEqualNP.Outside.L_lib_1882_aux.ans PEqualNP.Outside.L_lib_1882_aux.fits at hc
  convert! hc using 1 <;> congr!
