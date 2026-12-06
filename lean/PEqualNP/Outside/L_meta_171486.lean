import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171486

open MvPolynomial

variable {m p n : ℕ} [Fact p.Prime]

abbrev Poly (m p : ℕ) := MvPolynomial (Fin m) (ZMod p)
abbrev Cube (m : ℕ) := Fin m → Bool

def atPoint (x : Cube m) := eval (fun i => if x i then (1 : ZMod p) else 0)

def chooseSum (v : Fin n → ZMod p) (b : Fin n → Bool) : ZMod p :=
  ∑ i, if b i then v i else 0

theorem half_vectors (v : Fin n → ZMod p) (hv : ∃ i, v i ≠ 0) :
    2 * (Finset.univ.filter (fun b => chooseSum v b = 0)).card ≤ Fintype.card (Fin n → Bool) := by
  classical
  obtain ⟨i,hi⟩ := hv
  let flip (b : Fin n → Bool) := Function.update b i (!(b i))
  have hf (b : Fin n → Bool) : flip (flip b) = b := by
    simp [flip]
  have hle : (Finset.univ.filter (fun b => chooseSum v b = 0)).card ≤
      (Finset.univ.filter (fun b => ¬chooseSum v b = 0)).card := by
    apply Finset.card_le_card_of_injOn flip
    · intro b hb
      have hz := (Finset.mem_filter.mp hb).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      unfold chooseSum at hz ⊢
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at hz ⊢
      have he : (∑ j ∈ Finset.univ.erase i, if flip b j then v j else 0) =
          ∑ j ∈ Finset.univ.erase i, if b j then v j else 0 := by
        apply Finset.sum_congr rfl
        intro j hj
        simp [flip, Function.update_of_ne (Finset.mem_erase.mp hj).1]
      rw [he]
      cases h : b i <;> simp [flip,h] at hz ⊢ <;> grind
    · intro b _ c _ he
      simpa only [hf] using congrArg flip he
  have ht := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun b => chooseSum v b = 0)
  rw [Finset.card_univ] at ht
  omega

theorem best_vector (T : Finset (Cube m)) (v : Cube m → Fin n → ZMod p)
    (hv : ∀ x ∈ T, ∃ i, v x i ≠ 0) :
    ∃ b : Fin n → Bool, 2 * (T.filter (fun x => chooseSum (v x) b = 0)).card ≤ T.card := by
  classical
  by_contra! h
  have hh := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin n → Bool)))
    Finset.univ_nonempty (fun b _ => h b)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Finset.mul_sum] at hh
  simp only [Finset.card_filter] at hh
  rw [Finset.sum_comm, Finset.mul_sum] at hh
  have hp := Finset.sum_le_sum (s := T) (fun x hx => half_vectors (v x) (hv x hx))
  simp only [Finset.card_filter, Finset.sum_const, smul_eq_mul] at hp
  rw [Nat.mul_comm] at hh
  omega

noncomputable def combined (P : Fin n → Poly m p) (b : Fin n → Bool) : Poly m p :=
  ∑ i, if b i then P i else 0

theorem combined_eval (P : Fin n → Poly m p) (b : Fin n → Bool) (x : Cube m) :
    atPoint x (combined P b) = chooseSum (fun i => atPoint x (P i)) b := by
  simp [combined,atPoint,chooseSum,apply_ite]

noncomputable def zeroFlag (P : Poly m p) : Poly m p := 1 + C (-1) * P^(p-1)

theorem flag_eval (P : Poly m p) (x : Cube m) :
    atPoint x (zeroFlag P) = if atPoint x P = 0 then 1 else 0 := by
  have hp := (Fact.out : p.Prime).two_le
  by_cases h : atPoint x P = 0
  · simp [zeroFlag,atPoint,show eval (fun i => if x i then (1 : ZMod p) else 0) P = 0 from h,
      show p-1 ≠ 0 by omega]
  · have hf := ZMod.pow_card_sub_one_eq_one h
    simp [zeroFlag,atPoint] at hf ⊢
    simp [hf,show eval (fun i => if x i then (1 : ZMod p) else 0) P ≠ 0 from h]

theorem flag_deg (P : Poly m p) : (zeroFlag P).totalDegree ≤ (p-1)*P.totalDegree := by
  apply (totalDegree_add _ _).trans
  simp only [totalDegree_one, Nat.zero_max]
  exact (totalDegree_mul _ _).trans (by simpa only [totalDegree_C, Nat.zero_add] using totalDegree_pow P (p-1))

theorem zero_tests (P : Fin n → Poly m p) (D : ℕ) (hd : ∀ i, (P i).totalDegree ≤ D)
    (k : ℕ) (T : Finset (Cube m)) (ht : ∀ x ∈ T, ∃ i, atPoint x (P i) ≠ 0) :
    ∃ (Q : Poly m p) (B : Finset (Cube m)), Q.totalDegree ≤ k*(p-1)*D ∧
      2^k * B.card ≤ T.card ∧
      (∀ x, (∀ i, atPoint x (P i) = 0) → atPoint x Q = 1) ∧
      (∀ x ∈ T, x ∉ B → atPoint x Q = 0) := by
  classical
  induction k generalizing T with
  | zero => exact ⟨1,T,by simp,by simp,by simp [atPoint],by simp⟩
  | succ k ih =>
    obtain ⟨b,hb⟩ := best_vector T (fun x i => atPoint x (P i)) ht
    let A := combined P b
    let S := T.filter (fun x => atPoint x A = 0)
    have hs : 2*S.card ≤ T.card := by simpa only [S,A,combined_eval] using hb
    obtain ⟨Q,B,hq,hB,hall,hrest⟩ := ih S (fun x hx => ht x (Finset.mem_filter.mp hx).1)
    refine ⟨zeroFlag A * Q,B,?_,?_,?_,?_⟩
    · have ha : A.totalDegree ≤ D := by
        apply (totalDegree_finsetSum _ _).trans
        apply Finset.sup_le
        intro i _
        split
        · exact hd i
        · simp
      have hg := (flag_deg A).trans (Nat.mul_le_mul_left (p-1) ha)
      exact (totalDegree_mul _ _).trans (by nlinarith only [hg,hq])
    · rw [pow_succ]
      nlinarith only [hs,Nat.mul_le_mul_left 2 hB]
    · intro x hx
      have hz : atPoint x A = 0 := by simp [A,combined_eval,chooseSum,hx]
      simp [map_mul,flag_eval,hz,hall x hx]
    · intro x hx hxb
      by_cases hz : atPoint x A = 0
      · have hy := hrest x (Finset.mem_filter.mpr ⟨hx,hz⟩) hxb
        simp [map_mul,hy]
      · simp [map_mul,flag_eval,hz]

open PEqualNP.CircuitLowerBounds

def scalar (p : ℕ) (b : Bool) : ZMod p := if b then 1 else 0

noncomputable def invert (P : Poly m p) := 1 + C (-1) * P

theorem invert_deg (P : Poly m p) : (invert P).totalDegree ≤ P.totalDegree := by
  apply (totalDegree_add _ _).trans
  simp only [totalDegree_one,Nat.zero_max]
  apply (totalDegree_mul _ _).trans
  simp only [totalDegree_C,Nat.zero_add,le_refl]

theorem invert_eval (P : Poly m p) (x : Cube m) :
    atPoint x (invert P) = 1 - atPoint x P := by simp [invert,atPoint,sub_eq_add_neg]

theorem scalar_not (b : Bool) : scalar p (!b) = 1 - scalar p b := by
  cases b <;> simp [scalar]

theorem approximate_zero (P : Fin n → Poly m p) (D k : ℕ) (hd : ∀ i, (P i).totalDegree ≤ D) :
    ∃ (Q : Poly m p) (B : Finset (Cube m)), Q.totalDegree ≤ (p-1)*k*D ∧
      2^k * B.card ≤ 2^m ∧
      ∀ x ∉ B, atPoint x Q = if ∀ i, atPoint x (P i) = 0 then 1 else 0 := by
  classical
  let T := Finset.univ.filter (fun x => ¬∀ i, atPoint x (P i) = 0)
  obtain ⟨Q,B,hQ,hB,htrue,hfalse⟩ := zero_tests P D hd k T (by
    intro x hx
    simpa only [not_forall] using (Finset.mem_filter.mp hx).2)
  refine ⟨Q,B,by simpa only [Nat.mul_comm k (p-1)] using hQ,hB.trans ?_,?_⟩
  · simpa [Cube] using (Finset.card_le_univ T)
  · intro x hx
    split
    · exact htrue x ‹_›
    · exact hfalse x (Finset.mem_filter.mpr ⟨Finset.mem_univ _,‹_›⟩) hx

theorem gate_approx (op : GateOp)
    (hop : op ∈ ({GateOp.and, GateOp.or, GateOp.not, GateOp.mod p} : Set GateOp))
    (P : Fin n → Poly m p) (D k : ℕ) (hk : 1 ≤ k) (hd : ∀ i, (P i).totalDegree ≤ D) :
    ∃ (Q : Poly m p) (B : Finset (Cube m)), Q.totalDegree ≤ (p-1)*k*D ∧
      2^k * B.card ≤ 2^m ∧
      ∀ x ∉ B, ∀ b : Fin n → Bool, (∀ i, atPoint x (P i) = scalar p (b i)) →
        atPoint x Q = scalar p (op.eval (List.ofFn b)) := by
  classical
  have hp := (Fact.out : p.Prime).two_le
  have hfac : 1 ≤ (p-1)*k := Nat.mul_pos (by omega) hk
  rcases hop with hop | hop | hop | hop <;> subst op
  · obtain ⟨Q,B,hQ,hB,h⟩ := approximate_zero (fun i => invert (P i)) D k
      (fun i => (invert_deg _).trans (hd i))
    refine ⟨Q,B,hQ,hB,?_⟩
    intro x hx b hb
    rw [h x hx]
    have he (i) : atPoint x (invert (P i)) = 0 ↔ b i = true := by
      rw [invert_eval,hb]
      cases b i <;> simp [scalar]
    simp [he,scalar,GateOp.eval,List.all_eq_true]
  · obtain ⟨Q,B,hQ,hB,h⟩ := approximate_zero P D k hd
    refine ⟨invert Q,B,(invert_deg _).trans hQ,hB,?_⟩
    intro x hx b hb
    rw [invert_eval,h x hx]
    have he (i) : atPoint x (P i) = 0 ↔ b i = false := by
      rw [hb]
      cases b i <;> simp [scalar]
    by_cases hz : ∀ i, b i = false
    · simp [he,hz,scalar,GateOp.eval,List.any_eq_true]
    · have hh : ∃ i, b i = true := by simpa using hz
      simp [he,hz,scalar,GateOp.eval,List.any_eq_true,hh]
  · cases n with
    | zero =>
      exact ⟨1,∅,by simp,by simp,by simp [GateOp.eval,scalar,atPoint]⟩
    | succ n =>
      refine ⟨invert (P 0),∅,(invert_deg _).trans ((hd _).trans ?_),by simp,?_⟩
      · simpa only [one_mul] using Nat.mul_le_mul_right D hfac
      · intro x _ b hb
        rw [invert_eval,hb]
        simp [List.ofFn_succ,GateOp.eval,scalar_not]
  · refine ⟨zeroFlag (∑ i, P i),∅,(flag_deg _).trans ?_,by simp,?_⟩
    · have h := (totalDegree_finsetSum Finset.univ P).trans (Finset.sup_le fun i _ => hd i)
      have ht := Nat.mul_le_mul_left (p-1) h
      exact ht.trans (Nat.mul_le_mul_right D (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (p-1) hk))
    · intro x _ b hb
      rw [flag_eval,map_sum]
      simp [hb,GateOp.eval,scalar,List.count_ofFn,Finset.sum_boole,ZMod.natCast_eq_zero_iff,
        Nat.dvd_iff_mod_eq_zero]


def wireList (gs : List Gate) (x : Cube m) :=
  (Circuit.mk gs 0).wires (List.ofFn x)

def depthList (gs : List Gate) (m : ℕ) := (Circuit.mk gs 0).depths m

theorem wires_next (gs : List Gate) (g : Gate) (x : Cube m) :
    wireList (gs ++ [g]) x =
    wireList gs x ++ [g.op.eval (g.inputs.map fun i => (wireList gs x).getD i false)] := by
  simp [wireList,Circuit.wires,List.foldl_append]

theorem depths_next (gs : List Gate) (g : Gate) (m : ℕ) :
    depthList (gs ++ [g]) m =
    depthList gs m ++ [(g.inputs.map fun i => (depthList gs m).getD i 0).foldr max 0 + 1] := by
  simp [depthList,Circuit.depths,List.foldl_append]

theorem wires_len (gs : List Gate) (x : Cube m) : (wireList gs x).length = m+gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [wireList,Circuit.wires]
  | append_singleton gs g ih => simp [wires_next,ih,Nat.add_assoc]

theorem depths_len (gs : List Gate) (m : ℕ) : (depthList gs m).length = m+gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [depthList,Circuit.depths]
  | append_singleton gs g ih => simp [depths_next,ih,Nat.add_assoc]

theorem read_next {α : Type} (xs : List α) (a z : α) (i : ℕ) :
    (xs ++ [a]).getD i z = if i = xs.length then a else xs.getD i z := by
  split
  · subst i
    simp
  · by_cases hi : i < xs.length
    · exact List.getD_append _ _ _ _ hi
    · rw [List.getD_eq_default, List.getD_eq_default] <;> simp_all
      omega

theorem below_fold {xs : List ℕ} {a : ℕ} (h : a ∈ xs) : a ≤ xs.foldr max 0 := by
  induction xs with
  | nil => simp at h
  | cons b xs ih =>
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem wire_approx (gs : List Gate) (m k : ℕ) (hk : 1 ≤ k)
    (hop : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not, GateOp.mod p} : Set GateOp)) :
    ∃ (P : ℕ → Poly m p) (B : Finset (Cube m)),
      (∀ i, (P i).totalDegree ≤ ((p-1)*k)^((depthList gs m).getD i 0)) ∧
      2^k * B.card ≤ gs.length * 2^m ∧
      ∀ x ∉ B, ∀ i, atPoint x (P i) = scalar p ((wireList gs x).getD i false) := by
  classical
  have hp := (Fact.out : p.Prime).two_le
  have hh : 0 < (p-1)*k := Nat.mul_pos (by omega) hk
  induction gs using List.reverseRecOn with
  | nil =>
    refine ⟨fun i => if h : i < m then X ⟨i,h⟩ else 0, ∅,?_,by simp,?_⟩
    · intro i
      dsimp only
      split
      · rw [totalDegree_X]
        exact Nat.pow_pos hh
      · simp
    · intro x _ i
      change atPoint x _ = scalar p ((List.ofFn x).getD i false)
      by_cases hi : i < m <;> simp [hi,atPoint,scalar,List.getD_eq_getElem?_getD]
  | append_singleton gs g ih =>
    obtain ⟨P,B,hd,hs,he⟩ := ih (fun a ha => hop a (by simp [ha]))
    let depths := (g.inputs.map fun j => (depthList gs m).getD j 0)
    let u := depths.foldr max 0
    let idx (i : Fin g.inputs.length) := g.inputs[i.val]
    obtain ⟨Q,E,hQ,hE,hval⟩ := gate_approx g.op (hop g (by simp))
      (fun i => P (idx i)) (((p-1)*k)^u) k hk (by
        intro i
        apply (hd _).trans (Nat.pow_le_pow_right hh _)
        apply below_fold
        exact List.mem_map_of_mem (List.getElem_mem i.isLt))
    refine ⟨fun i => if i = m+gs.length then Q else P i, B ∪ E,?_,?_,?_⟩
    · intro i
      rw [depths_next,read_next,depths_len]
      by_cases hi : i = m+gs.length <;> simp only [hi,ite_true,ite_false]
      · change Q.totalDegree ≤ ((p-1)*k)^(u+1)
        simpa only [pow_succ,Nat.mul_comm ((p-1)*k)] using hQ
      · exact hd i
    · have ht := Nat.mul_le_mul_left (2^k) (Finset.card_union_le B E)
      simp only [List.length_append,List.length_singleton,Nat.succ_mul]
      rw [Nat.mul_add] at ht
      omega
    · intro x hx i
      have hxB : x ∉ B := fun h => hx (Finset.mem_union_left _ h)
      have hxE : x ∉ E := fun h => hx (Finset.mem_union_right _ h)
      rw [wires_next,read_next,wires_len]
      by_cases hi : i = m+gs.length <;> simp only [hi,ite_true,ite_false]
      · let f := fun j => (wireList gs x).getD j false
        have hf : List.ofFn (fun j => f (idx j)) = g.inputs.map f := by
          change List.ofFn (f ∘ idx) = _
          rw [← List.map_ofFn]
          exact congrArg (List.map f) (List.ofFn_getElem (xs := g.inputs))
        rw [← hf]
        exact hval x hxE _ (fun j => he x hxB (idx j))
      · exact he x hxB i



theorem even_middle (n : ℕ) :
    (2*n+1) * n.centralBinom^2 ≤ (2^(2*n))^2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h := Nat.succ_mul_centralBinom_succ n
    have hs := congrArg (fun z : ℕ => z^2) h
    have hfac : (2*n+3)*(2*n+1) ≤ 4*(n+1)^2 := by nlinarith
    have h1 := Nat.mul_le_mul_right ((2*n+1)*n.centralBinom^2) hfac
    have h2 := Nat.mul_le_mul_left (4*(n+1)^2) ih
    apply Nat.le_of_mul_le_mul_right (c := (n+1)^2) _ (by positivity)
    rw [show 2*(n+1) = 2*n + 2 by omega, pow_add]
    nlinarith only [h1,h2,congrArg (fun z : ℕ => (2*n+3)*z) hs]

theorem middle_bound (m : ℕ) :
    (m+1) * (m.choose (m/2))^2 ≤ (2^m)^2 := by
  let n := m/2
  have he : m = 2*n ∨ m = 2*n+1 := by dsimp [n]; omega
  rcases he with he | he
  · simpa only [he, Nat.mul_div_cancel_left _ (by decide : 0 < 2), Nat.centralBinom] using even_middle n
  · have h := even_middle (n+1)
    have hsym := Nat.choose_symm (n := 2*n+1) (k := n) (by omega)
    rw [show 2*n+1-n = n+1 by omega] at hsym
    have hval : (n+1).centralBinom = 2*(2*n+1).choose n := by
      unfold Nat.centralBinom
      rw [show 2*(n+1) = (2*n+1)+1 by omega, Nat.choose_succ_succ, hsym]
      omega
    rw [hval, show 2*(n+1) = (2*n+1)+1 by omega, pow_succ 2 (2*n+1)] at h
    rw [show m/2 = n by rfl, he]
    nlinarith only [h, Nat.zero_le (((2*n+1).choose n)^2)]

theorem sum_half (m : ℕ) :
    2 * (∑ i ∈ Finset.range (m/2), m.choose i) ≤ 2^m := by
  let n := m/2
  let k := m+1-n
  have hn : n ≤ k := by dsimp [n,k]; omega
  have hkn : k+n = m+1 := by dsimp [k,n]; omega
  have h := Nat.sum_range_choose m
  rw [← hkn, Finset.sum_range_add] at h
  have hr : (∑ i ∈ Finset.range n, m.choose (k+i)) = ∑ i ∈ Finset.range n, m.choose i := by
    rw [← Finset.sum_range_reflect (m.choose) n]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [← Nat.choose_symm (n := m) (k := k+i) (by omega)]
    congr 1
    omega
  rw [hr] at h
  have hl := Finset.sum_le_sum_of_subset_of_nonneg (f := m.choose) (Finset.range_mono hn)
    (fun _ _ _ => Nat.zero_le _)
  change 2 * (∑ i ∈ Finset.range n, m.choose i) ≤ _
  omega

theorem majority_tail (m D : ℕ) (h : 16*(1+D)^2 ≤ m+1) :
    2^m ≤ 4*(2^m - ∑ i ∈ Finset.range (m/2+D+1), m.choose i) := by
  have hm := middle_bound m
  have h' := Nat.mul_le_mul_right ((m.choose (m/2))^2) h
  have hsq : (4*(D+1)*m.choose (m/2))^2 ≤ (2^m)^2 := by nlinarith only [hm,h']
  have hb := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hsq
  have hs := sum_half m
  rw [Nat.add_assoc, Finset.sum_range_add]
  have hc := Finset.sum_le_sum (s := Finset.range (D+1))
    (fun i _ => Nat.choose_le_middle (m/2+i) m)
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hc
  rw [Nat.mul_assoc] at hb
  omega


section


open MvPolynomial

variable {m : ℕ} {K : Type} [Field K]

def bits (x : Fin m → Bool) (b : Bool) := Finset.univ.filter fun i => x i = b

def side (t : ℕ) (x : Fin m → Bool) := decide ((bits x true).card < t)

theorem bits_bound (t : ℕ) (x : Fin m → Bool) :
    (bits x (side t x)).card ≤ max (t - 1) (m - t) := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => x i = true)
  have hc : (bits x true).card + (bits x false).card = m := by
    simpa [bits] using h
  by_cases hl : (bits x true).card < t <;> simp [side, hl] <;> omega

theorem bits_inj (b : Bool) {x y : Fin m → Bool} (h : bits x b = bits y b) : x = y := by
  funext i
  have he := Finset.ext_iff.mp h i
  simp [bits] at he
  cases b <;> cases hx : x i <;> cases hy : y i <;> simp_all

def bitval (x : Fin m → Bool) (i : Fin m) : K := if x i = true then 1 else 0

noncomputable def flipPoly (Q : MvPolynomial (Fin m) K) := 1 + C (-1) * Q

theorem flip_degree (Q : MvPolynomial (Fin m) K) : (flipPoly Q).totalDegree ≤ Q.totalDegree := by
  apply (totalDegree_add _ _).trans
  have h := totalDegree_mul (C (-1 : K)) Q
  rw [totalDegree_C, Nat.zero_add] at h
  simpa only [totalDegree_one, Nat.zero_max] using h

noncomputable def lit (b : Bool) (i : Fin m) : MvPolynomial (Fin m) K :=
  if b then X i else flipPoly (X i)

theorem lit_degree (b : Bool) (i : Fin m) : (lit (K := K) b i).totalDegree ≤ 1 := by
  cases b
  · simpa [lit] using flip_degree (X i : MvPolynomial (Fin m) K)
  · simp [lit]

theorem eval_lit (y : Fin m → Bool) (b : Bool) (i : Fin m) :
    eval (bitval y) (lit b i) = (if y i = b then (1 : K) else 0) := by
  cases b <;> cases h : y i <;> simp [lit, flipPoly, bitval, h]

noncomputable def witness (P : MvPolynomial (Fin m) K) (t : ℕ) (x : Fin m → Bool) :=
  (∏ i ∈ bits x (side t x), lit (side t x) i) *
    (if side t x then flipPoly P else P)

theorem witness_degree (P : MvPolynomial (Fin m) K) (t : ℕ) (x : Fin m → Bool) :
    (witness P t x).totalDegree ≤ max (t - 1) (m - t) + P.totalDegree := by
  apply (totalDegree_mul _ _).trans
  apply Nat.add_le_add
  · apply (totalDegree_finsetProd _ _).trans
    apply le_trans (Finset.sum_le_sum (fun i _ => lit_degree (K := K) (side t x) i))
    simpa using bits_bound t x
  · split
    · exact flip_degree P
    · rfl

theorem witness_eval (P : MvPolynomial (Fin m) K) (t : ℕ) (x y : Fin m → Bool)
    (hy : eval (bitval y) P = if side t y then 0 else 1) :
    eval (bitval y) (witness P t x) =
      if side t x = side t y ∧ bits x (side t x) ⊆ bits y (side t y) then 1 else 0 := by
  simp only [witness, map_mul, map_prod, eval_lit, Finset.prod_boole]
  cases hx : side t x <;> cases hy' : side t y <;>
    simp_all [flipPoly, bits, Finset.subset_iff]

def smallSets (m k : ℕ) : Finset (Finset (Fin m)) :=
  Finset.univ.filter fun s => s.card ≤ k

theorem count_small (m k : ℕ) :
    (smallSets m k).card = ∑ i ∈ Finset.range (k + 1), m.choose i := by
  have h := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset (Finset (Fin m))) (Finset.range (k + 1)) Finset.card
  simpa [smallSets, Finset.univ_filter_card_eq, Nat.lt_succ_iff] using h.symm

def monFun {A : Type} (pt : A → Fin m → Bool) (s : Finset (Fin m)) (a : A) : K :=
  ∏ i ∈ s, bitval (pt a) i

noncomputable def generators {A : Type} (pt : A → Fin m → Bool) (k : ℕ) : Finset (A → K) := by
  classical
  exact (smallSets m k).image (monFun pt)

theorem generators_card {A : Type} (pt : A → Fin m → Bool) (k : ℕ) :
    (generators (K := K) pt k).card ≤ (smallSets m k).card := by
  classical
  exact Finset.card_image_le

theorem eval_mem {A : Type} (pt : A → Fin m → Bool) (k : ℕ)
    (Q : MvPolynomial (Fin m) K) (hd : Q.totalDegree ≤ k) :
    (fun a => eval (bitval (pt a)) Q) ∈ Submodule.span K (↑(generators (K := K) pt k) : Set (A → K)) := by
  classical
  have he : (fun a => eval (bitval (pt a)) Q) =
      ∑ s ∈ Q.support, Q.coeff s • (monFun pt s.support : A → K) := by
    funext a
    conv_lhs => rw [Q.as_sum]
    simp only [map_sum, eval_monomial, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro s _
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    have hn := Finsupp.mem_support_iff.mp hi
    unfold bitval
    cases hb : pt a i <;> simp [hb, hn]
  rw [he]
  apply Submodule.sum_mem
  intro s hs
  apply Submodule.smul_mem
  apply Submodule.subset_span
  apply Finset.mem_image_of_mem
  have h1 : s.support.card ≤ s.sum (fun _ e => e) := by
    change _ ≤ ∑ i ∈ s.support, s i
    simpa using Finset.sum_le_sum (s := s.support) (f := fun _ => 1) (g := fun i => s i)
      (fun i hi => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.trans ((le_totalDegree hs).trans hd)⟩

theorem triangular {A : Type} [Fintype A] (v : A → A → K) (w : A → ℕ)
    (diag : ∀ i, v i i = 1) (off : ∀ i j, i ≠ j → v i j ≠ 0 → w i < w j) :
    LinearIndependent K v := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro g h j
  induction j using (measure w).wf.induction with
  | h j ih =>
    have he := congrFun h j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at he
    rw [Finset.sum_eq_single j] at he
    · simpa [diag] using he
    · intro i _ hij
      by_cases hv : v i j = 0
      · simp [hv]
      · simp [ih i (off i j hij hv)]
    · simp


theorem agreement_bound (P : MvPolynomial (Fin m) K) (t D : ℕ) (hd : P.totalDegree ≤ D)
    (S : Finset (Fin m → Bool)) (agree : ∀ y ∈ S, eval (bitval y) P = if side t y then 0 else 1) :
    S.card ≤ ∑ i ∈ Finset.range (max (t - 1) (m - t) + D + 1), m.choose i := by
  classical
  let k := max (t - 1) (m - t) + D
  let G := generators (K := K) (fun a : S => a.val) k
  let V := Submodule.span K (↑G : Set (S → K))
  let f (x : S) (y : S) := eval (bitval y.val) (witness P t x.val)
  have hf (x y : S) : f x y =
      if side t x.val = side t y.val ∧ bits x.val (side t x.val) ⊆ bits y.val (side t y.val)
      then 1 else 0 := witness_eval P t _ _ (agree _ y.property)
  have hli : LinearIndependent K f := by
    apply triangular f (fun x => (bits x.val (side t x.val)).card)
    · intro x
      simp [hf]
    · intro x y hxy h
      rw [hf] at h
      split at h
      · rename_i hh
        apply Nat.lt_of_not_ge
        intro hle
        have he := Finset.eq_of_subset_of_card_le hh.2 hle
        rw [hh.1] at he
        exact hxy (Subtype.ext (bits_inj _ he))
      · contradiction
  have hm (x : S) : f x ∈ V :=
    eval_mem (fun y : S => y.val) k _ ((witness_degree P t x.val).trans (Nat.add_le_add_left hd _))
  let v (x : S) : V := ⟨f x, hm x⟩
  have hv : LinearIndependent K v := LinearIndependent.of_comp V.subtype hli
  calc
    S.card = Fintype.card S := (Fintype.card_coe S).symm
    _ ≤ Module.finrank K V := hv.fintype_card_le_finrank
    _ ≤ G.card := by simpa [V] using finrank_span_le_card (R := K) (↑G : Set (S → K))
    _ ≤ (smallSets m k).card := generators_card _ _
    _ = _ := count_small m k


end

theorem majorityBound : ∀ (p m d l : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), p.Prime → 1 ≤ l → 16 * (1 + ((p - 1) * l) ^ d) ^ 2 ≤ m + 1 →
  (∀ g ∈ C.gates, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and, PEqualNP.CircuitLowerBounds.GateOp.or, PEqualNP.CircuitLowerBounds.GateOp.not, PEqualNP.CircuitLowerBounds.GateOp.mod p} : Set PEqualNP.CircuitLowerBounds.GateOp)) →
  C.depth m ≤ d →
  C.Decides ({x : List Bool | x.length ≤ 2 * x.count true} : Language Bool) m →
  2 ^ l ≤ 4 * C.size := by
  classical
  intro p m d l C hp hl hm hop hdepth hdec
  let _ : Fact p.Prime := ⟨hp⟩
  let A := (p-1)*l
  let D := A^d
  let t := (m+1)/2
  have hA : 0 < A := Nat.mul_pos (by have := hp.two_le; omega) hl
  obtain ⟨P,B,hdeg,hsize,hgood⟩ := L_meta_171486.wire_approx C.gates m l hl hop
  have heq : (L_meta_171486.depthList C.gates m).getD C.output 0 = C.depth m := rfl
  have hd : (P C.output).totalDegree ≤ D :=
    (hdeg _).trans (Nat.pow_le_pow_right hA (heq.trans_le hdepth))
  have ha := L_meta_171486.agreement_bound (P C.output) t D hd Bᶜ (by
    intro x hx
    have hv := hgood x (Finset.mem_compl.mp hx) C.output
    change L_meta_171486.atPoint x (P C.output) =
      L_meta_171486.scalar p (C.eval (List.ofFn x)) at hv
    rw [show MvPolynomial.eval (L_meta_171486.bitval x) (P C.output) =
      L_meta_171486.atPoint x (P C.output) from rfl,hv]
    have hc := hdec (List.ofFn x) (List.length_ofFn)
    change C.eval (List.ofFn x) = true ↔
      (List.ofFn x).length ≤ 2 * (List.ofFn x).count true at hc
    rw [List.length_ofFn,List.count_ofFn] at hc
    change C.eval (List.ofFn x) = true ↔ m ≤ 2*(L_meta_171486.bits x true).card at hc
    unfold L_meta_171486.scalar L_meta_171486.side
    cases h : C.eval (List.ofFn x) <;> simp [h] at hc ⊢ <;> dsimp [t] <;> omega)
  have ht : max (t-1) (m-t) = m/2 := by dsimp [t]; omega
  rw [ht, Finset.card_compl] at ha
  simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at ha
  have htail := L_meta_171486.majority_tail m D hm
  have hcount : 2^m ≤ 4*B.card := by omega
  have hfin := Nat.mul_le_mul_left (2^l) hcount
  have hsize' := Nat.mul_le_mul_left 4 hsize
  apply Nat.le_of_mul_le_mul_right (c := 2^m) _ (by positivity)
  change 2^l * 2^m ≤ 4*C.gates.length * 2^m
  nlinarith only [hfin,hsize']

theorem evalBound (q : Polynomial ℕ) :
    ∃ a : ℕ, ∀ k : ℕ, q.eval (2^k) ≤ 2^((k+1)*a) := by
  induction q using Polynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨a, ha⟩ := hf
    obtain ⟨b, hb⟩ := hg
    refine ⟨max a b + 1, fun k => ?_⟩
    have hm (j : ℕ) (hj : j ≤ max a b) :
        2^((k+1)*j) ≤ (2:ℕ)^((k+1)*max a b) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hj)
    calc
      (f+g).eval (2^k) ≤ 2^((k+1)*max a b) + 2^((k+1)*max a b) := by
        rw [Polynomial.eval_add]
        exact Nat.add_le_add ((ha k).trans (hm a (le_max_left ..)))
          ((hb k).trans (hm b (le_max_right ..)))
      _ = 2^((k+1)*max a b + 1) := by rw [pow_succ]; omega
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by rw [Nat.mul_add]; omega)
  | monomial n c =>
    refine ⟨n+c, fun k => ?_⟩
    calc
      _ = c * (2^k)^n := Polynomial.eval_monomial
      _ ≤ 2^c * (2^k)^n := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
      _ = 2^(c+k*n) := by rw [pow_add, pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith)

theorem growth (q : Polynomial ℕ) : ∃ l : ℕ, 1 ≤ l ∧ q.eval l < 2^l := by
  obtain ⟨a, ha⟩ := evalBound q
  let k := 2*a+4
  have h : (k+1)*a < 2^k := by
    dsimp [k]
    calc
      _ < 16*(a+1)^2 := by nlinarith
      _ ≤ 16*(2^a)^2 := by
        have hj : a+1 ≤ 2^a := Nat.lt_two_pow_self
        gcongr
      _ = 2^(2*a+4) := by rw [pow_add, mul_comm 2 a, pow_mul]; ring
  exact ⟨2^k, Nat.one_le_two_pow, (ha k).trans_lt (Nat.pow_lt_pow_right (by decide) h)⟩

end PEqualNP.Outside.L_meta_171486

theorem PEqualNP.Outside.L_meta_171486 : ∀ p : ℕ, p.Prime → ({x : List Bool | x.length ≤ 2 * x.count true} : Language Bool) ∉ PEqualNP.CircuitLowerBounds.AC0Mod p := by
  intro p hp hclass
  obtain ⟨q, d, hf⟩ := hclass
  let s : Polynomial ℕ := 16 * (1 + (Polynomial.C (p-1) * Polynomial.X)^d)^2
  obtain ⟨l, hl, hlarge⟩ := L_meta_171486.growth (4 * q.comp s)
  let m := 16 * (1 + ((p-1)*l)^d)^2
  have hs : s.eval l = m := by simp [s, m, Polynomial.eval_ofNat]
  have hlt : 4 * q.eval m < 2^l := by
    simpa only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_comp, hs] using hlarge
  obtain ⟨C, hop, hsize, hdepth, hdec⟩ := hf m
  have hlow := L_meta_171486.majorityBound p m d l C hp hl (Nat.le_succ _)
    (fun g hg => (hop g hg).1) hdepth hdec
  exact hlt.not_ge (hlow.trans (Nat.mul_le_mul_left 4 hsize))
