import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27750

def Cl0 : List (List Nat) := [[0, 2, 4], [6, 8, 10], [12, 14, 16], [18, 4, 20], [22, 8, 4], [24, 26, 28], [24, 20, 8], [22, 28, 16], [0, 6, 28], [0, 26, 8], [4, 30, 6], [2, 28, 30], [4, 32, 26], [0, 12, 22], [2, 14, 18], [4, 16, 24], [10, 30, 12], [6, 20, 34], [10, 32, 24], [34, 36, 18], [26, 38, 36], [30, 32, 20], [26, 12, 2], [34, 14, 4], [36, 28, 4], [38, 12, 8]]
def m0 : Nat := 26
def V0 : Nat := 20
def muMasks : List Nat := [793775, 709189, 683046, 495963, 583585, 855467, 713509, 716705, 611021, 989262, 1000755, 770867, 957731, 891593, 891531, 701221, 859275, 572069, 859307, 496475, 965923, 892043, 826533, 365403, 760603, 672886]
def lockTable : List (Nat × List Nat × List Nat) := [
  (0, [0, 8, 9, 13], [0, 0, 0, 989262, 0, 738102, 793774, 0]),
  (1, [0, 11, 14, 22], [0, 0, 0, 738661, 0, 793773, 826533, 0]),
  (3, [1, 8, 10, 17], [0, 0, 0, 666918, 0, 572069, 869811, 0]),
  (10, [3, 6, 17, 21], [0, 0, 0, 584356, 0, 737893, 572069, 0]),
  (12, [5, 6, 15, 18], [0, 0, 0, 715937, 0, 697125, 585377, 0]),
  (4, [1, 4, 6, 9, 25], [0, 0, 0, 738149, 0, 859338, 989262, 741962, 0, 583585, 713509, 779169, 793774, 349386, 273834, 0]),
  (6, [2, 13, 16, 22, 25], [0, 0, 0, 869786, 0, 889753, 891545, 889753, 0, 681254, 859275, 681254, 826533, 189236, 891529, 0]),
  (13, [5, 9, 12, 20, 22], [0, 0, 0, 957731, 0, 727630, 185041, 744010, 0, 793774, 957731, 957731, 770993, 744012, 770993, 0])
]

def bitAt (mask i : Nat) : Bool := (mask / (2 ^ i)) % 2 == 1

def litVal (A : Nat → Bool) (l : Nat) : Bool :=
  A (l / 2) != (l % 2 == 1)

def imgF (f : Nat → Nat) (l : Nat) : Nat :=
  2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2

def naeLDef (F : List (List Nat)) (A : Nat → Bool) (c : Nat) : Prop :=
  ∃ p : Nat, p < (F.getD c []).length ∧ ∃ q : Nat, q < (F.getD c []).length ∧
    litVal A ((F.getD c []).getD p 0) ≠ litVal A ((F.getD c []).getD q 0)

def clauseOkB (c : List Nat) (A : Nat → Bool) : Bool :=
  match c with
  | [l0, l1, l2] =>
    let b0 := litVal A l0
    let b1 := litVal A l1
    let b2 := litVal A l2
    (b0 != b1) || (b0 != b2)
  | _ => false

def clauseWellFormedB (c : List Nat) : Bool :=
  match c with
  | [l0, l1, l2] =>
    let v0 := l0 / 2
    let v1 := l1 / 2
    let v2 := l2 / 2
    decide (v0 < V0 ∧ v1 < V0 ∧ v2 < V0 ∧ v0 ≠ v1 ∧ v0 ≠ v2 ∧ v1 ≠ v2)
  | _ => false

def hasVarClB (c : List Nat) (v : Nat) : Bool :=
  match c with
  | [l0, l1, l2] => (l0 / 2 == v) || (l1 / 2 == v) || (l2 / 2 == v)
  | _ => false

def degClB (v : Nat) : Nat :=
  (List.range m0).foldl (fun acc d => acc + if hasVarClB (Cl0.getD d []) v then 1 else 0) 0

def checkAllClausesWF : Bool :=
  (Cl0.length == m0) && Cl0.all clauseWellFormedB

def checkMuOne (d : Nat) : Bool :=
  let mask := muMasks.getD d 0
  let A := bitAt mask
  (List.range m0).all (fun e => (e == d) || clauseOkB (Cl0.getD e []) A)

def checkAllMu : Bool :=
  (List.range m0).all checkMuOne

def sideAtGo (mask d j : Nat) : List Nat → Bool
  | [] => false
  | x :: xs => if x == d then bitAt mask j else sideAtGo mask d (j + 1) xs

def sideAt (occs : List Nat) (mask d : Nat) : Bool :=
  match occs with
  | [] => false
  | _ :: rest => sideAtGo mask d 0 rest

def isStrictSorted : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => decide (a < b) && isStrictSorted (b :: t)

def countTrueBits (len mask : Nat) : Nat :=
  (List.range len).foldl (fun acc j => if bitAt mask j then acc + 1 else acc) 0

def checkLockEntry (entry : Nat × List Nat × List Nat) : Bool :=
  let (v, occs, wits) := entry
  let r := occs.length
  let occsOk :=
    (v < V0) &&
    (r ≥ 4) &&
    isStrictSorted occs &&
    (occs.all (fun d => decide (d < m0) && hasVarClB (Cl0.getD d []) v)) &&
    ((List.range m0).all (fun d => !hasVarClB (Cl0.getD d []) v || occs.any (fun x => x == d)))
  let nmasks := 2 ^ (r - 1)
  let witsOk := (List.range nmasks).all (fun mask =>
    let ct := countTrueBits (r - 1) mask
    let cf := r - ct
    if ct < 2 || cf < 2 then true
    else
      let w := wits.getD mask 0
      let baseA := bitAt w
      (List.range m0).all (fun d =>
        let s := sideAt occs mask d
        let A := fun u => if u == v then s else baseA u
        clauseOkB (Cl0.getD d []) A))
  occsOk && witsOk

def isLockedB (v : Nat) : Bool :=
  lockTable.any (fun e => e.1 == v)

def capSum : Nat :=
  (List.range V0).foldl (fun acc v => acc + if isLockedB v then 1 else degClB v / 2) 0

def checkAll : Bool :=
  checkAllClausesWF &&
  checkAllMu &&
  lockTable.all checkLockEntry &&
  decide (capSum < m0)

set_option maxRecDepth 100000 in
theorem checkAll_eq : checkAll = true := by decide

theorem list_all_iff {α : Type} (l : List α) (p : α → Bool) :
    l.all p = true ↔ ∀ x ∈ l, p x = true := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.all, ih]

theorem list_any_iff {α : Type} (l : List α) (p : α → Bool) :
    l.any p = true ↔ ∃ x ∈ l, p x = true := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.any, ih]

theorem getD_map {α β : Type} (l : List α) (f : α → β) (i : Nat) (a0 : α) (b0 : β)
    (h : i < l.length) :
    (l.map f).getD i b0 = f (l.getD i a0) := by
  simp [List.getD, h]

theorem cl0_len : Cl0.length = m0 := by
  have h := checkAll_eq
  simp only [checkAll, checkAllClausesWF, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1

theorem cl0_wf (d : Nat) (hd : d < m0) : clauseWellFormedB (Cl0.getD d []) = true := by
  have h := checkAll_eq
  simp only [checkAll, checkAllClausesWF, Bool.and_eq_true] at h
  have hall := (list_all_iff Cl0 clauseWellFormedB).mp h.1.1.1.2
  have hlen : d < Cl0.length := by rw [cl0_len]; exact hd
  have hmem : Cl0[d] ∈ Cl0 := List.getElem_mem hlen
  have hget : Cl0.getD d [] = Cl0[d] := by simp [List.getD, hlen]
  rw [hget]
  exact hall Cl0[d] hmem

theorem cl0_shape (d : Nat) (hd : d < m0) :
    ∃ l0 l1 l2, Cl0.getD d [] = [l0, l1, l2] ∧
      l0 / 2 < V0 ∧ l1 / 2 < V0 ∧ l2 / 2 < V0 ∧
      l0 / 2 ≠ l1 / 2 ∧ l0 / 2 ≠ l2 / 2 ∧ l1 / 2 ≠ l2 / 2 := by
  have hwf := cl0_wf d hd
  have hcl : ∃ cl, Cl0.getD d [] = cl := ⟨_, rfl⟩
  rcases hcl with ⟨cl, h⟩
  rw [h] at hwf
  match cl with
  | [a, b, c] =>
    simp only [clauseWellFormedB, decide_eq_true_eq] at hwf
    exact ⟨a, b, c, h, hwf⟩
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ =>
    simp [clauseWellFormedB] at hwf

theorem cl0_distinct_vars (d : Nat) (hd : d < m0) (p q : Nat) (hp : p < 3) (hq : q < 3)
    (hne : p ≠ q) :
    (Cl0.getD d []).getD p 0 / 2 ≠ (Cl0.getD d []).getD q 0 / 2 := by
  rcases cl0_shape d hd with ⟨l0, l1, l2, hcl, _, _, _, h01, h02, h12⟩
  rw [hcl]
  match p, q with
  | 0, 1 => exact h01
  | 0, 2 => exact h02
  | 1, 0 => exact h01.symm
  | 1, 2 => exact h12
  | 2, 0 => exact h02.symm
  | 2, 1 => exact h12.symm
  | 0, 0 | 1, 1 | 2, 2 => exact absurd rfl hne
  | _ + 3, _ => omega
  | _, _ + 3 => omega

theorem cl0_var_lt (d : Nat) (hd : d < m0) (p : Nat) (hp : p < 3) :
    (Cl0.getD d []).getD p 0 / 2 < V0 := by
  rcases cl0_shape d hd with ⟨l0, l1, l2, hcl, h0, h1, h2, _, _, _⟩
  rw [hcl]
  match p with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | _ + 3 => omega

theorem hasVarClB_iff (d : Nat) (hd : d < m0) (v : Nat) :
    hasVarClB (Cl0.getD d []) v = true ↔
      ∃ p < 3, (Cl0.getD d []).getD p 0 / 2 = v := by
  rcases cl0_shape d hd with ⟨l0, l1, l2, hcl, _, _, _, _, _, _⟩
  rw [hcl]
  simp only [hasVarClB, Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro ((h | h) | h)
    · exact ⟨0, by omega, h⟩
    · exact ⟨1, by omega, h⟩
    · exact ⟨2, by omega, h⟩
  · rintro ⟨p, hp, hv⟩
    match p with
    | 0 => left; left; exact hv
    | 1 => left; right; exact hv
    | 2 => right; exact hv
    | _ + 3 => omega

theorem naeL_of_clauseOkB (F : List (List Nat)) (c : Nat) (A : Nat → Bool)
    (h : clauseOkB (F.getD c []) A = true) : naeLDef F A c := by
  unfold naeLDef
  have hcl : ∃ cl, F.getD c [] = cl := ⟨_, rfl⟩
  rcases hcl with ⟨cl, hc⟩
  rw [hc] at h ⊢
  match cl with
  | [l0, l1, l2] =>
    simp only [clauseOkB, Bool.or_eq_true, bne_iff_ne] at h
    rcases h with h01 | h02
    · exact ⟨0, by simp, 1, by simp, h01⟩
    · exact ⟨0, by simp, 2, by simp, h02⟩
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ =>
    simp [clauseOkB] at h

theorem litVal_pullback (B : Nat → Bool) (f : Nat → Nat) (l : Nat) :
    litVal (fun u => B (f u / 2) != (f u % 2 == 1)) l = litVal B (imgF f l) := by
  unfold litVal imgF
  dsimp only
  have hdiv : (2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2) / 2 = f (l / 2) / 2 := by
    omega
  have hmod : (2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2) % 2 = (f (l / 2) % 2 + l % 2) % 2 := by
    omega
  rw [hdiv, hmod]
  have h1 : f (l / 2) % 2 = 0 ∨ f (l / 2) % 2 = 1 := by omega
  have h2 : l % 2 = 0 ∨ l % 2 = 1 := by omega
  cases B (f (l / 2) / 2) <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> decide

theorem imgF_div2 (f : Nat → Nat) (l : Nat) :
    imgF f l / 2 = f (l / 2) / 2 := by
  unfold imgF; omega

theorem naeL_pullback (Cp : List (List Nat)) (f : Nat → Nat) (B : Nat → Bool) (c d : Nat)
    (hmap : (Cp.getD c []).map (imgF f) = Cl0.getD d [])
    (hok : naeLDef Cl0 B d) :
    naeLDef Cp (fun u => B (f u / 2) != (f u % 2 == 1)) c := by
  rcases hok with ⟨p, hp, q, hq, hne⟩
  have hlen : (Cp.getD c []).length = (Cl0.getD d []).length := by
    rw [← hmap, List.length_map]
  have hp' : p < (Cp.getD c []).length := hlen ▸ hp
  have hq' : q < (Cp.getD c []).length := hlen ▸ hq
  refine ⟨p, hp', q, hq', ?_⟩
  rw [litVal_pullback, litVal_pullback]
  have hpv : imgF f ((Cp.getD c []).getD p 0) = (Cl0.getD d []).getD p 0 := by
    rw [← hmap, getD_map _ _ _ 0 0 hp']
  have hqv : imgF f ((Cp.getD c []).getD q 0) = (Cl0.getD d []).getD q 0 := by
    rw [← hmap, getD_map _ _ _ 0 0 hq']
  rw [hpv, hqv]
  exact hne

theorem mu_ok (d e : Nat) (hd : d < m0) (he : e < m0) (hne : e ≠ d) :
    clauseOkB (Cl0.getD e []) (bitAt (muMasks.getD d 0)) = true := by
  have h := checkAll_eq
  simp only [checkAll, checkAllMu, Bool.and_eq_true] at h
  have h1 := (list_all_iff _ checkMuOne).mp h.1.1.2 d (List.mem_range.mpr hd)
  unfold checkMuOne at h1
  have h2 := (list_all_iff _ _).mp h1 e (List.mem_range.mpr he)
  simp only [Bool.or_eq_true, beq_iff_eq] at h2
  rcases h2 with heq | hok
  · exact absurd heq hne
  · exact hok

theorem inj_le : ∀ (n k : Nat) (ψ : Nat → Nat),
    (∀ i < n, ψ i < k) →
    (∀ i < n, ∀ j < n, ψ i = ψ j → i = j) →
    n ≤ k
  | 0, _, _, _, _ => Nat.zero_le _
  | n + 1, 0, ψ, hlt, _ => absurd (hlt 0 (Nat.zero_lt_succ n)) (Nat.not_lt_zero _)
  | n + 1, k + 1, ψ, hlt, hinj => by
    by_cases hex : ∃ i < n, ψ i = k
    · rcases hex with ⟨i0, hi0, hψi0⟩
      let ψ' : Nat → Nat := fun i => if i = i0 then ψ n else ψ i
      have hψn_lt : ψ n < k := by
        have hlt_n := hlt n (Nat.lt_succ_self n)
        have hne : ψ n ≠ k := by
          intro heq
          have := hinj n (Nat.lt_succ_self n) i0 (Nat.lt_succ_of_lt hi0) (heq.trans hψi0.symm)
          omega
        omega
      have hlt' : ∀ i < n, ψ' i < k := by
        intro i hi
        dsimp only [ψ']
        split
        · exact hψn_lt
        · rename_i hne
          have hi_lt := hlt i (Nat.lt_succ_of_lt hi)
          have hne_k : ψ i ≠ k := by
            intro heq
            exact hne (hinj i (Nat.lt_succ_of_lt hi) i0 (Nat.lt_succ_of_lt hi0) (heq.trans hψi0.symm))
          omega
      have hinj' : ∀ i < n, ∀ j < n, ψ' i = ψ' j → i = j := by
        intro i hi j hj heq
        dsimp only [ψ'] at heq
        split at heq <;> split at heq
        · subst_vars; rfl
        · rename_i h1 h2
          have := hinj n (Nat.lt_succ_self n) j (Nat.lt_succ_of_lt hj) heq
          omega
        · rename_i h1 h2
          have := hinj i (Nat.lt_succ_of_lt hi) n (Nat.lt_succ_self n) heq
          omega
        · exact hinj i (Nat.lt_succ_of_lt hi) j (Nat.lt_succ_of_lt hj) heq
      have := inj_le n k ψ' hlt' hinj'
      omega
    · have hlt' : ∀ i < n, ψ i < k := by
        intro i hi
        have hi_lt := hlt i (Nat.lt_succ_of_lt hi)
        have hne : ψ i ≠ k := fun heq => hex ⟨i, hi, heq⟩
        omega
      have hinj' : ∀ i < n, ∀ j < n, ψ i = ψ j → i = j :=
        fun i hi j hj h => hinj i (Nat.lt_succ_of_lt hi) j (Nat.lt_succ_of_lt hj) h
      have := inj_le n k ψ hlt' hinj'
      omega

theorem surj_imp_eq_and_inj (k m : Nat) (φ : Nat → Nat) (hle : k ≤ m)
    (hsurj : ∀ d < m, ∃ c < k, φ c = d) :
    k = m ∧ ∀ c1 < m, ∀ c2 < m, φ c1 = φ c2 → c1 = c2 := by
  classical
  let ψ : Nat → Nat := fun d => if h : d < m then Classical.choose (hsurj d h) else 0
  have hψ_lt : ∀ d < m, ψ d < k := fun d hd => by
    simp only [ψ, hd, dite_eq_left]; exact (Classical.choose_spec (hsurj d hd)).1
  have hψ_eq : ∀ d < m, φ (ψ d) = d := fun d hd => by
    simp only [ψ, hd, dite_eq_left]; exact (Classical.choose_spec (hsurj d hd)).2
  have hψ_inj : ∀ d1 < m, ∀ d2 < m, ψ d1 = ψ d2 → d1 = d2 := by
    intro d1 hd1 d2 hd2 heq
    have := congrArg φ heq
    rw [hψ_eq d1 hd1, hψ_eq d2 hd2] at this
    exact this
  have hge : m ≤ k := inj_le m k ψ hψ_lt hψ_inj
  have heq_km : k = m := by omega
  refine ⟨heq_km, ?_⟩
  intro c1 hc1 c2 hc2 hφeq
  by_contra hne
  let ψ1 : Nat → Nat := fun d => if ψ d = c2 then c1 else ψ d
  have hψ1_ne : ∀ d < m, ψ1 d ≠ c2 := by
    intro d hd; dsimp only [ψ1]; split <;> [exact hne; assumption]
  have hψ1_lt : ∀ d < m, ψ1 d < m := by
    intro d hd; dsimp only [ψ1]; split
    · exact hc1
    · have := hψ_lt d hd; omega
  have hψ1_inj : ∀ d1 < m, ∀ d2 < m, ψ1 d1 = ψ1 d2 → d1 = d2 := by
    intro d1 hd1 d2 hd2 h
    have hφ1 : φ (ψ1 d1) = d1 := by
      dsimp only [ψ1]; split
      · rename_i hψ2
        rw [hφeq, ← hψ2, hψ_eq d1 hd1]
      · exact hψ_eq d1 hd1
    have hφ2 : φ (ψ1 d2) = d2 := by
      dsimp only [ψ1]; split
      · rename_i hψ2
        rw [hφeq, ← hψ2, hψ_eq d2 hd2]
      · exact hψ_eq d2 hd2
    rw [← hφ1, ← hφ2, h]
  let ψ2 : Nat → Nat := fun d => if ψ1 d < c2 then ψ1 d else ψ1 d - 1
  have hψ2_lt : ∀ d < m, ψ2 d < m - 1 := by
    intro d hd
    have h1 := hψ1_lt d hd
    have h2 := hψ1_ne d hd
    dsimp only [ψ2]; split <;> omega
  have hψ2_inj : ∀ d1 < m, ∀ d2 < m, ψ2 d1 = ψ2 d2 → d1 = d2 := by
    intro d1 hd1 d2 hd2 h
    apply hψ1_inj d1 hd1 d2 hd2
    have h1 := hψ1_ne d1 hd1
    have h2 := hψ1_ne d2 hd2
    dsimp only [ψ2] at h
    split at h <;> split at h <;> omega
  have := inj_le m (m - 1) ψ2 hψ2_lt hψ2_inj
  omega

def sumNat (n : Nat) (f : Nat → Nat) : Nat :=
  (List.range n).foldl (fun acc i => acc + f i) 0

noncomputable def countP (n : Nat) (P : Nat → Prop) : Nat :=
  letI := Classical.propDecidable
  sumNat n (fun i => if P i then 1 else 0)

theorem sumNat_succ (n : Nat) (f : Nat → Nat) :
    sumNat (n + 1) f = sumNat n f + f n := by
  unfold sumNat
  rw [List.range_succ, List.foldl_append]
  simp

theorem sumNat_zero (f : Nat → Nat) : sumNat 0 f = 0 := rfl

theorem sumNat_le (n : Nat) (f g : Nat → Nat) (h : ∀ i < n, f i ≤ g i) :
    sumNat n f ≤ sumNat n g := by
  induction n with
  | zero => simp [sumNat_zero]
  | succ k ih =>
    rw [sumNat_succ, sumNat_succ]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega

theorem sumNat_eq (n : Nat) (f g : Nat → Nat) (h : ∀ i < n, f i = g i) :
    sumNat n f = sumNat n g :=
  Nat.le_antisymm (sumNat_le n f g (fun i hi => Nat.le_of_eq (h i hi)))
                  (sumNat_le n g f (fun i hi => Nat.le_of_eq (h i hi).symm))

theorem countP_eq_sumNat (n : Nat) (P : Nat → Prop) [DecidablePred P] :
    countP n P = sumNat n (fun i => if P i then 1 else 0) := by
  unfold countP
  exact sumNat_eq n _ _ (fun i _ => by by_cases h : P i <;> simp [h])

theorem sumNat_add (n : Nat) (f g : Nat → Nat) :
    sumNat n (fun i => f i + g i) = sumNat n f + sumNat n g := by
  induction n with
  | zero => simp [sumNat_zero]
  | succ k ih => rw [sumNat_succ, sumNat_succ, sumNat_succ, ih]; omega

theorem sumNat_const_mul (n c : Nat) (f : Nat → Nat) :
    sumNat n (fun i => c * f i) = c * sumNat n f := by
  induction n with
  | zero => simp [sumNat_zero]
  | succ k ih => rw [sumNat_succ, sumNat_succ, ih, Nat.mul_add]

theorem sumNat_zeros (n : Nat) : sumNat n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [sumNat_succ, ih]

theorem sumNat_ones (n : Nat) : sumNat n (fun _ => 1) = n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [sumNat_succ, ih]

theorem sumNat_swap (n m : Nat) (f : Nat → Nat → Nat) :
    sumNat n (fun i => sumNat m (fun j => f i j)) =
    sumNat m (fun j => sumNat n (fun i => f i j)) := by
  induction n with
  | zero => simp only [sumNat_zero]; symm; exact sumNat_zeros m
  | succ k ih =>
    rw [sumNat_succ, ih, ← sumNat_add]
    exact sumNat_eq m _ _ (fun j _ => (sumNat_succ k (fun i => f i j)).symm)

theorem sumNat_indicator_eq (n k : Nat) (hk : k < n) :
    sumNat n (fun i => if i = k then 1 else 0) = 1 := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [sumNat_succ]
    by_cases hkm : k = m
    · subst hkm
      have hz : sumNat k (fun i => if i = k then 1 else 0) = 0 :=
        (sumNat_eq k _ (fun _ => 0) (fun i hi => by rw [ite_eq_right_iff]; intro h; omega)).trans (sumNat_zeros k)
      rw [hz]; simp
    · have hk' : k < m := by omega
      rw [ih hk']
      simp [Ne.symm hkm]

theorem sumNat_fibers (n V : Nat) (g : Nat → Nat) (hg : ∀ u < n, g u < V) :
    sumNat V (fun v => countP n (fun u => g u = v)) = n := by
  classical
  have h1 : ∀ v, countP n (fun u => g u = v) = sumNat n (fun u => if g u = v then 1 else 0) :=
    fun v => countP_eq_sumNat n (fun u => g u = v)
  rw [sumNat_eq V _ _ (fun v _ => h1 v)]
  rw [sumNat_swap]
  have h2 : sumNat n (fun u => sumNat V (fun v => if g u = v then 1 else 0)) = sumNat n (fun _ => 1) := by
    apply sumNat_eq n
    intro u hu
    have hgu := hg u hu
    exact (sumNat_eq V _ (fun v => if v = g u then 1 else 0) (fun v _ => by
      by_cases h : g u = v
      · rw [ite_eq_left h, ite_eq_left h.symm]
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h)])).trans (sumNat_indicator_eq V (g u) hgu)
  rw [h2, sumNat_ones]

theorem countP_ge_two {n : Nat} {P : Nat → Prop} {i j : Nat}
    (hi : i < n) (hj : j < n) (hne : i ≠ j) (hpi : P i) (hpj : P j) :
    2 ≤ countP n P := by
  classical
  rw [countP_eq_sumNat]
  have h1 : sumNat n (fun x => (if x = i then 1 else 0) + (if x = j then 1 else 0)) ≤
      sumNat n (fun x => if P x then 1 else 0) := by
    apply sumNat_le n
    intro x _
    by_cases hxi : x = i
    · subst hxi; simp [hne, hpi]
    · by_cases hxj : x = j
      · subst hxj; simp [hxi, hpj]
      · simp [hxi, hxj]
  rw [sumNat_add, sumNat_indicator_eq n i hi, sumNat_indicator_eq n j hj] at h1
  exact h1

theorem countP_le_one_iff {n : Nat} {P : Nat → Prop} :
    countP n P ≤ 1 ↔ ∀ i < n, ∀ j < n, P i → P j → i = j := by
  constructor
  · intro hle i hi j hj hpi hpj
    by_contra hne
    have := countP_ge_two hi hj hne hpi hpj
    omega
  · intro huniq
    classical
    rw [countP_eq_sumNat]
    by_cases hex : ∃ i < n, P i
    · rcases hex with ⟨i0, hi0, hpi0⟩
      have hle : sumNat n (fun j => if P j then 1 else 0) ≤ sumNat n (fun j => if j = i0 then 1 else 0) := by
        apply sumNat_le n
        intro j hj
        by_cases hpj : P j
        · have heq := huniq j hj i0 hi0 hpj hpi0
          rw [ite_eq_left hpj, ite_eq_left heq]
        · rw [ite_eq_right hpj]; exact Nat.zero_le _
      rw [sumNat_indicator_eq n i0 hi0] at hle
      exact hle
    · have h0 : sumNat n (fun j => if P j then 1 else 0) = 0 :=
        (sumNat_eq n _ (fun _ => 0) (fun j hj => by
          have hnp : ¬ P j := fun hp => hex ⟨j, hj, hp⟩
          simp [hnp])).trans (sumNat_zeros n)
      omega

theorem countP_eq_of_bij (n : Nat) (φ : Nat → Nat) (P Q : Nat → Prop)
    (hlt : ∀ c < n, φ c < n)
    (hinj : ∀ c1 < n, ∀ c2 < n, φ c1 = φ c2 → c1 = c2)
    (hsurj : ∀ d < n, ∃ c < n, φ c = d)
    (hiff : ∀ c < n, P c ↔ Q (φ c)) :
    countP n P = countP n Q := by
  classical
  rw [countP_eq_sumNat, countP_eq_sumNat]
  have h1 : sumNat n (fun c => if P c then 1 else 0) =
      sumNat n (fun c => sumNat n (fun d => if φ c = d ∧ Q d then 1 else 0)) := by
    apply sumNat_eq n
    intro c hc
    have hfc := hlt c hc
    by_cases hqc : Q (φ c)
    · have hp : P c := (hiff c hc).mpr hqc
      simp only [hp, ite_true]
      symm
      exact (sumNat_eq n _ (fun d => if d = φ c then 1 else 0) (fun d _ => by
        by_cases hd : d = φ c
        · subst hd; simp [hqc]
        · simp [hd, Ne.symm hd])).trans (sumNat_indicator_eq n (φ c) hfc)
    · have hnp : ¬ P c := fun hp => hqc ((hiff c hc).mp hp)
      simp only [hnp, ite_false]
      symm
      exact (sumNat_eq n _ (fun _ => 0) (fun d _ => by
        by_cases hd : φ c = d
        · subst hd; simp [hqc]
        · simp [hd])).trans (sumNat_zeros n)
  rw [h1, sumNat_swap]
  apply sumNat_eq n
  intro d hd
  rcases hsurj d hd with ⟨c0, hc0, hφc0⟩
  by_cases hqd : Q d
  · simp only [hqd, ite_true]
    exact (sumNat_eq n _ (fun c => if c = c0 then 1 else 0) (fun c hc => by
      by_cases hcc0 : c = c0
      · subst hcc0; simp [hφc0]
      · have hne : φ c ≠ d := fun heq => hcc0 (hinj c hc c0 hc0 (heq.trans hφc0.symm))
        simp [hcc0, hne])).trans (sumNat_indicator_eq n c0 hc0)
  · simp only [hqd, ite_false]
    exact (sumNat_eq n _ (fun _ => 0) (fun c _ => by simp)).trans (sumNat_zeros n)

theorem degClB_eq_countP (v : Nat) :
    degClB v = countP m0 (fun d => hasVarClB (Cl0.getD d []) v = true) := by
  rw [countP_eq_sumNat]
  unfold degClB sumNat
  rfl

theorem bitAt_encode (len : Nat) (f : Nat → Bool) :
    let mask := (List.range len).foldl (fun acc j => if f j then acc + 2 ^ j else acc) 0
    mask < 2 ^ len ∧ ∀ j < len, bitAt mask j = f j := by
  induction len with
  | zero =>
    dsimp
    exact ⟨by omega, fun j hj => by omega⟩
  | succ k ih =>
    rcases ih with ⟨hlt, hbit⟩
    set m := (List.range k).foldl (fun acc j => if f j then acc + 2 ^ j else acc) 0
    have hstep : (List.range (k + 1)).foldl (fun acc j => if f j then acc + 2 ^ j else acc) 0 =
        if f k then m + 2 ^ k else m := by
      rw [List.range_succ, List.foldl_append]; simp [m]
    rw [hstep]
    constructor
    · split
      · have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
        omega
      · have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
        omega
    · intro j hj
      by_cases hjk : j = k
      · subst hjk
        unfold bitAt
        have hpos : 0 < 2 ^ j := Nat.pow_pos (by omega)
        cases hfj : f j
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hdiv : m / 2 ^ j = 0 := Nat.div_eq_of_lt hlt
          simp [hdiv]
        · simp only [↓reduceIte]
          have hdiv : (m + 2 ^ j) / 2 ^ j = 1 := by
            rw [Nat.add_div_right _ hpos, Nat.div_eq_of_lt hlt]
          simp [hdiv]
      · have hjk' : j < k := by omega
        cases hfk : f k
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact hbit j hjk'
        · simp only [↓reduceIte]
          unfold bitAt
          have hpow : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by
            rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hjk')]
          have heven : 2 ∣ 2 ^ (k - j) := by
            have hk1 : k - j = (k - j - 1) + 1 := by omega
            rw [hk1, Nat.pow_succ]
            exact ⟨2 ^ (k - j - 1), by omega⟩
          have hdiv : (m + 2 ^ k) / 2 ^ j = m / 2 ^ j + 2 ^ (k - j) := by
            rw [hpow, Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega))]
          rw [hdiv]
          rcases heven with ⟨q, hq⟩
          have hmod : (m / 2 ^ j + 2 ^ (k - j)) % 2 = (m / 2 ^ j) % 2 := by
            rw [hq]; omega
          rw [hmod]
          exact hbit j hjk'

theorem strictSorted_lt_mem : ∀ (a : Nat) (l : List Nat),
    isStrictSorted (a :: l) = true → ∀ x ∈ l, a < x
  | _, [], _, _, hmem => by simp at hmem
  | a, b :: t, hss, x, hmem => by
    simp only [isStrictSorted, Bool.and_eq_true, decide_eq_true_eq] at hss
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact hss.1
    · exact Nat.lt_trans hss.1 (strictSorted_lt_mem b t hss.2 x hmem')

theorem strictSorted_tail : ∀ (a : Nat) (l : List Nat),
    isStrictSorted (a :: l) = true → isStrictSorted l = true
  | _, [], _ => rfl
  | _, _ :: _, hss => by
    simp only [isStrictSorted, Bool.and_eq_true] at hss
    exact hss.2

theorem sideAtGo_not_mem (mask d j : Nat) : ∀ (l : List Nat),
    d ∉ l → sideAtGo mask d j l = false
  | [], _ => rfl
  | x :: xs, hnm => by
    simp only [sideAtGo]
    have hne : x ≠ d := fun h => hnm (by simp [h])
    have hbeq : (x == d) = false := beq_false_of_ne hne
    rw [hbeq]
    exact sideAtGo_not_mem mask d (j + 1) xs (fun h => hnm (List.mem_cons_of_mem _ h))

theorem sideAtGo_getElem (mask : Nat) : ∀ (l : List Nat) (j k : Nat),
    isStrictSorted l = true → (hk : k < l.length) →
    sideAtGo mask l[k] j l = bitAt mask (j + k)
  | [], _, _, _, hk => by simp at hk
  | x :: xs, j, 0, _, _ => by
    simp only [List.getElem_cons_zero, sideAtGo, beq_self_eq_true, ↓reduceIte, Nat.add_zero]
  | x :: xs, j, k + 1, hss, hk => by
    have hk' : k < xs.length := by simp at hk; omega
    have hmem : xs[k] ∈ xs := List.getElem_mem hk'
    have hlt : x < xs[k] := strictSorted_lt_mem x xs hss xs[k] hmem
    have hne : x ≠ xs[k] := by omega
    have hbeq : (x == xs[k]) = false := beq_false_of_ne hne
    simp only [List.getElem_cons_succ, sideAtGo, hbeq, Bool.false_eq_true, ↓reduceIte]
    have ih := sideAtGo_getElem mask xs (j + 1) k (strictSorted_tail x xs hss) hk'
    have hidx : j + 1 + k = j + (k + 1) := by omega
    rw [ih, hidx]

theorem sideAt_getElem (occs : List Nat) (hss : isStrictSorted occs = true) (mask : Nat)
    (i : Nat) (hi : i < occs.length) :
    sideAt occs mask occs[i] = if i = 0 then false else bitAt mask (i - 1) := by
  cases occs with
  | nil => simp at hi
  | cons a rest =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, ↓reduceIte, sideAt]
      have hnm : a ∉ rest := fun h => Nat.lt_irrefl a (strictSorted_lt_mem a rest hss a h)
      exact sideAtGo_not_mem mask a 0 rest hnm
    | succ i' =>
      simp only [List.getElem_cons_succ, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, sideAt]
      have hi' : i' < rest.length := by simp at hi; omega
      have h := sideAtGo_getElem mask rest 0 i' (strictSorted_tail a rest hss) hi'
      simpa using h

theorem countTrueBits_eq_sumNat (len mask : Nat) :
    countTrueBits len mask = sumNat len (fun j => if bitAt mask j = true then 1 else 0) := by
  unfold countTrueBits sumNat
  suffices ∀ (l : List Nat) (a : Nat),
      l.foldl (fun acc j => if bitAt mask j then acc + 1 else acc) a =
      l.foldl (fun acc j => acc + if bitAt mask j = true then 1 else 0) a by
    exact this (List.range len) 0
  intro l
  induction l with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro a
    simp only [List.foldl]
    cases bitAt mask x <;> simp [ih]

theorem strictSorted_inj : ∀ (l : List Nat), isStrictSorted l = true →
    ∀ (i j : Nat) (hi : i < l.length) (hj : j < l.length), l[i] = l[j] → i = j
  | [], _, _, _, hi, _, _ => by simp at hi
  | a :: t, hss, 0, 0, _, _, _ => rfl
  | a :: t, hss, 0, j + 1, _, hj, heq => by
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    have hj' : j < t.length := by simp at hj; omega
    have hlt := strictSorted_lt_mem a t hss t[j] (List.getElem_mem hj')
    omega
  | a :: t, hss, i + 1, 0, hi, _, heq => by
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    have hi' : i < t.length := by simp at hi; omega
    have hlt := strictSorted_lt_mem a t hss t[i] (List.getElem_mem hi')
    omega
  | a :: t, hss, i + 1, j + 1, hi, hj, heq => by
    simp only [List.getElem_cons_succ] at heq
    have hi' : i < t.length := by simp at hi; omega
    have hj' : j < t.length := by simp at hj; omega
    have := strictSorted_inj t (strictSorted_tail a t hss) i j hi' hj' heq
    omega

theorem main_refute :
    ¬ (∀ (Cl : List (List Nat)),
      Cl = Cl0 →
      let naeL : List (List Nat) → (Nat → Bool) → Nat → Prop := fun F A c =>
        ∃ p : Nat, p < (F.getD c []).length ∧ ∃ q : Nat, q < (F.getD c []).length ∧
          (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
          (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
      let bad : List (List Nat) → Prop := fun F => ¬ ∃ A : Nat → Bool, ∀ c : Nat, c < F.length → naeL F A c
      let minl : List (List Nat) → Prop := fun F =>
        ∀ c : Nat, c < F.length → ∃ A : Nat → Bool, ∀ d : Nat, d < F.length → d ≠ c → naeL F A d
      let img : (Nat → Nat) → Nat → Nat := fun f l => 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2
      let onto : List (List Nat) → List (List Nat) → (Nat → Nat) → Prop := fun Cp F f =>
        ∀ c : Nat, c < Cp.length → ∃ d : Nat, d < F.length ∧ (Cp.getD c []).map (img f) = F.getD d []
      let sq : List (List Nat) → Prop := fun F =>
        (∀ c : Nat, c < F.length → ∀ p : Nat, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
        (∀ v : Nat, v < F.length → ∃ c : Nat, c < F.length ∧ ∃ p : Nat, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)
      let fold : List (List Nat) → List (List Nat) → (Nat → Nat) → Prop := fun Cp F f => sq Cp ∧ bad Cp ∧ minl Cp ∧ onto Cp F f
      ∃ (Cp : List (List Nat)) (f : Nat → Nat), fold Cp Cl f ∧ Cp.length ≤ m0) := by
  classical
  intro hstmt
  rcases hstmt Cl0 rfl with ⟨Cp, f, ⟨hsq, hbad, _hminl, honto⟩, hlen_le⟩
  -- Extract clause map φ : Nat → Nat
  let φ : Nat → Nat := fun c => if h : c < Cp.length then Classical.choose (honto c h) else 0
  have hφ_lt : ∀ c < Cp.length, φ c < m0 := fun c hc => by
    simp only [φ, hc, dite_eq_left]
    exact cl0_len ▸ (Classical.choose_spec (honto c hc)).1
  have hφ_map : ∀ c < Cp.length, (Cp.getD c []).map (imgF f) = Cl0.getD (φ c) [] := fun c hc => by
    simp only [φ, hc, dite_eq_left]
    exact (Classical.choose_spec (honto c hc)).2
  -- Surjectivity of φ onto [0, m0)
  have hφ_surj : ∀ d < m0, ∃ c < Cp.length, φ c = d := by
    intro d hd
    by_contra hno
    apply hbad
    refine ⟨fun u => bitAt (muMasks.getD d 0) (f u / 2) != (f u % 2 == 1), ?_⟩
    intro c hc
    have hne : φ c ≠ d := fun heq => hno ⟨c, hc, heq⟩
    have hokB := mu_ok d (φ c) hd (hφ_lt c hc) hne
    exact naeL_pullback Cp f (bitAt (muMasks.getD d 0)) c (φ c) (hφ_map c hc)
      (naeL_of_clauseOkB Cl0 (φ c) _ hokB)
  -- Bijection and Cp.length = m0
  rcases surj_imp_eq_and_inj Cp.length m0 φ hlen_le hφ_surj with ⟨hCp_len, hφ_inj⟩
  have hφ_lt' : ∀ c < m0, φ c < m0 := fun c hc => hφ_lt c (hCp_len.symm ▸ hc)
  have hφ_map' : ∀ c < m0, (Cp.getD c []).map (imgF f) = Cl0.getD (φ c) [] :=
    fun c hc => hφ_map c (hCp_len.symm ▸ hc)
  have hφ_surj' : ∀ d < m0, ∃ c < m0, φ c = d := fun d hd => by
    rcases hφ_surj d hd with ⟨c, hc, heq⟩
    exact ⟨c, hCp_len ▸ hc, heq⟩
  -- Every Cp clause has length 3
  have hCp_clen : ∀ c < m0, (Cp.getD c []).length = 3 := by
    intro c hc
    have h1 := hφ_map' c hc
    rcases cl0_shape (φ c) (hφ_lt' c hc) with ⟨l0, l1, l2, hcl, _, _, _, _, _, _⟩
    have hlen : (Cp.getD c []).length = (Cl0.getD (φ c) []).length := by
      rw [← h1, List.length_map]
    rw [hlen, hcl]; rfl
  -- Literal variable mapping
  let g : Nat → Nat := fun u => f u / 2
  have hCp_lit_var : ∀ c < m0, ∀ p < 3,
      g ((Cp.getD c []).getD p 0 / 2) = (Cl0.getD (φ c) []).getD p 0 / 2 := by
    intro c hc p hp
    have hp' : p < (Cp.getD c []).length := by rw [hCp_clen c hc]; exact hp
    have hm : imgF f ((Cp.getD c []).getD p 0) = (Cl0.getD (φ c) []).getD p 0 := by
      rw [← hφ_map' c hc, getD_map _ _ _ 0 0 hp']
    rw [← hm, imgF_div2]
  -- Define hasVar in Cp
  let hasVar : Nat → Nat → Prop := fun c u =>
    ∃ p < 3, (Cp.getD c []).getD p 0 / 2 = u
  -- Every u < m0 appears in some clause of Cp and has g u < V0
  have hu_exists : ∀ u < m0, ∃ c < m0, hasVar c u := by
    intro u hu
    rcases hsq.2 u (hCp_len.symm ▸ hu) with ⟨c, hc, p, hp, hpeq⟩
    have hc' : c < m0 := hCp_len ▸ hc
    have hp' : p < 3 := by rw [← hCp_clen c hc']; exact hp
    exact ⟨c, hc', p, hp', hpeq⟩
  have hg_lt : ∀ u < m0, g u < V0 := by
    intro u hu
    rcases hu_exists u hu with ⟨c, hc, p, hp, hpeq⟩
    have h1 := hCp_lit_var c hc p hp
    rw [hpeq] at h1
    rw [h1]
    exact cl0_var_lt (φ c) (hφ_lt' c hc) p hp
  have hasVar_imp_cl : ∀ c < m0, ∀ u, hasVar c u → hasVarClB (Cl0.getD (φ c) []) (g u) = true := by
    intro c hc u ⟨p, hp, hpeq⟩
    rw [hasVarClB_iff (φ c) (hφ_lt' c hc)]
    refine ⟨p, hp, ?_⟩
    rw [← hCp_lit_var c hc p hp, hpeq]
  -- Uniqueness of variable with same g-image within a single clause
  have unique_in_clause : ∀ c < m0, ∀ u1 u2, g u1 = g u2 → hasVar c u1 → hasVar c u2 → u1 = u2 := by
    intro c hc u1 u2 hgeq ⟨p, hp, hpeq⟩ ⟨q, hq, hqeq⟩
    by_cases hpq : p = q
    · subst hpq; exact hpeq.symm.trans hqeq
    · exfalso
      have hne := cl0_distinct_vars (φ c) (hφ_lt' c hc) p q hp hq hpq
      rw [← hCp_lit_var c hc p hp, ← hCp_lit_var c hc q hq, hpeq, hqeq] at hne
      exact hne hgeq
  -- Every u < m0 appears in at least 2 distinct clauses of Cp!
  have hu_deg_ge2 : ∀ u < m0, ∃ c1 < m0, ∃ c2 < m0, c1 ≠ c2 ∧ hasVar c1 u ∧ hasVar c2 u := by
    intro u hu
    rcases hu_exists u hu with ⟨c0, hc0, p0, hp0, hp0eq⟩
    by_contra hno
    have honly : ∀ c < m0, hasVar c u → c = c0 := by
      intro c hc hvc
      by_contra hne
      exact hno ⟨c0, hc0, c, hc, Ne.symm hne, ⟨p0, hp0, hp0eq⟩, hvc⟩
    let d0 := φ c0
    have hd0 : d0 < m0 := hφ_lt' c0 hc0
    let B := bitAt (muMasks.getD d0 0)
    let base := fun w => B (f w / 2) != (f w % 2 == 1)
    let A0 : Nat → Bool := fun w => if w = u then false else base w
    let A1 : Nat → Bool := fun w => if w = u then true else base w
    have hother : ∀ (A : Nat → Bool), (∀ w, w ≠ u → A w = base w) →
        ∀ c < m0, c ≠ c0 → naeLDef Cp A c := by
      intro A hA c hc hnec
      have hne_d : φ c ≠ d0 := fun heq => hnec (hφ_inj c hc c0 hc0 heq)
      have hok_base : naeLDef Cp base c :=
        naeL_pullback Cp f B c (φ c) (hφ_map' c hc)
          (naeL_of_clauseOkB Cl0 (φ c) B (mu_ok d0 (φ c) hd0 (hφ_lt' c hc) hne_d))
      rcases hok_base with ⟨p, hp, q, hq, hne⟩
      have hp3 : p < 3 := by rw [← hCp_clen c hc]; exact hp
      have hq3 : q < 3 := by rw [← hCp_clen c hc]; exact hq
      have hpu : (Cp.getD c []).getD p 0 / 2 ≠ u := fun heq => hnec (honly c hc ⟨p, hp3, heq⟩)
      have hqu : (Cp.getD c []).getD q 0 / 2 ≠ u := fun heq => hnec (honly c hc ⟨q, hq3, heq⟩)
      refine ⟨p, hp, q, hq, ?_⟩
      unfold litVal at hne ⊢
      rw [hA _ hpu, hA _ hqu]
      exact hne
    -- Pick q0 ≠ p0 in clause c0
    let q0 : Nat := if p0 = 0 then 1 else 0
    have hq0 : q0 < 3 := by dsimp [q0]; split <;> omega
    have hpq0 : p0 ≠ q0 := by dsimp [q0]; split <;> omega
    have hq0_ne_u : (Cp.getD c0 []).getD q0 0 / 2 ≠ u := by
      intro heq
      have hne := cl0_distinct_vars (φ c0) hd0 p0 q0 hp0 hq0 hpq0
      rw [← hCp_lit_var c0 hc0 p0 hp0, ← hCp_lit_var c0 hc0 q0 hq0, hp0eq, heq] at hne
      exact hne rfl
    have hq0_A0 : litVal A0 ((Cp.getD c0 []).getD q0 0) = litVal base ((Cp.getD c0 []).getD q0 0) := by
      dsimp only [litVal, A0]; rw [ite_eq_right hq0_ne_u]
    have hq0_A1 : litVal A1 ((Cp.getD c0 []).getD q0 0) = litVal base ((Cp.getD c0 []).getD q0 0) := by
      dsimp only [litVal, A1]; rw [ite_eq_right hq0_ne_u]
    have hp0_diff : litVal A0 ((Cp.getD c0 []).getD p0 0) ≠ litVal A1 ((Cp.getD c0 []).getD p0 0) := by
      dsimp only [litVal, A0, A1]; rw [ite_eq_left hp0eq, ite_eq_left hp0eq]
      cases ((Cp.getD c0 []).getD p0 0 % 2 == 1) <;> decide
    have hp0_len : p0 < (Cp.getD c0 []).length := by rw [hCp_clen c0 hc0]; exact hp0
    have hq0_len : q0 < (Cp.getD c0 []).length := by rw [hCp_clen c0 hc0]; exact hq0
    by_cases h0 : litVal A0 ((Cp.getD c0 []).getD p0 0) ≠ litVal A0 ((Cp.getD c0 []).getD q0 0)
    · apply hbad
      refine ⟨A0, fun c hc => ?_⟩
      have hc' : c < m0 := hCp_len ▸ hc
      by_cases hcc0 : c = c0
      · rw [hcc0]; exact ⟨p0, hp0_len, q0, hq0_len, h0⟩
      · exact hother A0 (fun w hw => by simp [A0, hw]) c hc' hcc0
    · apply hbad
      refine ⟨A1, fun c hc => ?_⟩
      have hc' : c < m0 := hCp_len ▸ hc
      by_cases hcc0 : c = c0
      · rw [hcc0]
        have h1 : litVal A1 ((Cp.getD c0 []).getD p0 0) ≠ litVal A1 ((Cp.getD c0 []).getD q0 0) := by
          rw [hq0_A1]
          rw [hq0_A0] at h0
          intro heq
          apply hp0_diff
          have h0' : litVal A0 ((Cp.getD c0 []).getD p0 0) = litVal base ((Cp.getD c0 []).getD q0 0) :=
            Classical.not_not.mp h0
          exact h0'.trans heq.symm
        exact ⟨p0, hp0_len, q0, hq0_len, h1⟩
      · exact hother A1 (fun w hw => by simp [A1, hw]) c hc' hcc0
  -- Preimage bound 1: for EVERY v < V0, countP m0 (fun u => g u = v) ≤ degClB v / 2
  have hpre_half : ∀ v < V0, countP m0 (fun u => g u = v) ≤ degClB v / 2 := by
    intro v _hv
    suffices h2 : 2 * countP m0 (fun u => g u = v) ≤ degClB v by omega
    rw [degClB_eq_countP]
    have hbij_deg : countP m0 (fun c => hasVarClB (Cl0.getD (φ c) []) v = true) =
        countP m0 (fun d => hasVarClB (Cl0.getD d []) v = true) :=
      countP_eq_of_bij m0 φ _ _ hφ_lt' hφ_inj hφ_surj' (fun _ _ => Iff.rfl)
    rw [← hbij_deg]
    -- 2 * preCount v ≤ ∑_{u<m0} (if g u = v then countP m0 (fun c => hasVar c u) else 0)
    have hstep1 : 2 * countP m0 (fun u => g u = v) ≤
        sumNat m0 (fun u => if g u = v then countP m0 (fun c => hasVar c u) else 0) := by
      unfold countP
      rw [← sumNat_const_mul]
      apply sumNat_le m0
      intro u hu
      by_cases hgu : g u = v
      · simp only [hgu, ↓reduceIte, Nat.mul_one]
        rcases hu_deg_ge2 u hu with ⟨c1, hc1, c2, hc2, hne, hv1, hv2⟩
        exact countP_ge_two hc1 hc2 hne hv1 hv2
      · simp [hgu]
    -- Swap sums over u and c:
    have hstep2 : sumNat m0 (fun u => if g u = v then countP m0 (fun c => hasVar c u) else 0) ≤
        countP m0 (fun c => hasVarClB (Cl0.getD (φ c) []) v = true) := by
      have hrew : sumNat m0 (fun u => if g u = v then countP m0 (fun c => hasVar c u) else 0) =
          sumNat m0 (fun u => sumNat m0 (fun c => if g u = v ∧ hasVar c u then 1 else 0)) := by
        apply sumNat_eq m0
        intro u _
        by_cases hgu : g u = v
        · simp only [hgu, ↓reduceIte, true_and]
          exact countP_eq_sumNat m0 (fun c => hasVar c u)
        · simp only [hgu, ↓reduceIte, false_and]; symm; exact sumNat_zeros m0
      rw [hrew, sumNat_swap, countP_eq_sumNat]
      apply sumNat_le m0
      intro c hc
      by_cases hclv : hasVarClB (Cl0.getD (φ c) []) v = true
      · simp only [hclv, ↓reduceIte]
        have hle1 : countP m0 (fun u => g u = v ∧ hasVar c u) ≤ 1 := by
          rw [countP_le_one_iff]
          intro u1 _ u2 _ ⟨hg1, hv1⟩ ⟨hg2, hv2⟩
          exact unique_in_clause c hc u1 u2 (hg1.trans hg2.symm) hv1 hv2
        rw [countP_eq_sumNat] at hle1
        exact hle1
      · simp only [hclv]
        have h0 : sumNat m0 (fun u => if g u = v ∧ hasVar c u then 1 else 0) = 0 :=
          (sumNat_eq m0 _ (fun _ => 0) (fun u _ => by
            have hno : ¬ (g u = v ∧ hasVar c u) := by
              rintro ⟨hgu, hvu⟩
              have := hasVar_imp_cl c hc u hvu
              rw [hgu] at this
              exact hclv this
            simp [hno])).trans (sumNat_zeros m0)
        omega
    omega
  -- Preimage bound 2: for EVERY locked variable v, countP m0 (fun u => g u = v) ≤ 1
  have hpre_locked : ∀ v < V0, isLockedB v = true → countP m0 (fun u => g u = v) ≤ 1 := by
    intro v _hv hlock
    rw [countP_le_one_iff]
    intro u1 hu1 u2 hu2 hgu1 hgu2
    by_contra hne_u
    rcases (list_any_iff lockTable (fun e => e.1 == v)).mp hlock with ⟨⟨v', occs, wits⟩, hmem_e, hv_eq⟩
    simp only [beq_iff_eq] at hv_eq
    subst hv_eq
    have hall_check := checkAll_eq
    simp only [checkAll, Bool.and_eq_true] at hall_check
    have hentry := (list_all_iff lockTable checkLockEntry).mp hall_check.1.2 (v', occs, wits) hmem_e
    simp only [checkLockEntry, Bool.and_eq_true] at hentry
    rcases hentry with ⟨⟨⟨⟨⟨_, hr4⟩, hss⟩, hoccs_sub⟩, hoccs_cov⟩, hwits_ok⟩
    have hr4' : 4 ≤ occs.length := by simpa using hr4
    -- Construct inverse of φ on [0, m0)
    let ψ : Nat → Nat := fun d => if h : d < m0 then Classical.choose (hφ_surj' d h) else 0
    have hψ_lt : ∀ d < m0, ψ d < m0 := fun d hd => by
      simp only [ψ, hd, dite_eq_left]; exact (Classical.choose_spec (hφ_surj' d hd)).1
    have hψ_φ : ∀ d < m0, φ (ψ d) = d := fun d hd => by
      simp only [ψ, hd, dite_eq_left]; exact (Classical.choose_spec (hφ_surj' d hd)).2
    have hφ_ψ : ∀ c < m0, ψ (φ c) = c := fun c hc =>
      hφ_inj (ψ (φ c)) (hψ_lt (φ c) (hφ_lt' c hc)) c hc (hψ_φ (φ c) (hφ_lt' c hc))
    have hoccs_lt : ∀ i (hi : i < occs.length), occs[i] < m0 := fun i hi => by
      have h1 := (list_all_iff occs _).mp hoccs_sub occs[i] (List.getElem_mem hi)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      exact h1.1
    -- Define inU1 on indices i < occs.length
    let inU1 : Nat → Bool := fun i =>
      if hi : i < occs.length then decide (hasVar (ψ occs[i]) u1) else false
    let b0 : Bool := inU1 0
    let side : Nat → Bool := fun i => inU1 i != b0
    let fbits : Nat → Bool := fun j => side (j + 1)
    let mask : Nat := (List.range (occs.length - 1)).foldl (fun acc j => if fbits j then acc + 2 ^ j else acc) 0
    have hmask_spec := bitAt_encode (occs.length - 1) fbits
    have hmask_lt : mask < 2 ^ (occs.length - 1) := hmask_spec.1
    have hmask_bit : ∀ j < occs.length - 1, bitAt mask j = fbits j := hmask_spec.2
    -- Helper: every clause c where u1 occurs has φ c = occs[i] with inU1 i = true
    have hmem_occs : ∀ d < m0, hasVarClB (Cl0.getD d []) v' = true →
        ∃ i, ∃ (hi : i < occs.length), occs[i] = d := by
      intro d hd hhas
      have h1 := (list_all_iff _ _).mp hoccs_cov d (List.mem_range.mpr hd)
      simp only [hhas, Bool.not_true, Bool.false_or] at h1
      rcases (list_any_iff occs _).mp h1 with ⟨x, hxmem, hxeq⟩
      simp only [beq_iff_eq] at hxeq
      subst hxeq
      rcases List.mem_iff_getElem.mp hxmem with ⟨i, hi, heq⟩
      exact ⟨i, hi, heq⟩
    -- Count how many i < occs.length have inU1 i = true (≥ 2) and false (≥ 2)
    have hinU1_two_true : 2 ≤ countP occs.length (fun i => inU1 i = true) := by
      rcases hu_deg_ge2 u1 hu1 with ⟨c1, hc1, c2, hc2, hnec, hv1, hv2⟩
      have hcl1 := hasVar_imp_cl c1 hc1 u1 hv1; rw [hgu1] at hcl1
      have hcl2 := hasVar_imp_cl c2 hc2 u1 hv2; rw [hgu1] at hcl2
      rcases hmem_occs (φ c1) (hφ_lt' c1 hc1) hcl1 with ⟨i1, hi1, hEq1⟩
      rcases hmem_occs (φ c2) (hφ_lt' c2 hc2) hcl2 with ⟨i2, hi2, hEq2⟩
      have hne_i : i1 ≠ i2 := by
        intro heq; subst heq
        have := hEq1.symm.trans hEq2
        exact hnec (hφ_inj c1 hc1 c2 hc2 this)
      have hp1 : inU1 i1 = true := by
        simp only [inU1, hi1, dite_eq_left, hEq1, hφ_ψ c1 hc1, decide_eq_true_eq]; exact hv1
      have hp2 : inU1 i2 = true := by
        simp only [inU1, hi2, dite_eq_left, hEq2, hφ_ψ c2 hc2, decide_eq_true_eq]; exact hv2
      exact countP_ge_two hi1 hi2 hne_i hp1 hp2
    have hinU1_two_false : 2 ≤ countP occs.length (fun i => inU1 i = false) := by
      rcases hu_deg_ge2 u2 hu2 with ⟨c1, hc1, c2, hc2, hnec, hv1, hv2⟩
      have hcl1 := hasVar_imp_cl c1 hc1 u2 hv1; rw [hgu2] at hcl1
      have hcl2 := hasVar_imp_cl c2 hc2 u2 hv2; rw [hgu2] at hcl2
      rcases hmem_occs (φ c1) (hφ_lt' c1 hc1) hcl1 with ⟨i1, hi1, hEq1⟩
      rcases hmem_occs (φ c2) (hφ_lt' c2 hc2) hcl2 with ⟨i2, hi2, hEq2⟩
      have hne_i : i1 ≠ i2 := by
        intro heq; subst heq
        have := hEq1.symm.trans hEq2
        exact hnec (hφ_inj c1 hc1 c2 hc2 this)
      have hno1 : ¬ hasVar c1 u1 := fun hu1c =>
        hne_u (unique_in_clause c1 hc1 u1 u2 (hgu1.trans hgu2.symm) hu1c hv1)
      have hno2 : ¬ hasVar c2 u1 := fun hu1c =>
        hne_u (unique_in_clause c2 hc2 u1 u2 (hgu1.trans hgu2.symm) hu1c hv2)
      have hp1 : inU1 i1 = false := by
        simp only [inU1, hi1, dite_eq_left, hEq1, hφ_ψ c1 hc1, decide_eq_false_iff_not]; exact hno1
      have hp2 : inU1 i2 = false := by
        simp only [inU1, hi2, dite_eq_left, hEq2, hφ_ψ c2 hc2, decide_eq_false_iff_not]; exact hno2
      exact countP_ge_two hi1 hi2 hne_i hp1 hp2
    -- Relate countTrueBits (occs.length - 1) mask to countP occs.length (fun i => side i = true)
    have hside_sum : countP occs.length (fun i => side i = true) +
        countP occs.length (fun i => side i = false) = occs.length := by
      rw [countP_eq_sumNat, countP_eq_sumNat, ← sumNat_add]
      have h1 : sumNat occs.length (fun i => (if side i = true then 1 else 0) + (if side i = false then 1 else 0)) =
          sumNat occs.length (fun _ => 1) :=
        sumNat_eq occs.length _ _ (fun i _ => by cases side i <;> simp)
      rw [h1, sumNat_ones]
    have hside_true_ge2 : 2 ≤ countP occs.length (fun i => side i = true) := by
      cases hb0 : b0
      · have heq : countP occs.length (fun i => side i = true) = countP occs.length (fun i => inU1 i = true) := by
          rw [countP_eq_sumNat, countP_eq_sumNat]
          exact sumNat_eq occs.length _ _ (fun i _ => by simp [side, hb0])
        rw [heq]; exact hinU1_two_true
      · have heq : countP occs.length (fun i => side i = true) = countP occs.length (fun i => inU1 i = false) := by
          rw [countP_eq_sumNat, countP_eq_sumNat]
          exact sumNat_eq occs.length _ _ (fun i _ => by simp [side, hb0])
        rw [heq]; exact hinU1_two_false
    have hside_false_ge2 : 2 ≤ countP occs.length (fun i => side i = false) := by
      cases hb0 : b0
      · have heq : countP occs.length (fun i => side i = false) = countP occs.length (fun i => inU1 i = false) := by
          rw [countP_eq_sumNat, countP_eq_sumNat]
          exact sumNat_eq occs.length _ _ (fun i _ => by simp [side, hb0])
        rw [heq]; exact hinU1_two_false
      · have heq : countP occs.length (fun i => side i = false) = countP occs.length (fun i => inU1 i = true) := by
          rw [countP_eq_sumNat, countP_eq_sumNat]
          exact sumNat_eq occs.length _ _ (fun i _ => by simp [side, hb0])
        rw [heq]; exact hinU1_two_true
    have hct_eq : countTrueBits (occs.length - 1) mask = countP occs.length (fun i => side i = true) := by
      rw [countTrueBits_eq_sumNat, countP_eq_sumNat]
      have h1 : sumNat (occs.length - 1) (fun j => if bitAt mask j = true then 1 else 0) =
          sumNat (occs.length - 1) (fun j => if side (j + 1) = true then 1 else 0) :=
        sumNat_eq (occs.length - 1) _ _ (fun j hj => by rw [hmask_bit j hj])
      rw [h1]
      have hside0 : side 0 = false := by simp [side, b0]
      have hshift : ∀ k (f : Nat → Nat), f 0 = 0 →
          sumNat (k + 1) f = sumNat k (fun j => f (j + 1)) := by
        intro k f hf0
        induction k with
        | zero => simp [sumNat_succ, sumNat_zero, hf0]
        | succ t ih => rw [sumNat_succ, ih, sumNat_succ]
      have hr_eq : occs.length = (occs.length - 1) + 1 := by omega
      have hres := hshift (occs.length - 1) (fun i => if side i = true then 1 else 0) (by simp [hside0])
      rw [← hr_eq] at hres
      exact hres.symm
    -- Extract witness check for this `mask`
    have hw_mask := (list_all_iff _ _).mp hwits_ok mask (List.mem_range.mpr hmask_lt)
    have hct_ge2 : ¬ (countTrueBits (occs.length - 1) mask < 2) := by omega
    have hcf_ge2 : ¬ (occs.length - countTrueBits (occs.length - 1) mask < 2) := by omega
    have hcond_false : (decide (countTrueBits (occs.length - 1) mask < 2) ||
        decide (occs.length - countTrueBits (occs.length - 1) mask < 2)) = false := by
      simp [hct_ge2, hcf_ge2]
    simp only [hcond_false, Bool.false_eq_true, ↓reduceIte] at hw_mask
    -- Now build the satisfying assignment A on Cp!
    let w := wits.getD mask 0
    let baseA := bitAt w
    let A : Nat → Bool := fun u =>
      (if g u = v' then (if u = u1 then !b0 else b0) else baseA (g u)) != (f u % 2 == 1)
    apply hbad
    refine ⟨A, fun c hc => ?_⟩
    have hc' : c < m0 := hCp_len ▸ hc
    have hd : φ c < m0 := hφ_lt' c hc'
    have hok_d := (list_all_iff _ _).mp hw_mask (φ c) (List.mem_range.mpr hd)
    -- Show clauseOkB works via naeL_of_clauseOkB, then transport to Cp!
    let s_c := sideAt occs mask (φ c)
    let B_c : Nat → Bool := fun u => if u == v' then s_c else baseA u
    have hnae_d : naeLDef Cl0 B_c (φ c) := naeL_of_clauseOkB Cl0 (φ c) B_c hok_d
    rcases hnae_d with ⟨p, hp, q, hq, hne⟩
    have hlen_c : (Cp.getD c []).length = (Cl0.getD (φ c) []).length := by
      rw [← hφ_map' c hc', List.length_map]
    have hp' : p < (Cp.getD c []).length := hlen_c ▸ hp
    have hq' : q < (Cp.getD c []).length := hlen_c ▸ hq
    have hp3 : p < 3 := by rw [← hCp_clen c hc']; exact hp'
    have hq3 : q < 3 := by rw [← hCp_clen c hc']; exact hq'
    have hlit_eq : ∀ r < 3, litVal A ((Cp.getD c []).getD r 0) = litVal B_c ((Cl0.getD (φ c) []).getD r 0) := by
      intro r hr
      have hr' : r < (Cp.getD c []).length := by rw [hCp_clen c hc']; exact hr
      have himg : imgF f ((Cp.getD c []).getD r 0) = (Cl0.getD (φ c) []).getD r 0 := by
        rw [← hφ_map' c hc', getD_map _ _ _ 0 0 hr']
      rw [← himg]
      set l := (Cp.getD c []).getD r 0
      set u := l / 2
      have hpull := litVal_pullback B_c f l
      rw [← hpull]
      unfold litVal
      congr 1
      dsimp only [A, B_c, g]
      by_cases hguv : f u / 2 = v'
      · have hbeq : (f u / 2 == v') = true := beq_iff_eq.mpr hguv
        rw [ite_eq_left hguv, hbeq]
        simp only [↓reduceIte]
        congr 1
        -- Show (if u = u1 then !b0 else b0) = s_c
        have hhas_c : hasVarClB (Cl0.getD (φ c) []) v' = true := by
          have h1 := hasVar_imp_cl c hc' u ⟨r, hr, rfl⟩
          change hasVarClB (Cl0.getD (φ c) []) (f u / 2) = true at h1
          rw [hguv] at h1; exact h1
        rcases hmem_occs (φ c) hd hhas_c with ⟨i, hi, hi_eq⟩
        have hsc_eq : s_c = side i := by
          dsimp only [s_c]
          rw [← hi_eq, sideAt_getElem occs hss mask i hi]
          cases i with
          | zero => simp [side, b0]
          | succ j =>
            have hj : j < occs.length - 1 := by omega
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            exact hmask_bit j hj
        rw [hsc_eq]
        have hin_i : inU1 i = decide (hasVar c u1) := by
          simp only [inU1, hi, dite_eq_left, hi_eq, hφ_ψ c hc']
        dsimp only [side]
        rw [hin_i]
        by_cases hu_u1 : u = u1
        · have hvc : hasVar c u1 := ⟨r, hr, hu_u1⟩
          change (if u = u1 then !b0 else b0) = (decide (hasVar c u1) != b0)
          rw [ite_eq_left hu_u1]
          simp [hvc]
        · have hnovc : ¬ hasVar c u1 := fun h1 =>
            hu_u1 (unique_in_clause c hc' u u1 (hguv.trans hgu1.symm) ⟨r, hr, rfl⟩ h1)
          change (if u = u1 then !b0 else b0) = (decide (hasVar c u1) != b0)
          rw [ite_eq_right hu_u1]
          simp [hnovc]
      · have hbeq : (f u / 2 == v') = false := beq_false_of_ne hguv
        rw [ite_eq_right hguv, hbeq]; simp
    refine ⟨p, hp', q, hq', ?_⟩
    change litVal A ((Cp.getD c []).getD p 0) ≠ litVal A ((Cp.getD c []).getD q 0)
    rw [hlit_eq p hp3, hlit_eq q hq3]
    exact hne
  -- Final pigeonhole contradiction: m0 = ∑_{v<V0} preCount v ≤ capSum < m0!
  have hsum_eq : sumNat V0 (fun v => countP m0 (fun u => g u = v)) = m0 :=
    sumNat_fibers m0 V0 g hg_lt
  have hsum_le : sumNat V0 (fun v => countP m0 (fun u => g u = v)) ≤ capSum := by
    unfold capSum
    change sumNat V0 (fun v => countP m0 (fun u => g u = v)) ≤
      sumNat V0 (fun v => if isLockedB v = true then 1 else degClB v / 2)
    apply sumNat_le V0
    intro v hv
    by_cases hlock : isLockedB v = true
    · simp only [hlock, ↓reduceIte]
      exact hpre_locked v hv hlock
    · simp only [hlock]
      exact hpre_half v hv
  have hcap_lt : capSum < m0 := by
    have h := checkAll_eq
    simp only [checkAll, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2
  omega

end PEqualNP.Outside.L_lib_27750

theorem PEqualNP.Outside.L_lib_27750 : ¬ (∀ (Cl : List (List ℕ)),
  Cl = [[0, 2, 4], [6, 8, 10], [12, 14, 16], [18, 4, 20], [22, 8, 4], [24, 26, 28], [24, 20, 8], [22, 28, 16], [0, 6, 28], [0, 26, 8], [4, 30, 6], [2, 28, 30], [4, 32, 26], [0, 12, 22], [2, 14, 18], [4, 16, 24], [10, 30, 12], [6, 20, 34], [10, 32, 24], [34, 36, 18], [26, 38, 36], [30, 32, 20], [26, 12, 2], [34, 14, 4], [36, 28, 4], [38, 12, 8]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  let minl : List (List ℕ) → Prop := fun F =>
    ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
  let img : (ℕ → ℕ) → ℕ → ℕ := fun f l => 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2
  let onto : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f =>
    ∀ c : ℕ, c < Cp.length → ∃ d : ℕ, d < F.length ∧ (Cp.getD c []).map (img f) = F.getD d []
  let sq : List (List ℕ) → Prop := fun F =>
    (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
    (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)
  let fold : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f => sq Cp ∧ bad Cp ∧ minl Cp ∧ onto Cp F f
  ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 26) := PEqualNP.Outside.L_lib_27750.main_refute
