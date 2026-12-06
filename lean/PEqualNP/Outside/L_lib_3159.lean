import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3159_aux

abbrev G := Equiv.Perm (ZMod 3)
abbrev Gate {ι : Type} (A : ι → Type) := (i : ι) × (A i → G)
abbrev Word {ι : Type} (A : ι → Type) := List (G ⊕ Gate A)

variable {ι : Type} {A : ι → Type}

def value (x : ∀ i, A i) : G ⊕ Gate A → G
  | .inl c => c
  | .inr g => g.2 (x g.1)

def weight : G ⊕ Gate A → ℕ
  | .inl _ => 0
  | .inr _ => 1

def Rep (t : ℕ) (f : (∀ i, A i) → G) : Prop :=
  ∃ l : Word A, (l.map weight).sum = t ∧ ∀ x, (l.map (value x)).prod = f x

theorem constRep (g : G) : Rep (A := A) 0 (fun _ => g) :=
  ⟨[.inl g], rfl, by simp [value]⟩

theorem localRep (i : ι) (g : A i → G) : Rep 1 (fun x => g (x i)) :=
  ⟨[.inr ⟨i,g⟩], rfl, by simp [value]⟩

theorem mulRep {f g : (∀ i, A i) → G} {a b} (hf : Rep a f) (hg : Rep b g) :
    Rep (a+b) (fun x => f x * g x) := by
  obtain ⟨l,hl,hf⟩ := hf
  obtain ⟨k,hk,hg⟩ := hg
  exact ⟨l++k, by simp [hl,hk], by simp [hf,hg]⟩

def invert : G ⊕ Gate A → G ⊕ Gate A
  | .inl c => .inl c⁻¹
  | .inr ⟨i,g⟩ => .inr ⟨i,fun a => (g a)⁻¹⟩

theorem invRep {f : (∀ i, A i) → G} {a} (hf : Rep a f) :
    Rep a (fun x => (f x)⁻¹) := by
  obtain ⟨l,hl,hf⟩ := hf
  have hw (g : G ⊕ Gate A) : weight (invert g) = weight g := by cases g <;> rfl
  have hv (x : ∀ i, A i) (g : G ⊕ Gate A) : value x (invert g) = (value x g)⁻¹ := by cases g <;> rfl
  refine ⟨(l.map invert).reverse, by simpa [List.map_reverse, List.map_map, Function.comp_def, hw] using hl, ?_⟩
  intro x
  change _ = (f x)⁻¹
  rw [← hf x]
  clear hl hf
  induction l with
  | nil => simp
  | cons g l ih =>
    simp only [List.map_cons, List.reverse_cons, List.map_append, List.map_nil,
      List.prod_append, List.prod_cons, List.prod_nil, mul_one, ih, hv, mul_inv_rev]

def trans (a : ZMod 3) : G := Equiv.addRight a

noncomputable def sign (p : Prop) : G := by
  classical
  exact if p then Equiv.neg _ else 1

theorem sign_mul (a b : ℕ) : sign (a % 2 = 1) * sign (b % 2 = 1) =
    sign ((a+b) % 2 = 1) := by
  have ha := Nat.mod_lt a (by decide : 0 < 2)
  have hb := Nat.mod_lt b (by decide : 0 < 2)
  ext x
  rcases (show a % 2 = 0 ∨ a % 2 = 1 by omega) with h | h <;>
    rcases (show b % 2 = 0 ∨ b % 2 = 1 by omega) with k | k <;>
    simp [sign, Nat.add_mod, h, k]

theorem sumRep {m : ℕ} (A : Fin (m+1) → Type) [∀ i, Nonempty (A i)]
    (bit : (i : Fin (m+1)) → A i → Bool) (target : Bool) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    Rep ((Finset.univ.filter (fun i => ∃ a b, bit i a ≠ bit i b)).card)
      (fun x => sign (((∑ i, (if bit i (x i) then 1 else 0 : ℕ)) % 2) =
        (if target then 1 else 0))) := by
  classical
  let v i (a : A i) : ℕ := if bit i a then 1 else 0
  let varied i := ∃ a b, bit i a ≠ bit i b
  have aux (S : Finset (Fin (m+1))) : Rep ((S.filter varied).card)
      (fun x => sign ((∑ i ∈ S, v i (x i)) % 2 = 1)) := by
    induction S using Finset.induction_on with
    | empty => simpa [sign] using (constRep (A := A) 1)
    | @insert i S hi ih =>
      by_cases hv : varied i
      · have hh := mulRep (localRep i (fun a => sign (v i a % 2 = 1))) ih
        simpa [Finset.filter_insert, hv, hi, Finset.sum_insert, sign_mul, Nat.add_comm 1] using hh
      · let a := Classical.choice (inferInstance : Nonempty (A i))
        have hc (z : A i) : v i z = v i a := by
          have he : bit i a = bit i z := by by_contra h; exact hv ⟨a,z,h⟩
          simp [v, he]
        have hh := mulRep (constRep (A := A) (sign (v i a % 2 = 1))) ih
        simpa [Finset.filter_insert, hv, hi, Finset.sum_insert, hc, sign_mul] using hh
  cases target with
  | true =>
    convert aux Finset.univ using 2; congr!; simp
  | false =>
    have hs (b : ℕ) : sign True * sign (b % 2 = 1) = sign ((1+b) % 2 = 1) := by simpa using sign_mul 1 b
    have hh := mulRep (constRep (A := A) (sign True)) (aux Finset.univ)
    have he (a : ℕ) : (1+a) % 2 = 1 ↔ a % 2 = 0 := by omega
    simp only [Nat.zero_add, hs, he] at hh
    convert hh using 2; congr!; simp

noncomputable def lastSign {X : Type} : {r : ℕ} → (Fin r → X → Prop) → X → G
  | 0, _, _ => 1
  | r+1, P, x => sign (P (Fin.last r) x)

theorem negate_last {X : Type} {r : ℕ} (P : Fin r → X → Prop) (x : X) (s : ZMod 3) :
    lastSign P x (-s) = -(lastSign P x s) := by
  cases r with
  | zero => rfl
  | succ r => by_cases hh : P (Fin.last r) x <;> simp [lastSign, sign, hh]

def openCost {r : ℕ} (w : Fin r → ℕ) := ∑ j, w j * 2^(r-j.val-1)

theorem cost_succ {r : ℕ} (w : Fin (r+1) → ℕ) : openCost w =
    2*openCost (fun i => w i.castSucc) + w (Fin.last r) := by
  unfold openCost
  rw [Fin.sum_univ_castSucc, Finset.mul_sum]
  simp only [Fin.val_last, Nat.add_sub_cancel_left, Nat.sub_self, pow_zero, mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hj : r+1-j.castSucc.val-1 = (r-j.val-1)+1 := by simp; omega
  rw [hj, pow_succ]
  ring

theorem buildPrefix {r : ℕ} (P : Fin r → (∀ i, A i) → Prop) (w : Fin r → ℕ)
    (h : ∀ j, Rep (w j) (fun x => sign (P j x))) (a : ZMod 3) :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    Rep (openCost w) (fun x => trans (if ∀ j, P j x then a else 0) * lastSign P x) := by
  classical
  induction r generalizing a with
  | zero =>
    simpa [openCost, lastSign] using (constRep (A := A) (trans a))
  | succ r ih =>
    let Q := fun (i : Fin r) => P i.castSucc
    let old := fun x => trans (if ∀ i, Q i x then -a else 0) * lastSign Q x
    have hold : Rep (openCost (fun j => w j.castSucc)) old := by
      convert ih Q _ (fun j => h j.castSucc) (-a) using 2; congr!
    have hnew := mulRep (mulRep hold (h (Fin.last r))) (invRep hold)
    rw [cost_succ]
    convert hnew using 1
    · omega
    · funext x
      apply (eq_mul_inv_iff_mul_eq).2
      ext s
      have hall : (∀ j, P j x) ↔ (∀ j, Q j x) ∧ P (Fin.last r) x :=
        Fin.forall_fin_succ'.trans (by tauto)
      have hl : lastSign P x = sign (P (Fin.last r) x) := rfl
      have hz : ∀ u : ZMod 3, u+u = -u := by decide
      by_cases hq : ∀ j, Q j x <;> by_cases hp : P (Fin.last r) x <;>
        simp [hall, old, hl, sign, hq, hp, Equiv.Perm.mul_apply, trans,
          negate_last]; linear_combination hz a

def readGate (x : ∀ i, A i) (g : Gate A) := g.2 (x g.1)

theorem collect (l : Word A) : ∃ (k : List (Gate A)) (c : G),
    k.length = (l.map weight).sum ∧
    ∀ x, (l.map (value x)).prod = c * (k.map (readGate x)).prod := by
  induction l with
  | nil => exact ⟨[], 1, rfl, by simp⟩
  | cons g l ih =>
    obtain ⟨k,c,hk,hc⟩ := ih
    cases g with
    | inl d => exact ⟨k,d*c,by simp [weight,hk],by simp [value,hc,mul_assoc]⟩
    | inr g =>
      refine ⟨⟨g.1,fun z => g.2 z * c⟩ :: k,1,by simp [weight,hk,Nat.add_comm],?_⟩
      simp [value, readGate, hc, mul_assoc]

theorem collectAll [Nonempty ι] {t} {f : (∀ i, A i) → G} (h : Rep t f) :
    ∃ k : List (Gate A), k.length ≤ max 1 t ∧ ∀ x, (k.map (readGate x)).prod = f x := by
  obtain ⟨l,hl,hf⟩ := h
  obtain ⟨k,c,hk,hc⟩ := collect l
  cases k with
  | nil =>
    exact ⟨[⟨Classical.choice ‹Nonempty ι›, fun _ => c⟩], le_max_left ..,
      fun x => by simpa [readGate] using (hc x).symm.trans (hf x)⟩
  | cons g k =>
    refine ⟨⟨g.1,fun z => c * g.2 z⟩ :: k, ?_, ?_⟩
    · rw [← hl, ← hk]
      exact le_max_right .. 
    · intro x
      simpa [readGate, mul_assoc] using (hc x).symm.trans (hf x)

theorem realize [Nonempty ι] {t} {f : (∀ i, A i) → G} (h : Rep t f) :
    ∃ (k : ℕ) (pos : Fin k → ι) (next : (j : Fin k) → A (pos j) → G),
      k ≤ max 1 t ∧ ∀ x s,
      (List.finRange k).foldl (fun a j => next j (x (pos j)) a) s = f x s := by
  obtain ⟨l,hl,hf⟩ := collectAll h
  have he (k : List (Gate A)) (x : ∀ i, A i) (s : ZMod 3) :
      k.reverse.foldl (fun a g => readGate x g a) s = (k.map (readGate x)).prod s := by
    induction k with
    | nil => rfl
    | cons g k ih => simp [List.foldl_append, ih, Equiv.Perm.mul_apply]
  refine ⟨l.reverse.length, fun j => (l.reverse.get j).1, fun j => (l.reverse.get j).2,
    by simpa using hl, ?_⟩
  intro x s
  rw [← hf x, ← he]
  conv_rhs => rw [← List.map_get_finRange l.reverse, List.foldl_map]
  rfl

def lastCost {r : ℕ} (w : Fin r → ℕ) :=
  ∑ j, w j * (if j.val+1 = r then 1 else 0)

theorem lastRep {r : ℕ} {P : Fin r → (∀ i, A i) → Prop} {w : Fin r → ℕ}
    (h : ∀ j, Rep (w j) (fun x => sign (P j x))) : Rep (lastCost w) (lastSign P) := by
  cases r with
  | zero =>
    change Rep (lastCost _) (fun _ => 1)
    simpa [lastCost] using (constRep (A := A) 1)
  | succ r =>
    have hh (j : Fin r) : j.val ≠ r := j.isLt.ne
    change Rep (lastCost _) (fun x => sign (P (Fin.last r) x))
    simpa [lastCost, Fin.sum_univ_castSucc, hh] using h (Fin.last r)

theorem close {r : ℕ} (P : Fin r → (∀ i, A i) → Prop) (w : Fin r → ℕ)
    (h : ∀ j, Rep (w j) (fun x => sign (P j x))) :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    Rep (openCost w + lastCost w) (fun x => trans (if ∀ j, P j x then 0 else 1)) := by
  classical
  have hh := mulRep (constRep (A := A) (trans 1))
    (mulRep (buildPrefix P w h (-1)) (lastRep h))
  simp only [Nat.zero_add] at hh
  convert hh using 1
  funext x
  ext s
  have hl : lastSign P x (lastSign P x s) = s := by
    cases r with
    | zero => rfl
    | succ r => by_cases hb : P (Fin.last r) x <;> simp [lastSign, sign, hb]
  by_cases hp : ∀ j, P j x <;> simp [Equiv.Perm.mul_apply, trans, hl, hp]

end PEqualNP.Outside.L_lib_3159_aux

theorem PEqualNP.Outside.L_lib_3159 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (m r : Nat) (size : Fin (m+1) → Nat),
  let A := fun i => Fin (size i + 1)
  ∀ (localBit : (j : Fin r) → (i : Fin (m+1)) → A i → Bool) (target : Fin r → Bool),
    let w := fun j => ((Finset.univ : Finset (Fin (m+1))).filter
      (fun i => ∃ z z' : A i, localBit j i z ≠ localBit j i z')).card
    let cost := ∑ j : Fin r, w j *
      (2^(r-j.val-1) + (if j.val+1 = r then 1 else 0))
    let pass := fun (x : (i : Fin (m+1)) → A i) =>
      ∀ j : Fin r, ((∑ i : Fin (m+1), (if localBit j i (x i) then 1 else 0 : Nat)) % 2)
        = (if target j then 1 else 0)
    ∃ (t : Nat) (pos : Fin t → Fin (m+1))
      (next : (j : Fin t) → A (pos j) → Equiv.Perm (ZMod 3)),
      t ≤ max 1 cost ∧ ∀ (x : (i : Fin (m+1)) → A i) (s : ZMod 3),
        (List.finRange t).foldl (fun a j => next j (x (pos j)) a) s =
          s + (if pass x then 0 else 1) := by
  classical
  let _ : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  dsimp only
  intro m r size bit target
  let A (i : Fin (m+1)) := Fin (size i + 1)
  let P (j : Fin r) (x : ∀ i, A i) :=
    ((∑ i : Fin (m+1), (if bit j i (x i) then 1 else 0 : ℕ)) % 2) =
      (if target j then 1 else 0)
  let w (j : Fin r) := (Finset.univ.filter (fun i => ∃ a b, bit j i a ≠ bit j i b)).card
  have h (j : Fin r) : L_lib_3159_aux.Rep (w j) (fun x => L_lib_3159_aux.sign (P j x)) :=
    L_lib_3159_aux.sumRep A (bit j) (target j)
  obtain ⟨t,pos,next,ht,hs⟩ := L_lib_3159_aux.realize (L_lib_3159_aux.close P w h)
  refine ⟨t,pos,next,?_,hs⟩
  simp only [Nat.mul_add, Finset.sum_add_distrib]
  convert ht using 2
  unfold L_lib_3159_aux.openCost L_lib_3159_aux.lastCost
  congr!
