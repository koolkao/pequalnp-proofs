import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1582_aux

abbrev Z := ZMod 2

def dot {α : Type} (x : α → Z) (R : Finset α) := ∑ i ∈ R, x i

def occ {α : Type} [DecidableEq α] (S : Finset α) (i : α) : Nat := if i ∈ S then 1 else 0

def deg {α β : Type} [Fintype β] [DecidableEq α] (A : β → Finset α) (i : α) : Nat :=
  ∑ j, occ (A j) i

def excess {α : Type} [Fintype α] (f : α → Nat) := ∑ i, (f i - 3)

def Sol {α β : Type} [Fintype α] [Fintype β] (A : β → Finset α) (D T : Nat) :=
  ∃ (N d : Nat) (b : α ↪ Fin N) (P : β → Finset (Fin N))
    (Q : Fin d → Finset (Fin N)) (w : β → Fin d → Z),
    N = Fintype.card α + D ∧ d = D ∧
    (∀ j, (P j).card = min 3 (A j).card) ∧
    (∀ h, (Q h).card = 2 ∨ (Q h).card = 3) ∧
    (∑ h, if (Q h).card = 3 then 1 else 0) = T ∧
    (∀ i, deg P i + deg Q i ≤ 3) ∧
    Function.Bijective (fun x : Fin N → Z => (fun i => x (b i), fun h => dot x (Q h))) ∧
    ∀ x j, dot x (P j) = dot (fun i => x (b i)) (A j) + ∑ h, w j h * dot x (Q h)

def inc {α : Type} : α ↪ Option α := ⟨some, Option.some_injective _⟩

def changeRows {α β : Type} [DecidableEq α] [DecidableEq β] (A : β → Finset α)
    (R : Finset α) (J : Finset β) : Option β → Finset (Option α)
  | none => insert none (R.map inc)
  | some j => if j ∈ J then insert none (((A j) \ R).map inc) else (A j).map inc

theorem fresh {α : Type} (S : Finset α) : none ∉ S.map inc := by
  simp [inc]

theorem old {α : Type} {S : Finset α} {i : α} : some i ∈ S.map inc ↔ i ∈ S := by
  change inc i ∈ S.map inc ↔ _
  exact Finset.mem_map' _

theorem arities {α β : Type} [DecidableEq α] [DecidableEq β]
    (A : β → Finset α) (R : Finset α) (J : Finset β) (sub : ∀ j ∈ J, R ⊆ A j) :
    (changeRows A R J none).card = R.card + 1 ∧
    ∀ j, (changeRows A R J (some j)).card =
      if j ∈ J then (A j).card - R.card + 1 else (A j).card := by
  constructor
  · simp [changeRows, Finset.card_insert_of_notMem (fresh _)]
  · intro j
    by_cases h : j ∈ J
    · simp [changeRows, h, Finset.card_insert_of_notMem (fresh _), Finset.card_sdiff_of_subset (sub j h)]
    · simp [changeRows,h]

theorem degrees {α β : Type} [DecidableEq α] [DecidableEq β] [Fintype β]
    (A : β → Finset α) (R : Finset α) (J : Finset β) (sub : ∀ j ∈ J, R ⊆ A j) :
    deg (changeRows A R J) none = J.card + 1 ∧
    ∀ i, deg (changeRows A R J) (some i) + (if i ∈ R then J.card else 0) =
      deg A i + (if i ∈ R then 1 else 0) := by
  classical
  have memN : none ∈ changeRows A R J none := Finset.mem_insert_self _ _
  have memI (i : α) : some i ∈ changeRows A R J none ↔ i ∈ R := by
    simp [changeRows,inc]
  constructor
  · have h (j : β) : occ (changeRows A R J (some j)) none = if j ∈ J then 1 else 0 := by
      by_cases hj : j ∈ J <;> simp [occ,changeRows,hj,inc]
    simp only [deg,Fintype.sum_option,h]
    simp [occ,memN,Nat.add_comm]
  · intro i
    have h (j : β) : occ (changeRows A R J (some j)) (some i) +
        (if i ∈ R ∧ j ∈ J then 1 else 0) = occ (A j) i := by
      by_cases hj : j ∈ J
      · by_cases hi : i ∈ R
        · simp [occ,changeRows,hj,inc,hi,sub j hj hi]
        · simp [occ,changeRows,hj,inc,hi]
      · simp [occ,changeRows,hj,inc]
    have sums := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => h j)
    simp only [Finset.sum_add_distrib] at sums
    have newOcc : occ (changeRows A R J none) (some i) = if i ∈ R then 1 else 0 := by
      simp only [occ,memI]
    simp only [deg,Fintype.sum_option,newOcc]
    by_cases hi : i ∈ R <;> simp [hi] at sums ⊢ <;> omega

theorem twice (z : Z) : z + z = 0 := by revert z; decide

theorem dotNew {α : Type} [DecidableEq α] (x : Option α → Z) (S : Finset α) :
    dot x (insert none (S.map inc)) = x none + dot (x ∘ some) S := by
  unfold dot
  rw [Finset.sum_insert (fresh _),Finset.sum_map]
  rfl

theorem dot_changed {α β : Type} [DecidableEq α] [DecidableEq β]
    (A : β → Finset α) (R : Finset α) (J : Finset β) (sub : ∀ j ∈ J, R ⊆ A j)
    (x : Option α → Z) (j : β) :
    dot x (changeRows A R J (some j)) = dot (x ∘ some) (A j) +
      if j ∈ J then dot x (changeRows A R J none) else 0 := by
  by_cases hj : j ∈ J
  · have h := Finset.sum_sdiff (f := x ∘ some) (sub j hj)
    simp only [changeRows,hj,ite_true,dotNew]
    change dot (x ∘ some) ((A j) \ R) + dot (x ∘ some) R = dot (x ∘ some) (A j) at h
    rw [← h]
    linear_combination (norm := ring_nf) -(twice (dot (x ∘ some) R))
  · simp [dot,changeRows,hj,inc]

theorem labelStep {α : Type} {d : Nat} (R : Finset α) (f : (Fin d → Z) → Z) :
    Function.Bijective (fun z : (Option α → Z) × (Fin d → Z) =>
      (z.1 ∘ some, Fin.cases (motive := fun _ : Fin (d+1) => Z) (z.1 none + dot (z.1 ∘ some) R + f z.2) z.2)) := by
  let inv := fun z : (α → Z) × (Fin (d+1) → Z) =>
    (fun t : Option α => t.elim (z.2 0 - dot z.1 R - f (z.2 ∘ Fin.succ)) z.1,
      z.2 ∘ Fin.succ)
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨inv, ?_, ?_⟩
  · intro ⟨x,y⟩
    apply Prod.ext
    · funext t
      cases t <;> simp [inv,Function.comp_def]; abel
    · rfl
  · intro ⟨x,y⟩
    apply Prod.ext
    · rfl
    · funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [inv,Function.comp_def]; abel
      · rfl

theorem stepSol {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : β → Finset α) (R : Finset α) (J : Finset β) (sub : ∀ j ∈ J, R ⊆ A j)
    (hr : R.card = 1 ∨ R.card = 2)
    (hp : ∀ j, min 3 (changeRows A R J (some j)).card = min 3 (A j).card)
    {D T : Nat} (h : Sol (changeRows A R J) D T) :
    Sol A (D+1) (T + if R.card = 2 then 1 else 0) := by
  classical
  obtain ⟨N,d,b,P,Q,w,hN,hd,pc,qc,tc,dc,bij,eqn⟩ := h
  let Q' : Fin (d+1) → Finset (Fin N) := Fin.cases (P none) Q
  let w' : β → Fin (d+1) → Z := fun j : β => Fin.cases (if j ∈ J then (1 : Z) else 0)
    (fun h => w (some j) h + if j ∈ J then w none h else 0)
  refine ⟨N,d+1,inc.trans b,P ∘ some,Q',w',?_,by omega,fun j => (pc _).trans (hp j),?_,?_,?_,?_,?_⟩
  · simp at hN
    omega
  · intro h
    refine Fin.cases ?_ qc h
    change (P none).card = 2 ∨ (P none).card = 3
    rw [pc,(arities A R J sub).1]
    omega
  · rw [Fin.sum_univ_succ]
    change (if (P none).card = 3 then 1 else 0) + _ = _
    rw [pc,(arities A R J sub).1]
    change (if min 3 (R.card+1) = 3 then 1 else 0) + (∑ h, if (Q h).card = 3 then 1 else 0) = _
    rw [tc]
    rcases hr with hr|hr <;> simp [hr, Nat.add_comm]
  · intro i
    have h := dc i
    simp only [deg,Fintype.sum_option] at h
    simp only [deg, Fin.sum_univ_succ, Q', Fin.cases_zero, Fin.cases_succ,Function.comp_apply]
    simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h
  · let f := fun y : Fin d → Z => ∑ h, w none h * y h
    have h := (labelStep R f).comp bij
    convert h using 1
    funext x
    apply Prod.ext
    · rfl
    · funext i
      refine Fin.cases ?_ (fun _ => rfl) i
      change dot x (P none) = _
      rw [eqn]
      rw [changeRows,dotNew]
      rfl
  · intro x j
    change dot x (P (some j)) = _ + ∑ h, w' j h * dot x (Q' h)
    rw [eqn, dot_changed A R J sub, Fin.sum_univ_succ]
    simp only [w',Q',Fin.cases_zero,Fin.cases_succ, Function.Embedding.trans_apply,
      inc, Function.Embedding.coeFn_mk, Function.comp_def]
    by_cases hj : j ∈ J
    · simp only [hj,ite_true,one_mul,add_mul, Finset.sum_add_distrib]
      rw [eqn x none]
      generalize dot (fun i => x (b i)) (changeRows A R J none) = z
      generalize (∑ h, w none h * dot x (Q h)) = t
      linear_combination (norm := ring_nf) -(twice t)
    · simp [hj]

theorem keepEx {α : Type} [Fintype α] (f : α → Nat) (g : Option α → Nat)
    (hn : g none ≤ 3) (hs : ∀ i, g (some i) = f i) : excess g = excess f := by
  simp [excess,Fintype.sum_option,hs,Nat.sub_eq_zero_of_le hn]

theorem dropEx {α : Type} [Fintype α] [DecidableEq α] (f : α → Nat) (g : Option α → Nat)
    (i : α) (hi : 3 < f i) (hn : g none ≤ 3)
    (hs : ∀ j, g (some j) + (if j = i then 1 else 0) = f j) : excess g + 1 = excess f := by
  have each (j : α) : (g (some j) - 3) + (if j = i then 1 else 0) = f j - 3 := by
    specialize hs j
    by_cases e : j = i
    · subst j
      simp at *
      omega
    · simp_all
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => each j)
  simpa [excess, Fintype.sum_option, Nat.sub_eq_zero_of_le hn, Finset.sum_add_distrib] using h

theorem baseSol {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
    (A : β → Finset α) (hd : ∀ i, deg A i ≤ 3) (hc : ∀ j, (A j).card ≤ 3) : Sol A 0 0 := by
  classical
  let e := Fintype.equivFin α
  refine ⟨_,0,e.toEmbedding,fun j => (A j).map e.toEmbedding,Fin.elim0,
    fun _ => Fin.elim0,by simp, rfl,fun j => by simp [hc j],(fun h => h.elim0),by simp,?_,?_,?_⟩
  · intro v
    obtain ⟨i,rfl⟩ := e.surjective v
    simpa [deg,occ] using hd i
  · constructor
    · intro x y h
      have h' := congrArg Prod.fst h
      funext v
      obtain ⟨i,rfl⟩ := e.surjective v
      exact congrFun h' i
    · rintro ⟨x,y⟩
      exact ⟨x ∘ e.symm, Prod.ext (by funext i; simp) (Subsingleton.elim _ _)⟩
  · simp [dot]

theorem solveAux (fuel : Nat) : ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : β → Finset α), excess (deg A) + excess (fun j => (A j).card) = fuel →
    Sol A (excess (deg A) + excess (fun j => (A j).card)) (excess (fun j => (A j).card)) := by
  induction fuel using Nat.strong_induction_on with
  | ind fuel ih =>
    intro α β _ _ _ _ A hf
    classical
    let S := excess (deg A)
    let T := excess (fun j => (A j).card)
    by_cases hv : ∃ i, 3 < deg A i
    · obtain ⟨i,hi⟩ := hv
      let rows := Finset.univ.filter (fun j => i ∈ A j)
      have cnt : rows.card = deg A i := by simp [rows,deg,occ]
      obtain ⟨J,hJ,sz⟩ := Finset.exists_subset_card_eq (s := rows) (show 2 ≤ rows.card by omega)
      let R := ({i} : Finset α)
      let B := changeRows A R J
      have sub (j) (h : j ∈ J) : R ⊆ A j := Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp (hJ h)).2
      obtain ⟨rn,rj⟩ := arities A R J sub
      obtain ⟨dn,dj⟩ := degrees A R J sub
      have ar (j) : (B (some j)).card = (A j).card := by
        change (changeRows A R J (some j)).card = _
        rw [rj]
        by_cases hj : j ∈ J
        · have he := Finset.card_le_card (sub j hj)
          have pos : 1 ≤ (A j).card := by simpa [R] using he
          simp only [hj,ite_true,R,Finset.card_singleton]
          omega
        · simp [hj]
      have tEq : excess (fun j => (B j).card) = T :=
        keepEx _ _ (by change (changeRows A R J none).card ≤ 3; rw [rn]; simp [R]) ar
      have sEq : excess (deg B) + 1 = S := by
        apply dropEx _ _ i hi
        · change deg (changeRows A R J) none ≤ 3
          omega
        · intro j
          specialize dj j
          change deg (changeRows A R J) (some j) + _ = _
          by_cases hj : j = i <;> simp [R,hj,sz] at dj ⊢ <;> omega
      have child := ih _ (show excess (deg B) + excess (fun j => (B j).card) < fuel by change S+T = fuel at hf; omega) B rfl
      have step := stepSol A R J sub (Or.inl (by simp [R])) (fun j => congrArg (min 3) (ar j)) child
      simp [R] at step
      change Sol A (S+T) T
      convert step using 1 <;> omega
    · by_cases hr : ∃ j, 3 < (A j).card
      · obtain ⟨j,hj⟩ := hr
        obtain ⟨R,hR,sz⟩ := Finset.exists_subset_card_eq (s := A j) (show 2 ≤ (A j).card by omega)
        let J := ({j} : Finset β)
        let B := changeRows A R J
        have sub (l) (h : l ∈ J) : R ⊆ A l := by simpa [Finset.mem_singleton.mp h] using hR
        obtain ⟨rn,rj⟩ := arities A R J sub
        obtain ⟨dn,dj⟩ := degrees A R J sub
        have ar (l) : (B (some l)).card + (if l = j then 1 else 0) = (A l).card := by
          change (changeRows A R J (some l)).card + _ = _
          rw [rj]
          by_cases hl : l = j <;> simp [J,hl,sz]; omega
        have sEq : excess (deg B) = S := by
          apply keepEx
          · change deg (changeRows A R J) none ≤ 3
            rw [dn]
            simp [J]
          · intro i
            specialize dj i
            change deg (changeRows A R J) (some i) = _
            by_cases hi : i ∈ R <;> simpa [J,hi] using dj
        have tEq : excess (fun l => (B l).card) + 1 = T := by
          apply dropEx _ _ j hj _ ar
          change (changeRows A R J none).card ≤ 3
          omega
        have hp (l) : min 3 (B (some l)).card = min 3 (A l).card := by
          specialize ar l
          by_cases he : l = j <;> simp [he] at ar ⊢ <;> omega
        have child := ih _ (show excess (deg B) + excess (fun j => (B j).card) < fuel by change S+T = fuel at hf; omega) B rfl
        have step := stepSol A R J sub (Or.inr sz) hp child
        simp [sz] at step
        change Sol A (S+T) T
        convert step using 1 <;> omega
      · push Not at hv hr
        have h := baseSol A hv hr
        simpa [excess,fun i => Nat.sub_eq_zero_of_le (hv i),fun j => Nat.sub_eq_zero_of_le (hr j)] using h

def bin (z : Z) : Bool := decide (z = 1)

theorem bin_add (a b : Z) : bin (a + b) = xor (bin a) (bin b) := by
  revert a b
  decide

theorem binary (z : Z) : z = 0 ∨ z = 1 := by revert z; decide

def vec {α : Type} [DecidableEq α] (s : Finset α) (i : α) : Z := if i ∈ s then 1 else 0

def supp {α : Type} [Fintype α] (f : α → Z) : Finset α := Finset.univ.filter (fun i => f i = 1)

theorem vec_supp {α : Type} [Fintype α] [DecidableEq α] (f : α → Z) : vec (supp f) = f := by
  funext i
  rcases binary (f i) with h|h <;> simp [vec,supp,h]

def subsets (α : Type) [Fintype α] [DecidableEq α] : Finset α ≃ (α → Z) where
  toFun := vec
  invFun := supp
  left_inv s := by ext; simp [supp,vec]
  right_inv := vec_supp

theorem bit_dot {α : Type} [DecidableEq α] (s t : Finset α) :
    decide ((s ∩ t).card % 2 = 1) = bin (dot (vec s) t) := by
  have h : dot (vec s) t = ((s ∩ t).card : Z) := by
    simp only [dot,vec,Finset.sum_boole]
    apply congrArg (fun r : Finset α => (r.card : Z))
    ext i
    simp [and_comm]
  rw [h]
  unfold bin
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  have one : (1 : Z).val = 1 := rfl
  constructor
  · intro e
    apply ZMod.val_injective
    simpa [ZMod.val_natCast,one] using e
  · intro e
    simpa [ZMod.val_natCast,one] using congrArg ZMod.val e

theorem coeff {α : Type} [Fintype α] (w y : α → Z) :
    (∑ i, w i * y i) = dot y (supp w) := by
  simp only [dot,supp,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  rcases binary (w i) with h|h <;> simp [h]

end PEqualNP.Outside.L_lib_1582_aux

theorem PEqualNP.Outside.L_lib_1582 :
letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ (k p : Nat) (mask : Fin p → Finset (Fin k)),
let degree := fun (i : Fin k) => (Finset.univ.filter (fun j : Fin p => i ∈ mask j)).card
let split := ∑ i : Fin k, (degree i - 3)
let chain := ∑ j : Fin p, ((mask j).card - 3)
let d := split+chain
let N := k+d
let bit := fun {n : Nat} (x S : Finset (Fin n)) => decide ((x ∩ S).card % 2 = 1)
∃ (base : Fin k ↪ Fin N) (port : Fin p → Finset (Fin N))
    (aux : Fin d → Finset (Fin N)) (shift : Fin p → Finset (Fin d)),
  (∀ j, (port j).card = min 3 (mask j).card) ∧
  (∀ h, (aux h).card = 2 ∨ (aux h).card = 3) ∧
  (Finset.univ.filter (fun h : Fin d => (aux h).card = 3)).card = chain ∧
  (∀ i : Fin N, (Finset.univ.filter (fun j : Fin p => i ∈ port j)).card +
    (Finset.univ.filter (fun h : Fin d => i ∈ aux h)).card ≤ 3) ∧
  let label := fun (y : Finset (Fin N)) =>
    (Finset.univ.filter (fun i : Fin k => base i ∈ y),
     Finset.univ.filter (fun h : Fin d => bit y (aux h) = true))
  Function.Bijective label ∧
    ∀ y j, bit y (port j) = xor (bit (label y).1 (mask j)) (bit (label y).2 (shift j)) := by
  intro k p A deg' S T D N bit
  classical
  have filters {α : Type} (p : α → Prop) (s : Finset α) (d₁ d₂ : DecidablePred p) :
      @Finset.filter _ p d₁ s = @Finset.filter _ p d₂ s := by
    rw [Subsingleton.elim d₁ d₂]
  have ds (i) : PEqualNP.Outside.L_lib_1582_aux.deg A i = deg' i := by
    simp [PEqualNP.Outside.L_lib_1582_aux.deg,PEqualNP.Outside.L_lib_1582_aux.occ,deg']
    exact congrArg Finset.card (filters _ _ _ _)
  have hs : PEqualNP.Outside.L_lib_1582_aux.excess (PEqualNP.Outside.L_lib_1582_aux.deg A) = S := by simp [PEqualNP.Outside.L_lib_1582_aux.excess,ds,S]
  obtain ⟨n,d,b,P,Q,w,hn,hd,pc,qc,tc,dc,bij,eqn⟩ := PEqualNP.Outside.L_lib_1582_aux.solveAux _ A rfl
  have ht : PEqualNP.Outside.L_lib_1582_aux.excess (fun j => (A j).card) = T := rfl
  have en : n = N := by simpa only [N,D,hs,ht,Fintype.card_fin] using hn
  have ed : d = D := by simpa only [D,hs,ht] using hd
  clear hn hd
  subst n d
  have hb {n} (x t : Finset (Fin n)) : bit x t = PEqualNP.Outside.L_lib_1582_aux.bin (PEqualNP.Outside.L_lib_1582_aux.dot (PEqualNP.Outside.L_lib_1582_aux.vec x) t) := by
    rw [← PEqualNP.Outside.L_lib_1582_aux.bit_dot]
    apply Bool.eq_iff_iff.mpr
    simp [bit]
    congr! 3
    ext i
    simp
  refine ⟨b,P,Q,fun j => PEqualNP.Outside.L_lib_1582_aux.supp (w j),pc,qc,?_,?_,?_,?_⟩
  · rw [← ht, ← tc]
    simp only [Finset.sum_boole]
    exact congrArg Finset.card (filters _ _ _ _)
  · intro i
    have h := dc i
    simp only [PEqualNP.Outside.L_lib_1582_aux.deg,PEqualNP.Outside.L_lib_1582_aux.occ,Finset.sum_boole] at h
    convert h using 1
    exact congrArg₂ (· + ·) (congrArg Finset.card (filters _ _ _ _)) (congrArg Finset.card (filters _ _ _ _))
  · have h := (((PEqualNP.Outside.L_lib_1582_aux.subsets (Fin k)).symm.prodCongr (PEqualNP.Outside.L_lib_1582_aux.subsets (Fin D)).symm).bijective.comp bij).comp
      (PEqualNP.Outside.L_lib_1582_aux.subsets (Fin N)).bijective
    convert h using 1
    funext s
    apply Prod.ext
    · ext i
      simp [PEqualNP.Outside.L_lib_1582_aux.subsets,PEqualNP.Outside.L_lib_1582_aux.supp,PEqualNP.Outside.L_lib_1582_aux.vec]
    · ext i
      simp [PEqualNP.Outside.L_lib_1582_aux.subsets,PEqualNP.Outside.L_lib_1582_aux.supp,hb,PEqualNP.Outside.L_lib_1582_aux.bin]
  · intro y j
    simp only [hb,eqn,PEqualNP.Outside.L_lib_1582_aux.coeff,PEqualNP.Outside.L_lib_1582_aux.bin_add]
    congr 2
    · congr 1
      funext i
      simp [PEqualNP.Outside.L_lib_1582_aux.vec]
    · congr 1
      funext i
      rcases PEqualNP.Outside.L_lib_1582_aux.binary (PEqualNP.Outside.L_lib_1582_aux.dot (PEqualNP.Outside.L_lib_1582_aux.vec y) (Q i)) with h|h <;> simp [PEqualNP.Outside.L_lib_1582_aux.vec,PEqualNP.Outside.L_lib_1582_aux.bin,h]
