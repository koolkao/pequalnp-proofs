import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1927_aux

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

noncomputable def width {m} (p : Probe m) :=
  (Finset.univ.filter fun i => p.1 i ≠ 3).card + (Finset.univ.filter fun i => p.2 i ≠ 3).card

def flip {m} (i : I m) (s : I m → Bool) := Function.update s i (!(s i))

noncomputable def sensitive {m} (p : Probe m) (π : Equiv.Perm (I m)) (s : I m → Bool) :=
  Finset.univ.filter fun i => ans (π,s) p % 2 ≠ ans (π,flip i s) p % 2

theorem noFree {m} (p : Probe m) (π : Equiv.Perm (I m)) (s : I m → Bool) (i)
    (hi : i ∈ sensitive p π s) :
    ∀ j, ¬(p.1 j = 3 ∧ p.2 (π j) = 3) := by
  intro j hj
  have hn := (Finset.mem_filter.mp hi).2
  rw [normal,normal] at hn
  have hpos := Finset.card_pos.mpr (show (Finset.univ.filter fun a => p.1 a = 3 ∧ p.2 (π a) = 3).Nonempty
    from ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩)
  obtain ⟨l,he⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  dsimp only at hn
  split_ifs at hn <;> simp [he,pow_succ] at hn

theorem doubly {m} (p : Probe m) (π : Equiv.Perm (I m)) (s : I m → Bool) (i)
    (hi : i ∈ sensitive p π s) : p.1 i ≠ 3 ∧ p.2 (π i) ≠ 3 := by
  have hn := (Finset.mem_filter.mp hi).2
  rw [normal,normal] at hn
  dsimp only at hn
  by_contra! ht
  have he (j) : good (p.1 j) (p.2 (π j)) (s j) ↔ good (p.1 j) (p.2 (π j)) (flip i s j) := by
    by_cases h : j = i
    · subst j
      unfold good
      by_cases hx : p.1 i = 3 <;> simp_all
    · simp [flip,h]
  simp only [← he] at hn
  exact hn rfl

theorem sensBound {m} (p : Probe m) (hw : width p ≤ m+1)
    (π : Equiv.Perm (I m)) (s : I m → Bool) : (sensitive p π s).card ≤ 1 := by
  by_cases hn : (sensitive p π s).Nonempty
  · obtain ⟨i,hi⟩ := hn
    have hf := noFree p π s i hi
    have he := freeEq π p
    have hfree : (Finset.univ.filter fun i => p.1 i = 3 ∧ p.2 (π i) = 3) = ∅ := by
      exact Finset.filter_false_of_mem fun j _ => hf j
    rw [hfree,Finset.card_empty,zero_add] at he
    change width p = _ at he
    have hs : (sensitive p π s).card ≤ overlap π p :=
      Finset.card_le_card (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _,doubly p π s j hj⟩)
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

def valid {m q : Nat} (d : Nat) (bank : Fin q → Probe m) :=
    (∀ j, width (bank j) ≤ m+1) ∧
    ∀ x y : Hidden m, x ≠ y → d ≤ (Finset.univ.filter
      (fun j => ans x (bank j) % 2 ≠ ans y (bank j) % 2)).card

theorem countSens {m q d : Nat} (bank : Fin q → Probe m) (hv : valid d bank)
    (π : Equiv.Perm (I m)) (s : I m → Bool) :
    m*d ≤ ∑ j, (sensitive (bank j) π s).card := by
  classical
  have hn (i : I m) : (π,s) ≠ (π,flip i s) := by
    intro he
    have h := congrFun (congrArg Prod.snd he) i
    cases hh : s i <;> simp_all [flip]
  have he := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hv.2 _ _ (hn i))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  simp only [Finset.card_filter] at he
  rw [Finset.sum_comm] at he
  simpa only [sensitive,Finset.card_filter,I,Nat.cast_id] using he

theorem minSize {m q d : Nat} (bank : Fin q → Probe m) (hv : valid d bank) :
    m*d ≤ q := by
  apply (countSens bank hv (Equiv.refl _) (fun _ => false)).trans
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => sensBound _ (hv.1 j) (Equiv.refl _) (fun _ => false))

theorem sat {m d : Nat} (bank : Fin (m*d) → Probe m) (hv : valid d bank)
    (π : Equiv.Perm (I m)) (s : I m → Bool) (j) : (sensitive (bank j) π s).card = 1 := by
  have hl := countSens bank hv π s
  by_contra hn
  have he := Finset.sum_lt_sum (s := Finset.univ) (fun j _ => sensBound _ (hv.1 j) π s)
    ⟨j, Finset.mem_univ _,lt_of_le_of_ne (sensBound _ (hv.1 j) π s) hn⟩
  simp at he
  omega


def query {m d : Nat} (word : I m → Fin d → Bool) (i : I m) (h : Fin d) : Probe m :=
  (fun j => if j = i then 1 else 3, fun j => if word j h then 1 else 2)

theorem sizeQuery {m d : Nat} (word : I m → Fin d → Bool) (i : I m) (h : Fin d) :
    width (query word i h) ≤ m+1 := by
  have he : ∀ j : I m, (if word j h then (1:Fin 4) else 2) ≠ 3 := by intro j; split <;> decide
  simp [width,query,he,I,Nat.add_comm]
  exact Finset.card_le_one.mpr (by simp_all)

theorem readQuery {m d : Nat} (word : I m → Fin d → Bool) (i : I m) (h : Fin d) (x : Hidden m) :
    ans x (query word i h) % 2 = (xor (word (x.1 i) h) (x.2 i)).toNat := by
  have hh (j : I m) : (if word j h then (1:Fin 4) else 2) ≠ 3 := by split <;> decide
  have he : (∀ j, good ((query word i h).1 j) ((query word i h).2 (x.1 j)) (x.2 j)) ↔
      xor (word (x.1 i) h) (x.2 i) = true := by
    constructor
    · intro h'
      have H := h' i
      cases hw : word (x.1 i) h <;> cases hs : x.2 i <;> simp_all [good,query]
    · intro h' j
      by_cases hj : j = i
      · subst j
        cases hw : word (x.1 i) h <;> cases hs : x.2 i <;> simp_all [good,query]
      · cases hw : word (x.1 j) h <;> simp [good,query,hj,hw]
  rw [normal]
  simp only [query,hh, and_false,Finset.filter_false,Finset.card_empty,pow_zero]
  unfold query at he
  simp only [he]
  cases xor (word (x.1 i) h) (x.2 i) <;> decide

noncomputable def dist {α : Type*} [Fintype α] (f g : α → Bool) :=
  (Finset.univ.filter (fun i => f i ≠ g i)).card

theorem distanceXor {d} (v w : Fin d → Bool) (a b : Bool) :
    dist (fun h => xor (v h) a) (fun h => xor (w h) b) =
      if a = b then dist v w else d - dist v w := by
  have he := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun h => v h ≠ w h)
  have hc : (Finset.univ.filter (fun h => v h = w h)).card = d-dist v w := by
    simp [dist] at he ⊢
    omega
  cases a <;> cases b <;> simp [dist] at hc ⊢ <;> assumption

theorem construct {m d : Nat} (words : I m → Fin d → Bool)
    (hw : ∀ i j, i ≠ j → 2 * dist (words i) (words j) = d) :
    ∃ bank : Fin (m*d) → Probe m, valid d bank := by
  classical
  let e : Fin (m*d) ≃ I m × Fin d := Fintype.equivOfCardEq (by simp [I])
  let bank := fun j => query words (e j).1 (e j).2
  refine ⟨bank,fun j => sizeQuery _ _ _,?_⟩
  intro x y hxy
  let D := fun i => dist (fun h => xor (words (x.1 i) h) (x.2 i))
    (fun h => xor (words (y.1 i) h) (y.2 i))
  have eqn : (Finset.univ.filter
      (fun j => ans x (bank j) % 2 ≠ ans y (bank j) % 2)).card = ∑ i, D i := by
    simp only [Finset.card_filter]
    rw [← e.symm.sum_comp,Fintype.sum_prod_type]
    have H (a b : Bool) : a.toNat ≠ b.toNat ↔ a ≠ b := by cases a <;> cases b <;> decide
    simp only [bank,e.apply_symm_apply,readQuery,H,D,dist,Finset.card_filter]
  rw [eqn]
  by_cases hp : x.1 = y.1
  · have he : ∃ i, x.2 i ≠ y.2 i := by
      by_contra! he
      exact hxy (Prod.ext hp (funext he))
    obtain ⟨i,hi⟩ := he
    apply le_trans _ (Finset.single_le_sum (f := D) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    simp [D,hp,hi,dist]
  · have hd : ∃ i, x.1 i ≠ y.1 i := by
      by_contra! h
      exact hp (Equiv.ext h)
    obtain ⟨i,hi⟩ := hd
    let j := y.1.symm (x.1 i)
    have hj : j ≠ i := fun h => hi (by simpa [j] using congrArg y.1 h)
    have hji : x.1 j ≠ y.1 j := by
      simp only [j,Equiv.apply_symm_apply]
      intro h
      exact hj (x.1.injective h)
    have H (a : I m) (ha : x.1 a ≠ y.1 a) : 2*D a = d := by
      have he := hw _ _ ha
      dsimp only [D]
      rw [distanceXor]
      split <;> omega
    have hl := Finset.sum_le_sum_of_subset (f := D) (Finset.subset_univ ({j,i} : Finset (I m)))
    simp [hj] at hl
    have h1 := H i hi
    have h2 := H j hji
    omega

abbrev Desc (m : Nat) := Bool × I m × (I m → Bool)

def owner {m} (D : Desc m) (π : Equiv.Perm (I m)) :=
  if D.1 then D.2.1 else π.symm D.2.1

def val {m} (D : Desc m) (x : Hidden m) :=
  xor (D.2.2 (if D.1 then x.1 D.2.1 else x.1.symm D.2.1)) (x.2 (owner D x.1))

theorem descr {m d} (bank : Fin (m*d) → Probe m) (hv : valid d bank) (j) :
    ∃ D : Desc m, ∀ x, ans x (bank j) % 2 = (val D x).toNat := by
  classical
  let p := bank j
  have hs (π : Equiv.Perm (I m)) : ∃ i, i ∈ sensitive p π (fun _ => false) :=
    Finset.card_pos.mp (by rw [show (sensitive p π (fun _ => false)).card = 1 from sat bank hv _ _ _]; decide)
  have hf (π : Equiv.Perm (I m)) : ∀ i, ¬(p.1 i = 3 ∧ p.2 (π i) = 3) := by
    obtain ⟨i,hi⟩ := hs π
    exact noFree _ _ _ i hi
  let idp := Equiv.refl (I m)
  obtain ⟨i,hi⟩ := hs idp
  have hpins : p.1 i ≠ 3 ∧ p.2 i ≠ 3 := doubly _ _ _ _ hi
  have nz (a) : p.1 a ≠ 0 ∧ p.2 a ≠ 0 := by
    have H := (Finset.mem_filter.mp hi).2
    by_contra hn
    have hh (s : I m → Bool) : ¬∀ j, good (p.1 j) (p.2 (idp j)) (s j) :=
      fun hh => hn ⟨(hh a).1,(hh a).2.1⟩
    simp only [normal,hh,ite_false,ne_eq,not_true_eq_false] at H
  have full : (∀ a, p.2 a ≠ 3) ∨ (∀ a, p.1 a ≠ 3) := by
    by_contra! h
    obtain ⟨⟨a,ha⟩,b,hb⟩ := h
    exact hf (Equiv.swap a b) b ⟨hb,by simpa using ha⟩
  have hw := hv.1 j
  change width p ≤ m+1 at hw
  have one (f : I m → Fin 4) (h : (Finset.univ.filter fun a => f a ≠ 3).card ≤ 1)
      (hh : f i ≠ 3) : ∀ a, f a ≠ 3 ↔ a = i := by
    intro a
    refine ⟨fun ha => ?_,fun e => e ▸ hh⟩
    exact Finset.card_le_one.mp h _ (by simpa using ha) _ (by simpa using hh)
  have read (x : Hidden m) (a : I m) (hu : ∀ b, (p.1 b ≠ 3 ∧ p.2 (x.1 b) ≠ 3) ↔ b = a) :
      ans x p % 2 = (xor (decide (p.1 a = p.2 (x.1 a))) (x.2 a)).toNat := by
    have hpin := (hu a).mpr rfl
    have hg : (∀ b, good (p.1 b) (p.2 (x.1 b)) (x.2 b)) ↔
        ((p.1 a = p.2 (x.1 a)) ↔ x.2 a = false) := by
      constructor
      · intro h
        simpa [good,hpin.1,hpin.2,(nz a).1,(nz (x.1 a)).2] using h a
      · intro h b
        by_cases hb : b = a
        · subst b; simp [good,(nz a).1,(nz (x.1 a)).2,h]
        · have := (hu b).not.mpr hb
          unfold good
          exact ⟨(nz b).1,(nz (x.1 b)).2,by tauto⟩
    rw [normal]
    simp only [hg,Finset.filter_false_of_mem (fun b _ => hf x.1 b),Finset.card_empty,pow_zero]
    by_cases hh : p.1 a = p.2 (x.1 a) <;> cases h : x.2 a <;> simp [hh]
  rcases full with hr | hl
  · have h := one p.1 (by simpa [width,hr,I,Nat.add_comm m 1] using hw) hpins.1
    refine ⟨(true,i,fun b => decide (p.1 i = p.2 b)),fun x => ?_⟩
    exact read x i (fun b => by simp [hr,h])
  · have h := one p.2 (by simpa [width,hl,I] using hw) hpins.2
    refine ⟨(false,i,fun a => decide (p.1 a = p.2 i)),fun x => ?_⟩
    have H := read x (x.1.symm i) (fun b => by simp [hl,h,Equiv.eq_symm_apply])
    simpa [val,owner] using H


def sep {m q : Nat} (D : Fin q → Desc m) (d : Nat) :=
  ∀ x y : Hidden m, x ≠ y → d ≤ dist (fun j => val (D j) x) (fun j => val (D j) y)

def diff (a b : Bool) : Nat := if a = b then 0 else 1

theorem distEq {α : Type*} [Fintype α] (f g : α → Bool) :
    dist f g = ∑ j, diff (f j) (g j) := by
  simp only [dist,Finset.card_filter,diff,ite_not]

theorem fiber {m d : Nat} {D : Fin (m*d) → Desc m} (hs : sep D d) (π : Equiv.Perm (I m)) (a : I m) :
    ∑ j, (if owner (D j) π = a then 1 else 0) = d := by
  classical
  have hl (i : I m) : d ≤ ∑ j, (if owner (D j) π = i then 1 else 0) := by
    let x : Hidden m := (π,fun _ => false)
    let y : Hidden m := (π,fun b => decide (b = i))
    have hne : x ≠ y := by
      intro he
      have := congrFun (congrArg Prod.snd he) i
      simp [x,y] at this
    have h := hs x y hne
    rw [distEq] at h
    convert h using 1
    apply Finset.sum_congr rfl
    intro j _
    by_cases he : owner (D j) π = i <;> simp [x,y,val,diff,he]
  by_contra hn
  have hh := Finset.sum_lt_sum (s := Finset.univ) (fun i _ => hl i)
    ⟨a,Finset.mem_univ _,lt_of_le_of_ne (hl a) (Ne.symm hn)⟩
  rw [Finset.sum_comm] at hh
  simp [I] at hh

def swapD {m} (D : Desc m) : Desc m := (!D.1,D.2)

def invX {m} (x : Hidden m) : Hidden m := (x.1.symm,fun j => x.2 (x.1.symm j))

theorem dual {m q d} (D : Fin q → Desc m) (h : sep D d) : sep (fun j => swapD (D j)) d := by
  intro x y hne
  have hi (x : Hidden m) : invX (invX x) = x := by cases x; simp [invX]
  have hv (a : Desc m) (x : Hidden m) : val (swapD a) x = val a (invX x) := by
    rcases a with ⟨b,i,f⟩
    cases b <;> simp [invX,swapD,val,owner]
  simpa only [hv] using h (invX x) (invX y)
    (fun he => hne (by simpa only [hi] using congrArg invX he))

def row {m} (D : Desc m) (a : I m) := D.1 = true ∧ D.2.1 = a

theorem rowIneq {m d} (D : Fin (m*d) → Desc m) (hs : sep D d) (a r t : I m)
    (hrt : r ≠ t) (c : Bool) :
    (∑ j, if row (D j) a then 1 else 0) ≤
      2 * ∑ j, if row (D j) a then diff ((D j).2.2 r) (xor ((D j).2.2 t) c) else 0 := by
  classical
  let π := Equiv.swap a r
  have har : π a = r := Equiv.swap_apply_left _ _
  let b := π.symm t
  have hbt : π b = t := π.apply_symm_apply t
  have hab : a ≠ b := fun h => hrt (har.symm.trans ((congrArg π h).trans hbt))
  let ρ := (Equiv.swap a b).trans π
  have hr1 : ρ a = t := by simp [ρ,hbt]
  have hr2 : ρ b = r := by simp [ρ,har]
  let X : Bool → Hidden m := fun u => (π,fun j => if j = b then u else false)
  let Y : Bool → Hidden m := fun v => (ρ,fun j => if j = a then c else if j = b then v else false)
  let A := fun j u v => diff (val (D j) (X u)) (val (D j) (Y v))
  have hlo (u v : Bool) : d ≤ ∑ j, A j u v := by
    have hn : X u ≠ Y v := fun he => hrt (har.symm.trans ((congrArg (fun z : Hidden m => z.1 a) he).trans hr1))
    simpa only [distEq,A] using hs (X u) (Y v) hn
  let R := fun j => if row (D j) a then 1 else 0
  let B := fun j => if row (D j) a then diff ((D j).2.2 r) (xor ((D j).2.2 t) c) else 0
  let I1 := fun j => if owner (D j) π = a then 1 else 0
  let I2 := fun j => if owner (D j) π = b then 1 else 0
  have single (j) : A j false false + A j false true + A j true false + A j true true + 2*R j =
      2*(I1 j+I2 j) + 4*B j := by
    rcases hD : D j with ⟨mode,i,w⟩
    dsimp [A,X,Y,R,B,I1,I2]
    rw [hD]
    cases mode
    · let z := π.symm i
      have he : ρ.symm i = Equiv.swap a b z := rfl
      by_cases h : z = a
      · have hx : π.symm i = a := h
        simp [val,owner,row,hx,he,h,hab,hab.symm]
        cases w a <;> cases w b <;> decide
      · by_cases h' : z = b
        · have hx : π.symm i = b := h'
          simp [val,owner,row,hx,he,h',hab.symm]
          cases w a <;> cases w b <;> cases c <;> decide
        · have hx : π.symm i ≠ a := h
          have hx' : π.symm i ≠ b := h'
          simp [val,owner,row,hx,hx',he,Equiv.swap_apply_of_ne_of_ne h h',z,diff]
    · by_cases h : i = a
      · subst i
        simp [val,owner,row,har,hr1,hab,diff]
        split <;> decide
      · by_cases h' : i = b
        · subst i
          simp [val,owner,row,hbt,hr2,hab.symm]
          cases w r <;> cases w t <;> decide
        · have he : ρ i = π i := by simp [ρ,Equiv.swap_apply_of_ne_of_ne h h']
          simp [val,owner,row,h,h',he,diff]
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => single j)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at he
  have h1 : ∑ j, I1 j = d := fiber hs π a
  have h2 : ∑ j, I2 j = d := fiber hs π b
  change (∑ j, R j) ≤ 2*∑ j, B j
  have h3 := hlo false false
  have h4 := hlo false true
  have h5 := hlo true false
  have h6 := hlo true true
  omega


theorem rowEqual {m d} (D : Fin (m*d) → Desc m) (hs : sep D d) (a r t : I m) (hrt : r ≠ t) :
    2*(∑ j, if row (D j) a then diff ((D j).2.2 r) ((D j).2.2 t) else 0) =
      ∑ j, if row (D j) a then 1 else 0 := by
  classical
  let R := fun j => if row (D j) a then 1 else 0
  let W := fun c j => if row (D j) a then diff ((D j).2.2 r) (xor ((D j).2.2 t) c) else 0
  have h1 : ∑ j, R j ≤ 2 * ∑ j, W false j := rowIneq D hs a r t hrt false
  have h2 : ∑ j, R j ≤ 2 * ∑ j, W true j := rowIneq D hs a r t hrt true
  have he : (∑ j, W false j) + (∑ j, W true j) = ∑ j, R j := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hr : row (D j) a
    · cases h : (D j).2.2 r <;> cases h' : (D j).2.2 t <;> simp [R,W,hr,h,h',diff]
    · simp [R,W,hr]
  have hh : 2*(∑ j, W false j) = ∑ j,R j := by omega
  simpa [R,W] using hh

theorem extract {m d : Nat} (hm : 0 < m) (bank : Fin (m*d) → Probe m) (hv : valid d bank) :
    ∃ words : I m → Fin d → Bool, ∀ i j, i ≠ j → 2*dist (words i) (words j) = d := by
  classical
  choose D hd using descr bank hv
  have hs : sep D d := by
    intro x y hne
    have he (a b : Bool) : a.toNat ≠ b.toNat ↔ a ≠ b := by cases a <;> cases b <;> decide
    simpa only [dist,hd,he] using hv.2 x y hne
  let a : I m := ⟨0,hm⟩
  let T := Finset.univ.filter (fun j => (D j).2.1 = a)
  have hc : T.card = d := by
    have h := fiber hs (Equiv.refl _) a
    have Ho (j) : owner (D j) (Equiv.refl _) = (D j).2.1 := by simp [owner]
    simpa only [Ho,Finset.sum_boole,Nat.cast_id,T] using h
  let e : Fin d ≃ T := Fintype.equivOfCardEq (by simp [hc])
  let w := fun i (j : Fin d) => (D (e j).val).2.2 i
  refine ⟨w,?_⟩
  intro i j hij
  have hR := rowEqual D hs a i j hij
  have hC := rowEqual (fun b => swapD (D b)) (dual D hs) a i j hij
  let B := fun b => diff ((D b).2.2 i) ((D b).2.2 j)
  have split (f : Fin (m*d) → Nat) : (∑ b ∈ T, f b) =
      (∑ b, if row (D b) a then f b else 0) +
      (∑ b, if row (swapD (D b)) a then f b else 0) := by
    simp only [T, Finset.sum_filter,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b _
    cases hh : (D b).1 <;> by_cases hb : (D b).2.1 = a <;> simp [row,swapD,hh,hb]
  have hsum : dist (w i) (w j) = ∑ b ∈ T, B b := by
    rw [distEq,← Finset.sum_coe_sort T B]
    exact e.sum_comp (fun b : T => B b)
  rw [hsum,split]
  have he := split (fun _ => 1)
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,Nat.cast_id,hc] at he
  change 2*(∑ b, if row (D b) a then B b else 0) = _ at hR
  change 2*(∑ b, if row (swapD (D b)) a then B b else 0) = _ at hC
  omega

end PEqualNP.Outside.L_lib_1927_aux

theorem PEqualNP.Outside.L_lib_1927 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (m d : Nat), 2 ≤ m → 0 < d →
  let I := Fin m
  let Hidden := (Equiv.Perm I) × (I → Bool)
  let Probe := (I → Fin 4) × (I → Fin 4)
  let fits := fun (a : Fin 4) (v : Bool) => a = 3 ∨ a = (if v then 1 else 2)
  let ans := fun (x : Hidden) (probe : Probe) =>
    (Finset.univ.filter (fun s : I → Bool => ∀ i,
      fits (probe.1 i) (s i) ∧ fits (probe.2 (x.1 i)) (if x.2 i then !(s i) else s i))).card
  let width := fun (z : Probe) =>
    (Finset.univ.filter (fun i => z.1 i ≠ 3)).card +
    (Finset.univ.filter (fun i => z.2 i ≠ 3)).card
  let valid := fun (q : Nat) (bank : Fin q → Probe) =>
    (∀ j, width (bank j) ≤ m+1) ∧
    ∀ x y : Hidden, x ≠ y →
      d ≤ (Finset.univ.filter (fun j => ans x (bank j) % 2 ≠ ans y (bank j) % 2)).card
  (∀ (q : Nat) (bank : Fin q → Probe), valid q bank → m*d ≤ q) ∧
  ((∃ bank : Fin (m*d) → Probe, valid (m*d) bank) ↔
    ∃ words : I → Fin d → Bool, ∀ i j : I, i ≠ j →
      2*(Finset.univ.filter (fun h => words i h ≠ words j h)).card = d) := by
  classical
  dsimp only
  intro m d hm _
  have H : (∀ (q : Nat) (bank : Fin q → PEqualNP.Outside.L_lib_1927_aux.Probe m),
      PEqualNP.Outside.L_lib_1927_aux.valid d bank → m*d ≤ q) ∧
      ((∃ bank : Fin (m*d) → PEqualNP.Outside.L_lib_1927_aux.Probe m,
        PEqualNP.Outside.L_lib_1927_aux.valid d bank) ↔ ∃ words : Fin m → Fin d → Bool,
          ∀ i j, i ≠ j → 2*PEqualNP.Outside.L_lib_1927_aux.dist (words i) (words j) = d) := by
    refine ⟨fun _ bank hv => PEqualNP.Outside.L_lib_1927_aux.minSize bank hv,?_,?_⟩
    · rintro ⟨bank,hb⟩
      exact PEqualNP.Outside.L_lib_1927_aux.extract (by omega) bank hb
    · rintro ⟨w,hw⟩
      exact PEqualNP.Outside.L_lib_1927_aux.construct w hw
  unfold PEqualNP.Outside.L_lib_1927_aux.valid PEqualNP.Outside.L_lib_1927_aux.width
    PEqualNP.Outside.L_lib_1927_aux.ans PEqualNP.Outside.L_lib_1927_aux.fits
    PEqualNP.Outside.L_lib_1927_aux.dist at H
  convert! H using 1 <;> congr!
