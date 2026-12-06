import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1702_aux

open Finset

abbrev V (d : ℕ) := Fin d → Fin 3

def supp {d} (x : V d) := univ.filter (fun j => x j ≠ 0)

def adj {d} (x y : V d) := (univ.filter (fun j => x j ≠ y j)).card = 1

def pre {d} (p : V d) (l : ℕ) : V d := fun i => if i.val < l then p i else 0

def line {d} (p : V d) (l : ℕ) (j : Fin d) (t : Fin 3) : V d :=
  Function.update (pre p l) j t

def axis {d} (j : Fin d) (t : Fin 3) : V d := Function.update 0 j t

theorem adjAt {d} {x y : V d} (j : Fin d) (h : x j ≠ y j) (eq : ∀ i, i≠j → x i=y i) :
    adj x y := by
  have H : univ.filter (fun i => x i ≠ y i) = {j} := by
    ext i
    by_cases e : i=j <;> simp_all
  simp [adj,H]

theorem lineAdj {d} (p : V d) (l) (j : Fin d) {a b : Fin 3} (h : a ≠ b) :
    adj (line p l j a) (line p l j b) :=
  adjAt j (by simpa [line]) (fun i hi => by simp [line,Function.update_of_ne hi])

theorem axisAdj {d} (j : Fin d) {a b : Fin 3} (h : a ≠ b) : adj (axis j a) (axis j b) :=
  adjAt j (by simpa [axis]) (fun i hi => by simp [axis,Function.update_of_ne hi])

theorem stepAdj {d} (p : V d) {i j : Fin d} (hi : i ∈ supp p) (hij : i < j) (a : Fin 3) :
    adj (line p i.val j a) (line p (i.val+1) j a) := by
  apply adjAt i
  · simpa [line,Function.update_of_ne hij.ne, pre,ne_comm,supp] using hi
  · intro t ht
    by_cases e : t = j
    · simp [line,e]
    · have h : (t.val < i.val) ↔ (t.val < i.val+1) := by
        have := Fin.val_ne_of_ne ht
        omega
      simp [line,Function.update_of_ne e,pre,h]

def pairs {d} (p : V d) := ((supp p) ×ˢ (supp p)).filter (fun ij => ij.1 < ij.2)

def verts {d} (p : V d) := (pairs p).biUnion (fun ij =>
  {line p (ij.1.val+1) ij.2 1, line p (ij.1.val+1) ij.2 2})

def tri {d} (v : Fin 3 → V d) := univ.image (fun t => (v t,v (t+1)))

def block {d} (p : V d) (i j : Fin d) := tri (line p (i.val+1) j) ∪
  univ.image (fun t => (line p i.val j t,line p (i.val+1) j t))

def edges {d} (p : V d) := (pairs p).biUnion (fun ij => block p ij.1 ij.2)

def baseV (d) : Finset (V d) := insert 0 (univ.biUnion (fun j => {axis j 1,axis j 2}))

def baseD (d) := univ.biUnion (fun j : Fin d => tri (axis j))

theorem two {α : Type} [DecidableEq α] (x y : α) : ({x,y} : Finset α).card ≤ 2 :=
  (card_insert_le ..).trans (by simp)

theorem triCard {d} (v : Fin 3 → V d) : (tri v).card ≤ 3 := by
  simpa [tri] using card_image_le (s := (univ : Finset (Fin 3))) (f := fun t => (v t,v (t+1)))

theorem unionBound {ι α : Type} [DecidableEq α] (S : Finset ι) (f : ι → Finset α) (b : ℕ)
    (h : ∀ i ∈ S, (f i).card ≤ b) : (S.biUnion f).card ≤ S.card*b := by
  exact card_biUnion_le.trans (by simpa using sum_le_sum h)

theorem sizes {d} (p : V d) :
    (verts p).card ≤ (supp p).card*((supp p).card-1) ∧
    (edges p).card ≤ 3*((supp p).card*((supp p).card-1)) := by
  have cp : (pairs p).card*2 = (supp p).card*((supp p).card-1) := by
    rw [pairs,card_product_filter_lt]
    simpa using Nat.choose_succ_right_eq (supp p).card 1
  have v := unionBound (pairs p) _ 2 (fun ij _ => two (line p (ij.1.val+1) ij.2 1) (line p (ij.1.val+1) ij.2 2))
  have e := unionBound (pairs p) (fun ij => block p ij.1 ij.2) 6 (by
    intro ij _
    apply (card_union_le ..).trans
    have h := triCard (line p (ij.1.val+1) ij.2)
    have g := card_image_le (s := (univ : Finset (Fin 3))) (f := fun t => (line p ij.1.val ij.2 t,line p (ij.1.val+1) ij.2 t))
    simp only [card_univ,Fintype.card_fin] at g
    omega)
  exact ⟨v.trans_eq cp, e.trans (by omega)⟩

theorem axisBase {d} (j : Fin d) (t : Fin 3) : axis j t ∈ baseV d := by
  fin_cases t <;> simp [baseV,axis] <;> exact ⟨j,by simp⟩

theorem fill {d} (p : V d) (H : V d → Prop) (h0 : H 0) (ax : ∀ j t, H (axis j t))
    (grow : ∀ i j : Fin d, i∈supp p → j∈supp p → i<j →
      H (pre p (i.val+1)) → (∀ t, H (line p i.val j t)) → ∀ t, H (line p (i.val+1) j t)) :
    ∀ l, H (pre p l) ∧ ∀ j ∈ supp p, l ≤ j.val → ∀ t, H (line p l j t) := by
  intro l
  induction l with
  | zero =>
    have e : pre p 0 = 0 := by funext i; simp [pre]
    exact ⟨e ▸ h0,fun j _ _ t => by simpa only [line,e,axis] using ax j t⟩
  | succ l ih =>
    by_cases act : ∃ i : Fin d, i.val = l ∧ i∈supp p
    · obtain ⟨i,rfl,hi⟩ := act
      have eq : pre p (i.val+1) = line p i.val i (p i) := by
        funext z
        by_cases h : z=i
        · simp [pre,line,h]
        · have e : (z.val < i.val+1) ↔ z.val < i.val := by have := Fin.val_ne_of_ne h; omega
          simp [pre,line,Function.update_of_ne h,e]
      have newH := eq ▸ ih.2 i hi (le_refl _) (p i)
      exact ⟨newH,fun j hj lt => grow i j hi hj (by exact lt) newH (ih.2 j hj (by omega))⟩
    · have eq : pre p (l+1) = pre p l := by
        funext i
        by_cases h : i.val=l
        · have z : p i = 0 := by by_contra ne; exact act ⟨i,h,by simpa [supp] using ne⟩
          simp [pre,z]
        · have e : (i.val<l+1) ↔ i.val<l := by omega
          simp [pre,e]
      exact ⟨eq ▸ ih.1,fun j hj h t => by simpa only [line,eq] using ih.2 j hj (by omega) t⟩

theorem lineZero {d} (p : V d) (l) (j : Fin d) (h : l ≤ j.val) : line p l j 0 = pre p l := by
  funext z
  by_cases e : z=j
  · simp [line,pre,e,not_lt.mpr h]
  · simp [line, Function.update_of_ne e]

theorem covered {d} (p : V d) :
    ∀ l, pre p l ∈ baseV d ∪ verts p ∧ ∀ j ∈ supp p, l ≤ j.val → ∀ t,
      line p l j t ∈ baseV d ∪ verts p := by
  apply fill
  · exact mem_union_left _ (mem_insert_self ..)
  · exact fun j t => mem_union_left _ (axisBase j t)
  · intro i j hi hj ij newH _ t
    have pair : (i,j) ∈ pairs p := by simp [pairs,hi,hj,ij]
    fin_cases t
    · change line p (i.val+1) j 0 ∈ _
      rwa [lineZero p (i.val+1) j ij]
    · exact mem_union_right _ (mem_biUnion.mpr ⟨(i,j),pair,by simp⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨(i,j),pair,by simp⟩)

theorem nextNe : ∀ t : Fin 3, t ≠ t+1 := by decide

theorem alternatives : ∀ a b : Fin 3, a ≠ b → b=a+1 ∨ a=b+1 := by decide

theorem blockValid {d} (p : V d) {e} (he : e ∈ edges p) :
    e.1 ∈ baseV d ∪ verts p ∧ e.2 ∈ baseV d ∪ verts p ∧ adj e.1 e.2 := by
  obtain ⟨⟨i,j⟩,hp,he⟩ := mem_biUnion.mp he
  simp only [pairs,mem_filter,mem_product] at hp
  obtain ⟨⟨hi,hj⟩,ij⟩ := hp
  have ha := (covered p i.val).2 j hj (by exact le_of_lt ij)
  have hb := (covered p (i.val+1)).2 j hj ij
  rcases mem_union.mp he with h|h
  · obtain ⟨t,_,rfl⟩ := mem_image.mp h
    exact ⟨hb _,hb _,lineAdj p _ j (nextNe t)⟩
  · obtain ⟨t,_,rfl⟩ := mem_image.mp h
    exact ⟨ha _,hb _,stepAdj p hi ij t⟩

theorem baseValid {d} {e} (he : e ∈ baseD d) :
    e.1 ∈ baseV d ∧ e.2 ∈ baseV d ∧ adj e.1 e.2 := by
  obtain ⟨j,_,h⟩ := mem_biUnion.mp he
  obtain ⟨t,_,rfl⟩ := mem_image.mp h
  exact ⟨axisBase ..,axisBase ..,axisAdj j (nextNe t)⟩

theorem triInj {d} (h : V d → Fin 3) (v : Fin 3 → V d)
    (good : ∀ e ∈ tri v, h e.1 ≠ h e.2) : Function.Injective (fun t => h (v t)) := by
  intro a b eq
  by_contra ne
  rcases alternatives a b ne with e|e
  · subst b; exact good _ (mem_image_of_mem _ (mem_univ a)) eq
  · subst a; exact good _ (mem_image_of_mem _ (mem_univ b)) eq.symm

theorem forced (a b c : Fin 3 → Fin 3) (ha : Function.Injective a)
    (hb : Function.Injective b) (hc : Function.Injective c)
    (ab : ∀ t, a t ≠ b t) (ac : ∀ t, a t ≠ c t) (eq : b 0 = c 0) : b=c := by
  have ne (f : Fin 3 → Fin 3) (hf : Function.Injective f) :
      f 0 ≠ f 1 ∧ f 0 ≠ f 2 ∧ f 1 ≠ f 2 :=
    ⟨hf.ne (by decide),hf.ne (by decide),hf.ne (by decide)⟩
  have := ne a ha
  have := ne b hb
  have := ne c hc
  have := ab 0
  have := ab 1
  have := ab 2
  have := ac 0
  have := ac 1
  have := ac 2
  funext t
  fin_cases t
  · exact eq
  · change b 1 = c 1
    omega
  · change b 2 = c 2
    omega

theorem agrees {d} (p : V d) (c h : V d → Fin 3)
    (good : ∀ x y, adj x y → c x ≠ c y) (base : ∀ x ∈ baseV d, h x = c x)
    (proper : ∀ e ∈ edges p, h e.1 ≠ h e.2) :
    (h p = c p) ∧ ∀ x ∈ verts p, h x = c x := by
  have H := fill p (fun x => h x = c x) (base _ (mem_insert_self ..)) (fun j t => base _ (axisBase j t))
    (by
      intro i j hi hj ij newH prev t
      let a := line p i.val j
      let b := line p (i.val+1) j
      have incl : block p i j ⊆ edges p := fun e he => mem_biUnion.mpr
        ⟨(i,j),by simp [pairs,hi,hj,ij],he⟩
      have inj (l) : Function.Injective (fun t => c (line p l j t)) := by
        intro u v he
        by_contra ne
        exact good _ _ (lineAdj p l j ne) he
      have fb := triInj h b (fun e he => proper e (incl (mem_union_left _ he)))
      have eq := forced (fun z => c (a z)) (fun z => h (b z)) (fun z => c (b z))
        (inj _) fb (inj _) (fun z => by
          rw [←prev z]
          exact proper _ (incl (mem_union_right _ (mem_image_of_mem _ (mem_univ z)))))
        (fun z => good _ _ (stepAdj p hi ij z)) (by simpa [b,lineZero p _ j ij] using newH)
      exact congrFun eq t)
  have done : pre p d = p := by funext i; simp [pre,i.isLt]
  refine ⟨by simpa [done] using (H d).1,?_⟩
  intro x hx
  obtain ⟨⟨i,j⟩,hp,hx⟩ := mem_biUnion.mp hx
  simp only [pairs,mem_filter,mem_product] at hp
  have hh := (H (i.val+1)).2 j hp.1.2 hp.2
  rcases mem_insert.mp hx with e|e
  · exact e ▸ hh 1
  · exact (mem_singleton.mp e) ▸ hh 2

theorem axisZero {d} (j : Fin d) : axis j 0 = 0 := by
  funext i
  by_cases h : i=j <;> simp [axis,h,Function.update_of_ne]

theorem baseChar {d} (x : V d) : x ∈ baseV d ↔ (supp x).card ≤ 1 := by
  constructor
  · intro hx
    rcases mem_insert.mp hx with e|h
    · subst x; simp [supp]
    · obtain ⟨j,_,hh⟩ := mem_biUnion.mp h
      have axisSmall (t : Fin 3) : (supp (axis j t)).card ≤ 1 := by
        have h : supp (axis j t) ⊆ {j} := by
          intro z hz
          by_contra ne
          have n : z ≠ j := by simpa using ne
          have h := (mem_filter.mp hz).2
          exact h (by simp [axis,Function.update_of_ne n])
        simpa using card_le_card h
      rcases mem_insert.mp hh with e|e
      · exact e ▸ axisSmall 1
      · exact (mem_singleton.mp e) ▸ axisSmall 2
  · intro small
    by_cases ex : ∃ j, x j ≠ 0
    · obtain ⟨j,hj⟩ := ex
      have eq : x = axis j (x j) := by
        funext i
        by_cases e : i=j
        · simp [axis,e]
        · have z : x i=0 := by
            by_contra ne
            exact e (card_le_one.mp small _ (by simpa [supp] using ne) _ (by simpa [supp] using hj))
          simp [axis,Function.update_of_ne e,z]
      rw [eq]
      exact axisBase ..
    · have eq : x=0 := by funext i; by_contra ne; exact ex ⟨i,ne⟩
      exact eq ▸ mem_insert_self ..

theorem supported {d} {p x : V d} (hx : x ∈ verts p) : supp x ⊆ supp p := by
  obtain ⟨⟨i,j⟩,hp,h⟩ := mem_biUnion.mp hx
  have hj := ((mem_product.mp (mem_filter.mp hp).1).2 : j∈supp p)
  have sub (t) : supp (line p (i.val+1) j t) ⊆ supp p := by
    intro z h
    by_cases e : z=j
    · exact e ▸ hj
    · have ne := (mem_filter.mp h).2
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      intro zero
      exact ne (by simp [line,Function.update_of_ne e,pre,zero])
  rcases mem_insert.mp h with e|e
  · exact e ▸ sub 1
  · exact (mem_singleton.mp e) ▸ sub 2

theorem affine {d} (h : V d → Fin 3) (hd : ∀ e ∈ baseD d, h e.1 ≠ h e.2) :
    ∃ c : V d → Fin 3, (∀ x y, adj x y → c x ≠ c y) ∧ ∀ z ∈ baseV d, h z = c z := by
  let term (j : Fin d) (t : Fin 3) := h (axis j t) - h 0
  have zero (j) : term j 0 = 0 := by simp [term,axisZero]
  let c (z : V d) := h 0 + ∑ j, term j (z j)
  have hc0 : c 0 = h 0 := by simp [c,zero]
  have hc (j : Fin d) (t) : c (axis j t) = h (axis j t) := by
    dsimp only [c]
    rw [sum_eq_single j]
    · simp [axis,term]
    · intro i _ hij
      rw [axis, Function.update_of_ne hij]
      exact zero i
    · simp
  refine ⟨c,?_,?_⟩
  · intro x y hadj eq
    obtain ⟨j,hj⟩ := card_eq_one.mp hadj
    have diff : x j ≠ y j := by
      have : j ∈ univ.filter (fun i => x i ≠ y i) := hj ▸ mem_singleton_self _
      exact (mem_filter.mp this).2
    have same (i) (hi : i ∈ univ.erase j) : x i = y i := by
      by_contra ne
      have H : i ∈ univ.filter (fun i => x i ≠ y i) := by simp [ne]
      rw [hj] at H
      exact (mem_erase.mp hi).1 (mem_singleton.mp H)
    have sums := add_left_cancel eq
    change ∑ i, term i (x i) = ∑ i, term i (y i) at sums
    rw [← sum_erase_add _ _ (mem_univ j), ← sum_erase_add _ (fun i => term i (y i)) (mem_univ j)] at sums
    have H : ∑ i ∈ univ.erase j, term i (x i) = ∑ i ∈ univ.erase j, term i (y i) :=
      sum_congr rfl fun i hi => congrArg _ (same i hi)
    rw [H] at sums
    have eq' : h (axis j (x j)) = h (axis j (y j)) := sub_left_inj.mp (add_left_cancel sums)
    exact diff (triInj h (axis j) (fun e he => hd e (mem_biUnion.mpr ⟨j,mem_univ _,he⟩)) eq')
  · intro z hz
    rcases mem_insert.mp hz with e|e
    · exact e ▸ hc0.symm
    · obtain ⟨j,_,hj⟩ := mem_biUnion.mp e
      rcases mem_insert.mp hj with e|e
      · exact e ▸ (hc j 1).symm
      · exact (mem_singleton.mp e) ▸ (hc j 2).symm

theorem construct (d k : ℕ) (p : Fin k → V d) :
    ∃ (U : Finset (V d)) (D : Finset (V d × V d)),
    (∀ i, p i ∈ U) ∧ (∀ x, (supp x).card ≤ 1 → x ∈ U) ∧
    (∀ x ∈ U, (supp x).card ≤ 1 ∨ ∃ i, supp x ⊆ supp (p i)) ∧
    U.card ≤ 1+2*d+∑ i, (supp (p i)).card*((supp (p i)).card-1) ∧
    D.card ≤ 3*d+3*∑ i, (supp (p i)).card*((supp (p i)).card-1) ∧
    (∀ e ∈ D, e.1 ∈ U ∧ e.2 ∈ U ∧ adj e.1 e.2) ∧
    ∀ f : U → Fin 3, (∀ x y : U, (x.val,y.val) ∈ D → f x ≠ f y) →
    ∃! c : V d → Fin 3, (∀ x y, adj x y → c x ≠ c y) ∧ ∀ x : U, c x.val = f x := by
  classical
  let U := baseV d ∪ univ.biUnion (fun i => verts (p i))
  let D := baseD d ∪ univ.biUnion (fun i => edges (p i))
  have liftU i : baseV d ∪ verts (p i) ⊆ U := union_subset (subset_union_left ..)
    (fun x hx => mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,hx⟩))
  have ends (e) (he : e∈D) : e.1∈U ∧ e.2∈U ∧ adj e.1 e.2 := by
    rcases mem_union.mp he with h|h
    · obtain ⟨h₁,h₂,ha⟩ := baseValid h
      exact ⟨mem_union_left _ h₁,mem_union_left _ h₂,ha⟩
    · obtain ⟨i,_,he⟩ := mem_biUnion.mp h
      obtain ⟨h₁,h₂,ha⟩ := blockValid (p i) he
      exact ⟨liftU i h₁,liftU i h₂,ha⟩
  refine ⟨U,D,?_,fun x hx => mem_union_left _ ((baseChar x).mpr hx),?_,?_,?_,ends,?_⟩
  · intro i
    have eq : pre (p i) d = p i := by funext z; simp [pre,z.isLt]
    exact liftU i (by simpa only [eq] using (covered (p i) d).1)
  · intro x hx
    rcases mem_union.mp hx with h|h
    · exact Or.inl ((baseChar _).mp h)
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
      exact Or.inr ⟨i,supported hi⟩
  · have base := unionBound (univ : Finset (Fin d)) _ 2 (fun j _ => two (axis j 1) (axis j 2))
    simp only [card_univ,Fintype.card_fin] at base
    have bv : (baseV d).card ≤ 1+2*d := by
      exact (card_insert_le ..).trans (by omega)
    have blockSize := card_biUnion_le (s := univ) (t := fun i => verts (p i))
    have est := sum_le_sum (s := univ) (fun i _ => (sizes (p i)).1)
    exact (card_union_le ..).trans (Nat.add_le_add bv (blockSize.trans est))
  · have base := unionBound (univ : Finset (Fin d)) (fun j => tri (axis j)) 3 (fun j _ => triCard _)
    have bd : (baseD d).card ≤ 3*d := by simpa [baseD,Nat.mul_comm] using base
    have blockSize := card_biUnion_le (s := univ) (t := fun i => edges (p i))
    have est := sum_le_sum (s := univ) (fun i _ => (sizes (p i)).2)
    rw [← mul_sum] at est
    exact (card_union_le ..).trans (Nat.add_le_add bd (blockSize.trans est))
  · intro f hf
    let h (x : V d) := if hx : x∈U then f ⟨x,hx⟩ else 0
    have val (x : U) : h x.val = f x := by simp [h,x.property]
    have ok (e) (he : e∈D) : h e.1 ≠ h e.2 := by
      obtain ⟨h₁,h₂,_⟩ := ends e he
      simpa [h,h₁,h₂] using hf ⟨_,h₁⟩ ⟨_,h₂⟩ he
    obtain ⟨c,hc,bc⟩ := affine h (fun e he => ok e (mem_union_left _ he))
    have agree i := agrees (p i) c h hc bc (fun e he =>
      ok e (mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,he⟩)))
    refine ⟨c,⟨hc,?_⟩,?_⟩
    · intro x
      rw [← val x]
      rcases mem_union.mp x.property with hx|hx
      · exact (bc _ hx).symm
      · obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
        exact ((agree i).2 _ hi).symm
    · intro g hg
      funext z
      apply (agrees z c g hc _ (fun e he => hg.1 _ _ (blockValid z he).2.2)).1
      intro x hx
      have u : x∈U := mem_union_left _ hx
      exact (hg.2 ⟨x,u⟩).trans ((val ⟨x,u⟩).symm.trans (bc x hx))

end PEqualNP.Outside.L_lib_1702_aux

theorem PEqualNP.Outside.L_lib_1702 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (d k : Nat) (p : Fin k → Fin d → Fin 3),
  let V := Fin d → Fin 3
  let supp := fun (x : V) => Finset.univ.filter (fun j => x j ≠ 0)
  let adj := fun (x y : V) => (Finset.univ.filter (fun j => x j ≠ y j)).card = 1
  let q := ∑ i : Fin k, (supp (p i)).card * ((supp (p i)).card - 1)
  ∃ (U : Finset V) (D : Finset (V × V)),
    (∀ i, p i ∈ U) ∧ (∀ x : V, (supp x).card ≤ 1 → x ∈ U) ∧
    (∀ x ∈ U, (supp x).card ≤ 1 ∨ ∃ i, supp x ⊆ supp (p i)) ∧
    U.card ≤ 1+2*d+q ∧ D.card ≤ 3*d+3*q ∧
    (∀ e ∈ D, e.1 ∈ U ∧ e.2 ∈ U ∧ adj e.1 e.2) ∧
    ∀ f : U → Fin 3,
      (∀ x y : U, (x.val,y.val) ∈ D → f x ≠ f y) →
      ∃! c : V → Fin 3, (∀ x y, adj x y → c x ≠ c y) ∧ ∀ x : U, c x.val = f x := by
  dsimp only
  intro d k p
  have H := PEqualNP.Outside.L_lib_1702_aux.construct d k p
  dsimp only [PEqualNP.Outside.L_lib_1702_aux.supp,PEqualNP.Outside.L_lib_1702_aux.adj] at H
  convert! H using 1
  congr!
