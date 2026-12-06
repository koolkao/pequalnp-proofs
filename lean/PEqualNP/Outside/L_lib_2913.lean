import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2913_aux

abbrev E (m : Nat) := {ij : Fin m × Fin m // ij.1 < ij.2}

def ends {m} (e : E m) : Finset (Fin m) := {e.val.1,e.val.2}

theorem cardEnds {m} (e : E m) : (ends e).card = 2 :=
  Finset.card_pair (ne_of_lt e.property)

theorem leEnds {m} {e f : E m} (h : ends e ⊆ ends f) : e = f := by
  have h₁ := h (show e.val.1 ∈ ends e by simp [ends])
  have h₂ := h (show e.val.2 ∈ ends e by simp [ends])
  simp only [ends,Finset.mem_insert,Finset.mem_singleton] at h₁ h₂
  have := e.property
  have := f.property
  apply Subtype.ext
  apply Prod.ext <;> grind

theorem extend {m k} (I O : Finset (Fin m)) (dis : Disjoint I O)
    (hi : I.card ≤ k) (ho : k + O.card ≤ m) :
    ∃ S : Finset (Fin m), I ⊆ S ∧ S ⊆ Oᶜ ∧ S.card = k :=
  Finset.exists_subsuperset_card_eq (n := k)
    (fun _ hx => Finset.mem_compl.mpr (Finset.disjoint_left.mp dis hx)) hi
    (by rw [Finset.card_compl,Fintype.card_fin]; omega)

def left : Fin 8 → Fin 5 := ![0,0,0,0,1,2,3,4]
def right : Fin 8 → Fin 5 := ![1,2,3,4,2,3,4,1]

def allMasks {m} (k : Nat) (label : Fin 8 ↪ E m) :=
  ∀ S : Finset (Fin m), S.card = k → ∃ col : Fin 5 → Fin 3, ∀ i,
    col (left i) = col (right i) ↔ ends (label i) ⊆ S

theorem closure {m k} (hk : 4 ≤ k) (hm : k+3 ≤ m)
    (label : Fin 8 ↪ E m) (hall : allMasks k label) (a b c : Fin 8)
    (ht : ∀ f : Fin 5 → Fin 3, f (left a) = f (right a) → f (left b) = f (right b) →
      f (left c) = f (right c)) :
    ends (label c) ⊆ ends (label a) ∪ ends (label b) := by
  classical
  intro x hx
  by_contra hnot
  let I := ends (label a) ∪ ends (label b)
  have hdis : Disjoint I {x} := Finset.disjoint_singleton_right.mpr hnot
  obtain ⟨S,hi,ho,hs⟩ := extend (k := k) I {x} hdis
    ((Finset.card_union_le _ _).trans (by rw [cardEnds,cardEnds]; exact hk)) (by simp; omega)
  obtain ⟨f,hf⟩ := hall _ hs
  have ha := (hf a).2 (Finset.subset_union_left.trans hi)
  have hb := (hf b).2 (Finset.subset_union_right.trans hi)
  exact Finset.mem_compl.mp (ho ((hf c).1 (ht f ha hb) hx)) (Finset.mem_singleton_self x)

theorem overlap {m} {a b c : E m} (ne : a ≠ c) (h : ends a ⊆ ends b ∪ ends c) :
    ¬ Disjoint (ends a) (ends b) := by
  intro dis
  apply ne
  apply leEnds
  intro x hx
  exact (Finset.mem_union.mp (h hx)).resolve_left (Finset.disjoint_left.mp dis hx)

theorem grow {m} (U : Finset (Fin m)) {a b : E m} (ha : ends a ⊆ U)
    (hd : ¬ Disjoint (ends a) (ends b)) : (U ∪ ends b).card ≤ U.card+1 := by
  obtain ⟨x,hx,hy⟩ := Finset.not_disjoint_iff.mp hd
  have pos := Finset.card_pos.mpr (show (U ∩ ends b).Nonempty from ⟨x,Finset.mem_inter.mpr ⟨ha hx,hy⟩⟩)
  have := Finset.card_union_add_card_inter U (ends b)
  rw [cardEnds] at this
  omega

theorem impossible (c : Fin 5 → Fin 3) :
    ¬ (∀ i : Fin 8, c (left i) = c (right i) ↔ i = 4) := by
  intro h
  have ne (i : Fin 8) (hi : i ≠ 4) := (h i).not.mpr hi
  have he : c 1 = c 2 := (h 4).mpr rfl
  have h₀ : c 0 ≠ c 1 := ne 0 (by decide)
  have h₁ : c 0 ≠ c 3 := ne 2 (by decide)
  have h₂ : c 0 ≠ c 4 := ne 3 (by decide)
  have h₃ : c 2 ≠ c 3 := ne 5 (by decide)
  have h₄ : c 3 ≠ c 4 := ne 6 (by decide)
  have h₅ : c 4 ≠ c 1 := ne 7 (by decide)
  have small : ∀ a b d e : Fin 3, a ≠ b → a ≠ d → a ≠ e → b ≠ d → d ≠ e → e ≠ b → False := by
    intro a b d e
    fin_cases a <;> fin_cases b <;> fin_cases d <;> fin_cases e <;> decide
  exact small _ _ _ _ h₀ h₁ h₂ (he ▸ h₃) h₄ h₅

theorem obstruction {m k} (hk : 4 ≤ k) (hm : k+3 ≤ m)
    (label : Fin 8 ↪ E m) (hall : allMasks k label) : False := by
  classical
  let e (i : Fin 8) := ends (label i)
  have cl := closure hk hm label hall
  have h01 : ¬ Disjoint (e 0) (e 1) := overlap
    (show label 0 ≠ label 4 from label.injective.ne (by decide))
    (cl 1 4 0 (fun _ h₁ h₂ => h₁.trans h₂.symm))
  have h12 : ¬ Disjoint (e 1) (e 2) := overlap
    (show label 1 ≠ label 5 from label.injective.ne (by decide))
    (cl 2 5 1 (fun _ h₁ h₂ => h₁.trans h₂.symm))
  have h23 : ¬ Disjoint (e 2) (e 3) := overlap
    (show label 2 ≠ label 6 from label.injective.ne (by decide))
    (cl 3 6 2 (fun _ h₁ h₂ => h₁.trans h₂.symm))
  let U := ((e 0 ∪ e 1) ∪ e 2) ∪ e 3
  have hU : U.card ≤ 5 := by
    have g₁ := grow (e 0) Finset.Subset.rfl h01
    have g₂ := grow (e 0 ∪ e 1) Finset.subset_union_right h12
    have g₃ := grow ((e 0 ∪ e 1) ∪ e 2) Finset.subset_union_right h23
    have hh : (e 0).card = 2 := cardEnds _
    change (((e 0 ∪ e 1) ∪ e 2) ∪ e 3).card ≤ 5
    change (e 0 ∪ e 1).card ≤ (e 0).card+1 at g₁
    change ((e 0 ∪ e 1) ∪ e 2).card ≤ (e 0 ∪ e 1).card+1 at g₂
    change (((e 0 ∪ e 1) ∪ e 2) ∪ e 3).card ≤ ((e 0 ∪ e 1) ∪ e 2).card+1 at g₃
    omega
  have s₀ : e 0 ⊆ U := (Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left
  have s₁ : e 1 ⊆ U := (Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left
  have s₂ : e 2 ⊆ U := Finset.subset_union_right.trans Finset.subset_union_left
  have s₃ : e 3 ⊆ U := Finset.subset_union_right
  have sub (i : Fin 8) : e i ⊆ U := by
    fin_cases i
    · exact s₀
    · exact s₁
    · exact s₂
    · exact s₃
    · exact (cl 0 1 4 (fun _ a b => a.symm.trans b)).trans (Finset.union_subset s₀ s₁)
    · exact (cl 1 2 5 (fun _ a b => a.symm.trans b)).trans (Finset.union_subset s₁ s₂)
    · exact (cl 2 3 6 (fun _ a b => a.symm.trans b)).trans (Finset.union_subset s₂ s₃)
    · exact (cl 3 0 7 (fun _ a b => a.symm.trans b)).trans (Finset.union_subset s₃ s₀)
  let O := U \ e 4
  have ho : O.card ≤ 3 := by
    have hh := Finset.card_sdiff_add_card_eq_card (sub 4)
    have h₄ : (e 4).card = 2 := cardEnds _
    dsimp only [O]
    omega
  obtain ⟨S,hin,hout,hs⟩ := extend (k := k) (e 4) O
    (Finset.disjoint_left.mpr (fun _ hx hy => (Finset.mem_sdiff.mp hy).2 hx))
    (by change (ends _).card ≤ k; rw [cardEnds]; omega) (by omega)
  obtain ⟨c,hc⟩ := hall _ hs
  apply impossible c
  intro i
  rw [hc i]
  constructor
  · intro hi
    apply label.injective
    apply leEnds
    intro x hx
    by_contra hnot
    exact Finset.mem_compl.mp (hout (hi hx)) (Finset.mem_sdiff.mpr ⟨sub i hx,hnot⟩)
  · rintro rfl
    exact hin

def pair {m} (x y : Fin m) (h : x ≠ y) : E m :=
  if hlt : x < y then ⟨(x,y),hlt⟩ else ⟨(y,x),lt_of_le_of_ne (le_of_not_gt hlt) h.symm⟩

theorem pairEnds {m} {x y : Fin m} (h : x ≠ y) : ends (pair x y h) = {x,y} := by
  unfold pair
  split
  · rfl
  · exact Finset.pair_comm _ _

def realizes {m k v} (site : E m → Finset (E v)) (ok : (Fin v → Fin 3) → Prop) :=
  ∀ X : Finset (E m),
    (∃ col : Fin v → Fin 3, ok col ∧ ∀ i : E m, i ∉ X →
      ∀ p ∈ site i, col p.val.1 ≠ col p.val.2) ↔
    ∃ S : Finset (Fin m), S.card = k ∧
      ∀ i : E m, i.val.1 ∈ S → i.val.2 ∈ S → i ∈ X

theorem masks {m k v} {site : E m → Finset (E v)} {ok}
    (hr : realizes (k := k) site ok) (hk : 2 ≤ k)
    (S : Finset (Fin m)) (hs : S.card = k) :
    ∃ c : Fin v → Fin 3, ∀ i, ends i ⊆ S ↔ ∃ p ∈ site i, c p.val.1 = c p.val.2 := by
  classical
  let X := Finset.univ.filter (fun i : E m => ends i ⊆ S)
  have mem (i : E m) : i ∈ X ↔ ends i ⊆ S := by simp [X]
  have both {n} (i : E n) {T : Finset (Fin n)} :
      ends i ⊆ T ↔ i.val.1 ∈ T ∧ i.val.2 ∈ T := by
    simp [ends,Finset.insert_subset_iff]
  obtain ⟨c,hc,hX⟩ := (hr X).2 ⟨S,hs,fun i a b => (mem i).2 ((both i).2 ⟨a,b⟩)⟩
  refine ⟨c,fun i => ⟨?_,?_⟩⟩
  · intro hi
    by_contra! bad
    obtain ⟨T,ht,hT⟩ := (hr (X.erase i)).1 ⟨c,hc,by
      intro j hj
      by_cases eq : j = i
      · exact eq ▸ bad
      · exact hX _ (fun hm => hj (Finset.mem_erase.mpr ⟨eq,hm⟩))⟩
    have sub : T ⊆ S := by
      intro x hx
      obtain ⟨y,hy,hne⟩ := Finset.exists_mem_ne (by omega : 1 < T.card) x
      let f := pair x y hne.symm
      have ef : ends f = {x,y} := pairEnds _
      have hh := (both f).1 (show ends f ⊆ T by rw [ef,Finset.insert_subset_iff]; simp [hx,hy])
      have le := (mem f).1 (Finset.mem_erase.mp (hT f hh.1 hh.2)).2
      exact le (by simp [ef])
    have eq : T = S := Finset.eq_of_subset_of_card_le sub (by omega)
    subst T
    exact (Finset.mem_erase.mp (hT i ((both i).1 hi).1 ((both i).1 hi).2)).1 rfl
  · rintro ⟨p,hp,he⟩
    by_contra hn
    exact hX _ (fun hh => hn ((mem i).1 hh)) p hp he

theorem localBound {α : Type} [DecidableEq α] (H : Finset α) (N : α → Finset α) (s : Nat)
    (hs : H.card ≤ s*s) (sub : ∀ x ∈ H, N x ⊆ H)
    (hd : (H : Set α).PairwiseDisjoint (fun x => (N x).offDiag)) :
    ∑ x ∈ H, (N x).card ≤ H.card*(s+1) := by
  classical
  let d (x : α) := (N x).card
  have unionSub : H.biUnion (fun x => (N x).offDiag) ⊆ H ×ˢ H := by
    intro p hp
    obtain ⟨x,hx,hp⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨a,b,_⟩ := Finset.mem_offDiag.mp hp
    exact Finset.mem_product.mpr ⟨sub x hx a,sub x hx b⟩
  have hh := Finset.card_le_card unionSub
  rw [Finset.card_biUnion hd,Finset.card_product] at hh
  have pt (x : α) : 2*(s+1)*d x ≤ (N x).offDiag.card + d x + (s+1)^2 := by
    rw [Finset.offDiag_card]
    change 2*(s+1)*d x ≤ d x*d x-d x+d x+(s+1)^2
    have hle : d x ≤ d x*d x := Nat.le_mul_self _
    rw [Nat.sub_add_cancel hle]
    exact_mod_cast (show 2*((s:ℤ)+1)*(d x:ℤ) ≤ (d x:ℤ)*(d x:ℤ)+((s:ℤ)+1)^2 by
      nlinarith [sq_nonneg ((d x:ℤ)-((s:ℤ)+1))])
  have total := Finset.sum_le_sum (s := H) (fun x _ => pt x)
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul] at total
  change ∑ x ∈ H, d x ≤ H.card*(s+1)
  by_contra! bad
  have hstep := Nat.mul_le_mul_left (2*s+1) (show H.card*(s+1)+1 ≤ ∑ x ∈ H, d x by omega)
  have hsq := Nat.mul_le_mul_left H.card hs
  nlinarith only [total,hh,hstep,hsq,Nat.zero_le (H.card*s),Nat.zero_le s]

theorem extremal {α : Type} [DecidableEq α] (U : Finset α) (N : α → Finset α) (s : Nat)
    (sub : ∀ x, N x ⊆ U)
    (loc : ∀ x ∈ U, ∑ y ∈ N x, (N y ∩ N x).card ≤ (N x).card*(s+1)) :
    2*(∑ x ∈ U, (N x).card) ≤ U.card*(U.card+s+1) := by
  classical
  rcases U.eq_empty_or_nonempty with he | hu
  · simp [he]
  obtain ⟨x,hx,hm⟩ := Finset.exists_max_image U (fun x => (N x).card) hu
  let d := (N x).card
  let t := U.card
  by_cases low : 2*d ≤ t+s+1
  · have h := Finset.sum_le_sum (s := U) (fun y hy => hm y hy)
    simp only [Finset.sum_const,Nat.nsmul_eq_mul] at h
    have := Nat.mul_le_mul_left t low
    dsimp only [d,t] at *
    nlinarith
  let B := U \ N x
  have hb : B.card+d=t := Finset.card_sdiff_add_card_eq_card (sub x)
  have splitSum := Finset.sum_sdiff (f := fun y => (N y).card) (sub x)
  have hB : ∑ y ∈ B, (N y).card ≤ B.card*d := by
    simpa [d] using Finset.sum_le_sum (s := B) (fun y hy => hm y (Finset.mem_sdiff.mp hy).1)
  have hym (y : α) : (N y).card ≤ (N y ∩ N x).card + B.card := by
    apply (Finset.card_le_card (show N y ⊆ (N y ∩ N x) ∪ B by
      intro z hz
      by_cases hz' : z ∈ N x
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hz,hz'⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨sub y hz,hz'⟩))).trans
    exact Finset.card_union_le _ _
  have hN := Finset.sum_le_sum (s := N x) (fun y _ => hym y)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul] at hN
  have hloc := loc x hx
  change (∑ y ∈ B, (N y).card) + _ = _ at splitSum
  change 2*(∑ y ∈ U, (N y).card) ≤ t*(t+s+1)
  change (∑ y ∈ N x, (N y).card) ≤ _ + d*B.card at hN
  change (∑ y ∈ N x, (N y ∩ N x).card) ≤ d*(s+1) at hloc
  have prod : 0 ≤ ((2:ℤ)*d-t)*((2:ℤ)*d-t-s-1) := mul_nonneg (by omega) (by omega)
  zify at hb hB splitSum hN hloc ⊢
  nlinarith [show (B.card:ℤ)*d = (t-d:ℤ)*d by rw [← hb]; ring]

def joins {v} (p : E v) (x y : Fin v) :=
  (p.val.1 = x ∧ p.val.2 = y) ∨ (p.val.1 = y ∧ p.val.2 = x)

theorem wheelFree {m k v} {site : E m → Finset (E v)} {ok} (hk : 4 ≤ k) (hm : k+3 ≤ m)
    (hr : realizes (k := k) site ok) (w : Fin 5 → Fin v) (hw : Function.Injective w)
    (edge : ∀ i, ∃ j p, site j = {p} ∧ joins p (w (left i)) (w (right i))) : False := by
  classical
  choose l p hsite hj using edge
  have shape : ∀ i j : Fin 8, ((left i = left j ∧ right i = right j) ∨
      (left i = right j ∧ right i = left j)) → i = j := by decide
  have inj : Function.Injective l := by
    intro i j eq
    have hp : p i = p j := Finset.singleton_injective ((hsite i).symm.trans (eq ▸ hsite j))
    apply shape
    rcases hj i with ⟨a,b⟩ | ⟨a,b⟩ <;> rcases hj j with ⟨c,d⟩ | ⟨c,d⟩ <;>
      exact Or.inl ⟨hw (by grind),hw (by grind)⟩
  apply obstruction hk hm ⟨l,inj⟩
  intro S hs
  obtain ⟨c,hc⟩ := masks hr (by omega) S hs
  refine ⟨fun a => c (w a),fun i => ?_⟩
  change _ ↔ ends (l i) ⊆ S
  rw [hc,hsite]
  simp only [Finset.mem_singleton,exists_eq_left]
  rcases hj i with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a,b]
  exact eq_comm

theorem countSingles {m k v} {site : E m → Finset (E v)} {ok} (hk : 4 ≤ k) (hm : k+3 ≤ m)
    (hr : realizes (k := k) site ok) (hdis : ∀ i j, i ≠ j → Disjoint (site i) (site j))
    (U : Finset (Fin v)) (s : Nat) (hs : U.card ≤ s*s)
    (F : Finset (E m)) (hF : ∀ i ∈ F, ∃ p : E v, site i = {p} ∧ ends p ⊆ U) :
    4*F.card ≤ U.card*(U.card+s+1) := by
  classical
  choose p hp hU using fun i : F => hF i i.property
  let adj (x y : Fin v) := ∃ i : F, joins (p i) x y
  have sym {x y} (h : adj x y) : adj y x := by
    obtain ⟨i,hi⟩ := h
    exact ⟨i,hi.symm⟩
  have diff {x y} (h : adj x y) : x ≠ y := by
    obtain ⟨i,hi⟩ := h
    have hh := ne_of_lt (p i).property
    rcases hi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> grind
  let N (x : Fin v) := U.filter (adj x)
  have nsub x : N x ⊆ U := Finset.filter_subset _ _
  have na {x y} (hh : y ∈ N x) : adj x y := (Finset.mem_filter.mp hh).2
  have loc (x : Fin v) : ∑ y ∈ N x, (N y ∩ N x).card ≤ (N x).card*(s+1) := by
    apply localBound _ _ _ ((Finset.card_le_card (nsub x)).trans hs) (fun _ _ => Finset.inter_subset_right)
    intro y hy z hz hyz
    apply Finset.disjoint_left.mpr
    rintro ⟨a,b⟩ ha hb
    obtain ⟨hya,hyb,hab⟩ := Finset.mem_offDiag.mp ha
    obtain ⟨hza,hzb,_⟩ := Finset.mem_offDiag.mp hb
    obtain ⟨ya,xa⟩ := Finset.mem_inter.mp hya
    obtain ⟨yb,xb⟩ := Finset.mem_inter.mp hyb
    have za := (Finset.mem_inter.mp hza).1
    have zb := (Finset.mem_inter.mp hzb).1
    let w : Fin 5 → Fin v := ![x,y,a,z,b]
    have ww : Function.Injective w := by
      have hxy := diff (na hy)
      have hxz := diff (na hz)
      have hxa := diff (na xa)
      have hxb := diff (na xb)
      have hya := diff (na ya)
      have hyb := diff (na yb)
      have hza := diff (na za)
      have hzb := diff (na zb)
      change y ≠ z at hyz
      change a ≠ b at hab
      intro i j eq
      fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; first | exact hxy eq | exact hxz eq | exact hxa eq | exact hxb eq | exact hya eq | exact hyb eq | exact hza eq | exact hzb eq | exact hyz eq | exact hab eq | exact hxy eq.symm | exact hxz eq.symm | exact hxa eq.symm | exact hxb eq.symm | exact hya eq.symm | exact hyb eq.symm | exact hza eq.symm | exact hzb eq.symm | exact hyz eq.symm | exact hab eq.symm)
    apply wheelFree hk hm hr w ww
    intro i
    have h : adj (w (left i)) (w (right i)) := by
      fin_cases i
      · exact na hy
      · exact na xa
      · exact na hz
      · exact na xb
      · exact na ya
      · exact sym (na za)
      · exact na zb
      · exact sym (na yb)
    obtain ⟨j,hj⟩ := h
    exact ⟨j,p j,hp j,hj⟩
  have inj : Function.Injective p := by
    intro i j he
    apply Subtype.ext
    by_contra hn
    apply Finset.disjoint_left.mp (hdis i j hn) (show p i ∈ site i by simp [hp i])
    rw [he,hp j]
    exact Finset.mem_singleton_self _
  let orient (a : F × Bool) := if a.2 then (p a.1).val else ((p a.1).val.2,(p a.1).val.1)
  have oi : Function.Injective orient := by
    rintro ⟨i,u⟩ ⟨j,v'⟩ he
    have h₁ := (p i).property
    have h₂ := (p j).property
    cases u <;> cases v' <;> simp [orient,Prod.ext_iff] at he ⊢ <;>
      first | exact inj (Subtype.ext (Prod.ext he.1 he.2)) | exact inj (Subtype.ext (Prod.ext he.2 he.1)) | grind
  have mem (a : F × Bool) : (orient a).1 ∈ U ∧ (orient a).2 ∈ N (orient a).1 := by
    obtain ⟨i,t⟩ := a
    have h₁ := hU i (show (p i).val.1 ∈ ends (p i) by simp [ends])
    have h₂ := hU i (show (p i).val.2 ∈ ends (p i) by simp [ends])
    cases t
    · exact ⟨h₂,Finset.mem_filter.mpr ⟨h₁,i,Or.inr ⟨rfl,rfl⟩⟩⟩
    · exact ⟨h₁,Finset.mem_filter.mpr ⟨h₂,i,Or.inl ⟨rfl,rfl⟩⟩⟩
  let src (a : F × Bool) := (orient a).1
  have fiber (x : Fin v) : (Finset.univ.filter (fun a => src a = x)).card ≤ (N x).card := by
    apply Finset.card_le_card_of_injOn (fun a => (orient a).2)
    · intro a ha
      exact (Finset.mem_filter.mp ha).2 ▸ (mem a).2
    · intro a ha b hb eq
      apply oi
      exact Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) eq
  have bound := Finset.sum_le_sum (s := U) (fun x _ => fiber x)
  rw [Finset.sum_card_fiberwise_eq_card_filter] at bound
  simp only [show ∀ a, src a ∈ U from fun a => (mem a).1,Finset.filter_true,Finset.card_univ,
    Fintype.card_prod,Fintype.card_coe,Fintype.card_bool] at bound
  have := extremal U N s nsub (fun x _ => loc x)
  omega

theorem edgeCard (m : Nat) : Fintype.card (E m) = m.choose 2 := by
  classical
  have eq : (Finset.univ : Finset (E m)).card =
      ((Finset.univ : Finset (Fin m)).powersetCard 2).card := by
    apply Finset.card_nbij ends
    · intro e _
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,cardEnds e⟩
    · intro e _ f _ eq
      exact leEnds (eq ▸ Finset.Subset.rfl)
    · intro S hs
      obtain ⟨a,b,hne,he⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
      exact ⟨pair a b hne,Finset.mem_univ _,(pairEnds hne).trans he.symm⟩
  simpa using eq

end PEqualNP.Outside.L_lib_2913_aux

theorem PEqualNP.Outside.L_lib_2913 :
∀ m k v : ℕ, 4 ≤ k → k+3 ≤ m →
  let K := {ij : Fin m × Fin m // ij.1 < ij.2}
  let P := {ab : Fin v × Fin v // ab.1 < ab.2}
  ∀ (site : K → Finset P) (ok : (Fin v → Fin 3) → Prop),
    (∀ i j : K, i ≠ j → Disjoint (site i) (site j)) →
    (∀ X : Finset K,
      (∃ col : Fin v → Fin 3, ok col ∧ ∀ i : K, i ∉ X →
        ∀ p ∈ site i, col p.val.1 ≠ col p.val.2) ↔
      ∃ S : Finset (Fin m), S.card = k ∧
        ∀ i : K, i.val.1 ∈ S → i.val.2 ∈ S → i ∈ X) →
    (∀ (U : Finset (Fin v)) (s : ℕ), U.card ≤ s*s →
      let single := (Finset.univ : Finset K).filter (fun i =>
        (site i).card = 1 ∧ ∀ p ∈ site i, p.val.1 ∈ U ∧ p.val.2 ∈ U)
      4*single.card ≤ U.card*(U.card+s+1)) ∧
    ∀ s : ℕ, v ≤ s*s →
      8*m.choose 2 ≤ 4*(Finset.univ.sum (fun i : K => (site i).card)) + v*(v+s+1) := by
  classical
  intro m k v hk hm
  dsimp only
  intro site ok hdis hr
  have localB (U : Finset (Fin v)) (s : Nat) (hs : U.card ≤ s*s) :=
    L_lib_2913_aux.countSingles hk hm (site := site) (ok := ok) hr hdis U s hs
  constructor
  · intro U s hs
    apply localB U s hs
    intro i hi
    obtain ⟨hc,mem⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨p,hp⟩ := Finset.card_eq_one.mp hc
    obtain ⟨ha,hb⟩ := mem p (by simp [hp])
    refine ⟨p,hp,?_⟩
    simp [L_lib_2913_aux.ends,Finset.insert_subset_iff,ha,hb]
  · intro s hs
    let F := Finset.univ.filter (fun i => (site i).card = 1)
    have hf : 4*F.card ≤ v*(v+s+1) := by
      simpa only [Finset.card_univ,Fintype.card_fin] using
        localB Finset.univ s (by simpa using hs) F (by
          intro i hi
          obtain ⟨p,hp⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hi).2
          exact ⟨p,hp,Finset.subset_univ _⟩)
    have pos (i : L_lib_2913_aux.E m) : 0 < (site i).card := by
      obtain ⟨S,hi,_,hS⟩ := L_lib_2913_aux.extend (k := k) (L_lib_2913_aux.ends i) ∅
        (by simp) (by rw [L_lib_2913_aux.cardEnds]; omega) (by simp; omega)
      obtain ⟨c,hc⟩ := L_lib_2913_aux.masks (site := site) (ok := ok) hr (by omega) S hS
      obtain ⟨p,hp,_⟩ := (hc i).mp hi
      exact Finset.card_pos.mpr ⟨p,hp⟩
    have point (i : L_lib_2913_aux.E m) :
        2 ≤ (site i).card + (if (site i).card = 1 then 1 else 0) := by
      have := pos i
      split <;> omega
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => point i)
    simp only [Finset.sum_const,Finset.card_univ,Finset.sum_add_distrib,
      ← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one,L_lib_2913_aux.edgeCard] at hh
    change _ ≤ _ + F.card at hh
    let total := ∑ i : L_lib_2913_aux.E m, (site i).card
    change m.choose 2 * 2 ≤ total + F.card at hh
    change 8*m.choose 2 ≤ 4*total+v*(v+s+1)
    omega
