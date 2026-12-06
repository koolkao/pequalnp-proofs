import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2980_aux

abbrev V (m : Nat) := Fin m
abbrev K (m : Nat) := {ij : V m × V m // ij.1 < ij.2}
abbrev C := Fin 3

def ends {m : Nat} (p : K m) : Finset (V m) := {p.val.1,p.val.2}

def fits {m : Nat} (ban : V m → C) (p : K m) :=
  ∃ col : V m → C, (∀ z, col z ≠ ban z) ∧ ∀ e : K m,
    (col e.val.1 = col e.val.2 ↔ Disjoint (ends e) (ends p))

theorem dj {m : Nat} (e p : K m) : Disjoint (ends e) (ends p) ↔
    e.val.1 ∉ ends p ∧ e.val.2 ∉ ends p := by
  simp only [ends,Finset.disjoint_insert_left,Finset.disjoint_singleton_left]

theorem other {m : Nat} (hm : 6 ≤ m) (p : K m) : ∃ v, v ∉ ends p := by
  have hc : (ends p).card ≤ 2 := Finset.card_le_two
  obtain ⟨v,_,hv⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := ends p)
    (t := Finset.univ) (by rw [Finset.card_fin]; omega)
  exact ⟨v,hv⟩

theorem background {m : Nat} (hm : 6 ≤ m) {ban : V m → C} {p : K m} (h : fits ban p) :
    ∃ a b c : C, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      a ≠ ban p.val.1 ∧ b ≠ ban p.val.2 ∧ ∀ v, ban v = c → v ∈ ends p := by
  obtain ⟨col,avoid,hh⟩ := h
  have pair (u v : V m) (hn : u ≠ v) :
      col u = col v ↔ u ∉ ends p ∧ v ∉ ends p := by
    rcases lt_or_gt_of_ne hn with hl | hl
    · exact (hh ⟨(u,v),hl⟩).trans (dj _ p)
    · exact eq_comm.trans (((hh ⟨(v,u),hl⟩).trans (dj _ p)).trans and_comm)
  obtain ⟨w,hw⟩ := other hm p
  have endpoint (v : V m) (hv : v ∈ ends p) : col v ≠ col w := by
    intro eq
    have hn : v ≠ w := by rintro rfl; exact hw hv
    exact ((pair v w hn).mp eq).1 hv
  have h1 : p.val.1 ∈ ends p := by simp [ends]
  have h2 : p.val.2 ∈ ends p := by simp [ends]
  refine ⟨col p.val.1,col p.val.2,col w, fun eq => ((pair _ _ p.property.ne).mp eq).1 h1,
    endpoint _ h1,endpoint _ h2,avoid _,avoid _,?_⟩
  intro v he
  by_contra hn
  have eq : col v = col w := by
    by_cases h : v = w
    · rw [h]
    · exact (pair _ _ h).mpr ⟨hn,hw⟩
  exact avoid v (eq.trans he.symm)

theorem realize {m : Nat} {ban : V m → C} {p : K m} {a b c : C}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ≠ ban p.val.1) (hb : b ≠ ban p.val.2) (h : ∀ v, ban v = c → v ∈ ends p) :
    fits ban p := by
  let f := fun v : V m => if v = p.val.1 then a else if v = p.val.2 then b else c
  refine ⟨f,?_,?_⟩
  · intro v
    by_cases hx : v = p.val.1
    · simpa [f,hx] using ha
    by_cases hy : v = p.val.2
    · simpa [f,hx,hy,p.property.ne.symm] using hb
    · simp only [f,ite_eq_right hx,ite_eq_right hy]
      intro eq
      have := h v eq.symm
      simp [ends,hx,hy] at this
  · intro e
    rw [dj]
    have ne := e.property.ne
    simp only [f,ends,Finset.mem_insert,Finset.mem_singleton]
    split_ifs <;> grind

def fiber {m : Nat} (ban : V m → C) (i : C) := Finset.univ.filter (fun v => ban v = i)

theorem fibre_in {m : Nat} {ban : V m → C} {p : K m} {c : C}
    (h : ∀ v, ban v = c → v ∈ ends p) : fiber ban c ⊆ ends p :=
  fun v hv => h v (Finset.mem_filter.mp hv).2

theorem mono_small {m : Nat} (hm : 6 ≤ m) {ban : V m → C} {p : K m}
    (hp : fits ban p) (eq : ban p.val.1 = ban p.val.2) :
    fiber ban (ban p.val.1) ⊆ ends p := by
  obtain ⟨a,b,c,hab,hac,hbc,ha,hb,h⟩ := background hm hp
  rw [← eq] at hb
  have tri : ∀ a b c d : C, a ≠ b → a ≠ c → b ≠ c → a ≠ d → b ≠ d → c = d := by decide
  rw [← tri a b c _ hab hac hbc ha hb]
  exact fibre_in h

theorem singleton_fits {m : Nat} {ban : V m → C} {p : K m} {c : C}
    (hc : ∀ v, ban v = c → v ∈ ends p) (hit : ban p.val.1 = c ∨ ban p.val.2 = c) :
    fits ban p := by
  have ex : ∀ x y c : C, (x = c ∨ y = c) →
      ∃ a b : C, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ≠ x ∧ b ≠ y := by decide
  obtain ⟨a,b,hab,hac,hbc,ha,hb⟩ := ex _ _ _ hit
  exact realize hab hac hbc ha hb hc

theorem bip_fits {m : Nat} (bit : V m → Bool) (p : K m) (he : bit p.val.1 ≠ bit p.val.2) :
    fits (fun v => if bit v then 0 else 1) p := by
  let ban := fun v : V m => (if bit v then 0 else 1 : C)
  have hn (v : V m) : ban v ≠ 2 := by dsimp [ban]; split <;> decide
  have hd : ban p.val.1 ≠ ban p.val.2 := by
    dsimp [ban]
    cases hx : bit p.val.1 <;> cases hy : bit p.val.2 <;> simp_all
  exact realize hd.symm (hn _) (hn _) hd.symm hd (fun v hv => False.elim (hn v hv))

theorem cover_ban {m : Nat} (D : Finset (V m)) (hD : D.card ≤ 2) :
    ∃ ban : V m → C, ∀ p : K m, ¬ Disjoint D (ends p) → fits ban p := by
  classical
  let e := (Fintype.equivFin D)
  let b := fun (v : V m) => if hv : v ∈ D then
    (⟨(e ⟨v,hv⟩).val,by have := (e ⟨v,hv⟩).isLt; simp at this; omega⟩ : C) else 2
  refine ⟨b,fun p hd => ?_⟩
  obtain ⟨w,hw,he⟩ := Finset.not_disjoint_iff.mp hd
  have small {v : V m} (hv : v ∈ D) : (e ⟨v,hv⟩).val < 2 := by
    have := (e ⟨v,hv⟩).isLt
    simp at this
    omega
  have uniq (v : V m) (hh : b v = b w) : v = w := by
    by_cases hv : v ∈ D
    · apply_fun Fin.val at hh
      simp [b,hv,hw] at hh
      exact congrArg Subtype.val (e.injective (Fin.ext hh))
    · have hh' := congrArg Fin.val hh
      simp [b,hv,hw] at hh'
      have := small hw
      omega
  apply singleton_fits (c := b w) (fun v eq => uniq v eq ▸ he)
  simp only [ends,Finset.mem_insert,Finset.mem_singleton] at he
  exact he.elim (fun h => Or.inl (congrArg b h.symm)) (fun h => Or.inr (congrArg b h.symm))

def dichotomy {m : Nat} (F : Finset (K m)) :=
  (∃ bit : V m → Bool, ∀ p ∈ F, bit p.val.1 ≠ bit p.val.2) ∨
  (∃ D : Finset (V m), D.card ≤ 2 ∧ ∀ p ∈ F, ¬ Disjoint D (ends p))

theorem two_bans {m : Nat} (hm : 6 ≤ m) {ban : V m → C} {F : Finset (K m)}
    (hF : ∀ p ∈ F, fits ban p) (l s : C) (hl : 2 < (fiber ban l).card)
    (hall : ∀ v, ban v = l ∨ ban v = s) : dichotomy F := by
  classical
  have mono (p : K m) (hp : p ∈ F) (eq : ban p.val.1 = ban p.val.2) :
      (fiber ban (ban p.val.1)).card ≤ 2 :=
    (Finset.card_le_card (mono_small hm (hF _ hp) eq)).trans Finset.card_le_two
  by_cases hs : (fiber ban s).card ≤ 2
  · right
    refine ⟨fiber ban s,hs,fun p hp hd => ?_⟩
    have away (v : V m) (hv : v ∈ ends p) : ban v = l := by
      rcases hall v with h | h
      · exact h
      · exact False.elim (Finset.disjoint_left.mp hd (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩) hv)
    have h1 := away p.val.1 (by simp [ends])
    have h2 := away p.val.2 (by simp [ends])
    have h := mono _ hp (h1.trans h2.symm)
    rw [h1] at h
    omega
  · left
    refine ⟨fun v => decide (ban v = l),fun p hp eq => ?_⟩
    have he1 := hall p.val.1
    have he2 := hall p.val.2
    have he : ban p.val.1 = ban p.val.2 := by grind
    have hb := mono _ hp he
    rcases he1 with he1 | he1 <;> rw [he1] at hb <;> omega

theorem classify {m : Nat} (hm : 6 ≤ m) {ban : V m → C} {F : Finset (K m)}
    (hF : ∀ p ∈ F, fits ban p) : dichotomy F := by
  classical
  by_cases large : ∃ l, 2 < (fiber ban l).card
  · obtain ⟨l,hl⟩ := large
    obtain ⟨x,y,allc⟩ := (show ∀ l : C, ∃ x y : C, ∀ c : C, c = l ∨ c = x ∨ c = y by decide) l
    by_cases ex : ∃ v, ban v = x
    · by_cases ey : ∃ v, ban v = y
      · obtain ⟨u,hu⟩ := ex
        obtain ⟨v,hv⟩ := ey
        right
        refine ⟨{u,v},Finset.card_le_two,fun p hp => ?_⟩
        obtain ⟨_,_,c,_,_,_,_,_,h⟩ := background hm (hF _ hp)
        rcases allc c with rfl | rfl | rfl
        · have hc : (fiber ban c).card ≤ 2 := (Finset.card_le_card (fibre_in h)).trans Finset.card_le_two
          omega
        · exact Finset.not_disjoint_iff.mpr ⟨u,by simp,h u hu⟩
        · exact Finset.not_disjoint_iff.mpr ⟨v,by simp,h v hv⟩
      · apply two_bans hm hF l x hl
        intro v
        rcases allc (ban v) with h | h | h <;> tauto
    · apply two_bans hm hF l y hl
      intro v
      rcases allc (ban v) with h | h | h <;> tauto
  · push Not at large
    have total : m = (fiber ban 0).card + (fiber ban 1).card + (fiber ban 2).card := by
      have h := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
        (f := ban) (fun _ _ => Finset.mem_univ _)
      simpa [Fin.sum_univ_three,fiber] using h
    have all2 (c : C) : (fiber ban c).card = 2 := by
      have := large 0
      have := large 1
      have := large 2
      fin_cases c
      · change (fiber ban 0).card = 2
        omega
      · change (fiber ban 1).card = 2
        omega
      · change (fiber ban 2).card = 2
        omega
    left
    refine ⟨fun v => decide (∃ u, u < v ∧ ban u = ban v), fun p hp => ?_⟩
    obtain ⟨_,_,c,_,_,_,_,_,h⟩ := background hm (hF _ hp)
    have eq := Finset.eq_of_subset_of_card_le (fibre_in h) ((Finset.card_le_two (a := p.val.1) (b := p.val.2)).trans (all2 c).ge)
    have h1 : ban p.val.1 = c := (Finset.mem_filter.mp (show p.val.1 ∈ fiber ban c by rw [eq]; simp [ends])).2
    have h2 : ban p.val.2 = c := (Finset.mem_filter.mp (show p.val.2 ∈ fiber ban c by rw [eq]; simp [ends])).2
    have no : ¬ ∃ u, u < p.val.1 ∧ ban u = ban p.val.1 := by
      rintro ⟨u,hu,he⟩
      have hh := h u (he.trans h1)
      simp only [ends,Finset.mem_insert,Finset.mem_singleton] at hh
      rcases hh with hx | hx <;> rw [hx] at hu
      · exact lt_irrefl _ hu
      · exact p.property.not_gt hu
    have yes : ∃ u, u < p.val.2 ∧ ban u = ban p.val.2 := ⟨_,p.property,h1.trans h2.symm⟩
    simp [no,yes]

def menuWorks {m : Nat} (t : Nat) (F : Finset (K m)) :=
  ∃ ban : Fin t → V m → C, ∀ p ∈ F, ∃ j, fits (ban j) p

def criterion {m : Nat} (t : Nat) (F : Finset (K m)) :=
  ∃ s ≤ t, ∃ D : Finset (V m), D.card ≤ 2*s ∧
    ∃ code : V m → Fin (2^(t-s)), ∀ p ∈ F, Disjoint D (ends p) → code p.val.1 ≠ code p.val.2

theorem blocks {α : Type} [DecidableEq α] (s : Nat) (D : Finset α) (hd : D.card ≤ 2*s) :
    ∃ B : Fin s → Finset α, (∀ i, (B i).card ≤ 2) ∧ ∀ v ∈ D, ∃ i, v ∈ B i := by
  induction s generalizing D with
  | zero =>
    have he : D = ∅ := Finset.card_eq_zero.mp (by omega)
    exact ⟨Fin.elim0,fun i => i.elim0,by simp [he]⟩
  | succ s ih =>
    obtain ⟨E,hE,he⟩ := Finset.exists_subset_card_eq (s := D) (n := min 2 D.card) (min_le_right _ _)
    obtain ⟨B,hB,hb⟩ := ih (D \ E) (by rw [Finset.card_sdiff_of_subset hE,he]; omega)
    refine ⟨Fin.cons E B,Fin.cases (by simp [he]) (by simpa using hB),?_⟩
    intro v hv
    by_cases h : v ∈ E
    · exact ⟨0,by simpa using h⟩
    · obtain ⟨i,hi⟩ := hb v (Finset.mem_sdiff.mpr ⟨hv,h⟩)
      exact ⟨i.succ,by simpa using hi⟩

theorem many_forward {m t : Nat} (hm : 6 ≤ m) {F : Finset (K m)} (h : menuWorks t F) :
    criterion t F := by
  classical
  obtain ⟨ban,hban⟩ := h
  let E := fun j : Fin t => F.filter (fits (ban j))
  have dich (j : Fin t) : dichotomy (E j) := classify hm (fun _ hp => (Finset.mem_filter.mp hp).2)
  let bip := fun j : Fin t => ∃ bit : V m → Bool, ∀ p ∈ E j, bit p.val.1 ≠ bit p.val.2
  let A := Finset.univ.filter (fun j : Fin t => ¬ bip j)
  have exD (j : A) : ∃ D : Finset (V m), D.card ≤ 2 ∧ ∀ p ∈ E j, ¬ Disjoint D (ends p) :=
    (dich j).resolve_left (Finset.mem_filter.mp j.property).2
  choose D hD hit using exD
  have exB (j : ↥(Aᶜ)) : bip j := by
    have h := j.property
    simpa [A] using h
  choose bit hbit using exB
  let U := Finset.univ.biUnion D
  have size : U.card ≤ 2*A.card := calc
    U.card ≤ ∑ j : A, (D j).card := Finset.card_biUnion_le
    _ ≤ ∑ _j : A, 2 := Finset.sum_le_sum (fun j _ => hD j)
    _ = 2*A.card := by simp [Nat.mul_comm]
  let e : (↥(Aᶜ) → Bool) ≃ Fin (2^(t-A.card)) := Fintype.equivFinOfCardEq (by simp)
  refine ⟨A.card,by simpa using Finset.card_le_univ A,U,size,fun v => e (fun j => bit j v),?_⟩
  intro p hp hd eq
  obtain ⟨j,hj⟩ := hban p hp
  have he : p ∈ E j := Finset.mem_filter.mpr ⟨hp,hj⟩
  by_cases hA : j ∈ A
  · apply hit ⟨j,hA⟩ _ he
    exact Finset.disjoint_of_subset_left (Finset.subset_biUnion_of_mem D (Finset.mem_univ (⟨j,hA⟩ : A))) hd
  · let z : ↥(Aᶜ) := ⟨j,Finset.mem_compl.mpr hA⟩
    exact hbit z _ he (congrFun (e.injective eq) z)

theorem many_backward {m t : Nat} {F : Finset (K m)} (h : criterion t F) : menuWorks t F := by
  classical
  obtain ⟨s,hs,D,hd,code,hcode⟩ := h
  obtain ⟨B,hB,cover⟩ := blocks s D hd
  choose ban hban using fun i => cover_ban (B i) (hB i)
  let e : (Fin (t-s) → Bool) ≃ Fin (2^(t-s)) := Fintype.equivFinOfCardEq (by simp)
  let bits := fun (j : Fin (t-s)) (v : V m) => e.symm (code v) j
  let mb := fun j v => (if bits j v then 0 else 1 : C)
  let join := Fin.append ban mb
  let idx := finCongr (show t = s+(t-s) by omega)
  refine ⟨fun j => join (idx j),fun p hp => ?_⟩
  by_cases hh : Disjoint D (ends p)
  · have he : e.symm (code p.val.1) ≠ e.symm (code p.val.2) := e.symm.injective.ne (hcode p hp hh)
    obtain ⟨j,hj⟩ : ∃ j, bits j p.val.1 ≠ bits j p.val.2 := by
      by_contra! h
      exact he (funext h)
    refine ⟨idx.symm (Fin.natAdd s j),?_⟩
    simpa [join,mb] using bip_fits (bits j) p hj
  · obtain ⟨v,hv,he⟩ := Finset.not_disjoint_iff.mp hh
    obtain ⟨i,hi⟩ := cover v hv
    refine ⟨idx.symm (Fin.castAdd (t-s) i),?_⟩
    simpa [join] using hban i p (Finset.not_disjoint_iff.mpr ⟨v,hi,he⟩)

theorem many {m t : Nat} (hm : 6 ≤ m) (F : Finset (K m)) : menuWorks t F ↔ criterion t F :=
  ⟨many_forward hm,many_backward⟩

end PEqualNP.Outside.L_lib_2980_aux

theorem PEqualNP.Outside.L_lib_2980 :
∀ m t : ℕ, 6 ≤ m →
  let V := Fin m
  let K := {ij : V × V // ij.1 < ij.2}
  let ends := fun p : K => ({p.val.1, p.val.2} : Finset V)
  let fits := fun (ban : V → Fin 3) (p : K) =>
    ∃ col : V → Fin 3, (∀ z, col z ≠ ban z) ∧ ∀ e : K,
      (col e.val.1 = col e.val.2 ↔ Disjoint (ends e) (ends p))
  ∀ F : Finset K,
    (∃ ban : Fin t → V → Fin 3, ∀ p ∈ F, ∃ j : Fin t, fits (ban j) p) ↔
    ∃ s ≤ t, ∃ D : Finset V, D.card ≤ 2*s ∧
      ∃ code : V → Fin (2^(t-s)), ∀ p ∈ F, Disjoint D (ends p) →
        code p.val.1 ≠ code p.val.2 := by
  open PEqualNP.Outside.L_lib_2980_aux in
    intro m t hm
    dsimp only
    exact many hm
