import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2984_aux

abbrev Pair (m : ℕ) := {ij : Fin m × Fin m // ij.1 < ij.2}

def ends {m : ℕ} (p : Pair m) : Finset (Fin m) := {p.val.1, p.val.2}

def Fits {m : ℕ} (ban : Fin m → Fin 3) (p : Pair m) : Prop :=
  ∃ col : Fin m → Fin 3, (∀ z, col z ≠ ban z) ∧ ∀ e : Pair m,
    (col e.val.1 = col e.val.2 ↔ Disjoint (ends e) (ends p))

theorem fits_of_colors {m : ℕ} {ban : Fin m → Fin 3} {p : Pair m}
    (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ≠ ban p.val.1) (hb : b ≠ ban p.val.2)
    (hc : ∀ x, x ≠ p.val.1 → x ≠ p.val.2 → c ≠ ban x) : Fits ban p := by
  let col := fun x => if x = p.val.1 then a else if x = p.val.2 then b else c
  refine ⟨col, ?_, ?_⟩
  · intro x
    by_cases h : x = p.val.1
    · simpa [col,h] using ha
    by_cases k : x = p.val.2
    · simpa [col,h,k,p.property.ne.symm] using hb
    simpa [col,h,k] using hc x h k
  intro e
  have hp := p.property.ne
  have he := e.property.ne
  simp only [ends, Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
    Finset.mem_insert, Finset.mem_singleton, col]
  split_ifs <;> grind

def starBan {m : ℕ} (e : Pair m) (x : Fin m) : Fin 3 :=
  if x = e.val.1 then 0 else if x = e.val.2 then 1 else 2

theorem fit_star {m : ℕ} (e p : Pair m) (h : ¬ Disjoint (ends e) (ends p)) :
    Fits (starBan e) p := by
  simp only [ends, Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
    Finset.mem_insert, Finset.mem_singleton] at h
  have hp := p.property.ne
  have he := e.property.ne
  by_cases h₁ : p.val.1 = e.val.1
  · by_cases h₂ : p.val.2 = e.val.2
    · apply fits_of_colors 1 2 0 <;> simp_all [starBan]; grind
    · apply fits_of_colors 2 1 0 <;> simp_all [starBan] <;> grind
  by_cases h₂ : p.val.2 = e.val.1
  · by_cases h₃ : p.val.1 = e.val.2
    · apply fits_of_colors 2 1 0 <;> simp_all [starBan]
    · apply fits_of_colors 1 2 0 <;> simp_all [starBan]; grind
  by_cases h₃ : p.val.1 = e.val.2
  · apply fits_of_colors 2 0 1 <;> simp_all [starBan] <;> grind
  have h₄ : p.val.2 = e.val.2 := by tauto
  apply fits_of_colors 0 2 1 <;> simp_all [starBan]; grind

theorem static_reduction {m q t : ℕ} (ht : 1 ≤ t) (H : Finset (Pair m)) :
    (∃ (ask : Fin q → Finset (Fin q) → Finset (Pair m))
       (menu : Finset (Fin q) → Fin t → Fin m → Fin 3),
      (∀ i A, ask i A ⊆ H ∧ (ask i A).card ≤ 1) ∧
      ∀ p ∈ (Finset.univ : Finset (Pair m)), ∀ A : Finset (Fin q),
        (∀ i, i ∈ A ↔ ∃ e ∈ ask i (A.filter (fun j => j < i)), ¬ Disjoint (ends e) (ends p)) →
        ∃ j, Fits (menu A j) p) ↔
    ∃ (Q : Fin q → Finset (Pair m)) (B : Fin t → Fin m → Fin 3),
      (∀ i, Q i ⊆ H ∧ (Q i).card ≤ 1) ∧
      ∀ p : Pair m, (∀ i, ∀ e ∈ Q i, Disjoint (ends e) (ends p)) → ∃ j, Fits (B j) p := by
  classical
  constructor
  · rintro ⟨ask, menu, ha, hw⟩
    refine ⟨fun i => ask i ∅, menu ∅, fun i => ha i ∅, ?_⟩
    intro p hp
    apply hw p (Finset.mem_univ _) ∅
    intro i
    simp only [Finset.notMem_empty, Finset.filter_empty, false_iff]
    rintro ⟨e, he, hn⟩
    exact hn (hp i e he)
  rintro ⟨Q, B, hQ, hB⟩
  let hit := fun (A : Finset (Fin q)) (e : Pair m) => ∃ i ∈ A, e ∈ Q i
  let menu := fun (A : Finset (Fin q)) (j : Fin t) =>
    if h : ∃ e, hit A e then starBan h.choose else B j
  refine ⟨fun i _ => Q i, menu, fun i _ => hQ i, ?_⟩
  intro p _ A ha
  by_cases h : ∃ e, hit A e
  · obtain ⟨i, hi, he⟩ := h.choose_spec
    obtain ⟨f, hf, hn⟩ := (ha i).mp hi
    have hef := Finset.card_le_one.mp (hQ i).2 _ he _ hf
    refine ⟨⟨0, by omega⟩, ?_⟩
    simpa only [menu, dite_eq_left h, hef] using fit_star f p hn
  · obtain ⟨j, hj⟩ := hB p (by
      intro i e he
      by_contra hn
      exact h ⟨e, i, (ha i).mpr ⟨e, he, hn⟩, he⟩)
    exact ⟨j, by simpa only [menu, dite_eq_right h] using hj⟩

def support {m : ℕ} (S : Finset (Pair m)) := S.biUnion ends

theorem support_mono {m : ℕ} {A B : Finset (Pair m)} (h : A ⊆ B) : support A ⊆ support B := by
  intro x hx
  obtain ⟨e,he,hx⟩ := Finset.mem_biUnion.mp hx
  exact Finset.mem_biUnion.mpr ⟨e,h he,hx⟩

def matching {m : ℕ} (A : Finset (Pair m)) := ∀ e ∈ A, ∀ f ∈ A, e ≠ f → Disjoint (ends e) (ends f)

theorem support_le {m : ℕ} (S : Finset (Pair m)) : (support S).card ≤ 2*S.card := by
  calc
    _ ≤ ∑ e ∈ S, (ends e).card := Finset.card_biUnion_le
    _ = _ := by simp [ends,fun e : Pair m => Finset.card_pair e.property.ne,Nat.mul_comm]

theorem matching_card {m : ℕ} {S : Finset (Pair m)} (h : matching S) : (support S).card = 2*S.card := by
  rw [support,Finset.card_biUnion (fun i hi j hj ne => h i hi j hj ne)]
  simp [ends,fun e : Pair m => Finset.card_pair e.property.ne,Nat.mul_comm]

theorem extract_matching {m : ℕ} (S : Finset (Pair m)) :
    ∃ N ⊆ S, matching N ∧ (support S).card ≤ S.card + N.card := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨∅,Finset.Subset.rfl,by simp [matching],by simp [support]⟩
  | @insert e S he ih =>
    obtain ⟨N,hN,hn,hcard⟩ := ih
    have hsup : support (insert e S) = ends e ∪ support S := by simp [support]
    have hec : (ends e).card = 2 := Finset.card_pair e.property.ne
    by_cases hd : Disjoint (ends e) (support S)
    · refine ⟨insert e N,Finset.insert_subset_insert _ hN,?_,?_⟩
      · intro a ha b hb ne
        have hdis (f) (hf : f ∈ N) : Disjoint (ends e) (ends f) :=
          hd.mono_right (Finset.subset_biUnion_of_mem ends (hN hf))
        rcases Finset.mem_insert.mp ha with ea | ha'
        · rcases Finset.mem_insert.mp hb with eb | hb'
          · exact (ne (ea.trans eb.symm)).elim
          · exact ea ▸ hdis _ hb'
        · rcases Finset.mem_insert.mp hb with eb | hb'
          · exact eb ▸ (hdis _ ha').symm
          · exact hn a ha' b hb' ne
      · rw [hsup,Finset.card_union_of_disjoint hd,hec,Finset.card_insert_of_notMem he,
          Finset.card_insert_of_notMem (fun h => he (hN h))]
        omega
    · refine ⟨N,hN.trans (Finset.subset_insert _ _),hn,?_⟩
      have hh := Finset.card_union_add_card_inter (ends e) (support S)
      obtain ⟨x,hx,hy⟩ := Finset.not_disjoint_iff.mp hd
      have hpos := Finset.card_pos.mpr (show (ends e ∩ support S).Nonempty from
        ⟨x,Finset.mem_inter.mpr ⟨hx,hy⟩⟩)
      rw [hsup,Finset.card_insert_of_notMem he]
      omega

theorem extend {m : ℕ} (H S : Finset (Pair m)) (hS : S ⊆ H) (k : ℕ) :
    ∃ T ⊆ H, T.card ≤ S.card+k ∧ min (support H).card ((support S).card+k) ≤ (support T).card := by
  classical
  induction k generalizing S with
  | zero => exact ⟨S,hS,by simp,by simp⟩
  | succ k ih =>
    by_cases he : support S = support H
    · exact ⟨S,hS,by omega,by rw [he]; exact min_le_left _ _⟩
    have hx : ∃ x ∈ support H, x ∉ support S := by
      by_contra! h
      exact he (Finset.Subset.antisymm (support_mono hS) h)
    obtain ⟨x,hx,hn⟩ := hx
    obtain ⟨e,he,hm⟩ := Finset.mem_biUnion.mp hx
    have hnew : x ∈ support (insert e S) := Finset.mem_biUnion.mpr ⟨e,Finset.mem_insert_self _ _,hm⟩
    have hlt : (support S).card < (support (insert e S)).card := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨support_mono (Finset.subset_insert _ _),fun h => hn (h ▸ hnew)⟩)
    obtain ⟨T,hT,hc,hv⟩ := ih (insert e S) (Finset.insert_subset he hS)
    have hi := Finset.card_insert_le e S
    exact ⟨T,hT,by omega,by omega⟩

theorem select_edges {m q : ℕ} {H M : Finset (Pair m)} (hm : M ⊆ H) (hd : matching M) :
    ∃ T ⊆ H, T.card ≤ q ∧
      min (support H).card (min (2*q) (q+M.card)) ≤ (support T).card := by
  obtain ⟨S,hS,hs⟩ := Finset.exists_subset_card_eq (min_le_right q M.card)
  have hmat : matching S := fun e he f hf hn => hd e (hS he) f (hS hf) hn
  obtain ⟨T,hT,hc,hv⟩ := extend H S (hS.trans hm) (q-S.card)
  rw [matching_card hmat] at hv
  exact ⟨T,hT,by omega,by omega⟩

theorem probes {m q : ℕ} (T : Finset (Pair m)) (ht : T.card ≤ q) :
    ∃ Q : Fin q → Finset (Pair m), (∀ i, Q i ⊆ T ∧ (Q i).card ≤ 1) ∧
      ∀ e ∈ T, ∃ i, e ∈ Q i := by
  classical
  let idx (x : T) := Fin.castLE (show Fintype.card T ≤ q by simpa using ht) (Fintype.equivFin T x)
  have hinj : Function.Injective idx := fun x y h => (Fintype.equivFin T).injective
    (Fin.ext (congrArg (fun i : Fin q => i.val) h))
  let Q (i : Fin q) : Finset (Pair m) := if h : ∃ e : T, idx e = i then {h.choose.val} else ∅
  refine ⟨Q,?_,?_⟩
  · intro i
    unfold Q
    split
    next h => simp [h.choose.property]
    next => simp
  · intro e he
    let a : T := ⟨e,he⟩
    have ha : ∃ z : T, idx z = idx a := ⟨a,rfl⟩
    refine ⟨idx a,?_⟩
    simp only [Q,dite_eq_left ha,Finset.mem_singleton]
    exact congrArg Subtype.val (hinj ha.choose_spec).symm

def bin {m : ℕ} (ban : Fin m → Fin 3) (c : Fin 3) := Finset.univ.filter (fun x => ban x = c)

theorem fit_bin {m : ℕ} (hm : 6 ≤ m) {ban : Fin m → Fin 3} {p : Pair m} (h : Fits ban p) :
    ∃ c, bin ban c ⊆ ends p ∧ (ban p.val.1 = ban p.val.2 → ban p.val.1 = c) := by
  classical
  obtain ⟨col,havoid,hr⟩ := h
  have rel (x y : Fin m) (hxy : x ≠ y) : col x = col y ↔ x ∉ ends p ∧ y ∉ ends p := by
    rcases lt_or_gt_of_ne hxy with he | he
    · simpa only [ends,Finset.disjoint_insert_left,Finset.disjoint_singleton_left] using hr ⟨(x,y),he⟩
    · simpa only [ends,Finset.disjoint_insert_left,Finset.disjoint_singleton_left,eq_comm (a := col y),
        and_comm (a := y ∉ {p.val.1,p.val.2})] using hr ⟨(y,x),he⟩
  have ex : ∃ x, x ∉ ends p := by
    by_contra! hh
    have hc := congrArg Finset.card (Finset.eq_univ_of_forall hh)
    simp [ends,Finset.card_pair p.property.ne] at hc
    omega
  obtain ⟨x,hx⟩ := ex
  have h₁ : p.val.1 ∈ ends p := by simp [ends]
  have h₂ : p.val.2 ∈ ends p := by simp [ends]
  have nc (y) (hy : y ∈ ends p) : col y ≠ col x :=
    fun e => ((rel y x (fun he => hx (he ▸ hy))).mp e).1 hy
  refine ⟨col x,?_,?_⟩
  · intro y hy
    have hh := (Finset.mem_filter.mp hy).2
    by_contra hn
    have eqc : col y = col x := by
      by_cases he : y = x
      · rw [he]
      exact (rel y x he).mpr ⟨hn,hx⟩
    exact havoid y (eqc.trans hh.symm)
  · intro eqb
    have h₃ : col p.val.1 ≠ col p.val.2 := fun e => ((rel _ _ p.property.ne).mp e).1 h₁
    have four : ∀ a b c d : Fin 3, a ≠ b → a ≠ c → b ≠ c → a ≠ d → b ≠ d → d = c := by
      intro a b c d h₁ h₂ h₃ h₄ h₅
      omega
    exact four _ _ _ _ h₃ (nc _ h₁) (nc _ h₂) (havoid _) (eqb ▸ havoid _)

theorem mask_kind {m : ℕ} (hm : 6 ≤ m) (ban : Fin m → Fin 3) :
    (∃ B : Finset (Fin m), B.card ≤ 2 ∧ ∀ p, Fits ban p → ¬ Disjoint B (ends p)) ∨
    (∃ bit : Fin m → Bool, ∀ p, Fits ban p → bit p.val.1 ≠ bit p.val.2) := by
  classical
  have mem (x : Fin m) (c : Fin 3) : x ∈ bin ban c ↔ ban x = c := by simp [bin]
  have small {c} {p : Pair m} (h : bin ban c ⊆ ends p) : (bin ban c).card ≤ 2 := by
    simpa [ends, Finset.card_pair p.property.ne] using Finset.card_le_card h
  by_cases large : ∃ c, 2 < (bin ban c).card
  · obtain ⟨big,hbig⟩ := large
    by_cases hall : ∀ c, (bin ban c).Nonempty
    · left
      let R := (Finset.univ.erase big).image (fun c => (hall c).choose)
      refine ⟨R,?_,?_⟩
      · exact (Finset.card_image_le).trans (by simp)
      · intro p hp
        obtain ⟨c,hc,_⟩ := fit_bin hm hp
        have hne : c ≠ big := fun he => (not_lt_of_ge (small hc)) (he ▸ hbig)
        exact Finset.not_disjoint_iff.mpr ⟨(hall c).choose,
          Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hne,Finset.mem_univ _⟩),
          hc (hall c).choose_spec⟩
    push Not at hall
    obtain ⟨missing,hmiss⟩ := hall
    have misses (x) : ban x ≠ missing := by
      intro e
      have hx := (mem x missing).mpr e
      simp [hmiss] at hx
    have hbm : big ≠ missing := by rintro rfl; simp [hmiss] at hbig
    have third : ∀ a b : Fin 3, a ≠ b → ∃ d, d ≠ a ∧ d ≠ b ∧ ∀ c, c ≠ a → c ≠ b → c = d := by decide
    obtain ⟨alt,hab,ham,unique⟩ := third big missing hbm
    have values (x) : ban x = big ∨ ban x = alt := or_iff_not_imp_left.mpr (fun hn => unique _ hn (misses x))
    by_cases ha : (bin ban alt).card ≤ 2
    · left
      refine ⟨bin ban alt,ha,?_⟩
      intro p hp
      obtain ⟨c,hc,he⟩ := fit_bin hm hp
      have hcb : c ≠ big := fun h => (not_lt_of_ge (small hc)) (h ▸ hbig)
      rcases values p.val.1 with h₁ | h₁ <;> rcases values p.val.2 with h₂ | h₂
      · exact (hcb ((he (h₁.trans h₂.symm)).symm.trans h₁)).elim
      · exact Finset.not_disjoint_iff.mpr ⟨_,(mem _ _).mpr h₂,by simp [ends]⟩
      · exact Finset.not_disjoint_iff.mpr ⟨_,(mem _ _).mpr h₁,by simp [ends]⟩
      · exact Finset.not_disjoint_iff.mpr ⟨_,(mem _ _).mpr h₁,by simp [ends]⟩
    · right
      refine ⟨fun x => decide (ban x = big),?_⟩
      intro p hp
      obtain ⟨c,hc,he⟩ := fit_bin hm hp
      have hcb : c ≠ big := fun h => (not_lt_of_ge (small hc)) (h ▸ hbig)
      have hca : c ≠ alt := fun h => ha (h ▸ small hc)
      have diff : ban p.val.1 ≠ ban p.val.2 := by
        intro eqn
        exact (values p.val.1).elim (fun h => hcb ((he eqn).symm.trans h)) (fun h => hca ((he eqn).symm.trans h))
      rcases values p.val.1 with h₁ | h₁ <;> rcases values p.val.2 with h₂ | h₂ <;> simp_all
  · push Not at large
    have tot : (bin ban 0).card + (bin ban 1).card + (bin ban 2).card = m := by
      have he : bin ban 0 ∪ bin ban 1 ∪ bin ban 2 = Finset.univ := by
        ext x
        simp only [Finset.mem_union,mem,Finset.mem_univ,iff_true]
        omega
      have dd {a b : Fin 3} (h : a ≠ b) : Disjoint (bin ban a) (bin ban b) :=
        Finset.disjoint_left.mpr (fun {x} hx hy => h (((mem _ _).mp hx).symm.trans ((mem _ _).mp hy)))
      have h := congrArg Finset.card he
      simpa only [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨dd (by decide : (0 : Fin 3) ≠ 2),
        dd (by decide : (1 : Fin 3) ≠ 2)⟩),Finset.card_union_of_disjoint (dd (by decide : (0 : Fin 3) ≠ 1)),
        Finset.card_univ,Fintype.card_fin] using h
    have two (c : Fin 3) : (bin ban c).card = 2 := by
      have := large 0
      have := large 1
      have := large 2
      have hc : c = 0 ∨ c = 1 ∨ c = 2 := by omega
      rcases hc with rfl | rfl | rfl <;> omega
    have hn (c) := Finset.card_pos.mp (show 0 < (bin ban c).card by rw [two]; decide)
    let rep (c : Fin 3) := (hn c).choose
    refine Or.inr ⟨fun x => decide (x = rep (ban x)),?_⟩
    intro p hp
    obtain ⟨c,hc,_⟩ := fit_bin hm hp
    have he : bin ban c = ends p := Finset.eq_of_subset_of_card_le hc (by simp [ends,two,Finset.card_pair p.property.ne])
    have h₁ : ban p.val.1 = c := (mem _ _).mp (by rw [he]; simp [ends])
    have h₂ : ban p.val.2 = c := (mem _ _).mp (by rw [he]; simp [ends])
    have hr := (hn c).choose_spec
    change rep c ∈ bin ban c at hr
    rw [he] at hr
    simp only [ends,Finset.mem_insert,Finset.mem_singleton] at hr
    have hne := p.property.ne
    rcases hr with hr | hr <;> simp [h₁,h₂,hr,hne,hne.symm]

def Stars {m : ℕ} (ban : Fin m → Fin 3) : Prop :=
  ∃ B : Finset (Fin m), B.card ≤ 2 ∧ ∀ p, Fits ban p → ¬ Disjoint B (ends p)

theorem menu_bound {m t : ℕ} (hm : 6 ≤ m) (menu : Fin t → Fin m → Fin 3)
    (C : Finset (Fin m)) (hc : ∀ p, ends p ⊆ C → ∃ j, Fits (menu j) p) :
    C.card ≤ max (2^t) (2*t+1) := by
  classical
  let I := Finset.univ.filter (fun j => Stars (menu j))
  let J := Finset.univ \ I
  let B (j : Fin t) := if h : Stars (menu j) then h.choose else ∅
  have star {j} (hj : j ∈ I) : (B j).card ≤ 2 ∧ ∀ p, Fits (menu j) p → ¬ Disjoint (B j) (ends p) := by
    have h := (Finset.mem_filter.mp hj).2
    simpa only [B,dite_eq_left h] using h.choose_spec
  have cut (j : J) : ∃ bit : Fin m → Bool, ∀ p, Fits (menu j) p → bit p.val.1 ≠ bit p.val.2 := by
    apply (mask_kind hm (menu j)).resolve_left
    exact fun h => (Finset.mem_sdiff.mp j.property).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  choose bit hbit using cut
  let U := I.biUnion B
  let R := C \ U
  let code (x : R) (j : J) := bit j x
  have diff (x y : R) (hxy : x.val < y.val) : code x ≠ code y := by
    let p : Pair m := ⟨(x.val,y.val),hxy⟩
    have hx := Finset.mem_sdiff.mp x.property
    have hy := Finset.mem_sdiff.mp y.property
    obtain ⟨j,hp⟩ := hc p (by
      intro z hz
      simp only [p,ends,Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hx.1
      · exact hy.1)
    by_cases hj : j ∈ I
    · have hn := (star hj).2 p hp
      obtain ⟨z,hz,hzp⟩ := Finset.not_disjoint_iff.mp hn
      have hU := Finset.mem_biUnion.mpr ⟨j,hj,hz⟩
      simp only [p,ends,Finset.mem_insert,Finset.mem_singleton] at hzp
      rcases hzp with rfl | rfl
      · exact (hx.2 hU).elim
      · exact (hy.2 hU).elim
    · let k : J := ⟨j,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hj⟩⟩
      exact fun e => hbit k p hp (congrFun e k)
  have hi : Function.Injective code := by
    intro x y h
    rcases lt_trichotomy x.val y.val with h' | h' | h'
    · exact (diff x y h' h).elim
    · exact Subtype.ext h'
    · exact (diff y x h' h.symm).elim
  have hr : R.card ≤ 2^J.card := by simpa [Fintype.card_fun] using Fintype.card_le_of_injective code hi
  have hu : U.card ≤ 2*I.card := by
    calc
      U.card ≤ ∑ j ∈ I, (B j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ I, 2 := Finset.sum_le_sum (fun j hj => (star hj).1)
      _ = _ := by simp [Nat.mul_comm]
  have he := Finset.card_sdiff_add_card_inter C U
  have hU := Finset.card_le_card (Finset.inter_subset_right (s₁ := C) (s₂ := U))
  have htot : I.card + J.card = t := by
    have hle : I.card ≤ t := by simpa using Finset.card_le_univ I
    simp [J,Finset.card_sdiff_of_subset (Finset.subset_univ I),Nat.add_sub_of_le hle]
  have bound : 2*I.card + 2^J.card ≤ max (2^t) (2*t+1) := by
    suffices h : 2*I.card + 2^J.card ≤ max (2^(I.card+J.card)) (2*(I.card+J.card)+1) by
      simpa only [htot] using h
    rcases Nat.eq_zero_or_pos J.card with h | h
    · simp [h]
    · apply le_max_of_le_left
      have hk : 2 ≤ 2^J.card := (Nat.pow_le_pow_right (by decide : 0 < 2) h)
      have hh (i : ℕ) : 2*i + 2^J.card ≤ 2^(i+J.card) := by
        induction i with
        | zero => simp
        | succ i ih =>
          rw [Nat.succ_add, pow_succ]
          omega
      exact hh _
  dsimp only [R] at hr
  omega

def cutBan {m : ℕ} (bit : Fin m → Bool) (x : Fin m) : Fin 3 := if bit x then 1 else 0

theorem fit_cut {m : ℕ} (bit : Fin m → Bool) (p : Pair m) (h : bit p.val.1 ≠ bit p.val.2) :
    Fits (cutBan bit) p := by
  cases ha : bit p.val.1 <;> cases hb : bit p.val.2 <;> simp_all
  · apply fits_of_colors 1 0 2 <;> simp [cutBan,ha,hb]; grind
  · apply fits_of_colors 0 1 2 <;> simp [cutBan,ha,hb]; grind

theorem binary_menu {m t : ℕ} (C : Finset (Fin m)) (h : C.card ≤ 2^t) :
    ∃ menu : Fin t → Fin m → Fin 3, ∀ p, ends p ⊆ C → ∃ j, Fits (menu j) p := by
  classical
  let W := Fin t → Bool
  have hcard : Fintype.card C ≤ Fintype.card W := by simpa [W,Fintype.card_fun] using h
  let code (x : C) : W := (Fintype.equivFin W).symm (Fin.castLE hcard (Fintype.equivFin C x))
  have hi : Function.Injective code := fun x y h => (Fintype.equivFin C).injective
    (Fin.ext (congrArg (fun i : Fin (Fintype.card W) => i.val) ((Fintype.equivFin W).symm.injective h)))
  let bit (j : Fin t) (x : Fin m) := if hx : x ∈ C then code ⟨x,hx⟩ j else false
  refine ⟨fun j => cutBan (bit j),?_⟩
  intro p hp
  have ha := hp (show p.val.1 ∈ ends p by simp [ends])
  have hb := hp (show p.val.2 ∈ ends p by simp [ends])
  have hne : code ⟨p.val.1,ha⟩ ≠ code ⟨p.val.2,hb⟩ :=
    fun h => p.property.ne (congrArg Subtype.val (hi h))
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
  exact ⟨j,fit_cut _ _ (by simpa only [bit,dite_eq_left ha,dite_eq_left hb] using hj)⟩

theorem star_menu {m t : ℕ} (C : Finset (Fin m)) (h : C.card ≤ 2*t+1) :
    ∃ menu : Fin t → Fin m → Fin 3, ∀ p, ends p ⊆ C → ∃ j, Fits (menu j) p := by
  classical
  by_cases small : C.card ≤ 1
  · refine ⟨fun _ _ => 0,?_⟩
    intro p hp
    have hle := Finset.card_le_card hp
    simp only [ends,Finset.card_pair p.property.ne] at hle
    omega
  induction t generalizing C with
  | zero => omega
  | succ t ih =>
    obtain ⟨D,hD,hd⟩ := Finset.exists_subset_card_eq (show 2 ≤ C.card by omega)
    obtain ⟨x,y,hxy,hD'⟩ := Finset.card_eq_two.mp hd
    obtain ⟨e,he⟩ : ∃ e : Pair m, ends e = D := by
      rcases lt_or_gt_of_ne hxy with h | h
      · exact ⟨⟨(x,y),h⟩,hD'.symm⟩
      · exact ⟨⟨(y,x),h⟩,by simp [ends,hD',Finset.pair_comm]⟩
    have hrem : (C \ D).card ≤ 2*t+1 := by rw [Finset.card_sdiff_of_subset hD,hd]; omega
    by_cases hs : (C \ D).card ≤ 1
    · refine ⟨fun _ => starBan e,?_⟩
      intro p hp
      refine ⟨0,fit_star e p ?_⟩
      intro hdis
      have hsub : ends p ⊆ C \ D :=
        fun _ hz => Finset.mem_sdiff.mpr ⟨hp hz,by rw [← he]; exact Finset.disjoint_right.mp hdis hz⟩
      have hle := Finset.card_le_card hsub
      simp only [ends,Finset.card_pair p.property.ne] at hle
      omega
    obtain ⟨menu,hm⟩ := ih (C \ D) hrem hs
    refine ⟨Fin.cases (starBan e) menu,?_⟩
    intro p hp
    by_cases hdis : Disjoint (ends e) (ends p)
    · obtain ⟨j,hj⟩ := hm p (fun z hz => Finset.mem_sdiff.mpr ⟨hp hz,by
        rw [← he]; exact Finset.disjoint_right.mp hdis hz⟩)
      exact ⟨j.succ,hj⟩
    · exact ⟨0,fit_star e p hdis⟩

theorem menu_iff {m t : ℕ} (hm : 6 ≤ m) (C : Finset (Fin m)) :
    (∃ menu : Fin t → Fin m → Fin 3, ∀ p, ends p ⊆ C → ∃ j, Fits (menu j) p) ↔
      C.card ≤ max (2^t) (2*t+1) := by
  constructor
  · rintro ⟨menu,h⟩
    exact menu_bound hm menu C h
  · intro h
    exact (le_max_iff.mp h).elim (binary_menu C) (star_menu C)

set_option maxHeartbeats 1000000 in
theorem recorded_statement :
∀ m q t : ℕ, 6 ≤ m → 1 ≤ t →
  let V := Fin m
  let K := {ij : V × V // ij.1 < ij.2}
  let ends := fun p : K => ({p.val.1, p.val.2} : Finset V)
  let fits := fun (ban : V → Fin 3) (p : K) =>
    ∃ col : V → Fin 3, (∀ z, col z ≠ ban z) ∧ ∀ e : K,
      (col e.val.1 = col e.val.2 ↔ Disjoint (ends e) (ends p))
  ∀ H : Finset K,
    let F := (Finset.univ : Finset K)
    let policy := ∃ (ask : Fin q → Finset (Fin q) → Finset K)
        (menu : Finset (Fin q) → Fin t → V → Fin 3),
      (∀ i A, ask i A ⊆ H ∧ (ask i A).card ≤ 1) ∧
      ∀ p ∈ F, ∀ A : Finset (Fin q),
        (∀ i, i ∈ A ↔ ∃ e ∈ ask i (A.filter (fun j => j < i)),
          ¬ Disjoint (ends e) (ends p)) →
        ∃ j : Fin t, fits (menu A j) p
    ∀ M ⊆ H,
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint (ends e) (ends f)) →
      (∀ N ⊆ H, (∀ e ∈ N, ∀ f ∈ N, e ≠ f → Disjoint (ends e) (ends f)) →
        N.card ≤ M.card) →
      (policy ↔ m ≤ max (2^t) (2*t+1) +
        min (H.biUnion ends).card (min (2*q) (q+M.card))) := by
  classical
  intro m q t hm ht V K endp fits H F policy M hMH hmatch hmax
  constructor
  · intro hp
    obtain ⟨Q,B,hQ,hB⟩ := (static_reduction ht H).mp hp
    let T := Finset.univ.biUnion Q
    let C := Finset.univ \ support T
    have hTH : T ⊆ H := by
      intro e he
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp he
      exact (hQ i).1 hi
    have hq : T.card ≤ q := by
      calc
        _ ≤ ∑ i, (Q i).card := Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin q, 1 := Finset.sum_le_sum (fun i _ => (hQ i).2)
        _ = _ := by simp
    have hc := menu_bound hm B C (by
      intro p hpc
      apply hB p
      intro i e he
      apply Finset.disjoint_left.mpr
      intro x hx hxp
      exact (Finset.mem_sdiff.mp (hpc hxp)).2 (Finset.mem_biUnion.mpr ⟨e,
        Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,he⟩,hx⟩))
    have hc' : C.card = m-(support T).card := by simp [C,Finset.card_sdiff_of_subset]
    have h₁ := support_le T
    obtain ⟨N,hN,hn,h₂⟩ := extract_matching T
    have h₃ := hmax N (hN.trans hTH) hn
    have h₄ := Finset.card_le_card (support_mono hTH)
    change m ≤ max (2^t) (2*t+1) + min (support H).card (min (2*q) (q+M.card))
    omega
  · intro h
    change m ≤ max (2^t) (2*t+1) + min (support H).card (min (2*q) (q+M.card)) at h
    obtain ⟨T,hTH,hq,hv⟩ := select_edges (q := q) hMH hmatch
    obtain ⟨Q,hQ,allQ⟩ := probes T hq
    let C := Finset.univ \ support T
    have hc : C.card ≤ max (2^t) (2*t+1) := by
      have he : C.card = m-(support T).card := by simp [C,Finset.card_sdiff_of_subset]
      omega
    obtain ⟨B,hB⟩ := (menu_iff hm C).mpr hc
    apply (static_reduction ht H).mpr
    refine ⟨Q,B,fun i => ⟨(hQ i).1.trans hTH,(hQ i).2⟩,?_⟩
    intro p hmiss
    apply hB p
    intro x hx
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro hs
    obtain ⟨e,he,hm⟩ := Finset.mem_biUnion.mp hs
    obtain ⟨i,hi⟩ := allQ e he
    exact Finset.disjoint_left.mp (hmiss i e hi) hm hx

end PEqualNP.Outside.L_lib_2984_aux

theorem PEqualNP.Outside.L_lib_2984 :
∀ m q t : ℕ, 6 ≤ m → 1 ≤ t →
  let V := Fin m
  let K := {ij : V × V // ij.1 < ij.2}
  let ends := fun p : K => ({p.val.1, p.val.2} : Finset V)
  let fits := fun (ban : V → Fin 3) (p : K) =>
    ∃ col : V → Fin 3, (∀ z, col z ≠ ban z) ∧ ∀ e : K,
      (col e.val.1 = col e.val.2 ↔ Disjoint (ends e) (ends p))
  ∀ H : Finset K,
    let F := (Finset.univ : Finset K)
    let policy := ∃ (ask : Fin q → Finset (Fin q) → Finset K)
        (menu : Finset (Fin q) → Fin t → V → Fin 3),
      (∀ i A, ask i A ⊆ H ∧ (ask i A).card ≤ 1) ∧
      ∀ p ∈ F, ∀ A : Finset (Fin q),
        (∀ i, i ∈ A ↔ ∃ e ∈ ask i (A.filter (fun j => j < i)),
          ¬ Disjoint (ends e) (ends p)) →
        ∃ j : Fin t, fits (menu A j) p
    ∀ M ⊆ H,
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint (ends e) (ends f)) →
      (∀ N ⊆ H, (∀ e ∈ N, ∀ f ∈ N, e ≠ f → Disjoint (ends e) (ends f)) →
        N.card ≤ M.card) →
      (policy ↔ m ≤ max (2^t) (2*t+1) +
        min (H.biUnion ends).card (min (2*q) (q+M.card))) :=
  PEqualNP.Outside.L_lib_2984_aux.recorded_statement
