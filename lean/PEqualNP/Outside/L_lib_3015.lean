import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3015_aux

abbrev Pair (m : ℕ) := {ij : Fin m × Fin m // ij.1 < ij.2}

def ends {m : ℕ} (p : Pair m) : Finset (Fin m) := {p.val.1, p.val.2}

def Fits {m : ℕ} (ban : Fin m → Fin 3) (p : Pair m) : Prop :=
  ∃ col : Fin m → Fin 3, (∀ z, col z ≠ ban z) ∧ ∀ e : Pair m,
    (col e.val.1 = col e.val.2 ↔ Disjoint (ends e) (ends p))

theorem ends_ext {m : ℕ} {p r : Pair m} (h : ends p ⊆ ends r) : p = r := by
  have hp := p.property
  have hr := r.property
  have h₁ := h (show p.val.1 ∈ ends p by simp [ends])
  have h₂ := h (show p.val.2 ∈ ends p by simp [ends])
  simp only [ends, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
  apply Subtype.ext
  apply Prod.ext <;> grind

theorem unique_cover {m : ℕ} {G : Finset (Pair m)} {C : Finset (Fin m)}
    (degree : ∀ x ∈ C, ∀ r : Pair m, x ∉ ends r →
      ∃ e ∈ G, x ∈ ends e ∧ Disjoint (ends e) (ends r))
    (p r : Pair m) (hc : ends p ⊆ C)
    (cover : ∀ e ∈ G, ¬ Disjoint (ends e) (ends p) → ¬ Disjoint (ends e) (ends r)) :
    p = r := by
  apply ends_ext
  intro x hx
  by_contra hn
  obtain ⟨e, he, hxe, hd⟩ := degree x (hc hx) r hn
  exact cover e he (Finset.not_disjoint_iff.mpr ⟨x, hxe, hx⟩) hd

theorem full_degree {m : ℕ} (hm : 6 ≤ m) (x : Fin m) (r : Pair m) (hx : x ∉ ends r) :
    ∃ e ∈ (Finset.univ : Finset (Pair m)), x ∈ ends e ∧ Disjoint (ends e) (ends r) := by
  classical
  let B := insert x (ends r)
  have hb : B.card ≤ 3 := by
    calc
      B.card ≤ (ends r).card + 1 := Finset.card_insert_le _ _
      _ ≤ 3 := by simp [ends, Finset.card_pair r.property.ne]
  have hn : ∃ y, y ∉ B := by
    by_contra! hall
    have he : B = Finset.univ := Finset.eq_univ_of_forall hall
    simp [he] at hb
    omega
  obtain ⟨y, hy⟩ := hn
  have hyx : y ≠ x := fun h => hy (h ▸ Finset.mem_insert_self _ _)
  have hyr : y ∉ ends r := fun h => hy (Finset.mem_insert_of_mem h)
  rcases lt_or_gt_of_ne hyx with h | h
  · refine ⟨⟨(y,x),h⟩, Finset.mem_univ _, ?_, ?_⟩
    · simp [ends]
    · simpa only [ends, Finset.disjoint_insert_left, Finset.disjoint_singleton_left] using
        And.intro hyr hx
  · refine ⟨⟨(x,y),h⟩, Finset.mem_univ _, ?_, ?_⟩
    · simp [ends]
    · simpa only [ends, Finset.disjoint_insert_left, Finset.disjoint_singleton_left] using
        And.intro hx hyr

def covers {m : ℕ} (X : Finset (Pair m)) (p : Pair m) : Prop :=
  ∀ e ∈ X, ¬ Disjoint (ends e) (ends p)

theorem isolate {m : ℕ} (hm : 6 ≤ m) (p : Pair m) :
    ∃ X : Finset (Pair m), ∀ r, covers X r ↔ r = p := by
  classical
  let X := Finset.univ.filter (fun e => ¬ Disjoint (ends e) (ends p))
  refine ⟨X, fun r => ⟨fun hr => ?_, ?_⟩⟩
  · exact (unique_cover (C := Finset.univ) (fun x _ => full_degree hm x)
      p r (Finset.subset_univ _) (fun e he hd => hr e (Finset.mem_filter.mpr ⟨he, hd⟩))).symm
  · rintro rfl e he
    exact (Finset.mem_filter.mp he).2

theorem seed_reduction {m t a b seeds : ℕ} (hm : 6 ≤ m)
    (menu : Fin seeds → Fin t → Fin m → Fin 3) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    (∀ X : Finset (Pair m), (∃ p, covers X p) →
      a*seeds ≤ b*((Finset.univ : Finset (Fin seeds)).filter (fun u =>
        ∃ j : Fin t, ∃ p, covers X p ∧ Fits (menu u j) p)).card) ↔
    ∀ p : Pair m, a*seeds ≤ b*((Finset.univ : Finset (Fin seeds)).filter
      (fun u => ∃ j, Fits (menu u j) p)).card := by
  let : ∀ P : Prop, Decidable P := Classical.propDecidable
  constructor
  · intro h p
    obtain ⟨X, hX⟩ := isolate hm p
    apply (h X ⟨p, (hX p).2 rfl⟩).trans
    apply Nat.mul_le_mul_left
    apply Finset.card_le_card
    intro u hu
    obtain ⟨hu, j, r, hr, hj⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨hu, j, (hX r).1 hr ▸ hj⟩
  · rintro h X ⟨p,hp⟩
    apply (h p).trans
    apply Nat.mul_le_mul_left
    apply Finset.card_le_card
    intro u hu
    obtain ⟨hu, j, hj⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨hu, j, p, hp, hj⟩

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

def cutBan {m : ℕ} (bit : Fin m → Bool) (x : Fin m) : Fin 3 := if bit x then 1 else 0

theorem fit_cut {m : ℕ} (bit : Fin m → Bool) (p : Pair m) (h : bit p.val.1 ≠ bit p.val.2) :
    Fits (cutBan bit) p := by
  cases ha : bit p.val.1 <;> cases hb : bit p.val.2 <;> simp_all
  · apply fits_of_colors 1 0 2 <;> simp [cutBan,ha,hb]; grind
  · apply fits_of_colors 0 1 2 <;> simp [cutBan,ha,hb]; grind

theorem make_pair {m : ℕ} {x y : Fin m} (hxy : x ≠ y) : ∃ p : Pair m, ends p = {x,y} := by
  rcases lt_or_gt_of_ne hxy with h | h
  · exact ⟨⟨(x,y),h⟩,rfl⟩
  · exact ⟨⟨(y,x),h⟩,Finset.pair_comm _ _⟩

def clique {m : ℕ} (C : Finset (Fin m)) := Finset.univ.filter (fun p : Pair m => ends p ⊆ C)

theorem clique_card {m : ℕ} (C : Finset (Fin m)) : (clique C).card = C.card.choose 2 := by
  classical
  rw [← Finset.card_powersetCard]
  apply Finset.card_bij (fun p _ => ends p)
  · intro p hp
    exact Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp hp).2,Finset.card_pair p.property.ne⟩
  · exact fun _ _ _ _ h => ends_ext h.le
  · intro D hD
    obtain ⟨hs,hd⟩ := Finset.mem_powersetCard.mp hD
    obtain ⟨x,y,hxy,he⟩ := Finset.card_eq_two.mp hd
    obtain ⟨p,hp⟩ := make_pair hxy
    have e := hp.trans he.symm
    exact ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e ▸ hs⟩,e⟩

theorem star_touch {m t : ℕ} (hm : 6 ≤ m) (D : Finset (Fin m)) (hd : D.card ≤ 2*t) :
    ∃ B : Fin t → Fin m → Fin 3, ∀ p, ¬ Disjoint (ends p) D → ∃ j, Fits (B j) p := by
  classical
  induction t generalizing D with
  | zero =>
    have he : D = ∅ := Finset.card_eq_zero.mp (by omega)
    exact ⟨fun _ _ => 0,by simp [he]⟩
  | succ t ih =>
    by_cases hl : D.card ≤ 1
    · by_cases hn : D.Nonempty
      · obtain ⟨x,hx⟩ := hn
        obtain ⟨y,_,hny⟩ := Finset.exists_mem_ne (s := (Finset.univ : Finset (Fin m))) (by simpa using (show 1 < m by omega)) x
        obtain ⟨e,he⟩ := make_pair hny
        refine ⟨fun _ => starBan e,fun p hp => ⟨0,fit_star e p ?_⟩⟩
        obtain ⟨z,hz,hD⟩ := Finset.not_disjoint_iff.mp hp
        have hzx := Finset.card_le_one.mp hl z hD x hx
        exact Finset.not_disjoint_iff.mpr ⟨z,by simp [he,hzx],hz⟩
      · exact ⟨fun _ _ => 0,by simp [Finset.not_nonempty_iff_eq_empty.mp hn]⟩
    obtain ⟨E,hE,hc⟩ := Finset.exists_subset_card_eq (show 2 ≤ D.card by omega)
    obtain ⟨x,y,hxy,he⟩ := Finset.card_eq_two.mp hc
    obtain ⟨e,hee⟩ := make_pair hxy
    have heq := hee.trans he.symm
    obtain ⟨B,hB⟩ := ih (D \ E) (by rw [Finset.card_sdiff_of_subset hE,hc]; omega)
    refine ⟨Fin.cases (starBan e) B,fun p hp => ?_⟩
    by_cases hh : Disjoint (ends e) (ends p)
    · obtain ⟨z,hz,hD⟩ := Finset.not_disjoint_iff.mp hp
      obtain ⟨j,hj⟩ := hB p (Finset.not_disjoint_iff.mpr ⟨z,hz,Finset.mem_sdiff.mpr
        ⟨hD,by rw [← heq]; exact Finset.disjoint_right.mp hh hz⟩⟩)
      exact ⟨j.succ,hj⟩
    · exact ⟨0,fit_star e p hh⟩

def loss (n k : ℕ) := (k-n % k)*(n/k).choose 2 + (n % k)*(n/k+1).choose 2

theorem triangular (n : ℕ) : 2*n.choose 2+n = n*n := by
  induction n with
  | zero => decide
  | succ n ih => simp [Nat.choose_succ_succ]; nlinarith

theorem tangent (x l : ℕ) : l*x ≤ x.choose 2 + (l+1).choose 2 := by
  have base : l*l = l.choose 2 + (l+1).choose 2 := by
    simp [Nat.choose_succ_succ]
    nlinarith [triangular l]
  by_cases h : l ≤ x
  · induction x, h using Nat.le_induction with
    | base => exact base.le
    | succ x hx ih => simp [Nat.choose_succ_succ] at *; nlinarith
  · have h' : x ≤ l := by omega
    clear base h
    induction l, h' using Nat.le_induction with
    | base => simp [Nat.choose_succ_succ]; nlinarith [triangular x]
    | succ l hl ih => simp [Nat.choose_succ_succ] at *; nlinarith

theorem loss_identity (n k : ℕ) (hk : 0 < k) :
    loss n k + k*(n/k+1).choose 2 = (n/k)*n := by
  let l := n/k
  let z := n % k
  have hz : z ≤ k := (Nat.mod_lt _ hk).le
  have he : k-z+z = k := Nat.sub_add_cancel hz
  have hn : z+k*l = n := Nat.mod_add_div _ _
  have htri := triangular l
  change (k-z)*l.choose 2 + z*(l+1).choose 2 + k*(l+1).choose 2 = l*n
  rw [Nat.choose_succ_succ, Nat.choose_one_right]
  calc
    _ = k*(2*l.choose 2+l)+z*l := by nlinarith [congrArg (fun a => a*l.choose 2) he]
    _ = _ := by rw [htri,← hn]; ring

theorem loss_le {W : Type} [Fintype W] (f : W → ℕ) (hk : 0 < Fintype.card W) :
    loss (∑ j, f j) (Fintype.card W) ≤ ∑ j, (f j).choose 2 := by
  let n := ∑ j, f j
  let k := Fintype.card W
  let l := n/k
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset W)) (fun i _ => tangent (f i) l)
  rw [← Finset.mul_sum,Finset.sum_add_distrib] at h
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at h
  change l*n ≤ (∑ j, (f j).choose 2) + k*(l+1).choose 2 at h
  have he := loss_identity n k hk
  change loss n k + k*(l+1).choose 2 = l*n at he
  change loss n k ≤ _
  omega

def collisions {m : ℕ} {W : Type} [Fintype W] [DecidableEq W] (D : Finset (Fin m)) (f : Fin m → W) :=
  Finset.univ.biUnion (fun w => clique (D.filter (fun x => f x = w)))

theorem collision_mem {m : ℕ} {W : Type} [Fintype W] [DecidableEq W] (D : Finset (Fin m)) (f : Fin m → W)
    (p : Pair m) : p ∈ collisions D f ↔ ends p ⊆ D ∧ f p.val.1 = f p.val.2 := by
  simp only [collisions,Finset.mem_biUnion,Finset.mem_univ,true_and,clique,Finset.mem_filter]
  constructor
  · rintro ⟨w,hw⟩
    have h₁ := hw (show p.val.1 ∈ ends p by simp [ends])
    have h₂ := hw (show p.val.2 ∈ ends p by simp [ends])
    exact ⟨hw.trans (Finset.filter_subset _ _),(Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm⟩
  · rintro ⟨hd,h⟩
    refine ⟨f p.val.2,fun x hx => Finset.mem_filter.mpr ⟨hd hx,?_⟩⟩
    simp only [ends,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [h]

theorem collision_card {m : ℕ} {W : Type} [Fintype W] [DecidableEq W] (D : Finset (Fin m)) (f : Fin m → W) :
    (collisions D f).card = ∑ w, (D.filter (fun x => f x = w)).card.choose 2 := by
  rw [collisions,Finset.card_biUnion]
  · simp only [clique_card]
  · intro u _ v _ hn
    apply Finset.disjoint_left.mpr
    intro p hu hv
    have h₁ := (Finset.mem_filter.mp hu).2 (show p.val.1 ∈ ends p by simp [ends])
    have h₂ := (Finset.mem_filter.mp hv).2 (show p.val.1 ∈ ends p by simp [ends])
    exact hn ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)

noncomputable def successes {m t : ℕ} (B : Fin t → Fin m → Fin 3) :=
  @Finset.filter (Pair m) (fun p => ∃ j, Fits (B j) p) (fun _ => Classical.propDecidable _) Finset.univ

theorem mem_success {m t : ℕ} (B : Fin t → Fin m → Fin 3) (p : Pair m) :
    p ∈ successes B ↔ ∃ j, Fits (B j) p := by simp [successes]

theorem det_upper {m t : ℕ} (hm : 6 ≤ m) (B : Fin t → Fin m → Fin 3) :
    ∃ s ≤ t, (successes B).card + loss (m-2*s) (2^(t-s)) ≤ m.choose 2 := by
  classical
  let I := Finset.univ.filter (fun j => Stars (B j))
  let J := Finset.univ \ I
  let center (j : Fin t) := if h : Stars (B j) then h.choose else ∅
  have star {j} (hj : j ∈ I) : (center j).card ≤ 2 ∧ ∀ p, Fits (B j) p → ¬ Disjoint (center j) (ends p) := by
    have h := (Finset.mem_filter.mp hj).2
    simpa only [center,dite_eq_left h] using h.choose_spec
  have cut (j : J) : ∃ bit : Fin m → Bool, ∀ p, Fits (B j) p → bit p.val.1 ≠ bit p.val.2 :=
    (mask_kind hm (B j)).resolve_left (fun h => (Finset.mem_sdiff.mp j.property).2
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  choose bit hbit using cut
  let code (x : Fin m) (j : J) := bit j x
  let U := I.biUnion center
  have hu : U.card ≤ 2*I.card := by
    calc
      _ ≤ ∑ j ∈ I, (center j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ I, 2 := Finset.sum_le_sum (fun j hj => (star hj).1)
      _ = _ := by simp [Nat.mul_comm]
  obtain ⟨D,hD,hd⟩ := Finset.exists_subset_card_eq (s := Finset.univ \ U) (n := m-2*I.card) (by
    simp only [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]; omega)
  have dis : Disjoint (successes B) (collisions D code) := by
    apply Finset.disjoint_left.mpr
    intro p hp hr
    obtain ⟨j,hp⟩ := (mem_success B p).mp hp
    obtain ⟨hs,he⟩ := (collision_mem D code p).mp hr
    by_cases hj : j ∈ I
    · obtain ⟨x,hx,hx'⟩ := Finset.not_disjoint_iff.mp ((star hj).2 p hp)
      exact (Finset.mem_sdiff.mp (hD (hs hx'))).2 (Finset.mem_biUnion.mpr ⟨j,hj,hx⟩)
    · let k : J := ⟨j,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hj⟩⟩
      exact hbit k p hp (congrFun he k)
  have hcard : (Finset.univ : Finset (Pair m)).card = m.choose 2 := by simpa [clique] using clique_card (Finset.univ : Finset (Fin m))
  have hsum := Finset.card_le_card (Finset.subset_univ (successes B ∪ collisions D code))
  rw [Finset.card_union_of_disjoint dis,hcard,collision_card] at hsum
  have hJ : J.card = t-I.card := by simp [J,Finset.card_sdiff_of_subset]
  have hW : Fintype.card (J → Bool) = 2^(t-I.card) := by simp [hJ]
  have hlen := Finset.card_eq_sum_card_fiberwise (s := D) (t := Finset.univ) (f := code) (fun _ _ => Finset.mem_univ _)
  have h := loss_le (fun w => (D.filter (fun x => code x = w)).card) (by rw [hW]; positivity)
  rw [← hlen,hW,hd] at h
  exact ⟨I.card,by simpa using Finset.card_le_univ I,by omega⟩

theorem balanced {m : ℕ} (D : Finset (Fin m)) (W : Type) [Fintype W] [Nonempty W] [DecidableEq W] :
    ∃ f : Fin m → W, (collisions D f).card = loss D.card (Fintype.card W) := by
  classical
  let k := Fintype.card W
  let n := D.card
  let l := n/k
  let z := n % k
  have hk : 0 < k := Fintype.card_pos
  obtain ⟨Z,_,hZ⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset W)) (n := z) (by
    simpa only [Finset.card_univ] using (Nat.mod_lt n hk).le)
  let size (w : W) := if w ∈ Z then l+1 else l
  have split_sum (g : ℕ → ℕ) : (∑ w, g (size w)) = z*g (l+1) + (k-z)*g l := by
    have he (w : W) : g (size w) = if w ∈ Z then g (l+1) else g l := by unfold size; split <;> rfl
    simp only [he,Finset.sum_ite,Finset.sum_const,smul_eq_mul]
    have hyes : Finset.univ.filter (fun w => w ∈ Z) = Z := by ext; simp
    have hno : Finset.univ.filter (fun w => w ∉ Z) = Finset.univ \ Z := by ext; simp
    rw [hyes,hno,Finset.card_sdiff_of_subset (Finset.subset_univ _),hZ,Finset.card_univ]
  have he : Fintype.card D = Fintype.card ((w : W) × Fin (size w)) := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin, Fintype.card_coe]
    have hsum := split_sum id
    simp only [id_eq] at hsum
    rw [hsum]
    have hZk : z ≤ k := (Nat.mod_lt n hk).le
    have hn := Nat.mod_add_div n k
    change n = z*(l+1)+(k-z)*l
    change z+k*l = n at hn
    nlinarith [congrArg (fun a => a*l) (Nat.sub_add_cancel hZk)]
  let e := Fintype.equivOfCardEq he
  let f (x : Fin m) := if h : x ∈ D then (e ⟨x,h⟩).1 else Classical.choice (inferInstance : Nonempty W)
  have hf (x : D) : f x.val = (e x).1 := by simp [f,x.property]
  have hsz (w : W) : (D.filter (fun x => f x = w)).card = size w := by
    rw [← Finset.card_fin (size w)]
    symm
    apply Finset.card_bij (fun i _ => (e.symm ⟨w,i⟩).val)
    · intro i _
      exact Finset.mem_filter.mpr ⟨(e.symm ⟨w,i⟩).property,by rw [hf,e.apply_symm_apply]⟩
    · intro i _ j _ eqn
      have eq' := e.symm.injective (Subtype.ext eqn)
      simpa using eq'
    · intro x hx
      obtain ⟨hd,hval⟩ := Finset.mem_filter.mp hx
      let a : D := ⟨x,hd⟩
      obtain ⟨⟨v,i⟩,h⟩ := e.symm.surjective a
      have hv := hf (e.symm ⟨v,i⟩)
      rw [e.apply_symm_apply,h] at hv
      have hvw : v = w := hv.symm.trans hval
      subst v
      exact ⟨i,Finset.mem_univ _,congrArg Subtype.val h⟩
  refine ⟨f,?_⟩
  rw [collision_card]
  simpa only [hsz,loss,Nat.add_comm] using split_sum (fun u => u.choose 2)

theorem det_lower {m s u : ℕ} (hm : 6 ≤ m) :
    ∃ B : Fin (s+u) → Fin m → Fin 3, m.choose 2 ≤ (successes B).card + loss (m-2*s) (2^u) := by
  classical
  let n := m-2*s
  obtain ⟨D,_,hD⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin m))) (n := n)
    (by simp [n])
  obtain ⟨f,hloss⟩ := balanced D (Fin u → Bool)
  obtain ⟨star,hstar⟩ := star_touch (t := s) hm (Finset.univ \ D) (by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,hD]
    dsimp [n]; omega)
  let B : Fin (s+u) → Fin m → Fin 3 := Fin.addCases star (fun j => cutBan (fun x => f x j))
  have hcover : Finset.univ ⊆ successes B ∪ collisions D f := by
    intro p _
    by_cases hh : Disjoint (ends p) (Finset.univ \ D)
    · have hsub : ends p ⊆ D := by
        intro x hx
        by_contra h
        exact Finset.disjoint_left.mp hh hx (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩)
      by_cases he : f p.val.1 = f p.val.2
      · exact Finset.mem_union_right _ ((collision_mem D f p).mpr ⟨hsub,he⟩)
      obtain ⟨j,hj⟩ := Function.ne_iff.mp he
      exact Finset.mem_union_left _ ((mem_success B p).mpr ⟨Fin.natAdd s j,
        by simpa [B] using fit_cut (fun x => f x j) p hj⟩)
    · obtain ⟨j,hj⟩ := hstar p hh
      exact Finset.mem_union_left _ ((mem_success B p).mpr ⟨Fin.castAdd u j,
        by simpa [B] using hj⟩)
  have h := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  have hcard : (Finset.univ : Finset (Pair m)).card = m.choose 2 := by simpa [clique] using clique_card (Finset.univ : Finset (Fin m))
  refine ⟨B,?_⟩
  simpa only [hcard,hloss,hD,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,n] using h

theorem incidence {A B : Type} [Fintype A] [Fintype B] (P : A → B → Prop) [DecidableRel P] :
    (∑ a, (Finset.univ.filter (P a)).card) = ∑ b, (Finset.univ.filter (fun a => P a b)).card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]

theorem best_seed {m t a b seeds : ℕ} (hs : 0 < seeds) (menu : Fin seeds → Fin t → Fin m → Fin 3)
    (h : ∀ p : Pair m, a*seeds ≤ b*(Finset.univ.filter (fun u => p ∈ successes (menu u))).card) :
    ∃ u, a*(Finset.univ : Finset (Pair m)).card ≤ b*(successes (menu u)).card := by
  classical
  by_contra! hall
  have hlt := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin seeds)))
    ⟨⟨0,hs⟩,Finset.mem_univ _⟩ (fun u _ => hall u)
  have hle := Finset.sum_le_sum (s := (Finset.univ : Finset (Pair m))) (fun p _ => h p)
  have he := incidence (fun u p => p ∈ successes (menu u))
  simp only [Finset.filter_mem_eq_inter,Finset.univ_inter] at he
  rw [← Finset.mul_sum,he] at hlt
  rw [← Finset.mul_sum] at hle
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hlt hle
  rw [← Finset.mul_sum] at hle
  nlinarith

noncomputable def relabel {m : ℕ} (σ : Equiv.Perm (Fin m)) (p : Pair m) : Pair m :=
  (make_pair (σ.injective.ne p.property.ne)).choose

theorem relabel_ends {m : ℕ} (σ : Equiv.Perm (Fin m)) (p : Pair m) :
    ends (relabel σ p) = (ends p).image σ := by
  simpa [ends,relabel] using (make_pair (σ.injective.ne p.property.ne)).choose_spec

theorem relabel_trans {m : ℕ} (σ τ : Equiv.Perm (Fin m)) (p : Pair m) :
    relabel (σ.trans τ) p = relabel τ (relabel σ p) := by
  apply ends_ext
  simp only [relabel_ends,Finset.image_image,Equiv.coe_trans]
  rfl

theorem relabel_id {m : ℕ} (p : Pair m) : relabel (Equiv.refl _) p = p := by
  apply ends_ext
  simp [relabel_ends]

theorem transitive {m : ℕ} (p q : Pair m) : ∃ σ : Equiv.Perm (Fin m), relabel σ p = q := by
  classical
  let τ := Equiv.swap p.val.1 q.val.1
  have h₁ : τ p.val.1 = q.val.1 := Equiv.swap_apply_left _ _
  have h₂ : τ p.val.2 ≠ q.val.1 := fun h => p.property.ne (τ.injective (h₁.trans h.symm))
  let σ := Equiv.swap (τ p.val.2) q.val.2
  have h₃ : σ q.val.1 = q.val.1 := Equiv.swap_apply_of_ne_of_ne h₂.symm q.property.ne
  refine ⟨τ.trans σ,ends_ext ?_⟩
  rw [relabel_ends]
  simp only [ends,Finset.image_insert,Finset.image_singleton,Equiv.trans_apply,h₁,h₃]
  rw [show σ (τ p.val.2) = q.val.2 from Equiv.swap_apply_left _ _]

theorem mapped_eq {m : ℕ} (σ : Equiv.Perm (Fin m)) (p : Pair m) (col : Fin m → Fin 3) :
    col (σ p.val.1) = col (σ p.val.2) ↔ col (relabel σ p).val.1 = col (relabel σ p).val.2 := by
  let r := relabel σ p
  have he : ends r = {σ p.val.1,σ p.val.2} := (make_pair (σ.injective.ne p.property.ne)).choose_spec
  have h₁ : r.val.1 ∈ ends r := by simp [ends]
  have h₂ : r.val.2 ∈ ends r := by simp [ends]
  rw [he] at h₁ h₂
  simp only [Finset.mem_insert,Finset.mem_singleton] at h₁ h₂
  change _ ↔ col r.val.1 = col r.val.2
  have hr := r.property.ne
  grind

theorem unlabel_fit {m : ℕ} (σ : Equiv.Perm (Fin m)) (ban : Fin m → Fin 3) (p : Pair m)
    (h : Fits ban (relabel σ p)) : Fits (fun x => ban (σ x)) p := by
  obtain ⟨col,ha,h⟩ := h
  refine ⟨fun x => col (σ x),fun x => ha _,fun e => ?_⟩
  rw [mapped_eq σ e col,h,relabel_ends,relabel_ends]
  constructor
  · intro hd
    exact Finset.disjoint_left.mpr (fun {x} hx hx' =>
      Finset.disjoint_left.mp hd (Finset.mem_image_of_mem σ hx) (Finset.mem_image_of_mem σ hx'))
  · intro hd
    apply Finset.disjoint_left.mpr
    intro y hy hy'
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨z,hz,he⟩ := Finset.mem_image.mp hy'
    exact Finset.disjoint_left.mp hd hx (σ.injective he ▸ hz)

theorem orbit_count {m : ℕ} (S : Finset (Pair m)) (p : Pair m) :
    (Finset.univ : Finset (Pair m)).card * (Finset.univ.filter (fun σ => relabel σ p ∈ S)).card =
      Fintype.card (Equiv.Perm (Fin m)) * S.card := by
  classical
  have row (σ : Equiv.Perm (Fin m)) : (Finset.univ.filter (fun r => relabel σ r ∈ S)).card = S.card := by
    apply Finset.card_bij (fun r _ => relabel σ r)
    · exact fun _ hr => (Finset.mem_filter.mp hr).2
    · intro r _ t _ he
      have hh := congrArg (relabel σ.symm) he
      simpa only [← relabel_trans,Equiv.self_trans_symm,relabel_id] using hh
    · intro r hr
      have he : relabel σ (relabel σ.symm r) = r := by rw [← relabel_trans,Equiv.symm_trans_self,relabel_id]
      exact ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rwa [he]⟩,he⟩
  have col (r : Pair m) : (Finset.univ.filter (fun σ => relabel σ r ∈ S)).card =
      (Finset.univ.filter (fun σ => relabel σ p ∈ S)).card := by
    obtain ⟨τ,hτ⟩ := transitive p r
    apply Finset.card_bij (fun σ _ => τ.trans σ)
    · intro σ h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa only [relabel_trans,hτ] using (Finset.mem_filter.mp h).2⟩
    · intro σ _ ψ _ h
      apply Equiv.ext
      intro x
      simpa using DFunLike.congr_fun h (τ.symm x)
    · intro σ h
      have hτ' : relabel τ.symm r = p := by rw [← hτ,← relabel_trans,Equiv.self_trans_symm,relabel_id]
      exact ⟨τ.symm.trans σ,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
        simpa only [relabel_trans,hτ'] using (Finset.mem_filter.mp h).2⟩,by ext; simp⟩
  have he := incidence (fun σ r => relabel σ r ∈ S)
  simpa only [row,col,Finset.sum_const,Finset.card_univ,smul_eq_mul] using he.symm

theorem perm_seeds {m t a b : ℕ} (B : Fin t → Fin m → Fin 3)
    (hp : a*(Finset.univ : Finset (Pair m)).card ≤ b*(successes B).card) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∃ seeds : ℕ, 0 < seeds ∧ ∃ menu : Fin seeds → Fin t → Fin m → Fin 3, ∀ p : Pair m,
      a*seeds ≤ b*(Finset.univ.filter (fun u => ∃ j, Fits (menu u j) p)).card := by
  classical
  let E := Equiv.Perm (Fin m)
  let e := Fintype.equivFin E
  let menu (u : Fin (Fintype.card E)) (j : Fin t) (x : Fin m) := B j ((e.symm u) x)
  refine ⟨Fintype.card E,Fintype.card_pos,menu,?_⟩
  intro p
  let N := (Finset.univ : Finset (Pair m)).card
  let C := Finset.univ.filter (fun σ => relabel σ p ∈ successes B)
  have horb : N*C.card = Fintype.card E * (successes B).card := orbit_count _ _
  have hn : 0 < N := Finset.card_pos.mpr ⟨p,Finset.mem_univ _⟩
  have h : N*(a*Fintype.card E) ≤ N*(b*C.card) := calc
    _ = Fintype.card E*(a*N) := by ring
    _ ≤ Fintype.card E*(b*(successes B).card) := Nat.mul_le_mul_left _ hp
    _ = b*(Fintype.card E*(successes B).card) := by ring
    _ = _ := by rw [← horb]; ring
  apply (Nat.le_of_mul_le_mul_left h hn).trans
  apply Nat.mul_le_mul_left
  apply Finset.card_le_card_of_injOn e
  · intro σ hσ
    obtain ⟨j,hj⟩ := (mem_success _ _).mp (Finset.mem_filter.mp hσ).2
    let : ∀ P : Prop, Decidable P := Classical.propDecidable
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,j,by simpa only [menu,e.symm_apply_apply] using unlabel_fit σ (B j) p hj⟩
  · exact e.injective.injOn

set_option maxHeartbeats 1000000 in
theorem recorded_statement :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ m t a b : ℕ, 6 ≤ m → 0 < b → a ≤ b →
  let V := Fin m
  let K := {ij : V × V // ij.1 < ij.2}
  let ends := fun p : K => ({p.val.1, p.val.2} : Finset V)
  let covers := fun (X : Finset K) (p : K) => ∀ e ∈ X, ¬ Disjoint (ends e) (ends p)
  let fits := fun (ban : V → Fin 3) (p : K) =>
    ∃ col : V → Fin 3, (∀ z, col z ≠ ban z) ∧ ∀ e : K,
      (col e.val.1 = col e.val.2 ↔ Disjoint (ends e) (ends p))
  let N := m.choose 2
  (∃ seeds : ℕ, 0 < seeds ∧ ∃ menu : Fin seeds → Fin t → V → Fin 3,
    ∀ X : Finset K, (∃ p : K, covers X p) →
      a*seeds ≤ b*((Finset.univ : Finset (Fin seeds)).filter (fun u =>
        ∃ j : Fin t, ∃ p : K, covers X p ∧ fits (menu u j) p)).card) ↔
  ∃ s ≤ t, let n := m-2*s
           let k := 2^(t-s)
           let l := n/k
           let z := n % k
           a*N + b*((k-z)*l.choose 2 + z*(l+1).choose 2) ≤ b*N := by
  classical
  intro m t a b hm hb hab V K endp cover fit N
  have he : endp = @ends m := by funext p; dsimp only [endp,ends]; congr!
  have hcov : cover = @covers m := by dsimp only [cover]; rw [he]; rfl
  have hfit : fit = @Fits m := by dsimp only [fit]; rw [he]; rfl
  have hcard : (Finset.univ : Finset (Pair m)).card = N := by
    simpa [clique,N] using clique_card (Finset.univ : Finset (Fin m))
  constructor
  · rintro ⟨seeds,hs,menu,hw⟩
    have hw' : ∀ X : Finset (Pair m), (∃ p, covers X p) → a*seeds ≤ b*(Finset.univ.filter
        (fun u => ∃ j : Fin t, ∃ p, covers X p ∧ Fits (menu u j) p)).card := by
      intro X hx
      rw [← hcov] at hx
      apply (hw X hx).trans
      apply Nat.mul_le_mul_left
      apply Finset.card_le_card
      intro u hu
      simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hu ⊢
      simpa only [hcov,hfit] using hu
    have h := (seed_reduction (a := a) (b := b) hm menu).mp (by convert hw' using 1; congr!)
    obtain ⟨u,hu⟩ := best_seed (a := a) (b := b) hs menu (by
      intro p
      apply (h p).trans
      apply Nat.mul_le_mul_left
      apply Finset.card_le_card
      intro v hv
      simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hv ⊢
      exact (mem_success _ _).mpr hv)
    obtain ⟨s,hs',hh⟩ := det_upper hm (menu u)
    refine ⟨s,hs',?_⟩
    change a*N+b*loss (m-2*s) (2^(t-s)) ≤ b*N
    rw [hcard] at hu
    change (successes (menu u)).card + loss (m-2*s) (2^(t-s)) ≤ N at hh
    exact (Nat.add_le_add_right hu _).trans (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ hh)
  · rintro ⟨s,hs,h⟩
    change a*N+b*loss (m-2*s) (2^(t-s)) ≤ b*N at h
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hs
    rw [Nat.add_sub_cancel_left] at h
    obtain ⟨B,hB⟩ := det_lower (s := s) (u := u) hm
    change N ≤ (successes B).card + loss (m-2*s) (2^u) at hB
    have hh := h.trans (Nat.mul_le_mul_left b hB)
    rw [Nat.mul_add] at hh
    have hd := Nat.le_of_add_le_add_right hh
    obtain ⟨seeds,hp,menu,hw⟩ := perm_seeds B (a := a) (b := b) (by rwa [hcard])
    refine ⟨seeds,hp,menu,?_⟩
    intro X hx
    rw [hcov] at hx
    apply ((seed_reduction (a := a) (b := b) hm menu).mpr hw X hx).trans
    apply Nat.mul_le_mul_left
    apply Finset.card_le_card
    intro u hu
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hu ⊢
    simpa only [hcov,hfit] using hu

end PEqualNP.Outside.L_lib_3015_aux

theorem PEqualNP.Outside.L_lib_3015 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ m t a b : ℕ, 6 ≤ m → 0 < b → a ≤ b →
  let V := Fin m
  let K := {ij : V × V // ij.1 < ij.2}
  let ends := fun p : K => ({p.val.1, p.val.2} : Finset V)
  let covers := fun (X : Finset K) (p : K) => ∀ e ∈ X, ¬ Disjoint (ends e) (ends p)
  let fits := fun (ban : V → Fin 3) (p : K) =>
    ∃ col : V → Fin 3, (∀ z, col z ≠ ban z) ∧ ∀ e : K,
      (col e.val.1 = col e.val.2 ↔ Disjoint (ends e) (ends p))
  let N := m.choose 2
  (∃ seeds : ℕ, 0 < seeds ∧ ∃ menu : Fin seeds → Fin t → V → Fin 3,
    ∀ X : Finset K, (∃ p : K, covers X p) →
      a*seeds ≤ b*((Finset.univ : Finset (Fin seeds)).filter (fun u =>
        ∃ j : Fin t, ∃ p : K, covers X p ∧ fits (menu u j) p)).card) ↔
  ∃ s ≤ t, let n := m-2*s
           let k := 2^(t-s)
           let l := n/k
           let z := n % k
           a*N + b*((k-z)*l.choose 2 + z*(l+1).choose 2) ≤ b*N :=
  PEqualNP.Outside.L_lib_3015_aux.recorded_statement
