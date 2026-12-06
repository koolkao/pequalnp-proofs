import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171418

private def flower {α : Type} [DecidableEq α] (F : Finset (Finset α)) (p : ℕ) :=
  ∃ P ⊆ F, P.card = p ∧ ∃ C : Finset α, (∀ a ∈ P, C ⊆ a) ∧
    ∀ a ∈ P, ∀ b ∈ P, a ≠ b → a ∩ b = C

private theorem large_flower {α : Type} [DecidableEq α] (l p : ℕ) (hp : 2 ≤ p)
    (F : Finset (Finset α)) (hu : ∀ a ∈ F, a.card ≤ l)
    (ha : ∀ a ∈ F, ∀ b ∈ F, a ⊆ b → a = b)
    (h : l.factorial * (p-1)^l < F.card) : flower F p := by
  classical
  induction l generalizing F with
  | zero =>
    have hh : F ⊆ {∅} := by
      intro a hA
      simpa using Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hu _ hA))
    have := Finset.card_le_card hh
    simp at this h
    omega
  | succ l ih =>
    let pool := F.powerset.filter fun (B : Finset (Finset α)) => (↑B : Set (Finset α)).PairwiseDisjoint id
    obtain ⟨B, hB, hmax⟩ := Finset.exists_max_image pool Finset.card
      (show pool.Nonempty from ⟨∅, by simp [pool]⟩)
    obtain ⟨hBF', hd⟩ := Finset.mem_filter.mp hB
    have hBF := Finset.mem_powerset.mp hBF'
    by_cases hb : p ≤ B.card
    · obtain ⟨P, hP, hPc⟩ := Finset.exists_subset_card_eq hb
      refine ⟨P, hP.trans hBF, hPc, ∅, fun _ _ => Finset.empty_subset _, ?_⟩
      intro a hA b hB hab
      exact Finset.disjoint_iff_inter_eq_empty.mp (hd (hP hA) (hP hB) hab)
    let V := B.biUnion id
    have hv : V.card ≤ (l+1)*(p-1) := calc
      V.card ≤ ∑ a ∈ B, a.card := Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ B, (l+1) := Finset.sum_le_sum (fun a hA => hu a (hBF hA))
      _ ≤ _ := by simp [Nat.mul_comm (l+1)]; omega
    have hit (a : Finset α) (hA : a ∈ F) : ∃ x ∈ V, x ∈ a := by
      by_contra! he
      have hne : a.Nonempty := by
        by_contra! hh
        have hzero : a = ∅ := by simpa using hh
        have hs : F ⊆ {a} := fun b hbf => by
          simpa using (ha a hA b hbf (by simp [hzero])).symm
        have hc := Finset.card_le_card hs
        simp only [Finset.card_singleton] at hc
        have hp' : 0 < p - 1 := by omega
        have hpw := Nat.pow_pos hp' (n := l+1)
        have hf := Nat.factorial_pos (l+1)
        nlinarith
      have dis (b : Finset α) (hbB : b ∈ B) : Disjoint a b := by
        apply Finset.disjoint_left.mpr
        intro x hxa hxb
        exact he x (Finset.mem_biUnion.mpr ⟨b,hbB,hxb⟩) hxa
      have hn : a ∉ B := by
        intro hm
        obtain ⟨x,hx⟩ := hne
        exact Finset.disjoint_left.mp (dis a hm) hx hx
      have hin : insert a B ∈ pool := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset hA hBF), ?_⟩
        intro b hbb c hcc hbc
        rcases Finset.mem_insert.mp hbb with rfl | hmem
        · rcases Finset.mem_insert.mp hcc with rfl | hcc
          · exact (hbc rfl).elim
          · exact dis c hcc
        · rcases Finset.mem_insert.mp hcc with rfl | hcc
          · exact (dis b hmem).symm
          · exact hd hmem hcc hbc
      have := hmax _ hin
      rw [Finset.card_insert_of_notMem hn] at this
      omega
    let group := fun x : α => F.filter fun a => x ∈ a
    have cover : F ⊆ V.biUnion group := by
      intro a hA
      obtain ⟨x,hx, hxa⟩ := hit a hA
      exact Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_filter.mpr ⟨hA,hxa⟩⟩
    obtain ⟨x, _, hx⟩ : ∃ x ∈ V, l.factorial * (p-1)^l < (group x).card := by
      by_contra! hh
      have hc := calc
        F.card ≤ (V.biUnion group).card := Finset.card_le_card cover
        _ ≤ ∑ x ∈ V, (group x).card := Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ V, l.factorial * (p-1)^l := Finset.sum_le_sum hh
        _ ≤ ((l+1)*(p-1)) * (l.factorial * (p-1)^l) := by simpa using Nat.mul_le_mul_right (l.factorial * (p-1)^l) hv
      rw [Nat.factorial_succ, pow_succ] at h
      nlinarith only [h, hc]
    let G := (group x).image (fun a => a.erase x)
    have hinj : Set.InjOn (fun a : Finset α => a.erase x) ↑(group x) := by
      intro a hA b hB he
      simpa [Finset.insert_erase (Finset.mem_filter.mp hA).2,
        Finset.insert_erase (Finset.mem_filter.mp hB).2] using congrArg (insert x) he
    have liftG {a : Finset α} (hm : a ∈ G) : insert x a ∈ F ∧ x ∉ a := by
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨hbf,hxb⟩ := Finset.mem_filter.mp hb
      simp [Finset.insert_erase hxb,hbf]
    have huc (a : Finset α) (hm : a ∈ G) : a.card ≤ l := by
      obtain ⟨h1,h2⟩ := liftG hm
      have := hu _ h1
      rw [Finset.card_insert_of_notMem h2] at this
      omega
    have hac (a : Finset α) (hA : a ∈ G) (b : Finset α) (hb : b ∈ G) (hs : a ⊆ b) : a = b := by
      have he := ha _ (liftG hA).1 _ (liftG hb).1 (Finset.insert_subset_insert _ hs)
      simpa [(liftG hA).2,(liftG hb).2] using congrArg (fun s : Finset α => s.erase x) he
    obtain ⟨P,hP,hPc,C,hC,hI⟩ := ih G huc hac (by rwa [Finset.card_image_of_injOn hinj])
    refine ⟨P.image (insert x), ?_, ?_, insert x C, ?_, ?_⟩
    · intro a hm
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hm
      exact (liftG (hP hb)).1
    · rw [Finset.card_image_of_injOn, hPc]
      intro a hA b hb he
      simpa [(liftG (hP hA)).2,(liftG (hP hb)).2] using congrArg (fun s : Finset α => s.erase x) he
    · intro a hm
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hm
      exact Finset.insert_subset_insert _ (hC b hb)
    · intro a hA b hb hab
      obtain ⟨a',ha',rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨b',hb',rfl⟩ := Finset.mem_image.mp hb
      rw [← hI a' ha' b' hb' (fun he => hab (he ▸ rfl))]
      ext z
      simp
      tauto


private def wt {X : Type} (w : X → ℝ) (A : Finset X) := ∑ x ∈ A, w x

private theorem wt_mono {X : Type} {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) {A B : Finset X}
    (h : A ⊆ B) : wt w A ≤ wt w B :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun x _ _ => hw x)

private theorem wt_union {X : Type} [DecidableEq X] {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (A B : Finset X) :
    wt w (A ∪ B) ≤ wt w A + wt w B := by
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := w)
  have hn : 0 ≤ ∑ x ∈ A ∩ B, w x := Finset.sum_nonneg (fun x _ => hw x)
  unfold wt
  linarith

private def up {α : Type} [DecidableEq α] (F : Finset (Finset α)) (K : Finset α) :=
  ∃ a ∈ F, a ⊆ K

private theorem shrink {α X : Type} [DecidableEq α] [DecidableEq X]
    (l p : ℕ) (hp : 2 ≤ p) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (H : Finset α → Finset X) (hH : ∀ a b : Finset α, a ⊆ b → H b ⊆ H a)
    (r : ℝ) (hr : 0 ≤ r)
    (hf : ∀ P : Finset (Finset α), P.card = p → (∀ a ∈ P, a.card ≤ l) →
      ∀ C, (∀ a ∈ P, C ⊆ a) → (∀ a ∈ P, ∀ b ∈ P, a ≠ b → a ∩ b = C) →
        wt w (H C \ P.biUnion H) ≤ r)
    (F : Finset (Finset α)) (hu : ∀ a ∈ F, a.card ≤ l) :
    ∃ G : Finset (Finset α), G.card ≤ l.factorial * (p-1)^l ∧
      (∀ a ∈ G, a.card ≤ l) ∧ (∀ K, up F K → up G K) ∧
      wt w (G.biUnion H \ F.biUnion H) ≤ F.card * r := by
  classical
  by_cases hs : F.card ≤ l.factorial * (p-1)^l
  · refine ⟨F, hs, hu, fun _ h => h, ?_⟩
    simp [wt, mul_nonneg, hr]
  have step (G : Finset (Finset α)) (hcard : G.card < F.card)
      (hgu : ∀ a ∈ G, a.card ≤ l) (hup : ∀ K, up F K → up G K)
      (herr : wt w (G.biUnion H \ F.biUnion H) ≤ r) :
      ∃ A : Finset (Finset α), A.card ≤ l.factorial * (p-1)^l ∧
        (∀ a ∈ A, a.card ≤ l) ∧ (∀ K, up F K → up A K) ∧
        wt w (A.biUnion H \ F.biUnion H) ≤ F.card * r := by
    obtain ⟨A, hc, hA, hpA, heA⟩ := shrink l p hp w hw H hH r hr hf G hgu
    refine ⟨A, hc, hA, fun K h => hpA K (hup K h), ?_⟩
    apply le_trans (wt_mono hw (B := (A.biUnion H \ G.biUnion H) ∪ (G.biUnion H \ F.biUnion H)) ?_)
    · exact (wt_union hw _ _).trans ((add_le_add heA herr).trans (by
        have ht : (G.card : ℝ) + 1 ≤ F.card := by exact_mod_cast hcard
        nlinarith [mul_le_mul_of_nonneg_right ht hr]))
    · intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_union] at hx ⊢
      tauto
  by_cases ha : ∀ a ∈ F, ∀ b ∈ F, a ⊆ b → a = b
  · obtain ⟨P,hP,hpc,C,hC,hI⟩ := large_flower l p hp F hu ha (by omega)
    have hpne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a,haP⟩ := hpne
    apply step (insert C (F \ P))
    · have hc := Finset.card_insert_le C (F \ P)
      rw [Finset.card_sdiff_of_subset hP] at hc
      have := Finset.card_le_card hP
      omega
    · intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact (Finset.card_le_card (hC a haP)).trans (hu a (hP haP))
      · exact hu _ (Finset.mem_sdiff.mp hb).1
    · rintro K ⟨b,hb,hbk⟩
      by_cases hbp : b ∈ P
      · exact ⟨C,Finset.mem_insert_self ..,(hC b hbp).trans hbk⟩
      · exact ⟨b,Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hb,hbp⟩),hbk⟩
    · apply le_trans (wt_mono hw (B := H C \ P.biUnion H) ?_)
      · exact hf P hpc (fun b hb => hu _ (hP hb)) C hC hI
      · intro x hx
        obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp hx
        obtain ⟨b,hb,hxb⟩ := Finset.mem_biUnion.mp hm
        refine Finset.mem_sdiff.mpr ⟨?_, fun h => ?_⟩
        · rcases Finset.mem_insert.mp hb with rfl | hb
          · exact hxb
          · exact (hn (Finset.mem_biUnion.mpr ⟨b,(Finset.mem_sdiff.mp hb).1,hxb⟩)).elim
        · obtain ⟨a,ha,hxa⟩ := Finset.mem_biUnion.mp h
          exact hn (Finset.mem_biUnion.mpr ⟨a,hP ha,hxa⟩)
  · push Not at ha
    obtain ⟨a,ha,b,hb,hab,hn⟩ := ha
    apply step (F.erase b) (Finset.card_erase_lt_of_mem hb) (fun c hc => hu c (Finset.mem_of_mem_erase hc))
    · rintro K ⟨c,hc,hck⟩
      by_cases he : c = b
      · exact ⟨a,Finset.mem_erase.mpr ⟨hn,ha⟩,hab.trans (he ▸ hck)⟩
      · exact ⟨c,Finset.mem_erase.mpr ⟨he,hc⟩,hck⟩
    · have he : (F.erase b).biUnion H ⊆ F.biUnion H := Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.erase_subset ..)
      simp [Finset.sdiff_eq_empty_iff_subset.mpr he, wt,hr]
termination_by F.card


private abbrev Edge (N : ℕ) := ↥((Finset.univ : Finset (Fin N)).powersetCard 2)
private abbrev Bits (N : ℕ) := Fin (N * (N-1) / 2)
private abbrev Graph (N : ℕ) := Bits N → Bool
private abbrev Vert (N : ℕ) := Finset (Fin N)

private def idx {N : ℕ} (i j : Fin N) := j.val.choose 2 + i.val

private def code {N : ℕ} (s : Vert N) :=
  if h : s.Nonempty then idx (s.min' h) (s.max' h) else 0

private theorem sorted {N : ℕ} (e : Edge N) : ∃ i j : Fin N, i < j ∧ e.val = {i,j} := by
  obtain ⟨i,j,hij,he⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp e.property).2
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨i,j,h,he⟩
  · exact ⟨j,i,h,he.trans (Finset.pair_comm ..)⟩

private theorem code_pair {N : ℕ} {i j : Fin N} (hij : i < j) : code {i,j} = idx i j := by
  simp [code, Finset.min'_insert i {j} (by simp), Finset.max'_insert i {j} (by simp),
    min_eq_left hij.le, max_eq_right hij.le]

private theorem idx_lt {N : ℕ} {i j : Fin N} (hij : i < j) : idx i j < (j.val+1).choose 2 := by
  have h := Nat.choose_succ_succ j.val 1
  simp [idx, Nat.choose_one_right] at *
  omega

private def encode {N : ℕ} (e : Edge N) : Bits N :=
  ⟨code e.val, by
    obtain ⟨i,j,h,he⟩ := sorted e
    rw [he,code_pair h,← Nat.choose_two_right]
    exact (idx_lt h).trans_le (Nat.choose_le_choose _ j.isLt)⟩

private noncomputable def numbering (N : ℕ) : Edge N ≃ Bits N :=
  Equiv.ofBijective encode ((Fintype.bijective_iff_injective_and_card _).2 ⟨by
    intro a b hab
    obtain ⟨i,j,hij,ha⟩ := sorted a
    obtain ⟨u,v,huv,hb⟩ := sorted b
    have he := congrArg Fin.val hab
    change code a.val = code b.val at he
    rw [ha,hb,code_pair hij,code_pair huv] at he
    have hjv : j = v := by
      rcases lt_trichotomy j v with h | h | h
      · have hl := (idx_lt hij).trans_le (Nat.choose_le_choose 2 (show j.val+1 ≤ v.val from h))
        unfold idx at *
        omega
      · exact h
      · have hl := (idx_lt huv).trans_le (Nat.choose_le_choose 2 (show v.val+1 ≤ j.val from h))
        unfold idx at *
        omega
    subst v
    have hiu : i = u := Fin.ext (Nat.add_left_cancel he)
    exact Subtype.ext (ha.trans (hiu ▸ hb.symm)), by simp [Nat.choose_two_right]⟩)

private noncomputable def clique {N : ℕ} (s : Vert N) : Finset (Graph N) :=
  Finset.univ.filter (fun x => ∀ e : Edge N, e.val ⊆ s → x (numbering N e) = true)

private theorem clique_antitone {N : ℕ} (a b : Vert N) (h : a ⊆ b) : clique b ⊆ clique a :=
  fun _ hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e he => (Finset.mem_filter.mp hx).2 e (he.trans h)⟩

private theorem clique_iff {N : ℕ} (s : Vert N) (x : Graph N) : x ∈ clique s ↔
    ∀ i ∈ s, ∀ j ∈ s, i.val < j.val →
      (List.ofFn x).getD (j.val * (j.val-1) / 2 + i.val) false = true := by
  simp only [clique, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h i hi j hj hij
    let e : Edge N := ⟨{i,j}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,Finset.card_pair (ne_of_lt (show i < j from hij))⟩⟩
    have he := h e (Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj))
    have hc : (numbering N e).val = j.val * (j.val-1) / 2 + i.val := by
      change code {i,j} = _
      rw [code_pair hij,idx,Nat.choose_two_right]
    simpa [← hc,List.getD_eq_getElem?_getD] using he
  · intro h e hs
    obtain ⟨i,j,hij,he⟩ := sorted e
    rw [he] at hs
    have hx := h i (hs (by simp)) j (hs (by simp)) hij
    have hc : (numbering N e).val = j.val * (j.val-1) / 2 + i.val := by
      change code e.val = _
      rw [he,code_pair hij,idx,Nat.choose_two_right]
    simpa [← hc,List.getD_eq_getElem?_getD] using hx

private noncomputable def planted {N : ℕ} (K : Vert N) : Graph N :=
  fun b => decide (((numbering N).symm b).val ⊆ K)

private theorem planted_mem {N : ℕ} (K : Vert N) : planted K ∈ clique K := by
  simp [clique,planted]

private theorem count_large {N k l : ℕ} (a : Vert N) (ha : l < a.card) :
    (((Finset.univ : Vert N).powersetCard k).filter fun K => a ⊆ K).card ≤
      (N-l-1).choose (k-l-1) := by
  obtain ⟨b,hba,hbc⟩ := Finset.exists_subset_card_eq (show l+1 ≤ a.card from ha)
  let s := ((Finset.univ : Vert N) \ b).powersetCard (k-l-1)
  have hc : s.card = (N-l-1).choose (k-l-1) := by
    simp [s,Finset.card_sdiff_of_subset (Finset.subset_univ b),hbc,Nat.sub_sub]
  rw [← hc]
  apply Finset.card_le_card_of_injOn (fun K => K \ b)
  · intro K hK
    obtain ⟨hm,hs⟩ := Finset.mem_filter.mp hK
    refine Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) (by rfl), ?_⟩
    rw [Finset.card_sdiff_of_subset (hba.trans hs),(Finset.mem_powersetCard.mp hm).2,hbc]
    omega
  · intro K hK L hL he
    have hbK := hba.trans (Finset.mem_filter.mp hK).2
    have hbL := hba.trans (Finset.mem_filter.mp hL).2
    simpa [Finset.sdiff_union_of_subset hbK, Finset.sdiff_union_of_subset hbL] using congrArg (fun t : Vert N => t ∪ b) he


private abbrev bound (l p : ℕ) := l.factorial * (p-1)^l
private abbrev Ks (N k : ℕ) := (Finset.univ : Vert N).powersetCard k
private abbrev fam (N : ℕ) := Finset (Vert N)
private def good {N : ℕ} (l p : ℕ) (A : fam N) := A.card ≤ bound l p ∧ ∀ a ∈ A, a.card ≤ l
private def mix (t : Bool) (a b : Prop) := if t then a ∧ b else a ∨ b
private noncomputable def cap {N : ℕ} (A : fam N) := A.biUnion clique

private def compressible {N : ℕ} (l p : ℕ) (w : Graph N → ℝ) (r : ℝ) :=
  ∀ F : fam N, (∀ a ∈ F, a.card ≤ l) → ∃ G : fam N, good l p G ∧
    (∀ K, up F K → up G K) ∧ wt w (cap G \ cap F) ≤ F.card * r

private theorem bound_two (l p : ℕ) (hl : 2 ≤ l) (hp : 2 ≤ p) : 2 ≤ bound l p := by
  have hf := Nat.factorial_le (show 2 ≤ l from hl)
  have ht := Nat.pow_pos (show 0 < p-1 by omega) (n := l)
  norm_num at hf
  unfold bound
  nlinarith

private theorem binary {N k l p : ℕ} (hl : 2 ≤ l) (hp : 2 ≤ p)
    {w : Graph N → ℝ} {r : ℝ} (hr : 0 ≤ r) (hc : compressible l p w r)
    (A B : fam N) (hA : good l p A) (hB : good l p B) (t : Bool) :
    ∃ G : fam N, ∃ E : fam N, ∃ Z : Finset (Graph N), good l p G ∧
      E.card ≤ bound l p ^ 2 * (N-l-1).choose (k-l-1) ∧ wt w Z ≤ (bound l p : ℝ)^2 * r ∧
      (∀ K ∈ Ks N k, K ∉ E → mix t (up A K) (up B K) → up G K) ∧
      (∀ x ∉ Z, x ∈ cap G → mix t (x ∈ cap A) (x ∈ cap B)) := by
  classical
  let F : fam N := if t then (A ×ˢ B).image (fun ab => ab.1 ∪ ab.2) else A ∪ B
  have hFc : F.card ≤ bound l p ^ 2 := by
    have hm := bound_two l p hl hp
    cases t
    · simp only [F, Bool.false_eq_true, ite_false]
      have := Finset.card_union_le A B
      have h1 := hA.1
      have h2 := hB.1
      nlinarith only [this,h1,h2,Nat.mul_le_mul_right (bound l p) hm]
    · simp only [F, ite_true]
      exact Finset.card_image_le.trans (by rw [Finset.card_product,pow_two]; exact Nat.mul_le_mul hA.1 hB.1)
  let small := F.filter (fun a => a.card ≤ l)
  let big := F.filter (fun a => l < a.card)
  let E := big.biUnion (fun a => (Ks N k).filter (fun K => a ⊆ K))
  have he : E.card ≤ bound l p ^ 2 * (N-l-1).choose (k-l-1) := calc
    E.card ≤ _ := Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ big, (N-l-1).choose (k-l-1) := Finset.sum_le_sum fun a ha =>
      count_large a (Finset.mem_filter.mp ha).2
    _ ≤ _ := by simp only [Finset.sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ ((Finset.card_filter_le ..).trans hFc)
  obtain ⟨G,hG,hup,herr⟩ := hc small (fun _ ha => (Finset.mem_filter.mp ha).2)
  refine ⟨G,E,cap G \ cap small,hG,he, herr.trans (mul_le_mul_of_nonneg_right ?_ hr), ?_, ?_⟩
  · exact_mod_cast (Finset.card_filter_le ..).trans hFc
  · intro K hK hn hm
    have hh : up F K := by
      cases t
      · rcases (show up A K ∨ up B K from hm) with ⟨a,ha,hs⟩ | ⟨a,ha,hs⟩
        · exact ⟨a,Finset.mem_union_left _ ha,hs⟩
        · exact ⟨a,Finset.mem_union_right _ ha,hs⟩
      · obtain ⟨⟨a,ha,hsa⟩,b,hb,hsb⟩ := (show up A K ∧ up B K from hm)
        exact ⟨a ∪ b,Finset.mem_image.mpr ⟨(a,b), Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩,Finset.union_subset hsa hsb⟩
    obtain ⟨a,ha,hs⟩ := hh
    apply hup K
    refine ⟨a,Finset.mem_filter.mpr ⟨ha,?_⟩,hs⟩
    by_contra! h
    exact hn (Finset.mem_biUnion.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,h⟩,Finset.mem_filter.mpr ⟨hK,hs⟩⟩)
  · intro x hZ hx
    have hm : x ∈ cap small := by simpa [hx] using hZ
    obtain ⟨a,ha,hxa⟩ := Finset.mem_biUnion.mp hm
    have haF := (Finset.mem_filter.mp ha).1
    cases t
    · rcases Finset.mem_union.mp haF with hb | hb
      · exact Or.inl (Finset.mem_biUnion.mpr ⟨a,hb,hxa⟩)
      · exact Or.inr (Finset.mem_biUnion.mpr ⟨a,hb,hxa⟩)
    · obtain ⟨⟨b,c⟩,hbc,rfl⟩ := Finset.mem_image.mp haF
      obtain ⟨hb,hc'⟩ := Finset.mem_product.mp hbc
      exact ⟨Finset.mem_biUnion.mpr ⟨b,hb,clique_antitone _ _ Finset.subset_union_left hxa⟩,
        Finset.mem_biUnion.mpr ⟨c,hc',clique_antitone _ _ Finset.subset_union_right hxa⟩⟩

open CircuitLowerBounds

private def gateVal (g : Gate) (v : ℕ → Bool) := g.op.eval (g.inputs.map v)

private theorem gate_approx {N k l p : ℕ} (hl : 2 ≤ l) (hp : 2 ≤ p)
    {w : Graph N → ℝ} {r : ℝ} (hr : 0 ≤ r) (hc : compressible l p w r)
    (W : ℕ → fam N) (hW : ∀ i, good l p (W i)) (g : Gate)
    (hg : (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) :
    ∃ G : fam N, ∃ E : fam N, ∃ Z : Finset (Graph N), good l p G ∧
      E.card ≤ bound l p ^ 2 * (N-l-1).choose (k-l-1) ∧ wt w Z ≤ (bound l p : ℝ)^2 * r ∧
      (∀ K ∈ Ks N k, K ∉ E → ∀ v, (∀ i, v i = true → up (W i) K) → gateVal g v = true → up G K) ∧
      (∀ x ∉ Z, ∀ v, (∀ i, x ∈ cap (W i) → v i = true) → x ∈ cap G → gateVal g v = true) := by
  classical
  have hz : wt w ∅ ≤ (bound l p : ℝ)^2 * r := by simp only [wt,Finset.sum_empty]; positivity
  obtain ⟨op,ins⟩ := g
  obtain ⟨hop,hlen⟩ := hg
  change op = _ ∨ op = _ at hop
  change ins.length ≤ 2 at hlen
  cases ins with
  | nil =>
    rcases hop with rfl | rfl
    · refine ⟨{∅},∅,∅,⟨by simp; have := bound_two l p hl hp; omega,by simp⟩,by simp,hz,?_,?_⟩
      · intro K _ _ _ _ _
        exact ⟨∅,by simp,Finset.empty_subset _⟩
      · simp [gateVal,GateOp.eval]
    · refine ⟨∅,∅,∅,⟨by simp,by simp⟩,by simp,hz,?_,?_⟩ <;> simp [gateVal,GateOp.eval,cap]
  | cons i ins =>
    cases ins with
    | nil =>
      refine ⟨W i,∅,∅,hW i,by simp,hz,?_,?_⟩
      · intro K _ _ v hv h
        apply hv i
        rcases hop with rfl | rfl <;> simpa [gateVal,GateOp.eval] using h
      · intro x _ v hv h
        rcases hop with rfl | rfl <;> simpa [gateVal,GateOp.eval] using hv i h
    | cons j ins =>
      have he : ins = [] := by simpa using hlen
      subst ins
      let t := decide (op = GateOp.and)
      obtain ⟨G,E,Z,hG,hE,hZ,hpos,hneg⟩ := binary (k := k) hl hp hr hc (W i) (W j) (hW i) (hW j) t
      refine ⟨G,E,Z,hG,hE,hZ,?_,?_⟩
      · intro K hK hn v hv h
        apply hpos K hK hn
        rcases hop with rfl | rfl <;> simp [t,mix,gateVal,GateOp.eval] at h ⊢ <;> aesop
      · intro x hn v hv h
        have hh := hneg x hn h
        rcases hop with rfl | rfl <;> simp [t,mix,gateVal,GateOp.eval] at hh ⊢ <;> aesop


private def tick (v : List Bool) (g : Gate) := v ++ [gateVal g (fun i => v.getD i false)]

private def run {N : ℕ} (gs : List Gate) (x : Graph N) := gs.foldl tick (List.ofFn x)

private theorem run_len {N : ℕ} (gs : List Gate) (x : Graph N) :
    (run gs x).length = N*(N-1)/2 + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [run]
  | append_singleton gs g ih => simpa [run,List.foldl_append,tick,Nat.add_assoc] using (show (run gs x).length + 1 = N*(N-1)/2 + gs.length + 1 from congrArg (· + 1) ih)

private theorem read_tick (v : List Bool) (g : Gate) (i : ℕ) :
    (tick v g).getD i false = if i = v.length then gateVal g (fun j => v.getD j false) else v.getD i false := by
  by_cases h : i < v.length
  · rw [tick,List.getD_append _ _ _ _ h,ite_eq_right (by omega)]
  · simp only [tick,List.getD_eq_getElem?_getD,List.getElem?_append,ite_eq_right h,List.getElem?_eq_none (by omega : v.length ≤ i)]
    by_cases he : i = v.length
    · simp [he]
    · have hpos : 0 < i - v.length := by omega
      cases hn : i - v.length with
      | zero => omega
      | succ j => simp [he]

private theorem circuit_approx {N k l p : ℕ} (hl : 2 ≤ l) (hp : 2 ≤ p)
    {w : Graph N → ℝ} (hw : ∀ x, 0 ≤ w x) {r : ℝ} (hr : 0 ≤ r) (hc : compressible l p w r)
    (gs : List Gate) (hg : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) :
    ∃ W : ℕ → fam N, ∃ E : fam N, ∃ Z : Finset (Graph N), (∀ i, good l p (W i)) ∧
      E.card ≤ gs.length * (bound l p ^ 2 * (N-l-1).choose (k-l-1)) ∧
      wt w Z ≤ gs.length * ((bound l p : ℝ)^2 * r) ∧
      (∀ K ∈ Ks N k, K ∉ E → ∀ i, (run gs (planted K)).getD i false = true → up (W i) K) ∧
      (∀ x ∉ Z, ∀ i, x ∈ cap (W i) → (run gs x).getD i false = true) := by
  classical
  induction gs using List.reverseRecOn with
  | nil =>
    let W (i : ℕ) : fam N := if h : i < N*(N-1)/2 then {((numbering N).symm ⟨i,h⟩).val} else ∅
    refine ⟨W,∅,∅,?_,by simp,by simp [wt],?_,?_⟩
    · intro i
      dsimp [W]
      split
      next h =>
        have he := (Finset.mem_powersetCard.mp ((numbering N).symm ⟨i,h⟩).property).2
        exact ⟨by simp; have := bound_two l p hl hp; omega,by simpa [he] using hl⟩
      next => exact ⟨by simp,by simp⟩
    · intro K _ _ i
      simp only [run,List.foldl_nil,List.getD_eq_getElem?_getD,List.getElem?_ofFn,W]
      split
      · simp [planted,up]
      · simp
    · intro x _ i
      simp only [run,List.foldl_nil,List.getD_eq_getElem?_getD,List.getElem?_ofFn,W]
      split
      next h =>
        intro hx
        have hm : x ∈ clique ((numbering N).symm ⟨i,h⟩).val := by simpa [cap] using hx
        simpa using (Finset.mem_filter.mp hm).2 ((numbering N).symm ⟨i,h⟩) (by rfl)
      next => simp [cap]
  | append_singleton gs g ih =>
    obtain ⟨W,E,Z,hW,hE,hZ,hP,hN⟩ := ih (fun a ha => hg a (by simp [ha]))
    obtain ⟨G,E',Z',hG,hE',hZ',hP',hN'⟩ := gate_approx (k := k) hl hp hr hc W hW g (hg g (by simp))
    let W' (i : ℕ) := if i = N*(N-1)/2 + gs.length then G else W i
    refine ⟨W',E ∪ E',Z ∪ Z',?_,?_,?_,?_,?_⟩
    · intro i
      dsimp [W']
      split <;> first | exact hG | exact hW i
    · exact (Finset.card_union_le ..).trans (by simpa [Nat.add_mul] using Nat.add_le_add hE hE')
    · exact (wt_union hw _ _).trans (by simpa [add_mul] using add_le_add hZ hZ')
    · intro K hK hn i
      have hKE : K ∉ E := fun he => hn (Finset.mem_union_left _ he)
      have hKE' : K ∉ E' := fun he => hn (Finset.mem_union_right _ he)
      have hrun : run (gs ++ [g]) (planted K) = tick (run gs (planted K)) g := by simp [run,List.foldl_append]
      rw [hrun]
      simp only [read_tick,run_len,W']
      split
      · exact hP' K hK hKE' _ (hP K hK hKE)
      · exact hP K hK hKE i
    · intro x hn i
      have hxZ : x ∉ Z := fun he => hn (Finset.mem_union_left _ he)
      have hxZ' : x ∉ Z' := fun he => hn (Finset.mem_union_right _ he)
      change x ∈ cap (W' i) → (run (gs ++ [g]) x).getD i false = true
      have hrun : run (gs ++ [g]) x = tick (run gs x) g := by simp [run,List.foldl_append]
      rw [hrun]
      simp only [read_tick,run_len,W']
      split
      · exact hN' x hxZ' _ (hN x hxZ)
      · exact hN x hxZ i


private theorem finish {N k l p : ℕ} {ε τ : ℝ} (hl : 2 ≤ l) (hp : 2 ≤ p)
    {w : Graph N → ℝ} (hw : ∀ x, 0 ≤ w x) (hr : 0 ≤ ε^p)
    (hsmall : ∀ a : Vert N, a.card ≤ l → 1-ε ≤ wt w (clique a))
    (hf : ∀ P : fam N, P.card = p → (∀ a ∈ P, a.card ≤ l) →
      ∀ C, (∀ a ∈ P, C ⊆ a) → (∀ a ∈ P, ∀ b ∈ P, a ≠ b → a ∩ b = C) →
        wt w (clique C \ P.biUnion clique) ≤ ε^p)
    (D : Circuit) (hm : MetaComplexity.Monotone2 D)
    (hyes : ∀ K ∈ Ks N k, D.eval (List.ofFn (planted K)) = true)
    (hwt : wt w (Finset.univ.filter (fun x => D.eval (List.ofFn x) = true)) ≤ τ) :
    min (((N.choose k : ℕ) : ℝ) / ((bound l p : ℝ)^2 * ((N-l-1).choose (k-l-1) : ℝ)))
        ((1-ε-τ) / ((bound l p : ℝ)^2 * ε^p)) ≤ (D.size : ℝ) := by
  classical
  have hc : compressible l p w (ε^p) := by
    intro F hu
    obtain ⟨G,hG,hgu,hup,he⟩ := shrink l p hp w hw clique clique_antitone _ hr hf F hu
    exact ⟨G,⟨hG,hgu⟩,hup,he⟩
  obtain ⟨W,E,Z,hW,hE,hZ,hP,hN⟩ := circuit_approx (k := k) hl hp hw hr hc D.gates hm
  have hb : 0 < (bound l p : ℝ) := by exact_mod_cast (show 0 < bound l p from lt_of_lt_of_le (by decide : 0 < 2) (bound_two l p hl hp))
  by_cases hne : (W D.output).Nonempty
  · apply le_trans (min_le_right ..)
    by_cases hz : ε^p = 0
    · simp [hz]
    · apply (div_le_iff₀ (mul_pos (sq_pos_of_pos hb) (lt_of_le_of_ne hr (Ne.symm hz)))).2
      obtain ⟨a,ha⟩ := hne
      have hs : clique a ⊆ (Finset.univ.filter (fun x => D.eval (List.ofFn x) = true)) ∪ Z := by
        intro x hx
        by_cases he : x ∈ Z
        · exact Finset.mem_union_right _ he
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hN x he _ (Finset.mem_biUnion.mpr ⟨a,ha,hx⟩)⟩)
      have he := (hsmall a ((hW _).2 _ ha)).trans ((wt_mono hw hs).trans ((wt_union hw _ _).trans (add_le_add hwt hZ)))
      change _ ≤ (D.gates.length : ℝ) * _ 
      linarith
  · apply le_trans (min_le_left ..)
    by_cases hz : (N-l-1).choose (k-l-1) = 0
    · simp [hz]
    · apply (div_le_iff₀ (mul_pos (sq_pos_of_pos hb) (by exact_mod_cast Nat.pos_of_ne_zero hz))).2
      have hs : Ks N k ⊆ E := by
        intro K hK
        by_contra hn
        obtain ⟨a,ha,_⟩ := hP K hK hn D.output (hyes K hK)
        exact hne ⟨a,ha⟩
      have he := (Finset.card_le_card hs).trans hE
      simp only [Ks, Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin] at he
      exact_mod_cast he


private def mass {N : ℕ} (δ : ℝ) (x : Graph N) :=
  ∏ b, if x b = true then 1-δ else δ

private theorem mass_nn {N : ℕ} {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1) (x : Graph N) :
    0 ≤ mass δ x := by
  apply Finset.prod_nonneg
  intro i _
  split <;> linarith

private def avoid {N : ℕ} (I : Finset (Bits N)) : Finset (Graph N) :=
  Finset.univ.filter (fun x => ∀ i ∈ I, x i = false)

private theorem avoid_mass {N : ℕ} (δ : ℝ) (I : Finset (Bits N)) :
    wt (mass δ) (avoid I) = δ^I.card := by
  classical
  unfold wt avoid mass
  rw [Finset.sum_filter]
  let f (i : Bits N) (b : Bool) := if i ∈ I ∧ b = true then 0 else if b = true then 1-δ else δ
  have he (x : Graph N) : (if ∀ i ∈ I, x i = false then ∏ i, (if x i = true then 1-δ else δ) else 0) =
      ∏ i, f i (x i) := by
    split
    next h =>
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ I
      · simp [f,hi,h i hi]
      · simp [f,hi]
    next h =>
      push Not at h
      obtain ⟨i,hi,hx⟩ := h
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp_all [f])).symm
  simp_rw [he]
  rw [← Fintype.prod_sum]
  have hf (i : Bits N) : (∑ b : Bool, f i b) = if i ∈ I then δ else 1 := by
    by_cases hi : i ∈ I <;> simp [f,hi]
  simp_rw [hf]
  rw [Finset.prod_ite_mem]
  simp

private theorem wt_biUnion {α X : Type} [DecidableEq X] {w : X → ℝ} (hw : ∀ x, 0 ≤ w x)
    (P : Finset α) (f : α → Finset X) :
    wt w (P.biUnion f) ≤ ∑ a ∈ P, wt w (f a) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp [wt]
  | @insert a P ha ih =>
    rw [Finset.biUnion_insert,Finset.sum_insert ha]
    exact (wt_union hw _ _).trans (add_le_add (le_refl _) ih)

private noncomputable def edges {N : ℕ} (a : Vert N) : Finset (Bits N) :=
  Finset.univ.filter (fun b => ((numbering N).symm b).val ⊆ a)

private theorem edges_card {N : ℕ} (a : Vert N) : (edges a).card ≤ a.card.choose 2 := by
  rw [← Finset.card_powersetCard 2 a]
  apply Finset.card_le_card_of_injOn (fun b => ((numbering N).symm b).val)
  · intro b hb
    exact Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp hb).2,
      (Finset.mem_powersetCard.mp ((numbering N).symm b).property).2⟩
  · intro i _ j _ he
    exact (numbering N).symm.injective (Subtype.ext he)

private theorem missing {N : ℕ} {x : Graph N} {a : Vert N} (h : x ∉ clique a) :
    ∃ b ∈ edges a, x b = false := by
  simp only [clique, Finset.mem_filter,Finset.mem_univ,true_and] at h
  push Not at h
  obtain ⟨e,he,hx⟩ := h
  exact ⟨numbering N e, by simpa [edges] using he, by simpa using hx⟩

private theorem single_mass {N l : ℕ} {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1) (a : Vert N) (ha : a.card ≤ l) :
    1 - (l.choose 2 : ℝ)*δ ≤ wt (mass δ) (clique a) := by
  classical
  let Z := (edges a).biUnion (fun b => avoid {b})
  have hc : (Finset.univ : Finset (Graph N)) ⊆ clique a ∪ Z := by
    intro x _
    by_cases hx : x ∈ clique a
    · exact Finset.mem_union_left _ hx
    · obtain ⟨b,hb,he⟩ := missing hx
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨b,hb,by simpa [avoid] using he⟩)
  have hZ : wt (mass δ) Z ≤ (l.choose 2 : ℝ)*δ := calc
    _ ≤ _ := wt_biUnion (mass_nn hd hd') _ _
    _ = ((edges a).card : ℝ)*δ := by simp [avoid_mass]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (edges_card a).trans (Nat.choose_le_choose 2 ha)) hd
  have htotal := avoid_mass (N := N) δ ∅
  simp only [avoid,Finset.notMem_empty,IsEmpty.forall_iff,implies_true,Finset.filter_true_of_mem,
    Finset.card_empty,pow_zero] at htotal
  have he := (wt_mono (mass_nn hd hd') hc).trans (wt_union (mass_nn hd hd') _ _)
  linarith

private def failures {N : ℕ} (P : fam N) (B : Vert N → Finset (Bits N)) (I : Finset (Bits N)) :=
  (avoid I).filter (fun x => ∀ a ∈ P, ∃ b ∈ B a, x b = false)

private theorem fail_bound {N d : ℕ} {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (P : fam N) (B : Vert N → Finset (Bits N)) (hB : ∀ a ∈ P, (B a).card ≤ d)
    (hdis : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → Disjoint (B a) (B b))
    (I : Finset (Bits N)) (hi : ∀ a ∈ P, Disjoint (B a) I) :
    wt (mass δ) (failures P B I) ≤ δ^I.card * ((d : ℝ)*δ)^P.card := by
  classical
  induction P using Finset.induction_on generalizing I with
  | empty => simp [failures,avoid_mass]
  | @insert a P ha ih =>
    have hs : failures (insert a P) B I ⊆ (B a).biUnion (fun b => failures P B (insert b I)) := by
      intro x hx
      obtain ⟨hxI,hxP⟩ := Finset.mem_filter.mp hx
      obtain ⟨b,hb,hxb⟩ := hxP _ (Finset.mem_insert_self ..)
      refine Finset.mem_biUnion.mpr ⟨b,hb,Finset.mem_filter.mpr ⟨?_,fun c hc => hxP c (Finset.mem_insert_of_mem hc)⟩⟩
      simpa [avoid,hxb] using hxI
    apply le_trans (wt_mono (mass_nn hd hd') hs)
    apply le_trans (wt_biUnion (mass_nn hd hd') _ _)
    calc
      _ ≤ ∑ _b ∈ B a, δ^(I.card+1) * ((d : ℝ)*δ)^P.card := by
        apply Finset.sum_le_sum
        intro b hb
        have hn := Finset.disjoint_left.mp (hi a (Finset.mem_insert_self ..)) hb
        rw [← Finset.card_insert_of_notMem hn]
        apply ih (fun c hc => hB c (Finset.mem_insert_of_mem hc))
          (fun c hc e he => hdis c (Finset.mem_insert_of_mem hc) e (Finset.mem_insert_of_mem he))
        intro c hc
        apply Finset.disjoint_left.mpr
        intro z hz hz'
        rcases Finset.mem_insert.mp hz' with rfl | hz'
        · exact Finset.disjoint_left.mp (hdis a (Finset.mem_insert_self ..) c (Finset.mem_insert_of_mem hc)
            (fun he => ha (he ▸ hc))) hb hz
        · exact Finset.disjoint_left.mp (hi c (Finset.mem_insert_of_mem hc)) hz hz'
      _ ≤ (d : ℝ) * (δ^(I.card+1) * ((d : ℝ)*δ)^P.card) := by
        simp only [Finset.sum_const,nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right (by exact_mod_cast hB a (Finset.mem_insert_self ..))
        positivity
      _ = _ := by rw [Finset.card_insert_of_notMem ha,pow_succ,pow_succ]; ring

private theorem petal_mass {N l p : ℕ} {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (P : fam N) (hpc : P.card = p) (hu : ∀ a ∈ P, a.card ≤ l)
    (C : Vert N) (_ : ∀ a ∈ P, C ⊆ a)
    (hI : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → a ∩ b = C) :
    wt (mass δ) (clique C \ P.biUnion clique) ≤ ((l.choose 2 : ℝ)*δ)^p := by
  classical
  let B (a : Vert N) := edges a \ edges C
  have hs : clique C \ P.biUnion clique ⊆ failures P B ∅ := by
    intro x hx
    obtain ⟨hxC,hP⟩ := Finset.mem_sdiff.mp hx
    refine Finset.mem_filter.mpr ⟨by simp [avoid],?_⟩
    intro a ha
    obtain ⟨b,hb,hxb⟩ := missing (fun he => hP (Finset.mem_biUnion.mpr ⟨a,ha,he⟩))
    refine ⟨b,Finset.mem_sdiff.mpr ⟨hb,?_⟩,hxb⟩
    intro hbC
    have he := (Finset.mem_filter.mp hxC).2 ((numbering N).symm b) (Finset.mem_filter.mp hbC).2
    simp [hxb] at he
  apply le_trans (wt_mono (mass_nn hd hd') hs)
  have he := fail_bound (d := l.choose 2) hd hd' P B
    (fun a ha => (Finset.card_le_card Finset.sdiff_subset).trans ((edges_card a).trans (Nat.choose_le_choose 2 (hu a ha)))) (by
      intro a ha b hb hab
      apply Finset.disjoint_left.mpr
      intro z hz hz'
      obtain ⟨hzA,hn⟩ := Finset.mem_sdiff.mp hz
      have hzB := (Finset.mem_sdiff.mp hz').1
      apply hn
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      rw [← hI a ha b hb hab]
      exact Finset.subset_inter (Finset.mem_filter.mp hzA).2 (Finset.mem_filter.mp hzB).2)
    ∅ (by simp)
  simpa [hpc] using he

end PEqualNP.Outside.L_meta_171418

theorem PEqualNP.Outside.L_meta_171418 : ∀ (N k l p : ℕ) (δ τ : ℝ) (D : PEqualNP.CircuitLowerBounds.Circuit),
  let cl : Finset (Fin N) → (Fin (N * (N - 1) / 2) → Bool) → Bool := fun S x =>
    decide (∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
      (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)
  let m : ℝ := ((l.factorial * (p - 1) ^ l : ℕ) : ℝ)
  let ε : ℝ := ((l.choose 2 : ℕ) : ℝ) * δ
  let μ : (Fin (N * (N - 1) / 2) → Bool) → ℝ := fun x =>
    ∏ b, (if x b = true then 1 - δ else δ)
  2 ≤ l → l < k → 2 ≤ p → 0 ≤ δ → δ ≤ 1 → ε < 1 →
  PEqualNP.MetaComplexity.Monotone2 D →
  (∀ x : Fin (N * (N - 1) / 2) → Bool,
    (∃ K : Finset (Fin N), K.card = k ∧ cl K x = true) → D.eval (List.ofFn x) = true) →
  ∑ x ∈ Finset.univ.filter (fun x => D.eval (List.ofFn x) = true), μ x ≤ τ →
  min (((N.choose k : ℕ) : ℝ) / (m ^ 2 * (((N - l - 1).choose (k - l - 1) : ℕ) : ℝ)))
      ((1 - ε - τ) / (m ^ 2 * ε ^ p)) ≤ (D.size : ℝ) := by
  classical
  intro N k l p δ τ D cl m ε μ hl _ hp hd hd' _ hm hy hw
  apply L_meta_171418.finish (w := μ) hl hp (L_meta_171418.mass_nn hd hd') (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) hd) _) _ _ D hm _ hw
  · exact L_meta_171418.single_mass hd hd'
  · exact L_meta_171418.petal_mass hd hd'
  · intro K hK
    refine hy _ ⟨K,(Finset.mem_powersetCard.mp hK).2,?_⟩
    exact decide_eq_true ((L_meta_171418.clique_iff K _).mp (L_meta_171418.planted_mem K))
