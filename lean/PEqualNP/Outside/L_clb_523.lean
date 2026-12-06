import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_523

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

private theorem binary {N l p costP : ℕ} {J : Type} [Fintype J] [DecidableEq J] {V : J → Vert N} (hl : 2 ≤ l) (hp : 2 ≤ p)
    (large : ∀ a : Vert N, l < a.card → (Finset.univ.filter (fun j => a ⊆ V j)).card ≤ costP)
    {w : Graph N → ℝ} {r : ℝ} (hr : 0 ≤ r) (hc : compressible l p w r)
    (A B : fam N) (hA : good l p A) (hB : good l p B) (t : Bool) :
    ∃ G : fam N, ∃ E : Finset J, ∃ Z : Finset (Graph N), good l p G ∧
      E.card ≤ bound l p ^ 2 * costP ∧ wt w Z ≤ (bound l p : ℝ)^2 * r ∧
      (∀ K, K ∉ E → mix t (up A (V K)) (up B (V K)) → up G (V K)) ∧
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
  let E := big.biUnion (fun a => Finset.univ.filter (fun K => a ⊆ V K))
  have he : E.card ≤ bound l p ^ 2 * costP := calc
    E.card ≤ _ := Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ big, costP := Finset.sum_le_sum fun a ha =>
      large a (Finset.mem_filter.mp ha).2
    _ ≤ _ := by simp only [Finset.sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ ((Finset.card_filter_le ..).trans hFc)
  obtain ⟨G,hG,hup,herr⟩ := hc small (fun _ ha => (Finset.mem_filter.mp ha).2)
  refine ⟨G,E,cap G \ cap small,hG,he, herr.trans (mul_le_mul_of_nonneg_right ?_ hr), ?_, ?_⟩
  · exact_mod_cast (Finset.card_filter_le ..).trans hFc
  · intro K hn hm
    have hh : up F (V K) := by
      cases t
      · rcases (show up A (V K) ∨ up B (V K) from hm) with ⟨a,ha,hs⟩ | ⟨a,ha,hs⟩
        · exact ⟨a,Finset.mem_union_left _ ha,hs⟩
        · exact ⟨a,Finset.mem_union_right _ ha,hs⟩
      · obtain ⟨⟨a,ha,hsa⟩,b,hb,hsb⟩ := (show up A (V K) ∧ up B (V K) from hm)
        exact ⟨a ∪ b,Finset.mem_image.mpr ⟨(a,b), Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩,Finset.union_subset hsa hsb⟩
    obtain ⟨a,ha,hs⟩ := hh
    apply hup (V K)
    refine ⟨a,Finset.mem_filter.mpr ⟨ha,?_⟩,hs⟩
    by_contra! h
    exact hn (Finset.mem_biUnion.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,h⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩⟩)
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

private theorem gate_approx {N l p costP : ℕ} {J : Type} [Fintype J] [DecidableEq J] {V : J → Vert N} (hl : 2 ≤ l) (hp : 2 ≤ p)
    (large : ∀ a : Vert N, l < a.card → (Finset.univ.filter (fun j => a ⊆ V j)).card ≤ costP)
    {w : Graph N → ℝ} {r : ℝ} (hr : 0 ≤ r) (hc : compressible l p w r)
    (W : ℕ → fam N) (hW : ∀ i, good l p (W i)) (g : Gate)
    (hg : (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) :
    ∃ G : fam N, ∃ E : Finset J, ∃ Z : Finset (Graph N), good l p G ∧
      E.card ≤ bound l p ^ 2 * costP ∧ wt w Z ≤ (bound l p : ℝ)^2 * r ∧
      (∀ K, K ∉ E → ∀ v, (∀ i, v i = true → up (W i) (V K)) → gateVal g v = true → up G (V K)) ∧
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
      · intro K _ _ _ _
        exact ⟨∅,by simp,Finset.empty_subset _⟩
      · simp [gateVal,GateOp.eval]
    · refine ⟨∅,∅,∅,⟨by simp,by simp⟩,by simp,hz,?_,?_⟩ <;> simp [gateVal,GateOp.eval,cap]
  | cons i ins =>
    cases ins with
    | nil =>
      refine ⟨W i,∅,∅,hW i,by simp,hz,?_,?_⟩
      · intro K _ v hv h
        apply hv i
        rcases hop with rfl | rfl <;> simpa [gateVal,GateOp.eval] using h
      · intro x _ v hv h
        rcases hop with rfl | rfl <;> simpa [gateVal,GateOp.eval] using hv i h
    | cons j ins =>
      have he : ins = [] := by simpa using hlen
      subst ins
      let t := decide (op = GateOp.and)
      obtain ⟨G,E,Z,hG,hE,hZ,hpos,hneg⟩ := binary hl hp large hr hc (W i) (W j) (hW i) (hW j) t
      refine ⟨G,E,Z,hG,hE,hZ,?_,?_⟩
      · intro K hn v hv h
        apply hpos K hn
        rcases hop with rfl | rfl <;> simp [t,mix,gateVal,GateOp.eval] at h ⊢ <;> aesop
      · intro x hn v hv h
        have hh := hneg x hn h
        rcases hop with rfl | rfl <;> simp [t,mix,gateVal,GateOp.eval] at hh ⊢ <;> aesop


private abbrev Col (N m : ℕ) := Fin N → Fin m

private def rainbow {N m} (a : Vert N) (c : Col N m) := Set.InjOn c (a : Set (Fin N))

private theorem rainPair {N m} (i j : Fin N) (h : i ≠ j) (c : Col N m) :
    rainbow {i,j} c ↔ c i ≠ c j := by
  constructor
  · intro hr he
    exact h (hr (by simp) (by simp) he)
  · intro hn x hx y hy he
    simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> grind

private noncomputable def graphOf {N m} (c : Col N m) : Graph N := by
  classical
  exact fun b => decide (rainbow ((numbering N).symm b).val c)

private theorem graphClique {N m} (a : Vert N) (c : Col N m) :
    graphOf c ∈ clique a ↔ rainbow a c := by
  classical
  simp only [clique,Finset.mem_filter,Finset.mem_univ,true_and,graphOf,Equiv.symm_apply_apply,decide_eq_true_eq]
  constructor
  · intro h i hi j hj hij
    by_contra hn
    let e : Edge N := ⟨{i,j},Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,Finset.card_pair hn⟩⟩
    exact (rainPair i j hn c).mp (h e (Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj))) hij
  · intro h _ hs
    exact h.mono hs

private theorem colCount {N m} (S : Finset (Col N m)) (u v : Fin N) (huv : u ≠ v)
    (stable : ∀ c ∈ S, ∀ z, Function.update c u z ∈ S) :
    (S.filter (fun c => c u = c v)).card * m ≤ S.card := by
  classical
  let T := S.filter (fun c => c u = c v)
  let f (x : T × Fin m) : S := ⟨Function.update x.1.val u x.2,
    stable _ (Finset.mem_filter.mp x.1.property).1 _⟩
  have hf : Function.Injective f := by
    rintro ⟨⟨a,ha⟩,i⟩ ⟨⟨b,hb⟩,j⟩ he
    have he' : Function.update a u i = Function.update b u j := congrArg Subtype.val he
    have hv : a v = b v := by simpa [Function.update_of_ne huv.symm] using congrFun he' v
    refine Prod.ext (Subtype.ext (funext fun w => ?_)) (by simpa using congrFun he' u)
    by_cases hw : w = u
    · subst w
      exact (Finset.mem_filter.mp ha).2.trans (hv.trans (Finset.mem_filter.mp hb).2.symm)
    · simpa [Function.update_of_ne hw] using congrFun he' w
  simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,T] using Fintype.card_le_of_injective f hf

open Classical in
private theorem failCount {N m} (S : Finset (Col N m)) (a C : Vert N)
    (hC : ∀ c ∈ S, rainbow C c)
    (stable : ∀ u ∈ a, u ∉ C → ∀ c ∈ S, ∀ z, Function.update c u z ∈ S) :
    (S.filter (fun c => ¬rainbow a c)).card * m ≤ (a.card.choose 2)*S.card := by
  classical
  let bad (e : Vert N) := S.filter fun c => ¬rainbow e c
  have he (e) (he : e ∈ a.powersetCard 2) : (bad e).card * m ≤ S.card := by
    obtain ⟨hes,hec⟩ := Finset.mem_powersetCard.mp he
    obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp hec
    have hi : i ∈ a := hes (by simp)
    have hj : j ∈ a := hes (by simp)
    by_cases hiC : i ∈ C
    · by_cases hjC : j ∈ C
      · have hh : bad {i,j} = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro c hc
          obtain ⟨hS,hn⟩ := Finset.mem_filter.mp hc
          exact hn ((hC c hS).mono (Finset.insert_subset hiC (Finset.singleton_subset_iff.mpr hjC)))
        simp [hh]
      · simpa [bad,rainPair i j hij,eq_comm] using colCount S j i hij.symm (stable j hj hjC)
    · simpa [bad,rainPair i j hij] using colCount S i j hij (stable i hi hiC)
  have hs : S.filter (fun c => ¬rainbow a c) ⊆ (a.powersetCard 2).biUnion bad := by
    intro c hc
    obtain ⟨hm,hn⟩ := Finset.mem_filter.mp hc
    unfold rainbow Set.InjOn at hn
    push Not at hn
    obtain ⟨i,hi,j,hj,heq,hij⟩ := hn
    exact Finset.mem_biUnion.mpr ⟨{i,j},Finset.mem_powersetCard.mpr
      ⟨Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj),Finset.card_pair hij⟩,
        Finset.mem_filter.mpr ⟨hm,fun h => (rainPair i j hij c).mp h heq⟩⟩
  calc
    _ ≤ (∑ e ∈ a.powersetCard 2, (bad e).card) * m :=
      Nat.mul_le_mul_right _ ((Finset.card_le_card hs).trans Finset.card_biUnion_le)
    _ ≤ ∑ _e ∈ a.powersetCard 2, S.card := by rw [Finset.sum_mul]; exact Finset.sum_le_sum he
    _ = _ := by simp

private theorem rainUpdate {N m} {a : Vert N} {u : Fin N} (h : u ∉ a) (c : Col N m) (z : Fin m) :
    rainbow a (Function.update c u z) ↔ rainbow a c := by
  have eq (i : Fin N) (hi : i ∈ a) : Function.update c u z i = c i :=
    Function.update_of_ne (show i ≠ u from fun he => h (he ▸ hi)) _ _
  constructor <;> intro H i hi j hj he
  · exact H hi hj (by simpa only [eq i hi,eq j hj] using he)
  · exact H hi hj (by simpa only [eq i hi,eq j hj] using he)

private noncomputable def failing {N m} (C : Vert N) (P : fam N) : Finset (Col N m) := by
  classical
  exact Finset.univ.filter (fun c => rainbow C c ∧ ∀ a ∈ P, ¬rainbow a c)

private noncomputable def weight (N m : ℕ) (x : Graph N) : ℝ :=
  ((Finset.univ.filter (fun c : Col N m => graphOf c = x)).card : ℝ) / Fintype.card (Col N m)

private theorem massEq {N m} (S : Finset (Graph N)) : wt (weight N m) S =
    ((Finset.univ.filter (fun c : Col N m => graphOf c ∈ S)).card : ℝ) / Fintype.card (Col N m) := by
  unfold wt weight
  simp only [div_eq_mul_inv,← Finset.sum_mul]
  rw [← Nat.cast_sum,Finset.sum_card_fiberwise_eq_card_filter]


private noncomputable abbrev eps (l m : ℕ) : ℝ := (l.choose 2 : ℝ) / m

private theorem fracFail {N m l} (hm : 0 < m) (S : Finset (Col N m)) (a C : Vert N)
    (ha : a.card ≤ l) (hC : ∀ c ∈ S, rainbow C c)
    (stable : ∀ u ∈ a, u ∉ C → ∀ c ∈ S, ∀ z, Function.update c u z ∈ S) :
    open Classical in
    ((S.filter (fun c => ¬rainbow a c)).card : ℝ) ≤ eps l m * S.card := by
  classical
  have H := (failCount S a C hC stable).trans (Nat.mul_le_mul_right S.card (Nat.choose_le_choose 2 ha))
  rw [eps,div_mul_eq_mul_div]
  apply (le_div_iff₀ (by exact_mod_cast hm)).mpr
  exact_mod_cast H

private theorem flowerFrac {N m l} (hm : 0 < m) (C : Vert N) (P : fam N)
    (ha : ∀ a ∈ P, a.card ≤ l)
    (hI : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → a ∩ b = C) :
    ((failing (m := m) C P).card : ℝ) ≤ (eps l m)^P.card * Fintype.card (Col N m) := by
  classical
  induction P using Finset.induction_on with
  | empty => simpa using (show ((failing (m := m) C ∅).card : ℝ) ≤ Fintype.card (Col N m) by exact_mod_cast Finset.card_le_univ _)
  | insert a P haP ih =>
    let S := failing (m := m) C P
    have h (p) (hp : p ∈ P) := Finset.mem_insert_of_mem (b := a) hp
    have hb := ih (fun p hp => ha p (h p hp)) (fun p hp q hq => hI p (h p hp) q (h q hq))
    have hi : failing (m := m) C (insert a P) = S.filter (fun c => ¬rainbow a c) := by
      ext c
      simp [failing,S,and_left_comm,and_comm]
    rw [hi,Finset.card_insert_of_notMem haP,pow_succ']
    have hf := fracFail hm S a C (ha a (Finset.mem_insert_self ..))
      (fun _ hc => (Finset.mem_filter.mp hc).2.1) (by
        intro u hu huC c hc z
        obtain ⟨hcC,hcP⟩ := (Finset.mem_filter.mp hc).2
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _,(rainUpdate huC c z).mpr hcC,fun p hp hr => hcP p hp ?_⟩
        apply (rainUpdate _ c z).mp hr
        intro hup
        apply huC
        rw [← hI a (Finset.mem_insert_self ..) p (h p hp) (fun he => haP (he ▸ hp))]
        exact Finset.mem_inter.mpr ⟨hu,hup⟩)
    rw [mul_assoc]
    exact hf.trans (mul_le_mul_of_nonneg_left hb (by dsimp [eps]; positivity))

private theorem compFrac {N m l p} (hm : 0 < m) (hp : 2 ≤ p) :
    compressible l p (weight N m) ((eps l m)^p) := by
  classical
  intro F hu
  apply Exists.imp _ (shrink l p hp (weight N m) (fun _ => by dsimp [weight]; positivity)
    clique clique_antitone ((eps l m)^p) (by dsimp [eps]; positivity) ?_ F hu)
  · intro G h
    exact ⟨⟨h.1,h.2.1⟩,h.2.2⟩
  · intro P hP ha C _ hI
    rw [massEq]
    have he : Finset.univ.filter (fun c : Col N m => graphOf c ∈ clique C \ P.biUnion clique) = failing C P := by
      ext c
      simp [failing,graphClique]
    rw [he]
    let _ : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
    apply (div_le_iff₀ (by exact_mod_cast Fintype.card_pos (α := Col N m))).mpr
    rw [← hP]
    exact flowerFrac hm C P ha hI

private def transV {k M} (P : Fin k → Fin M) : Vert (k*M) :=
  Finset.univ.image (fun i : Fin k => finProdFinEquiv (i,P i))

private theorem transMem {k M} (P : Fin k → Fin M) (u : Fin (k*M)) :
    u ∈ transV P ↔ P (finProdFinEquiv.symm u).1 = (finProdFinEquiv.symm u).2 := by
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective u
  simp [transV]

private theorem transCount {k M l} (a : Vert (k*M)) (ha : l < a.card) :
    (Finset.univ.filter (fun P : Fin k → Fin M => a ⊆ transV P)).card ≤ M^(k-(l+1)) := by
  classical
  obtain ⟨s,hs,hc⟩ := Finset.exists_subset_card_eq (show l+1 ≤ a.card from ha)
  let T := Finset.univ.filter (fun P : Fin k → Fin M => a ⊆ transV P)
  by_cases hn : T.Nonempty
  · obtain ⟨f,hf⟩ := hn
    let b (u : Fin (k*M)) := (finProdFinEquiv.symm u).1
    let S := s.image b
    have inj : Set.InjOn b s := by
      intro u hu v hv he
      apply finProdFinEquiv.symm.injective
      exact Prod.ext he (((transMem f u).mp ((Finset.mem_filter.mp hf).2 (hs hu))).symm.trans
        ((congrArg f he).trans ((transMem f v).mp ((Finset.mem_filter.mp hf).2 (hs hv)))))
    have hS : S.card = l+1 := (Finset.card_image_of_injOn inj).trans hc
    let map (P : T) (i : ↥(Sᶜ)) := P.val i.val
    have hi : Function.Injective map := by
      intro P Q he
      apply Subtype.ext
      funext i
      by_cases h : i ∈ S
      · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h
        exact ((transMem _ _).mp ((Finset.mem_filter.mp P.property).2 (hs hu))).trans
          ((transMem _ _).mp ((Finset.mem_filter.mp Q.property).2 (hs hu))).symm
      · exact congrFun he ⟨i,Finset.mem_compl.mpr h⟩
    simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,Finset.card_compl,hS,T]
      using Fintype.card_le_of_injective map hi
  · simp [show Finset.univ.filter (fun P : Fin k → Fin M => a ⊆ transV P) = ∅ from
      Finset.not_nonempty_iff_eq_empty.mp hn]

private def tick (v : List Bool) (g : Gate) := v ++ [gateVal g (fun i => v.getD i false)]

private def run {N t : ℕ} (b : Fin t → Bool) (gs : List Gate) (x : Graph N) := gs.foldl tick (List.ofFn x ++ List.ofFn b)

private theorem run_len {N t : ℕ} (b : Fin t → Bool) (gs : List Gate) (x : Graph N) :
    (run b gs x).length = N*(N-1)/2 + t + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [run]
  | append_singleton gs g ih => simpa [run,List.foldl_append,tick,Nat.add_assoc] using (show (run b gs x).length + 1 = N*(N-1)/2 + t + gs.length + 1 from congrArg (· + 1) ih)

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

private theorem circuit_approx {k M t l p : ℕ} (b : Fin t → Bool) (hl : 2 ≤ l) (hp : 2 ≤ p)
    {w : Graph (k*M) → ℝ} (hw : ∀ x, 0 ≤ w x) {r : ℝ} (hr : 0 ≤ r) (hc : compressible l p w r)
    (gs : List Gate) (hg : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) :
    ∃ W : ℕ → fam (k*M), ∃ E : Finset (Fin k → Fin M), ∃ Z : Finset (Graph (k*M)), (∀ i, good l p (W i)) ∧
      E.card ≤ gs.length * (bound l p ^ 2 * M^(k-(l+1))) ∧
      wt w Z ≤ gs.length * ((bound l p : ℝ)^2 * r) ∧
      (∀ K, K ∉ E → ∀ i, (run b gs (planted (transV K))).getD i false = true → up (W i) (transV K)) ∧
      (∀ x ∉ Z, ∀ i, x ∈ cap (W i) → (run b gs x).getD i false = true) := by
  classical
  induction gs using List.reverseRecOn with
  | nil =>
    let n := k*M*(k*M-1)/2
    let W (i : ℕ) : fam (k*M) := if h : i < n then {((numbering (k*M)).symm ⟨i,h⟩).val}
      else if (List.ofFn b).getD (i-n) false then {∅} else ∅
    refine ⟨W,∅,∅,?_,by simp,by simp [wt],?_,?_⟩
    · intro i
      dsimp only [W]
      split
      next h =>
        have he := (Finset.mem_powersetCard.mp ((numbering (k*M)).symm ⟨i,h⟩).property).2
        exact ⟨by simp; have := bound_two l p hl hp; omega,by simpa [he] using hl⟩
      next =>
        split
        · exact ⟨by simp; have := bound_two l p hl hp; omega,by simp⟩
        · exact ⟨by simp,by simp⟩
    · intro K _ i
      change (List.ofFn (planted (transV K)) ++ List.ofFn b).getD i false = true → _
      by_cases h : i < n
      · rw [List.getD_append _ _ _ _ (by simpa [n] using h)]
        simp [W,h,up,planted,List.getD_eq_getElem?_getD,n] at *
      · rw [List.getD_append_right _ _ _ _ (by simp [n] at *; omega)]
        simp only [List.length_ofFn]
        intro he
        change (List.ofFn b).getD (i-n) false = true at he
        exact ⟨∅,by simp only [W,dite_eq_right h,he,ite_true,Finset.mem_singleton],Finset.empty_subset _⟩
    · intro x _ i
      change x ∈ cap (W i) → (List.ofFn x ++ List.ofFn b).getD i false = true
      by_cases h : i < n
      · rw [List.getD_append _ _ _ _ (by simpa [n] using h)]
        intro hx
        have hh : x ∈ clique ((numbering (k*M)).symm ⟨i,h⟩).val := by simpa [cap,W,h] using hx
        simpa [List.getD_eq_getElem?_getD,show i < k*M*(k*M-1)/2 from h] using (Finset.mem_filter.mp hh).2 ((numbering (k*M)).symm ⟨i,h⟩) (by rfl)
      · rw [List.getD_append_right _ _ _ _ (by simp [n] at *; omega)]
        simp only [List.length_ofFn]
        by_cases he : (List.ofFn b).getD (i-n) false = true
        · exact fun _ => he
        · simp only [W,dite_eq_right h,ite_eq_right he,cap]
          simp
  | append_singleton gs g ih =>
    obtain ⟨W,E,Z,hW,hE,hZ,hP,hN⟩ := ih (fun a ha => hg a (by simp [ha]))
    obtain ⟨G,E',Z',hG,hE',hZ',hP',hN'⟩ := gate_approx hl hp transCount hr hc W hW g (hg g (by simp))
    let W' (i : ℕ) := if i = k*M*(k*M-1)/2 + t + gs.length then G else W i
    refine ⟨W',E ∪ E',Z ∪ Z',?_,?_,?_,?_,?_⟩
    · intro i
      dsimp [W']
      split <;> first | exact hG | exact hW i
    · exact (Finset.card_union_le ..).trans (by simpa [Nat.add_mul] using Nat.add_le_add hE hE')
    · exact (wt_union hw _ _).trans (by simpa [add_mul] using add_le_add hZ hZ')
    · intro K hn i
      have hKE : K ∉ E := fun he => hn (Finset.mem_union_left _ he)
      have hKE' : K ∉ E' := fun he => hn (Finset.mem_union_right _ he)
      have hrun : run b (gs ++ [g]) (planted (transV K)) = tick (run b gs (planted (transV K))) g := by simp [run,List.foldl_append]
      rw [hrun]
      simp only [read_tick,run_len,W']
      split
      · exact hP' K hKE' _ (hP K hKE)
      · exact hP K hKE i
    · intro x hn i
      have hxZ : x ∉ Z := fun he => hn (Finset.mem_union_left _ he)
      have hxZ' : x ∉ Z' := fun he => hn (Finset.mem_union_right _ he)
      change x ∈ cap (W' i) → (run b (gs ++ [g]) x).getD i false = true
      have hrun : run b (gs ++ [g]) x = tick (run b gs x) g := by simp [run,List.foldl_append]
      rw [hrun]
      simp only [read_tick,run_len,W']
      split
      · exact hN' x hxZ' _ (hN x hxZ)
      · exact hN x hxZ i





private theorem product_span {A B D : Type*}
    [AddCommGroup A] [Module (ZMod 2) A] [AddCommGroup B] [Module (ZMod 2) B]
    [AddCommGroup D] [Module (ZMod 2) D] (L : A × B →ₗ[ZMod 2] D) (X : Set A) (Y : Set B) :
    Submodule.span (ZMod 2) ((fun a => L (a, 0)) '' X ∪ (fun b => L (0, b)) '' Y) =
      ((Submodule.span (ZMod 2) X).prod (Submodule.span (ZMod 2) Y)).map L := by
  let p := LinearMap.inl (ZMod 2) A B
  let q := LinearMap.inr (ZMod 2) A B
  change Submodule.span (ZMod 2) ((L.comp p) '' X ∪ (L.comp q) '' Y) = _
  rw [Submodule.span_union, ← Submodule.map_span, ← Submodule.map_span]
  apply le_antisymm
  · apply sup_le
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨(x, 0), ⟨hx, Submodule.zero_mem _⟩, rfl⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨(0, y), ⟨Submodule.zero_mem _, hy⟩, rfl⟩
  · rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    apply Submodule.mem_sup.mpr
    exact ⟨L (p x), ⟨x, hx, rfl⟩, L (q y), ⟨y, hy, rfl⟩, by rw [← L.map_add]; simp [p, q]⟩

private abbrev Vec (d : ℕ) := Fin d → ZMod 2
private abbrev Inp (n : ℕ) := Fin n → Bool
private abbrev Rows (n d : ℕ) := List (Fin n × Vec d)
private def active {n d} (ls : Rows n d) (x : Inp n) : Set (Vec d) :=
  {y | ∃ e, (e,y) ∈ ls ∧ x e = true}
private def Rep {n} (cost : ℕ) (f : Inp n → Prop) :=
  ∃ (d : ℕ) (ls : Rows n d) (t : Vec d), ls.length ≤ cost ∧
    ∀ x, t ∈ Submodule.span (ZMod 2) (active ls x) ↔ f x

private theorem plug {d₁ d₂} (v₀ t : Vec d₁) (s : Vec d₂) :
    ∃ (d : ℕ) (l : Vec d₁ →ₗ[ZMod 2] Vec d) (r : Vec d₂ →ₗ[ZMod 2] Vec d),
    ∀ X Y, l t ∈ Submodule.span (ZMod 2) (l '' X ∪ r '' Y) ↔
      t ∈ Submodule.span (ZMod 2) (X ∪ {y | y = v₀ ∧ s ∈ Submodule.span (ZMod 2) Y}) := by
  classical
  let A := Fin d₁ → ZMod 2
  let B := Fin d₂ → ZMod 2
  let K := Submodule.span (ZMod 2) ({(v₀, s)} : Set (A × B))
  let b := Module.finBasis (ZMod 2) ((A × B) ⧸ K)
  let L := b.equivFun.toLinearMap.comp K.mkQ
  refine ⟨_, L.comp (LinearMap.inl _ A B), L.comp (LinearMap.inr _ A B),fun X Y => ?_⟩
  let P := Submodule.span (ZMod 2) X
  let Q := Submodule.span (ZMod 2) Y
  let T := Submodule.span (ZMod 2) (X ∪ {y | y = v₀ ∧ s ∈ Q})
  have hspan := product_span L X Y
  change L (t,0) ∈ Submodule.span (ZMod 2) ((fun a => L (a,0)) '' X ∪ (fun b => L (0,b)) '' Y) ↔ _
  rw [hspan]
  change L (t, 0) ∈ (P.prod Q).map L ↔ t ∈ T
  constructor
  · rintro ⟨⟨p, q⟩, ⟨hp, hq⟩, he⟩
    have he' : K.mkQ (p, q) = K.mkQ (t, 0) := b.equivFun.injective he
    have hmem : (p, q) - (t, 0) ∈ K := (Submodule.Quotient.eq K).mp he'
    obtain ⟨e, heq⟩ := Submodule.mem_span_singleton.mp hmem
    have h₁ : e • v₀ = p - t := congrArg Prod.fst heq
    have h₂ : e • s = q := by simpa using congrArg Prod.snd heq
    have hP : P ≤ T := Submodule.span_mono Set.subset_union_left
    by_cases hz : e = 0
    · subst e
      rw [zero_smul] at h₁
      exact sub_eq_zero.mp h₁.symm ▸ hP hp
    · have hs : s ∈ Q := by
        have h := Q.smul_mem e⁻¹ (h₂ ▸ hq : e • s ∈ Q)
        simpa [smul_smul, hz] using h
      have hv : v₀ ∈ T := Submodule.subset_span (Or.inr ⟨rfl, hs⟩)
      have ht := T.sub_mem (hP hp) (T.smul_mem e hv)
      rwa [h₁, sub_sub_cancel] at ht
  · intro ht
    let N := (P.prod Q).map L
    let l := L.comp (LinearMap.inl (ZMod 2) A B)
    have hle : T ≤ N.comap l := by
      apply Submodule.span_le.mpr
      rintro y (hy | ⟨hy, hs⟩)
      · exact ⟨(y, 0), ⟨Submodule.subset_span hy, Q.zero_mem⟩, rfl⟩
      · subst y
        refine ⟨(0, -s), ⟨P.zero_mem, Q.neg_mem hs⟩, ?_⟩
        apply congrArg b.equivFun
        apply (Submodule.Quotient.eq K).mpr
        change ((0 : A), -s) - (v₀, 0) ∈ K
        have hg : (v₀, s) ∈ K := Submodule.subset_span (Set.mem_singleton _)
        simpa [Prod.mk_sub_mk] using K.neg_mem hg
    exact hle ht

private def carry {n d e} (f : Vec d →ₗ[ZMod 2] Vec e) (ls : Rows n d) : Rows n e :=
  ls.map (fun p => (p.1,f p.2))

private theorem activeCarry {n d e} (f : Vec d →ₗ[ZMod 2] Vec e) (ls : Rows n d) (x : Inp n) :
    active (carry f ls) x = f '' active ls x := by
  ext y
  simp only [active,carry,Set.mem_ofPred_eq,List.mem_map,Set.mem_image]
  constructor
  · rintro ⟨i,⟨⟨j,u⟩,hu,h⟩,hi⟩
    cases h
    exact ⟨u,⟨j,hu,hi⟩,rfl⟩
  · rintro ⟨u,⟨j,hu,hj⟩,rfl⟩
    exact ⟨j,⟨(j,u),hu,rfl⟩,hj⟩

private theorem activeAppend {n d} (a b : Rows n d) (x : Inp n) :
    active (a++b) x = active a x ∪ active b x := by
  ext y
  simp only [active,Set.mem_union,Set.mem_ofPred_eq,List.mem_append]
  aesop

private def held {n d} (ls : List (Vec d × (Inp n → Prop))) (x : Inp n) : Set (Vec d) :=
  {y | ∃ f, (y,f) ∈ ls ∧ f x}

private theorem replaceRows {n C} (m : ℕ) {d} (ls : Rows n d)
    (todo : List (Vec d × (Inp n → Prop))) (hm : todo.length = m)
    (hc : ∀ q ∈ todo, Rep C q.2) (t : Vec d) :
    Rep (ls.length+m*C) (fun x => t ∈ Submodule.span (ZMod 2) (active ls x ∪ held todo x)) := by
  classical
  induction m generalizing d with
  | zero =>
    have he : todo = [] := List.length_eq_zero_iff.mp hm
    exact ⟨d,ls,t,by simp,fun x => by simp [he,held]⟩
  | succ m ih =>
    cases todo with
    | nil => simp at hm
    | cons q qs =>
      obtain ⟨d',inner,s,hsize,hrep⟩ := hc q (by simp)
      obtain ⟨D,L,R,hLR⟩ := plug q.1 t s
      let rem := qs.map (fun a => (L a.1,a.2))
      let base := carry L ls ++ carry R inner
      obtain ⟨dd,out,u,hlen,hout⟩ := ih base rem (by simpa [rem] using hm)
        (fun a h => by
          obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
          exact hc z (List.mem_cons_of_mem _ hz)) (L t)
      refine ⟨dd,out,u,?_,fun x => ?_⟩
      · simp only [base,carry,List.length_append,List.length_map] at hlen
        rw [Nat.succ_mul]
        omega
      · have hrem : held rem x = L '' held qs x := by
          ext y
          simp only [held,rem,Set.mem_ofPred_eq,List.mem_map,Set.mem_image]
          constructor
          · rintro ⟨f,⟨⟨v,g⟩,hv,he⟩,hh⟩
            cases he
            exact ⟨v,⟨g,hv,hh⟩,rfl⟩
          · rintro ⟨v,⟨g,hv,hg⟩,rfl⟩
            exact ⟨g,⟨(v,g),hv,rfl⟩,hg⟩
        rw [hout]
        dsimp only [base]
        rw [activeAppend,activeCarry,activeCarry,hrem,
          Set.union_right_comm,← Set.image_union,hLR,hrep]
        apply Iff.of_eq
        congr 2
        ext y
        simp only [Set.mem_union,held,Set.mem_ofPred_eq,List.mem_cons]
        rcases q with ⟨v,f⟩
        dsimp
        grind

private theorem repCongr {n C C'} {f g : Inp n → Prop} (h : Rep C f) (hC : C ≤ C')
    (he : ∀ x, f x ↔ g x) : Rep C' g := by
  obtain ⟨d,ls,t,hl,ht⟩ := h
  exact ⟨d,ls,t,hl.trans hC,fun x => (ht x).trans (he x)⟩

private theorem repSpan {n C d I} [Fintype I] (v : I → Vec d) (t : Vec d) (f : I → Inp n → Prop)
    (h : ∀ i, Rep C (f i)) :
    Rep (Fintype.card I*C) (fun x => t ∈ Submodule.span (ZMod 2) (v '' {i | f i x})) := by
  classical
  let ls := Finset.univ.toList.map (fun i => (v i,f i))
  apply repCongr (replaceRows (Fintype.card I) ([] : Rows n d) ls (by simp [ls])
    (fun q hq => by obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq; exact h i) t) (by simp)
  intro x
  have he : held ls x = v '' {i | f i x} := by
    ext y
    simp only [held,ls,List.mem_map,Finset.mem_toList,Finset.mem_univ,true_and,
      Set.mem_ofPred_eq,Set.mem_image,Prod.mk.injEq]
    grind
  simp [active,he]

private theorem repAny {n C I} [Fintype I] (f : I → Inp n → Prop) (h : ∀ i, Rep C (f i)) :
    Rep (Fintype.card I*C) (fun x => ∃ i, f i x) := by
  classical
  let u : Vec 1 := fun _ => 1
  apply repCongr (repSpan (fun _ => u) u f h) le_rfl
  intro x
  constructor
  · intro ht
    by_contra! hn
    have he : {i | f i x} = ∅ := by ext i; simp [hn]
    simp [he] at ht
    exact one_ne_zero (congrFun ht 0)
  · rintro ⟨i,hi⟩
    exact Submodule.subset_span ⟨i,hi,rfl⟩

private theorem repAll {n C I} [Fintype I] (f : I → Inp n → Prop) (h : ∀ i, Rep C (f i)) :
    Rep (Fintype.card I*C) (fun x => ∀ i, f i x) := by
  classical
  let e := Fintype.equivFin I
  let v (i : I) : Vec (Fintype.card I) := Pi.single (e i) 1
  let t : Vec (Fintype.card I) := fun _ => 1
  apply repCongr (repSpan v t f h) le_rfl
  intro x
  let S := Submodule.span (ZMod 2) (v '' {i | f i x})
  constructor
  · intro ht i
    by_contra hi
    let L := LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin (Fintype.card I) => ZMod 2) (e i)
    have hs : S ≤ L.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      have hij : i ≠ j := fun he => hi (he ▸ hj)
      change Pi.single (M := fun _ => ZMod 2) (e j) 1 (e i) = 0
      simp [e.injective.ne hij]
    exact one_ne_zero (show t (e i) = 0 from hs ht)
  · intro hall
    have he : ∑ i, v i = t := by
      funext j
      rw [Finset.sum_apply]
      change ∑ i, Pi.single (M := fun _ => ZMod 2) (e i) 1 j = _
      rw [e.sum_comp (fun z => Pi.single (M := fun _ => ZMod 2) z 1 j)]
      simp [Pi.single_apply,t]
    rw [← he]
    exact S.sum_mem (fun i _ => Submodule.subset_span ⟨i,hall i,rfl⟩)

private theorem repAtom {n} (e : Fin n) : Rep 1 (fun x => x e = true) := by
  let t : Vec 1 := fun _ => 1
  refine ⟨1,[(e,t)],t,by simp,fun x => ⟨fun h => ?_,fun h => ?_⟩⟩
  · by_contra hn
    have he : active [(e,t)] x = ∅ := by ext y; simp [active,hn]
    simp [he] at h
    exact one_ne_zero (congrFun h 0)
  · exact Submodule.subset_span ⟨e,by simp,h⟩

private theorem repConst {n C} (b : Prop) : Rep C (fun _ : Inp n => b) := by
  classical
  by_cases hb : b
  · exact ⟨0,[],0,by simp,fun _ => ⟨fun _ => hb,fun _ => Submodule.zero_mem _⟩⟩
  · refine ⟨1,[],fun _ => 1,by simp,fun x => ?_⟩
    have hn : (fun _ : Fin 1 => (1 : ZMod 2)) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
    simp [active,hn,hb]

private theorem lookup {xs ys : List Bool} (h : List.Forall₂ (· ≤ ·) xs ys) (i : ℕ) :
    xs.getD i false ≤ ys.getD i false := by
  induction h generalizing i with
  | nil => exact le_rfl
  | cons hab _ ih => cases i with
    | zero => exact hab
    | succ i => exact ih i

private theorem inputs {n : ℕ} {x y : Fin n → Bool} (h : ∀ i, x i ≤ y i) :
    List.Forall₂ (· ≤ ·) (List.ofFn x) (List.ofFn y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    exact .cons (h 0) (ih (fun i => h i.succ))

private def step (w : List Bool) (g : Gate) :=
  w ++ [g.op.eval (g.inputs.map (fun i => w.getD i false))]

private theorem gatesMono (gs : List Gate)
    (hm : ∀ g ∈ gs, g.op = .and ∨ g.op = .or) {x y : List Bool}
    (h : List.Forall₂ (· ≤ ·) x y) :
    List.Forall₂ (· ≤ ·) (gs.foldl step x) (gs.foldl step y) := by
  induction gs generalizing x y with
  | nil => exact h
  | cons g gs ih =>
    apply ih (fun k hk => hm k (List.mem_cons_of_mem _ hk))
    apply List.rel_append h
    apply List.Forall₂.cons _ .nil
    apply Bool.le_iff_imp.mpr
    rcases hm g (by simp) with ha | ho
    · simp [ha, GateOp.eval, List.all_eq_true]
      intro hall i hi
      exact Bool.le_iff_imp.mp (lookup h i) (hall i hi)
    · simp [ho, GateOp.eval, List.any_eq_true]
      intro i hi hv
      exact ⟨i, hi, Bool.le_iff_imp.mp (lookup h i) hv⟩

open CircuitLowerBounds

private theorem existsBits {n g r d} (M : Circuit) (hm : MetaComplexity.Monotone2 M)
    (lab : Fin g → Fin r → ℕ) (v : Fin g → Fin r → Fin d → ZMod 2) (t : Fin g → Fin d → ZMod 2)
    (x : Inp n) (u : Fin g → Bool)
    (hu : ∀ i, u i = true → t i ∈ Submodule.span (ZMod 2)
      (v i '' {j | (M.wires (List.ofFn x ++ List.ofFn u)).getD (lab i j) false = true})) :
    ∃ b : Fin g → Bool, u ≤ b ∧ ∀ i, b i = true ↔ t i ∈ Submodule.span (ZMod 2)
      (v i '' {j | (M.wires (List.ofFn x ++ List.ofFn b)).getD (lab i j) false = true}) := by
  classical
  let F : (Fin g → Bool) →o (Fin g → Bool) :=
    { toFun := fun b i => decide (t i ∈ Submodule.span (ZMod 2)
          (v i '' {j | (M.wires (List.ofFn x ++ List.ofFn b)).getD (lab i j) false = true}))
      monotone' := by
        intro a b hab i
        apply Bool.le_iff_imp.mpr
        simp only [decide_eq_true_eq]
        apply Set.mem_of_subset_of_mem
        apply SetLike.coe_subset_coe.mpr
        apply Submodule.span_mono
        apply Set.image_mono
        intro j
        apply Bool.le_iff_imp.mp
        apply lookup (gatesMono M.gates (fun G hG => by simpa using (hm G hG).1)
          (List.rel_append (inputs (x := x) (fun _ => le_rfl)) (inputs hab))) }
  refine ⟨F.gfp,F.le_gfp (fun i => Bool.le_iff_imp.mpr (fun h => decide_eq_true (hu i h))),fun i => ?_⟩
  conv_lhs => rw [← F.map_gfp]
  exact decide_eq_true_iff

private theorem repClique {N l} (a : Vert N) (ha : a.card ≤ l) :
    Rep (l.choose 2) (fun x : Graph N => x ∈ clique a) := by
  classical
  let S := a.powersetCard 2
  let e (s : S) : Edge N := ⟨s.val,Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _,(Finset.mem_powersetCard.mp s.property).2⟩⟩
  apply repCongr (repAll (fun s : S => fun x => x (numbering N (e s)) = true)
    (fun s => repAtom _)) (by simpa only [S,Fintype.card_coe,Finset.card_powersetCard,Nat.mul_one] using Nat.choose_le_choose 2 ha)
  intro x
  simp only [clique,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro h u hu
    exact h ⟨u.val,Finset.mem_powersetCard.mpr ⟨hu,(Finset.mem_powersetCard.mp u.property).2⟩⟩
  · intro h s
    exact h (e s) (Finset.mem_powersetCard.mp s.property).1

private theorem repFamily {N l p} (A : fam N) (hA : good l p A) :
    Rep (bound l p*l.choose 2) (fun x : Graph N => x ∈ cap A) := by
  apply repCongr (repAny (fun a : A => fun x : Graph N => x ∈ clique a.val)
    (fun a => repClique a.val (hA.2 _ a.property))) (by simpa only [Fintype.card_coe] using Nat.mul_le_mul_right (l.choose 2) hA.1)
  intro x
  simp [cap]

private def posSpec {k M} (P : Fin k → Fin M) (x : Graph (k*M)) :=
  ∀ e, x e = decide (∃ i j : Fin (k*M), i.val < j.val ∧ j.val*(j.val-1)/2+i.val = e.val ∧
    i ∈ transV P ∧ j ∈ transV P)
private def negSpec {N m} (c : Col N m) (x : Graph N) :=
  ∀ e, x e = decide (∃ i j : Fin N, i.val < j.val ∧ j.val*(j.val-1)/2+i.val = e.val ∧ c i ≠ c j)

private theorem edgeSpec {N} {i j : Fin N} (h : i.val < j.val) (b : Bits N) :
    j.val*(j.val-1)/2+i.val = b.val ↔ ((numbering N).symm b).val = {i,j} := by
  let e : Edge N := ⟨{i,j},Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
    Finset.card_pair (ne_of_lt (show i < j from h))⟩⟩
  have he : (numbering N e).val = j.val*(j.val-1)/2+i.val := by
    change code {i,j} = _
    rw [code_pair h,idx,Nat.choose_two_right]
  rw [← he]
  constructor
  · intro H
    have H' : numbering N e = b := Fin.ext H
    rw [← H',Equiv.symm_apply_apply]
  · intro H
    have H' : (numbering N).symm b = e := Subtype.ext H
    exact congrArg Fin.val (by rw [← H',Equiv.apply_symm_apply] : numbering N e = b)

private theorem plantedSpec {k M} (P : Fin k → Fin M) : posSpec P (planted (transV P)) := by
  intro b
  apply Bool.eq_iff_iff.mpr
  simp only [planted,decide_eq_true_eq]
  constructor
  · intro h
    obtain ⟨i,j,hij,he⟩ := sorted ((numbering _).symm b)
    rw [he] at h
    exact ⟨i,j,hij,(edgeSpec hij b).mpr he,h (by simp),h (by simp)⟩
  · rintro ⟨i,j,hij,he,hi,hj⟩
    rw [(edgeSpec hij b).mp he]
    exact Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj)

private theorem colorSpec {N m} (c : Col N m) : negSpec c (graphOf c) := by
  intro b
  apply Bool.eq_iff_iff.mpr
  simp only [graphOf,decide_eq_true_eq]
  constructor
  · intro h
    obtain ⟨i,j,hij,he⟩ := sorted ((numbering _).symm b)
    rw [he] at h
    exact ⟨i,j,hij,(edgeSpec hij b).mpr he,(rainPair i j hij.ne c).mp h⟩
  · rintro ⟨i,j,hij,he,hn⟩
    rw [(edgeSpec hij b).mp he]
    exact (rainPair i j (ne_of_lt (show i < j from hij)) c).mpr hn

private theorem repWitness {N l p t r d} (W : (Fin t → Bool) → ℕ → fam N)
    (hW : ∀ b j, good l p (W b j)) (o : ℕ) (v : Fin t → Fin r → Vec d) (τ : Fin t → Vec d)
    (lab : Fin t → Fin r → ℕ) :
    Rep (2^t*(t*(r*(bound l p*l.choose 2)))) (fun x : Graph N => ∃ b : Fin t → Bool,
      (W b o).Nonempty ∧ ∀ i, b i = true → τ i ∈ Submodule.span (ZMod 2)
        (v i '' {j | x ∈ cap (W b (lab i j))})) := by
  classical
  let pass (b : Fin t → Bool) (i : Fin t) (x : Graph N) :=
    τ i ∈ Submodule.span (ZMod 2) (v i '' {j | x ∈ cap (W b (lab i j))})
  have block (b : Fin t → Bool) (i : Fin t) :
      Rep (r*(bound l p*l.choose 2)) (fun x => b i = true → pass b i x) := by
    by_cases h : b i = true
    · apply repCongr (repSpan (v i) (τ i) (fun j x => x ∈ cap (W b (lab i j)))
        (fun j => repFamily _ (hW _ _))) (by simp)
      simp [h,pass]
    · exact repCongr (repConst True) le_rfl (by simp [h])
  have group (b : Fin t → Bool) : Rep (t*(r*(bound l p*l.choose 2)))
      (fun x => (W b o).Nonempty ∧ ∀ i, b i = true → pass b i x) := by
    by_cases h : (W b o).Nonempty
    · apply repCongr (repAll _ (block b)) (by simp)
      simp [h]
    · exact repCongr (repConst False) le_rfl (by simp [h])
  exact repCongr (repAny _ group) (by simp) (fun _ => Iff.rfl)

private theorem unionCount {I X : Type} [Fintype I] [DecidableEq X] (A : I → Finset X) (v : ℝ)
    (hv : ∀ i, ((A i).card : ℝ) ≤ v) :
    ((Finset.univ.biUnion A).card : ℝ) ≤ Fintype.card I * v := by
  calc
    _ ≤ ((∑ i, (A i).card : ℕ) : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ = ∑ i, ((A i).card : ℝ) := by norm_cast
    _ ≤ ∑ _i : I, v := Finset.sum_le_sum (fun i _ => hv i)
    _ = _ := by simp

private def readWire {N t} (D : Circuit) (x : Graph N) (b : Fin t → Bool) (a : ℕ) :=
  (D.wires (List.ofFn x ++ List.ofFn b)).getD a false

private theorem approxWire {k M l p t} (hl : 2 ≤ l) (hk : l < k) (hp : 2 ≤ p)
    (D : Circuit) (hm : MetaComplexity.Monotone2 D) :
    ∃ (W : (Fin t → Bool) → ℕ → fam (k*M)) (E : Finset (Fin k → Fin M))
      (Z : Finset (Col (k*M) (k-1))),
      (∀ b i, good l p (W b i)) ∧
      (E.card : ℝ) ≤ (2:ℝ)^t * D.size * (bound l p : ℝ)^2 * (M:ℝ)^(k-(l+1)) ∧
      (Z.card : ℝ) ≤ ((2:ℝ)^t * D.size * (bound l p : ℝ)^2 * (eps l (k-1))^p +
        2^t * eps l (k-1)) * Fintype.card (Col (k*M) (k-1)) ∧
      (∀ P ∉ E, ∀ b i, readWire D (planted (transV P)) b i = true →
        up (W b i) (transV P)) ∧
      (∀ c ∉ Z, ∀ b i, graphOf c ∈ cap (W b i) → readWire D (graphOf c) b i = true) ∧
      (∀ c ∉ Z, ∀ b, (W b D.output).Nonempty → readWire D (graphOf c) b D.output = true) := by
  classical
  let m := k-1
  have hm' : 0 < m := by dsimp [m]; omega
  let T := Fintype.card (Col (k*M) m)
  let _ : Nonempty (Fin m) := ⟨⟨0,hm'⟩⟩
  have hT : 0 < (T : ℝ) := by exact_mod_cast Fintype.card_pos
  choose W E Z hW hE hZ hP hN using fun b : Fin t → Bool =>
    circuit_approx (k := k) (M := M) b hl hp (fun x => by dsimp [weight]; positivity)
      (show 0 ≤ (eps l m)^p by dsimp [eps]; positivity) (compFrac hm' hp) D.gates hm
  let a (b : Fin t → Bool) := if h : (W b D.output).Nonempty then h.choose else ∅
  have ha (b) (h : (W b D.output).Nonempty) : a b ∈ W b D.output := by
    simpa only [a,dite_eq_left h] using h.choose_spec
  have hsmall b : (a b).card ≤ l := by
    by_cases h : (W b D.output).Nonempty
    · exact (hW b D.output).2 _ (ha b h)
    · simp [a,h]
  let err b := Finset.univ.filter (fun c : Col (k*M) m => graphOf c ∈ Z b)
  let miss b := Finset.univ.filter (fun c : Col (k*M) m => ¬rainbow (a b) c)
  let bad b := err b ∪ miss b
  have hbad b : ((bad b).card : ℝ) ≤ ((D.size : ℝ)*(bound l p : ℝ)^2*(eps l m)^p+eps l m)*T := by
    have h₁ := hZ b
    rw [massEq] at h₁
    have hh := (div_le_iff₀ hT).mp h₁
    have h₂ := fracFail hm' Finset.univ (a b) ∅ (hsmall b) (by simp [rainbow]) (by simp)
    have hu : ((bad b).card : ℝ) ≤ (err b).card + ((miss b).card : ℝ) := by
      exact_mod_cast Finset.card_union_le (err b) (miss b)
    change ((err b).card : ℝ) ≤ D.size * ((bound l p : ℝ)^2*(eps l m)^p)*T at hh
    simp only [Finset.card_univ] at h₂
    change ((miss b).card : ℝ) ≤ eps l m*T at h₂
    nlinarith only [hu,hh,h₂]
  refine ⟨W,Finset.univ.biUnion E,Finset.univ.biUnion bad,hW,?_,?_,?_,?_,?_⟩
  · have h := unionCount E ((D.size : ℝ)*((bound l p : ℝ)^2*(M:ℝ)^(k-(l+1))))
      (fun b => by exact_mod_cast hE b)
    simpa [mul_assoc] using h
  · have h := unionCount bad _ hbad
    simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] at h
    convert h using 1
    dsimp only [T,m]
    ring
  · intro P h b i hi
    exact hP b P (fun he => h (Finset.mem_biUnion.mpr ⟨b,Finset.mem_univ _,he⟩)) i hi
  · intro c h b i hi
    apply hN b (graphOf c) _ i hi
    intro hz
    exact h (Finset.mem_biUnion.mpr ⟨b,Finset.mem_univ _,Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩)⟩)
  · intro c h b hn
    have hb : c ∉ bad b := fun hh => h (Finset.mem_biUnion.mpr ⟨b,Finset.mem_univ _,hh⟩)
    have hr : rainbow (a b) c := by
      by_contra hh
      exact hb (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩))
    refine hN b (graphOf c) ?_ D.output ?_
    · intro hh
      exact hb (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩))
    · exact Finset.mem_biUnion.mpr ⟨a b,ha b hn,(graphClique _ _).mpr hr⟩

private theorem countPos {k M l p t s : ℕ} (hl : l < k)
    (E : Finset (Fin k → Fin M))
    (hE : (E.card : ℝ) ≤ (2:ℝ)^t*s*(bound l p : ℝ)^2*(M:ℝ)^(k-(l+1))) :
    (E.card : ℝ) ≤ (s:ℝ)*(bound l p : ℝ)^2*4^t/(M:ℝ)^(l+1)*(M:ℝ)^k := by
  by_cases hM : M = 0
  · subst M
    have he : E = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro f _
      exact Fin.elim0 (f ⟨0,by omega⟩)
    rw [he]
    simp
  have hpos : 0 < (M:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hM
  apply hE.trans
  have he : (M:ℝ)^k = (M:ℝ)^(k-(l+1))*(M:ℝ)^(l+1) := by
    rw [← pow_add, Nat.sub_add_cancel hl]
  rw [he]
  have hpow : (2:ℝ)^t ≤ (4:ℝ)^t := by gcongr; norm_num
  calc
    _ ≤ (4:ℝ)^t*s*(bound l p : ℝ)^2*(M:ℝ)^(k-(l+1)) := by gcongr
    _ = _ := by field_simp [ne_of_gt hpos]

private theorem epsEq (l m : ℕ) (hm : 0 < m) : eps l m = ((l*(l-1) : ℕ) : ℝ)/(2*(m:ℝ)) := by
  have h : l.choose 2 * 2 = l*(l-1) := by simpa using Nat.choose_succ_right_eq l 1
  rw [← h,Nat.cast_mul,Nat.cast_ofNat,eps]
  field_simp

private theorem countNeg {N l p t s m : ℕ} (hm : 0 < m) (Z : Finset (Col N m))
    (hZ : (Z.card : ℝ) ≤ ((2:ℝ)^t*s*(bound l p : ℝ)^2*(eps l m)^p+2^t*eps l m)*
      Fintype.card (Col N m)) :
    (Z.card : ℝ) ≤ ((s:ℝ)*(bound l p : ℝ)^2*4^t*(((l*(l-1) : ℕ) : ℝ)/(2*m))^p+
      2^t*(((l*(l-1) : ℕ) : ℝ)/(2*m)))*(m:ℝ)^N := by
  rw [epsEq _ _ hm] at hZ
  simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] at hZ
  apply hZ.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [mul_comm ((2:ℝ)^t) s,mul_assoc,mul_comm ((2:ℝ)^t),← mul_assoc]
  gcongr
  norm_num

private theorem listImage {n d} (ls : Rows n d) (x : Inp n) :
    (fun j : Fin ls.length => (ls.get j).2) '' {j | x (ls.get j).1 = true} = active ls x := by
  ext y
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact ⟨(ls.get j).1,List.getElem_mem _,hj⟩
  · rintro ⟨e,he,hx⟩
    obtain ⟨i,hi,hh⟩ := List.mem_iff_getElem.mp he
    exact ⟨⟨i,hi⟩,by simpa [List.get_eq_getElem,hh] using hx, congrArg Prod.snd hh⟩

private theorem cardCover {I : Type} [Fintype I] (S : Set I) (T : Finset I)
    (h : ∀ i, i ∈ S → i ∈ T) : (S.ncard : ℝ) ≤ T.card := by
  exact_mod_cast (Set.ncard_le_ncard (show S ⊆ (T : Set I) from h)).trans_eq (Set.ncard_coe_finset T)

private theorem upMem {N} {A : fam N} {K : Vert N} (h : up A K) : planted K ∈ cap A := by
  obtain ⟨a,ha,hs⟩ := h
  exact Finset.mem_biUnion.mpr ⟨a,ha,clique_antitone _ _ hs (planted_mem K)⟩

private theorem wireMono {N t} (D : Circuit) (hm : MetaComplexity.Monotone2 D) (x : Graph N)
    {a b : Fin t → Bool} (hab : a ≤ b) (i : ℕ) : readWire D x a i ≤ readWire D x b i :=
  lookup (gatesMono D.gates (fun G hG => by simpa using (hm G hG).1)
    (List.rel_append (inputs (x := x) (fun _ => le_rfl)) (inputs hab))) i

end PEqualNP.Outside.L_clb_523

theorem PEqualNP.Outside.L_clb_523 : ∀ (k M l p t r d Δ : ℕ) (D : PEqualNP.CircuitLowerBounds.Circuit)
  (v : Fin t → Fin r → (Fin d → ZMod 2)) (τ : Fin t → (Fin d → ZMod 2))
  (lab : Fin t → Fin r → ℕ) (pos : Fin t → ℕ) (level : Fin t → ℕ),
  2 ≤ l → l < k → 2 ≤ p → 1 ≤ t →
  PEqualNP.MetaComplexity.Monotone2 D →
  (∀ i : Fin t, level i < Δ) →
  (∀ (i : Fin t) (j : Fin r), lab i j < pos i) →
  (∀ (i : Fin t) (j : Fin r) (i' : Fin t),
    lab i j = k * M * (k * M - 1) / 2 + (i' : ℕ) → level i' < level i) →
  (∀ i : Fin t, ∀ G ∈ D.gates.take (pos i - (k * M * (k * M - 1) / 2 + t)), ∀ i' : Fin t,
    k * M * (k * M - 1) / 2 + (i' : ℕ) ∈ G.inputs → level i' < level i) →
  (∀ (P : Fin k → Fin M) (x : Fin (k * M * (k * M - 1) / 2) → Bool) (b : Fin t → Bool),
    (∀ e : Fin (k * M * (k * M - 1) / 2), x e = decide (∃ u₁ u₂ : Fin (k * M),
      (u₁ : ℕ) < (u₂ : ℕ) ∧ (u₂ : ℕ) * ((u₂ : ℕ) - 1) / 2 + (u₁ : ℕ) = (e : ℕ) ∧
      u₁ ∈ Finset.univ.image (fun i : Fin k => finProdFinEquiv (i, P i)) ∧
      u₂ ∈ Finset.univ.image (fun i : Fin k => finProdFinEquiv (i, P i)))) →
    (∀ i : Fin t, b i = true ↔ τ i ∈ Submodule.span (ZMod 2) (Set.image (v i)
      {j : Fin r | (D.wires (List.ofFn x ++ List.ofFn b)).getD (lab i j) false = true})) →
    D.eval (List.ofFn x ++ List.ofFn b) = true) →
  (∀ (χ : Fin (k * M) → Fin (k - 1)) (x : Fin (k * M * (k * M - 1) / 2) → Bool) (b : Fin t → Bool),
    (∀ e : Fin (k * M * (k * M - 1) / 2), x e = decide (∃ u₁ u₂ : Fin (k * M),
      (u₁ : ℕ) < (u₂ : ℕ) ∧ (u₂ : ℕ) * ((u₂ : ℕ) - 1) / 2 + (u₁ : ℕ) = (e : ℕ) ∧ χ u₁ ≠ χ u₂)) →
    (∀ i : Fin t, b i = true ↔ τ i ∈ Submodule.span (ZMod 2) (Set.image (v i)
      {j : Fin r | (D.wires (List.ofFn x ++ List.ofFn b)).getD (lab i j) false = true})) →
    D.eval (List.ofFn x ++ List.ofFn b) = false) →
  ∃ (E d' : ℕ) (w : Fin E → (Fin d' → ZMod 2)) (σ : Fin d' → ZMod 2)
    (lab' : Fin E → Fin (k * M * (k * M - 1) / 2)),
    E ≤ l.choose 2 * (r * (Nat.factorial l * (p - 1) ^ l) * 2 ^ t * (t + 1)) ^ Δ ∧
    ({P : Fin k → Fin M | ∀ x : Fin (k * M * (k * M - 1) / 2) → Bool,
        (∀ e : Fin (k * M * (k * M - 1) / 2), x e = decide (∃ u₁ u₂ : Fin (k * M),
          (u₁ : ℕ) < (u₂ : ℕ) ∧ (u₂ : ℕ) * ((u₂ : ℕ) - 1) / 2 + (u₁ : ℕ) = (e : ℕ) ∧
          u₁ ∈ Finset.univ.image (fun i : Fin k => finProdFinEquiv (i, P i)) ∧
          u₂ ∈ Finset.univ.image (fun i : Fin k => finProdFinEquiv (i, P i)))) →
        σ ∉ Submodule.span (ZMod 2) (Set.image w {j : Fin E | x (lab' j) = true})}.ncard : ℝ) ≤
      (D.size : ℝ) * ((Nat.factorial l * (p - 1) ^ l : ℕ) : ℝ) ^ 2 * 4 ^ t / (M : ℝ) ^ (l + 1) *
        (M : ℝ) ^ k ∧
    ({χ : Fin (k * M) → Fin (k - 1) | ∀ x : Fin (k * M * (k * M - 1) / 2) → Bool,
        (∀ e : Fin (k * M * (k * M - 1) / 2), x e = decide (∃ u₁ u₂ : Fin (k * M),
          (u₁ : ℕ) < (u₂ : ℕ) ∧ (u₂ : ℕ) * ((u₂ : ℕ) - 1) / 2 + (u₁ : ℕ) = (e : ℕ) ∧ χ u₁ ≠ χ u₂)) →
        σ ∈ Submodule.span (ZMod 2) (Set.image w {j : Fin E | x (lab' j) = true})}.ncard : ℝ) ≤
      ((D.size : ℝ) * ((Nat.factorial l * (p - 1) ^ l : ℕ) : ℝ) ^ 2 * 4 ^ t *
          (((l * (l - 1) : ℕ) : ℝ) / (2 * ((k - 1 : ℕ) : ℝ))) ^ p +
        2 ^ t * (((l * (l - 1) : ℕ) : ℝ) / (2 * ((k - 1 : ℕ) : ℝ)))) * ((k - 1 : ℕ) : ℝ) ^ (k * M) := by
  open PEqualNP.Outside.L_clb_523 in
  classical
  intro k M l p t r d Δ D v τ lab _ level hl hk hp ht hm hlevel _ _ _ hpos hneg
  obtain ⟨W,E,Z,hW,hE,hZ,hP,hN,ho⟩ := approxWire (t := t) (M := M) hl hk hp D hm
  obtain ⟨d',ls,u,hlen,hrep⟩ := repWitness W hW D.output v τ lab
  refine ⟨ls.length,d',fun j => (ls.get j).2,u,fun j => (ls.get j).1,?_,?_,?_⟩
  · have hΔ : 0 < Δ := (Nat.zero_le _).trans_lt (hlevel ⟨0,ht⟩)
    apply hlen.trans
    apply le_trans _ (Nat.mul_le_mul_left _ (Nat.le_pow hΔ))
    change 2^t*(t*(r*(bound l p*l.choose 2))) ≤ l.choose 2*(r*bound l p*2^t*(t+1))
    calc
      _ = l.choose 2*(r*bound l p*2^t*t) := by ring
      _ ≤ _ := by gcongr; omega
  · apply le_trans (cardCover _ E ?_) (countPos hk E hE)
    intro P h
    by_contra hn
    let x := planted (transV P)
    obtain ⟨b,_,hb⟩ := existsBits D hm lab v τ x (fun _ => false) (by simp)
    have out := hpos P x b (plantedSpec P) hb
    have hu := hP P hn b D.output out
    apply h x (plantedSpec P)
    rw [listImage,hrep]
    refine ⟨b,?_,fun i hi => ?_⟩
    · obtain ⟨a,ha,_⟩ := hu
      exact ⟨a,ha⟩
    · apply Submodule.span_mono (Set.image_mono ?_) ((hb i).mp hi)
      intro j hj
      exact upMem (hP P hn b (lab i j) hj)
  · apply le_trans (cardCover _ Z ?_) (countNeg (by omega : 0 < k-1) Z hZ)
    intro c h
    by_contra hn
    let x := graphOf c
    have hacc := h x (colorSpec c)
    rw [listImage,hrep] at hacc
    obtain ⟨a,ha,rows⟩ := hacc
    have hs i (hi : a i = true) : τ i ∈ Submodule.span (ZMod 2) (v i ''
        {j | readWire D x a (lab i j) = true}) := by
      apply Submodule.span_mono (Set.image_mono ?_) (rows i hi)
      intro j hj
      exact hN c hn a (lab i j) hj
    obtain ⟨b,hab,hb⟩ := existsBits D hm lab v τ x a hs
    have hout := Bool.le_iff_imp.mp (wireMono D hm x hab D.output) (ho c hn a ha)
    have hf := hneg c x b (colorSpec c) hb
    exact Bool.noConfusion (hout.symm.trans hf)
