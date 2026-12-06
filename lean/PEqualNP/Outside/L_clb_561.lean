import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_561

private abbrev Pt (n : ℕ) := Finset (Fin n)

private def supp {n : ℕ} (x : Fin n → Bool) : Pt n :=
  Finset.univ.filter (fun i => x i = true)

private def bits {n : ℕ} (a : Pt n) (i : Fin n) := decide (i ∈ a)

private theorem supp_bits {n : ℕ} (a : Pt n) : supp (bits a) = a := by
  ext i
  simp [supp, bits]

private theorem sub_iff {n : ℕ} {x y : Fin n → Bool} :
    supp x ⊆ supp y ↔ ∀ i, x i = true → y i = true := by
  change (∀ ⦃i⦄, i ∈ supp x → i ∈ supp y) ↔ _
  simp [supp]

private theorem unionBound {α β : Type*} [DecidableEq β] (s : Finset α)
    (f : α → Finset β) (k : ℕ) (h : ∀ a ∈ s, (f a).card ≤ k) :
    (s.biUnion f).card ≤ s.card * k := by
  calc
    _ ≤ ∑ a ∈ s, (f a).card := Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ s, k := Finset.sum_le_sum h
    _ = _ := by simp

private theorem countBound {n e w q : ℕ} (hn : e + w ≤ n)
    (M : Pt n → Finset (Pt n))
    (size : ∀ a, e ≤ a.card → a.card ≤ e + w → (M a).card ≤ q)
    (j : ℕ) (hj : 1 ≤ j) (hjw : j ≤ w)
    (meet : ∀ a b : Pt n, a.card = e → b.card = e + w → a ⊆ b →
      (∃ z ∈ M a, e + j ≤ z.card ∧ z ⊆ b) ∨
      (∃ z ∈ M b, z.card < e + j ∧ a ⊆ z)) :
    n.choose e * (n - e).choose w ≤ q * (n.choose e * (n - e - j).choose (w - j) +
      n.choose (e + w) * (e + j - 1).choose (j - 1)) := by
  classical
  let k := n - (e + w)
  let A := (Finset.univ : Pt n).powersetCard e
  let B := (Finset.univ : Pt n).powersetCard (e + w)
  let row (a : Pt n) := ({a} : Finset (Pt n)) ×ˢ aᶜ.powersetCard k
  let hi (a : Pt n) := (M a).filter (fun z => e + j ≤ z.card)
  let lo (b : Pt n) := (M b).filter (fun z => z.card < e + j)
  let H (a : Pt n) := (hi a).biUnion (fun z => ({a} : Finset (Pt n)) ×ˢ zᶜ.powersetCard k)
  let L (b : Pt n) := (lo b).biUnion (fun z => z.powersetCard e ×ˢ ({bᶜ} : Finset (Pt n)))
  have hA : A.card = n.choose e := by simp [A]
  have hB : B.card = n.choose (e + w) := by simp [B]
  have sym₁ : (n - e).choose k = (n - e).choose w := by
    rw [show k = n - e - w by dsimp [k]; omega, Nat.choose_symm (by omega)]
  have sym₂ : (n - e - j).choose k = (n - e - j).choose (w - j) := by
    rw [show k = n - e - j - (w - j) by dsimp [k]; omega, Nat.choose_symm (by omega)]
  have sym₃ : (e + j - 1).choose e = (e + j - 1).choose (j - 1) :=
    Nat.choose_symm_of_eq_add (by omega)
  have total : (A.biUnion row).card = n.choose e * (n - e).choose w := by
    rw [Finset.card_biUnion]
    · calc
        _ = ∑ _a ∈ A, (n - e).choose w := by
          apply Finset.sum_congr rfl
          intro a ha
          have he := (Finset.mem_powersetCard.mp ha).2
          simpa [row, Finset.card_compl, he] using sym₁
        _ = _ := by simp [hA]
    · intro a _ b _ hab
      apply Finset.disjoint_left.mpr
      rintro ⟨u,v⟩ hu hv
      simp only [row, Finset.mem_product, Finset.mem_singleton] at hu hv
      exact hab (hu.1.symm.trans hv.1)
  have cover : A.biUnion row ⊆ A.biUnion H ∪ B.biUnion L := by
    rintro ⟨u,v⟩ huv
    obtain ⟨a, ha, hav⟩ := Finset.mem_biUnion.mp huv
    obtain ⟨hua, hv⟩ := Finset.mem_product.mp hav
    have hua' : u = a := Finset.mem_singleton.mp hua
    subst u
    obtain ⟨hva, hvk⟩ := Finset.mem_powersetCard.mp hv
    have hb : vᶜ.card = e + w := by
      simp only [Finset.card_compl, Fintype.card_fin, hvk, k]
      omega
    have hab : a ⊆ vᶜ := by
      intro i hi
      exact Finset.mem_compl.mpr (fun h => Finset.mem_compl.mp (hva h) hi)
    rcases meet a vᶜ (Finset.mem_powersetCard.mp ha).2 hb hab with
      ⟨z, hza, hz, hzb'⟩ | ⟨z, hzb, hz, haz⟩
    · apply Finset.mem_union_left
      apply Finset.mem_biUnion.mpr ⟨a, ha, ?_⟩
      apply Finset.mem_biUnion.mpr ⟨z, Finset.mem_filter.mpr ⟨hza, hz⟩, ?_⟩
      apply Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, Finset.mem_powersetCard.mpr ⟨?_, hvk⟩⟩
      intro i hi
      exact Finset.mem_compl.mpr (fun h => Finset.mem_compl.mp (hzb' h) hi)
    · apply Finset.mem_union_right
      have hvB : vᶜ ∈ B := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hb⟩
      apply Finset.mem_biUnion.mpr ⟨vᶜ, hvB, ?_⟩
      apply Finset.mem_biUnion.mpr ⟨z, Finset.mem_filter.mpr ⟨hzb, by omega⟩, ?_⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨haz, (Finset.mem_powersetCard.mp ha).2⟩, by simp⟩
  have high (a : Pt n) (ha : a ∈ A) : (H a).card ≤ q * (n - e - j).choose k := by
    have he := (Finset.mem_powersetCard.mp ha).2
    apply (unionBound (hi a) _ _ ?_).trans
    · exact Nat.mul_le_mul_right _ ((Finset.card_filter_le ..).trans (size a (by omega) (by omega)))
    · intro z hz
      have h := (Finset.mem_filter.mp hz).2
      simpa [Finset.card_compl] using Nat.choose_le_choose k (show n - z.card ≤ n - e - j by omega)
  have low (b : Pt n) (hb : b ∈ B) : (L b).card ≤ q * (e + j - 1).choose e := by
    have he := (Finset.mem_powersetCard.mp hb).2
    apply (unionBound (lo b) _ _ ?_).trans
    · exact Nat.mul_le_mul_right _ ((Finset.card_filter_le ..).trans (size b (by omega) (by omega)))
    · intro z hz
      have h := (Finset.mem_filter.mp hz).2
      simpa using Nat.choose_le_choose e (show z.card ≤ e + j - 1 by omega)
  have bound := (Finset.card_le_card cover).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add (unionBound A H _ high) (unionBound B L _ low)))
  rw [total, hA, hB, sym₂, sym₃] at bound
  linear_combination bound

private theorem shrink (r : ℝ) (hr : 1 ≤ r) (j a b : ℕ) (hj : j ≤ b)
    (hab : r * b ≤ a) :
    (((a - j).choose (b - j) : ℕ) : ℝ) * r ^ j ≤ a.choose b := by
  induction j generalizing a b with
  | zero => simp
  | succ j ih =>
    cases b with
    | zero => omega
    | succ b =>
      have ha : 0 < a := by
        push_cast at hab
        by_contra! h
        have he : a = 0 := by omega
        rw [he] at hab
        simp only [Nat.cast_zero] at hab
        nlinarith [mul_nonneg (show 0 ≤ r by linarith) (Nat.cast_nonneg (α := ℝ) b)]
      obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
      push_cast at hab
      have h := ih a b (by omega) (by nlinarith)
      have recNat := Nat.choose_mul (n := a + 1) (k := b + 1) (s := 1) (by omega)
      simp only [Nat.choose_one_right, Nat.add_sub_cancel] at recNat
      have recReal : (((a + 1).choose (b + 1) : ℕ) : ℝ) * (b + 1) =
          (a + 1 : ℝ) * a.choose b := by exact_mod_cast recNat
      have step : (a.choose b : ℝ) * r ≤ (a + 1).choose (b + 1) := by
        apply (mul_le_mul_iff_left₀ (show 0 < (b : ℝ) + 1 by positivity)).mp
        rw [recReal, mul_assoc]
        simpa [mul_comm] using mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg (a.choose b))
      simp only [Nat.succ_sub_succ_eq_sub, pow_succ, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right h (by linarith)).trans step

private theorem halfBound {n e w q : ℕ} (hw : 1 ≤ w) (hn : e + w ≤ n)
    (he : e = n / 2) (hwn : 2 * w ≤ n)
    (count : ∀ j : ℕ, 1 ≤ j → j ≤ w → n.choose e * (n-e).choose w ≤
      q * (n.choose e * (n-e-j).choose (w-j) + n.choose (e+w) * (e+j-1).choose (j-1))) :
    (1 / 2 : ℝ) * ((n : ℝ) / (2 * (w : ℝ))) ^ ((w + 1) / 2) ≤ q := by
  let j := (w + 1) / 2
  have hj : 1 ≤ j := by dsimp [j]; omega
  have hjw : j ≤ w := by dsimp [j]; omega
  have hd : e + j - 1 ≤ e + w - j := by dsimp [j]; omega
  let r := (n : ℝ) / (2 * (w : ℝ))
  have wp : 0 < (w : ℝ) := by exact_mod_cast (show 0 < w by omega)
  have hr : 1 ≤ r := by
    apply (le_div_iff₀ (by positivity)).mpr
    simpa using (show 2 * (w : ℝ) ≤ n by exact_mod_cast hwn)
  have rw2 : r * (w : ℝ) = (n : ℝ) / 2 := by
    dsimp [r]
    field_simp
  have h₁ := shrink r hr j (n-e) w hjw (by
    rw [rw2, div_le_iff₀ (by norm_num)]
    exact_mod_cast (show n ≤ (n-e)*2 by omega))
  have h₂ := shrink r hr j (e+w) w hjw (by
    rw [rw2, div_le_iff₀ (by norm_num)]
    exact_mod_cast (show n ≤ (e+w)*2 by omega))
  have small : (e+j-1).choose (j-1) ≤ (e+w-j).choose (w-j) := by
    rw [Nat.choose_symm_of_eq_add (n := e+j-1) (b := e) (by omega),
      Nat.choose_symm_of_eq_add (n := e+w-j) (a := w-j) (b := e) (by omega)]
    exact Nat.choose_le_choose e hd
  have h₃ := (mul_le_mul_of_nonneg_right (show ((e+j-1).choose (j-1) : ℝ) ≤
    (e+w-j).choose (w-j) by exact_mod_cast small) (show 0 ≤ r ^ j by positivity)).trans h₂
  have doubleCount : n.choose (e+w) * (e+w).choose w = n.choose e * (n-e).choose w := by
    rw [Nat.choose_symm_of_eq_add (n := e+w) (a := w) (b := e) (by omega),
      Nat.choose_mul (by omega), Nat.add_sub_cancel_left]
  let T : ℝ := (n.choose e : ℝ) * (n-e).choose w
  have Tpos : 0 < T := by
    apply mul_pos <;> exact_mod_cast Nat.choose_pos (by omega)
  have dx : (n.choose (e+w) : ℝ) * (e+w).choose w = T := by dsimp only [T]; exact_mod_cast doubleCount
  have c := count j hj hjw
  have cR : T ≤ (q : ℝ) * ((n.choose e : ℝ) * (n-e-j).choose (w-j) +
      (n.choose (e+w) : ℝ) * (e+j-1).choose (j-1)) := by dsimp only [T]; exact_mod_cast c
  have u := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) (n.choose e))
  have v := mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α := ℝ) (n.choose (e+w)))
  rw [dx] at v
  have uv := mul_le_mul_of_nonneg_left (add_le_add u v) (Nat.cast_nonneg (α := ℝ) q)
  have cp := mul_le_mul_of_nonneg_right cR (show 0 ≤ r^j by positivity)
  change (1 / 2 : ℝ) * r ^ j ≤ q
  apply (mul_le_mul_iff_left₀ Tpos).mp
  dsimp only [T] at *
  linarith only [uv, cp]

private abbrev Vec (n : ℕ) := Fin n → Bool

private def run {n : ℕ} (step : List Bool → Vec n) (C : Vec n → Bool) (k : ℕ) :=
  (List.range k).foldl (fun (a : List Bool) (_ : ℕ) => a ++ [C (step a)]) []

private def queries {n : ℕ} (step : List Bool → Vec n) (C : Vec n → Bool) (k : ℕ) :=
  (Finset.range k).image (fun i => step (run step C i))

private theorem replay {n : ℕ} (step : List Bool → Vec n) (C D : Vec n → Bool) (k : ℕ)
    (h : ∀ z ∈ queries step C k, C z = D z) : run step C k = run step D k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have agree (i : ℕ) (hi : i < k+1) := h (step (run step C i))
      (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi))
    have old := ih (by
      rintro z hz
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
      exact agree i (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)))
    have last := agree k (Nat.lt_succ_self k)
    simp only [run, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change run step C k ++ [C (step (run step C k))] = run step D k ++ [D (step (run step D k))]
    rw [last, old]

private theorem adaptive {n e w q : ℕ} (nxt : Vec n → List Bool → Vec n)
    (out : Vec n → List Bool → Bool)
    (fixes : ∀ C : Vec n → Bool, (∀ x y, e ≤ (supp x).card → (supp y).card ≤ e+w →
        supp x ⊆ supp y → C x = true → C y = true) →
      ∀ x, e ≤ (supp x).card → (supp x).card ≤ e+w → out x (run (nxt x) C q) = C x)
    (mono : ∀ (C : Vec n → Bool) x y, e ≤ (supp x).card → (supp y).card ≤ e+w →
      supp x ⊆ supp y → out x (run (nxt x) C q) = true → out y (run (nxt y) C q) = true)
    (hn : e+w ≤ n) (hw : 1 ≤ w) (j : ℕ) (hj : 1 ≤ j) (hjw : j ≤ w) :
    n.choose e * (n-e).choose w ≤
      q * (n.choose e * (n-e-j).choose (w-j) + n.choose (e+w) * (e+j-1).choose (j-1)) := by
  classical
  let C (a : Pt n) (z : Vec n) := decide (e+j ≤ (supp z).card ∨ a ⊆ supp z)
  let D (b : Pt n) (z : Vec n) := decide (e+j ≤ (supp z).card ∧ ¬ supp z ⊆ b)
  let N (a : Pt n) := queries (nxt (bits a)) (if a.card = e then C a else D a) q
  let M (a : Pt n) := (N a).image supp
  apply countBound hn M (by
    intro a _ _
    exact Finset.card_image_le.trans (Finset.card_image_le.trans (Finset.card_range q).le)) j hj hjw
  intro a b ha hb hab
  have hbe : b.card ≠ e := by omega
  have fc := fixes (C a) (by
    intro x y _ _ h
    simp only [C, decide_eq_true_eq]
    exact Or.imp (fun h' => h'.trans (Finset.card_le_card h)) (fun h' => h'.trans h))
    (bits a) (by simp [supp_bits, ha]) (by simp [supp_bits, ha])
  have fd := fixes (D b) (by
    intro x y _ _ h
    simp only [D, decide_eq_true_eq]
    exact fun h' => ⟨h'.1.trans (Finset.card_le_card h), fun h'' => h'.2 (h.trans h'')⟩)
    (bits b) (by simp [supp_bits, hb]) (by simp [supp_bits, hb])
  rw [show C a (bits a) = true by simp [C, supp_bits]] at fc
  rw [show D b (bits b) = false by simp [D, supp_bits]] at fd
  by_contra bad
  let G (z : Vec n) := if z ∈ N a then C a z else D b z
  have eqA := replay (nxt (bits a)) (C a) G q (by
    intro z hz
    have h : z ∈ N a := by simpa [N, ha] using hz
    simp [G, h])
  have eqB := replay (nxt (bits b)) (D b) G q (by
    intro z hz
    by_cases h : z ∈ N a
    · have h' : z ∈ N b := by simpa [N, hbe] using hz
      by_cases big : e+j ≤ (supp z).card
      · have exc : ¬ supp z ⊆ b := fun hs =>
          bad (Or.inl ⟨supp z, Finset.mem_image_of_mem _ h, big, hs⟩)
        simp [G, h, C, D, big, exc]
      · have exc : ¬ a ⊆ supp z := fun hs =>
          bad (Or.inr ⟨supp z, Finset.mem_image_of_mem _ h', by omega, hs⟩)
        simp [G, h, C, D, big, exc]
    · simp [G, h])
  rw [eqA] at fc
  rw [eqB] at fd
  have hy := mono G (bits a) (bits b) (by simp [supp_bits, ha]) (by simp [supp_bits, hb])
    (by simpa [supp_bits] using hab) fc
  simp [fd] at hy

end PEqualNP.Outside.L_clb_561

theorem PEqualNP.Outside.L_clb_561 : ∀ (n e w q : ℕ) (nxt : (Fin n → Bool) → List Bool → (Fin n → Bool))
  (out : (Fin n → Bool) → List Bool → Bool),
  1 ≤ n → 1 ≤ w → e = n / 2 → 2 * w ≤ n →
  (∀ (x : Fin n → Bool) (a : List Bool),
    e ≤ (Finset.univ.filter (fun i : Fin n => nxt x a i = true)).card ∧
    (Finset.univ.filter (fun i : Fin n => nxt x a i = true)).card ≤ e + w) →
  (∀ C : (Fin n → Bool) → Bool,
    (∀ x y : Fin n → Bool,
      e ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card →
      (Finset.univ.filter (fun i : Fin n => y i = true)).card ≤ e + w →
      (∀ i : Fin n, x i = true → y i = true) → C x = true → C y = true) →
    ∀ x : Fin n → Bool,
      e ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card →
      (Finset.univ.filter (fun i : Fin n => x i = true)).card ≤ e + w →
      out x ((List.range q).foldl (fun (a : List Bool) (_ : ℕ) => a ++ [C (nxt x a)]) []) = C x) →
  (∀ (C : (Fin n → Bool) → Bool) (x y : Fin n → Bool),
    e ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card →
    (Finset.univ.filter (fun i : Fin n => y i = true)).card ≤ e + w →
    (∀ i : Fin n, x i = true → y i = true) →
    out x ((List.range q).foldl (fun (a : List Bool) (_ : ℕ) => a ++ [C (nxt x a)]) []) = true →
    out y ((List.range q).foldl (fun (a : List Bool) (_ : ℕ) => a ++ [C (nxt y a)]) []) = true) →
  (1 / 2 : ℝ) * ((n : ℝ) / (2 * (w : ℝ))) ^ ((w + 1) / 2) ≤ (q : ℝ) := by
  intro n e w q nxt out _ hw he hwn _ fixes mono
  have hn : e+w ≤ n := by omega
  apply L_clb_561.halfBound hw hn he hwn
  exact L_clb_561.adaptive nxt out
    (fun C h => fixes C (fun x y hx hy hxy => h x y hx hy (L_clb_561.sub_iff.mpr hxy)))
    (fun C x y hx hy hxy => mono C x y hx hy (L_clb_561.sub_iff.mp hxy)) hn hw
