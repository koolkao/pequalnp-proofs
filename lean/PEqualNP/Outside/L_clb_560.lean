import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_560

open PEqualNP.CircuitLowerBounds

private abbrev Bits (n : ℕ) := Fin n → Bool
private abbrev Sub (n : ℕ) := Finset (Fin n)

private def bits {n : ℕ} (s : Sub n) : Bits n := fun i => decide (i ∈ s)
private def supp {n : ℕ} (x : Bits n) : Sub n := Finset.univ.filter (fun i => x i = true)

private theorem mem_supp {n : ℕ} {x : Bits n} {i : Fin n} : i ∈ supp x ↔ x i = true := by
  simp [supp]

private theorem supp_bits {n : ℕ} (s : Sub n) : supp (bits s) = s := by
  ext
  simp [mem_supp, bits]

private theorem lookup {xs ys : List Bool} (h : List.Forall₂ (· ≤ ·) xs ys) (i : ℕ) :
    xs.getD i false ≤ ys.getD i false := by
  induction h generalizing i with
  | nil => exact le_rfl
  | cons hab _ ih => cases i with
    | zero => exact hab
    | succ i => exact ih i

private theorem inputs {n : ℕ} {x y : Bits n} (h : ∀ i, x i ≤ y i) :
    List.Forall₂ (· ≤ ·) (List.ofFn x) (List.ofFn y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    exact .cons (h 0) (ih (fun i => h i.succ))

private def ask (m : ℕ) (g : Gate) (l : List Bool) : Bits m :=
  fun i => l.getD (g.inputs.getD i.val 0) false

private def usual (g : Gate) (l : List Bool) :=
  g.op.eval (g.inputs.map (fun i => l.getD i false))

private theorem usualMono {g : Gate} (hg : g.op = .and ∨ g.op = .or)
    {l r : List Bool} (h : List.Forall₂ (· ≤ ·) l r) : usual g l ≤ usual g r := by
  apply Bool.le_iff_imp.mpr
  rcases hg with ha | ho
  · simp [usual, ha, GateOp.eval, List.all_eq_true]
    intro hall i hi
    exact Bool.le_iff_imp.mp (lookup h i) (hall i hi)
  · simp [usual, ho, GateOp.eval, List.any_eq_true]
    intro i hi hv
    exact ⟨i, hi, Bool.le_iff_imp.mp (lookup h i) hv⟩

private abbrev Rule := ℕ → Gate → List Bool → Bool

private def run {n : ℕ} (C : Circuit) (F : Rule) (x : Bits n) (k : ℕ) :=
  (C.gates.take k).foldl (fun l g => l ++ [F (l.length - n) g l]) (List.ofFn x)

private theorem run_len {n : ℕ} (C : Circuit) (F : Rule) (x : Bits n) {k : ℕ}
    (hk : k ≤ C.gates.length) : (run C F x k).length = n + k := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    have h : k < C.gates.length := hk
    unfold run
    rw [List.take_succ_eq_append_getElem h, List.foldl_append]
    change (_ ++ [_]).length = n + (k+1)
    rw [List.length_append]
    change (run C F x k).length + 1 = _
    rw [ih h.le]
    omega

private theorem run_step {n : ℕ} (C : Circuit) (F : Rule) (x : Bits n) {k : ℕ}
    (hk : k < C.gates.length) :
    run C F x (k+1) = run C F x k ++ [F k C.gates[k] (run C F x k)] := by
  have h := run_len C F x hk.le
  unfold run at *
  rw [List.take_succ_eq_append_getElem hk, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, h, Nat.add_sub_cancel_left]

private theorem reversal {n : ℕ} (C : Circuit) (F G : Rule) {x y : Bits n}
    (hxy : ∀ i, x i ≤ y i)
    (hl : (run C F x C.gates.length).getD C.output false = true)
    (hr : (run C G y C.gates.length).getD C.output false = false) :
    ∃ (k : ℕ) (hk : k < C.gates.length),
      List.Forall₂ (· ≤ ·) (run C F x k) (run C G y k) ∧
      F k C.gates[k] (run C F x k) = true ∧ G k C.gates[k] (run C G y k) = false := by
  by_contra! h
  have good (k : ℕ) (hk : k ≤ C.gates.length) :
      List.Forall₂ (· ≤ ·) (run C F x k) (run C G y k) := by
    induction k with
    | zero => simpa [run] using inputs hxy
    | succ k ih =>
      have lt : k < C.gates.length := hk
      have rel := ih lt.le
      rw [run_step C F x lt, run_step C G y lt]
      apply List.rel_append rel (.cons (Bool.le_iff_imp.mpr ?_) .nil)
      intro ht
      simpa using h k lt rel ht
  have bad := lookup (good _ le_rfl) C.output
  rw [hl, hr] at bad
  contradiction

private def code {n : ℕ} (y : Bits n) : Bits (2*n) :=
  fun p => if p.val < n then (List.ofFn y).getD p.val false
    else !((List.ofFn y).getD (p.val - n) false)

private def leftBit {n : ℕ} (u : Bits (2*n)) (i : Fin n) := u ⟨i.val, by omega⟩

private theorem code_left {n : ℕ} (y : Bits n) (i : Fin n) :
    leftBit (code y) i = y i := by
  simp [leftBit, code, i.isLt, List.length_ofFn]

private theorem code_right {n : ℕ} (y : Bits n) (i : Fin n) :
    code y ⟨n+i.val, by omega⟩ = !y i := by
  simp [code, List.length_ofFn, i.isLt]

private theorem code_le {n : ℕ} {y z : Bits n} (h : code y ≤ code z) : y = z := by
  funext i
  have p : y i ≤ z i := by simpa only [code_left] using (show leftBit (code y) i ≤ leftBit (code z) i from h _)
  have q := h (⟨n+i.val, by omega⟩ : Fin (2*n))
  rw [code_right, code_right] at q
  apply le_antisymm p
  apply Bool.le_iff_imp.mpr
  intro hz
  cases hy : y i
  · rw [hz, hy] at q
    exact (Bool.noConfusion (Bool.le_iff_imp.mp q rfl))
  · rfl

private theorem supp_mono {n : ℕ} {x y : Bits n} (h : ∀ i, x i = true → y i = true) :
    supp x ⊆ supp y := fun i hi => mem_supp.mpr (h i (mem_supp.mp hi))

private abbrev Increasing {m : ℕ} (f : Bits m → Bool) :=
  ∀ x y : Bits m, (∀ i, x i = true → y i = true) → f x = true → f y = true

private theorem unionBound {α β : Type*} [DecidableEq β] (s : Finset α)
    (f : α → Finset β) (k : ℕ) (h : ∀ a ∈ s, (f a).card ≤ k) :
    (s.biUnion f).card ≤ s.card * k := by
  calc
    _ ≤ ∑ a ∈ s, (f a).card := Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ s, k := Finset.sum_le_sum h
    _ = _ := by simp

private theorem countBound {n e w q : ℕ} (hn : e + w ≤ n)
    (j : ℕ) (_hj : 1 ≤ j) (hjw : j ≤ w)
    (M N : Sub n → Finset (Sub n))
    (sizeM : ∀ a, (M a).card ≤ q) (sizeN : ∀ b, (N b).card ≤ q)
    (meet : ∀ a b : Sub n, a.card = e → b.card = e + w → a ⊆ b →
      (∃ z ∈ M a, e + j ≤ z.card ∧ z ⊆ b) ∨ (∃ z ∈ N b, z.card < e + j ∧ a ⊆ z)) :
    n.choose e * (n - e).choose w ≤ q * (n.choose e * (n - e - j).choose (w - j) +
      n.choose (e + w) * (e + j - 1).choose (j - 1)) := by
  classical
  let k := n - (e + w)
  let A := (Finset.univ : Sub n).powersetCard e
  let B := (Finset.univ : Sub n).powersetCard (e + w)
  let row (a : Sub n) := ({a} : Finset (Sub n)) ×ˢ aᶜ.powersetCard k
  let hi (a : Sub n) := (M a).filter (fun z => e + j ≤ z.card)
  let lo (b : Sub n) := (N b).filter (fun z => z.card < e + j)
  let H (a : Sub n) := (hi a).biUnion (fun z => ({a} : Finset (Sub n)) ×ˢ zᶜ.powersetCard k)
  let L (b : Sub n) := (lo b).biUnion (fun z => z.powersetCard e ×ˢ ({bᶜ} : Finset (Sub n)))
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
    rcases meet a vᶜ (Finset.mem_powersetCard.mp ha).2 hb hab with ⟨z, hza, hz, hzb'⟩ | ⟨z, hzb, hz, haz⟩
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
  have high (a : Sub n) (_ha : a ∈ A) : (H a).card ≤ q * (n - e - j).choose k := by
    apply (unionBound (hi a) _ _ ?_).trans
    · exact Nat.mul_le_mul_right _ ((Finset.card_filter_le ..).trans (sizeM a))
    · intro z hz
      have h := (Finset.mem_filter.mp hz).2
      simpa [Finset.card_compl] using Nat.choose_le_choose k (show n - z.card ≤ n - e - j by omega)
  have low (b : Sub n) (_hb : b ∈ B) : (L b).card ≤ q * (e + j - 1).choose e := by
    apply (unionBound (lo b) _ _ ?_).trans
    · exact Nat.mul_le_mul_right _ ((Finset.card_filter_le ..).trans (sizeN b))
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

private noncomputable def liftL {n : ℕ} (f : Bits n → Bool) (u : Bits (2*n)) : Bool := by
  classical
  exact decide (∃ z, f z = true ∧ code z ≤ u)

private noncomputable def liftH {n : ℕ} (f : Bits n → Bool) (u : Bits (2*n)) : Bool := by
  classical
  exact decide (¬ ∃ z, f z = false ∧ u ≤ code z)

private theorem liftL_mono {n : ℕ} (f : Bits n → Bool) : Increasing (liftL f) := by
  classical
  intro x y h
  simp only [liftL, decide_eq_true_eq]
  rintro ⟨z, hz, hz'⟩
  exact ⟨z, hz, hz'.trans (fun i => Bool.le_iff_imp.mpr (h i))⟩

private theorem liftH_mono {n : ℕ} (f : Bits n → Bool) : Increasing (liftH f) := by
  classical
  intro x y h
  simp only [liftH, decide_eq_true_eq]
  rintro hx ⟨z, hz, hz'⟩
  exact hx ⟨z, hz, le_trans (show x ≤ y from fun i => Bool.le_iff_imp.mpr (h i)) hz'⟩

private theorem liftL_code {n : ℕ} (f : Bits n → Bool) (y : Bits n) :
    liftL f (code y) = f y := by
  classical
  cases h : f y with
  | false =>
    simp only [liftL, decide_eq_false_iff_not]
    rintro ⟨z,hz,hle⟩
    rw [code_le hle,h] at hz
    contradiction
  | true => exact decide_eq_true ⟨y,h,le_rfl⟩

private theorem liftH_code {n : ℕ} (f : Bits n → Bool) (y : Bits n) :
    liftH f (code y) = f y := by
  classical
  cases h : f y with
  | false =>
    simp only [liftH, decide_eq_false_iff_not, not_not]
    exact ⟨y,h,le_rfl⟩
  | true =>
    simp only [liftH, decide_eq_true_eq]
    rintro ⟨z,hz,hle⟩
    rw [← code_le hle,h] at hz
    contradiction

private theorem pin {n : ℕ} {f g : Bits n → Bool} {u v : Bits (2*n)} (h : u ≤ v)
    (hl : liftL f u = true) (hr : liftH g v = false) :
    ∃ z, u = code z ∧ v = code z ∧ f z = true ∧ g z = false := by
  classical
  simp only [liftL, decide_eq_true_eq] at hl
  simp only [liftH, decide_eq_false_iff_not, not_not] at hr
  obtain ⟨z,hz,hzu⟩ := hl
  obtain ⟨y,hy,hvy⟩ := hr
  obtain rfl := code_le (hzu.trans (h.trans hvy))
  exact ⟨z,le_antisymm (h.trans hvy) hzu,le_antisymm hvy (hzu.trans h),hz,hy⟩

private def fL {n : ℕ} (c : ℕ) (s : Sub n) (x : Bits n) :=
  decide (s ⊆ supp x ∨ c ≤ (supp x).card)

private def fH {n : ℕ} (c : ℕ) (t : Sub n) (x : Bits n) :=
  decide (¬ supp x ⊆ t ∧ c ≤ (supp x).card)

private theorem fL_mono {n : ℕ} (c : ℕ) (s : Sub n) : Increasing (fL c s) := by
  intro x y h
  have m := supp_mono h
  simp only [fL, decide_eq_true_eq]
  exact Or.imp (fun hs => hs.trans m) (fun hc => hc.trans (Finset.card_le_card m))

private theorem fH_mono {n : ℕ} (c : ℕ) (t : Sub n) : Increasing (fH c t) := by
  intro x y h
  have m := supp_mono h
  simp only [fH, decide_eq_true_eq]
  exact fun ⟨hx,hc⟩ => ⟨fun hy => hx (m.trans hy), hc.trans (Finset.card_le_card m)⟩

private def rule {n : ℕ} (A B : Finset ℕ) (D E : Bits (2*n) → Bool) : Rule :=
  fun k g l => if k ∈ A then D (ask (2*n) g l) else if k ∈ B then E (ask (2*n) g l)
    else usual g l

private noncomputable def lower {n : ℕ} (A B : Finset ℕ) (c : ℕ) (s : Sub n) :=
  rule A B (liftL (fL c s)) (liftL (fun z => !(fL c s z)))

private noncomputable def upper {n : ℕ} (A B : Finset ℕ) (c : ℕ) (t : Sub n) :=
  rule A B (liftH (fH c t)) (liftH (fun z => !(fH c t z)))

private def query {n : ℕ} (C : Circuit) (F : Rule) (s : Sub n) (k : ℕ) :=
  supp (leftBit (ask (2*n) (C.gates.getD k ⟨.and, []⟩) (run C F (bits s) k)))

private theorem cross {n c : ℕ} (C : Circuit) (A B : Finset ℕ) (s t : Sub n)
    (hst : s ⊆ t)
    (hg : ∀ j : Fin C.gates.length, j.val ∉ A → j.val ∉ B →
      (C.gates.get j).op = .and ∨ (C.gates.get j).op = .or)
    (hl : (run C (lower A B c s) (bits s) C.gates.length).getD C.output false = true)
    (hr : (run C (upper A B c t) (bits t) C.gates.length).getD C.output false = false) :
    (∃ k ∈ A, c ≤ (query C (lower A B c s) s k).card ∧ query C (lower A B c s) s k ⊆ t) ∨
    (∃ k ∈ A, (query C (upper A B c t) t k).card < c ∧ s ⊆ query C (upper A B c t) t k) := by
  have hle (i : Fin n) : bits s i ≤ bits t i := by
    apply Bool.le_iff_imp.mpr
    simpa [bits] using (show i ∈ s → i ∈ t from fun hi => hst hi)
  obtain ⟨k, hk, h, hp, hq⟩ := reversal C _ _ hle hl hr
  let u := ask (2*n) C.gates[k] (run C (lower A B c s) (bits s) k)
  let v := ask (2*n) C.gates[k] (run C (upper A B c t) (bits t) k)
  have huv : u ≤ v := fun _ => lookup h _
  by_cases ha : k ∈ A
  · simp only [lower, upper, rule, ha, ↓reduceIte] at hp hq
    obtain ⟨z, hu, hv, hz, ht⟩ := pin huv hp hq
    simp only [fL, decide_eq_true_eq] at hz
    simp only [fH, decide_eq_false_iff_not] at ht
    have lu : query C (lower A B c s) s k = supp z := by
      unfold query
      rw [List.getD_eq_getElem _ _ hk]
      change supp (leftBit u) = _
      rw [hu, show leftBit (code z) = z by funext i; exact code_left z i]
    have lv : query C (upper A B c t) t k = supp z := by
      unfold query
      rw [List.getD_eq_getElem _ _ hk]
      change supp (leftBit v) = _
      rw [hv, show leftBit (code z) = z by funext i; exact code_left z i]
    by_cases hc : c ≤ (supp z).card
    · exact Or.inl ⟨k,ha,lu ▸ hc,lu ▸ (by by_contra bad; exact ht ⟨bad,hc⟩)⟩
    · exact Or.inr ⟨k,ha,lv ▸ Nat.lt_of_not_ge hc,lv ▸ hz.resolve_right hc⟩
  · by_cases hb : k ∈ B
    · simp only [lower, upper, rule, ha, hb, ↓reduceIte] at hp hq
      obtain ⟨z, _, _, hz, ht⟩ := pin huv hp hq
      simp [fL] at hz
      simp [fH] at ht
      omega
    · simp only [lower, upper, rule, ha, hb, ↓reduceIte] at hp hq
      have hm := usualMono (hg ⟨k,hk⟩ ha hb) h
      change usual C.gates[k] _ ≤ usual C.gates[k] _ at hm
      change usual C.gates[k] (run C (lower A B c s) (bits s) k) = true at hp
      change usual C.gates[k] (run C (upper A B c t) (bits t) k) = false at hq
      rw [hp,hq] at hm
      contradiction

end PEqualNP.Outside.L_clb_560

theorem PEqualNP.Outside.L_clb_560 : ∃ δ : ℝ, 0 < δ ∧
  ∀ (n w : ℕ) (Γ : PEqualNP.CircuitLowerBounds.Circuit) (O1 O2 : Finset ℕ),
  2 ≤ w → 2 * w ≤ n →
  (∀ j : Fin Γ.gates.length, (j : ℕ) ∉ O1 → (j : ℕ) ∉ O2 →
    (Γ.gates.get j).op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
    (Γ.gates.get j).inputs.length ≤ 2) →
  (∀ (f : (Fin n → Bool) → Bool) (D D' : (Fin (2 * n) → Bool) → Bool),
    (∀ x y : Fin n → Bool, (∀ i : Fin n, x i = true → y i = true) → f x = true → f y = true) →
    (∀ u v : Fin (2 * n) → Bool, (∀ p : Fin (2 * n), u p = true → v p = true) →
      D u = true → D v = true) →
    (∀ u v : Fin (2 * n) → Bool, (∀ p : Fin (2 * n), u p = true → v p = true) →
      D' u = true → D' v = true) →
    (∀ y : Fin n → Bool,
      D (fun p : Fin (2 * n) => if (p : ℕ) < n then (List.ofFn y).getD (p : ℕ) false
        else !((List.ofFn y).getD ((p : ℕ) - n) false)) = f y) →
    (∀ y : Fin n → Bool,
      D' (fun p : Fin (2 * n) => if (p : ℕ) < n then (List.ofFn y).getD (p : ℕ) false
        else !((List.ofFn y).getD ((p : ℕ) - n) false)) = !(f y)) →
    ∀ x : Fin n → Bool,
      ((Finset.univ.filter (fun i : Fin n => x i = true)).card = n / 2 → f x = true →
        (Γ.gates.foldl (fun (wl : List Bool) (g : PEqualNP.CircuitLowerBounds.Gate) =>
          wl ++ [if wl.length - n ∈ O1
            then D (fun p : Fin (2 * n) => wl.getD (g.inputs.getD (p : ℕ) 0) false)
            else if wl.length - n ∈ O2
            then D' (fun p : Fin (2 * n) => wl.getD (g.inputs.getD (p : ℕ) 0) false)
            else g.op.eval (g.inputs.map (fun i => wl.getD i false))]) (List.ofFn x)).getD
          Γ.output false = true) ∧
      ((Finset.univ.filter (fun i : Fin n => x i = true)).card = n / 2 + w → f x = false →
        (Γ.gates.foldl (fun (wl : List Bool) (g : PEqualNP.CircuitLowerBounds.Gate) =>
          wl ++ [if wl.length - n ∈ O1
            then D (fun p : Fin (2 * n) => wl.getD (g.inputs.getD (p : ℕ) 0) false)
            else if wl.length - n ∈ O2
            then D' (fun p : Fin (2 * n) => wl.getD (g.inputs.getD (p : ℕ) 0) false)
            else g.op.eval (g.inputs.map (fun i => wl.getD i false))]) (List.ofFn x)).getD
          Γ.output false = false)) →
  δ * ((n : ℝ) / (2 * (w : ℝ))) ^ (δ * (w : ℝ)) ≤ ((O1 ∪ O2).card : ℝ) := by
  open PEqualNP.Outside.L_clb_560 in
  classical
  refine ⟨1/2, by norm_num, ?_⟩
  intro n w C A B hw hn hg correct
  let e := n / 2
  have hbound := halfBound (n := n) (e := e) (w := w) (q := A.card) (by omega)
    (by dsimp [e]; omega) rfl hn (by
      intro j hj hjw
      let c := e + j
      let M (a : Sub n) := A.image (query C (lower A B c a) a)
      let N (b : Sub n) := A.image (query C (upper A B c b) b)
      apply countBound (by dsimp [e]; omega) j hj hjw M N
        (fun _ => Finset.card_image_le) (fun _ => Finset.card_image_le)
      intro a b ha hb hab
      have hl := correct (fL c a) _ _ (fL_mono c a) (liftL_mono _) (liftL_mono _)
        (liftL_code _) (liftL_code (fun z => !(fL c a z))) (bits a)
      have hr := correct (fH c b) _ _ (fH_mono c b) (liftH_mono _) (liftH_mono _)
        (liftH_code _) (liftH_code (fun z => !(fH c b z))) (bits b)
      have hl' := hl.1 (show (supp (bits a)).card = e by rwa [supp_bits])
        (by simp [fL,supp_bits])
      have hr' := hr.2 (show (supp (bits b)).card = e+w by rwa [supp_bits])
        (by simp [fH,supp_bits])
      have h := cross (c := c) C A B a b hab (fun k ha hb => (hg k ha hb).1)
        (by unfold run; rw [List.take_length]; exact hl')
        (by unfold run; rw [List.take_length]; exact hr')
      rcases h with ⟨k,hk,hc,hs⟩ | ⟨k,hk,hc,hs⟩
      · exact Or.inl ⟨_,Finset.mem_image_of_mem _ hk,hc,hs⟩
      · exact Or.inr ⟨_,Finset.mem_image_of_mem _ hk,hc,hs⟩)
  have wp : 0 < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
  have hbase : 1 ≤ (n : ℝ)/(2*(w : ℝ)) := by
    apply (le_div_iff₀ (by positivity)).mpr
    simpa using (show 2*(w : ℝ) ≤ n by exact_mod_cast hn)
  have hd : (w : ℝ) ≤ 2 * (((w+1)/2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : w ≤ 2*((w+1)/2))
  have hp := Real.rpow_le_rpow_of_exponent_le hbase
    (show (1/2 : ℝ)*w ≤ (((w+1)/2 : ℕ) : ℝ) by linarith)
  rw [Real.rpow_natCast] at hp
  exact ((mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 1/2)).trans hbound).trans
    (by exact_mod_cast Finset.card_le_card (Finset.subset_union_left (s₁ := A) (s₂ := B)))
