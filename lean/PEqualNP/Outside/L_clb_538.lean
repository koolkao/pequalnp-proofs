import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_538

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

private def lowF {n : ℕ} (s : Sub n) (x : Bits n) := decide (s ⊆ supp x)
private def highF {n : ℕ} (t : Sub n) (x : Bits n) := decide (¬ supp x ⊆ t)

private noncomputable def lowD {n : ℕ} (s : Sub n) (u : Bits (2*n)) : Bool := by
  classical
  exact decide (∃ z : Bits n, s ⊆ supp z ∧ code z ≤ u)

private noncomputable def highD {n : ℕ} (t : Sub n) (v : Bits (2*n)) : Bool := by
  classical
  exact decide (¬ ∃ z : Bits n, supp z ⊆ t ∧ v ≤ code z)

private theorem supp_mono {n : ℕ} {x y : Bits n} (h : ∀ i, x i = true → y i = true) :
    supp x ⊆ supp y := fun i hi => mem_supp.mpr (h i (mem_supp.mp hi))

private theorem low_agree {n : ℕ} (s : Sub n) (y : Bits n) : lowD s (code y) = lowF s y := by
  classical
  simp only [lowD, lowF, decide_eq_decide]
  constructor
  · rintro ⟨z, hz, hz'⟩
    rwa [code_le hz'] at hz
  · exact fun h => ⟨y, h, le_rfl⟩

private theorem high_agree {n : ℕ} (s : Sub n) (y : Bits n) : highD s (code y) = highF s y := by
  classical
  simp only [highD, highF, decide_eq_decide]
  apply not_congr
  constructor
  · rintro ⟨z, hz, hz'⟩
    rwa [← code_le hz'] at hz
  · exact fun h => ⟨y, h, le_rfl⟩

private abbrev Increasing {m : ℕ} (f : Bits m → Bool) :=
  ∀ x y : Bits m, (∀ i, x i = true → y i = true) → f x = true → f y = true

private theorem lowF_mono {n : ℕ} (s : Sub n) : Increasing (lowF s) := by
  intro x y h
  simpa [lowF] using (fun hx : s ⊆ supp x => hx.trans (supp_mono h))
private theorem highF_mono {n : ℕ} (t : Sub n) : Increasing (highF t) := by
  intro x y h
  simpa [highF] using (fun hx : ¬ supp x ⊆ t => fun hy => hx ((supp_mono h).trans hy))
private theorem lowD_mono {n : ℕ} (s : Sub n) : Increasing (lowD s) := by
  classical
  intro x y h
  simp only [lowD, decide_eq_true_eq]
  rintro ⟨z, hz, hz'⟩
  exact ⟨z, hz, hz'.trans (fun i => Bool.le_iff_imp.mpr (h i))⟩
private theorem highD_mono {n : ℕ} (s : Sub n) : Increasing (highD s) := by
  classical
  intro x y h
  simp only [highD, decide_eq_true_eq]
  rintro hx ⟨z, hz, hz'⟩
  exact hx ⟨z, hz, le_trans (show x ≤ y from fun i => Bool.le_iff_imp.mpr (h i)) hz'⟩

private theorem sandwich {n : ℕ} {s t : Sub n} {u v : Bits (2*n)} (huv : u ≤ v)
    (hl : lowD s u = true) (hr : highD t v = false) :
    s ⊆ supp (leftBit u) ∧ supp (leftBit u) = supp (leftBit v) ∧ supp (leftBit v) ⊆ t := by
  classical
  simp only [lowD, decide_eq_true_eq] at hl
  simp [highD] at hr
  obtain ⟨z, hz, hzu⟩ := hl
  obtain ⟨y, hy, hvy⟩ := hr
  obtain rfl := code_le (hzu.trans (huv.trans hvy))
  have hu := le_antisymm (huv.trans hvy) hzu
  have hv := le_antisymm hvy (hzu.trans huv)
  rw [hu, hv]
  rw [show leftBit (code z) = z by funext i; exact code_left z i]
  exact ⟨hz, rfl, hy⟩

private def dualRule {n : ℕ} (O : Finset ℕ) (D : Bits (2*n) → Bool) : Rule :=
  fun k g l => if k ∈ O then D (ask (2*n) g l) else usual g l

private def wireSet {n : ℕ} (C : Circuit) (O : Finset ℕ) (s : Sub n)
    (D : Bits (2*n) → Bool) (k : ℕ) : Sub n :=
  supp (leftBit (ask (2*n) (C.gates.getD k ⟨.and, []⟩)
    (run C (dualRule O D) (bits s) k)))

private theorem dualCross {n : ℕ} (C : Circuit) (O : Finset ℕ) (s t : Sub n)
    (hst : s ⊆ t)
    (hgate : ∀ j : Fin C.gates.length, j.val ∉ O →
      (C.gates.get j).op = .and ∨ (C.gates.get j).op = .or)
    (hl : (run C (dualRule O (lowD s)) (bits s) C.gates.length).getD C.output false = true)
    (hr : (run C (dualRule O (highD t)) (bits t) C.gates.length).getD C.output false = false) :
    ∃ k ∈ O, s ⊆ wireSet C O s (lowD s) k ∧
      wireSet C O s (lowD s) k = wireSet C O t (highD t) k ∧ wireSet C O t (highD t) k ⊆ t := by
  have hle (i : Fin n) : bits s i ≤ bits t i := by
    apply Bool.le_iff_imp.mpr
    simpa [bits] using (show i ∈ s → i ∈ t from fun hi => hst hi)
  obtain ⟨k, hk, h, hp, hq⟩ := reversal C _ _ hle hl hr
  by_cases ho : k ∈ O
  · refine ⟨k, ho, ?_⟩
    simp only [dualRule, ho, ↓reduceIte] at hp hq
    unfold wireSet
    rw [List.getD_eq_getElem _ _ hk]
    exact sandwich (fun i => lookup h _) hp hq
  · simp only [dualRule, ho, ↓reduceIte] at hp hq
    have hm := usualMono (hgate ⟨k,hk⟩ ho) h
    change usual C.gates[k] _ ≤ usual C.gates[k] _ at hm
    rw [hp,hq] at hm
    contradiction

private def level (n a : ℕ) : Finset (Sub n) := Finset.univ.powersetCard a

private theorem mem_level {n a : ℕ} {s : Sub n} : s ∈ level n a ↔ s.card = a := by
  simp [level]

private theorem level_size (n a : ℕ) : (level n a).card = n.choose a := by
  simp [level]

private theorem downCount {n : ℕ} (s : Sub n) (a : ℕ) :
    ((level n a).filter (fun t => t ⊆ s)).card = s.card.choose a := by
  rw [← Finset.card_powersetCard]
  congr 1
  ext t
  simp [mem_level, Finset.mem_powersetCard, and_comm]

private theorem upCount {n : ℕ} (s : Sub n) {b : ℕ} (hb : b ≤ n) :
    ((level n b).filter (fun t => s ⊆ t)).card = (n-s.card).choose (n-b) := by
  rw [← show sᶜ.card = n-s.card by simp [Finset.card_compl], ← Finset.card_powersetCard]
  refine Finset.card_bij' (fun t _ => tᶜ) (fun t _ => tᶜ) ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨ht, h⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_powersetCard.mpr ⟨compl_le_compl h, by simp [Finset.card_compl, mem_level.mp ht]⟩
  · intro t ht
    obtain ⟨ht, h⟩ := Finset.mem_powersetCard.mp ht
    apply Finset.mem_filter.mpr
    refine ⟨mem_level.mpr ?_, ?_⟩
    · simp [Finset.card_compl, h, Nat.sub_sub_self hb]
    · simpa using compl_le_compl ht
  · intros; exact compl_compl _
  · intros; exact compl_compl _

private noncomputable def countPairs {n : ℕ} (a b : ℕ) (P : Sub n → Sub n → Prop) : ℕ := by
  classical
  exact ∑ s ∈ level n a, ∑ t ∈ level n b, if P s t then (1 : ℕ) else 0

private theorem sumInd {α : Type} (S : Finset α) (p : α → Prop) [DecidablePred p] :
    (∑ i ∈ S, @ite ℕ (p i) (Classical.propDecidable _) 1 0) = (S.filter p).card := by
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : p i <;> simp [h]

private theorem totalPairs {n a b : ℕ} (hb : b ≤ n) :
    countPairs (n := n) a b (· ⊆ ·) = n.choose a * (n-a).choose (n-b) ∧
    countPairs (n := n) a b (· ⊆ ·) = n.choose b * b.choose a := by
  classical
  unfold countPairs
  constructor
  · calc
      _ = ∑ s ∈ level n a, (n-a).choose (n-b) := Finset.sum_congr rfl fun s hs => by
        rw [sumInd (level n b) (fun t => s ⊆ t), upCount s hb, mem_level.mp hs]
      _ = _ := by simp [level_size]
  · rw [Finset.sum_comm]
    calc
      _ = ∑ _s ∈ level n b, b.choose a := Finset.sum_congr rfl fun s hs => by
        rw [sumInd (level n a) (fun t => t ⊆ s), downCount, mem_level.mp hs]
      _ = _ := by simp [level_size]

private theorem countCover {n a b u v : ℕ} (hb : b ≤ n)
    (P : Sub n → Sub n → Prop) (K J : Sub n → Finset ℕ)
    (L H : Sub n → ℕ → Sub n) (cl ch : ℕ)
    (kl : ∀ s ∈ level n a, (K s).card ≤ cl) (kh : ∀ t ∈ level n b, (J t).card ≤ ch)
    (cover : ∀ s ∈ level n a, ∀ t ∈ level n b, P s t →
      (∃ k ∈ K s, u ≤ (L s k).card ∧ L s k ⊆ t) ∨
      (∃ k ∈ J t, (H t k).card ≤ v ∧ s ⊆ H t k)) :
    countPairs a b P ≤ n.choose a * (cl * (n-u).choose (n-b)) +
      n.choose b * (ch * v.choose a) := by
  classical
  let A (s t : Sub n) := ∃ k ∈ K s, u ≤ (L s k).card ∧ L s k ⊆ t
  let B (s t : Sub n) := ∃ k ∈ J t, (H t k).card ≤ v ∧ s ⊆ H t k
  have unionBd : countPairs a b P ≤ countPairs a b A + countPairs a b B := by
    unfold countPairs
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro s hs
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro t ht
    by_cases hp : P s t
    · rcases cover s hs t ht hp with h | h
      · simp [hp, show A s t from h]
      · simp [hp, show B s t from h]
    · simp [hp]
  apply unionBd.trans (Nat.add_le_add ?_ ?_)
  · unfold countPairs
    rw [← level_size n a, ← Nat.nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro s hs
    rw [sumInd (level n b) (A s)]
    let fam (k : ℕ) := if u ≤ (L s k).card then (level n b).filter (fun t => L s k ⊆ t) else ∅
    have sub : (level n b).filter (A s) ⊆ (K s).biUnion fam := by
      intro t ht
      obtain ⟨ht, k, hk, hc, hst⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_biUnion.mpr ⟨k, hk, by simp [fam, hc, ht, hst]⟩
    apply (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans ?_)
    calc
      _ ≤ ∑ _k ∈ K s, (n-u).choose (n-b) := Finset.sum_le_sum fun k _ => by
        by_cases h : u ≤ (L s k).card
        · simpa [fam, h, upCount _ hb] using Nat.choose_le_choose (n-b) (Nat.sub_le_sub_left h n)
        · simp [fam,h]
      _ ≤ _ := by simpa using Nat.mul_le_mul_right ((n-u).choose (n-b)) (kl s hs)
  · unfold countPairs
    rw [Finset.sum_comm]
    rw [← level_size n b, ← Nat.nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro t ht
    rw [sumInd (level n a) (fun s => B s t)]
    let fam (k : ℕ) := if (H t k).card ≤ v then (level n a).filter (fun s => s ⊆ H t k) else ∅
    have sub : (level n a).filter (fun s => B s t) ⊆ (J t).biUnion fam := by
      intro s hs
      obtain ⟨hs, k, hk, hc, hst⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_biUnion.mpr ⟨k, hk, by simp [fam, hc, hs, hst]⟩
    apply (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans ?_)
    calc
      _ ≤ ∑ _k ∈ J t, v.choose a := Finset.sum_le_sum fun k _ => by
        by_cases h : (H t k).card ≤ v
        · simpa [fam, h, downCount] using Nat.choose_le_choose a h
        · simp [fam,h]
      _ ≤ _ := by simpa using Nat.mul_le_mul_right (v.choose a) (kh t ht)

private noncomputable def fraction {n : ℕ} (a b : ℕ) (P : Sub n → Sub n → Prop) : ℝ :=
  (countPairs a b P : ℝ) / (countPairs (n := n) a b (· ⊆ ·) : ℝ)

private theorem total_pos {n a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) :
    0 < countPairs (n := n) a b (· ⊆ ·) := by
  rw [(totalPairs hb).2]
  exact Nat.mul_pos (Nat.choose_pos hb) (Nat.choose_pos hab)

private theorem normCount {n a b u v cl ch : ℕ} (hab : a ≤ b) (hb : b ≤ n)
    (P : Sub n → Sub n → Prop)
    (h : countPairs a b P ≤ n.choose a * (cl * (n-u).choose (n-b)) +
      n.choose b * (ch * v.choose a)) :
    fraction a b P ≤ cl * (((n-u).choose (n-b) : ℝ) / (n-a).choose (n-b)) +
      ch * ((v.choose a : ℝ) / b.choose a) := by
  have ha : (0 : ℝ) < n.choose a := by exact_mod_cast Nat.choose_pos (hab.trans hb)
  have hb' : (0 : ℝ) < n.choose b := by exact_mod_cast Nat.choose_pos hb
  have hx : (0 : ℝ) < (n-a).choose (n-b) := by exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_left hab n)
  have hy : (0 : ℝ) < b.choose a := by exact_mod_cast Nat.choose_pos hab
  have pos : (0 : ℝ) < countPairs (n := n) a b (· ⊆ ·) := by exact_mod_cast total_pos hab hb
  apply (div_le_iff₀ pos).mpr
  have h' : (countPairs a b P : ℝ) ≤ n.choose a * ((cl : ℝ) * (n-u).choose (n-b)) +
      n.choose b * ((ch : ℝ) * v.choose a) := by exact_mod_cast h
  apply h'.trans_eq
  rw [add_mul]
  conv_rhs =>
    congr
    · rw [(totalPairs hb (a := a)).1, Nat.cast_mul]
    · rw [(totalPairs hb (a := a)).2, Nat.cast_mul]
  field_simp

private theorem ratioStep (m k : ℕ) (hk : k ≤ m) :
    ((m.choose k : ℝ) / (m+1).choose k) = ((m+1-k : ℕ) : ℝ) / ((m+1 : ℕ) : ℝ) := by
  have hc : (0 : ℝ) < (m+1).choose k := by exact_mod_cast Nat.choose_pos (by omega : k ≤ m+1)
  have hm : (0 : ℝ) < (m+1 : ℕ) := by positivity
  apply (div_eq_div_iff hc.ne' hm.ne').2
  rw [mul_comm _ ((m+1).choose k : ℝ)]
  exact_mod_cast Nat.choose_mul_succ_eq m k

private theorem dropRatio (N k d : ℕ) (hd : d+k ≤ N) :
    (((N-d).choose k : ℝ) / N.choose k) =
      ∏ i ∈ Finset.range d, ((N-k-i : ℕ) : ℝ) / ((N-i : ℕ) : ℝ) := by
  have hc : 0 < N.choose k := Nat.choose_pos (by omega)
  induction d with
  | zero => simp [hc.ne']
  | succ d ih =>
    rw [Finset.prod_range_succ, ← ih (by omega)]
    let m := N-(d+1)
    have hm : m+1 = N-d := by dsimp [m]; omega
    have hk : k ≤ m := by dsimp [m]; omega
    have hdiff : m+1-k = N-k-d := by omega
    have step := ratioStep m k hk
    rw [hdiff, hm] at step
    rw [← step]
    change (m.choose k : ℝ) / _ = _
    have hmpos : 0 < (N-d).choose k := Nat.choose_pos (by omega)
    have hr : ((N-d).choose k : ℝ) ≠ 0 := by exact_mod_cast hmpos.ne'
    field_simp

private theorem topRatio (e d w : ℕ) (hd : 1 ≤ d) (hw : d ≤ w+1) :
    (((e+d-1).choose e : ℝ) / (e+w).choose e) =
      ∏ j ∈ Finset.Icc d w, (j : ℝ) / ((e+j : ℕ) : ℝ) := by
  have base : e+d-1 = e+(d-1) := by omega
  induction w with
  | zero =>
    have h : d = 1 := by omega
    simp [h]
  | succ w ih =>
    by_cases h : d ≤ w+1
    · rw [Finset.prod_Icc_succ_top (by omega), ← ih h]
      have step := ratioStep (e+w) e (by omega)
      rw [show e+w+1-e = w+1 by omega] at step
      rw [← Nat.add_assoc, ← step]
      have hp : 0 < (e+w).choose e := Nat.choose_pos (by omega)
      have hr : ((e+w).choose e : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
      field_simp
    · have eq : d = w+2 := by omega
      have hzero : Finset.Icc d (w+1) = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
      have hp : 0 < (e+(w+1)).choose e := Nat.choose_pos (by omega)
      rw [show e+d-1 = e+(w+1) by omega, hzero]
      simp [hp.ne']

private theorem prodBound {α : Type} (s : Finset α) (f g : α → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s h ih =>
    rw [Finset.prod_insert h, Finset.prod_insert h]
    have sub := Finset.subset_insert x s
    exact mul_le_mul (hg x (Finset.mem_insert_self ..))
      (ih (fun i hi => hf i (sub hi)) (fun i hi => hg i (sub hi)))
      (Finset.prod_nonneg (fun i hi => hf i (sub hi)))
      ((hf x (Finset.mem_insert_self ..)).trans (hg x (Finset.mem_insert_self ..)))

private theorem prodBounds {n e w d : ℕ} {q : ℝ} (hw : e+w ≤ n) (hd : d ≤ w)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hlo : (w : ℝ) ≤ q*(n-e : ℕ))
    (hhi : (w : ℝ) ≤ q*((e+1 : ℕ) : ℝ)) (hd' : 1 ≤ d) (hmid : d ≤ w+1-d) :
    (∏ i ∈ Finset.range d, ((w-i : ℕ) : ℝ) / ((n-e-i : ℕ) : ℝ)) +
      (∏ j ∈ Finset.Icc d w, (j : ℝ) / ((e+j : ℕ) : ℝ)) ≤ 2*q^d := by
  have p : (∏ i ∈ Finset.range d, ((w-i : ℕ) : ℝ) / ((n-e-i : ℕ) : ℝ)) ≤
      ∏ _i ∈ Finset.range d, q := by
    apply prodBound
    · intros; positivity
    · intro i hi
      have hi' := Finset.mem_range.mp hi
      have hp : 0 < n-e-i := by omega
      apply (div_le_iff₀ (by exact_mod_cast hp)).mpr
      rw [Nat.cast_sub (by omega : i ≤ w), Nat.cast_sub (by omega : i ≤ n-e)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hq') (Nat.cast_nonneg (α := ℝ) i)]
  have r : (∏ j ∈ Finset.Icc d w, (j : ℝ) / ((e+j : ℕ) : ℝ)) ≤
      ∏ _j ∈ Finset.Icc d w, q := by
    apply prodBound
    · intros; positivity
    · intro j hj
      obtain ⟨hj1,hj2⟩ := Finset.mem_Icc.mp hj
      have hp : 0 < e+j := by omega
      apply (div_le_iff₀ (by exact_mod_cast hp)).mpr
      exact (show (j : ℝ) ≤ w by exact_mod_cast hj2).trans
        (hhi.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast (show e+1 ≤ e+j by omega)) hq))
  simp only [Finset.prod_const, Finset.card_range, Nat.card_Icc] at p r
  have hpow := pow_le_pow_of_le_one hq hq' hmid
  linarith


private theorem dualMass {n e w d c : ℕ} (J : Sub n → ℕ) (C : ℕ → Circuit)
    (O : ℕ → Finset ℕ) (hn : e+w ≤ n) (hd : 1 ≤ d) (hw : d ≤ w)
    (hgate : ∀ s (k : Fin (C (J s)).gates.length), k.val ∉ O (J s) →
      ((C (J s)).gates.get k).op = .and ∨ ((C (J s)).gates.get k).op = .or)
    (hc : ∀ s, (O (J s)).card ≤ c)
    (hl : ∀ s ∈ level n e,
      (run (C (J s)) (dualRule (O (J s)) (lowD s)) (bits s) (C (J s)).gates.length).getD
        (C (J s)).output false = true)
    (hr : ∀ t ∈ level n (e+w),
      (run (C (J t)) (dualRule (O (J t)) (highD t)) (bits t) (C (J t)).gates.length).getD
        (C (J t)).output false = false) :
    fraction e (e+w) (fun s t => s ⊆ t ∧ J s = J t) ≤ (c : ℝ) *
      ((∏ i ∈ Finset.range d, ((w-i : ℕ) : ℝ)/((n-e-i : ℕ) : ℝ)) +
       ∏ j ∈ Finset.Icc d w, (j : ℝ)/((e+j : ℕ) : ℝ)) := by
  let P (s t : Sub n) := s ⊆ t ∧ J s = J t
  let K (s : Sub n) := O (J s)
  let L (s : Sub n) := wireSet (C (J s)) (K s) s (lowD s)
  let H (t : Sub n) := wireSet (C (J t)) (K t) t (highD t)
  have bound := countCover (a := e) (u := e+d) (v := e+d-1) hn P K K L H c c
    (fun s _ => hc s) (fun t _ => hc t) (by
      intro s hs t ht hp
      obtain ⟨hst, hj⟩ := hp
      have hrt := hr t ht
      rw [← hj] at hrt
      obtain ⟨k, hk, h1,h2,h3⟩ := dualCross (C (J s)) (O (J s)) s t hst (hgate s) (hl s hs) hrt
      by_cases h : e+d ≤ (L s k).card
      · exact Or.inl ⟨k,hk,h, le_trans (le_of_eq h2) h3⟩
      · right
        refine ⟨k, by simpa [K, ← hj] using hk, ?_, ?_⟩
        · change (wireSet _ _ _ _ _).card ≤ _
          dsimp [H,K]
          rw [← hj, ← h2]
          change (L s k).card ≤ _
          omega
        · simpa [H,K, ← hj, ← h2] using h1)
  have nb := normCount (by omega : e ≤ e+w) hn P bound
  have hdrop := dropRatio (n-e) (n-(e+w)) d (by omega)
  rw [show n-e-d = n-(e+d) by omega, show n-e-(n-(e+w)) = w by omega] at hdrop
  rw [hdrop, topRatio e d w hd (by omega), ← mul_add] at nb
  exact nb

private theorem invertBound {x q K : ℝ} {d : ℕ} (hq : 0 < q)
    (h : x ≤ K * (2*q^d)) : (x/2) * (1/q)^d ≤ K := by
  rw [div_pow, one_pow]
  have hp : 0 < q^d := pow_pos hq _
  field_simp
  linarith


private def rankSum {n : ℕ} (J : Sub n → ℕ) (a : ℕ) := ∑ s ∈ level n a, J s

private noncomputable def avg {n : ℕ} (J : Sub n → ℕ) (a : ℕ) : ℝ :=
  (rankSum J a : ℝ) / n.choose a

private theorem avg_bounds {n R : ℕ} (J : Sub n → ℕ) (hJ : ∀ s, J s < R) (a : ℕ) :
    0 ≤ avg J a ∧ avg J a ≤ ((R-1 : ℕ) : ℝ) := by
  have h : rankSum J a ≤ n.choose a * (R-1) := by
    rw [← level_size, ← Nat.nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun s _ => by have := hJ s; omega
  unfold avg
  refine ⟨by positivity, ?_⟩
  by_cases hc : n.choose a = 0
  · simp [hc]
  · apply (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hc)).mpr
    rw [mul_comm]
    exact_mod_cast h

private theorem rankDiff {n a b : ℕ} (J : Sub n → ℕ)
    (mono : ∀ s t, s ⊆ t → J s ≤ J t) (hab : a ≤ b) (hb : b ≤ n) :
    1 - (avg J b - avg J a) ≤ fraction a b (fun s t => s ⊆ t ∧ J s = J t) := by
  classical
  let P (s t : Sub n) := s ⊆ t ∧ J s = J t
  let T := countPairs (n := n) a b (· ⊆ ·)
  let L (s t : Sub n) := if s ⊆ t then J s else 0
  let H (s t : Sub n) := if s ⊆ t then J t else 0
  have lo : (∑ s ∈ level n a, ∑ t ∈ level n b, L s t) = rankSum J a * (n-a).choose (n-b) := by
    unfold rankSum
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s hs
    dsimp [L]
    rw [← Finset.sum_filter, Finset.sum_const, upCount s hb, mem_level.mp hs, Nat.nsmul_eq_mul, mul_comm]
  have hi : (∑ s ∈ level n a, ∑ t ∈ level n b, H s t) = rankSum J b * b.choose a := by
    unfold rankSum
    rw [Finset.sum_comm, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro t ht
    dsimp [H]
    rw [← Finset.sum_filter, Finset.sum_const, downCount, mem_level.mp ht, Nat.nsmul_eq_mul, mul_comm]
  have raw : T + rankSum J a * (n-a).choose (n-b) ≤ countPairs a b P + rankSum J b * b.choose a := by
    rw [← lo, ← hi]
    unfold T countPairs
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro s _
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro t _
    by_cases h : s ⊆ t
    · have m := mono s t h
      by_cases eq : J s = J t
      · simp [P,L,H,h,eq]
      · simp [P,L,H,h,eq]
        omega
    · simp [P, L, H, h]
  have pos : (0 : ℝ) < T := by exact_mod_cast total_pos hab hb
  have ha : (0 : ℝ) < n.choose a := by exact_mod_cast Nat.choose_pos (hab.trans hb)
  have hbr : (0 : ℝ) < n.choose b := by exact_mod_cast Nat.choose_pos hb
  have eq1 : avg J a * T = (rankSum J a : ℝ) * (n-a).choose (n-b) := by
    dsimp [avg,T]
    rw [(totalPairs hb).1, Nat.cast_mul]
    field_simp
  have eq2 : avg J b * T = (rankSum J b : ℝ) * b.choose a := by
    dsimp [avg,T]
    rw [(totalPairs hb).2, Nat.cast_mul]
    field_simp
  have realBd : (T : ℝ) + (rankSum J a : ℝ) * (n-a).choose (n-b) ≤
      (countPairs a b P : ℝ) + (rankSum J b : ℝ) * b.choose a := by exact_mod_cast raw
  change _ ≤ (countPairs a b P : ℝ) / T
  apply (le_div_iff₀ pos).mpr
  rw [sub_mul, one_mul, sub_mul, eq1, eq2]
  linarith

private theorem window {L w : ℕ} {M : ℝ} (f : ℕ → ℝ)
    (hL : 0 < L) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ M) :
    ∃ i ∈ Finset.range L, f (w+i)-f i ≤ w*M/L := by
  have h₁ := Finset.sum_range_add f L w
  have h₂ := Finset.sum_range_add f w L
  rw [Nat.add_comm w L] at h₂
  have h₃ : (∑ i ∈ Finset.range w, f (L+i)) ≤ w*M := by
    simpa using Finset.sum_le_sum (s := Finset.range w) (g := fun _ => M) (fun i _ => (hf (L+i)).2)
  have h₄ : 0 ≤ ∑ i ∈ Finset.range w, f i := Finset.sum_nonneg fun i _ => (hf i).1
  apply Finset.exists_le_of_sum_le (s := Finset.range L) ⟨0, Finset.mem_range.mpr hL⟩
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hr : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  rw [show (L : ℝ) * (w*M/L) = w*M by field_simp]
  linarith

private theorem selectLevel {n R a b w : ℕ} (J : Sub n → ℕ)
    (mono : ∀ s t, s ⊆ t → J s ≤ J t) (hJ : ∀ s, J s < R)
    (hab : a ≤ b) (hb : b+w ≤ n) :
    ∃ t, a ≤ t ∧ t ≤ b ∧ 1 - (((R-1)*w : ℕ) : ℝ)/((b-a+1 : ℕ) : ℝ) ≤
      fraction t (t+w) (fun s t => s ⊆ t ∧ J s = J t) := by
  obtain ⟨i, hi, hi'⟩ := window (w := w) (L := b-a+1) (fun i => avg J (a+i))
    (by omega) (fun i => avg_bounds J hJ (a+i))
  have ilt := Finset.mem_range.mp hi
  refine ⟨a+i, by omega, by omega, le_trans ?_ (rankDiff J mono (by omega) (by omega))⟩
  rw [show a+(w+i) = a+i+w by omega, mul_comm] at hi'
  rw [Nat.cast_mul]
  linarith


end PEqualNP.Outside.L_clb_538

theorem PEqualNP.Outside.L_clb_538 : ∀ (n R w : ℕ) (r : (Fin n → Bool) → ℕ) (Γ : ℕ → PEqualNP.CircuitLowerBounds.Circuit)
  (O : ℕ → Finset ℕ),
  1 ≤ w →
  (∀ x y : Fin n → Bool, (∀ i : Fin n, x i = true → y i = true) → r x ≤ r y) →
  (∀ x : Fin n → Bool, r x < R) → (∀ j : ℕ, j < R → ∃ x : Fin n → Bool, r x = j) →
  (∀ j : ℕ, j < R → ∀ k ∈ O j, k < (Γ j).gates.length) →
  (∀ j : ℕ, j < R → ∀ k : Fin (Γ j).gates.length, (k : ℕ) ∉ O j →
    ((Γ j).gates.get k).op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
    ((Γ j).gates.get k).inputs.length ≤ 2) →
  (∀ (j : ℕ) (f : (Fin n → Bool) → Bool) (D : (Fin (2 * n) → Bool) → Bool), j < R →
    (∀ x y : Fin n → Bool, (∀ i : Fin n, x i = true → y i = true) → f x = true → f y = true) →
    (∀ u v : Fin (2 * n) → Bool, (∀ p : Fin (2 * n), u p = true → v p = true) →
      D u = true → D v = true) →
    (∀ y : Fin n → Bool,
      D (fun p : Fin (2 * n) => if (p : ℕ) < n then (List.ofFn y).getD (p : ℕ) false
        else !((List.ofFn y).getD ((p : ℕ) - n) false)) = f y) →
    ∀ x : Fin n → Bool, r x = j →
      ((Γ j).gates.foldl (fun (wl : List Bool) (g : PEqualNP.CircuitLowerBounds.Gate) =>
        wl ++ [if wl.length - n ∈ O j
          then D (fun p : Fin (2 * n) => wl.getD (g.inputs.getD (p : ℕ) 0) false)
          else g.op.eval (g.inputs.map (fun i => wl.getD i false))]) (List.ofFn x)).getD
        (Γ j).output false = f x) →
  (∀ a b : ℕ, a ≤ b → b + w ≤ n → (((R - 1) * w : ℕ) : ℝ) < ((b - a + 1 : ℕ) : ℝ) →
    ∃ t : ℕ, a ≤ t ∧ t ≤ b ∧ ∀ d c : ℕ, 1 ≤ d → d ≤ w → (∀ j : ℕ, j < R → (O j).card ≤ c) →
      1 - (((R - 1) * w : ℕ) : ℝ) / ((b - a + 1 : ℕ) : ℝ) ≤ (c : ℝ) *
        (∏ i ∈ Finset.range d, ((w - i : ℕ) : ℝ) / ((n - t - i : ℕ) : ℝ) +
          ∏ i ∈ Finset.Icc d w, (i : ℝ) / ((t + i : ℕ) : ℝ))) ∧
  (4 ≤ n → 4 * w ≤ n → 2 * (w * (2 * R - 1) + 1) ≤ n → ∀ c : ℕ,
    (∀ j : ℕ, j < R → (O j).card ≤ c) →
    (1 / 4 : ℝ) * ((n : ℝ) / (4 * (w : ℝ))) ^ ((w + 1) / 2) ≤ (c : ℝ)) := by
  open PEqualNP.Outside.L_clb_538 in
  intro n R w r C O hw hm hr _ _ hg hcorrect
  let J (s : Sub n) := r (bits s)
  have jr (s : Sub n) : J s < R := hr _
  have jm (s t : Sub n) (h : s ⊆ t) : J s ≤ J t := by
    apply hm
    intro i
    simpa [bits] using (show i ∈ s → i ∈ t from fun hi => h hi)
  have main (a b : ℕ) (hab : a ≤ b) (hb : b+w ≤ n) :
    ∃ t : ℕ, a ≤ t ∧ t ≤ b ∧ ∀ d c : ℕ, 1 ≤ d → d ≤ w → (∀ j : ℕ, j < R → (O j).card ≤ c) →
      1 - (((R - 1) * w : ℕ) : ℝ) / ((b - a + 1 : ℕ) : ℝ) ≤ (c : ℝ) *
        (∏ i ∈ Finset.range d, ((w - i : ℕ) : ℝ) / ((n - t - i : ℕ) : ℝ) +
          ∏ i ∈ Finset.Icc d w, (i : ℝ) / ((t + i : ℕ) : ℝ)) := by
    obtain ⟨t, hta, htb, hfrac⟩ := selectLevel J jm jr hab hb
    refine ⟨t, hta, htb, ?_⟩
    intro d c hd hdw hc
    apply hfrac.trans
    apply dualMass J C O (by omega) hd hdw
    · intro s k hk
      exact (hg (J s) (jr s) k hk).1
    · exact fun s => hc _ (jr s)
    · intro s _
      have h := hcorrect (J s) (lowF s) (lowD s) (jr s) (lowF_mono s) (lowD_mono s)
        (low_agree s) (bits s) rfl
      unfold run
      rw [List.take_length]
      exact h.trans (by simp [lowF,supp_bits])
    · intro s _
      have h := hcorrect (J s) (highF s) (highD s) (jr s) (highF_mono s) (highD_mono s)
        (high_agree s) (bits s) rfl
      unfold run
      rw [List.take_length]
      exact h.trans (by simp [highF,supp_bits])
  refine ⟨fun a b hab hb _ => main a b hab hb, ?_⟩
  intro hn hw4 hparam c hc
  let a := n/4
  let b := n-(a+1)
  have hab : a ≤ b := by dsimp [a,b]; omega
  have hb : b+w ≤ n := by dsimp [a,b]; omega
  have hr0 := jr ∅
  have hR : 2*R-1 = 2*(R-1)+1 := by omega
  have expanded : 4*((R-1)*w)+2*w+2 ≤ n := by
    rw [hR] at hparam
    calc
      _ = 2*(w*(2*(R-1)+1)+1) := by ring
      _ ≤ _ := hparam
  have hlen : 2*((R-1)*w) ≤ b-a+1 := by dsimp [a,b]; omega
  have hlen' : 0 < b-a+1 := by omega
  have halfBd : (1/2 : ℝ) ≤ 1 - (((R-1)*w : ℕ) : ℝ)/((b-a+1 : ℕ) : ℝ) := by
    have hp : (0 : ℝ) < (b-a+1 : ℕ) := by exact_mod_cast hlen'
    have h : (((R-1)*w : ℕ) : ℝ)/((b-a+1 : ℕ) : ℝ) ≤ 1/2 := by
      apply (div_le_iff₀ hp).mpr
      have h' : 2*(((R-1)*w : ℕ) : ℝ) ≤ ((b-a+1 : ℕ) : ℝ) := by exact_mod_cast hlen
      linarith
    linarith
  obtain ⟨t, hta, htb, ht⟩ := main a b hab hb
  let d := (w+1)/2
  let q : ℝ := (4*w : ℝ)/n
  have hd : 1 ≤ d := by dsimp [d]; omega
  have hdw : d ≤ w := by dsimp [d]; omega
  have hmid : d ≤ w+1-d := by dsimp [d]; omega
  have hnr : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hwr : (0 : ℝ) < w := by exact_mod_cast hw
  have hq : 0 < q := div_pos (by positivity) hnr
  have hq' : q ≤ 1 := by
    apply (div_le_iff₀ hnr).mpr
    simpa using (show (4 : ℝ)*w ≤ n by exact_mod_cast hw4)
  have lo : (w : ℝ) ≤ q*((n-t : ℕ) : ℝ) := by
    dsimp [q]
    rw [div_mul_eq_mul_div, le_div_iff₀ hnr]
    have h : (n : ℝ) ≤ 4*(n-t : ℕ) := by
      exact_mod_cast (by dsimp [a,b] at hta htb; omega : n ≤ 4*(n-t))
    nlinarith [mul_le_mul_of_nonneg_left h hwr.le]
  have hi : (w : ℝ) ≤ q*((t+1 : ℕ) : ℝ) := by
    dsimp [q]
    rw [div_mul_eq_mul_div, le_div_iff₀ hnr]
    have h : (n : ℝ) ≤ 4*((t+1 : ℕ) : ℝ) := by
      exact_mod_cast (by dsimp [a] at hta; omega : n ≤ 4*(t+1))
    nlinarith [mul_le_mul_of_nonneg_left h hwr.le]
  have h := (halfBd.trans (ht d c hd hdw hc)).trans (mul_le_mul_of_nonneg_left
    (prodBounds (by omega : t+w ≤ n) hdw hq.le hq' lo hi hd hmid) (Nat.cast_nonneg _))
  have last := invertBound hq h
  norm_num [q] at last ⊢
  exact last
