import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_531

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

private def lowF {n : ℕ} (s : Sub n) (x : Bits n) := decide (s ⊆ supp x)
private def highF {n : ℕ} (t : Sub n) (x : Bits n) := decide (¬ supp x ⊆ t)

private theorem supp_mono {n : ℕ} {x y : Bits n} (h : ∀ i, x i = true → y i = true) :
    supp x ⊆ supp y := fun i hi => mem_supp.mpr (h i (mem_supp.mp hi))

private abbrev Increasing {m : ℕ} (f : Bits m → Bool) :=
  ∀ x y : Bits m, (∀ i, x i = true → y i = true) → f x = true → f y = true

private theorem lowF_mono {n : ℕ} (s : Sub n) : Increasing (lowF s) := by
  intro x y h
  simpa [lowF] using (fun hx : s ⊆ supp x => hx.trans (supp_mono h))
private theorem highF_mono {n : ℕ} (t : Sub n) : Increasing (highF t) := by
  intro x y h
  simpa [highF] using (fun hx : ¬ supp x ⊆ t => fun hy => hx ((supp_mono h).trans hy))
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


private def lowTwo {n : ℕ} (s : Sub n) (c : ℕ) (x : Bits n) : Bool :=
  decide (s ⊆ supp x ∧ c ≤ (supp x).card)

private def highOne {n : ℕ} (t : Sub n) (c : ℕ) (x : Bits n) : Bool :=
  decide (¬supp x ⊆ t ∨ c < (supp x).card)

private theorem lowTwo_mono {n : ℕ} (s : Sub n) (c : ℕ) : Increasing (lowTwo s c) := by
  intro x y h
  have m := supp_mono h
  simp only [lowTwo, decide_eq_true_eq]
  exact fun ⟨hs,hc⟩ => ⟨hs.trans m, hc.trans (Finset.card_le_card m)⟩

private theorem highOne_mono {n : ℕ} (t : Sub n) (c : ℕ) : Increasing (highOne t c) := by
  intro x y h
  have m := supp_mono h
  simp only [highOne, decide_eq_true_eq]
  exact Or.imp (fun hx hy => hx (m.trans hy)) (fun hx => hx.trans_le (Finset.card_le_card m))

private def sepRule {n : ℕ} (A B : Finset ℕ) (f g : Bits n → Bool) : Rule :=
  fun k z l => if k ∈ A then f (ask n z l) else if k ∈ B then g (ask n z l) else usual z l

private def querySet {n : ℕ} (C : Circuit) (F : Rule) (s : Sub n) (k : ℕ) : Sub n :=
  supp (ask n (C.gates.getD k ⟨.and,[]⟩) (run C F (bits s) k))

private def lower {n : ℕ} (A B : Finset ℕ) (c : ℕ) (s : Sub n) :=
  sepRule A B (lowF s) (lowTwo s c)

private def upper {n : ℕ} (A B : Finset ℕ) (c : ℕ) (t : Sub n) :=
  sepRule A B (highOne t c) (highF t)

private theorem sepCross {n c : ℕ} (C : Circuit) (A B : Finset ℕ) (s t : Sub n)
    (hst : s ⊆ t)
    (hgate : ∀ j : Fin C.gates.length, j.val ∉ A ∪ B →
      (C.gates.get j).op = .and ∨ (C.gates.get j).op = .or)
    (hl : (run C (lower A B c s) (bits s) C.gates.length).getD C.output false = true)
    (hr : (run C (upper A B c t) (bits t) C.gates.length).getD C.output false = false) :
    (∃ k ∈ B, c ≤ (querySet C (lower A B c s) s k).card ∧ querySet C (lower A B c s) s k ⊆ t) ∨
    (∃ k ∈ A, (querySet C (upper A B c t) t k).card ≤ c ∧ s ⊆ querySet C (upper A B c t) t k) := by
  have hle (i : Fin n) : bits s i ≤ bits t i := by
    apply Bool.le_iff_imp.mpr
    simpa [bits] using (show i ∈ s → i ∈ t from fun hi => hst hi)
  obtain ⟨k, hk, h, hp, hq⟩ := reversal C _ _ hle hl hr
  have hs : supp (ask n C.gates[k] (run C (lower A B c s) (bits s) k)) ⊆
      supp (ask n C.gates[k] (run C (upper A B c t) (bits t) k)) :=
    supp_mono (fun i => Bool.le_iff_imp.mp (lookup h _))
  by_cases ha : k ∈ A
  · right
    refine ⟨k, ha, ?_⟩
    unfold querySet
    rw [List.getD_eq_getElem _ _ hk]
    change (if k ∈ A then lowF s _ else _) = true at hp
    change (if k ∈ A then highOne t c _ else _) = false at hq
    simp only [ha, ↓reduceIte, lowF, decide_eq_true_eq] at hp
    simp only [ha, ↓reduceIte, highOne, decide_eq_false_iff_not, not_or, not_lt] at hq
    exact ⟨hq.2, hp.trans hs⟩
  · by_cases hb : k ∈ B
    · left
      refine ⟨k, hb, ?_⟩
      unfold querySet
      rw [List.getD_eq_getElem _ _ hk]
      change (if k ∈ A then _ else if k ∈ B then lowTwo s c _ else _) = true at hp
      change (if k ∈ A then _ else if k ∈ B then highF t _ else _) = false at hq
      simp only [ha, hb, ↓reduceIte, lowTwo, decide_eq_true_eq] at hp
      simp only [ha, hb, ↓reduceIte, highF, decide_eq_false_iff_not, not_not] at hq
      exact ⟨hp.2, hs.trans hq⟩
    · change (if k ∈ A then _ else if k ∈ B then _ else usual _ _) = true at hp
      change (if k ∈ A then _ else if k ∈ B then _ else usual _ _) = false at hq
      simp only [ha, hb, ↓reduceIte] at hp hq
      have hm := usualMono (hgate ⟨k,hk⟩ (by simp [ha,hb])) h
      change usual C.gates[k] _ ≤ usual C.gates[k] _ at hm
      rw [hp,hq] at hm
      contradiction

private theorem dropBound {N k d : ℕ} {q : ℝ} (hd : d+k ≤ N) (hq : q ≤ 1)
    (h : ((N-k : ℕ) : ℝ) ≤ q*N) :
    (((N-d).choose k : ℝ) / N.choose k) ≤ q^d := by
  rw [dropRatio N k d hd, ← Finset.card_range d, ← Finset.prod_const]
  rw [Finset.card_range]
  apply prodBound
  · intros; positivity
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    have hp : 0 < N-i := by omega
    apply (div_le_iff₀ (by exact_mod_cast hp)).mpr
    rw [Nat.cast_sub (by omega : i ≤ N-k), Nat.cast_sub (by omega : i ≤ N)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hq) (Nat.cast_nonneg (α := ℝ) i)]


end PEqualNP.Outside.L_clb_531

theorem PEqualNP.Outside.L_clb_531 : ∀ (n a c b : ℕ) (Γ : PEqualNP.CircuitLowerBounds.Circuit) (O₁ O₂ : Finset ℕ),
  a < c → c < b → b ≤ n →
  Disjoint O₁ O₂ →
  (∀ j ∈ O₁ ∪ O₂, j < Γ.gates.length) →
  (∀ j : Fin Γ.gates.length, (j : ℕ) ∉ O₁ ∪ O₂ →
    (Γ.gates.get j).op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
    (Γ.gates.get j).inputs.length ≤ 2) →
  (∀ f G₁ G₂ : (Fin n → Bool) → Bool,
    (∀ x y : Fin n → Bool,
      a ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card →
      (Finset.univ.filter (fun i : Fin n => y i = true)).card ≤ b →
      (∀ i : Fin n, x i = true → y i = true) → f x = true → f y = true) →
    (∀ x y : Fin n → Bool, (∀ i : Fin n, x i = true → y i = true) → G₁ x = true → G₁ y = true) →
    (∀ x : Fin n → Bool, (Finset.univ.filter (fun i : Fin n => x i = true)).card = a →
      f x = true → G₁ x = true) →
    (∀ x : Fin n → Bool, (Finset.univ.filter (fun i : Fin n => x i = true)).card = c →
      f x = false → G₁ x = false) →
    (∀ x y : Fin n → Bool, (∀ i : Fin n, x i = true → y i = true) → G₂ x = true → G₂ y = true) →
    (∀ x : Fin n → Bool, (Finset.univ.filter (fun i : Fin n => x i = true)).card = c →
      f x = true → G₂ x = true) →
    (∀ x : Fin n → Bool, (Finset.univ.filter (fun i : Fin n => x i = true)).card = b →
      f x = false → G₂ x = false) →
    ∀ x : Fin n → Bool,
      ((Finset.univ.filter (fun i : Fin n => x i = true)).card = a → f x = true →
        (Γ.gates.foldl (fun (wl : List Bool) (g : PEqualNP.CircuitLowerBounds.Gate) =>
          wl ++ [if wl.length - n ∈ O₁
            then G₁ (fun p : Fin n => wl.getD (g.inputs.getD (p : ℕ) 0) false)
            else if wl.length - n ∈ O₂
            then G₂ (fun p : Fin n => wl.getD (g.inputs.getD (p : ℕ) 0) false)
            else g.op.eval (g.inputs.map (fun i => wl.getD i false))]) (List.ofFn x)).getD
          Γ.output false = true) ∧
      ((Finset.univ.filter (fun i : Fin n => x i = true)).card = b → f x = false →
        (Γ.gates.foldl (fun (wl : List Bool) (g : PEqualNP.CircuitLowerBounds.Gate) =>
          wl ++ [if wl.length - n ∈ O₁
            then G₁ (fun p : Fin n => wl.getD (g.inputs.getD (p : ℕ) 0) false)
            else if wl.length - n ∈ O₂
            then G₂ (fun p : Fin n => wl.getD (g.inputs.getD (p : ℕ) 0) false)
            else g.op.eval (g.inputs.map (fun i => wl.getD i false))]) (List.ofFn x)).getD
          Γ.output false = false)) →
  1 ≤ (O₁.card : ℝ) * ((c.choose a : ℝ) / (b.choose a : ℝ)) +
      (O₂.card : ℝ) * (((n - c).choose (b - c) : ℝ) / ((n - a).choose (b - a) : ℝ)) ∧
  (n = 2 * a → b + a = 2 * c → b - a ≤ a →
    ((n : ℝ) / (2 * ((b - a : ℕ) : ℝ))) ^ (c - a) ≤ (O₁.card : ℝ) + (O₂.card : ℝ)) := by
  open PEqualNP.Outside.L_clb_531 in
  intro n a c b C A B hac hcb hbn _ _ hg hcorrect
  have low (s : Sub n) (hs : s ∈ level n a) :
      (run C (lower A B c s) (bits s) C.gates.length).getD C.output false = true := by
    have h := hcorrect (lowF s) (lowF s) (lowTwo s c)
      (fun x y _ _ => lowF_mono s x y) (lowF_mono s) (fun _ _ h => h)
      (fun _ _ h => h) (lowTwo_mono s c) (by
        intro x hx hf
        change (supp x).card = c at hx
        simpa [lowTwo, hx, lowF] using hf) (by
        intro x _ hf
        simp [lowF] at hf
        simp [lowTwo,hf]) (bits s)
    have he : (supp (bits s)).card = a := by rw [supp_bits, mem_level.mp hs]
    unfold run
    rw [List.take_length]
    exact h.1 he (by simp [lowF,supp_bits])
  have high (t : Sub n) (ht : t ∈ level n b) :
      (run C (upper A B c t) (bits t) C.gates.length).getD C.output false = false := by
    have h := hcorrect (highF t) (highOne t c) (highF t)
      (fun x y _ _ => highF_mono t x y) (highOne_mono t c) (by
        intro x _ hf
        simp [highF] at hf
        simp [highOne,hf]) (by
        intro x hx hf
        change (supp x).card = c at hx
        simpa [highOne,hx,highF] using hf) (highF_mono t) (fun _ _ h => h)
      (fun _ _ h => h) (bits t)
    have he : (supp (bits t)).card = b := by rw [supp_bits, mem_level.mp ht]
    unfold run
    rw [List.take_length]
    exact h.2 he (by simp [highF,supp_bits])
  have raw := countCover (a := a) (u := c) (v := c) hbn (· ⊆ ·) (fun _ => B) (fun _ => A)
    (fun s => querySet C (lower A B c s) s) (fun t => querySet C (upper A B c t) t)
    B.card A.card (fun _ _ => le_rfl) (fun _ _ => le_rfl) (by
      intro s hs t ht hst
      exact sepCross C A B s t hst (fun j hj => (hg j hj).1) (low s hs) (high t ht))
  have bound := normCount (by omega : a ≤ b) hbn _ raw
  have pos := total_pos (by omega : a ≤ b) hbn
  have nonz : (countPairs (n := n) a b (· ⊆ ·) : ℝ) ≠ 0 := by exact_mod_cast pos.ne'
  rw [fraction, div_self nonz] at bound
  constructor
  · have eqc := Nat.choose_symm (by omega : b-c ≤ n-c)
    have eqa := Nat.choose_symm (by omega : b-a ≤ n-a)
    rw [show n-c-(b-c) = n-b by omega] at eqc
    rw [show n-a-(b-a) = n-b by omega] at eqa
    rw [eqc,eqa,add_comm] at bound
    exact bound
  · intro hn hmid hgap
    let q : ℝ := ((b-a : ℕ) : ℝ) / a
    have ha : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
    have hw : (0 : ℝ) < (b-a : ℕ) := by exact_mod_cast (by omega : 0 < b-a)
    have hq : 0 < q := div_pos hw ha
    have hq' : q ≤ 1 := by
      apply (div_le_iff₀ ha).mpr
      simpa using (show ((b-a : ℕ) : ℝ) ≤ a by exact_mod_cast hgap)
    have heq : q*a = ((b-a : ℕ) : ℝ) := div_mul_cancel₀ _ ha.ne'
    have h1 := dropBound (N := n-a) (k := n-b) (d := c-a) (by omega) hq' (by
      rw [show n-a-(n-b) = b-a by omega, show n-a = a by omega, heq])
    have h2 := dropBound (N := b) (k := a) (d := c-a) (by omega) hq' (by
      rw [← heq]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : a ≤ b)) hq.le)
    rw [show n-a-(c-a) = n-c by omega] at h1
    rw [show b-(c-a) = c by omega] at h2
    have last : 1 ≤ ((A.card : ℝ)+B.card)*q^(c-a) := by
      rw [add_mul, add_comm]
      exact bound.trans (add_le_add (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)))
    have hbase : (n : ℝ)/(2*((b-a : ℕ) : ℝ)) = 1/q := by
      rw [hn, Nat.cast_mul]
      dsimp [q]
      field_simp
    rw [hbase, div_pow, one_pow]
    exact (div_le_iff₀ (pow_pos hq _)).mpr last
