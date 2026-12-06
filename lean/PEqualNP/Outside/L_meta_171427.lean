import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171427
open Equiv
open scoped Pointwise

private theorem swapComm {α : Type} [DecidableEq α] {R : Finset α} {p : Perm α}
    (hp : ∀ i ∉ R, p i = i) {x y : α} (hx : x ∉ R) (hy : y ∉ R) :
    Commute p (swap x y) := by
  apply Perm.Disjoint.commute
  intro i
  by_cases h : i ∈ R
  · right
    exact swap_apply_of_ne_of_ne (fun e => hx (e ▸ h)) (fun e => hy (e ▸ h))
  · exact Or.inl (hp i h)

private theorem smallOrbit {α β : Type} [Fintype α] [DecidableEq α] [MulAction (Perm α) β]
    (b : β) (d : ℕ) (pool : Finset β) (hp : ∀ p : Perm α, p • b ∈ pool)
    (hs : pool.card < 2 ^ (d+1)) :
    ∃ R : Finset α, R.card ≤ 2*d ∧ ∀ x ∉ R, ∀ y ∉ R, ∀ u ∉ R, ∀ v ∉ R,
      swap x y • (swap u v • b) = swap u v • (swap x y • b) := by
  classical
  let Good (t : ℕ) := ∃ (R : Finset α) (P : Finset (Perm α)),
    R.card ≤ 2*t ∧ (∀ p ∈ P, ∀ i ∉ R, p i = i) ∧
    (∀ p ∈ P, ∀ q ∈ P, Commute p q) ∧ 2^t ≤ (P.image (fun p => p • b)).card
  have bound {t} (hg : Good t) : t ≤ d := by
    obtain ⟨_, P, _, _, _, ht⟩ := hg
    have h := Finset.card_le_card (show P.image (fun p => p • b) ⊆ pool by
      intro a ha
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp ha
      exact hp p)
    by_contra! hn
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show d+1 ≤ t by omega)
    omega
  have base : Good 0 := by
    refine ⟨∅, {1}, by simp, ?_, ?_, by simp⟩
    · simp
    · simp
  let t := Nat.findGreatest Good d
  obtain ⟨R, P, hR, hfix, hcomm, hcard⟩ := Nat.findGreatest_spec (Nat.zero_le d) base
  change R.card ≤ 2*t at hR
  change 2^t ≤ _ at hcard
  refine ⟨R, hR.trans (Nat.mul_le_mul_left _ (Nat.findGreatest_le d)), ?_⟩
  let F := P.image (fun p => p • b)
  have overlap (x y : α) (hx : x ∉ R) (hy : y ∉ R) :
      ∃ p ∈ P, ∃ q ∈ P, p • b = swap x y • (q • b) := by
    let s := swap x y
    by_contra! bad
    have hd : Disjoint F (F.image (fun a => s • a)) := by
      apply Finset.disjoint_left.mpr
      intro z hz hz'
      obtain ⟨p, hp', rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨a, ha, he⟩ := Finset.mem_image.mp hz'
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ha
      exact bad p hp' q hq he.symm
    let Q := P ∪ P.image (fun p => s*p)
    have qmem {q} (hq : q ∈ Q) : ∃ p ∈ P, q = p ∨ q = s*p := by
      rcases Finset.mem_union.mp hq with h | h
      · exact ⟨_, h, Or.inl rfl⟩
      · obtain ⟨p, hh, rfl⟩ := Finset.mem_image.mp h
        exact ⟨_, hh, Or.inr rfl⟩
    have cs (p) (h : p ∈ P) : Commute p s := swapComm (hfix p h) hx hy
    have nextG : Good (t+1) := by
      refine ⟨insert x (insert y R), Q, ?_, ?_, ?_, ?_⟩
      · have := Finset.card_insert_le x (insert y R)
        have := Finset.card_insert_le y R
        omega
      · intro q hq i hi
        simp only [Finset.mem_insert, not_or] at hi
        obtain ⟨p, h, rfl | rfl⟩ := qmem hq
        · exact hfix _ h i hi.2.2
        · rw [Perm.mul_apply, hfix p h i hi.2.2]
          exact swap_apply_of_ne_of_ne hi.1 hi.2.1
      · intro a ha c hc
        obtain ⟨p, h, rfl | rfl⟩ := qmem ha <;> obtain ⟨q, k, rfl | rfl⟩ := qmem hc
        · exact hcomm _ h _ k
        · exact (cs _ h).mul_right (hcomm _ h _ k)
        · exact (cs _ k).symm.mul_left (hcomm _ h _ k)
        · exact ((Commute.refl s).mul_right (cs _ k).symm).mul_left
            ((cs _ h).mul_right (hcomm _ h _ k))
      · have eqn : Q.image (fun p => p • b) = F ∪ F.image (fun a => s • a) := by
          simp only [Q, F, Finset.image_union, Finset.image_image, Function.comp_def, mul_smul]
        rw [eqn, Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ (MulAction.injective s),
          pow_succ]
        change 2^t ≤ F.card at hcard
        omega
    have := Nat.le_findGreatest (bound nextG) nextG
    change t+1 ≤ t at this
    omega
  intro x hx y hy u hu v hv
  let s := swap x y
  let z := swap u v
  obtain ⟨p, hp', q, hq, h⟩ := overlap x y hx hy
  obtain ⟨a, ha, c, hc, k⟩ := overlap u v hu hv
  have solve {x y z : Perm α} (hx : Commute y z) (h : x • b = z • (y • b)) :
      z • b = (y⁻¹*x) • b := by
    rw [mul_smul, h, ← mul_smul, hx.inv_left.eq, mul_smul, inv_smul_smul]
  have h₁ : s • b = (q⁻¹*p) • b := solve (swapComm (hfix q hq) hx hy) h
  have h₂ : z • b = (c⁻¹*a) • b := solve (swapComm (hfix c hc) hu hv) k
  have move {m n : Perm α} (h : Commute m n) : m • (n • b) = n • (m • b) := by
    rw [← mul_smul, h.eq, mul_smul]
  have cs : Commute s (c⁻¹*a) :=
    (swapComm (hfix c hc) hx hy).symm.inv_right.mul_right (swapComm (hfix a ha) hx hy).symm
  have cz : Commute z (q⁻¹*p) :=
    (swapComm (hfix q hq) hu hv).symm.inv_right.mul_right (swapComm (hfix p hp') hu hv).symm
  have cp : Commute (c⁻¹*a) (q⁻¹*p) :=
    ((hcomm c hc q hq).inv_left.inv_right.mul_right (hcomm c hc p hp').inv_left).mul_left
      ((hcomm a ha q hq).inv_right.mul_right (hcomm a ha p hp'))
  change s • (z • b) = z • (s • b)
  calc
    _ = (c⁻¹*a) • (s • b) := by rw [h₂, move cs]
    _ = (q⁻¹*p) • ((c⁻¹*a) • b) := by rw [h₁, move cp]
    _ = _ := by rw [← h₂, ← move cz, ← h₁]


private theorem swapSet {α : Type} [DecidableEq α] (A : Set α) {x y : α}
    (h : x ∈ A ↔ y ∈ A) : swap x y • A = A := by
  ext i
  simp only [Set.mem_smul_set_iff_inv_smul_mem, swap_inv, Perm.smul_def, swap_apply_def]
  split <;> (try split) <;> grind

private theorem swapSupport {α : Type} [Fintype α] [DecidableEq α]
    (b : Set (Set α)) (d : ℕ) (pool : Finset (Set (Set α)))
    (hp : ∀ p : Perm α, p • b ∈ pool) (hs : pool.card < 2 ^ (d+1))
    (hn : 2*d+2 < Fintype.card α) :
    ∃ R : Finset α, R.card ≤ 2*d ∧ ∀ x ∉ R, ∀ y ∉ R, swap x y • b = b := by
  classical
  obtain ⟨R, hr, comm⟩ := smallOrbit b d pool hp hs
  refine ⟨R, hr, ?_⟩
  intro x hx y hy
  by_cases hxy : x = y
  · subst y; rw [swap_self]; exact one_smul _ _
  have hz : (insert x (insert y R))ᶜ.Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_compl]
    have := Finset.card_insert_le x (insert y R)
    have := Finset.card_insert_le y R
    omega
  obtain ⟨z, hz⟩ := hz
  simp only [Finset.mem_compl, Finset.mem_insert, not_or] at hz
  have changeSwap (u v w : α) (hu : u ∉ R) (hv : v ∉ R) (hw : w ∉ R)
      (huv : u ≠ v) (huw : u ≠ w) : swap u v • b = swap u w • b := by
    have h := congrArg (fun a : Set (Set α) => swap v w • a) (comm v hv w hw u hu v hv)
    simpa only [← mul_smul, ← mul_assoc, swap_mul_self, one_mul,
      swap_mul_swap_mul_swap huv huw, swap_comm w u] using h
  ext A
  by_cases hm : x ∈ A ↔ y ∈ A
  · simp only [Set.mem_smul_set_iff_inv_smul_mem, swap_inv, swapSet A hm]
  by_cases hz' : x ∈ A ↔ z ∈ A
  · rw [changeSwap x y z hx hy hz.2.2 hxy (Ne.symm hz.1)]
    simp only [Set.mem_smul_set_iff_inv_smul_mem, swap_inv, swapSet A hz']
  · have hzy : y ∈ A ↔ z ∈ A := by tauto
    rw [swap_comm x y, changeSwap y x z hy hx hz.2.2 (Ne.symm hxy) (Ne.symm hz.2.1)]
    simp only [Set.mem_smul_set_iff_inv_smul_mem, swap_inv, swapSet A hzy]

open CircuitLowerBounds Equiv
open scoped Pointwise

private def num (N : ℕ) := N*(N-1)/2
private def idx {N : ℕ} (i j : Fin N) := UniformTemplate.pairIdx i.val j.val
private theorem num_step (j : ℕ) : num (j+1) = num j + j := by
  simp only [num, ← Nat.choose_two_right, Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]
private theorem num_mono {i j : ℕ} (h : i ≤ j) : num i ≤ num j := by
  simpa only [num, ← Nat.choose_two_right] using Nat.choose_le_choose 2 h
private theorem idx_sort {N} {i j : Fin N} (h : i < j) : idx i j = num j + i := by
  simp [idx, UniformTemplate.pairIdx, num, min_eq_left (Fin.le_iff_val_le_val.mp h.le),
    max_eq_right (Fin.le_iff_val_le_val.mp h.le)]
private theorem idx_comm {N} (i j : Fin N) : idx i j = idx j i := by
  simp only [idx, UniformTemplate.pairIdx, min_comm i.val j.val, max_comm i.val j.val]
private theorem idx_bound {N} {i j : Fin N} (h : i < j) : idx i j < num N := by
  have := num_mono j.isLt
  rw [num_step] at this
  rw [idx_sort h]
  have := (show i.val < j.val from h)
  omega
private theorem idx_inj {N} {i j a b : Fin N} (h : i < j) (k : a < b)
    (he : idx i j = idx a b) : i = a ∧ j = b := by
  rw [idx_sort h, idx_sort k] at he
  have hi := (show i.val < j.val from h)
  have ha := (show a.val < b.val from k)
  have lb {u v : ℕ} (hl : u < v) : num u + u ≤ num v := num_step u ▸ num_mono hl
  have hb : j.val = b.val := by
    rcases lt_trichotomy j.val b.val with l | l | l
    · have := lb l; omega
    · exact l
    · have := lb l; omega
  rw [hb] at he
  exact ⟨Fin.ext (by omega), Fin.ext hb⟩
private theorem idx_total {N w : ℕ} (h : w < num N) :
    ∃ i j : Fin N, i < j ∧ idx i j = w := by
  induction N with
  | zero => simp [num] at h
  | succ N ih =>
    by_cases lt : w < num N
    · obtain ⟨i,j,hij,he⟩ := ih lt
      exact ⟨i.castSucc,j.castSucc, hij, he⟩
    · rw [num_step] at h
      let i : Fin (N+1) := ⟨w-num N, by omega⟩
      have hij : i < Fin.last N := by change w-num N < N; omega
      refine ⟨i, Fin.last N, hij, ?_⟩
      rw [idx_sort hij]
      change num N + (w-num N) = w
      omega

private noncomputable def bits {N} (A : Set (Fin N)) (w : Fin (num N)) : Bool := by
  classical
  exact decide (∃ i j : Fin N, i < j ∧ idx i j = w.val ∧ i ∈ A ∧ j ∈ A)
private theorem bit_spec {N} (A : Set (Fin N)) {i j : Fin N} (h : i < j) :
    bits A ⟨idx i j, idx_bound h⟩ = true ↔ i ∈ A ∧ j ∈ A := by
  classical
  simp only [bits, decide_eq_true_eq]
  constructor
  · rintro ⟨a,b,k,he,ha,hb⟩
    obtain ⟨rfl,rfl⟩ := idx_inj k h he
    exact ⟨ha,hb⟩
  · rintro ⟨ha,hb⟩; exact ⟨_,_,h,rfl,ha,hb⟩

private def step (ws : List Bool) (g : Gate) :=
  ws ++ [g.op.eval (g.inputs.map (fun i => ws.getD i false))]
private theorem fold_len (gs : List Gate) (ws : List Bool) :
    (gs.foldl step ws).length = ws.length + gs.length := by
  induction gs generalizing ws with
  | nil => simp
  | cons g gs ih => simp [ih, step]; omega
private theorem fold_old (gs : List Gate) (ws : List Bool) (w : ℕ) (h : w < ws.length) :
    (gs.foldl step ws).getD w false = ws.getD w false := by
  induction gs generalizing ws with
  | nil => rfl
  | cons g gs ih =>
    change (gs.foldl step (step ws g)).getD w false = _
    rw [ih _ (by simp [step]; omega)]
    exact List.getD_append _ _ _ _ h

private def opAt (n : ℕ) (C : Circuit) (w : ℕ) :=
  (C.gates.map Gate.op).getD (w-n) GateOp.and
private def reads (n : ℕ) (C : Circuit) (w : ℕ) :=
  (C.gates.map Gate.inputs).getD (w-n) []
private def early (n : ℕ) (C : Circuit) := ∀ w, n ≤ w → w < n+C.gates.length →
  ∀ c ∈ reads n C w, c < w
private def plainOp (o : GateOp) := o ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)
private def plainC (n : ℕ) (C : Circuit) := ∀ w, n ≤ w → w < n+C.gates.length →
  plainOp (opAt n C w) ∧ (opAt n C w = GateOp.not → (reads n C w).length = 1)
private def src : GateOp → Bool
  | .or => true
  | _ => false
private def dst : GateOp → Bool
  | .and => false
  | _ => true
private theorem gate_test (g : GateOp) (l : List ℕ) (f : ℕ → Bool) (h : plainOp g)
    (hs : g = GateOp.not → l.length = 1) :
    g.eval (l.map f) = dst g ↔ ∃ c ∈ l, f c = src g := by
  change g = .and ∨ g = .or ∨ g = .not at h
  rcases h with rfl | rfl | rfl
  · simp [GateOp.eval, dst, src, List.all_eq_false]
  · simp [GateOp.eval, dst, src, List.any_eq_true]
  · obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp (hs rfl)
    simp [GateOp.eval, dst, src]

private noncomputable def valAt {N : ℕ} (C : Circuit) (w : ℕ) (A : Set (Fin N)) :=
  (C.wires (List.ofFn (bits A))).getD w false

private theorem input_val {N} (C : Circuit) (A : Set (Fin N)) {i j : Fin N} (hne : i ≠ j) :
    valAt C (idx i j) A = true ↔ i ∈ A ∧ j ∈ A := by
  have go {a b : Fin N} (hh : a < b) : valAt C (idx a b) A = true ↔ a ∈ A ∧ b ∈ A := by
    have hl : idx a b < (List.ofFn (bits A)).length := by simpa using idx_bound hh
    unfold valAt Circuit.wires
    change (C.gates.foldl step (List.ofFn (bits A))).getD (idx a b) false = true ↔ _
    rw [fold_old C.gates _ _ hl, List.getD_eq_getElem _ _ hl, List.getElem_ofFn]
    exact bit_spec A hh
  rcases lt_or_gt_of_ne hne with h | h
  · exact go h
  · rw [idx_comm, go h, and_comm]

private theorem gate_val {N : ℕ} {C : Circuit} (A : Set (Fin N))
    (e : early (num N) C) (p : plainC (num N) C)
    {w : ℕ} (lo : num N ≤ w) (hi : w < num N + C.gates.length) :
    valAt C w A = dst (opAt (num N) C w) ↔
      ∃ c ∈ reads (num N) C w, valAt C c A = src (opAt (num N) C w) := by
  let j := w-num N
  have hj : j < C.gates.length := by dsimp [j]; omega
  let g := C.gates[j]
  have hop : opAt (num N) C w = g.op := by
    simp only [opAt, List.getD_eq_getElem _ _ (by simpa using hj : j < (C.gates.map Gate.op).length),
      List.getElem_map, j, g]
  have hrd : reads (num N) C w = g.inputs := by
    simp only [reads, List.getD_eq_getElem _ _ (by simpa using hj : j < (C.gates.map Gate.inputs).length),
      List.getElem_map, j, g]
  have hp := p w lo hi
  rw [hop, hrd] at hp ⊢
  let ws := (C.gates.take j).foldl step (List.ofFn (bits A))
  have len : ws.length = w := by
    simp only [ws, fold_len, List.length_ofFn, List.length_take, min_eq_left hj.le, j]
    omega
  have wires : C.wires (List.ofFn (bits A)) =
      (C.gates.drop (j+1)).foldl step (step ws g) := by
    unfold Circuit.wires
    change C.gates.foldl step _ = _
    conv_lhs => rw [← List.take_append_drop j C.gates, List.foldl_append,
      List.drop_eq_getElem_cons hj]
    rfl
  have old (c : ℕ) (hc : c < w) : valAt C c A = ws.getD c false := by
    unfold valAt
    rw [wires, fold_old _ _ _ (by simp [step, len]; omega)]
    exact List.getD_append _ _ _ _ (len ▸ hc)
  have here : valAt C w A = g.op.eval (g.inputs.map (fun i => ws.getD i false)) := by
    unfold valAt
    rw [wires, fold_old _ _ _ (by simp [step, len])]
    simp [step, List.getD_eq_getElem?_getD, len]
  rw [here, gate_test _ _ _ hp.1 hp.2]
  apply exists_congr
  intro c
  have hc (h : c ∈ g.inputs) := old c (e w lo hi c (hrd ▸ h))
  exact and_congr_right (fun h => by rw [hc h])


private def auto {N : ℕ} (C : Circuit) (p : Perm (Fin N)) (s : ℕ → ℕ) :=
  (∀ i j : Fin N, i < j → s (idx i j) = idx (p i) (p j)) ∧
  (∀ w : ℕ, num N ≤ w → w < num N+C.gates.length →
    num N ≤ s w ∧ s w < num N+C.gates.length ∧ opAt (num N) C (s w) = opAt (num N) C w ∧
    (reads (num N) C (s w)).toFinset = (reads (num N) C w).toFinset.image s) ∧
  s C.output = C.output

private theorem bool_eq {a b target : Bool} (h : (a = target ↔ b = target)) : a = b := by
  cases a <;> cases b <;> cases target <;> simp_all

private theorem transport {N : ℕ} {C : Circuit} (e : early (num N) C) (pl : plainC (num N) C)
    {p : Perm (Fin N)} {s : ℕ → ℕ} (au : auto C p s) (A : Set (Fin N))
    (w : ℕ) (hw : w < num N + C.gates.length) :
    valAt C (s w) (p • A) = valAt C w A := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases lo : w < num N
    · obtain ⟨i,j,h,rfl⟩ := idx_total lo
      rw [au.1 i j h]
      apply Bool.eq_iff_iff.mpr
      rw [input_val C _ (p.injective.ne h.ne), input_val C _ h.ne]
      simp only [← Perm.smul_def, Set.smul_mem_smul_set_iff]
    have hl := Nat.le_of_not_gt lo
    obtain ⟨hs,hu,ho,hr⟩ := au.2.1 w hl hw
    have mem (c : ℕ) : c ∈ reads (num N) C (s w) ↔ ∃ a ∈ reads (num N) C w, s a = c := by
      simpa only [List.mem_toFinset, Finset.mem_image] using
        (show c ∈ (reads (num N) C (s w)).toFinset ↔ c ∈ (reads (num N) C w).toFinset.image s by rw [hr])
    apply bool_eq (target := dst (opAt (num N) C w))
    nth_rw 1 [← ho]
    rw [gate_val _ e pl hs hu, gate_val _ e pl hl hw, ho]
    constructor
    · rintro ⟨_,hc,hv⟩
      obtain ⟨a,ha,rfl⟩ := (mem _).mp hc
      have lt := e w hl hw a ha
      exact ⟨a,ha,(ih a lt (lt_trans lt hw)) ▸ hv⟩
    · rintro ⟨a,ha,hv⟩
      have lt := e w hl hw a ha
      exact ⟨s a,(mem _).mpr ⟨a,ha,rfl⟩,by rw [ih a lt (lt_trans lt hw), hv]⟩

private def behavior {N : ℕ} (C : Circuit) (w : ℕ) : Set (Set (Fin N)) :=
  {A | valAt C w A = true}
private theorem behavior_move {N : ℕ} {C : Circuit} (e : early (num N) C) (pl : plainC (num N) C)
    {p : Perm (Fin N)} {s : ℕ → ℕ} (au : auto C p s)
    (w : ℕ) (hw : w < num N+C.gates.length) :
    p • behavior (N := N) C w = behavior C (s w) := by
  ext A
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  change valAt C w (p⁻¹ • A) = true ↔ valAt C (s w) A = true
  have he := transport e pl au (p⁻¹ • A) w hw
  rw [smul_inv_smul] at he
  rw [he]

private theorem val_invariant {N} {C : Circuit} {w : ℕ} {x y : Fin N}
    (h : swap x y • behavior (N := N) C w = behavior C w) (A : Set (Fin N)) :
    valAt C w (swap x y • A) = valAt C w A := by
  apply Bool.eq_iff_iff.mpr
  have he := Set.ext_iff.mp h A
  simpa only [Set.mem_smul_set_iff_inv_smul_mem, swap_inv, behavior, Set.mem_ofPred_eq] using he

private theorem out_bad {N} (C : Circuit) (w : ℕ) (h : num N+C.gates.length ≤ w)
    (A : Set (Fin N)) : valAt C w A = false := by
  apply List.getD_eq_default
  change (C.gates.foldl step (List.ofFn (bits A))).length ≤ w
  simpa only [fold_len, List.length_ofFn] using h

open CircuitLowerBounds Equiv
open scoped Pointwise

private theorem swapInsert {α : Type} [DecidableEq α] {A : Finset α} {u v : α}
    (hu : u ∉ A) (hv : v ∉ A) :
    swap u v • (↑(insert u A) : Set α) = ↑(insert v A) := by
  have h := swapSet (A : Set α) (x := u) (y := v) (by simpa using (iff_of_false hu hv))
  simp only [Finset.coe_insert, Set.smul_set_insert, Perm.smul_def, swap_apply_left, h]

private theorem swapErase {α : Type} [DecidableEq α] {B : Finset α} {u v : α}
    (hu : u ∈ B) (hv : v ∈ B) :
    swap u v • (↑(B.erase v) : Set α) = ↑(B.erase u) := by
  ext i
  simp only [Set.mem_smul_set_iff_inv_smul_mem, swap_inv, Perm.smul_def, Finset.mem_coe,
    Finset.mem_erase, swap_apply_def]
  split <;> (try split) <;> grind

private def adjVal {N} (C : Circuit) (w l : ℕ) (R : Finset (Fin N)) :=
  ∀ A : Finset (Fin N), A.card = l → ∀ u ∉ A, u ∉ R →
    valAt C w (↑A : Set (Fin N)) = valAt C w (↑(insert u A) : Set (Fin N))

private theorem traceWire {N : ℕ} {C : Circuit}
    (e : early (num N) C) (pl : plainC (num N) C)
    (sy : ∀ p : Perm (Fin N), ∃ s, auto C p s)
    (d l : ℕ) (hd : 1 ≤ d) (hl : 4*d ≤ l) (hn : l+4*d < N)
    (small : C.gates.length < 2^(d+1)) (w : ℕ) (hw : w < num N + C.gates.length) :
    ∃ R : Finset (Fin N), R.card ≤ 2*d ∧ adjVal C w l R := by
  classical
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases lo : w < num N
    · obtain ⟨i,j,h,rfl⟩ := idx_total lo
      refine ⟨{i,j}, ?_, ?_⟩
      · rw [Finset.card_pair h.ne]; omega
      · intro A _ u _ hu
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
        apply Bool.eq_iff_iff.mpr
        simp only [input_val C _ h.ne, Finset.mem_coe, Finset.mem_insert]
        tauto
    have lo' := Nat.le_of_not_gt lo
    let pool := (Finset.Ico (num N) (num N+C.gates.length)).image (behavior (N := N) C)
    have hp (p : Perm (Fin N)) : p • behavior (N := N) C w ∈ pool := by
      obtain ⟨s,au⟩ := sy p
      obtain ⟨a,b,_⟩ := au.2.1 w lo' hw
      exact Finset.mem_image.mpr ⟨s w,Finset.mem_Ico.mpr ⟨a,b⟩,(behavior_move e pl au w hw).symm⟩
    have hs : pool.card < 2^(d+1) := by
      apply lt_of_le_of_lt Finset.card_image_le
      simpa using small
    obtain ⟨R,hR,inv⟩ := swapSupport (behavior (N := N) C w) d pool hp hs (by simp; omega)
    refine ⟨R,hR,?_⟩
    intro A hA u hu huR
    let B := insert u A
    have hB : B.card = l+1 := by rw [Finset.card_insert_of_notMem hu,hA]
    have huB : u ∈ B := Finset.mem_insert_self _ _
    have rule (S : Finset (Fin N)) := gate_val (↑S : Set (Fin N)) e pl lo' hw
    apply bool_eq (target := dst (opAt (num N) C w))
    constructor
    · intro h
      obtain ⟨c,hc,hval⟩ := (rule A).mp h
      have lt := e w lo' hw c hc
      obtain ⟨T,hT,stable⟩ := ih c lt (lt_trans lt hw)
      have room : (R ∪ T).card < Aᶜ.card := by
        have := Finset.card_union_le R T
        rw [Finset.card_compl, Fintype.card_fin, hA]
        omega
      obtain ⟨v,hv,hm⟩ := Finset.exists_mem_notMem_of_card_lt_card room
      simp only [Finset.mem_union, not_or] at hm
      have hvA := Finset.mem_compl.mp hv
      have good := (rule (insert v A)).mpr ⟨c,hc,(stable A hA v hvA hm.2).symm.trans hval⟩
      have he := val_invariant (inv u huR v hm.1) (↑B : Set (Fin N))
      rw [show swap u v • (↑B : Set (Fin N)) = ↑(insert v A) from swapInsert hu hvA] at he
      exact he ▸ good
    · intro h
      obtain ⟨c,hc,hval⟩ := (rule B).mp h
      have lt := e w lo' hw c hc
      obtain ⟨T,hT,stable⟩ := ih c lt (lt_trans lt hw)
      have room : (R ∪ T).card < B.card := by
        have := Finset.card_union_le R T
        omega
      obtain ⟨v,hv,hm⟩ := Finset.exists_mem_notMem_of_card_lt_card room
      simp only [Finset.mem_union, not_or] at hm
      have card : (B.erase v).card = l := by rw [Finset.card_erase_of_mem hv,hB]; omega
      have hcval := stable (B.erase v) card v (Finset.notMem_erase _ _) hm.2
      rw [Finset.insert_erase hv] at hcval
      have good := (rule (B.erase v)).mpr ⟨c,hc,hcval.trans hval⟩
      have he := val_invariant (inv u huR v hm.1) (↑(B.erase v) : Set (Fin N))
      rw [swapErase huB hv, show B.erase u = A from Finset.erase_insert hu] at he
      exact he.trans good


private theorem bits_eq {N} (f : Fin (num N) → Bool) (A : Set (Fin N))
    (h : ∀ i j : Fin N, i < j → ((List.ofFn f).getD (idx i j) false = true ↔ i ∈ A ∧ j ∈ A)) :
    f = bits A := by
  funext w
  obtain ⟨i,j,hij,eqn⟩ := idx_total w.isLt
  have eqw : w = ⟨idx i j, idx_bound hij⟩ := Fin.ext eqn.symm
  rw [eqw]
  apply Bool.eq_iff_iff.mpr
  rw [bit_spec A hij]
  have hi : idx i j < (List.ofFn f).length := by simpa using idx_bound hij
  simpa only [List.getD_eq_getElem _ _ hi, List.getElem_ofFn] using h i j hij

private theorem finish (N k : ℕ) (C : Circuit) (mu : 4 ≤ min (k-1) (N-k))
    (e : early (num N) C) (pl : plainC (num N) C)
    (sy : ∀ p : Perm (Fin N), ∃ s, auto C p s)
    (y z : Fin (num N) → Bool)
    (hy : ∀ i j : Fin N, i < j → (List.ofFn y).getD (idx i j) false = decide (j.val+1 < k))
    (hz : ∀ i j : Fin N, i < j → (List.ofFn z).getD (idx i j) false = decide (j.val < k))
    (diff : C.eval (List.ofFn y) ≠ C.eval (List.ofFn z)) :
    2^(min (k-1) (N-k)/4 + 1) ≤ C.size := by
  classical
  by_contra! hs
  let d := min (k-1) (N-k)/4
  let l := k-1
  have hdl : 4*d ≤ l := by dsimp [d,l]; omega
  have hdn : l+4*d < N := by dsimp [d,l]; omega
  have hd : 1 ≤ d := by dsimp [d]; omega
  let u : Fin N := ⟨l,by omega⟩
  let A := Finset.Iio u
  let B := insert u A
  have hA : A.card = l := Fin.card_Iio u
  have hu : u ∉ A := by simp [A]
  have yA : y = bits (↑A : Set (Fin N)) := by
    apply bits_eq
    intro i j hij
    rw [hy i j hij]
    simp only [decide_eq_true_eq, Finset.mem_coe, A, Finset.mem_Iio]
    change j.val + 1 < k ↔ i.val < k-1 ∧ j.val < k-1
    have := Fin.val_fin_lt.mpr hij
    omega
  have zB : z = bits (↑B : Set (Fin N)) := by
    apply bits_eq
    intro i j hij
    rw [hz i j hij]
    simp only [decide_eq_true_eq, Finset.mem_coe, B, Finset.mem_insert, A, Finset.mem_Iio,
      Fin.ext_iff, ← Fin.val_fin_lt]
    change j.val < k ↔ (i.val = k-1 ∨ i.val < k-1) ∧ (j.val = k-1 ∨ j.val < k-1)
    have := Fin.val_fin_lt.mpr hij
    omega
  apply diff
  rw [yA,zB]
  change valAt C C.output (↑A : Set (Fin N)) = valAt C C.output (↑B : Set (Fin N))
  by_cases hw : C.output < num N + C.gates.length
  · obtain ⟨R,hR,stable⟩ := traceWire e pl sy d l hd hdl hdn hs C.output hw
    have room : R.card < Aᶜ.card := by rw [Finset.card_compl,Fintype.card_fin,hA]; omega
    obtain ⟨v,hv,hvR⟩ := Finset.exists_mem_notMem_of_card_lt_card room
    have hvA := Finset.mem_compl.mp hv
    have eqv := stable A hA v hvA hvR
    obtain ⟨s,au⟩ := sy (swap u v)
    have inv := behavior_move e pl au C.output hw
    rw [au.2.2] at inv
    have he := val_invariant inv (↑B : Set (Fin N))
    rw [show swap u v • (↑B : Set (Fin N)) = ↑(insert v A) from swapInsert hu hvA] at he
    exact eqv.trans he
  · rw [out_bad C _ (by omega),out_bad C _ (by omega)]

end PEqualNP.Outside.L_meta_171427

theorem PEqualNP.Outside.L_meta_171427 : ∀ (N k : ℕ),
  let n := N * (N - 1) / 2
  let op := fun (D : PEqualNP.CircuitLowerBounds.Circuit) (w : ℕ) => (D.gates.map PEqualNP.CircuitLowerBounds.Gate.op).getD (w - n) PEqualNP.CircuitLowerBounds.GateOp.and
  let rd := fun (D : PEqualNP.CircuitLowerBounds.Circuit) (w : ℕ) => (D.gates.map PEqualNP.CircuitLowerBounds.Gate.inputs).getD (w - n) []
  let Earlier := fun (D : PEqualNP.CircuitLowerBounds.Circuit) => ∀ w : ℕ, n ≤ w → w < n + D.gates.length → ∀ r ∈ rd D w, r < w
  let Plain := fun (D : PEqualNP.CircuitLowerBounds.Circuit) => ∀ w : ℕ, n ≤ w → w < n + D.gates.length → op D w ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and, PEqualNP.CircuitLowerBounds.GateOp.or, PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧ (op D w = PEqualNP.CircuitLowerBounds.GateOp.not → (rd D w).length = 1)
  let Sym := fun (D : PEqualNP.CircuitLowerBounds.Circuit) (π : Equiv.Perm (Fin N)) => ∃ σ : ℕ → ℕ,
    (∀ i j : Fin N, i < j → σ (PEqualNP.UniformTemplate.pairIdx (i : ℕ) (j : ℕ)) = PEqualNP.UniformTemplate.pairIdx ((π i : Fin N) : ℕ) ((π j : Fin N) : ℕ)) ∧
    (∀ w : ℕ, n ≤ w → w < n + D.gates.length → n ≤ σ w ∧ σ w < n + D.gates.length ∧ op D (σ w) = op D w ∧
      (rd D (σ w)).toFinset = (rd D w).toFinset.image σ) ∧
    (∀ w w' : ℕ, w < n + D.gates.length → w' < n + D.gates.length → σ w = σ w' → w = w') ∧
    σ D.output = D.output
  let edge := fun (y : Fin n → Bool) (i j : Fin N) => (List.ofFn y).getD (PEqualNP.UniformTemplate.pairIdx (i : ℕ) (j : ℕ)) false
  ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  4 ≤ min (k - 1) (N - k) →
  Earlier C → Plain C →
  (∀ π : Equiv.Perm (Fin N), Sym C π) →
  ∀ y z : Fin n → Bool,
    (∀ i j : Fin N, i < j → edge y i j = decide ((j : ℕ) + 1 < k)) →
    (∀ i j : Fin N, i < j → edge z i j = decide ((j : ℕ) < k)) →
    C.eval (List.ofFn y) ≠ C.eval (List.ofFn z) →
    2 ^ (min (k - 1) (N - k) / 4 + 1) ≤ C.size := by
  intro N k n op rd Earlier Plain Sym edge C mu he hp hs y z hy hz hd
  apply PEqualNP.Outside.L_meta_171427.finish N k C mu he hp _ y z hy hz hd
  intro p
  obtain ⟨s,hi,hg,_,ho⟩ := hs p
  exact ⟨s,hi,hg,ho⟩
