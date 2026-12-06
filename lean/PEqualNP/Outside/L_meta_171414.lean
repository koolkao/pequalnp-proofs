import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171414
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

open CircuitLowerBounds Equiv

private def norm (w : ℕ) (g : Gate) : Gate :=
  match g.op with
  | .and => if ∀ r ∈ g.inputs, r < w then g else ⟨.or, []⟩
  | .or => ⟨.or, g.inputs.filter (· < w)⟩
  | .not => match g.inputs with
    | [] => ⟨.and, []⟩
    | r :: _ => if r < w then ⟨.not, [r]⟩ else ⟨.and, []⟩
  | _ => ⟨.or, []⟩

private theorem norm_spec (w : ℕ) (g : Gate) (h : plainOp g.op) :
    let t := norm w g
    (∀ r ∈ t.inputs, r < w) ∧ plainOp t.op ∧
    (t.op = .not → t.inputs.length = 1) ∧
    ∀ f : ℕ → Bool, t.op.eval (t.inputs.map f) =
      g.op.eval (g.inputs.map fun r => if r < w then f r else false) := by
  obtain ⟨o,l⟩ := g
  change o = .and ∨ o = .or ∨ o = .not at h
  rcases h with rfl | rfl | rfl
  · by_cases h : ∀ r ∈ l, r < w
    · simp only [norm, ite_eq_left h]
      refine ⟨h, Or.inl rfl, by simp, ?_⟩
      intro f
      congr 1
      apply List.map_congr_left
      intro r hr
      simp [h r hr]
    · simp only [norm, ite_eq_right h]
      refine ⟨by simp, Or.inr (Or.inl rfl), by simp, ?_⟩
      push Not at h
      obtain ⟨r,hr,hn⟩ := h
      intro f
      symm
      simp [GateOp.eval, List.all_eq_false]
      exact ⟨r, hr, by simp [show ¬ r < w by omega]⟩
  · simp [norm, plainOp, GateOp.eval]
  · cases l with
    | nil => simp [norm, plainOp, GateOp.eval]
    | cons r l => by_cases hr : r < w <;> simp [norm, hr, plainOp, GateOp.eval]

private def wire (n m : ℕ) (a : Fin n → Fin n) (p r : ℕ) :=
  if h : r < n then (a ⟨r,h⟩).val else n + (r-n)*m + p

private theorem wire_old {n m p r j : ℕ} (a : Fin n → Fin n)
    (hp : p < m) (hr : r < n+j) : wire n m a p r < n+j*m + p := by
  unfold wire
  split
  · next h => have := (a ⟨r,h⟩).isLt; omega
  · next h =>
      have h₁ : r-n < j := by omega
      have := Nat.mul_lt_mul_of_pos_right h₁ (by omega : 0 < m)
      omega

private def atWire (C : Circuit) {n : ℕ} (y : Fin n → Bool) (r : ℕ) :=
  (C.wires (List.ofFn y)).getD r false

private theorem at_input (C : Circuit) {n : ℕ} (y : Fin n → Bool) (r : Fin n) :
    atWire C y r = y r := by
  change (C.gates.foldl step _).getD _ false = _
  rw [fold_old _ _ _ (by simp)]
  simp [List.getD_eq_getElem?_getD, r.isLt]

private theorem at_gate (C : Circuit) {n : ℕ} (y : Fin n → Bool) (j : Fin C.gates.length) :
    let g := C.gates[j.val]
    atWire C y (n+j.val) = g.op.eval
      (g.inputs.map fun r => if r < n+j.val then atWire C y r else false) := by
  let ws := (C.gates.take j.val).foldl step (List.ofFn y)
  have hl : ws.length = n+j.val := by simp [ws, fold_len]
  have hw : C.wires (List.ofFn y) =
      (C.gates.drop (j.val+1)).foldl step (step ws C.gates[j.val]) := by
    change C.gates.foldl step _ = _
    conv_lhs => rw [← List.take_append_drop j.val C.gates, List.foldl_append,
      List.drop_eq_getElem_cons j.isLt]
    rfl
  have hk (r : ℕ) : (if r < n+j.val then atWire C y r else false) = ws.getD r false := by
    split
    · next h =>
        unfold atWire
        rw [hw, fold_old _ _ _ (by simp [step, hl]; omega)]
        exact List.getD_append _ _ _ _ (hl ▸ h)
    · next h => simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : ws.length ≤ r)]
  simp only [hk]
  unfold atWire
  rw [hw, fold_old _ _ _ (by simp [step, hl])]
  simp [step, List.getD_eq_getElem?_getD, hl]

open CircuitLowerBounds Equiv

private def slots {n m} (act : Fin m → Perm (Fin n)) (p : Fin m) :=
  wire n m (act p) p.val

private def row {n m} (act : Fin m → Perm (Fin n)) (C : Circuit)
    (j : Fin C.gates.length) (p : Fin m) : Gate :=
  let t := norm (n+j.val) C.gates[j.val]
  ⟨t.op, t.inputs.map (slots act p)⟩

private def code {m : ℕ} (j : ℕ) (p : Fin m) : ℕ := j*m + p.val

private theorem code_lt {m j l} (p : Fin m) (h : j < l) : code j p < l*m := by
  have := Nat.mul_le_mul_right m (show j+1 ≤ l from h)
  rw [Nat.add_mul] at this
  unfold code
  omega

private def rows {n m} (act : Fin m → Perm (Fin n)) (C : Circuit) (hm : 0 < m) :=
  List.ofFn fun i : Fin (C.gates.length*m) =>
    row act C ⟨i.val / m, (Nat.div_lt_iff_lt_mul hm).mpr i.isLt⟩
      ⟨i.val % m, Nat.mod_lt _ hm⟩

private def top {n m} (act : Fin m → Perm (Fin n)) (C : Circuit) : Gate :=
  if C.output < n+C.gates.length then ⟨.and, List.ofFn fun p => slots act p C.output⟩
  else ⟨.or, []⟩

private def make {n m} (act : Fin m → Perm (Fin n)) (C : Circuit) (hm : 0 < m) : Circuit :=
  ⟨rows act C hm ++ [top act C], n+C.gates.length*m⟩

private theorem rows_len {n m} (act : Fin m → Perm (Fin n)) (C : Circuit) (hm : 0 < m) :
    (rows act C hm).length = C.gates.length*m := by simp [rows]

private theorem make_len {n m} (act : Fin m → Perm (Fin n)) (C : Circuit) (hm : 0 < m) :
    (make act C hm).gates.length = C.gates.length*m+1 := by simp [make,rows_len]

private theorem row_at {n m} (act : Fin m → Perm (Fin n)) (C : Circuit) (hm : 0 < m)
    (j : Fin C.gates.length) (p : Fin m) :
    (make act C hm).gates[code j p]'(by rw [make_len]; have := code_lt p j.isLt; omega) =
      row act C j p := by
  have hi : code j.val p < (rows act C hm).length := by rw [rows_len]; exact code_lt p j.isLt
  change (rows act C hm ++ [top act C])[code j p]'(by simp; omega) = _
  rw [List.getElem_append_left hi]
  simp only [rows, List.getElem_ofFn]
  congr 1
  · apply Fin.ext
    simp [code, Nat.mul_comm j.val m, Nat.mul_add_div hm, Nat.div_eq_of_lt p.isLt]
  · apply Fin.ext
    simp [code, Nat.mod_eq_of_lt p.isLt]

private theorem top_at {n m} (act : Fin m → Perm (Fin n)) (C : Circuit) (hm : 0 < m) :
    (make act C hm).gates[C.gates.length*m]'(by rw [make_len]; omega) = top act C := by
  simp [make, List.getElem_append_right, rows_len]

private theorem gate_cases {n m} {act : Fin m → Perm (Fin n)} {C : Circuit} {hm : 0 < m}
    {w : ℕ} (lo : n ≤ w) (hi : w < n+(make act C hm).gates.length) :
    (∃ (j : Fin C.gates.length) (p : Fin m), w = n+code j p) ∨ w = n+C.gates.length*m := by
  rw [make_len] at hi
  by_cases h : w-n < C.gates.length*m
  · left
    refine ⟨⟨(w-n)/m, (Nat.div_lt_iff_lt_mul hm).mpr h⟩, ⟨(w-n)%m,Nat.mod_lt _ hm⟩, ?_⟩
    simp only [code]
    have := Nat.mod_add_div (w-n) m
    rw [Nat.mul_comm m] at this
    omega
  · right; omega

private theorem gate_fields (n : ℕ) (C : Circuit) (i : ℕ) (hi : i < C.gates.length) :
    opAt n C (n+i) = C.gates[i].op ∧ reads n C (n+i) = C.gates[i].inputs := by
  simp [opAt, reads, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private theorem row_fields {n m} (act : Fin m → Perm (Fin n)) (C : Circuit) (hm : 0 < m)
    (j : Fin C.gates.length) (p : Fin m) :
    let D := make act C hm
    opAt n D (n+code j p) = (row act C j p).op ∧
      reads n D (n+code j p) = (row act C j p).inputs := by
  have h := gate_fields n (make act C hm) (code j p) (by rw [make_len]; have := code_lt p j.isLt; omega)
  rwa [row_at] at h

private theorem top_fields {n m} (act : Fin m → Perm (Fin n)) (C : Circuit) (hm : 0 < m) :
    let D := make act C hm
    opAt n D (n+C.gates.length*m) = (top act C).op ∧
      reads n D (n+C.gates.length*m) = (top act C).inputs := by
  have h := gate_fields n (make act C hm) (C.gates.length*m) (by rw [make_len]; omega)
  rwa [top_at] at h

private theorem slot_bound {n m} (act : Fin m → Perm (Fin n)) (p : Fin m) {r l : ℕ}
    (hr : r < n+l) : slots act p r < n+l*m := by
  unfold slots wire
  split
  · next h => have := (act p ⟨r,h⟩).isLt; omega
  · next h => have := code_lt p (show r-n < l by omega); unfold code at this; omega

private theorem valid_copies {n m} (act : Fin m → Perm (Fin n)) (C : Circuit) (hm : 0 < m)
    (basis : ∀ g ∈ C.gates, plainOp g.op) :
    early n (make act C hm) ∧ plainC n (make act C hm) := by
  have allw (w : ℕ) (hl : n ≤ w) (hr : w < n+(make act C hm).gates.length) :
      (∀ r ∈ reads n (make act C hm) w, r < w) ∧
      plainOp (opAt n (make act C hm) w) ∧
      (opAt n (make act C hm) w = .not → (reads n (make act C hm) w).length = 1) := by
    rcases gate_cases hl hr with ⟨j,p,rfl⟩ | rfl
    · obtain ⟨ho,hd⟩ := row_fields act C hm j p
      rw [ho,hd]
      obtain ⟨he,hb,hs,_⟩ := norm_spec (n+j.val) C.gates[j.val]
        (basis _ (List.getElem_mem _))
      refine ⟨?_, hb, ?_⟩
      · intro r hr
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
        simpa [slots, code, Nat.add_assoc] using wire_old (act p) p.isLt (he a ha)
      · simpa [row] using hs
    · obtain ⟨ho,hd⟩ := top_fields act C hm
      rw [ho,hd]
      unfold top
      split
      · next h =>
          refine ⟨?_, Or.inl rfl, by simp⟩
          intro r hr
          obtain ⟨p,rfl⟩ := List.mem_ofFn.mp hr
          exact slot_bound act p h
      · exact ⟨by simp, Or.inr (Or.inl rfl), by simp⟩
  exact ⟨fun w hl hr => (allw w hl hr).1, fun w hl hr => (allw w hl hr).2⟩

private theorem eval_earlier (C : Circuit) {n} (y : Fin n → Bool) (he : early n C)
    (j : Fin C.gates.length) : atWire C y (n+j.val) =
      C.gates[j.val].op.eval (C.gates[j.val].inputs.map (atWire C y)) := by
  rw [at_gate]
  congr 1
  apply List.map_congr_left
  intro r hr
  have hrd := (gate_fields n C j.val j.isLt).2
  have h := he (n+j.val) (by omega) (by have := j.isLt; omega) r (hrd ▸ hr)
  simp [h]

private theorem copy_eval {n m} (act : Fin m → Perm (Fin n)) (C : Circuit) (hm : 0 < m)
    (basis : ∀ g ∈ C.gates, plainOp g.op) (p : Fin m) (y : Fin n → Bool)
    (r : ℕ) (hr : r < n + C.gates.length) :
    atWire (make act C hm) y (slots act p r) = atWire C (y ∘ act p) r := by
  let D := make act C hm
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_cases hi : r < n
    · change atWire D y (wire n m _ _ r) = _
      rw [wire, dite_eq_left hi, at_input]
      exact (at_input C (y ∘ act p) ⟨r,hi⟩).symm
    let j : Fin C.gates.length := ⟨r-n, by omega⟩
    have eqr : r = n+j.val := by dsimp [j]; omega
    have hwire : slots act p r = n+code j p := by
      simp [slots, wire, hi, code, j, Nat.add_assoc]
    let i : Fin D.gates.length := ⟨code j p, by
      dsimp [D]; rw [make_len]; have := code_lt p j.isLt; omega⟩
    have he := eval_earlier D y (valid_copies act C hm basis).1 i
    change atWire D y (n+code j p) = _ at he
    have hiG : D.gates[i.val] = row act C j p := row_at act C hm j p
    rw [hiG] at he
    rw [hwire, he, eqr, at_gate]
    have hs := norm_spec (n+j.val) C.gates[j.val] (basis _ (List.getElem_mem _))
    rw [← hs.2.2.2 (atWire C (y ∘ act p))]
    simp only [row, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a ha
    exact ih a (eqr ▸ hs.1 a ha) (by have := hs.1 a ha; omega)

private theorem make_eval {n m} (act : Fin m → Perm (Fin n)) (C : Circuit) (hm : 0 < m)
    (basis : ∀ g ∈ C.gates, plainOp g.op) (f : (Fin n → Bool) → Bool)
    (hc : ∀ y, C.eval (List.ofFn y) = f y) (hinv : ∀ p y, f (y ∘ act p) = f y) :
    ∀ y, (make act C hm).eval (List.ofFn y) = f y := by
  intro y
  let D := make act C hm
  let i : Fin D.gates.length := ⟨C.gates.length*m, by dsimp [D]; rw [make_len]; omega⟩
  change atWire D y (n+i.val) = _
  rw [eval_earlier D y (valid_copies act C hm basis).1 i]
  have hiG : D.gates[i.val] = top act C := top_at act C hm
  rw [hiG]
  unfold top
  split
  · next ho =>
      have e (p : Fin m) : atWire D y (slots act p C.output) = f y :=
        (copy_eval act C hm basis p y _ ho).trans ((hc _).trans (hinv p y))
      apply Bool.eq_iff_iff.mpr
      simp [GateOp.eval, List.all_eq_true, e, Fin.pos_iff_nonempty.mp hm]
  · next ho =>
      have hl : (C.wires (List.ofFn y)).length = n+C.gates.length := by
        change (C.gates.foldl step _).length = _
        simp [fold_len]
      rw [← hc y]
      simp [GateOp.eval, Circuit.eval, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega :
        (C.wires (List.ofFn y)).length ≤ C.output)]

open CircuitLowerBounds Equiv

private def symmetry {N} (C : Circuit) (π : Perm (Fin N)) :=
  ∃ σ : ℕ → ℕ,
  (∀ i j : Fin N, i < j → σ (idx i j) = idx (π i) (π j)) ∧
  (∀ w : ℕ, num N ≤ w → w < num N + C.gates.length →
    num N ≤ σ w ∧ σ w < num N + C.gates.length ∧
    opAt (num N) C (σ w) = opAt (num N) C w ∧
    (reads (num N) C (σ w)).toFinset = (reads (num N) C w).toFinset.image σ) ∧
  (∀ w w', w < num N + C.gates.length → w' < num N + C.gates.length → σ w = σ w' → w = w') ∧
  σ C.output = C.output

private theorem pair_bound {N} {i j : Fin N} (h : i ≠ j) : idx i j < num N := by
  rcases lt_or_gt_of_ne h with h|h
  · exact idx_bound h
  · rw [idx_comm]; exact idx_bound h

private def pairWire {N} (i j : Fin N) (h : i ≠ j) : Fin (num N) :=
  ⟨idx i j,pair_bound h⟩

private noncomputable def move {N} (π : Perm (Fin N)) (r : Fin (num N)) : Fin (num N) :=
  let i := (idx_total r.isLt).choose
  let j := (idx_total r.isLt).choose_spec.choose
  pairWire (π i) (π j) (π.injective.ne (idx_total r.isLt).choose_spec.choose_spec.1.ne)

private theorem move_sort {N} (π : Perm (Fin N)) {i j : Fin N} (h : i < j) :
    move π (pairWire i j h.ne) = pairWire (π i) (π j) (π.injective.ne h.ne) := by
  let r := pairWire i j h.ne
  have hs := (idx_total r.isLt).choose_spec.choose_spec
  have he := idx_inj hs.1 h hs.2
  apply Fin.ext
  change idx (π (idx_total r.isLt).choose) (π (idx_total r.isLt).choose_spec.choose) = _
  exact congrArg₂ (fun x y => idx (π x) (π y)) he.1 he.2

private theorem move_pair {N} (π : Perm (Fin N)) {i j : Fin N} (h : i ≠ j) :
    move π (pairWire i j h) = pairWire (π i) (π j) (π.injective.ne h) := by
  rcases lt_or_gt_of_ne h with h|h
  · exact move_sort π h
  · have eqw {a b : Fin N} (hh : a ≠ b) : pairWire a b hh = pairWire b a hh.symm :=
      Fin.ext (idx_comm a b)
    rw [eqw h.ne.symm, move_sort π h, eqw (π.injective.ne h.ne)]

private theorem all_pairs {N} (r : Fin (num N)) :
    ∃ i j : Fin N, ∃ h : i ≠ j, r = pairWire i j h := by
  obtain ⟨i,j,h,he⟩ := idx_total r.isLt
  exact ⟨i,j,h.ne,Fin.ext he.symm⟩

private noncomputable def edgePerm {N} (π : Perm (Fin N)) : Perm (Fin (num N)) where
  toFun := move π
  invFun := move π.symm
  left_inv r := by obtain ⟨i,j,h,rfl⟩ := all_pairs r; simp only [move_pair, symm_apply_apply]
  right_inv r := by obtain ⟨i,j,h,rfl⟩ := all_pairs r; simp only [move_pair, apply_symm_apply]

private theorem perm_pair {N} (π : Perm (Fin N)) {i j : Fin N} (h : i ≠ j) :
    edgePerm π (pairWire i j h) = pairWire (π i) (π j) (π.injective.ne h) := move_pair π h

private theorem perm_mul {N} (a b : Perm (Fin N)) (r : Fin (num N)) :
    edgePerm (a*b) r = edgePerm a (edgePerm b r) := by
  obtain ⟨i,j,h,rfl⟩ := all_pairs r
  simp only [perm_pair, Perm.mul_apply]

private def relabel {n m} (a : Perm (Fin n)) (b : Perm (Fin m)) (hm : 0 < m) (l w : ℕ) :=
  if h : w < n then (a ⟨w,h⟩).val else
  if w < n+l*m then n+code ((w-n)/m) (b ⟨(w-n)%m,Nat.mod_lt _ hm⟩) else w

private theorem rel_in {n m} (a : Perm (Fin n)) (b : Perm (Fin m)) (hm : 0 < m) (l : ℕ)
    (r : Fin n) : relabel a b hm l r = a r := by simp [relabel]

private theorem rel_gate {n m} (a : Perm (Fin n)) (b : Perm (Fin m)) (hm : 0 < m)
    {l j : ℕ} (hj : j < l) (p : Fin m) :
    relabel a b hm l (n+code j p) = n+code j (b p) := by
  have hb := code_lt p hj
  have he : (code j p)/m = j := by
    simp [code, Nat.mul_comm j m, Nat.mul_add_div hm, Nat.div_eq_of_lt p.isLt]
  have hf : (code j p)%m = p.val := by simp [code, Nat.mod_eq_of_lt p.isLt]
  simp [relabel, hb, he, hf]

private theorem rel_top {n m} (a : Perm (Fin n)) (b : Perm (Fin m)) (hm : 0 < m) (l : ℕ) :
    relabel a b hm l (n+l*m) = n+l*m := by simp [relabel]

private theorem list_image (f : ℕ → ℕ) (l : List ℕ) :
    (l.map f).toFinset = l.toFinset.image f := by ext; simp

private theorem sym_copy {N m} (act : Fin m → Perm (Fin (num N))) (C : Circuit)
    (hm : 0 < m) (basis : ∀ g ∈ C.gates, plainOp g.op) (π : Perm (Fin N))
    (b : Perm (Fin m)) (hb : ∀ p i, act (b p) i = edgePerm π (act p i)) :
    symmetry (make act C hm) π := by
  classical
  let n := num N
  let l := C.gates.length
  let a := edgePerm π
  let σ := relabel a b hm l
  let τ := relabel a.symm b.symm hm l
  have moveSlot (p : Fin m) (r : ℕ) (hr : r < n+l) :
      σ (slots act p r) = slots act (b p) r := by
    by_cases hi : r < num N
    · simp only [σ, slots, wire, dite_eq_left hi, rel_in, hb, a]
    · simp only [slots, wire, dite_eq_right hi, Nat.add_assoc]
      change relabel a b hm l (n+code (r-n) p) = n+code (r-n) (b p)
      exact rel_gate _ _ _ (by omega) _
  refine ⟨σ, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact (rel_in a b hm l (pairWire i j hij.ne)).trans
      (congrArg Fin.val (perm_pair π hij.ne))
  · intro w hl hh
    rcases gate_cases hl hh with ⟨j,p,rfl⟩ | rfl
    · have hs : σ (n+code j p) = n+code j (b p) := rel_gate _ _ _ j.isLt _
      change n ≤ σ (n+code j p) ∧ _
      rw [hs]
      obtain ⟨h₁,h₂⟩ := row_fields act C hm j p
      obtain ⟨h₃,h₄⟩ := row_fields act C hm j (b p)
      rw [h₁,h₂,h₃,h₄,make_len]
      refine ⟨by omega, by have := code_lt (b p) j.isLt; dsimp [n]; omega, rfl, ?_⟩
      simp only [row, list_image, Finset.image_image]
      apply Finset.image_congr
      intro r hr
      apply Eq.symm
      apply moveSlot
      have he := (norm_spec (n+j.val) C.gates[j.val] (basis _ (List.getElem_mem _))).1 r
        (List.mem_toFinset.mp hr)
      dsimp [l]; have := j.isLt; omega
    · have hs : σ (n+l*m) = n+l*m := rel_top _ _ _ _
      change n ≤ σ (n+l*m) ∧ _
      rw [hs,make_len]
      refine ⟨by omega, by dsimp [n,l]; omega, rfl, ?_⟩
      rw [(top_fields act C hm).2]
      unfold top
      split
      · next ho =>
          ext r
          simp only [List.mem_toFinset, List.mem_ofFn, Finset.mem_image]
          constructor
          · rintro ⟨p,rfl⟩
            exact ⟨_, ⟨b.symm p,rfl⟩, by rw [moveSlot _ _ ho, b.apply_symm_apply]⟩
          · rintro ⟨_,⟨p,rfl⟩,rfl⟩
            exact ⟨b p,(moveSlot _ _ ho).symm⟩
      · simp
  · have inv (w : ℕ) (hw : w < n+(make act C hm).gates.length) : τ (σ w) = w := by
      by_cases h : w < n
      · let r : Fin n := ⟨w,h⟩
        change relabel a.symm b.symm hm l (relabel a b hm l r) = r.val
        rw [rel_in, rel_in, symm_apply_apply]
      rcases gate_cases (by omega) hw with ⟨j,p,rfl⟩ | rfl
      · change relabel a.symm b.symm hm l (relabel a b hm l (n+code j p)) = _
        rw [rel_gate _ _ _ j.isLt, rel_gate _ _ _ j.isLt, symm_apply_apply]
      · change relabel a.symm b.symm hm l (relabel a b hm l (n+l*m)) = _
        rw [rel_top, rel_top]
    intro w w' hw hw' he
    exact (inv w hw).symm.trans ((congrArg τ he).trans (inv w' hw'))
  · exact rel_top _ _ _ _

open CircuitLowerBounds Equiv

private def edgeVal {N} (y : Fin (num N) → Bool) (i j : Fin N) :=
  (List.ofFn y).getD (idx i j) false

private theorem edgeVal_eq {N} (y : Fin (num N) → Bool) {i j : Fin N} (h : i ≠ j) :
    edgeVal y i j = y (pairWire i j h) := by
  simp [edgeVal, List.getD_eq_getElem?_getD, pair_bound h, pairWire]

private theorem restrict_perm {N} (B : Finset (Fin N)) (π : Perm (Fin N))
    (h : ∀ v ∉ B, π v = v) : ∃ g : Perm (↥B), Perm.ofSubtype g = π := by
  have hmem (x : Fin N) : π x ∈ B ↔ x ∈ B := by
    by_cases hx : x ∈ B
    · constructor
      · exact fun _ => hx
      · intro _
        by_contra hn
        have e := π.injective (h (π x) hn)
        exact hn (e.symm ▸ hx)
    · simp [h x hx]
  exact ⟨π.subtypePerm hmem, Perm.ofSubtype_subtypePerm hmem (fun x hx => by
    by_contra hn
    exact hx (h x hn))⟩

private theorem upper {N} (B : Finset (Fin N)) (S : ℕ) (f : (Fin (num N) → Bool) → Bool)
    (C : Circuit) (invar : ∀ π : Perm (Fin N), ∀ y z : Fin (num N) → Bool,
      (∀ i j : Fin N, i ≠ j → edgeVal z (π i) (π j) = edgeVal y i j) → f z = f y)
    (basis : ∀ g ∈ C.gates, plainOp g.op) (bound : C.size ≤ S)
    (hc : ∀ y, C.eval (List.ofFn y) = f y) :
    ∃ D : Circuit, early (num N) D ∧ plainC (num N) D ∧
    (∀ π : Perm (Fin N), (∀ v ∉ B, π v = v) → symmetry D π) ∧
    D.size ≤ B.card.factorial*S+1 ∧ ∀ y, D.eval (List.ofFn y) = f y := by
  classical
  let m := B.card.factorial
  have hm : 0 < m := Nat.factorial_pos _
  let e : Perm (↥B) ≃ Fin m := Fintype.equivFinOfCardEq (by simp [m, Fintype.card_perm])
  let act (p : Fin m) := edgePerm (Perm.ofSubtype (e.symm p))
  have he := valid_copies act C hm basis
  refine ⟨make act C hm, he.1, he.2, ?_, ?_, ?_⟩
  · intro π hπ
    obtain ⟨g,rfl⟩ := restrict_perm B π hπ
    refine sym_copy act C hm basis _ (e.permCongr (Equiv.mulLeft g)) ?_
    intro p i
    simp only [act, permCongr_apply, symm_apply_apply]
    change edgePerm (Perm.ofSubtype (g*e.symm p)) i = _
    rw [map_mul, perm_mul]
  · change (make act C hm).gates.length ≤ _
    rw [make_len, Nat.mul_comm]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ bound) _
  · apply make_eval act C hm basis f hc
    intro p y
    apply Eq.symm
    apply invar (Perm.ofSubtype (e.symm p))
    intro i j hij
    rw [edgeVal_eq _ ((Perm.ofSubtype (e.symm p)).injective.ne hij), edgeVal_eq _ hij]
    simp only [Function.comp_apply, act, perm_pair]

open CircuitLowerBounds Equiv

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

private theorem clique_edge {N} (U : Finset (Fin N)) {i j : Fin N} (h : i ≠ j) :
    edgeVal (bits (↑U : Set (Fin N))) i j = true ↔ i ∈ U ∧ j ∈ U := by
  have sorted {a b : Fin N} (hl : a < b) :
      edgeVal (bits (↑U : Set (Fin N))) a b = true ↔ a ∈ U ∧ b ∈ U := by
    rw [edgeVal_eq _ hl.ne]
    exact bit_spec _ hl
  rcases lt_or_gt_of_ne h with h|h
  · exact sorted h
  · have he (y : Fin (num N) → Bool) : edgeVal y i j = edgeVal y j i := by
      simp only [edgeVal, idx_comm i j]
    rw [he, sorted h, and_comm]

private theorem clique_test {N k} (U : Finset (Fin N)) (hk : 2 ≤ k) :
    (∃ K : Finset (Fin N), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, i < j →
      edgeVal (bits (↑U : Set (Fin N))) i j = true) ↔ k ≤ U.card := by
  constructor
  · rintro ⟨K,hK,edges⟩
    rw [← hK]
    apply Finset.card_le_card
    intro i hi
    obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp (by omega : 1 < K.card)
    have other : ∃ j ∈ K, i ≠ j := by
      by_cases h : i = a
      · exact ⟨b,hb,h ▸ hab⟩
      · exact ⟨a,ha,h⟩
    obtain ⟨j,hj,hn⟩ := other
    rcases lt_or_gt_of_ne hn with h|h
    · exact ((clique_edge U hn).mp (edges i hi j hj h)).1
    · exact ((clique_edge U hn.symm).mp (edges j hj i hi h)).2
  · intro h
    obtain ⟨K,hK,hc⟩ := Finset.exists_subset_card_eq h
    exact ⟨K,hc,fun i hi j hj hl => (clique_edge U hl.ne).mpr ⟨hK hi,hK hj⟩⟩

private theorem clique_local {N} (F A D : Finset (Fin N)) (i j : Fin N) (hne : i ≠ j)
    (h : A ∩ {i,j} = D ∩ {i,j}) :
    edgeVal (bits (↑(F ∪ A) : Set (Fin N))) i j = edgeVal (bits (↑(F ∪ D) : Set (Fin N))) i j := by
  apply Bool.eq_iff_iff.mpr
  rw [clique_edge _ hne, clique_edge _ hne]
  have hs (x : Fin N) (hx : x ∈ ({i,j} : Finset (Fin N))) : x ∈ A ↔ x ∈ D := by
    simpa [hx] using (show x ∈ A ∩ {i,j} ↔ x ∈ D ∩ {i,j} by rw [h])
  simp only [Finset.mem_union, hs i (by simp), hs j (by simp)]

private theorem clique_move {N} {B F : Finset (Fin N)} (hF : F ⊆ Bᶜ)
    (π : Perm (Fin N)) (fix : ∀ v ∉ B, π v = v) (A : Finset (Fin N)) (i j : Fin N) (h : i ≠ j) :
    edgeVal (bits (↑(F ∪ A.image π) : Set (Fin N))) (π i) (π j) =
    edgeVal (bits (↑(F ∪ A) : Set (Fin N))) i j := by
  have im : F.image π = F := by
    calc F.image π = F.image id := Finset.image_congr fun x hx => fix x (Finset.mem_compl.mp (hF hx))
         _ = F := Finset.image_id
  apply Bool.eq_iff_iff.mpr
  rw [clique_edge _ (π.injective.ne h), clique_edge _ h, ← im, ← Finset.image_union]
  simp [im]

open Equiv Equiv.Perm

variable {α : Type} [Fintype α] [DecidableEq α]

private def Family (H : Subgroup (Perm α)) (t : ℕ) : Prop :=
  ∃ (R : Finset α) (ι : Type) (f : ι → Perm α),
    R.card ≤ 2 * t ∧ Nat.card ι = 2 ^ t ∧
    Function.Injective (fun i => (f i : Perm α ⧸ H)) ∧
    (∀ i x, x ∉ R → f i x = x) ∧
    (∀ i, f i * f i = 1) ∧
    (∀ i j, ∃ k, f i * f j = f k)

omit [Fintype α] [DecidableEq α] in
private theorem emptyFamily (H : Subgroup (Perm α)) : Family H 0 := by
  refine ⟨∅, Unit, fun _ => 1, by simp, by simp, ?_, by simp, by simp, ?_⟩
  · exact fun _ _ _ => Subsingleton.elim _ _
  · exact fun _ _ => ⟨(), one_mul _⟩

omit [DecidableEq α] in
private theorem rankBound {H : Subgroup (Perm α)} {t : ℕ}
    (h : Family H t) : t ≤ Nat.log 2 H.index := by
  obtain ⟨_, ι, f, _, hc, hi, _⟩ := h
  apply Nat.le_log_of_pow_le (by decide)
  rw [← hc, Subgroup.index_eq_card]
  exact Nat.card_le_card_of_injective _ hi

omit [Fintype α] in
private theorem extendFamily {H : Subgroup (Perm α)} {t : ℕ}
    {R : Finset α} {ι : Type} (f : ι → Perm α)
    (hr : R.card ≤ 2 * t) (hc : Nat.card ι = 2 ^ t)
    (hi : Function.Injective (fun i => (f i : Perm α ⧸ H)))
    (hf : ∀ i x, x ∉ R → f i x = x) (hs : ∀ i, f i * f i = 1)
    (hm : ∀ i j, ∃ k, f i * f j = f k)
    (x y : α) (hx : x ∉ R) (hy : y ∉ R)
    (hd : ∀ i j, (f i : Perm α ⧸ H) ≠ ↑(swap x y * f j)) :
    Family H (t + 1) := by
  classical
  let d (b : Bool) : Perm α := if b then swap x y else 1
  let e (p : Bool × ι) := d p.1 * f p.2
  have hcomm i b : Commute (f i) (d b) := by
    cases b
    · simp [d]
    · change f i * swap x y = swap x y * f i
      rw [mul_swap_eq_swap_mul, hf i x hx, hf i y hy]
  have hprod b c : d b * d c = d (Bool.xor b c) := by
    cases b <;> cases c <;> simp [d]
  refine ⟨insert x (insert y R), Bool × ι, e, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := Finset.card_insert_le x (insert y R)
    have := Finset.card_insert_le y R
    omega
  · rw [Nat.card_prod, hc, pow_succ, mul_comm]
    simp [Nat.card_eq_fintype_card]
  · rintro ⟨b,i⟩ ⟨c,j⟩ h
    cases b <;> cases c <;> simp only [e, d, Bool.false_eq_true, ite_false, one_mul,
      ite_true] at h
    · exact Prod.ext rfl (hi h)
    · exact (hd i j h).elim
    · exact (hd j i h.symm).elim
    · exact Prod.ext rfl (hi (QuotientGroup.mk_mul_left_cancel_iff.mp h))
  · rintro ⟨b,i⟩ z hz
    simp only [Finset.mem_insert, not_or] at hz
    cases b <;> simp [e, d, mul_apply, hf i z hz.2.2, swap_apply_of_ne_of_ne hz.1 hz.2.1]
  · rintro ⟨b,i⟩
    change d b * f i * (d b * f i) = 1
    rw [(hcomm i b).mul_mul_mul_comm, hs, mul_one]
    cases b <;> simp [d]
  · rintro ⟨b,i⟩ ⟨c,j⟩
    obtain ⟨k,hk⟩ := hm i j
    refine ⟨(Bool.xor b c,k), ?_⟩
    change d b * f i * (d c * f j) = d (Bool.xor b c) * f k
    rw [(hcomm i c).mul_mul_mul_comm, hprod, hk]

private theorem evenList
    (K : Subgroup (Perm α))
    (hpair : ∀ a b : Perm α, a.IsSwap → b.IsSwap → a * b ∈ K)
    (l : List (Perm α)) (hl : ∀ a ∈ l, IsSwap a) (he : sign l.prod = 1) :
    l.prod ∈ K := by
  match l with
  | [] => exact K.one_mem
  | [a] =>
    have ha := (hl a (by simp)).sign_eq
    simp only [List.prod_singleton, ha] at he
    exact (by decide : (-1 : ℤˣ) ≠ 1) he |>.elim
  | a :: b :: rest =>
    have ha := hl a (by simp)
    have hb := hl b (by simp)
    have hr : sign rest.prod = 1 := by
      simpa [ha.sign_eq, hb.sign_eq] using he
    simpa only [List.prod_cons, ← mul_assoc] using
      K.mul_mem (hpair a b ha hb)
        (evenList K hpair rest (fun c hc => hl c (by simp [hc])) hr)

private theorem evenFromThree
    (K : Subgroup (Perm α)) (h : ∀ c : Perm α, IsThreeCycle c → c ∈ K)
    (g : Perm α) (hg : sign g = 1) : g ∈ K := by
  have hle : Subgroup.closure {c : Perm α | IsThreeCycle c} ≤ K :=
    (Subgroup.closure_le K).mpr (fun c hc => h c hc)
  obtain ⟨⟨l, hl, hs⟩⟩ := truncSwapFactors g
  subst g
  exact evenList K (fun _ _ ha hb => hle (ha.mul_mem_closure_three_cycles hb)) l hs hg

private theorem finishFamily {H : Subgroup (Perm α)} {R : Finset α}
    {ι : Type} (f : ι → Perm α)
    (hf : ∀ i x, x ∉ R → f i x = x) (hs : ∀ i, f i * f i = 1)
    (hm : ∀ i j, ∃ k, f i * f j = f k)
    (hc : ∀ x ∉ R, ∀ y ∉ R, ∃ i, f i * swap x y ∈ H)
    (g : Perm α) (hfix : ∀ r ∈ R, g r = r) (he : sign g = 1) : g ∈ H := by
  classical
  let A := {x : α // x ∉ R}
  let emb : Perm A →* Perm α := ofSubtype
  have comm (i : ι) (x y : A) : Commute (f i) (swap x.val y.val) := by
    change f i * swap x.val y.val = _
    rw [mul_swap_eq_swap_mul, hf i x x.property, hf i y y.property]
  have hthree (c : Perm A) (ht : c.IsThreeCycle) : emb c ∈ H := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < c.support.card by rw [ht.card_support]; decide)
    let y := c x
    let z := c y
    have hfac : emb c = swap x.val y.val * swap y.val z.val := by
      calc
        emb c = emb (swap x y * swap y z) := congrArg emb (ht.eq_swap_mul_swap_iff_mem_support.mpr hx)
        _ = _ := by rw [map_mul]; exact congrArg₂ (· * ·) (ofSubtype_swap_eq x y) (ofSubtype_swap_eq y z)
    obtain ⟨i, hi⟩ := hc x x.property y y.property
    obtain ⟨j, hj⟩ := hc y y.property z z.property
    obtain ⟨k, hk⟩ := hm i j
    have hmem := H.mul_mem hi hj
    rw [(comm j x y).symm.mul_mul_mul_comm, hk, ← hfac] at hmem
    have hcom : Commute (f k) (emb c) := hfac ▸ (comm k x y).mul_right (comm k y z)
    have hfour := H.pow_mem hmem 4
    have htwo : f k ^ 2 = 1 := by rw [pow_two, hs]
    have hthree : emb c ^ 3 = 1 := by
      rw [← map_pow, ← ht.orderOf, pow_orderOf_eq_one, map_one]
    rwa [hcom.mul_pow, show f k ^ 4 = 1 by rw [show 4 = 2 * 2 by decide, pow_mul, htwo, one_pow],
      one_mul, show emb c ^ 4 = emb c by rw [pow_succ, hthree, one_mul]] at hfour
  have hg : g ∈ emb.range := by
    apply mem_range_ofSubtype_iff.mpr
    intro x hx hr
    exact mem_support.mp hx (hfix x hr)
  obtain ⟨c, rfl⟩ := hg
  apply evenFromThree (H.comap emb) hthree c
  exact (sign_ofSubtype c).symm.trans he

private theorem solve (s : ℕ) (H : Subgroup (Perm α)) (hidx : H.index ≤ s) :
    ∃ R : Finset α, R.card ≤ 2 * Nat.log 2 s ∧
      ∀ g : Perm α, (∀ r ∈ R, g r = r) → sign g = 1 → g ∈ H := by
  classical
  let t := Nat.findGreatest (Family H) (Nat.log 2 H.index)
  have ht : Family H t := Nat.findGreatest_spec (Nat.zero_le _) (emptyFamily H)
  have hmax : ¬ Family H (t + 1) := by
    intro h
    have := Nat.le_findGreatest (rankBound h) h
    change t + 1 ≤ t at this
    omega
  obtain ⟨R, ι, f, hr, hc, hi, hf, hs, hm⟩ := ht
  refine ⟨R, hr.trans (Nat.mul_le_mul_left 2 ?_), finishFamily f hf hs hm ?_⟩
  · exact (Nat.findGreatest_le _).trans (Nat.log_mono_right hidx)
  · intro x hx y hy
    have hn : ¬ ∀ i j, (f i : Perm α ⧸ H) ≠ ↑(swap x y * f j) :=
      fun hd => hmax (extendFamily f hr hc hi hf hs hm x y hx hy hd)
    push Not at hn
    obtain ⟨i, j, hij⟩ := hn
    have hh := QuotientGroup.eq.mp hij
    obtain ⟨k, hk⟩ := hm i j
    refine ⟨k, ?_⟩
    have hcomm : f j * swap x y = swap x y * f j := by
      rw [mul_swap_eq_swap_mul, hf j x hx, hf j y hy]
    rwa [inv_eq_of_mul_eq_one_left (hs i), ← hcomm, ← mul_assoc, hk] at hh

open scoped Pointwise

private def Mid (b : ℕ) (A : Finset α) :=
  2 * b ≤ A.card ∧ A.card + 2 * b ≤ Fintype.card α

private def Trace (b : ℕ) (S : Finset α) (f : Finset α → Bool) :=
  ∀ A D, Mid b A → Mid b D → (∀ x ∈ S, x ∈ A ↔ x ∈ D) → f A = f D

private theorem interpolate {b : ℕ} {A D U : Finset α} (hu : U.card ≤ 2*b) (hd : Mid b D) :
    ∃ Y : Finset α, Y.card = D.card ∧ ∀ x ∈ U, x ∈ Y ↔ x ∈ A := by
  classical
  have hk := Finset.card_le_card (Finset.inter_subset_right (s₁ := A) (s₂ := U))
  have hl : D.card - (A ∩ U).card ≤ Uᶜ.card := by
    rw [Finset.card_compl]
    obtain ⟨_, h⟩ := hd
    omega
  obtain ⟨F,hF,hc⟩ := Finset.exists_subset_card_eq hl
  have hdis : Disjoint (α := Finset _) (A ∩ U) F := Finset.disjoint_left.mpr fun _ h h' =>
    (Finset.mem_compl.mp (hF h')) (Finset.mem_inter.mp h).2
  refine ⟨(A ∩ U) ∪ F, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdis, hc]
    have := hd.1
    omega
  · intro x hx
    have hn : x ∉ F := fun h => (Finset.mem_compl.mp (hF h)) hx
    simp [hx, hn]

private theorem transport {S A D : Finset α} (hc : A.card = D.card)
    (hS : ∀ x ∈ S, x ∈ A ↔ x ∈ D) (hr : S.card + 2 ≤ A.card) :
    ∃ p : Perm α, (∀ x ∈ S, p x = x) ∧ sign p = 1 ∧ A.image p = D := by
  classical
  let E := {x : α // x ∉ S}
  let a := A.subtype (· ∉ S)
  let d := D.subtype (· ∉ S)
  have filterOut (T : Finset α) : T.filter (· ∉ S) = T \ S := by ext; simp
  have hinter : A ∩ S = D ∩ S := by
    ext x
    by_cases hx : x ∈ S
    · simp [hx, hS x hx]
    · simp [hx]
  have ha : a.card = d.card := by
    simp only [a, d, Finset.card_subtype, filterOut]
    have h := Finset.card_sdiff_add_card_inter A S
    rw [hinter] at h
    have := Finset.card_sdiff_add_card_inter D S
    omega
  let e : ↥a ≃ ↥d := Finset.equivOfCardEq ha
  let q : Perm E := e.extendSubtype
  let p : Perm α := ofSubtype q
  have fix : ∀ x ∈ S, p x = x := fun _ hx => ofSubtype_apply_of_not_mem q (not_not.mpr hx)
  have mapMem (x : α) : p x ∈ D ↔ x ∈ A := by
    by_cases hx : x ∈ S
    · rw [fix x hx, hS x hx]
    · let y : E := ⟨x,hx⟩
      change ofSubtype q y.val ∈ D ↔ y.val ∈ A
      rw [ofSubtype_apply_coe]
      rw [← Finset.mem_subtype (p := (· ∉ S)) (a := q y), ← Finset.mem_subtype (p := (· ∉ S)) (a := y)]
      change e.extendSubtype y ∈ d ↔ y ∈ a
      by_cases hy : y ∈ a
      · rw [extendSubtype_apply_of_mem e y hy]
        exact iff_of_true (e ⟨y,hy⟩).property hy
      · rw [extendSubtype_apply_of_not_mem e y hy]
        exact iff_of_false (e.toCompl ⟨y,hy⟩).property hy
  have img : A.image p = D := by
    ext x
    obtain ⟨y,rfl⟩ := p.surjective x
    simpa using (mapMem y).symm
  rcases Int.units_eq_one_or (sign p) with he|he
  · exact ⟨p,fix,he,img⟩
  · have hl : 1 < (A \ S).card := by
      have := Finset.card_le_card_sdiff_add_card (s := A) (t := S)
      omega
    obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp hl
    obtain ⟨hx,hxs⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hy,hys⟩ := Finset.mem_sdiff.mp hy
    have keep : A.image (swap x y) = A := by
      ext z
      obtain ⟨u,rfl⟩ := (swap x y).surjective z
      simp only [Finset.mem_image, (swap x y).injective.eq_iff, exists_eq_right]
      by_cases h : u = x
      · simp [h, hx, hy]
      by_cases h' : u = y
      · simp [h', hx, hy]
      · rw [swap_apply_of_ne_of_ne h h']
    refine ⟨p * swap x y, ?_, by simp [he, sign_swap hne], ?_⟩
    · intro z hz
      have hzx : z ≠ x := fun h => hxs (h ▸ hz)
      have hzy : z ≠ y := fun h => hys (h ▸ hz)
      rw [mul_apply, swap_apply_of_ne_of_ne hzx hzy, fix z hz]
    · change A.image (p ∘ swap x y) = D
      rw [← Finset.image_image, keep, img]

private def Invar (S : Finset α) (f : Finset α → Bool) :=
  ∀ (p : Perm α), (∀ x ∈ S, p x = x) → sign p = 1 → ∀ A, f (A.image p) = f A

private def translate (p : Perm α) (f : Finset α → Bool) (A : Finset α) :=
  f (A.image (p⁻¹ : Perm α))

omit [Fintype α] in
private theorem transMul (p q : Perm α) (f : Finset α → Bool) :
    translate (p*q) f = translate p (translate q f) := by
  funext A
  simp only [translate, mul_inv_rev, coe_mul, Finset.image_image]

omit [Fintype α] in
private theorem transOne (f : Finset α → Bool) : translate 1 f = f := by
  funext A
  simp [translate]

private theorem supportOfPool (s : ℕ) (f : Finset α → Bool) (pool : Finset (Finset α → Bool))
    (hp : ∀ p : Perm α, translate p f ∈ pool) (hc : pool.card ≤ s) :
    ∃ S : Finset α, S.card ≤ 2 * Nat.log 2 s ∧ Invar S f := by
  classical
  let H : Subgroup (Perm α) := {
    carrier := {p | translate p f = f}
    one_mem' := transOne f
    mul_mem' := fun {p q} (hp : translate p f = f) (hq : translate q f = f) => by
      change translate (p*q) f = f
      rw [transMul, hq, hp]
    inv_mem' := fun {p} (hp : translate p f = f) => by
      change translate p⁻¹ f = f
      calc
        _ = translate p⁻¹ (translate p f) := by rw [hp]
        _ = f := by rw [← transMul, inv_mul_cancel, transOne] }
  have hi : H.index ≤ s := by
    let lift (a : Perm α ⧸ H) : ↥pool := ⟨translate a.out f, hp _⟩
    have inj : Function.Injective lift := by
      intro a b h
      have eqv : translate a.out f = translate b.out f := congrArg Subtype.val h
      have hmem : a.out⁻¹ * b.out ∈ H := by
        change translate _ f = f
        rw [transMul, ← eqv, ← transMul, inv_mul_cancel, transOne]
      exact a.out_eq.symm.trans ((QuotientGroup.eq.mpr hmem).trans b.out_eq)
    rw [Subgroup.index_eq_card]
    exact (Nat.card_le_card_of_injective lift inj).trans (by simpa [Nat.card_eq_fintype_card] using hc)
  obtain ⟨S,hs,h⟩ := solve s H hi
  refine ⟨S,hs,fun p hfix he A => ?_⟩
  have hh : translate p⁻¹ f = f := H.inv_mem (h p hfix he)
  simpa [translate] using congrFun hh A

private theorem transfer {b : ℕ} {S T : Finset α} {g f : Finset α → Bool} {A D : Finset α}
    (hb : 2 ≤ b) (hs : S.card ≤ b) (ht : T.card ≤ b) (hinv : Invar S g)
    (hf : Trace b T f) (ha : Mid b A) (hd : Mid b D) (agree : ∀ x ∈ S, x ∈ A ↔ x ∈ D)
    (force : ∀ Y, f Y = f A → g Y = g A) : g A = g D := by
  classical
  have hu := Finset.card_union_le (s := S) (t := T)
  obtain ⟨Y,hc,hy⟩ := interpolate (A := A) (U := S ∪ T) (by omega) hd
  have hym : Mid b Y := by simpa only [Mid, hc] using (show Mid b D from hd)
  obtain ⟨p,hp,he,himg⟩ := transport hc
    (fun x hx => (hy x (Finset.mem_union_left _ hx)).trans (agree x hx)) (by have := hd.1; omega)
  have hval := hf Y A hym ha (fun x hx => hy x (Finset.mem_union_right _ hx))
  rw [← himg, hinv p hp he, force Y hval]

open PEqualNP.CircuitLowerBounds

private def Forces {β : Type} (g : β → Bool) (f : ℕ → β → Bool) (rs : List ℕ) (A : β) :=
  ∃ r ∈ rs, ∀ Y, f r Y = f r A → g Y = g A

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

private def valAt {β : Type} {N : ℕ} (X : β → Fin (num N) → Bool)
    (C : Circuit) (w : ℕ) (A : β) :=
  (C.wires (List.ofFn (X A))).getD w false

private def edge {N : ℕ} (x : Fin (num N) → Bool) (i j : Fin N) :=
  (List.ofFn x).getD (idx i j) false

private theorem inputVal {β : Type} {N : ℕ} (X : β → Fin (num N) → Bool)
    (C : Circuit) (A : β) {i j : Fin N} (h : i ≠ j) :
    valAt X C (idx i j) A = edge (X A) i j := by
  apply fold_old
  rw [List.length_ofFn]
  rcases lt_or_gt_of_ne h with h | h
  · exact idx_bound h
  · rw [idx_comm]; exact idx_bound h

private theorem gate_val {β : Type} {N : ℕ} {X : β → Fin (num N) → Bool} {C : Circuit} (A : β)
    (e : early (num N) C) (p : plainC (num N) C)
    {w : ℕ} (lo : num N ≤ w) (hi : w < num N + C.gates.length) :
    valAt X C w A = dst (opAt (num N) C w) ↔
      ∃ c ∈ reads (num N) C w, valAt X C c A = src (opAt (num N) C w) := by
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
  let ws := (C.gates.take j).foldl step (List.ofFn (X A))
  have len : ws.length = w := by
    simp only [ws, fold_len, List.length_ofFn, List.length_take, min_eq_left hj.le, j]
    omega
  have wires : C.wires (List.ofFn (X A)) =
      (C.gates.drop (j+1)).foldl step (step ws g) := by
    unfold Circuit.wires
    change C.gates.foldl step _ = _
    conv_lhs => rw [← List.take_append_drop j C.gates, List.foldl_append,
      List.drop_eq_getElem_cons hj]
    rfl
  have old (c : ℕ) (hc : c < w) : valAt X C c A = ws.getD c false := by
    unfold valAt
    rw [wires, fold_old _ _ _ (by simp [step, len]; omega)]
    exact List.getD_append _ _ _ _ (len ▸ hc)
  have here : valAt X C w A = g.op.eval (g.inputs.map (fun i => ws.getD i false)) := by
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

private theorem out_bad {β : Type} {N} (X : β → Fin (num N) → Bool) (C : Circuit) (w : ℕ) (h : num N+C.gates.length ≤ w)
    (A : β) : valAt X C w A = false := by
  apply List.getD_eq_default
  change (C.gates.foldl step (List.ofFn (X A))).length ≤ w
  simpa only [fold_len, List.length_ofFn] using h


private theorem gateForce {β : Type} {g : β → Bool} {f : ℕ → β → Bool} {rs : List ℕ}
    {t u : Bool} (hv : ∀ Y, g Y = t ↔ ∃ i ∈ rs, f i Y = u)
    (A D : β) (hd : g A ≠ g D) : Forces g f rs A ∨ Forces g f rs D := by
  have force (Y : β) (hh : g Y = t) : Forces g f rs Y := by
    obtain ⟨i,hi,h⟩ := (hv Y).mp hh
    exact ⟨i,hi,fun Z hz => ((hv Z).mpr ⟨i,hi,hz.trans h⟩).trans hh.symm⟩
  by_cases h : g A = t
  · exact Or.inl (force A h)
  · apply Or.inr (force D ?_)
    cases ha : g A <;> cases hb : g D <;> cases t <;> simp_all

private theorem moveWire {α : Type} [DecidableEq α] {N : ℕ} {C : Circuit}
    {X : Finset α → Fin (num N) → Bool} (e : early (num N) C) (pl : plainC (num N) C)
    {q : Perm (Fin N)} {p : Perm α} {s : ℕ → ℕ} (au : auto C q s)
    (eqv : ∀ A i j, i ≠ j → edge (X (A.image p)) (q i) (q j) = edge (X A) i j)
    (A : Finset α) (w : ℕ) (hw : w < num N + C.gates.length) :
    valAt X C (s w) (A.image p) = valAt X C w A := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases lo : w < num N
    · obtain ⟨i,j,h,rfl⟩ := idx_total lo
      rw [au.1 i j h, inputVal X C _ (q.injective.ne h.ne), inputVal X C _ h.ne]
      exact eqv A i j h.ne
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
private theorem traceWires {b s N : ℕ} {C : Circuit} {X : Finset α → Fin (num N) → Bool}
    (hb : 2 ≤ b) (hlog : 2 * Nat.log 2 s ≤ b) (hsize : C.size ≤ s)
    (e : early (num N) C) (pl : plainC (num N) C)
    (input : ∀ w < num N, ∃ T : Finset α, T.card ≤ b ∧ Trace b T (valAt X C w))
    (move : ∀ p : Perm α, ∀ w, num N ≤ w → w < num N + C.gates.length →
      ∃ j : Fin C.gates.length, translate p (valAt X C w) = valAt X C (num N + j))
    (w : ℕ) (hw : w < num N + C.gates.length) :
    ∃ S : Finset α, S.card ≤ b ∧ Trace b S (valAt X C w) := by
  classical
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases lo : w < num N
    · exact input w lo
    have hl := Nat.le_of_not_gt lo
    let F (j : Fin C.gates.length) := valAt X C (num N + j)
    let pool := Finset.univ.image F
    have hp (p : Perm α) : translate p (valAt X C w) ∈ pool := by
      obtain ⟨j,h⟩ := move p w hl hw
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,h.symm⟩
    have hc : pool.card ≤ s := (Finset.card_image_le).trans (by simpa [Circuit.size] using hsize)
    obtain ⟨S,hs,hinv⟩ := supportOfPool s _ pool hp hc
    refine ⟨S,hs.trans hlog,?_⟩
    intro A D ha hd agree
    by_contra h
    have fromForce {A D : Finset α} (ha : Mid b A) (hd : Mid b D)
        (agree : ∀ x ∈ S, x ∈ A ↔ x ∈ D)
        (force : Forces (valAt X C w) (valAt X C) (reads (num N) C w) A) :
        valAt X C w A = valAt X C w D := by
      obtain ⟨i,hi,hf⟩ := force
      have lt := e w hl hw i hi
      obtain ⟨T,ht,hT⟩ := ih i lt (lt_trans lt hw)
      exact transfer hb (hs.trans hlog) ht hinv hT ha hd agree hf
    rcases gateForce (fun Y => gate_val (X := X) Y e pl hl hw) A D h with hA|hD
    · exact h (fromForce ha hd agree hA)
    · exact h (fromForce hd ha (fun x hx => (agree x hx).symm) hD).symm

private def up {N : ℕ} {B : Finset (Fin N)} (A : Finset ↥B) : Finset (Fin N) :=
  A.map (Function.Embedding.subtype (· ∈ B))

private theorem up_sub {N : ℕ} {B : Finset (Fin N)} (A : Finset ↥B) : up A ⊆ B := by
  intro i hi
  obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hi
  exact x.property

private theorem up_move {N : ℕ} {B : Finset (Fin N)} (A : Finset ↥B) (p : Perm ↥B) :
    up (A.image p) = (up A).image (ofSubtype p) := by
  simp only [up, Finset.map_eq_image, Finset.image_image]
  congr 1
  funext x
  exact (ofSubtype_apply_coe p x).symm

private theorem up_down {N : ℕ} {B A : Finset (Fin N)} (h : A ⊆ B) :
    up (A.subtype (· ∈ B)) = A := by
  rw [up, Finset.subtype_map]
  exact Finset.filter_eq_self.mpr h

private theorem inputTrace {N b : ℕ} {B : Finset (Fin N)} {C : Circuit}
    {X : Finset (Fin N) → Fin (num N) → Bool} (hb : 2 ≤ b)
    (locality : ∀ A ⊆ B, ∀ D ⊆ B, ∀ i j, i ≠ j → A ∩ {i,j} = D ∩ {i,j} →
      edge (X A) i j = edge (X D) i j)
    (w : ℕ) (hw : w < num N) :
    ∃ S : Finset ↥B, S.card ≤ b ∧ Trace b S (valAt (X ∘ up) C w) := by
  classical
  obtain ⟨i,j,hij,rfl⟩ := idx_total hw
  let T : Finset (Fin N) := {i,j}
  refine ⟨T.subtype (· ∈ B),?_,?_⟩
  · rw [Finset.card_subtype]
    have h := Finset.card_filter_le T (fun x => x ∈ B)
    have h' := Finset.card_insert_le i {j}
    simp only [Finset.card_singleton] at h'
    exact h.trans (h'.trans hb)
  · intro A D _ _ agree
    rw [inputVal _ _ _ hij.ne, inputVal _ _ _ hij.ne]
    apply locality _ (up_sub A) _ (up_sub D) i j hij.ne
    ext z
    change z ∈ up A ∩ T ↔ z ∈ up D ∩ T
    by_cases ht : z ∈ T
    · simp only [Finset.mem_inter, ht, and_true]
      by_cases hz : z ∈ B
      · let x : ↥B := ⟨z,hz⟩
        have hm (Y : Finset ↥B) : z ∈ up Y ↔ x ∈ Y :=
          Finset.mem_map' (Function.Embedding.subtype (· ∈ B)) (s := Y) (a := x)
        exact (hm A).trans ((agree x (Finset.mem_subtype.mpr ht)).trans (hm D).symm)
      · exact iff_of_false (fun h => hz (up_sub A h)) (fun h => hz (up_sub D h))
    · simp [ht]
private theorem finish {N s : ℕ} {C : Circuit} {B : Finset (Fin N)}
    {X : Finset (Fin N) → Fin (num N) → Bool} (e : early (num N) C) (pl : plainC (num N) C)
    (sy : ∀ p : Perm (Fin N), (∀ v ∉ B, p v = v) → ∃ σ, auto C p σ)
    (hsize : C.size ≤ s)
    (eqv : ∀ p : Perm (Fin N), (∀ v ∉ B, p v = v) → ∀ A ⊆ B, ∀ i j, i ≠ j →
      edge (X (A.image p)) (p i) (p j) = edge (X A) i j)
    (loc : ∀ A ⊆ B, ∀ D ⊆ B, ∀ i j, i ≠ j → A ∩ {i,j} = D ∩ {i,j} →
      edge (X A) i j = edge (X D) i j)
    {A D : Finset (Fin N)} (haB : A ⊆ B) (hdB : D ⊆ B)
    (ha : 2 * max 2 (2 * Nat.log 2 s) ≤ A.card)
    (ha' : A.card + 2 * max 2 (2 * Nat.log 2 s) ≤ B.card)
    (hd : 2 * max 2 (2 * Nat.log 2 s) ≤ D.card)
    (hd' : D.card + 2 * max 2 (2 * Nat.log 2 s) ≤ B.card) :
    C.eval (List.ofFn (X A)) = C.eval (List.ofFn (X D)) := by
  classical
  let b := max 2 (2 * Nat.log 2 s)
  have hb : 2 ≤ b := le_max_left _ _
  let V := X ∘ (up (B := B))
  let a := A.subtype (· ∈ B)
  let d := D.subtype (· ∈ B)
  have ua : up a = A := up_down haB
  have ud : up d = D := up_down hdB
  have cardUp (Y : Finset ↥B) : (up Y).card = Y.card := Finset.card_map _
  have am : Mid b a := by simpa [Mid, ← cardUp a, ua, b] using And.intro ha ha'
  have dm : Mid b d := by simpa [Mid, ← cardUp d, ud, b] using And.intro hd hd'
  change valAt X C C.output A = valAt X C C.output D
  rw [← ua, ← ud]
  change valAt V C C.output a = valAt V C C.output d
  by_cases hw : C.output < num N + C.gates.length
  · have moves (p : Perm ↥B) : ∃ σ, auto C (ofSubtype p) σ ∧
        ∀ Y w, w < num N + C.gates.length → valAt V C (σ w) (Y.image p) = valAt V C w Y := by
      have hfix (v : Fin N) (hv : v ∉ B) : ofSubtype p v = v := ofSubtype_apply_of_not_mem p hv
      obtain ⟨σ,hσ⟩ := sy (ofSubtype p) hfix
      refine ⟨σ,hσ,moveWire e pl hσ ?_⟩
      intro Y i j hij
      change edge (X (up (Y.image p))) _ _ = edge (X (up Y)) _ _
      rw [up_move]
      exact eqv _ hfix _ (up_sub Y) i j hij
    have moveGate (p : Perm ↥B) (w : ℕ) (hl : num N ≤ w) (hu : w < num N + C.gates.length) :
        ∃ j : Fin C.gates.length, translate p (valAt V C w) = valAt V C (num N + j) := by
      obtain ⟨σ,hσ,hv⟩ := moves p
      obtain ⟨h₁,h₂,_⟩ := hσ.2.1 w hl hu
      let j : Fin C.gates.length := ⟨σ w - num N, by omega⟩
      refine ⟨j,?_⟩
      have hj : num N + j.val = σ w := by dsimp [j]; omega
      rw [hj]
      funext Y
      have hm := hv (Y.image (p⁻¹ : Perm ↥B)) w hu
      have same : (Y.image (p⁻¹ : Perm ↥B)).image p = Y := by
        rw [Finset.image_image, ← coe_mul, mul_inv_cancel, coe_one, Finset.image_id]
      rw [same] at hm
      exact hm.symm
    obtain ⟨T,ht,hT⟩ := traceWires hb (le_max_right _ _) hsize e pl
      (inputTrace hb loc) moveGate C.output hw
    have inv : Invar ∅ (valAt V C C.output) := by
      intro p _ _ Y
      obtain ⟨σ,hσ,hv⟩ := moves p
      simpa only [hσ.2.2] using hv Y C.output hw
    exact transfer hb (by simp) ht inv hT am dm (by simp) (fun _ h => h)
  · rw [out_bad V C _ (by omega), out_bad V C _ (by omega)]

private theorem lower {N} (B : Finset (Fin N)) (k k' : ℕ) (C : Circuit)
    (he : early (num N) C) (hp : plainC (num N) C)
    (hs : ∀ π : Perm (Fin N), (∀ v ∉ B, π v = v) → symmetry C π)
    (hc : ∀ y : Fin (num N) → Bool, C.eval (List.ofFn y) = true ↔
      ∃ K : Finset (Fin N), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, i < j → edgeVal y i j = true)
    (hlo : k-(N-B.card) ≤ k') (hle : k' ≤ k) (hhi : k' ≤ B.card)
    (hmu : 4 ≤ min (k'-1) (B.card-k')) :
    2 ^ (min (k'-1) (B.card-k') / 4 + 1) ≤ C.size := by
  classical
  by_contra! hsmall
  let q := min (k'-1) (B.card-k') / 4
  let s := 2^(q+1)-1
  have hsize : C.size ≤ s := by dsimp [s,q]; omega
  have hl : Nat.log 2 s < q+1 := by
    have hq : 0 < 2^q := by positivity
    apply Nat.log_lt_of_lt_pow
    · dsimp [s]; rw [pow_succ]; omega
    · dsimp [s]; rw [pow_succ]; omega
  have middle : 2*max 2 (2*Nat.log 2 s) ≤ min (k'-1) (B.card-k') := by dsimp [q] at hl; omega
  obtain ⟨F,hF,hFc⟩ := Finset.exists_subset_card_eq (show k-k' ≤ Bᶜ.card by
    rw [Finset.card_compl, Fintype.card_fin]; omega)
  obtain ⟨A,hA,hAc⟩ := Finset.exists_subset_card_eq (show k'-1 ≤ B.card by omega)
  obtain ⟨D,hD,hDc⟩ := Finset.exists_subset_card_eq hhi
  let X (Y : Finset (Fin N)) := bits (↑(F ∪ Y) : Set (Fin N))
  have equal : C.eval (List.ofFn (X A)) = C.eval (List.ofFn (X D)) := by
    apply finish (s := s) he hp _ hsize _ _ hA hD <;> try omega
    · intro π hπ
      obtain ⟨σ,hi,hg,_,ho⟩ := hs π hπ
      exact ⟨σ,hi,hg,ho⟩
    · intro π hπ Y _ i j hij
      exact clique_move hF π hπ Y i j hij
    · intro Y _ Z _ i j hij hagree
      exact clique_local F Y Z i j hij hagree
  have detects (Y : Finset (Fin N)) (hY : Y ⊆ B) :
      C.eval (List.ofFn (X Y)) = true ↔ k ≤ F.card + Y.card := by
    have hd : Disjoint (α := Finset _) F Y := Finset.disjoint_left.mpr
      fun _ hf hy => (Finset.mem_compl.mp (hF hf)) (hY hy)
    rw [hc, ← Finset.card_union_of_disjoint hd]
    exact clique_test (F ∪ Y) (by omega)
  have accepted := (detects D hD).mpr (by omega)
  have rejected := (detects A hA).mp (equal.trans accepted)
  omega


end PEqualNP.Outside.L_meta_171414

theorem PEqualNP.Outside.L_meta_171414 : ∀ (N : ℕ) (B : Finset (Fin N)),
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
  (∀ (k k' : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), Earlier C → Plain C →
    (∀ π : Equiv.Perm (Fin N), (∀ v : Fin N, v ∉ B → π v = v) → Sym C π) →
    (∀ y : Fin n → Bool, C.eval (List.ofFn y) = true ↔
      ∃ K : Finset (Fin N), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, i < j → edge y i j = true) →
    k - (N - B.card) ≤ k' → k' ≤ k → k' ≤ B.card → 4 ≤ min (k' - 1) (B.card - k') →
    2 ^ (min (k' - 1) (B.card - k') / 4 + 1) ≤ C.size) ∧
  (∀ (S : ℕ) (f : (Fin n → Bool) → Bool) (C : PEqualNP.CircuitLowerBounds.Circuit),
    (∀ π : Equiv.Perm (Fin N), ∀ y z : Fin n → Bool,
      (∀ i j : Fin N, i ≠ j → edge z (π i) (π j) = edge y i j) → f z = f y) →
    (∀ g ∈ C.gates, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and, PEqualNP.CircuitLowerBounds.GateOp.or, PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp)) →
    C.size ≤ S → (∀ y : Fin n → Bool, C.eval (List.ofFn y) = f y) →
    ∃ D : PEqualNP.CircuitLowerBounds.Circuit, Earlier D ∧ Plain D ∧
      (∀ π : Equiv.Perm (Fin N), (∀ v : Fin N, v ∉ B → π v = v) → Sym D π) ∧
      D.size ≤ B.card.factorial * S + 1 ∧ ∀ y : Fin n → Bool, D.eval (List.ofFn y) = f y) := by
  intro N B
  exact ⟨PEqualNP.Outside.L_meta_171414.lower B, PEqualNP.Outside.L_meta_171414.upper B⟩
