import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147747

namespace Cyc

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

abbrev BGate := Bool × ℕ × ℕ
abbrev BDag := List BGate

def evalOp (op : Bool) (a b : Bool) : Bool :=
  if op then a && b else a || b

def bstep (w : List Bool) (g : BGate) : List Bool :=
  w ++ [evalOp g.1 (w.getD g.2.1 false) (w.getD g.2.2 false)]

def evalBDag (D : BDag) (x : List Bool) : List Bool :=
  D.foldl bstep x

lemma bstep_length (w : List Bool) (g : BGate) : (bstep w g).length = w.length + 1 := by
  simp [bstep]

lemma evalBDag_length (D : BDag) (x : List Bool) :
    (evalBDag D x).length = x.length + D.length := by
  induction D generalizing x with
  | nil => simp [evalBDag]
  | cons g gs ih =>
    simp only [evalBDag, List.foldl_cons] at ih ⊢
    rw [ih, bstep_length, List.length_cons]
    omega

lemma evalBDag_getD_lt (D : BDag) (x : List Bool) (i : ℕ) (hi : i < x.length) :
    (evalBDag D x).getD i false = x.getD i false := by
  induction D generalizing x with
  | nil => rfl
  | cons g gs ih =>
    simp only [evalBDag, List.foldl_cons] at ih ⊢
    rw [ih (bstep x g) (by rw [bstep_length]; omega)]
    simp only [bstep, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma evalBDag_append (D1 D2 : BDag) (x : List Bool) :
    evalBDag (D1 ++ D2) x = evalBDag D2 (evalBDag D1 x) := by
  simp [evalBDag, List.foldl_append]

lemma evalBDag_gate (D : BDag) (x : List Bool) (j : ℕ) (hj : j < D.length) :
    (evalBDag D x).getD (x.length + j) false =
      evalOp (D[j]).1 ((evalBDag D x).getD (D[j]).2.1 false)
        ((evalBDag D x).getD (D[j]).2.2 false) → True := fun _ => trivial

def WellFormed (m : ℕ) (D : BDag) : Prop :=
  ∀ j (hj : j < D.length), (D[j]).2.1 < m + j ∧ (D[j]).2.2 < m + j ∧ (D[j]).2.1 ≠ (D[j]).2.2

lemma evalBDag_at_gate {m : ℕ} {D : BDag} (hWF : WellFormed m D) (x : List Bool)
    (hx : x.length = m) (j : ℕ) (hj : j < D.length) :
    (evalBDag D x).getD (m + j) false =
      evalOp (D[j]).1 ((evalBDag D x).getD (D[j]).2.1 false)
        ((evalBDag D x).getD (D[j]).2.2 false) := by
  have hsplit : D = D.take j ++ [D[j]] ++ D.drop (j + 1) := by
    have h2 : D.drop j = D[j] :: D.drop (j + 1) := List.drop_eq_getElem_cons hj
    calc D = D.take j ++ D.drop j := (List.take_append_drop j D).symm
      _ = D.take j ++ (D[j] :: D.drop (j + 1)) := by rw [h2]
      _ = D.take j ++ [D[j]] ++ D.drop (j + 1) := by simp
  have hlen : (evalBDag (D.take j) x).length = m + j := by
    rw [evalBDag_length, hx, List.length_take, Nat.min_eq_left (Nat.le_of_lt hj)]
  have hpref : ∀ i < m + j, (evalBDag D x).getD i false = (evalBDag (D.take j) x).getD i false := by
    intro i hi
    conv_lhs => rw [hsplit]
    rw [evalBDag_append, evalBDag_append,
        evalBDag_getD_lt _ _ i (by rw [evalBDag_length, hlen]; simp; omega),
        evalBDag_getD_lt _ _ i (by rw [hlen]; exact hi)]
  obtain ⟨ha, hb, _⟩ := hWF j hj
  rw [hpref _ ha, hpref _ hb]
  conv_lhs => rw [hsplit]
  rw [evalBDag_append, evalBDag_append,
      evalBDag_getD_lt _ _ (m + j) (by rw [evalBDag_length, hlen]; simp)]
  simp only [evalBDag, List.foldl_cons, List.foldl_nil, bstep]
  rw [← hlen]
  simp only [evalBDag, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl,
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

lemma evalBDag_mono (D : BDag) (x y : List Bool) (hlen : x.length = y.length)
    (hle : ∀ i, x.getD i false = true → y.getD i false = true) :
    ∀ i, (evalBDag D x).getD i false = true → (evalBDag D y).getD i false = true := by
  induction D generalizing x y with
  | nil => exact hle
  | cons g gs ih =>
    simp only [evalBDag, List.foldl_cons] at ih ⊢
    apply ih (bstep x g) (bstep y g) (by simp [bstep, hlen])
    intro i hi
    by_cases hlt : i < x.length
    · rw [bstep, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt] at hi
      rw [bstep, List.getD_eq_getElem?_getD, List.getElem?_append_left (hlen ▸ hlt)]
      exact hle i (by simpa [List.getD_eq_getElem?_getD] using hi)
    · by_cases heq : i = x.length
      · subst heq
        simp only [bstep, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl,
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some] at hi
        rw [bstep, hlen, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl,
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        cases h1 : g.1 <;> simp only [evalOp, h1, Bool.false_eq_true, ite_true, ite_false] at hi ⊢
        · rw [Bool.or_eq_true] at hi ⊢
          exact hi.imp (hle _) (hle _)
        · rw [Bool.and_eq_true] at hi ⊢
          exact ⟨hle _ hi.1, hle _ hi.2⟩
      · have hge : (bstep x g).length ≤ i := by simp [bstep]; omega
        rw [List.getD_eq_default _ _ hge] at hi
        exact Bool.noConfusion hi

inductive WireRef
  | cFalse
  | cTrue
  | wire (idx : ℕ)
  deriving DecidableEq

def evalRef (w : List Bool) : WireRef → Bool
  | .cFalse => false
  | .cTrue => true
  | .wire i => w.getD i false

def refOk (lim : ℕ) : WireRef → Prop
  | .cFalse => True
  | .cTrue => True
  | .wire i => i < lim

def foldBin (m : ℕ) (D : BDag) (op : Bool) (r1 r2 : WireRef) : BDag × WireRef :=
  if op then
    match r1, r2 with
    | .cFalse, _ => (D, .cFalse)
    | _, .cFalse => (D, .cFalse)
    | .cTrue, r => (D, r)
    | r, .cTrue => (D, r)
    | .wire a, .wire b =>
      if a = b then (D, .wire a) else (D ++ [(true, a, b)], .wire (m + D.length))
  else
    match r1, r2 with
    | .cTrue, _ => (D, .cTrue)
    | _, .cTrue => (D, .cTrue)
    | .cFalse, r => (D, r)
    | r, .cFalse => (D, r)
    | .wire a, .wire b =>
      if a = b then (D, .wire a) else (D ++ [(false, a, b)], .wire (m + D.length))

lemma foldBin_spec (m : ℕ) (D : BDag) (hWF : WellFormed m D) (op : Bool) (r1 r2 : WireRef)
    (hr1 : refOk (m + D.length) r1) (hr2 : refOk (m + D.length) r2) :
    let res := foldBin m D op r1 r2
    WellFormed m res.1 ∧
    (D.length ≤ res.1.length ∧ res.1.length ≤ D.length + 1) ∧
    refOk (m + res.1.length) res.2 ∧
    (∀ (x : List Bool), x.length = m →
      (∀ i < m + D.length, (evalBDag res.1 x).getD i false = (evalBDag D x).getD i false) ∧
      evalRef (evalBDag res.1 x) res.2 =
        evalOp op (evalRef (evalBDag D x) r1) (evalRef (evalBDag D x) r2)) := by
  dsimp only
  unfold foldBin
  cases op
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases r1 <;> cases r2 <;> dsimp only
    · exact ⟨hWF, ⟨le_rfl, by omega⟩, trivial, fun x _ => ⟨fun _ _ => rfl, rfl⟩⟩
    · exact ⟨hWF, ⟨le_rfl, by omega⟩, trivial, fun x _ => ⟨fun _ _ => rfl, rfl⟩⟩
    · exact ⟨hWF, ⟨le_rfl, by omega⟩, hr2, fun x _ => ⟨fun _ _ => rfl, by simp [evalRef, evalOp]⟩⟩
    · exact ⟨hWF, ⟨le_rfl, by omega⟩, trivial, fun x _ => ⟨fun _ _ => rfl, rfl⟩⟩
    · exact ⟨hWF, ⟨le_rfl, by omega⟩, trivial, fun x _ => ⟨fun _ _ => rfl, rfl⟩⟩
    · exact ⟨hWF, ⟨le_rfl, by omega⟩, trivial, fun x _ => ⟨fun _ _ => rfl, by simp [evalRef, evalOp]⟩⟩
    · exact ⟨hWF, ⟨le_rfl, by omega⟩, hr1, fun x _ => ⟨fun _ _ => rfl, by simp [evalRef, evalOp]⟩⟩
    · exact ⟨hWF, ⟨le_rfl, by omega⟩, trivial, fun x _ => ⟨fun _ _ => rfl, by simp [evalRef, evalOp]⟩⟩
    · rename_i a b
      split_ifs with hab
      · subst hab; dsimp only
        exact ⟨hWF, ⟨le_rfl, by omega⟩, hr1, fun x _ => ⟨fun _ _ => rfl, by simp [evalRef, evalOp]⟩⟩
      · refine ⟨?_, ⟨by simp, by simp⟩, by simp [refOk], fun x hx => ?_⟩
        · intro j hj
          simp only [List.length_append, List.length_singleton] at hj
          by_cases hlt : j < D.length
          · simpa [List.getElem_append_left hlt] using hWF j hlt
          · have heq : j = D.length := by omega
            subst heq
            simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
            exact ⟨hr1, hr2, hab⟩
        · have hlen : (evalBDag D x).length = m + D.length := by rw [evalBDag_length, hx]
          refine ⟨fun i hi => ?_, ?_⟩
          · rw [evalBDag_append, evalBDag_getD_lt _ _ i (by rw [hlen]; exact hi)]
          · rw [evalBDag_append]
            simp only [evalRef, evalBDag, List.foldl_cons, List.foldl_nil, bstep]
            rw [← hlen]
            simp only [evalBDag, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl,
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  · simp only [↓reduceIte]
    cases r1 <;> cases r2 <;> dsimp only
    · exact ⟨hWF, ⟨le_rfl, by omega⟩, trivial, fun x _ => ⟨fun _ _ => rfl, rfl⟩⟩
    · exact ⟨hWF, ⟨le_rfl, by omega⟩, trivial, fun x _ => ⟨fun _ _ => rfl, rfl⟩⟩
    · exact ⟨hWF, ⟨le_rfl, by omega⟩, trivial, fun x _ => ⟨fun _ _ => rfl, by simp [evalRef, evalOp]⟩⟩
    · exact ⟨hWF, ⟨le_rfl, by omega⟩, trivial, fun x _ => ⟨fun _ _ => rfl, rfl⟩⟩
    · exact ⟨hWF, ⟨le_rfl, by omega⟩, trivial, fun x _ => ⟨fun _ _ => rfl, rfl⟩⟩
    · exact ⟨hWF, ⟨le_rfl, by omega⟩, hr2, fun x _ => ⟨fun _ _ => rfl, by simp [evalRef, evalOp]⟩⟩
    · exact ⟨hWF, ⟨le_rfl, by omega⟩, trivial, fun x _ => ⟨fun _ _ => rfl, by simp [evalRef, evalOp]⟩⟩
    · exact ⟨hWF, ⟨le_rfl, by omega⟩, hr1, fun x _ => ⟨fun _ _ => rfl, by simp [evalRef, evalOp]⟩⟩
    · rename_i a b
      split_ifs with hab
      · subst hab; dsimp only
        exact ⟨hWF, ⟨le_rfl, by omega⟩, hr1, fun x _ => ⟨fun _ _ => rfl, by simp [evalRef, evalOp]⟩⟩
      · refine ⟨?_, ⟨by simp, by simp⟩, by simp [refOk], fun x hx => ?_⟩
        · intro j hj
          simp only [List.length_append, List.length_singleton] at hj
          by_cases hlt : j < D.length
          · simpa [List.getElem_append_left hlt] using hWF j hlt
          · have heq : j = D.length := by omega
            subst heq
            simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
            exact ⟨hr1, hr2, hab⟩
        · have hlen : (evalBDag D x).length = m + D.length := by rw [evalBDag_length, hx]
          refine ⟨fun i hi => ?_, ?_⟩
          · rw [evalBDag_append, evalBDag_getD_lt _ _ i (by rw [hlen]; exact hi)]
          · rw [evalBDag_append]
            simp only [evalRef, evalBDag, List.foldl_cons, List.foldl_nil, bstep]
            rw [← hlen]
            simp only [evalBDag, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl,
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

lemma foldBin_ne_cTrue (m : ℕ) (D : BDag) (op : Bool) (r1 r2 : WireRef)
    (hr1 : r1 ≠ .cTrue) (hr2 : r2 ≠ .cTrue) : (foldBin m D op r1 r2).2 ≠ .cTrue := by
  unfold foldBin
  cases op
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases r1 with
    | cTrue => exact (hr1 rfl).elim
    | cFalse => cases r2 with | cTrue => exact (hr2 rfl).elim | _ => simp
    | wire a =>
      cases r2 with
      | cTrue => exact (hr2 rfl).elim
      | cFalse => simp
      | wire b => dsimp only; split_ifs <;> simp
  · simp only [↓reduceIte]
    cases r1 with
    | cTrue => exact (hr1 rfl).elim
    | cFalse => cases r2 <;> simp
    | wire a =>
      cases r2 with
      | cTrue => exact (hr2 rfl).elim
      | cFalse => simp
      | wire b => dsimp only; split_ifs <;> simp

lemma foldBin_eq_cFalse_iff (m : ℕ) (D : BDag) (op : Bool) (r1 r2 : WireRef)
    (hr1 : r1 ≠ .cTrue) (hr2 : r2 ≠ .cTrue) :
    (foldBin m D op r1 r2).2 = .cFalse ↔
      (op = true ∧ (r1 = .cFalse ∨ r2 = .cFalse)) ∨
      (op = false ∧ r1 = .cFalse ∧ r2 = .cFalse) := by
  unfold foldBin
  cases op
  · simp only [Bool.false_eq_true, ↓reduceIte, false_and, true_and, false_or]
    cases r1 with
    | cTrue => exact (hr1 rfl).elim
    | cFalse => cases r2 <;> simp
    | wire a =>
      cases r2 with
      | cTrue => exact (hr2 rfl).elim
      | cFalse => simp
      | wire b => dsimp only; split_ifs <;> simp
  · simp only [↓reduceIte, true_and, Bool.true_eq_false, false_and, or_false]
    cases r1 with
    | cTrue => exact (hr1 rfl).elim
    | cFalse => cases r2 <;> simp
    | wire a =>
      cases r2 with
      | cTrue => exact (hr2 rfl).elim
      | cFalse => simp
      | wire b => dsimp only; split_ifs <;> simp

lemma foldBin_len_of_cFalse (m : ℕ) (D : BDag) (op : Bool) (r1 r2 : WireRef)
    (h : r1 = .cFalse ∨ r2 = .cFalse) : (foldBin m D op r1 r2).1.length = D.length := by
  unfold foldBin
  cases op <;> rcases h with rfl | rfl
  · simp only [Bool.false_eq_true, ↓reduceIte]; cases r2 <;> rfl
  · simp only [Bool.false_eq_true, ↓reduceIte]; cases r1 <;> rfl
  · simp only [↓reduceIte]
  · simp only [↓reduceIte]; cases r1 <;> rfl

lemma refOk_mono {a b : ℕ} (h : a ≤ b) {r : WireRef} (hr : refOk a r) : refOk b r := by
  cases r with
  | cFalse => trivial
  | cTrue => trivial
  | wire i => exact Nat.lt_of_lt_of_le hr h

lemma evalRef_congr {w1 w2 : List Bool} {lim : ℕ} (r : WireRef) (hr : refOk lim r)
    (heq : ∀ i < lim, w1.getD i false = w2.getD i false) :
    evalRef w1 r = evalRef w2 r := by
  cases r with
  | cFalse => rfl
  | cTrue => rfl
  | wire i => exact heq i hr

lemma compile_monotone2 (m : ℕ) (C : Circuit) (hmono : Monotone2 C) :
    ∃ (D : BDag) (r : WireRef),
      WellFormed m D ∧ D.length ≤ C.gates.length ∧ refOk (m + D.length) r ∧
      ∀ x : List Bool, x.length = m → evalRef (evalBDag D x) r = C.eval x := by
  suffices h : ∀ (gs : List Gate), (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) →
      ∃ (D : BDag) (env : List WireRef),
        WellFormed m D ∧ D.length ≤ gs.length ∧ env.length = m + gs.length ∧
        (∀ r ∈ env, refOk (m + D.length) r) ∧
        ∀ x : List Bool, x.length = m → ∀ i,
          evalRef (evalBDag D x) (env.getD i .cFalse) =
            (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)]) x).getD i false by
    obtain ⟨D, env, hWF, hlen, _, hok, hev⟩ := h C.gates hmono
    refine ⟨D, env.getD C.output .cFalse, hWF, hlen, ?_, fun x hx => hev x hx C.output⟩
    by_cases ho : C.output < env.length
    · rw [List.getD_eq_getElem _ _ ho]; exact hok _ (List.getElem_mem ho)
    · rw [List.getD_eq_default _ _ (by omega)]; trivial
  intro gs hgs
  induction gs using List.reverseRecOn with
  | nil =>
    refine ⟨[], List.ofFn (fun i : Fin m => WireRef.wire i.val), fun j hj => by simp at hj,
      le_rfl, by simp, ?_, ?_⟩
    · intro r hr
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
      simp [refOk]
    · intro x hx i
      by_cases hi : i < m
      · rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_ofFn]; rfl
      · simp only [List.foldl_nil]
        rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by rw [hx]; omega)]; rfl
  | append_singleton gs g ih =>
    obtain ⟨D, env, hWF, hlen, helen, hok, hev⟩ :=
      ih (fun g' hg' => hgs g' (List.mem_append_left _ hg'))
    obtain ⟨hgop, hgin⟩ := hgs g (List.mem_append_right _ (List.mem_singleton_self _))
    have hgetOk : ∀ k, refOk (m + D.length) (env.getD k .cFalse) := by
      intro k
      by_cases hk : k < env.length
      · rw [List.getD_eq_getElem _ _ hk]; exact hok _ (List.getElem_mem hk)
      · rw [List.getD_eq_default _ _ (by omega)]; trivial
    have hfoldlen : ∀ x : List Bool, x.length = m →
        (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)]) x).length = m + gs.length := by
      intro x hx
      have : ∀ (ls : List Gate) (w : List Bool),
          (ls.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)]) w).length = w.length + ls.length := by
        intro ls
        induction ls with
        | nil => intro w; simp
        | cons a as iha =>
          intro w; rw [List.foldl_cons, iha]; simp; omega
      rw [this, hx]
    have hstepRef : ∀ (op : Bool) (r1 r2 : WireRef),
        refOk (m + D.length) r1 → refOk (m + D.length) r2 →
        (∀ x : List Bool, x.length = m →
          g.op.eval (g.inputs.map fun k =>
            (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)]) x).getD k false) =
          evalOp op (evalRef (evalBDag D x) r1) (evalRef (evalBDag D x) r2)) →
        ∃ (D' : BDag) (env' : List WireRef),
          WellFormed m D' ∧ D'.length ≤ (gs ++ [g]).length ∧ env'.length = m + (gs ++ [g]).length ∧
          (∀ r ∈ env', refOk (m + D'.length) r) ∧
          ∀ x : List Bool, x.length = m → ∀ i,
            evalRef (evalBDag D' x) (env'.getD i .cFalse) =
              ((gs ++ [g]).foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)]) x).getD i false := by
      intro op r1 r2 hr1 hr2 hgeval
      obtain ⟨hWF', ⟨hDle, hDle1⟩, hrOk', hspec⟩ := foldBin_spec m D hWF op r1 r2 hr1 hr2
      set res := foldBin m D op r1 r2
      refine ⟨res.1, env ++ [res.2], hWF', by simp; omega, by simp [helen]; omega, ?_, ?_⟩
      · intro r hr
        rcases List.mem_append.mp hr with hr | hr
        · exact refOk_mono (by omega) (hok r hr)
        · rw [List.mem_singleton.mp hr]; exact hrOk'
      · intro x hx i
        obtain ⟨hpref, hval⟩ := hspec x hx
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        set W := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)]) x
        have hWlen : W.length = m + gs.length := hfoldlen x hx
        by_cases hi : i < m + gs.length
        · rw [List.getD_append _ _ _ _ (by rw [helen]; exact hi),
              List.getD_append _ _ _ _ (by rw [hWlen]; exact hi)]
          rw [evalRef_congr _ (hgetOk i) hpref, hev x hx i]
        · by_cases heq : i = m + gs.length
          · subst heq
            rw [List.getD_append_right _ _ _ _ (by rw [helen]), helen, Nat.sub_self,
                List.getD_cons_zero,
                List.getD_append_right _ _ _ _ (by rw [hWlen]), hWlen, Nat.sub_self,
                List.getD_cons_zero]
            rw [hval, hgeval x hx]
          · rw [List.getD_eq_default _ _ (by simp [helen]; omega),
                List.getD_eq_default _ _ (by simp [hWlen]; omega)]
            rfl
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hgop
    rcases hgop with hop | hop
    · cases hli : g.inputs with
      | nil =>
        exact hstepRef true .cTrue .cTrue trivial trivial (fun x hx => by simp [hop, hli, GateOp.eval, evalOp, evalRef])
      | cons a rest =>
        cases rest with
        | nil =>
          exact hstepRef true (env.getD a .cFalse) .cTrue (hgetOk a) trivial
            (fun x hx => by
              rw [hop, hli, GateOp.eval]
              simp only [List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq,
                Bool.and_true, evalOp, evalRef, ite_true]
              exact (hev x hx a).symm)
        | cons b rest2 =>
          cases rest2 with
          | nil =>
            exact hstepRef true (env.getD a .cFalse) (env.getD b .cFalse) (hgetOk a) (hgetOk b)
              (fun x hx => by
                rw [hop, hli, GateOp.eval]
                simp only [List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq,
                  Bool.and_true, evalOp, ite_true]
                rw [hev x hx a, hev x hx b])
          | cons _ _ => simp [hli] at hgin
    · cases hli : g.inputs with
      | nil =>
        exact hstepRef false .cFalse .cFalse trivial trivial (fun x hx => by simp [hop, hli, GateOp.eval, evalOp, evalRef])
      | cons a rest =>
        cases rest with
        | nil =>
          exact hstepRef false (env.getD a .cFalse) .cFalse (hgetOk a) trivial
            (fun x hx => by
              rw [hop, hli, GateOp.eval]
              simp only [List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq,
                Bool.or_false, evalOp, evalRef, Bool.false_eq_true, ite_false]
              exact (hev x hx a).symm)
        | cons b rest2 =>
          cases rest2 with
          | nil =>
            exact hstepRef false (env.getD a .cFalse) (env.getD b .cFalse) (hgetOk a) (hgetOk b)
              (fun x hx => by
                rw [hop, hli, GateOp.eval]
                simp only [List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq,
                  Bool.or_false, evalOp, Bool.false_eq_true, ite_false]
                rw [hev x hx a, hev x hx b])
          | cons _ _ => simp [hli] at hgin

def fanout (D : BDag) (w : ℕ) : ℕ :=
  ((Finset.range D.length).filter fun j =>
    if hj : j < D.length then (D[j]).2.1 = w ∨ (D[j]).2.2 = w else false).card

lemma sum_card_filter_comm {α β : Type*} (s : Finset α) (t : Finset β)
    (P : α → β → Prop) [∀ a b, Decidable (P a b)] :
    ∑ a ∈ s, (t.filter fun b => P a b).card = ∑ b ∈ t, (s.filter fun a => P a b).card := by
  simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_comm

lemma sum_fanout (m : ℕ) (D : BDag) (hWF : WellFormed m D) :
    ∑ w ∈ Finset.range (m + D.length), fanout D w = 2 * D.length := by
  unfold fanout
  rw [sum_card_filter_comm]
  have hterm : ∀ j ∈ Finset.range D.length,
      ((Finset.range (m + D.length)).filter fun w =>
        if hj : j < D.length then (D[j]).2.1 = w ∨ (D[j]).2.2 = w else false).card = 2 := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    obtain ⟨ha, hb, hab⟩ := hWF j hj'
    have heq : (Finset.range (m + D.length)).filter (fun w =>
        if hj : j < D.length then (D[j]).2.1 = w ∨ (D[j]).2.2 = w else false) =
        {(D[j]).2.1, (D[j]).2.2} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_range, hj', ↓reduceDIte, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨_, rfl | rfl⟩ <;> simp
      · rintro (rfl | rfl)
        · exact ⟨by omega, Or.inl rfl⟩
        · exact ⟨by omega, Or.inr rfl⟩
    rw [heq, Finset.card_pair hab]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]

def shiftW (cut w : ℕ) : ℕ := if cut < w then w - 1 else w

def eraseGate (m : ℕ) (D : BDag) (idx : ℕ) : BDag :=
  D.take idx ++ (D.drop (idx + 1)).map fun g => (g.1, shiftW (m + idx) g.2.1, shiftW (m + idx) g.2.2)

lemma eraseGate_spec (m : ℕ) (D : BDag) (hWF : WellFormed m D) (idx : ℕ) (hidx : idx < D.length)
    (hdead : fanout D (m + idx) = 0) :
    let D' := eraseGate m D idx
    WellFormed m D' ∧ D'.length = D.length - 1 ∧
    ∀ (x : List Bool), x.length = m → ∀ w < m + D.length, w ≠ m + idx →
      (evalBDag D' x).getD (shiftW (m + idx) w) false = (evalBDag D x).getD w false := by
  have hnoRead : ∀ j (hj : j < D.length), (D[j]).2.1 ≠ m + idx ∧ (D[j]).2.2 ≠ m + idx := by
    intro j hj
    have h0 : j ∉ (Finset.range D.length).filter (fun j =>
        if hj : j < D.length then (D[j]).2.1 = m + idx ∨ (D[j]).2.2 = m + idx else false) := by
      intro hm
      have := Finset.card_pos.mpr ⟨j, hm⟩
      unfold fanout at hdead; omega
    rw [Finset.mem_filter, Finset.mem_range] at h0
    simp only [hj, ↓reduceDIte, not_and, not_or] at h0
    exact h0 trivial
  set D' := eraseGate m D idx
  have hlenD' : D'.length = D.length - 1 := by
    simp only [D', eraseGate, List.length_append, List.length_take, List.length_map, List.length_drop]
    omega
  have hWFD' : WellFormed m D' := by
    intro j hj
    have hj_len : j < D.length - 1 := hlenD' ▸ hj
    simp only [D', eraseGate]
    have htk : (D.take idx).length = idx := List.length_take_of_le (Nat.le_of_lt hidx)
    by_cases hlt : j < idx
    · simp only [List.getElem_append_left (by rw [htk]; exact hlt), List.getElem_take]
      exact hWF j (by omega)
    · have hj1 : j + 1 < D.length := by omega
      have hsub : idx + 1 + (j - idx) = j + 1 := by omega
      rw [List.getElem_append_right (by rw [htk]; omega)]
      simp only [htk, List.getElem_map, List.getElem_drop, hsub]
      obtain ⟨ha, hb, hab⟩ := hWF (j + 1) hj1
      obtain ⟨hna, hnb⟩ := hnoRead (j + 1) hj1
      refine ⟨?_, ?_, ?_⟩
      · simp only [shiftW]; split_ifs <;> omega
      · simp only [shiftW]; split_ifs <;> omega
      · intro heq; simp only [shiftW] at heq; split_ifs at heq <;> omega
  refine ⟨hWFD', hlenD', ?_⟩
  intro x hx w hw hne
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases hlt : w < m + idx
    · have hsh : shiftW (m + idx) w = w := by simp [shiftW, show ¬ m + idx < w by omega]
      rw [hsh]
      have h1 : D = D.take idx ++ D.drop idx := (List.take_append_drop idx D).symm
      have hlen1 : (evalBDag (D.take idx) x).length = m + idx := by
        rw [evalBDag_length, hx, List.length_take_of_le (Nat.le_of_lt hidx)]
      conv_lhs => simp only [D', eraseGate]
      rw [evalBDag_append, evalBDag_getD_lt _ (evalBDag (D.take idx) x) w (by rw [hlen1]; exact hlt)]
      conv_rhs => rw [h1]
      rw [evalBDag_append, evalBDag_getD_lt (D.drop idx) (evalBDag (D.take idx) x) w (by rw [hlen1]; exact hlt)]
    · have hgt : m + idx < w := by omega
      have hsh : shiftW (m + idx) w = w - 1 := by simp [shiftW, hgt]
      rw [hsh]
      let j := w - 1 - m
      have hjD' : j < D'.length := by omega
      have hj1 : j + 1 < D.length := by omega
      have hw1 : w - 1 = m + j := by omega
      have hw2 : w = m + (j + 1) := by omega
      rw [hw1, evalBDag_at_gate hWFD' x hx j hjD', hw2, evalBDag_at_gate hWF x hx (j + 1) hj1]
      have htk : (D.take idx).length = idx := List.length_take_of_le (Nat.le_of_lt hidx)
      have hge : idx ≤ j := by omega
      have hsub : idx + 1 + (j - idx) = j + 1 := by omega
      have hget : D'[j] = ((D[j + 1]).1, shiftW (m + idx) (D[j + 1]).2.1, shiftW (m + idx) (D[j + 1]).2.2) := by
        simp only [D', eraseGate]
        rw [List.getElem_append_right (by rw [htk]; exact hge)]
        simp only [htk, List.getElem_map, List.getElem_drop, hsub]
      rw [hget]
      obtain ⟨ha, hb, _⟩ := hWF (j + 1) hj1
      obtain ⟨hna, hnb⟩ := hnoRead (j + 1) hj1
      rw [ih (D[j + 1]).2.1 (by omega) (by omega) hna,
          ih (D[j + 1]).2.2 (by omega) (by omega) hnb]

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def run (gs : List Gate) (x : List Bool) : List Bool := gs.foldl step x

theorem run_len (gs : List Gate) : ∀ x : List Bool, (run gs x).length = x.length + gs.length := by
  induction gs with
  | nil => intro x; simp [run]
  | cons g t ih =>
    intro x
    have h := ih (step x g)
    simp only [run, List.foldl_cons] at h ⊢
    rw [h]
    simp [step]
    omega

theorem run_get (gs : List Gate) :
    ∀ (x : List Bool) (i : ℕ), i < x.length → (run gs x).getD i false = x.getD i false := by
  induction gs with
  | nil => intro x i _; rfl
  | cons g t ih =>
    intro x i hi
    have h := ih (step x g) i (by simp [step]; omega)
    simp only [run, List.foldl_cons] at h ⊢
    rw [h]
    unfold step
    rw [List.getD_append _ _ _ _ hi]

theorem run_append (gs hs : List Gate) (x : List Bool) :
    run (gs ++ hs) x = run hs (run gs x) := by
  simp [run, List.foldl_append]

def Has (L : ℕ) (gs : List Gate) (F : List Bool → Bool) : Prop :=
  ∃ i, i < L + gs.length ∧ ∀ x : List Bool, x.length = L → (run gs x).getD i false = F x

theorem has_ext {L : ℕ} {gs : List Gate} {F : List Bool → Bool} (hs : List Gate)
    (h : Has L gs F) : Has L (gs ++ hs) F := by
  obtain ⟨i, hi, hF⟩ := h
  refine ⟨i, by simp; omega, fun x hx => ?_⟩
  rw [run_append, run_get hs (run gs x) i (by rw [run_len, hx]; exact hi)]
  exact hF x hx

theorem has_in (L a : ℕ) (gs : List Gate) (ha : a < L) : Has L gs (fun x => x.getD a false) := by
  refine ⟨a, by omega, fun x hx => ?_⟩
  exact run_get gs x a (by omega)

theorem has_gate {L : ℕ} (o : GateOp) (f : Bool → Bool → Bool) (ho : ∀ a b, o.eval [a, b] = f a b)
    {gs : List Gate} {F G : List Bool → Bool} (hF : Has L gs F) (hG : Has L gs G) :
    ∃ g : Gate, g.op = o ∧ g.inputs.length = 2 ∧ Has L (gs ++ [g]) (fun x => f (F x) (G x)) := by
  obtain ⟨i, _, hi⟩ := hF
  obtain ⟨j, _, hj⟩ := hG
  refine ⟨⟨o, [i, j]⟩, rfl, rfl, L + gs.length, by simp, fun x hx => ?_⟩
  have hl : (run gs x).length = L + gs.length := by rw [run_len, hx]
  rw [run_append]
  show (step (run gs x) ⟨o, [i, j]⟩).getD (L + gs.length) false = _
  unfold step
  rw [List.getD_append_right _ _ _ _ (by omega), hl]
  simp only [Nat.sub_self, List.map_cons, List.map_nil, List.getD_cons_zero, ho, hi x hx, hj x hx]

theorem fam {L : ℕ} (o : GateOp) (f : Bool → Bool → Bool) (ho : ∀ a b, o.eval [a, b] = f a b)
    (gs : List Gate) (P Q : ℕ → List Bool → Bool) :
    ∀ m : ℕ, (∀ a, a < m → Has L gs (P a)) → (∀ a, a < m → Has L gs (Q a)) →
      ∃ hs : List Gate, hs.length = m ∧ (∀ g ∈ hs, g.op = o ∧ g.inputs.length = 2) ∧
        ∀ a, a < m → Has L (gs ++ hs) (fun x => f (P a x) (Q a x)) := by
  intro m
  induction m with
  | zero => intro _ _; exact ⟨[], rfl, by simp, by intro a ha; omega⟩
  | succ m ih =>
    intro hP hQ
    obtain ⟨hs, hl, hg, hh⟩ := ih (fun a ha => hP a (by omega)) (fun a ha => hQ a (by omega))
    obtain ⟨g, go, gl, gh⟩ :=
      has_gate o f ho (has_ext hs (hP m (by omega))) (has_ext hs (hQ m (by omega)))
    refine ⟨hs ++ [g], by simp [hl], ?_, ?_⟩
    · intro g' hg'
      rcases List.mem_append.1 hg' with h | h
      · exact hg g' h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        subst h
        exact ⟨go, gl⟩
    · intro a ha
      rw [← List.append_assoc]
      by_cases h : a < m
      · exact has_ext [g] (hh a h)
      · have e : a = m := by omega
        subst e
        exact gh

theorem orAll {L : ℕ} (T : ℕ → List Bool → Bool) :
    ∀ (m : ℕ) (gs : List Gate), (∀ a, a < m + 1 → Has L gs (T a)) →
      ∃ hs : List Gate, hs.length = m ∧ (∀ g ∈ hs, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
        Has L (gs ++ hs) (fun x => (List.range (m + 1)).any (fun a => T a x)) := by
  intro m
  induction m with
  | zero =>
    intro gs h
    refine ⟨[], rfl, by simp, ?_⟩
    have e : (fun x => (List.range (0 + 1)).any (fun a => T a x)) = T 0 := by
      funext x; simp
    rw [e, List.append_nil]
    exact h 0 (by omega)
  | succ m ih =>
    intro gs h
    obtain ⟨hs, hl, hg, hh⟩ := ih gs (fun a ha => h a (by omega))
    obtain ⟨g, go, gl, gh⟩ :=
      has_gate GateOp.or (fun a b => a || b) (by intro a b; simp [GateOp.eval]) hh
        (has_ext hs (h (m + 1) (by omega)))
    refine ⟨hs ++ [g], by simp [hl], ?_, ?_⟩
    · intro g' hg'
      rcases List.mem_append.1 hg' with h' | h'
      · exact hg g' h'
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
        subst h'
        exact ⟨go, gl⟩
    · have e : (fun x => (List.range (m + 1 + 1)).any (fun a => T a x)) =
          (fun x => (List.range (m + 1)).any (fun a => T a x) || T (m + 1) x) := by
        funext x
        rw [List.range_succ, List.any_append]
        simp
      rw [e, ← List.append_assoc]
      exact gh

theorem build {n m s : ℕ} (A : Fin n → Fin m → Bool) (gs : List Gate) (F : List Bool → Bool)
    (hm : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length = 2)
    (hs : gs.length ≤ s) (h : Has (n + m) gs F) (hA : ∀ u v, F (oneEach u v) = A u v) :
    RepSizeAtMost A s := by
  obtain ⟨i, _, hF⟩ := h
  refine ⟨⟨gs, i⟩, ?_, hs, ?_⟩
  · intro g hg
    obtain ⟨h1, h2⟩ := hm g hg
    refine ⟨?_, by omega⟩
    rcases h1 with h | h <;> simp [h]
  · intro u v
    have h1 := hF (oneEach u v) (by simp [oneEach])
    rw [← hA u v, ← h1]
    rfl

theorem xval {n m : ℕ} (u : Fin n) (v : Fin m) (a : ℕ) (ha : a < n) :
    (oneEach u v).getD a false = decide (a = u.val) := by
  unfold oneEach
  rw [List.getD_append _ _ _ _ (by simpa using ha)]
  simp [List.getD_eq_getElem?_getD, ha, Fin.ext_iff]

theorem yval {n m : ℕ} (u : Fin n) (v : Fin m) (b : ℕ) (hb : b < m) :
    (oneEach u v).getD (n + b) false = decide (b = v.val) := by
  unfold oneEach
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp [List.getD_eq_getElem?_getD, hb, Fin.ext_iff]

theorem andOp : ∀ a b : Bool, GateOp.and.eval [a, b] = (a && b) := by
  intro a b; simp [GateOp.eval]

theorem orOp : ∀ a b : Bool, GateOp.or.eval [a, b] = (a || b) := by
  intro a b; simp [GateOp.eval]

def sh (n h a : ℕ) : ℕ := if a + h < n then a + h else a + h - n

def Zf (n h a : ℕ) : List Bool → Bool :=
  fun x => x.getD a false || x.getD (n + sh n h a) false

def Of (n h j : ℕ) : List Bool → Bool :=
  fun x => Zf n h (sh n h (j + 1)) x || Zf n h (j + 1 + n - h) x

def Tf (n h a : ℕ) : List Bool → Bool :=
  fun x => Zf n h a x && (if a = 0 then Zf n h h else Of n h (a - 1)) x

theorem oddHas (n h : ℕ) (hn : n + 1 = 2 * h) (hh : 2 ≤ h) :
    ∃ gs : List Gate, gs.length = n + (h - 1) + h + (h - 1) ∧
      (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length = 2) ∧
      Has (n + n) gs (fun x => (List.range (h - 1 + 1)).any (fun a => Tf n h a x)) := by
  have shlt : ∀ a, a < n → sh n h a < n := by
    intro a ha; unfold sh; split_ifs <;> omega
  obtain ⟨g1, l1, m1, h1⟩ := fam (L := n + n) GateOp.or (fun a b => a || b) orOp []
    (fun a x => x.getD a false) (fun a x => x.getD (n + sh n h a) false) n
    (fun a ha => has_in _ _ _ (by omega))
    (fun a ha => has_in _ _ _ (by have := shlt a ha; omega))
  rw [List.nil_append] at h1
  have z1 : ∀ a, a < n → Has (n + n) g1 (Zf n h a) := h1
  obtain ⟨g2, l2, m2, h2⟩ := fam (L := n + n) GateOp.or (fun a b => a || b) orOp g1
    (fun j => Zf n h (sh n h (j + 1))) (fun j => Zf n h (j + 1 + n - h)) (h - 1)
    (fun j hj => z1 _ (shlt _ (by omega)))
    (fun j hj => z1 _ (by omega))
  have o2 : ∀ j, j < h - 1 → Has (n + n) (g1 ++ g2) (Of n h j) := h2
  obtain ⟨g3, l3, m3, h3⟩ := fam (L := n + n) GateOp.and (fun a b => a && b) andOp (g1 ++ g2)
    (fun a => Zf n h a) (fun a => if a = 0 then Zf n h h else Of n h (a - 1)) h
    (fun a ha => has_ext g2 (z1 a (by omega)))
    (fun a ha => by
      by_cases h0 : a = 0
      · rw [ite_eq_left h0]; exact has_ext g2 (z1 h (by omega))
      · rw [ite_eq_right h0]; exact o2 (a - 1) (by omega))
  have t3 : ∀ a, a < h - 1 + 1 → Has (n + n) (g1 ++ g2 ++ g3) (Tf n h a) :=
    fun a ha => h3 a (by omega)
  obtain ⟨g4, l4, m4, h4⟩ := orAll (L := n + n) (Tf n h) (h - 1) (g1 ++ g2 ++ g3) t3
  refine ⟨g1 ++ g2 ++ g3 ++ g4, by simp [l1, l2, l3, l4]; omega, ?_, h4⟩
  intro g hg
  simp only [List.mem_append] at hg
  rcases hg with ((hg | hg) | hg) | hg
  · exact ⟨Or.inr (m1 g hg).1, (m1 g hg).2⟩
  · exact ⟨Or.inr (m2 g hg).1, (m2 g hg).2⟩
  · exact ⟨Or.inl (m3 g hg).1, (m3 g hg).2⟩
  · exact ⟨Or.inr (m4 g hg).1, (m4 g hg).2⟩

theorem zIff (n h : ℕ) (u v : Fin n) (a : ℕ) (ha : a < n) (hs : sh n h a < n) :
    Zf n h a (oneEach u v) = true ↔ (a = u.val ∨ sh n h a = v.val) := by
  unfold Zf
  rw [xval u v a ha, yval u v _ hs]
  simp

theorem oddSem (n h : ℕ) (hn : n + 1 = 2 * h) (hh : 2 ≤ h) (u v : Fin n) :
    (List.range (h - 1 + 1)).any (fun a => Tf n h a (oneEach u v)) =
      decide (v.val = u.val ∨ v.val = (u.val + 1) % n) := by
  have shlt : ∀ a, a < n → sh n h a < n := by
    intro a ha; unfold sh; split_ifs <;> omega
  have hu := u.isLt
  have hv := v.isLt
  have hmod : (u.val + 1) % n = if u.val + 1 < n then u.val + 1 else 0 := by
    split_ifs with hc
    · exact Nat.mod_eq_of_lt hc
    · have e : u.val + 1 = n := by omega
      rw [e, Nat.mod_self]
  have tI : ∀ a, a < h → (Tf n h a (oneEach u v) = true ↔
      ((a = u.val ∨ sh n h a = v.val) ∧
        (if a = 0 then (h = u.val ∨ sh n h h = v.val) else
          ((sh n h (a - 1 + 1) = u.val ∨ sh n h (sh n h (a - 1 + 1)) = v.val) ∨
            (a - 1 + 1 + n - h = u.val ∨ sh n h (a - 1 + 1 + n - h) = v.val))))) := by
    intro a ha
    unfold Tf
    rw [Bool.and_eq_true, zIff n h u v a (by omega) (shlt a (by omega))]
    by_cases h0 : a = 0
    · rw [ite_eq_left h0, ite_eq_left h0, zIff n h u v h (by omega) (shlt h (by omega))]
    · rw [ite_eq_right h0, ite_eq_right h0]
      unfold Of
      rw [Bool.or_eq_true, zIff n h u v _ (shlt _ (by omega)) (shlt _ (shlt _ (by omega))),
        zIff n h u v _ (by omega) (shlt _ (by omega))]
  rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq, hmod]
  constructor
  · rintro ⟨a, ha, hT⟩
    rw [List.mem_range] at ha
    have hT' := (tI a (by omega)).1 hT
    obtain ⟨p1, p2⟩ := hT'
    unfold sh at p1 p2
    by_cases h0 : a = 0
    · rw [ite_eq_left h0] at p2
      split_ifs at p1 p2 ⊢ <;> omega
    · rw [ite_eq_right h0] at p2
      split_ifs at p1 p2 ⊢ <;> omega
  · intro hE
    have key : ∃ a, a < h ∧ ((a = u.val ∨ sh n h a = v.val) ∧
        (if a = 0 then (h = u.val ∨ sh n h h = v.val) else
          ((sh n h (a - 1 + 1) = u.val ∨ sh n h (sh n h (a - 1 + 1)) = v.val) ∨
            (a - 1 + 1 + n - h = u.val ∨ sh n h (a - 1 + 1 + n - h) = v.val)))) := by
      by_cases hvu : v.val = u.val
      · by_cases c1 : u.val = 0
        · refine ⟨h - 1, by omega, ?_⟩
          rw [ite_eq_right (by omega)]
          unfold sh
          split_ifs <;> omega
        · by_cases c2 : u.val < h
          · refine ⟨u.val, by omega, ?_⟩
            rw [ite_eq_right (by omega)]
            unfold sh
            split_ifs <;> omega
          · by_cases c3 : u.val = h
            · refine ⟨0, by omega, ?_⟩
              rw [ite_eq_left rfl]
              unfold sh
              split_ifs <;> omega
            · refine ⟨u.val - h, by omega, ?_⟩
              rw [ite_eq_right (by omega)]
              unfold sh
              split_ifs <;> omega
      · have hv2 : v.val = if u.val + 1 < n then u.val + 1 else 0 := by
          rcases hE with h | h
          · exact absurd h hvu
          · exact h
        by_cases c1 : u.val = 0
        · refine ⟨0, by omega, ?_⟩
          rw [ite_eq_left rfl]
          unfold sh
          split_ifs at hv2 ⊢ <;> omega
        · by_cases c2 : u.val < h
          · refine ⟨u.val, by omega, ?_⟩
            rw [ite_eq_right (by omega)]
            unfold sh
            split_ifs at hv2 ⊢ <;> omega
          · obtain ⟨a, ha⟩ : ∃ a, a + h = u.val + 1 := ⟨u.val - h + 1, by omega⟩
            refine ⟨a, by omega, ?_⟩
            rw [ite_eq_right (by omega)]
            unfold sh
            split_ifs at hv2 ⊢ <;> omega
    obtain ⟨a, ha, hk⟩ := key
    exact ⟨a, List.mem_range.2 (by omega), (tI a ha).2 hk⟩

theorem oddMain (n : ℕ) (h3 : 3 ≤ n) (ho : n % 2 = 1) :
    RepSizeAtMost (fun u v : Fin n => decide (v.val = u.val ∨ v.val = (u.val + 1) % n))
      ((5 * n - 1) / 2) := by
  obtain ⟨h, hn⟩ : ∃ h, n + 1 = 2 * h := ⟨(n + 1) / 2, by omega⟩
  obtain ⟨gs, gl, gm, gh⟩ := oddHas n h hn (by omega)
  refine build (fun u v : Fin n => decide (v.val = u.val ∨ v.val = (u.val + 1) % n)) gs
    (fun x => (List.range (h - 1 + 1)).any (fun a => Tf n h a x)) gm ?_ gh ?_
  · rw [gl]; omega
  · intro u v
    exact oddSem n h hn (by omega) u v

def w0 (n j : ℕ) : ℕ := if j = 0 then 0 else n - j

def N0f (n k j : ℕ) : List Bool → Bool :=
  fun x => x.getD (w0 n j) false || x.getD (n + (k + 1 - j)) false

def N1f (n k j : ℕ) : List Bool → Bool :=
  fun x => x.getD (k - j) false || x.getD (n + w0 n j) false

def O2 (n k j : ℕ) : List Bool → Bool :=
  fun x => (if j + 1 < k then N0f n k j else fun y => y.getD 0 false) x ||
    (if j + 1 < k then N0f n k (j + 1) else fun y => y.getD 1 false) x

def Te (n k a : ℕ) : List Bool → Bool :=
  fun x => (if a < k then N1f n k a else fun y => y.getD (n + 1) false) x &&
    (if a + 1 < k then O2 n k a else if a + 1 = k then N0f n k (k - 1) else O2 n k (k - 1)) x

theorem evenHas (n k : ℕ) (hn : n = 2 * k) (hk : 2 ≤ k) :
    ∃ gs : List Gate, gs.length = k + k + k + (k + 1) + k ∧
      (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length = 2) ∧
      Has (n + n) gs (fun x => (List.range (k + 1)).any (fun a => Te n k a x)) := by
  have wlt : ∀ j, j < k → w0 n j < n := by
    intro j hj; unfold w0; split_ifs <;> omega
  obtain ⟨g1, l1, m1, h1⟩ := fam (L := n + n) GateOp.or (fun a b => a || b) orOp []
    (fun j x => x.getD (w0 n j) false) (fun j x => x.getD (n + (k + 1 - j)) false) k
    (fun j hj => has_in _ _ _ (by have := wlt j hj; omega))
    (fun j hj => has_in _ _ _ (by omega))
  rw [List.nil_append] at h1
  have a1 : ∀ j, j < k → Has (n + n) g1 (N0f n k j) := h1
  obtain ⟨g2, l2, m2, h2⟩ := fam (L := n + n) GateOp.or (fun a b => a || b) orOp g1
    (fun j x => x.getD (k - j) false) (fun j x => x.getD (n + w0 n j) false) k
    (fun j hj => has_in _ _ _ (by omega))
    (fun j hj => has_in _ _ _ (by have := wlt j hj; omega))
  have b2 : ∀ j, j < k → Has (n + n) (g1 ++ g2) (N1f n k j) := h2
  have a2 : ∀ j, j < k → Has (n + n) (g1 ++ g2) (N0f n k j) := fun j hj => has_ext g2 (a1 j hj)
  obtain ⟨g3, l3, m3, h3⟩ := fam (L := n + n) GateOp.or (fun a b => a || b) orOp (g1 ++ g2)
    (fun j => if j + 1 < k then N0f n k j else fun y => y.getD 0 false)
    (fun j => if j + 1 < k then N0f n k (j + 1) else fun y => y.getD 1 false) k
    (fun j hj => by
      by_cases c : j + 1 < k
      · rw [ite_eq_left c]; exact a2 j hj
      · rw [ite_eq_right c]; exact has_in _ _ _ (by omega))
    (fun j hj => by
      by_cases c : j + 1 < k
      · rw [ite_eq_left c]; exact a2 (j + 1) c
      · rw [ite_eq_right c]; exact has_in _ _ _ (by omega))
  have o3 : ∀ j, j < k → Has (n + n) (g1 ++ g2 ++ g3) (O2 n k j) := h3
  have a3 : ∀ j, j < k → Has (n + n) (g1 ++ g2 ++ g3) (N0f n k j) := fun j hj => has_ext g3 (a2 j hj)
  have b3 : ∀ j, j < k → Has (n + n) (g1 ++ g2 ++ g3) (N1f n k j) := fun j hj => has_ext g3 (b2 j hj)
  obtain ⟨g4, l4, m4, h4⟩ := fam (L := n + n) GateOp.and (fun a b => a && b) andOp (g1 ++ g2 ++ g3)
    (fun a => if a < k then N1f n k a else fun y => y.getD (n + 1) false)
    (fun a => if a + 1 < k then O2 n k a else if a + 1 = k then N0f n k (k - 1) else O2 n k (k - 1))
    (k + 1)
    (fun a ha => by
      by_cases c : a < k
      · rw [ite_eq_left c]; exact b3 a c
      · rw [ite_eq_right c]; exact has_in _ _ _ (by omega))
    (fun a ha => by
      by_cases c : a + 1 < k
      · rw [ite_eq_left c]; exact o3 a (by omega)
      · rw [ite_eq_right c]
        by_cases d : a + 1 = k
        · rw [ite_eq_left d]; exact a3 (k - 1) (by omega)
        · rw [ite_eq_right d]; exact o3 (k - 1) (by omega))
  have t4 : ∀ a, a < k + 1 → Has (n + n) (g1 ++ g2 ++ g3 ++ g4) (Te n k a) := h4
  obtain ⟨g5, l5, m5, h5⟩ := orAll (L := n + n) (Te n k) k (g1 ++ g2 ++ g3 ++ g4) t4
  refine ⟨g1 ++ g2 ++ g3 ++ g4 ++ g5, by simp [l1, l2, l3, l4, l5]; omega, ?_, h5⟩
  intro g hg
  simp only [List.mem_append] at hg
  rcases hg with (((hg | hg) | hg) | hg) | hg
  · exact ⟨Or.inr (m1 g hg).1, (m1 g hg).2⟩
  · exact ⟨Or.inr (m2 g hg).1, (m2 g hg).2⟩
  · exact ⟨Or.inr (m3 g hg).1, (m3 g hg).2⟩
  · exact ⟨Or.inl (m4 g hg).1, (m4 g hg).2⟩
  · exact ⟨Or.inr (m5 g hg).1, (m5 g hg).2⟩

theorem n0Iff (n k : ℕ) (u v : Fin n) (j : ℕ) (h1 : w0 n j < n) (h2 : k + 1 - j < n) :
    N0f n k j (oneEach u v) = true ↔ (w0 n j = u.val ∨ k + 1 - j = v.val) := by
  unfold N0f
  rw [xval u v _ h1, yval u v _ h2]
  simp

theorem n1Iff (n k : ℕ) (u v : Fin n) (j : ℕ) (h1 : k - j < n) (h2 : w0 n j < n) :
    N1f n k j (oneEach u v) = true ↔ (k - j = u.val ∨ w0 n j = v.val) := by
  unfold N1f
  rw [xval u v _ h1, yval u v _ h2]
  simp

theorem teA (n k : ℕ) (hn : n = 2 * k) (hk : 2 ≤ k) (u v : Fin n) (a : ℕ) (ha : a + 1 < k) :
    Te n k a (oneEach u v) = true ↔
      ((k - a = u.val ∨ w0 n a = v.val) ∧
        ((w0 n a = u.val ∨ k + 1 - a = v.val) ∨ (w0 n (a + 1) = u.val ∨ k + 1 - (a + 1) = v.val))) := by
  have wlt : ∀ j, j < k → w0 n j < n := by
    intro j hj; unfold w0; split_ifs <;> omega
  unfold Te
  rw [ite_eq_left (show a < k by omega), ite_eq_left ha]
  unfold O2
  rw [ite_eq_left ha, ite_eq_left ha, Bool.and_eq_true, Bool.or_eq_true,
    n1Iff n k u v a (by omega) (wlt a (by omega)),
    n0Iff n k u v a (wlt a (by omega)) (by omega),
    n0Iff n k u v (a + 1) (wlt _ (by omega)) (by omega)]

theorem teB (n k : ℕ) (hn : n = 2 * k) (hk : 2 ≤ k) (u v : Fin n) (a : ℕ) (ha : a + 1 = k) :
    Te n k a (oneEach u v) = true ↔
      ((k - a = u.val ∨ w0 n a = v.val) ∧ (w0 n (k - 1) = u.val ∨ k + 1 - (k - 1) = v.val)) := by
  have wlt : ∀ j, j < k → w0 n j < n := by
    intro j hj; unfold w0; split_ifs <;> omega
  unfold Te
  rw [ite_eq_left (show a < k by omega), ite_eq_right (show ¬ a + 1 < k by omega), ite_eq_left ha,
    Bool.and_eq_true, n1Iff n k u v a (by omega) (wlt a (by omega)),
    n0Iff n k u v (k - 1) (wlt _ (by omega)) (by omega)]

theorem teC (n k : ℕ) (hn : n = 2 * k) (hk : 2 ≤ k) (u v : Fin n) :
    Te n k k (oneEach u v) = true ↔ (1 = v.val ∧ (0 = u.val ∨ 1 = u.val)) := by
  unfold Te
  rw [ite_eq_right (show ¬ k < k by omega), ite_eq_right (show ¬ k + 1 < k by omega),
    ite_eq_right (show ¬ k + 1 = k by omega)]
  unfold O2
  rw [ite_eq_right (show ¬ k - 1 + 1 < k by omega), ite_eq_right (show ¬ k - 1 + 1 < k by omega),
    Bool.and_eq_true, Bool.or_eq_true, yval u v 1 (by omega), xval u v 0 (by omega),
    xval u v 1 (by omega)]
  simp

theorem evenSem (n k : ℕ) (hn : n = 2 * k) (hk : 2 ≤ k) (u v : Fin n) :
    (List.range (k + 1)).any (fun a => Te n k a (oneEach u v)) =
      decide (v.val = u.val ∨ v.val = (u.val + 1) % n) := by
  have hu := u.isLt
  have hv := v.isLt
  have hmod : (u.val + 1) % n = if u.val + 1 < n then u.val + 1 else 0 := by
    split_ifs with hc
    · exact Nat.mod_eq_of_lt hc
    · have e : u.val + 1 = n := by omega
      rw [e, Nat.mod_self]
  rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq, hmod]
  constructor
  · rintro ⟨a, ha, hT⟩
    rw [List.mem_range] at ha
    by_cases c1 : a + 1 < k
    · have p := (teA n k hn hk u v a c1).1 hT
      unfold w0 at p
      split_ifs at p ⊢ <;> first | omega | (exfalso; assumption)
    · by_cases c2 : a + 1 = k
      · have p := (teB n k hn hk u v a c2).1 hT
        unfold w0 at p
        split_ifs at p ⊢ <;> omega
      · have e : a = k := by omega
        subst e
        have p := (teC n a hn hk u v).1 hT
        split_ifs <;> omega
  · intro hE
    by_cases hvu : v.val = u.val
    · by_cases c0 : u.val = 0
      · refine ⟨0, List.mem_range.2 (by omega), (teA n k hn hk u v 0 (by omega)).2 ?_⟩
        unfold w0; split_ifs <;> omega
      · by_cases c1 : u.val = 1
        · exact ⟨k, List.mem_range.2 (by omega), (teC n k hn hk u v).2 (by omega)⟩
        · by_cases c2 : u.val ≤ k
          · obtain ⟨a, ha⟩ : ∃ a, a + u.val = k := ⟨k - u.val, by omega⟩
            refine ⟨a, List.mem_range.2 (by omega), (teA n k hn hk u v a (by omega)).2 ?_⟩
            unfold w0; split_ifs <;> omega
          · obtain ⟨a, ha⟩ : ∃ a, a + u.val = n := ⟨n - u.val, by omega⟩
            by_cases c3 : a + 1 < k
            · refine ⟨a, List.mem_range.2 (by omega), (teA n k hn hk u v a c3).2 ?_⟩
              unfold w0; split_ifs <;> omega
            · refine ⟨a, List.mem_range.2 (by omega), (teB n k hn hk u v a (by omega)).2 ?_⟩
              unfold w0; split_ifs <;> omega
    · have hv2 : v.val = if u.val + 1 < n then u.val + 1 else 0 := by
        rcases hE with h | h
        · exact absurd h hvu
        · exact h
      by_cases c0 : u.val = 0
      · refine ⟨k, List.mem_range.2 (by omega), (teC n k hn hk u v).2 ?_⟩
        split_ifs at hv2 <;> omega
      · by_cases c1 : u.val = 1
        · refine ⟨k - 1, List.mem_range.2 (by omega), (teB n k hn hk u v (k - 1) (by omega)).2 ?_⟩
          unfold w0; split_ifs at hv2 ⊢ <;> omega
        · by_cases c2 : u.val ≤ k
          · obtain ⟨a, ha⟩ : ∃ a, a + u.val = k := ⟨k - u.val, by omega⟩
            refine ⟨a, List.mem_range.2 (by omega), (teA n k hn hk u v a (by omega)).2 ?_⟩
            unfold w0; split_ifs at hv2 ⊢ <;> omega
          · obtain ⟨a, ha⟩ : ∃ a, a + u.val + 1 = n := ⟨n - 1 - u.val, by omega⟩
            refine ⟨a, List.mem_range.2 (by omega), (teA n k hn hk u v a (by omega)).2 ?_⟩
            unfold w0; split_ifs at hv2 ⊢ <;> first | omega | (exfalso; assumption)

theorem evenMain (n : ℕ) (h4 : 4 ≤ n) (he : n % 2 = 0) :
    RepSizeAtMost (fun u v : Fin n => decide (v.val = u.val ∨ v.val = (u.val + 1) % n))
      ((5 * n + 2) / 2) := by
  obtain ⟨k, hn⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
  obtain ⟨gs, gl, gm, gh⟩ := evenHas n k hn (by omega)
  refine build (fun u v : Fin n => decide (v.val = u.val ∨ v.val = (u.val + 1) % n)) gs
    (fun x => (List.range (k + 1)).any (fun a => Te n k a x)) gm ?_ gh ?_
  · rw [gl]; omega
  · intro u v
    exact evenSem n k hn (by omega) u v

theorem both (n : ℕ) (h3 : 3 ≤ n) :
    RepSizeAtMost (fun u v : Fin n => decide (v.val = u.val ∨ v.val = (u.val + 1) % n))
      (5 * n / 2 + (n + 1) % 2) := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have e : 5 * n / 2 + (n + 1) % 2 = (5 * n + 2) / 2 := by omega
    rw [e]
    exact evenMain n (by omega) h
  · have e : 5 * n / 2 + (n + 1) % 2 = (5 * n - 1) / 2 := by omega
    rw [e]
    exact oddMain n h3 h

def vl (D : BDag) (x : List Bool) (w : ℕ) : Bool := (evalBDag D x).getD w false

theorem vl_in {m : ℕ} (D : BDag) (x : List Bool) (hx : x.length = m) (w : ℕ) (hw : w < m) :
    vl D x w = x.getD w false := by
  unfold vl
  exact evalBDag_getD_lt D x w (by omega)

theorem vl_gate {m : ℕ} {D : BDag} (hWF : WellFormed m D) (x : List Bool) (hx : x.length = m)
    (j : ℕ) (hj : j < D.length) :
    vl D x (m + j) = evalOp (D[j]).1 (vl D x (D[j]).2.1) (vl D x (D[j]).2.2) := by
  unfold vl
  exact evalBDag_at_gate hWF x hx j hj

theorem vl_mono (D : BDag) (x y : List Bool) (hlen : x.length = y.length)
    (hle : ∀ i, x.getD i false = true → y.getD i false = true) (w : ℕ)
    (h : vl D x w = true) : vl D y w = true := by
  unfold vl at h ⊢
  exact evalBDag_mono D x y hlen hle w h

theorem vl_congr (D : BDag) (x y : List Bool) (hlen : x.length = y.length)
    (he : ∀ i, x.getD i false = y.getD i false) (w : ℕ) : vl D x w = vl D y w := by
  rw [Bool.eq_iff_iff]
  constructor
  · exact vl_mono D x y hlen (fun i h => by rw [← he i]; exact h) w
  · exact vl_mono D y x hlen.symm (fun i h => by rw [he i]; exact h) w

inductive Reach (m : ℕ) (D : BDag) : ℕ → ℕ → Prop
  | refl (w : ℕ) : Reach m D w w
  | step {a w : ℕ} (j : ℕ) (hj : j < D.length) (hor : (D[j]).1 = false)
      (hrd : (D[j]).2.1 = w ∨ (D[j]).2.2 = w) (h : Reach m D a w) : Reach m D a (m + j)

theorem reach_inv {m : ℕ} {D : BDag} {a x : ℕ} (h : Reach m D a x) :
    x = a ∨ ∃ j, ∃ hj : j < D.length, x = m + j ∧ (D[j]).1 = false ∧
      (Reach m D a (D[j]).2.1 ∨ Reach m D a (D[j]).2.2) := by
  cases h with
  | refl => exact Or.inl rfl
  | step j hj hor hrd h' =>
    refine Or.inr ⟨j, hj, rfl, hor, ?_⟩
    rcases hrd with e | e
    · exact Or.inl (e ▸ h')
    · exact Or.inr (e ▸ h')

theorem reach_le {m : ℕ} {D : BDag} (hWF : WellFormed m D) {a x : ℕ} (h : Reach m D a x) :
    a ≤ x := by
  induction h with
  | refl => exact le_rfl
  | step j hj hor hrd h' ih =>
    obtain ⟨h1, h2, _⟩ := hWF j hj
    rcases hrd with e | e <;> omega

theorem reach_true {m : ℕ} {D : BDag} (hWF : WellFormed m D) (x : List Bool) (hx : x.length = m)
    {a w : ℕ} (h : Reach m D a w) (ha : vl D x a = true) : vl D x w = true := by
  induction h with
  | refl => exact ha
  | step j hj hor hrd h' ih =>
    rw [vl_gate hWF x hx j hj, hor]
    simp only [evalOp, Bool.false_eq_true, ite_false, Bool.or_eq_true]
    rcases hrd with e | e
    · exact Or.inl (e ▸ ih)
    · exact Or.inr (e ▸ ih)

theorem reach_trans1 {m : ℕ} {D : BDag} {w x : ℕ} (j : ℕ) (hj : j < D.length)
    (hor : (D[j]).1 = false) (hrd : (D[j]).2.1 = w ∨ (D[j]).2.2 = w)
    (h : Reach m D (m + j) x) : Reach m D w x := by
  generalize hg : m + j = g at h
  induction h with
  | refl => subst hg; exact Reach.step j hj hor hrd (Reach.refl w)
  | step j' hj' hor' hrd' h' ih => exact Reach.step j' hj' hor' hrd' ih

theorem reach_first {m : ℕ} {D : BDag} {w x : ℕ} (h : Reach m D w x) :
    x = w ∨ ∃ j, ∃ hj : j < D.length, (D[j]).1 = false ∧
      ((D[j]).2.1 = w ∨ (D[j]).2.2 = w) ∧ Reach m D (m + j) x := by
  induction h with
  | refl => exact Or.inl rfl
  | step j hj hor hrd h' ih =>
    rcases ih with e | ⟨j', hj', hor', hrd', hr'⟩
    · subst e
      exact Or.inr ⟨j, hj, hor, hrd, Reach.refl _⟩
    · exact Or.inr ⟨j', hj', hor', hrd', Reach.step j hj hor hrd hr'⟩

theorem diffP {m : ℕ} {D : BDag} (hWF : WellFormed m D) (x y : List Bool) (hx : x.length = m)
    (hy : y.length = m) (a : ℕ)
    (hag : ∀ i, i < m → i ≠ a → x.getD i false = y.getD i false) :
    ∀ w, w < m + D.length → vl D x w ≠ vl D y w →
      Reach m D a w ∨ ∃ j, ∃ hj : j < D.length, (D[j]).1 = true ∧
        vl D x (m + j) ≠ vl D y (m + j) ∧ Reach m D (m + j) w := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw hne
    by_cases hwm : w < m
    · rw [vl_in D x hx w hwm, vl_in D y hy w hwm] at hne
      by_cases hwa : w = a
      · subst hwa; exact Or.inl (Reach.refl _)
      · exact absurd (hag w hwm hwa) hne
    · obtain ⟨j, rfl⟩ : ∃ j, w = m + j := ⟨w - m, by omega⟩
      have hj : j < D.length := by omega
      obtain ⟨h1, h2, _⟩ := hWF j hj
      cases hop : (D[j]).1 with
      | true => exact Or.inr ⟨j, hj, hop, hne, Reach.refl _⟩
      | false =>
        rw [vl_gate hWF x hx j hj, vl_gate hWF y hy j hj, hop] at hne
        simp only [evalOp, Bool.false_eq_true, ite_false] at hne
        by_cases hp : vl D x (D[j]).2.1 = vl D y (D[j]).2.1
        · have hq : vl D x (D[j]).2.2 ≠ vl D y (D[j]).2.2 := by
            intro hq; apply hne; rw [hp, hq]
          rcases ih _ (by omega) (by omega) hq with r | ⟨j', hj', hop', hne', r⟩
          · exact Or.inl (Reach.step j hj hop (Or.inr rfl) r)
          · exact Or.inr ⟨j', hj', hop', hne', Reach.step j hj hop (Or.inr rfl) r⟩
        · rcases ih _ (by omega) (by omega) hp with r | ⟨j', hj', hop', hne', r⟩
          · exact Or.inl (Reach.step j hj hop (Or.inl rfl) r)
          · exact Or.inr ⟨j', hj', hop', hne', Reach.step j hj hop (Or.inl rfl) r⟩

theorem diffOut {m : ℕ} {D : BDag} (hWF : WellFormed m D) (x y : List Bool) (hx : x.length = m)
    (hy : y.length = m) (a : ℕ)
    (hag : ∀ i, i < m → i ≠ a → x.getD i false = y.getD i false)
    (hle : ∀ i, y.getD i false = true → x.getD i false = true)
    (out : ℕ) (hout : out < m + D.length) (h1 : vl D x out = true) (h0 : vl D y out = false) :
    Reach m D a out ∨ ∃ j, ∃ hj : j < D.length, (D[j]).1 = true ∧ vl D x (m + j) = true ∧
      ((Reach m D a (D[j]).2.1 ∧ vl D y (D[j]).2.1 = false ∧
          (vl D y (D[j]).2.2 = true ∨ Reach m D a (D[j]).2.2)) ∨
        (Reach m D a (D[j]).2.2 ∧ vl D y (D[j]).2.2 = false ∧
          (vl D y (D[j]).2.1 = true ∨ Reach m D a (D[j]).2.1))) := by
  classical
  have hne : vl D x out ≠ vl D y out := by rw [h1, h0]; exact Bool.noConfusion
  rcases diffP hWF x y hx hy a hag out hout hne with r | hex
  · exact Or.inl r
  · right
    have hP : ∃ j, ∃ hj : j < D.length, (D[j]).1 = true ∧ vl D x (m + j) ≠ vl D y (m + j) := by
      obtain ⟨j, hj, hop, hd, _⟩ := hex
      exact ⟨j, hj, hop, hd⟩
    obtain ⟨hj, hop, hd⟩ := Nat.find_spec hP
    have hmin : ∀ j', j' < Nat.find hP →
        ¬ ∃ hj : j' < D.length, (D[j']).1 = true ∧ vl D x (m + j') ≠ vl D y (m + j') :=
      fun j' h => Nat.find_min hP h
    generalize Nat.find hP = j0 at hj hop hd hmin
    obtain ⟨hw1, hw2, _⟩ := hWF j0 hj
    have hmo : ∀ w, vl D y w = true → vl D x w = true := fun w => vl_mono D y x (by omega) hle w
    have hxt : vl D x (m + j0) = true := by
      cases hc : vl D x (m + j0) with
      | true => rfl
      | false =>
        cases hc' : vl D y (m + j0) with
        | true => rw [hmo _ hc'] at hc; exact Bool.noConfusion hc
        | false => rw [hc, hc'] at hd; exact absurd rfl hd
    have hyf : vl D y (m + j0) = false := by
      cases hc' : vl D y (m + j0) with
      | false => rfl
      | true => rw [hxt, hc'] at hd; exact absurd rfl hd
    have hop' := hop
    rw [vl_gate hWF x hx j0 hj, hop] at hxt
    rw [vl_gate hWF y hy j0 hj, hop] at hyf
    simp only [evalOp, ite_true, Bool.and_eq_true] at hxt
    simp only [evalOp, ite_true, Bool.and_eq_false_iff] at hyf
    have key : ∀ r, r < m + j0 → vl D x r = true → vl D y r = false → Reach m D a r := by
      intro r hr hrx hry
      have hner : vl D x r ≠ vl D y r := by rw [hrx, hry]; exact Bool.noConfusion
      rcases diffP hWF x y hx hy a hag r (by omega) hner with r1 | ⟨j', hj', hopj, hdj, rj⟩
      · exact r1
      · have := reach_le hWF rj
        exact absurd ⟨hj', hopj, hdj⟩ (hmin j' (by omega))
    refine ⟨j0, hj, hop', ?_, ?_⟩
    · rw [vl_gate hWF x hx j0 hj, hop']
      simp only [evalOp, ite_true, Bool.and_eq_true]
      exact hxt
    · cases hp : vl D y (D[j0]).2.1 with
      | false =>
        left
        refine ⟨key _ hw1 hxt.1 hp, rfl, ?_⟩
        cases hq : vl D y (D[j0]).2.2 with
        | true => exact Or.inl rfl
        | false => exact Or.inr (key _ hw2 hxt.2 hq)
      | true =>
        right
        have hq : vl D y (D[j0]).2.2 = false := by
          rcases hyf with h | h
          · rw [hp] at h; exact Bool.noConfusion h
          · exact h
        exact ⟨key _ hw2 hxt.2 hq, hq, Or.inl rfl⟩

theorem alone {m : ℕ} {D : BDag} (hWF : WellFormed m D) (y : List Bool) (hy : y.length = m)
    (a : ℕ) (hya : ∀ i, i < m → y.getD i false = true → i = a)
    (hno : ∀ j, ∀ hj : j < D.length, (D[j]).1 = true →
      ¬ (Reach m D a (D[j]).2.1 ∧ Reach m D a (D[j]).2.2)) :
    ∀ w, w < m + D.length → vl D y w = true → Reach m D a w := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw hv
    by_cases hwm : w < m
    · rw [vl_in D y hy w hwm] at hv
      rw [hya w hwm hv]
      exact Reach.refl _
    · obtain ⟨j, rfl⟩ : ∃ j, w = m + j := ⟨w - m, by omega⟩
      have hj : j < D.length := by omega
      obtain ⟨h1, h2, _⟩ := hWF j hj
      rw [vl_gate hWF y hy j hj] at hv
      cases hop : (D[j]).1 with
      | true =>
        rw [hop] at hv
        simp only [evalOp, ite_true, Bool.and_eq_true] at hv
        exact absurd ⟨ih _ (by omega) (by omega) hv.1, ih _ (by omega) (by omega) hv.2⟩
          (hno j hj hop)
      | false =>
        rw [hop] at hv
        simp only [evalOp, Bool.false_eq_true, ite_false, Bool.or_eq_true] at hv
        rcases hv with h | h
        · exact Reach.step j hj hop (Or.inl rfl) (ih _ (by omega) (by omega) h)
        · exact Reach.step j hj hop (Or.inr rfl) (ih _ (by omega) (by omega) h)

def rdw (D : BDag) (out : ℕ) : Option (ℕ × Bool) → ℕ
  | none => out
  | some (j, b) => if b then (D.getD j (false, 0, 0)).2.2 else (D.getD j (false, 0, 0)).2.1

def okp (D : BDag) : Option (ℕ × Bool) → Prop
  | none => True
  | some (j, _) => j < D.length ∧ (D.getD j (false, 0, 0)).1 = true

def Dm (m : ℕ) (D : BDag) (out a : ℕ) (p : Option (ℕ × Bool)) : Prop :=
  okp D p ∧ Reach m D a (rdw D out p)

theorem getD_get (D : BDag) (j : ℕ) (hj : j < D.length) : D.getD j (false, 0, 0) = D[j] := by
  simp [List.getD_eq_getElem?_getD, hj]

theorem rdw_f (D : BDag) (out j : ℕ) (hj : j < D.length) :
    rdw D out (some (j, false)) = (D[j]).2.1 := by
  show (D.getD j (false, 0, 0)).2.1 = _
  rw [getD_get D j hj]

theorem rdw_t (D : BDag) (out j : ℕ) (hj : j < D.length) :
    rdw D out (some (j, true)) = (D[j]).2.2 := by
  show (D.getD j (false, 0, 0)).2.2 = _
  rw [getD_get D j hj]

theorem diffPos {m : ℕ} {D : BDag} (hWF : WellFormed m D) (x y : List Bool) (hx : x.length = m)
    (hy : y.length = m) (a : ℕ)
    (hag : ∀ i, i < m → i ≠ a → x.getD i false = y.getD i false)
    (hle : ∀ i, y.getD i false = true → x.getD i false = true)
    (out : ℕ) (hout : out < m + D.length) (h1 : vl D x out = true) (h0 : vl D y out = false) :
    ∃ p, Dm m D out a p ∧ vl D y (rdw D out p) = false ∧
      (p = none ∨ ∃ j b, p = some (j, b) ∧
        (vl D y (rdw D out (some (j, !b))) = true ∨ Dm m D out a (some (j, !b)))) := by
  rcases diffOut hWF x y hx hy a hag hle out hout h1 h0 with r | ⟨j, hj, hop, _, hc⟩
  · exact ⟨none, ⟨trivial, r⟩, h0, Or.inl rfl⟩
  · have hk : okp D (some (j, false)) := ⟨hj, by rw [getD_get D j hj]; exact hop⟩
    have hk' : okp D (some (j, true)) := ⟨hj, by rw [getD_get D j hj]; exact hop⟩
    rcases hc with ⟨r, hf, hm⟩ | ⟨r, hf, hm⟩
    · refine ⟨some (j, false), ⟨hk, by rw [rdw_f D out j hj]; exact r⟩,
        by rw [rdw_f D out j hj]; exact hf, Or.inr ⟨j, false, rfl, ?_⟩⟩
      show vl D y (rdw D out (some (j, true))) = true ∨ Dm m D out a (some (j, true))
      rcases hm with h | h
      · exact Or.inl (by rw [rdw_t D out j hj]; exact h)
      · exact Or.inr ⟨hk', by rw [rdw_t D out j hj]; exact h⟩
    · refine ⟨some (j, true), ⟨hk', by rw [rdw_t D out j hj]; exact r⟩,
        by rw [rdw_t D out j hj]; exact hf, Or.inr ⟨j, true, rfl, ?_⟩⟩
      show vl D y (rdw D out (some (j, false))) = true ∨ Dm m D out a (some (j, false))
      rcases hm with h | h
      · exact Or.inl (by rw [rdw_f D out j hj]; exact h)
      · exact Or.inr ⟨hk, by rw [rdw_f D out j hj]; exact h⟩

def inp (n : ℕ) (f : ℕ → Bool) : List Bool := (List.range (n + n)).map f

theorem inp_len (n : ℕ) (f : ℕ → Bool) : (inp n f).length = n + n := by simp [inp]

theorem inp_get (n : ℕ) (f : ℕ → Bool) (i : ℕ) :
    (inp n f).getD i false = (decide (i < n + n) && f i) := by
  unfold inp
  by_cases h : i < n + n
  · simp [List.getD_eq_getElem?_getD, h]
  · rw [List.getD_eq_default _ _ (by simp; omega)]
    simp [h]

theorem one_len {n : ℕ} (u v : Fin n) : (oneEach u v).length = n + n := by simp [oneEach]

theorem one_get {n : ℕ} (u v : Fin n) (i : ℕ) :
    (oneEach u v).getD i false = decide (i = u.val ∨ i = n + v.val) := by
  have hu := u.isLt
  have hv := v.isLt
  by_cases h1 : i < n
  · rw [xval u v i h1]
    have : i ≠ n + v.val := by omega
    simp [this]
  · by_cases h2 : i < n + n
    · obtain ⟨b, rfl⟩ : ∃ b, i = n + b := ⟨i - n, by omega⟩
      rw [yval u v b (by omega)]
      have : n + b ≠ u.val := by omega
      simp [this]
    · rw [List.getD_eq_default _ _ (by rw [one_len]; omega)]
      have e1 : i ≠ u.val := by omega
      have e2 : i ≠ n + v.val := by omega
      simp [e1, e2]

def RepD {n : ℕ} (A : Fin n → Fin n → Bool) (D : BDag) (out : ℕ) : Prop :=
  WellFormed (n + n) D ∧ out < n + n + D.length ∧ ∀ u v, vl D (oneEach u v) out = A u v

theorem subsume {n : ℕ} {D : BDag} (hWF : WellFormed (n + n) D) (out : ℕ)
    (hout : out < n + n + D.length) (a a' : ℕ) (ha' : a' < n + n)
    (hsub : ∀ p, Dm (n + n) D out a p → Dm (n + n) D out a' p)
    (f : ℕ → Bool) (hfa' : f a' = true)
    (h1 : vl D (inp n (fun i => f i || decide (i = a))) out = true) :
    vl D (inp n f) out = true := by
  cases h0 : vl D (inp n f) out with
  | true => rfl
  | false =>
    exfalso
    obtain ⟨p, hp, hpf, _⟩ := diffPos hWF (inp n (fun i => f i || decide (i = a))) (inp n f)
      (inp_len _ _) (inp_len _ _) a
      (by intro i hi hne; rw [inp_get, inp_get]; simp [hne])
      (by intro i h; rw [inp_get] at h ⊢; simp only [Bool.and_eq_true, Bool.or_eq_true] at h ⊢
          exact ⟨h.1, Or.inl h.2⟩)
      out hout h1 h0
    have hr := (hsub p hp).2
    have hv : vl D (inp n f) a' = true := by
      rw [vl_in D _ (inp_len _ _) a' ha', inp_get]
      simp [ha', hfa']
    rw [reach_true hWF (inp n f) (inp_len _ _) hr hv] at hpf
    exact Bool.noConfusion hpf

theorem antiRow {n : ℕ} {A : Fin n → Fin n → Bool} {D : BDag} {out : ℕ} (hR : RepD A D out)
    (u u' : Fin n) (hsub : ∀ p, Dm (n + n) D out u.val p → Dm (n + n) D out u'.val p)
    (c : Fin n) (hA : A u c = true) : A u' c = true := by
  obtain ⟨hWF, hout, hrep⟩ := hR
  have h1 : vl D (inp n (fun i => (decide (i = u'.val ∨ i = n + c.val)) || decide (i = u.val))) out
      = true := by
    apply vl_mono D (oneEach u c) _ (by rw [one_len, inp_len]) _ out (by rw [hrep]; exact hA)
    intro i h
    rw [one_get] at h
    rw [inp_get]
    have hu := u.isLt
    have hc := c.isLt
    simp only [decide_eq_true_eq] at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    rcases h with h | h
    · exact ⟨by omega, Or.inr h⟩
    · exact ⟨by omega, Or.inl (Or.inr h)⟩
  have h2 := subsume hWF out hout u.val u'.val (by have := u'.isLt; omega) hsub
    (fun i => decide (i = u'.val ∨ i = n + c.val)) (by simp) h1
  rw [← hrep u' c]
  rw [vl_congr D (oneEach u' c) (inp n (fun i => decide (i = u'.val ∨ i = n + c.val)))
    (by rw [one_len, inp_len]) _ out]
  · exact h2
  · intro i
    rw [one_get, inp_get]
    have hu := u'.isLt
    have hc := c.isLt
    by_cases hi : i < n + n
    · simp [hi]
    · have e1 : i ≠ u'.val := by omega
      have e2 : i ≠ n + c.val := by omega
      simp [hi, e1, e2]

theorem antiCol {n : ℕ} {A : Fin n → Fin n → Bool} {D : BDag} {out : ℕ} (hR : RepD A D out)
    (v v' : Fin n)
    (hsub : ∀ p, Dm (n + n) D out (n + v.val) p → Dm (n + n) D out (n + v'.val) p)
    (r : Fin n) (hA : A r v = true) : A r v' = true := by
  obtain ⟨hWF, hout, hrep⟩ := hR
  have h1 : vl D (inp n (fun i => (decide (i = r.val ∨ i = n + v'.val)) ||
      decide (i = n + v.val))) out = true := by
    apply vl_mono D (oneEach r v) _ (by rw [one_len, inp_len]) _ out (by rw [hrep]; exact hA)
    intro i h
    rw [one_get] at h
    rw [inp_get]
    have hu := r.isLt
    have hc := v.isLt
    simp only [decide_eq_true_eq] at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    rcases h with h | h
    · exact ⟨by omega, Or.inl (Or.inl h)⟩
    · exact ⟨by omega, Or.inr h⟩
  have h2 := subsume hWF out hout (n + v.val) (n + v'.val) (by have := v'.isLt; omega) hsub
    (fun i => decide (i = r.val ∨ i = n + v'.val)) (by simp) h1
  rw [← hrep r v']
  rw [vl_congr D (oneEach r v') (inp n (fun i => decide (i = r.val ∨ i = n + v'.val)))
    (by rw [one_len, inp_len]) _ out]
  · exact h2
  · intro i
    rw [one_get, inp_get]
    have hu := r.isLt
    have hc := v'.isLt
    by_cases hi : i < n + n
    · simp [hi]
    · have e1 : i ≠ r.val := by omega
      have e2 : i ≠ n + v'.val := by omega
      simp [hi, e1, e2]

theorem one_inp {n : ℕ} (D : BDag) (u v : Fin n) (w : ℕ) :
    vl D (oneEach u v) w = vl D (inp n (fun i => decide (i = u.val ∨ i = n + v.val))) w := by
  apply vl_congr D _ _ (by rw [one_len, inp_len])
  intro i
  rw [one_get, inp_get]
  have hu := u.isLt
  have hc := v.isLt
  by_cases hi : i < n + n
  · simp [hi]
  · have e1 : i ≠ u.val := by omega
    have e2 : i ≠ n + v.val := by omega
    simp [hi, e1, e2]

theorem inp_mono (n : ℕ) (D : BDag) (f g : ℕ → Bool) (h : ∀ i, f i = true → g i = true) (w : ℕ)
    (hv : vl D (inp n f) w = true) : vl D (inp n g) w = true := by
  apply vl_mono D (inp n f) (inp n g) (by rw [inp_len, inp_len]) _ w hv
  intro i hi
  rw [inp_get] at hi ⊢
  simp only [Bool.and_eq_true] at hi ⊢
  exact ⟨hi.1, h i hi.2⟩

theorem noOutRow {n : ℕ} {A : Fin n → Fin n → Bool} {D : BDag} {out : ℕ} (hR : RepD A D out)
    (hr : ∀ u u' : Fin n, (∀ c, A u c = true → A u' c = true) → u = u')
    (u u1 : Fin n) (hne : u1 ≠ u) : ¬ Reach (n + n) D u.val out := by
  intro h
  obtain ⟨hWF, hout, hrep⟩ := hR
  apply hne
  apply hr u1 u
  intro c _
  rw [← hrep u c]
  apply reach_true hWF (oneEach u c) (one_len u c) h
  rw [vl_in D _ (one_len u c) u.val (by have := u.isLt; omega), one_get]
  simp

theorem noOutCol {n : ℕ} {A : Fin n → Fin n → Bool} {D : BDag} {out : ℕ} (hR : RepD A D out)
    (hc : ∀ v v' : Fin n, (∀ r, A r v = true → A r v' = true) → v = v')
    (v v1 : Fin n) (hne : v1 ≠ v) : ¬ Reach (n + n) D (n + v.val) out := by
  intro h
  obtain ⟨hWF, hout, hrep⟩ := hR
  apply hne
  apply hc v1 v
  intro r _
  rw [← hrep r v]
  apply reach_true hWF (oneEach r v) (one_len r v) h
  rw [vl_in D _ (one_len r v) (n + v.val) (by have := v.isLt; omega), one_get]
  simp

theorem adj {n : ℕ} {A : Fin n → Fin n → Bool} {D : BDag} {out : ℕ} (hR : RepD A D out)
    (hr : ∀ u u' : Fin n, (∀ c, A u c = true → A u' c = true) → u = u')
    (hc : ∀ v v' : Fin n, (∀ r, A r v = true → A r v' = true) → v = v')
    (u v v2 u1 : Fin n) (hv : v2 ≠ v) (hu1 : u1 ≠ u) (hA : A u v = true) (hA2 : A u v2 = true)
    (q1 q2 : Option (ℕ × Bool))
    (h1 : ∀ p, Dm (n + n) D out u.val p → p = q1)
    (h2 : ∀ p, Dm (n + n) D out (n + v.val) p → p = q2) : False := by
  have hR' := hR
  obtain ⟨hWF, hout, hrep⟩ := hR
  have hul := u.isLt
  have colF : ∀ w w' : Fin n, w' ≠ w →
      vl D (inp n (fun i => decide (i = n + w.val))) out = false := by
    intro w w' hne
    cases hcase : vl D (inp n (fun i => decide (i = n + w.val))) out with
    | false => rfl
    | true =>
      exfalso
      apply hne
      apply hc w' w
      intro r _
      rw [← hrep r w, one_inp]
      apply inp_mono n D _ _ _ out hcase
      intro i hi
      simp only [decide_eq_true_eq] at hi ⊢
      exact Or.inr hi
  have stepU : ∀ w w' : Fin n, w' ≠ w → A u w = true →
      ∃ j b, q1 = some (j, b) ∧ okp D (some (j, b)) ∧
        vl D (inp n (fun i => decide (i = n + w.val))) (rdw D out (some (j, !b))) = true := by
    intro w w' hne hAw
    have hx1 : vl D (inp n (fun i => decide (i = n + w.val) || decide (i = u.val))) out = true := by
      have h := hrep u w
      rw [hAw, one_inp] at h
      apply inp_mono n D _ _ _ out h
      intro i hi
      simp only [decide_eq_true_eq] at hi
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      rcases hi with hi | hi
      · exact Or.inr hi
      · exact Or.inl hi
    obtain ⟨p, hp, _, halt⟩ := diffPos hWF _ (inp n (fun i => decide (i = n + w.val)))
      (inp_len _ _) (inp_len _ _) u.val
      (by intro i hi hne'; rw [inp_get, inp_get]; simp [hne'])
      (by intro i h; rw [inp_get] at h ⊢; simp only [Bool.and_eq_true, Bool.or_eq_true] at h ⊢
          exact ⟨h.1, Or.inl h.2⟩)
      out hout hx1 (colF w w' hne)
    have hpq := h1 p hp
    rcases halt with hn | ⟨j, b, hjb, hm⟩
    · subst hn
      exact absurd hp.2 (noOutRow hR' hr u u1 hu1)
    · refine ⟨j, b, by rw [← hpq, hjb], by rw [← hjb]; exact hp.1, ?_⟩
      rcases hm with h | h
      · exact h
      · exfalso
        have e := h1 _ h
        rw [← hpq, hjb] at e
        cases b <;> simp at e
  obtain ⟨j, b, hq1, hok, hT1⟩ := stepU v2 v (Ne.symm hv) hA2
  obtain ⟨j', b', hq1', _, hT2'⟩ := stepU v v2 hv hA
  have hjj : (j', b') = (j, b) := by
    rw [hq1] at hq1'
    exact (Option.some.inj hq1').symm
  have hT2 : vl D (inp n (fun i => decide (i = n + v.val))) (rdw D out (some (j, !b))) = true := by
    have e1 : j' = j := congrArg Prod.fst hjj
    have e2 : b' = b := congrArg Prod.snd hjj
    rw [e1, e2] at hT2'
    exact hT2'
  have hj : j < D.length := hok.1
  have hand : (D[j]).1 = true := by
    have := hok.2
    rw [getD_get D j hj] at this
    exact this
  obtain ⟨hw1, hw2, _⟩ := hWF j hj
  have htlt : rdw D out (some (j, !b)) < n + n + D.length := by
    cases b
    · show rdw D out (some (j, true)) < _
      rw [rdw_t D out j hj]; omega
    · show rdw D out (some (j, false)) < _
      rw [rdw_f D out j hj]; omega
  have hreach : Reach (n + n) D (n + v.val) (rdw D out (some (j, !b))) := by
    apply alone hWF (inp n (fun i => decide (i = n + v.val))) (inp_len _ _) (n + v.val) _ _ _ htlt hT2
    · intro i hi hget
      rw [inp_get] at hget
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hget
      exact hget.2
    · intro j0 hj0 hop0 hboth
      have ea := h2 (some (j0, false)) ⟨⟨hj0, by rw [getD_get D j0 hj0]; exact hop0⟩,
        by rw [rdw_f D out j0 hj0]; exact hboth.1⟩
      have eb := h2 (some (j0, true)) ⟨⟨hj0, by rw [getD_get D j0 hj0]; exact hop0⟩,
        by rw [rdw_t D out j0 hj0]; exact hboth.2⟩
      rw [← eb] at ea
      simp at ea
  have hok2 : okp D (some (j, !b)) := ⟨hj, hok.2⟩
  have hq2 : q2 = some (j, !b) := (h2 (some (j, !b)) ⟨hok2, hreach⟩).symm
  apply hv
  apply (hc v v2 _).symm
  intro r hAr
  cases hcase : A r v2 with
  | true => rfl
  | false =>
    exfalso
    have hy0 : vl D (inp n (fun i => decide (i = r.val ∨ i = n + v2.val))) out = false := by
      rw [← one_inp, hrep, hcase]
    have hx1 : vl D (inp n (fun i => decide (i = r.val ∨ i = n + v2.val) ||
        decide (i = n + v.val))) out = true := by
      have h := hrep r v
      rw [hAr, one_inp] at h
      apply inp_mono n D _ _ _ out h
      intro i hi
      simp only [decide_eq_true_eq] at hi
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      rcases hi with hi | hi
      · exact Or.inl (Or.inl hi)
      · exact Or.inr hi
    obtain ⟨p, hp, hpf, _⟩ := diffPos hWF _ (inp n (fun i => decide (i = r.val ∨ i = n + v2.val)))
      (inp_len _ _) (inp_len _ _) (n + v.val)
      (by intro i hi hne'; rw [inp_get, inp_get]; simp [hne'])
      (by intro i h; rw [inp_get] at h ⊢; simp only [Bool.and_eq_true, Bool.or_eq_true] at h ⊢
          exact ⟨h.1, Or.inl h.2⟩)
      out hout hx1 hy0
    rw [h2 p hp, hq2] at hpf
    have ht : vl D (inp n (fun i => decide (i = r.val ∨ i = n + v2.val)))
        (rdw D out (some (j, !b))) = true := by
      apply inp_mono n D _ _ _ _ hT1
      intro i hi
      simp only [decide_eq_true_eq] at hi ⊢
      exact Or.inr hi
    rw [ht] at hpf
    exact Bool.noConfusion hpf

theorem fan_one (D : BDag) (w j : ℕ) (hj : j < D.length)
    (h : (D[j]).2.1 = w ∨ (D[j]).2.2 = w) : 1 ≤ fanout D w := by
  unfold fanout
  apply Finset.card_pos.mpr
  refine ⟨j, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_range, hj, ↓reduceDIte, true_and]
  exact h

theorem fan_two (D : BDag) (w j1 j2 : ℕ) (hj1 : j1 < D.length) (hj2 : j2 < D.length)
    (hne : j1 ≠ j2) (h1 : (D[j1]).2.1 = w ∨ (D[j1]).2.2 = w)
    (h2 : (D[j2]).2.1 = w ∨ (D[j2]).2.2 = w) : 2 ≤ fanout D w := by
  unfold fanout
  apply Finset.one_lt_card.mpr
  refine ⟨j1, ?_, j2, ?_, hne⟩
  · simp only [Finset.mem_filter, Finset.mem_range, hj1, ↓reduceDIte, true_and]
    exact h1
  · simp only [Finset.mem_filter, Finset.mem_range, hj2, ↓reduceDIte, true_and]
    exact h2

def IsMin {n : ℕ} (A : Fin n → Fin n → Bool) (D : BDag) (out : ℕ) : Prop :=
  RepD A D out ∧ ∀ D' out', RepD A D' out' → D.length ≤ D'.length

theorem minLast {n : ℕ} {A : Fin n → Fin n → Bool} {D : BDag} {out : ℕ} (hM : IsMin A D out)
    (hge : n + n ≤ out) : out + 1 = n + n + D.length ∧ fanout D out = 0 := by
  obtain ⟨⟨hWF, hlt, hrep⟩, hmin⟩ := hM
  have hlast : out + 1 = n + n + D.length := by
    by_contra hne_last
    have hklt : out - (n + n) + 1 < D.length := by omega
    have hWF' : WellFormed (n + n) (D.take (out - (n + n) + 1)) := fun j hj => by
      have hj' : j < D.length := by simp only [List.length_take] at hj; omega
      have h := hWF j hj'
      simpa [List.getElem_take] using h
    have hR' : RepD A (D.take (out - (n + n) + 1)) out := by
      refine ⟨hWF', by simp only [List.length_take]; omega, fun u v => ?_⟩
      have h1 : D = D.take (out - (n + n) + 1) ++ D.drop (out - (n + n) + 1) :=
        (List.take_append_drop _ D).symm
      have hlen : (evalBDag (D.take (out - (n + n) + 1)) (oneEach u v)).length =
          n + n + (out - (n + n) + 1) := by
        rw [evalBDag_length, one_len, List.length_take_of_le (Nat.le_of_lt hklt)]
      have heq := hrep u v
      unfold vl at heq ⊢
      conv_lhs at heq => rw [h1]
      rw [evalBDag_append, evalBDag_getD_lt _ _ out (by rw [hlen]; omega)] at heq
      exact heq
    have := hmin _ out hR'
    simp only [List.length_take] at this
    omega
  refine ⟨hlast, ?_⟩
  by_contra hf
  have hpos : 0 < fanout D out := Nat.pos_of_ne_zero hf
  unfold fanout at hpos
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_filter, Finset.mem_range] at hj
  obtain ⟨hjl, hrd⟩ := hj
  simp only [hjl, ↓reduceDIte] at hrd
  obtain ⟨ha, hb, _⟩ := hWF j hjl
  rcases hrd with e | e <;> omega

theorem minLive {n : ℕ} {A : Fin n → Fin n → Bool} {D : BDag} {out : ℕ} (hM : IsMin A D out)
    (j : ℕ) (hj : j < D.length) (hne : n + n + j ≠ out) : 1 ≤ fanout D (n + n + j) := by
  by_contra h0
  have hdead : fanout D (n + n + j) = 0 := by omega
  obtain ⟨⟨hWF, hlt, hrep⟩, hmin⟩ := hM
  obtain ⟨hWF', hlen', hev'⟩ := eraseGate_spec (n + n) D hWF j hj hdead
  have hR' : RepD A (eraseGate (n + n) D j) (shiftW (n + n + j) out) := by
    refine ⟨hWF', ?_, fun u v => ?_⟩
    · rw [hlen']; simp only [shiftW]; split_ifs <;> omega
    · have := hev' (oneEach u v) (one_len u v) out hlt hne.symm
      unfold vl
      rw [this]
      exact hrep u v
  have := hmin _ _ hR'
  omega

theorem chain {m : ℕ} {D : BDag} {out : ℕ} (hWF : WellFormed m D)
    (hf0 : fanout D out = 0) :
    ∀ d w, m + D.length - w = d → w < m + D.length →
      (∃ p1 p2, p1 ≠ p2 ∧ Dm m D out w p1 ∧ Dm m D out w p2) →
      ∃ w', w' < m + D.length ∧ 2 ≤ fanout D w' ∧ ∀ p, Dm m D out w' p ↔ Dm m D out w p := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro w hd hw ⟨p1, p2, hne, hp1, hp2⟩
    by_cases hf : 2 ≤ fanout D w
    · exact ⟨w, hw, hf, fun p => Iff.rfl⟩
    · have noRd : ∀ j, ∀ hj : j < D.length, ¬ ((D[j]).2.1 = out ∨ (D[j]).2.2 = out) := by
        intro j hj h
        have := fan_one D out j hj h
        omega
      have cls : ∀ p, Dm m D out w p → (p = none ∧ w = out) ∨
          ∃ j, ∃ hj : j < D.length, ((D[j]).2.1 = w ∨ (D[j]).2.2 = w) ∧
            (((D[j]).1 = true ∧ ∃ b, p = some (j, b) ∧ rdw D out p = w) ∨
              ((D[j]).1 = false ∧ Reach m D (m + j) (rdw D out p))) := by
        intro p hp
        rcases reach_first hp.2 with e | ⟨j, hj, hor, hrd, hr⟩
        · cases p with
          | none => exact Or.inl ⟨rfl, e.symm⟩
          | some jb =>
            obtain ⟨j, b⟩ := jb
            have hj : j < D.length := hp.1.1
            have hand : (D[j]).1 = true := by
              have := hp.1.2
              rw [getD_get D j hj] at this
              exact this
            refine Or.inr ⟨j, hj, ?_, Or.inl ⟨hand, b, rfl, e⟩⟩
            cases b
            · rw [rdw_f D out j hj] at e; exact Or.inl e
            · rw [rdw_t D out j hj] at e; exact Or.inr e
        · exact Or.inr ⟨j, hj, hrd, Or.inr ⟨hor, hr⟩⟩
      have notOut : w ≠ out := by
        intro hwo
        have allNone : ∀ p, Dm m D out w p → p = none := by
          intro p hp
          rcases cls p hp with ⟨e, _⟩ | ⟨j, hj, hrd, _⟩
          · exact e
          · rw [hwo] at hrd
            exact absurd hrd (noRd j hj)
        exact hne ((allNone p1 hp1).trans (allNone p2 hp2).symm)
      have rd : ∀ p, Dm m D out w p →
          ∃ j, ∃ hj : j < D.length, ((D[j]).2.1 = w ∨ (D[j]).2.2 = w) ∧
            (((D[j]).1 = true ∧ ∃ b, p = some (j, b) ∧ rdw D out p = w) ∨
              ((D[j]).1 = false ∧ Reach m D (m + j) (rdw D out p))) := by
        intro p hp
        rcases cls p hp with ⟨_, e⟩ | h
        · exact absurd e notOut
        · exact h
      obtain ⟨j1, hj1, hrd1, hk1⟩ := rd p1 hp1
      have uniq : ∀ j, ∀ hj : j < D.length, ((D[j]).2.1 = w ∨ (D[j]).2.2 = w) → j = j1 := by
        intro j hj hrdj
        by_contra hjne
        exact hf (fan_two D w j j1 hj hj1 hjne hrdj hrd1)
      obtain ⟨hw1, hw2, hdist⟩ := hWF j1 hj1
      cases hop : (D[j1]).1 with
      | true =>
        exfalso
        rcases hk1 with ⟨_, b1, e1, r1⟩ | ⟨hfalse, _⟩
        · obtain ⟨j2, hj2, hrd2, hk2⟩ := rd p2 hp2
          have e := uniq j2 hj2 hrd2
          subst e
          rcases hk2 with ⟨_, b2, e2, r2⟩ | ⟨hfalse, _⟩
          · rw [e1] at r1
            rw [e2] at r2
            have hb : b1 ≠ b2 := by
              intro hb
              apply hne
              rw [e1, e2, hb]
            cases b1 <;> cases b2
            · exact hb rfl
            · rw [rdw_f D out j2 hj1] at r1
              rw [rdw_t D out j2 hj1] at r2
              exact hdist (r1.trans r2.symm)
            · rw [rdw_t D out j2 hj1] at r1
              rw [rdw_f D out j2 hj1] at r2
              exact hdist (r2.trans r1.symm)
            · exact hb rfl
          · rw [hop] at hfalse
            exact Bool.noConfusion hfalse
        · rw [hop] at hfalse
          exact Bool.noConfusion hfalse
      | false =>
        have hiff : ∀ p, Dm m D out w p ↔ Dm m D out (m + j1) p := by
          intro p
          constructor
          · intro hp
            obtain ⟨j, hj, hrdj, hk⟩ := rd p hp
            have e := uniq j hj hrdj
            subst e
            rcases hk with ⟨htrue, _⟩ | ⟨_, hr⟩
            · rw [hop] at htrue
              exact Bool.noConfusion htrue
            · exact ⟨hp.1, hr⟩
          · intro hp
            exact ⟨hp.1, reach_trans1 j1 hj1 hop hrd1 hp.2⟩
        have hwlt : w < m + j1 := by rcases hrd1 with e | e <;> omega
        obtain ⟨w', hw', hf', hi'⟩ := ih (m + D.length - (m + j1)) (by omega) (m + j1) rfl
          (by omega) ⟨p1, p2, hne, (hiff p1).1 hp1, (hiff p2).1 hp2⟩
        exact ⟨w', hw', hf', fun p => (hi' p).trans (hiff p).symm⟩

theorem single {m : ℕ} {D : BDag} {out a : ℕ}
    (h : ¬ ∃ p1 p2, p1 ≠ p2 ∧ Dm m D out a p1 ∧ Dm m D out a p2) :
    ∃ q, ∀ p, Dm m D out a p → p = q := by
  classical
  by_cases he : ∃ q, Dm m D out a q
  · obtain ⟨q, hq⟩ := he
    refine ⟨q, fun p hp => ?_⟩
    by_contra hne
    exact h ⟨p, q, hne, hp, hq⟩
  · exact ⟨none, fun p hp => absurd ⟨p, hp⟩ he⟩

theorem fanBound {m : ℕ} {D : BDag} {out : ℕ} (hWF : WellFormed m D) (hout : out < m + D.length)
    (hpos : ∀ w, w < m + D.length → w ≠ out → 1 ≤ fanout D w) :
    ((Finset.range (m + D.length)).filter (fun w => 2 ≤ fanout D w)).card + (m + D.length - 1)
      ≤ 2 * D.length := by
  have hsum := sum_fanout m D hWF
  have h1 : ∑ w ∈ Finset.range (m + D.length),
      ((if 2 ≤ fanout D w then 1 else 0) + (if w ≠ out then 1 else 0)) ≤
      ∑ w ∈ Finset.range (m + D.length), fanout D w := by
    apply Finset.sum_le_sum
    intro w hw
    rw [Finset.mem_range] at hw
    by_cases ho : w = out
    · split_ifs <;> omega
    · have := hpos w hw ho
      split_ifs <;> omega
  rw [Finset.sum_add_distrib, ← Finset.card_filter, ← Finset.card_filter, hsum] at h1
  have h2 : ((Finset.range (m + D.length)).filter (fun w => w ≠ out)).card = m + D.length - 1 := by
    rw [Finset.filter_ne' (Finset.range (m + D.length)) out,
      Finset.card_erase_of_mem (Finset.mem_range.mpr hout), Finset.card_range]
  rw [h2] at h1
  exact h1

def NS (m : ℕ) (D : BDag) (out a : ℕ) : Prop :=
  ∃ p1 p2, p1 ≠ p2 ∧ Dm m D out a p1 ∧ Dm m D out a p2

theorem coreCover {n : ℕ} (A : Fin n → Fin n → Bool) (hn2 : 2 ≤ n)
    (hr : ∀ u u' : Fin n, (∀ c, A u c = true → A u' c = true) → u = u')
    (hc : ∀ v v' : Fin n, (∀ r, A r v = true → A r v' = true) → v = v')
    (h2 : ∀ u v, A u v = true → ∃ v2, v2 ≠ v ∧ A u v2 = true)
    (D : BDag) (out : ℕ) (hM : IsMin A D out) :
    ∃ R C : Finset (Fin n), (∀ u v, A u v = true → u ∈ R ∨ v ∈ C) ∧
      n + n + R.card ≤ D.length + 1 ∧ n + n + C.card ≤ D.length + 1 := by
  classical
  have hR := hM.1
  obtain ⟨hWF, hout, hrep⟩ := hM.1
  have other : ∀ x : Fin n, ∃ x1 : Fin n, x1 ≠ x := by
    intro x
    by_cases hx : x.val = 0
    · refine ⟨⟨1, by omega⟩, ?_⟩
      intro h
      have := congrArg Fin.val h
      simp only at this
      omega
    · refine ⟨⟨0, by omega⟩, ?_⟩
      intro h
      have := congrArg Fin.val h
      simp only at this
      omega
  have hge : n + n ≤ out := by
    by_contra hlt
    by_cases h1 : out < n
    · obtain ⟨u1, hu1⟩ := other ⟨out, h1⟩
      exact noOutRow hR hr ⟨out, h1⟩ u1 hu1 (Reach.refl _)
    · obtain ⟨v1, hv1⟩ := other ⟨out - n, by omega⟩
      apply noOutCol hR hc ⟨out - n, by omega⟩ v1 hv1
      have e : n + (out - n) = out := by omega
      show Reach (n + n) D (n + (out - n)) out
      rw [e]
      exact Reach.refl _
  obtain ⟨hlast, hf0⟩ := minLast hM hge
  have dmEmpty : ∀ a, a < n + n → fanout D a = 0 → ∀ p, ¬ Dm (n + n) D out a p := by
    intro a ha hfa p hp
    have noRd : ∀ j, ∀ hj : j < D.length, ¬ ((D[j]).2.1 = a ∨ (D[j]).2.2 = a) := by
      intro j hj h
      have := fan_one D a j hj h
      omega
    rcases reach_first hp.2 with e | ⟨j, hj, _, hrd, _⟩
    · cases p with
      | none =>
        have e' : out = a := e
        omega
      | some jb =>
        obtain ⟨j, b⟩ := jb
        have hj : j < D.length := hp.1.1
        cases b
        · rw [rdw_f D out j hj] at e; exact noRd j hj (Or.inl e)
        · rw [rdw_t D out j hj] at e; exact noRd j hj (Or.inr e)
    · exact noRd j hj hrd
  have hpos : ∀ w, w < n + n + D.length → w ≠ out → 1 ≤ fanout D w := by
    intro w hw hwo
    by_cases hwi : w < n + n
    · by_contra hz
      have hz' : fanout D w = 0 := by omega
      by_cases h1 : w < n
      · obtain ⟨u1, hu1⟩ := other ⟨w, h1⟩
        exact hu1 (hr ⟨w, h1⟩ u1 (fun c hA => antiRow hR ⟨w, h1⟩ u1
          (fun p hp => absurd hp (dmEmpty w hwi hz' p)) c hA)).symm
      · obtain ⟨v1, hv1⟩ := other ⟨w - n, by omega⟩
        have e : n + (w - n) = w := by omega
        exact hv1 (hc ⟨w - n, by omega⟩ v1 (fun r hA => antiCol hR ⟨w - n, by omega⟩ v1
          (fun p hp => by
            have hp' : Dm (n + n) D out (n + (w - n)) p := hp
            rw [e] at hp'
            exact absurd hp' (dmEmpty w hwi hz' p)) r hA)).symm
    · obtain ⟨j, rfl⟩ : ∃ j, w = n + n + j := ⟨w - (n + n), by omega⟩
      exact minLive hM j (by omega) hwo
  have hB := fanBound hWF hout hpos
  have hchain : ∀ a, a < n + n → NS (n + n) D out a →
      ∃ w', (w' < n + n + D.length ∧ 2 ≤ fanout D w') ∧
        ∀ p, Dm (n + n) D out w' p ↔ Dm (n + n) D out a p := by
    intro a ha h
    obtain ⟨w', h1, h2', h3⟩ := chain hWF hf0 _ a rfl (by omega) h
    exact ⟨w', ⟨h1, h2'⟩, h3⟩
  have hchR : ∀ u : Fin n, NS (n + n) D out u.val →
      ∃ w', (w' < n + n + D.length ∧ 2 ≤ fanout D w') ∧
        ∀ p, Dm (n + n) D out w' p ↔ Dm (n + n) D out u.val p :=
    fun u h => hchain u.val (by have := u.isLt; omega) h
  have hchC : ∀ v : Fin n, NS (n + n) D out (n + v.val) →
      ∃ w', (w' < n + n + D.length ∧ 2 ≤ fanout D w') ∧
        ∀ p, Dm (n + n) D out w' p ↔ Dm (n + n) D out (n + v.val) p :=
    fun v h => hchain (n + v.val) (by have := v.isLt; omega) h
  choose! gR hgR using hchR
  choose! gC hgC using hchC
  have hrows : (Finset.univ.filter (fun u : Fin n => NS (n + n) D out u.val)).card ≤
      ((Finset.range (n + n + D.length)).filter (fun w => 2 ≤ fanout D w)).card := by
    apply Finset.card_le_card_of_injOn gR
    · intro u hu
      have hu' : NS (n + n) D out u.val := by simpa using hu
      have := (hgR u hu').1
      simpa using this
    · intro u hu u' hu' he
      have h1 : NS (n + n) D out u.val := by simpa using hu
      have h1' : NS (n + n) D out u'.val := by simpa using hu'
      have s1 := (hgR u h1).2
      have s2 := (hgR u' h1').2
      rw [he] at s1
      exact hr u u' (fun c hA => antiRow hR u u' (fun p hp => (s2 p).1 ((s1 p).2 hp)) c hA)
  have hcols : (Finset.univ.filter (fun v : Fin n => NS (n + n) D out (n + v.val))).card ≤
      ((Finset.range (n + n + D.length)).filter (fun w => 2 ≤ fanout D w)).card := by
    apply Finset.card_le_card_of_injOn gC
    · intro v hv
      have hv' : NS (n + n) D out (n + v.val) := by simpa using hv
      have := (hgC v hv').1
      simpa using this
    · intro v hv v' hv' he
      have h1 : NS (n + n) D out (n + v.val) := by simpa using hv
      have h1' : NS (n + n) D out (n + v'.val) := by simpa using hv'
      have s1 := (hgC v h1).2
      have s2 := (hgC v' h1').2
      rw [he] at s1
      exact hc v v' (fun r hA => antiCol hR v v' (fun p hp => (s2 p).1 ((s1 p).2 hp)) r hA)
  have hdich : ∀ u v : Fin n, A u v = true →
      NS (n + n) D out u.val ∨ NS (n + n) D out (n + v.val) := by
    intro u v hA
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨q1, hq1⟩ := single hcon.1
    obtain ⟨q2, hq2⟩ := single hcon.2
    obtain ⟨v2, hv2, hA2⟩ := h2 u v hA
    obtain ⟨u1, hu1⟩ := other u
    exact adj hR hr hc u v v2 u1 hv2 hu1 hA hA2 q1 q2 hq1 hq2
  refine ⟨Finset.univ.filter (fun u : Fin n => NS (n + n) D out u.val),
    Finset.univ.filter (fun v : Fin n => NS (n + n) D out (n + v.val)), ?_, by omega, by omega⟩
  intro u v hA
  rw [Finset.mem_filter, Finset.mem_filter]
  rcases hdich u v hA with h | h
  · exact Or.inl ⟨Finset.mem_univ _, h⟩
  · exact Or.inr ⟨Finset.mem_univ _, h⟩

theorem coverG {n : ℕ} (A : Fin n → Fin n → Bool) (hn2 : 2 ≤ n)
    (hr : ∀ u u' : Fin n, (∀ c, A u c = true → A u' c = true) → u = u')
    (hc : ∀ v v' : Fin n, (∀ r, A r v = true → A r v' = true) → v = v')
    (h2 : ∀ u v, A u v = true → ∃ v2, v2 ≠ v ∧ A u v2 = true)
    (s : ℕ) (h : RepSizeAtMost A s) :
    ∃ R C : Finset (Fin n), (∀ u v, A u v = true → u ∈ R ∨ v ∈ C) ∧
      n + n + R.card ≤ s + 1 ∧ n + n + C.card ≤ s + 1 := by
  classical
  obtain ⟨C, hmono, hsz, hrepC⟩ := h
  obtain ⟨D, r, hWF, hDle, hrok, hev⟩ := compile_monotone2 (n + n) C hmono
  have hval : ∀ u v, evalRef (evalBDag D (oneEach u v)) r = A u v := by
    intro u v
    rw [hev _ (one_len u v)]
    exact hrepC u v
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
    intro h
    have := congrArg Fin.val h
    simp only at this
    omega
  cases hr' : r with
  | cFalse =>
    exfalso
    apply h01
    apply hr
    intro c hA
    have := hval ⟨0, by omega⟩ c
    rw [hr', hA] at this
    simp [evalRef] at this
  | cTrue =>
    exfalso
    apply h01
    apply hc
    intro r' _
    have := hval r' ⟨1, by omega⟩
    rw [hr'] at this
    simpa [evalRef] using this.symm
  | wire out =>
    rw [hr'] at hrok
    have hR : RepD A D out := by
      refine ⟨hWF, hrok, fun u v => ?_⟩
      have := hval u v
      rw [hr'] at this
      exact this
    have hex : ∃ k, ∃ D' out', RepD A D' out' ∧ D'.length = k := ⟨D.length, D, out, hR, rfl⟩
    obtain ⟨D0, out0, hR0, hlen0⟩ := Nat.find_spec hex
    have hmin : ∀ D' out', RepD A D' out' → D0.length ≤ D'.length := by
      intro D' out' hR'
      rw [hlen0]
      exact Nat.find_min' hex ⟨D', out', hR', rfl⟩
    obtain ⟨R, C', hcov, hRc, hCc⟩ := coreCover A hn2 hr hc h2 D0 out0 ⟨hR0, hmin⟩
    have h6 : D0.length ≤ D.length := hmin D out hR
    have h7 : C.gates.length ≤ s := hsz
    exact ⟨R, C', hcov, by omega, by omega⟩

theorem floorG {n : ℕ} (A : Fin n → Fin n → Bool)
    (hr : ∀ u u' : Fin n, (∀ c, A u c = true → A u' c = true) → u = u')
    (hc : ∀ v v' : Fin n, (∀ r, A r v = true → A r v' = true) → v = v')
    (h2 : ∀ u v, A u v = true → ∃ v2, v2 ≠ v ∧ A u v2 = true)
    (μ : Fin n → Fin n) (hμi : Function.Injective μ) (hμ : ∀ u, A u (μ u) = true)
    (s : ℕ) (h : RepSizeAtMost A s) : 5 * n ≤ 2 * s + 2 := by
  classical
  by_cases hn0 : n = 0
  · omega
  obtain ⟨v0', hv0', _⟩ := h2 ⟨0, by omega⟩ (μ ⟨0, by omega⟩) (hμ ⟨0, by omega⟩)
  have hn2 : 2 ≤ n := by
    by_contra hlt
    apply hv0'
    apply Fin.ext
    have h1 := v0'.isLt
    have h2' := (μ ⟨0, by omega⟩).isLt
    omega
  obtain ⟨R, C, hcov, hRc, hCc⟩ := coverG A hn2 hr hc h2 s h
  have hpre : (Finset.univ.filter (fun u : Fin n => μ u ∈ C)).card ≤ C.card := by
    apply Finset.card_le_card_of_injOn μ
    · intro u hu
      have hu' : μ u ∈ C := by simpa using hu
      simpa using hu'
    · intro u _ u' _ he
      exact hμi he
  have hsub : (Finset.univ : Finset (Fin n)) ⊆ R ∪ Finset.univ.filter (fun u : Fin n => μ u ∈ C) := by
    intro u _
    rw [Finset.mem_union, Finset.mem_filter]
    rcases hcov u (μ u) (hμ u) with h | h
    · exact Or.inl h
    · exact Or.inr ⟨Finset.mem_univ _, h⟩
  have h1 := Finset.card_le_card hsub
  have h2' := Finset.card_union_le R (Finset.univ.filter (fun u : Fin n => μ u ∈ C))
  rw [Finset.card_univ, Fintype.card_fin] at h1
  omega

theorem mdS (n x : ℕ) (hx : x < n) : (x + 1) % n = if x + 1 < n then x + 1 else 0 := by
  split_ifs with hc
  · exact Nat.mod_eq_of_lt hc
  · have e : x + 1 = n := by omega
    rw [e, Nat.mod_self]

theorem cycFloor (n s : ℕ) (h3 : 3 ≤ n)
    (h : RepSizeAtMost (fun u v : Fin n => decide (v.val = u.val ∨ v.val = (u.val + 1) % n)) s) :
    5 * n ≤ 2 * s + 1 := by
  have sx : ∀ x : Fin n, ∃ c : Fin n, c.val = if x.val + 1 < n then x.val + 1 else 0 := by
    intro x
    refine ⟨⟨if x.val + 1 < n then x.val + 1 else 0, ?_⟩, rfl⟩
    split_ifs <;> omega
  have px : ∀ x : Fin n, ∃ c : Fin n, c.val = if x.val = 0 then n - 1 else x.val - 1 := by
    intro x
    have := x.isLt
    refine ⟨⟨if x.val = 0 then n - 1 else x.val - 1, ?_⟩, rfl⟩
    split_ifs <;> omega
  classical
  have hrA : ∀ u u' : Fin n, (∀ c : Fin n, decide (c.val = u.val ∨ c.val = (u.val + 1) % n) = true →
      decide (c.val = u'.val ∨ c.val = (u'.val + 1) % n) = true) → u = u' := by
    intro u u' hsub
    obtain ⟨c1, hc1⟩ := sx u
    have eu := mdS n u.val u.isLt
    have eu' := mdS n u'.val u'.isLt
    have a1 := hsub u (by simp)
    have a2 := hsub c1 (by
      simp only [decide_eq_true_eq]
      rw [eu]
      exact Or.inr hc1)
    simp only [decide_eq_true_eq] at a1 a2
    rw [eu'] at a1 a2
    have hu := u.isLt
    have hu' := u'.isLt
    apply Fin.ext
    split_ifs at hc1 a1 a2 <;> omega
  have hcA : ∀ v v' : Fin n, (∀ r : Fin n, decide (v.val = r.val ∨ v.val = (r.val + 1) % n) = true →
      decide (v'.val = r.val ∨ v'.val = (r.val + 1) % n) = true) → v = v' := by
    intro v v' hsub
    obtain ⟨r1, hr1⟩ := px v
    have er := mdS n r1.val r1.isLt
    have ev := mdS n v.val v.isLt
    have a1 := hsub v (by simp)
    have a2 := hsub r1 (by
      simp only [decide_eq_true_eq]
      rw [er]
      have := v.isLt
      split_ifs at hr1 ⊢ <;> omega)
    simp only [decide_eq_true_eq] at a1 a2
    rw [ev] at a1
    rw [er] at a2
    have hv := v.isLt
    have hv' := v'.isLt
    apply Fin.ext
    split_ifs at hr1 a1 a2 <;> omega
  have h2A : ∀ u v : Fin n, decide (v.val = u.val ∨ v.val = (u.val + 1) % n) = true →
      ∃ v2 : Fin n, v2 ≠ v ∧ decide (v2.val = u.val ∨ v2.val = (u.val + 1) % n) = true := by
    intro u v hA
    simp only [decide_eq_true_eq] at hA
    obtain ⟨c1, hc1⟩ := sx u
    have eu := mdS n u.val u.isLt
    have hu := u.isLt
    by_cases hvu : v.val = u.val
    · refine ⟨c1, ?_, ?_⟩
      · intro h
        have := congrArg Fin.val h
        split_ifs at hc1 <;> omega
      · simp only [decide_eq_true_eq]
        rw [eu]
        exact Or.inr hc1
    · refine ⟨u, ?_, by simp⟩
      intro h
      exact hvu (congrArg Fin.val h).symm
  obtain ⟨R, C, hcov, hRc, hCc⟩ := coverG
    (fun u v : Fin n => decide (v.val = u.val ∨ v.val = (u.val + 1) % n)) (by omega) hrA hcA h2A s h
  by_contra hlt
  have hsubC : Finset.univ \ R ⊆ C := by
    intro u hu
    rw [Finset.mem_sdiff] at hu
    rcases hcov u u (by simp) with h' | h'
    · exact absurd h' hu.2
    · exact h'
  have hcardc : (Finset.univ \ R).card = n - R.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ R), Finset.card_univ, Fintype.card_fin]
  have hCeq : Finset.univ \ R = C := Finset.eq_of_subset_of_card_le hsubC (by omega)
  have hcl : ∀ u c : Fin n, u ∉ R → c.val = (if u.val + 1 < n then u.val + 1 else 0) → c ∉ R := by
    intro u c hu hcv
    have hA : decide (c.val = u.val ∨ c.val = (u.val + 1) % n) = true := by
      simp only [decide_eq_true_eq]
      rw [mdS n u.val u.isLt]
      exact Or.inr hcv
    rcases hcov u c hA with h' | h'
    · exact absurd h' hu
    · rw [← hCeq, Finset.mem_sdiff] at h'
      exact h'.2
  have hup : ∀ d (y : Fin n), y ∉ R → ∀ hd : y.val + d < n, (⟨y.val + d, hd⟩ : Fin n) ∉ R := by
    intro d
    induction d with
    | zero => intro y hy _; exact hy
    | succ d ih =>
      intro y hy hd
      exact hcl ⟨y.val + d, by omega⟩ ⟨y.val + (d + 1), hd⟩ (ih y hy (by omega)) (by
        show y.val + (d + 1) = if y.val + d + 1 < n then y.val + d + 1 else 0
        rw [ite_eq_left (by omega)]
        omega)
  have hex : ∃ x : Fin n, x ∉ R := by
    by_contra hne
    have hall : R = Finset.univ := by
      ext x
      simp only [Finset.mem_univ, iff_true]
      by_contra hx
      exact hne ⟨x, hx⟩
    rw [hall, Finset.card_univ, Fintype.card_fin] at hRc
    omega
  obtain ⟨x0, hx0⟩ := hex
  have hlastR : (⟨n - 1, by omega⟩ : Fin n) ∉ R := by
    have := hup (n - 1 - x0.val) x0 hx0 (by have := x0.isLt; omega)
    have e : x0.val + (n - 1 - x0.val) = n - 1 := by have := x0.isLt; omega
    simpa [e] using this
  have hzero : (⟨0, by omega⟩ : Fin n) ∉ R :=
    hcl ⟨n - 1, by omega⟩ ⟨0, by omega⟩ hlastR (by
      show 0 = if n - 1 + 1 < n then n - 1 + 1 else 0
      rw [ite_eq_right (by omega)])
  have hnone : ∀ y : Fin n, y ∉ R := by
    intro y
    have := hup y.val ⟨0, by omega⟩ hzero (by have := y.isLt; simp)
    simpa using this
  have hRe : R = ∅ := by
    ext x
    simp only [Finset.notMem_empty, iff_false]
    exact hnone x
  subst hRe
  rw [hCeq] at hcardc
  simp only [Finset.card_empty, Nat.sub_zero] at hcardc
  omega

theorem cycFloor2 (n s : ℕ) (h3 : 3 ≤ n) (h4 : n ≠ 4)
    (h : RepSizeAtMost
      (fun u v : Fin n => decide (v.val = (u.val + 1) % n ∨ u.val = (v.val + 1) % n)) s) :
    5 * n ≤ 2 * s + 2 := by
  have sx : ∀ x : Fin n, ∃ c : Fin n, c.val = if x.val + 1 < n then x.val + 1 else 0 := by
    intro x
    refine ⟨⟨if x.val + 1 < n then x.val + 1 else 0, ?_⟩, rfl⟩
    split_ifs <;> omega
  have px : ∀ x : Fin n, ∃ c : Fin n, c.val = if x.val = 0 then n - 1 else x.val - 1 := by
    intro x
    have := x.isLt
    refine ⟨⟨if x.val = 0 then n - 1 else x.val - 1, ?_⟩, rfl⟩
    split_ifs <;> omega
  obtain ⟨μ, hμ⟩ : ∃ μ : Fin n → Fin n,
      ∀ x, (μ x).val = if x.val + 1 < n then x.val + 1 else 0 := by
    choose μ hμ using sx
    exact ⟨μ, hμ⟩
  refine floorG _ ?_ ?_ ?_ μ ?_ ?_ s h
  · intro u u' hsub
    obtain ⟨c1, hc1⟩ := sx u
    obtain ⟨c2, hc2⟩ := px u
    have eu := mdS n u.val u.isLt
    have eu' := mdS n u'.val u'.isLt
    have e1 := mdS n c1.val c1.isLt
    have e2 := mdS n c2.val c2.isLt
    have hu := u.isLt
    have hu' := u'.isLt
    have a1 := hsub c1 (by
      simp only [decide_eq_true_eq]
      rw [eu]
      exact Or.inl hc1)
    have a2 := hsub c2 (by
      simp only [decide_eq_true_eq]
      rw [e2]
      right
      split_ifs at hc2 ⊢ <;> omega)
    simp only [decide_eq_true_eq] at a1 a2
    rw [eu', e1] at a1
    rw [eu', e2] at a2
    apply Fin.ext
    split_ifs at hc1 hc2 a1 a2 <;> omega
  · intro v v' hsub
    obtain ⟨r1, hr1⟩ := sx v
    obtain ⟨r2, hr2⟩ := px v
    have ev := mdS n v.val v.isLt
    have ev' := mdS n v'.val v'.isLt
    have e1 := mdS n r1.val r1.isLt
    have e2 := mdS n r2.val r2.isLt
    have hv := v.isLt
    have hv' := v'.isLt
    have a1 := hsub r1 (by
      simp only [decide_eq_true_eq]
      rw [ev]
      exact Or.inr hr1)
    have a2 := hsub r2 (by
      simp only [decide_eq_true_eq]
      rw [e2]
      left
      split_ifs at hr2 ⊢ <;> omega)
    simp only [decide_eq_true_eq] at a1 a2
    rw [ev', e1] at a1
    rw [ev', e2] at a2
    apply Fin.ext
    split_ifs at hr1 hr2 a1 a2 <;> omega
  · intro u v hA
    simp only [decide_eq_true_eq] at hA
    obtain ⟨c1, hc1⟩ := sx u
    obtain ⟨c2, hc2⟩ := px u
    have eu := mdS n u.val u.isLt
    have ev := mdS n v.val v.isLt
    have e2 := mdS n c2.val c2.isLt
    have hu := u.isLt
    have hv := v.isLt
    by_cases hvc : v.val = c1.val
    · refine ⟨c2, ?_, ?_⟩
      · intro h
        have := congrArg Fin.val h
        split_ifs at hc1 hc2 <;> omega
      · simp only [decide_eq_true_eq]
        rw [e2]
        right
        split_ifs at hc2 ⊢ <;> omega
    · refine ⟨c1, ?_, ?_⟩
      · intro h
        exact hvc (congrArg Fin.val h).symm
      · simp only [decide_eq_true_eq]
        rw [eu]
        exact Or.inl hc1
  · intro a b hab
    have h1 := hμ a
    have h2 := hμ b
    have ha := a.isLt
    have hb := b.isLt
    have := congrArg Fin.val hab
    apply Fin.ext
    split_ifs at h1 h2 <;> omega
  · intro u
    simp only [decide_eq_true_eq]
    rw [mdS n u.val u.isLt]
    exact Or.inl (hμ u)

theorem repMono {n m s t : ℕ} (A : Fin n → Fin m → Bool) (h : RepSizeAtMost A s) (hst : s ≤ t) :
    RepSizeAtMost A t := by
  obtain ⟨C, h1, h2, h3⟩ := h
  exact ⟨C, h1, by omega, h3⟩

end Cyc

namespace Cov
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def push (w : List Bool) (g : Gate) := w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def higher (k : ℕ) (g : Gate) : Gate := ⟨g.op, g.inputs.map (k + ·)⟩

lemma after (pre w : List Bool) (gs : List Gate) :
    (gs.map (higher pre.length)).foldl push (pre ++ w) = pre ++ gs.foldl push w := by
  induction gs generalizing w with
  | nil => rfl
  | cons g tail ih =>
    simp only [List.map_cons, List.foldl_cons]
    have h (i : ℕ) : (pre ++ w).getD (pre.length + i) false = w.getD i false := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append]
    have eq : push (pre ++ w) (higher pre.length g) = pre ++ push w g := by
      simp only [push, higher, List.map_map, Function.comp_def, h, List.append_assoc]
    rw [eq, ih]

def pairing {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) : Gate :=
  ⟨GateOp.or, [i.val, n + (p i).val]⟩

lemma earlier {n : ℕ} (p : Equiv.Perm (Fin n)) (u v : Fin n) (l : List (Fin n)) (extra : List Bool) :
    (l.map (pairing p)).foldl push (oneEach u v ++ extra) =
      oneEach u v ++ (extra ++ l.map fun i => decide (i = u ∨ i = p.symm v)) := by
  induction l generalizing extra with
  | nil => simp
  | cons i rest ih =>
    simp only [List.map_cons, List.foldl_cons]
    have val1 : (oneEach u v ++ extra).getD i.val false = decide (i = u) := by
      simp [oneEach, List.getD_eq_getElem?_getD, List.getElem?_append, i.isLt]
    have val2 : (oneEach u v ++ extra).getD (n + (p i).val) false = decide (p i = v) := by
      simp [oneEach, List.getD_eq_getElem?_getD, List.getElem?_append, (p i).isLt]
    have eq : push (oneEach u v ++ extra) (pairing p i) =
        oneEach u v ++ (extra ++ [decide (i = u ∨ i = p.symm v)]) := by
      simp only [push, pairing, List.map_cons, List.map_nil, GateOp.eval, List.any_cons, List.any_nil, id_eq, Bool.or_false, List.append_assoc, val1, val2]
      simp [Equiv.eq_symm_apply]
    rw [eq, ih]
    simp

def liftC {n : ℕ} (p : Equiv.Perm (Fin n)) (C : Circuit) : Circuit :=
  ⟨(List.finRange n).map (pairing p) ++ C.gates.map (higher (n+n)), n+n+C.output⟩

lemma liftEval {n : ℕ} (p : Equiv.Perm (Fin n)) (C : Circuit) (u v : Fin n) :
    (liftC p C).eval (oneEach u v) =
    C.eval (List.ofFn fun i : Fin n => decide (i = u ∨ i = p.symm v)) := by
  have h := earlier p u v (List.finRange n) []
  simp only [List.append_nil, List.nil_append] at h
  have hl : (oneEach u v).length = n+n := by simp [oneEach]
  change (((List.finRange n).map (pairing p) ++ C.gates.map (higher (n+n))).foldl push (oneEach u v)).getD (n+n+C.output) false = _
  rw [List.foldl_append, h, ← hl, after]
  rw [← List.ofFn_eq_map]
  simp [List.getD_eq_getElem?_getD, List.getElem?_append, Circuit.eval, Circuit.wires]
  rfl

lemma liftMono {n : ℕ} (p : Equiv.Perm (Fin n)) (C : Circuit) (hc : Monotone2 C) : Monotone2 (liftC p C) := by
  intro g hg
  rcases List.mem_append.mp hg with h | h
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
    simp [pairing]
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
    simpa [higher] using hc q hq

theorem cover : (∀ (n s : ℕ) (H : Fin n → Fin n → Bool) (π : Equiv.Perm (Fin n)), (∀ a b, H a b = H b a) → (∀ a, H a a = false) → (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ (∀ a : Fin n, C.eval (List.ofFn fun i : Fin n => decide (i = a)) = false) ∧ (∀ a b : Fin n, a ≠ b → C.eval (List.ofFn fun i : Fin n => decide (i = a ∨ i = b)) = H a b)) → PEqualNP.Represents.RepSizeAtMost (fun u v : Fin n => H u (π.symm v)) (n + s)) := by
  intro n s H p _ diag hc
  obtain ⟨C, hm, hs, one, two⟩ := hc
  refine ⟨liftC p C, liftMono p C hm, ?_, ?_⟩
  · simpa [liftC, Circuit.size] using Nat.add_le_add_left hs n
  · intro u v
    change (liftC p C).eval (oneEach u v) = H u (p.symm v)
    rw [liftEval]
    by_cases h : u = p.symm v
    · rw [← h, diag]
      simpa using one u
    · exact two u _ h

end Cov

namespace Star

open PEqualNP.CircuitLowerBounds

def wf (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wf_snoc (gs : List Gate) (g : Gate) (w : List Bool) :
    wf (gs ++ [g]) w = wf gs w ++ [g.op.eval (g.inputs.map fun i => (wf gs w).getD i false)] := by
  simp [wf, List.foldl_append]

def V {n : ℕ} (fs : List ((Fin n → Bool) → Bool)) (x : Fin n → Bool) : List Bool :=
  List.ofFn x ++ fs.map (fun f => f x)

def Sem {n : ℕ} (gs : List Gate) (fs : List ((Fin n → Bool) → Bool)) : Prop :=
  ∀ x : Fin n → Bool, wf gs (List.ofFn x) = V fs x

def Val {n : ℕ} (fs : List ((Fin n → Bool) → Bool)) (i : ℕ) (F : (Fin n → Bool) → Bool) : Prop :=
  i < n + fs.length ∧ ∀ x, (V fs x).getD i false = F x

theorem V_append {n : ℕ} (fs fs' : List ((Fin n → Bool) → Bool)) (x : Fin n → Bool) :
    V (fs ++ fs') x = V fs x ++ fs'.map (fun f => f x) := by
  simp [V]

theorem V_length {n : ℕ} (fs : List ((Fin n → Bool) → Bool)) (x : Fin n → Bool) :
    (V fs x).length = n + fs.length := by simp [V]

theorem V_read {n : ℕ} (fs : List ((Fin n → Bool) → Bool)) (x : Fin n → Bool) (j : ℕ)
    (hj : j < fs.length) : (V fs x).getD (n + j) false = fs.getD j (fun _ => false) x := by
  simp only [V]
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp [List.getD_eq_getElem?_getD, hj]

theorem val_ext {n : ℕ} {fs : List ((Fin n → Bool) → Bool)} {i : ℕ} {F : (Fin n → Bool) → Bool}
    (h : Val fs i F) (fs' : List ((Fin n → Bool) → Bool)) : Val (fs ++ fs') i F := by
  refine ⟨by have := h.1; simp; omega, fun x => ?_⟩
  rw [V_append, List.getD_append _ _ _ _ (by rw [V_length]; exact h.1)]
  exact h.2 x

theorem val_congr {n : ℕ} {fs : List ((Fin n → Bool) → Bool)} {i : ℕ}
    {F F' : (Fin n → Bool) → Bool} (h : Val fs i F) (e : ∀ x, F x = F' x) : Val fs i F' :=
  ⟨h.1, fun x => by rw [h.2 x, e x]⟩

theorem val_in {n : ℕ} (fs : List ((Fin n → Bool) → Bool)) (a : Fin n) :
    Val fs a.val (fun x => x a) := by
  refine ⟨by omega, fun x => ?_⟩
  simp only [V]
  rw [List.getD_append _ _ _ _ (by simp)]
  simp

theorem val_new {n : ℕ} (fs : List ((Fin n → Bool) → Bool)) (f : (Fin n → Bool) → Bool) :
    Val (fs ++ [f]) (n + fs.length) f := by
  refine ⟨by simp, fun x => ?_⟩
  rw [V_read _ _ _ (by simp)]
  rw [List.getD_append_right _ _ _ _ le_rfl]
  simp

theorem sem_snoc {n : ℕ} {gs : List Gate} {fs : List ((Fin n → Bool) → Bool)} (h : Sem gs fs)
    (op : GateOp) (a b : ℕ) (A B : (Fin n → Bool) → Bool) (ha : Val fs a A) (hb : Val fs b B) :
    Sem (gs ++ [⟨op, [a, b]⟩]) (fs ++ [fun x => op.eval [A x, B x]]) := by
  intro x
  rw [wf_snoc, h x, V_append]
  simp only [List.map_cons, List.map_nil, ha.2 x, hb.2 x]

def Mono (gs : List Gate) : Prop :=
  ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

def St {n : ℕ} (G : SimpleGraph (Fin n)) (P : Fin n → Prop) (gs : List Gate)
    (fs : List ((Fin n → Bool) → Bool)) : Prop :=
  Sem gs fs ∧ fs.length = gs.length ∧ Mono gs ∧
  (∀ j < gs.length, (gs.getD j ⟨GateOp.or, []⟩).op = GateOp.and →
    ∃ l, P l ∧ ∀ x, fs.getD j (fun _ => false) x = true → x l = true) ∧
  (∀ j < gs.length, (gs.getD j ⟨GateOp.or, []⟩).op = GateOp.and →
    ∃ c v : Fin n, G.Adj c v ∧
      fs.getD j (fun _ => false) (PEqualNP.EdgeOwnership.pairInput c v) = true ∧
      ∀ i < j, (gs.getD i ⟨GateOp.or, []⟩).op = GateOp.and →
        fs.getD i (fun _ => false) (PEqualNP.EdgeOwnership.pairInput c v) = false)

theorem st_nil {n : ℕ} (G : SimpleGraph (Fin n)) (P : Fin n → Prop) : St G P [] [] := by
  refine ⟨fun x => by simp [wf, V], rfl, by simp [Mono], ?_, ?_⟩ <;> simp

theorem st_weak {n : ℕ} {G : SimpleGraph (Fin n)} {P Q : Fin n → Prop} {gs fs}
    (h : St G P gs fs) (hPQ : ∀ l, P l → Q l) : St G Q gs fs := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, h3, fun j hj hand => ?_, h5⟩
  obtain ⟨l, hl, hl2⟩ := h4 j hj hand
  exact ⟨l, hPQ l hl, hl2⟩

theorem push {n : ℕ} {G : SimpleGraph (Fin n)} {P : Fin n → Prop} {gs : List Gate}
    {fs : List ((Fin n → Bool) → Bool)} (h : St G P gs fs) (op : GateOp)
    (hop : op = GateOp.and ∨ op = GateOp.or) (a b : ℕ) (A B : (Fin n → Bool) → Bool)
    (ha : Val fs a A) (hb : Val fs b B)
    (nA : op = GateOp.and → ∃ l, P l ∧ ∀ x, op.eval [A x, B x] = true → x l = true)
    (nB : op = GateOp.and → ∃ c v : Fin n, G.Adj c v ∧
      op.eval [A (PEqualNP.EdgeOwnership.pairInput c v), B (PEqualNP.EdgeOwnership.pairInput c v)]
        = true ∧
      ∀ i < gs.length, (gs.getD i ⟨GateOp.or, []⟩).op = GateOp.and →
        fs.getD i (fun _ => false) (PEqualNP.EdgeOwnership.pairInput c v) = false) :
    St G P (gs ++ [⟨op, [a, b]⟩]) (fs ++ [fun x => op.eval [A x, B x]]) ∧
      Val (fs ++ [fun x => op.eval [A x, B x]]) (n + fs.length) (fun x => op.eval [A x, B x]) := by
  obtain ⟨hs, hl, hm, hA, hB⟩ := h
  refine ⟨⟨sem_snoc hs op a b A B ha hb, by simp [hl], ?_, ?_, ?_⟩, val_new _ _⟩
  · intro g hg
    rcases List.mem_append.1 hg with hg | hg
    · exact hm g hg
    · simp only [List.mem_singleton] at hg
      subst hg
      rcases hop with e | e <;> simp [e]
  · intro j hj hand
    rw [List.length_append, List.length_singleton] at hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
    · rw [List.getD_append _ _ _ _ hj] at hand
      obtain ⟨l, hl1, hl2⟩ := hA j hj hand
      refine ⟨l, hl1, fun x hx => hl2 x ?_⟩
      rwa [List.getD_append _ _ _ _ (by omega)] at hx
    · subst hj
      rw [List.getD_append_right _ _ _ _ le_rfl] at hand
      simp only [Nat.sub_self, List.getD_cons_zero] at hand
      obtain ⟨l, hl1, hl2⟩ := nA hand
      refine ⟨l, hl1, fun x hx => hl2 x ?_⟩
      rw [← hl, List.getD_append_right _ _ _ _ le_rfl] at hx
      simpa using hx
  · intro j hj hand
    rw [List.length_append, List.length_singleton] at hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
    · rw [List.getD_append _ _ _ _ hj] at hand
      obtain ⟨c, v, hadj, h1, h2⟩ := hB j hj hand
      refine ⟨c, v, hadj, ?_, fun i hi hand' => ?_⟩
      · rw [List.getD_append _ _ _ _ (by omega)]; exact h1
      · rw [List.getD_append _ _ _ _ (by omega)] at hand'
        rw [List.getD_append _ _ _ _ (by omega)]
        exact h2 i hi hand'
    · subst hj
      rw [List.getD_append_right _ _ _ _ le_rfl] at hand
      simp only [Nat.sub_self, List.getD_cons_zero] at hand
      obtain ⟨c, v, hadj, h1, h2⟩ := nB hand
      refine ⟨c, v, hadj, ?_, fun i hi hand' => ?_⟩
      · rw [← hl, List.getD_append_right _ _ _ _ le_rfl]
        simpa using h1
      · rw [List.getD_append _ _ _ _ hi] at hand'
        rw [List.getD_append _ _ _ _ (by omega)]
        exact h2 i hi hand'

theorem chain {n : ℕ} {G : SimpleGraph (Fin n)} {P : Fin n → Prop} :
    ∀ (rest : List (Fin n)) (gs : List Gate) (fs : List ((Fin n → Bool) → Bool)) (a : ℕ)
      (A : (Fin n → Bool) → Bool), St G P gs fs → Val fs a A →
      ∃ gs' fs' o, St G P gs' fs' ∧ (∃ fsn, fs' = fs ++ fsn) ∧
        gs'.length = gs.length + rest.length ∧
        Val fs' o (fun x => A x || rest.any (fun w => x w))
  | [], gs, fs, a, A, h, ha => ⟨gs, fs, a, h, ⟨[], by simp⟩, by simp, by simpa using ha⟩
  | w :: rest, gs, fs, a, A, h, ha => by
    obtain ⟨h1, h2⟩ := push h GateOp.or (Or.inr rfl) a w.val A (fun x => x w) ha (val_in fs w)
      (fun e => by simp at e) (fun e => by simp at e)
    obtain ⟨gs', fs', o, h3, ⟨fsn, hfs⟩, hlen, hv⟩ := chain rest _ _ _ _ h1 h2
    refine ⟨gs', fs', o, h3, ⟨(fun x => GateOp.or.eval [A x, x w]) :: fsn, by rw [hfs]; simp⟩, ?_, ?_⟩
    · rw [hlen]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
    refine ⟨hv.1, fun x => ?_⟩
    rw [hv.2 x]
    simp [GateOp.eval, Bool.or_assoc]

def N {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Finset (Fin n)) (c : Fin n) :
    Finset (Fin n) :=
  Finset.univ.filter (fun w => G.Adj c w ∧ ¬ (w ∈ C ∧ w < c))

def gad {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Finset (Fin n)) (c : Fin n)
    (x : Fin n → Bool) : Bool :=
  x c && decide (∃ w ∈ N G C c, x w = true)

theorem gad_empty {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {C : Finset (Fin n)}
    {c : Fin n} (h : N G C c = ∅) (x : Fin n → Bool) : gad G C c x = false := by
  simp [gad, h]

theorem gadget {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {C : Finset (Fin n)}
    {P : Fin n → Prop} (c : Fin n) (hP : ∀ l, P l → l ∈ C ∧ l < c) (hne : (N G C c).Nonempty)
    (gs : List Gate) (fs : List ((Fin n → Bool) → Bool)) (h : St G P gs fs) :
    ∃ gs' fs' o, St G (fun l => P l ∨ l = c) gs' fs' ∧ (∃ fsn, fs' = fs ++ fsn) ∧
      gs'.length = gs.length + (N G C c).card ∧ Val fs' o (gad G C c) := by
  have hL : (N G C c).toList ≠ [] := by
    rw [Ne, Finset.toList_eq_nil]; exact hne.ne_empty
  obtain ⟨w0, rest, hL⟩ := List.exists_cons_of_ne_nil hL
  have hw0 : w0 ∈ N G C c := by
    rw [← Finset.mem_toList, hL]; exact List.mem_cons_self
  have hcard : (N G C c).card = rest.length + 1 := by
    rw [← Finset.length_toList, hL]; simp
  have key : ∀ x : Fin n → Bool,
      (x w0 || rest.any (fun w => x w)) = decide (∃ w ∈ N G C c, x w = true) := by
    intro x
    have : (x w0 || rest.any (fun w => x w)) = (N G C c).toList.any (fun w => x w) := by
      rw [hL]; simp
    rw [this, Bool.eq_iff_iff]
    simp [List.any_eq_true, Finset.mem_toList]
  obtain ⟨gs1, fs1, o1, h1, ⟨fsn, hfs⟩, hlen1, hv1⟩ :=
    chain rest gs fs w0.val (fun x => x w0) h (val_in fs w0)
  have hlab := h1.2.2.2.1
  have hl1 := h1.2.1
  obtain ⟨h2, hv2⟩ := push (st_weak (Q := fun l => P l ∨ l = c) h1 (fun l hl => Or.inl hl)) GateOp.and (Or.inl rfl) c.val o1
    (fun x => x c) _ (val_in fs1 c) hv1
    (fun _ => ⟨c, Or.inr rfl, fun x hx => by simp [GateOp.eval] at hx; exact hx.1⟩)
    (fun _ => ⟨c, w0, by
        simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at hw0; exact hw0.1, by
        simp [GateOp.eval, PEqualNP.EdgeOwnership.pairInput], by
        intro i hi hand
        obtain ⟨l, hl, hl2⟩ := hlab i hi hand
        obtain ⟨hlC, hlc⟩ := hP l hl
        cases hval : fs1.getD i (fun _ => false) (PEqualNP.EdgeOwnership.pairInput c w0) with
        | false => rfl
        | true =>
          exfalso
          have := hl2 _ hval
          simp only [PEqualNP.EdgeOwnership.pairInput, decide_eq_true_eq] at this
          rcases this with rfl | rfl
          · exact lt_irrefl _ hlc
          · simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at hw0
            exact hw0.2 ⟨hlC, hlc⟩⟩)
  refine ⟨_, _, n + fs1.length, h2, ⟨fsn ++ [fun x => GateOp.and.eval [x c, x w0 || rest.any fun w => x w]], by rw [hfs]; simp⟩, ?_, ?_⟩
  · simp only [List.length_append, List.length_singleton, hlen1, hcard]; omega
  refine val_congr hv2 (fun x => ?_)
  simp only [GateOp.eval, gad, ← key x]
  simp

theorem build {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Finset (Fin n))
    (S : Finset (Fin n)) : S ⊆ C →
    ∃ gs fs, St G (fun l => l ∈ S) gs fs ∧
      ((gs = [] ∧ ∀ c ∈ S, N G C c = ∅) ∨
       ∃ o, Val fs o (fun x => decide (∃ c ∈ S, gad G C c x = true)) ∧
         gs.length + 1 ≤ (∑ c ∈ S, (N G C c).card) + S.card) := by
  induction S using Finset.induction_on_max with
  | empty => intro _; exact ⟨[], [], st_nil G _, Or.inl ⟨rfl, by simp⟩⟩
  | insert c S hlt ih =>
    intro hsub
    have hcS : c ∉ S := fun hc => lt_irrefl _ (hlt c hc)
    obtain ⟨gs, fs, h, hcase⟩ := ih (fun x hx => hsub (Finset.mem_insert_of_mem hx))
    have hP : ∀ l, l ∈ S → l ∈ C ∧ l < c :=
      fun l hl => ⟨hsub (Finset.mem_insert_of_mem hl), hlt l hl⟩
    by_cases hN : N G C c = ∅
    · refine ⟨gs, fs, st_weak h (fun l hl => Finset.mem_insert_of_mem hl), ?_⟩
      rcases hcase with ⟨hg, hall⟩ | ⟨o, hv, hlen⟩
      · left
        refine ⟨hg, ?_⟩
        intro c' hc'
        rcases Finset.mem_insert.1 hc' with rfl | hc'
        · exact hN
        · exact hall c' hc'
      · right
        refine ⟨o, val_congr hv ?_, ?_⟩
        · intro x
          simp [Finset.mem_insert, gad_empty hN]
        · rw [Finset.sum_insert hcS, Finset.card_insert_of_notMem hcS]; omega
    · have hne : (N G C c).Nonempty := Finset.nonempty_iff_ne_empty.2 hN
      obtain ⟨gs1, fs1, o1, h1, ⟨fsn, hfs⟩, hlen1, hv1⟩ := gadget c hP hne gs fs h
      have h1' : St G (fun l => l ∈ insert c S) gs1 fs1 := by
        refine st_weak h1 ?_
        intro l hl
        rcases hl with hl | rfl
        · exact Finset.mem_insert_of_mem hl
        · exact Finset.mem_insert_self _ _
      rcases hcase with ⟨hg, hall⟩ | ⟨o, hv, hlen⟩
      · refine ⟨gs1, fs1, h1', Or.inr ⟨o1, val_congr hv1 ?_, ?_⟩⟩
        · intro x
          have : ¬ ∃ c' ∈ S, gad G C c' x = true := by
            rintro ⟨c', hc', hg'⟩
            rw [gad_empty (hall c' hc')] at hg'
            exact Bool.false_ne_true hg'
          rw [Bool.eq_iff_iff]
          simp only [decide_eq_true_eq, Finset.mem_insert]
          constructor
          · intro hx; exact ⟨c, Or.inl rfl, hx⟩
          · rintro ⟨c', hc' | hc', hx⟩
            · subst hc'; exact hx
            · exact absurd ⟨c', hc', hx⟩ this
        · subst hg
          rw [Finset.sum_insert hcS, Finset.card_insert_of_notMem hcS]
          simp at hlen1
          omega
      · obtain ⟨h2, hv2⟩ := push h1' GateOp.or (Or.inr rfl) o o1 _ _
          (by rw [hfs]; exact val_ext hv fsn) hv1 (fun e => by simp at e) (fun e => by simp at e)
        refine ⟨_, _, h2, Or.inr ⟨_, val_congr hv2 ?_, ?_⟩⟩
        · intro x
          rw [Bool.eq_iff_iff]
          simp only [GateOp.eval, List.any_cons, List.any_nil, Bool.or_false, id,
            Bool.or_eq_true, decide_eq_true_eq, Finset.mem_insert]
          constructor
          · rintro (⟨c', hc', hx⟩ | hx)
            · exact ⟨c', Or.inr hc', hx⟩
            · exact ⟨c, Or.inl rfl, hx⟩
          · rintro ⟨c', hc' | hc', hx⟩
            · subst hc'; exact Or.inr hx
            · exact Or.inl ⟨c', hc', hx⟩
        · rw [Finset.sum_insert hcS, Finset.card_insert_of_notMem hcS]
          simp only [List.length_append, List.length_singleton]
          omega

theorem edge_N {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {C : Finset (Fin n)}
    (hC : ∀ u v, G.Adj u v → u ∈ C ∨ v ∈ C) {u v : Fin n} (h : G.Adj u v) :
    ∃ c ∈ C, ∃ w ∈ N G C c, (c = u ∧ w = v) ∨ (c = v ∧ w = u) := by
  simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases hC u v h with hu | hv
  · by_cases hv' : v ∈ C ∧ v < u
    · refine ⟨v, hv'.1, u, ⟨h.symm, fun hh => lt_asymm hh.2 hv'.2⟩, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨u, hu, v, ⟨h, hv'⟩, Or.inl ⟨rfl, rfl⟩⟩
  · by_cases hu' : u ∈ C ∧ u < v
    · exact ⟨u, hu'.1, v, ⟨h, fun hh => lt_asymm hh.2 hu'.2⟩, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨v, hv, u, ⟨h.symm, hu'⟩, Or.inr ⟨rfl, rfl⟩⟩

theorem any_gad {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {C : Finset (Fin n)}
    (hC : ∀ u v, G.Adj u v → u ∈ C ∨ v ∈ C) (x : Fin n → Bool) :
    decide (∃ c ∈ C, gad G C c x = true) = PEqualNP.MetaComplexity.NestedCover.graphFun G ∅ x := by
  rw [Bool.eq_iff_iff]
  simp only [PEqualNP.MetaComplexity.NestedCover.graphFun, gad, decide_eq_true_eq,
    Bool.and_eq_true, Bool.or_eq_true, Finset.notMem_empty, false_and, exists_false,
    false_or]
  constructor
  · rintro ⟨c, -, hc, w, hw, hxw⟩
    simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact ⟨c, w, hw.1, hc, hxw⟩
  · rintro ⟨u, v, h, hu, hv⟩
    obtain ⟨c, hc, w, hw, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := edge_N hC h
    · exact ⟨c, hc, hu, w, hw, hv⟩
    · exact ⟨c, hc, hv, w, hw, hu⟩

theorem sumN_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Finset (Fin n)) :
    ∑ c ∈ C, (N G C c).card ≤ G.edgeSet.ncard := by
  rw [← Finset.card_sigma]
  have : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  rw [this]
  apply Finset.card_le_card_of_injOn (fun p => s(p.1, p.2))
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_sigma, N, Finset.mem_filter, Finset.mem_univ,
      true_and] at hp
    simp only [Finset.mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact hp.2.1
  · rintro ⟨c, w⟩ hp ⟨c', w'⟩ hq hpq
    simp only [Finset.mem_coe, Finset.mem_sigma, N, Finset.mem_filter, Finset.mem_univ,
      true_and] at hp hq
    rcases Sym2.eq_iff.1 hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h1; subst h2; rfl
    · exfalso
      subst h1; subst h2
      have e1 : ¬ w < c := fun hl => hp.2.2 ⟨hq.1, hl⟩
      have e2 : ¬ c < w := fun hl => hq.2.2 ⟨hp.1, hl⟩
      have : c = w := le_antisymm (not_lt.1 e1) (not_lt.1 e2)
      subst this
      exact G.irrefl hp.2.1

theorem main (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Finset (Fin n))
    (hC : PEqualNP.MetaComplexity.CoverPromise.IsVertexCover G C) :
    ∃ D : Circuit, PEqualNP.MetaComplexity.Monotone2 D ∧
      PEqualNP.MetaComplexity.circuitFun n D = PEqualNP.MetaComplexity.NestedCover.graphFun G ∅ ∧
      D.size ≤ G.edgeSet.ncard + C.card - 1 ∧
      ∀ j < D.size, (PEqualNP.MetaComplexity.NestedCover.gateAt D j).op = GateOp.and →
        ∃ u v : Fin n, G.Adj u v ∧ PEqualNP.EdgeOwnership.Owns n D j u v := by
  have hC' : ∀ u v, G.Adj u v → u ∈ C ∨ v ∈ C := hC
  obtain ⟨gs, fs, ⟨hs, hl, hm, -, hB⟩, hcase⟩ := build G C C (subset_refl _)
  rcases hcase with ⟨hg, hall⟩ | ⟨o, hv, hlen⟩
  · subst hg
    refine ⟨⟨[], n⟩, by simp [PEqualNP.MetaComplexity.Monotone2], ?_, by simp [Circuit.size], ?_⟩
    · funext x
      rw [← any_gad hC' x]
      have : ¬ ∃ c ∈ C, gad G C c x = true := by
        rintro ⟨c', hc', hg'⟩
        rw [gad_empty (hall c' hc')] at hg'
        exact Bool.false_ne_true hg'
      simp only [this, decide_false]
      show (wf [] (List.ofFn x)).getD n false = false
      simp only [wf, List.foldl_nil]
      exact List.getD_eq_default _ _ (by simp)
    · intro j hj
      simp [Circuit.size] at hj
  · refine ⟨⟨gs, o⟩, hm, ?_, ?_, ?_⟩
    · funext x
      show (wf gs (List.ofFn x)).getD o false = _
      rw [hs x, hv.2 x]
      exact any_gad hC' x
    · have h1 := sumN_le G C
      show gs.length ≤ _
      omega
    · intro j hj hand
      have hj' : j < gs.length := hj
      obtain ⟨c, v, hadj, h1, h2⟩ := hB j hj' hand
      have gv : ∀ i, i < gs.length → ∀ y : Fin n → Bool,
          PEqualNP.EdgeOwnership.gateVal n ⟨gs, o⟩ i y = fs.getD i (fun _ => false) y := by
        intro i hi y
        show (wf gs (List.ofFn y)).getD (n + i) false = _
        rw [hs y, V_read _ _ _ (by omega)]
      refine ⟨c, v, hadj, hj', hand, by rw [gv j hj']; exact h1, ?_⟩
      intro i hi _ hand'
      rw [gv i (by omega)]
      exact h2 i hi hand'

theorem cycle_upper (n : ℕ) (hn : 3 ≤ n) : ∃ C : Circuit,
    PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ (3*n-1)/2 ∧
    (∀ a : Fin n, C.eval (List.ofFn fun i : Fin n => decide (i = a)) = false) ∧
    (∀ a b : Fin n, a ≠ b → C.eval (List.ofFn fun i : Fin n => decide (i = a ∨ i = b)) =
      decide ((a.val + 1) % n = b.val ∨ (b.val + 1) % n = a.val)) := by
  classical
  let nx (u : Fin n) : Fin n := ⟨(u.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  have nextCase (u : Fin n) : (nx u).val = if u.val + 1 < n then u.val + 1 else 0 := by
    change (u.val + 1) % n = _
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · have he : u.val + 1 = n := by omega
      simp [he]
  let G : SimpleGraph (Fin n) := {
    Adj := fun u v => nx u = v ∨ nx v = u
    symm := ⟨by intro u v h; exact h.symm⟩
    loopless := ⟨by
      intro u h; have he : nx u = u := h.elim id id
      have hv := congrArg Fin.val he
      rw [nextCase] at hv
      split_ifs at hv <;> omega⟩ }
  let ev (i : Fin ((n+1)/2)) : Fin n := ⟨2*i.val, by have := i.isLt; omega⟩
  let K : Finset (Fin n) := Finset.univ.image ev
  have evenMem (v : Fin n) (hv : v.val % 2 = 0) : v ∈ K := by
    apply Finset.mem_image.mpr
    refine ⟨⟨v.val/2, by have := v.isLt; omega⟩, by simp, Fin.ext ?_⟩
    change 2 * (v.val/2) = v.val
    omega
  have edgeMem (u : Fin n) : u ∈ K ∨ nx u ∈ K := by
    by_cases hu : u.val % 2 = 0
    · exact Or.inl (evenMem u hu)
    · apply Or.inr; apply evenMem; rw [nextCase]; split_ifs <;> omega
  have cover : PEqualNP.MetaComplexity.CoverPromise.IsVertexCover G K := by
    intro u v h
    change nx u = v ∨ nx v = u at h
    rcases h with rfl | rfl
    · exact edgeMem u
    · exact (edgeMem v).symm
  have costK : K.card ≤ (n+1)/2 := by
    calc K.card ≤ (Finset.univ : Finset (Fin ((n+1)/2))).card := Finset.card_image_le
         _ = _ := by simp
  have costE : G.edgeSet.ncard ≤ n := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    let E := (Finset.univ : Finset (Fin n)).image fun u => s(u, nx u)
    have hs : G.edgeFinset ⊆ E := by
      intro e; induction e using Sym2.inductionOn with
      | _ u v =>
        intro he
        have adj : nx u = v ∨ nx v = u := by
          have ha : G.Adj u v := by simpa only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using he
          exact ha
        rcases adj with rfl | rfl
        · exact Finset.mem_image.mpr ⟨u, by simp, rfl⟩
        · exact Finset.mem_image.mpr ⟨v, by simp, Sym2.eq_swap⟩
    exact (Finset.card_le_card hs).trans ((Finset.card_image_le).trans (by simp))
  obtain ⟨C,hM,hsem,hsize,-⟩ := main n G K cover
  refine ⟨C,hM,by omega,?_,?_⟩
  · intro a
    have he := congrFun hsem (fun i : Fin n => decide (i = a))
    simpa [PEqualNP.MetaComplexity.circuitFun, PEqualNP.MetaComplexity.NestedCover.graphFun] using he
  · intro a b hab
    have he := congrFun hsem (fun i : Fin n => decide (i = a ∨ i = b))
    rw [show C.eval (List.ofFn (fun i : Fin n => decide (i = a ∨ i = b))) = _ from he]
    apply Bool.eq_iff_iff.mpr
    simp only [PEqualNP.MetaComplexity.NestedCover.graphFun, Finset.notMem_empty, false_and, exists_false,
      decide_false, Bool.false_or, decide_eq_true_eq]
    have adj : G.Adj a b ↔ ((a.val+1)%n = b.val ∨ (b.val+1)%n = a.val) := by
      change (nx a = b ∨ nx b = a) ↔ _
      simp only [Fin.ext_iff]; rfl
    constructor
    · rintro ⟨u,v,h,hu,hv⟩
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact (G.irrefl h).elim
      · exact adj.mp h
      · exact adj.mp h.symm
      · exact (G.irrefl h).elim
    · intro h; exact ⟨a,b,adj.mpr h,Or.inl rfl,Or.inr rfl⟩

end Star

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

theorem succ_ne (n : ℕ) (h2 : 2 ≤ n) (a : Fin n) : (a.val + 1) % n ≠ a.val := by
  have ha := a.isLt
  rw [Cyc.mdS n a.val ha]
  split_ifs <;> omega

theorem table_eq (n : ℕ) :
    (fun u v : Fin n => decide (v.val = (u.val + 1) % n ∨ u.val = (v.val + 1) % n)) =
      (fun u v : Fin n =>
        (fun a b : Fin n => decide ((a.val + 1) % n = b.val ∨ (b.val + 1) % n = a.val)) u
          ((Equiv.refl (Fin n)).symm v)) := by
  funext u v
  exact decide_eq_decide.2 ⟨fun h => h.imp Eq.symm Eq.symm, fun h => h.imp Eq.symm Eq.symm⟩

theorem cover_cycle (n c : ℕ) (h2 : 2 ≤ n)
    (h : ∃ C : Circuit, Monotone2 C ∧ C.size ≤ c ∧
      (∀ a : Fin n, C.eval (List.ofFn fun i : Fin n => decide (i = a)) = false) ∧
      (∀ a b : Fin n, a ≠ b → C.eval (List.ofFn fun i : Fin n => decide (i = a ∨ i = b)) =
        decide ((a.val + 1) % n = b.val ∨ (b.val + 1) % n = a.val))) :
    RepSizeAtMost
      (fun u v : Fin n => decide (v.val = (u.val + 1) % n ∨ u.val = (v.val + 1) % n)) (n + c) := by
  rw [table_eq n]
  refine Cov.cover n c
    (fun a b : Fin n => decide ((a.val + 1) % n = b.val ∨ (b.val + 1) % n = a.val))
    (Equiv.refl (Fin n)) ?_ ?_ h
  · intro a b
    exact decide_eq_decide.2 ⟨Or.symm, Or.symm⟩
  · intro a
    have := succ_ne n h2 a
    simp [this]

theorem weight_two_lower (n c : ℕ) (h3 : 3 ≤ n) (h4 : n ≠ 4)
    (h : ∃ C : Circuit, Monotone2 C ∧ C.size ≤ c ∧
      (∀ a : Fin n, C.eval (List.ofFn fun i : Fin n => decide (i = a)) = false) ∧
      (∀ a b : Fin n, a ≠ b → C.eval (List.ofFn fun i : Fin n => decide (i = a ∨ i = b)) =
        decide ((a.val + 1) % n = b.val ∨ (b.val + 1) % n = a.val))) :
    3 * n ≤ 2 * c + 2 := by
  have h1 := cover_cycle n c (by omega) h
  have h5 := Cyc.cycFloor2 n (n + c) h3 h4 h1
  omega

theorem weight_two_upper (n c : ℕ) (h3 : 3 ≤ n) (hc : 3 * n ≤ 2 * c + 2) :
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ c ∧
      (∀ a : Fin n, C.eval (List.ofFn fun i : Fin n => decide (i = a)) = false) ∧
      (∀ a b : Fin n, a ≠ b → C.eval (List.ofFn fun i : Fin n => decide (i = a ∨ i = b)) =
        decide ((a.val + 1) % n = b.val ∨ (b.val + 1) % n = a.val)) := by
  obtain ⟨C, hM, hs, h1, h2⟩ := Star.cycle_upper n h3
  exact ⟨C, hM, by omega, h1, h2⟩

theorem weight_two_exact (n c : ℕ) (h3 : 3 ≤ n) (h4 : n ≠ 4) :
    (∃ C : Circuit, Monotone2 C ∧ C.size ≤ c ∧
      (∀ a : Fin n, C.eval (List.ofFn fun i : Fin n => decide (i = a)) = false) ∧
      (∀ a b : Fin n, a ≠ b → C.eval (List.ofFn fun i : Fin n => decide (i = a ∨ i = b)) =
        decide ((a.val + 1) % n = b.val ∨ (b.val + 1) % n = a.val))) ↔
      3 * n ≤ 2 * c + 2 :=
  ⟨weight_two_lower n c h3 h4, weight_two_upper n c h3⟩

theorem cover_upper (n s : ℕ) (h3 : 3 ≤ n) (hs : 5 * n ≤ 2 * s + 2) :
    RepSizeAtMost
      (fun u v : Fin n => decide (v.val = (u.val + 1) % n ∨ u.val = (v.val + 1) % n)) s := by
  have h := cover_cycle n (s - n) (by omega) (weight_two_upper n (s - n) h3 (by omega))
  exact Cyc.repMono _ h (by omega)

theorem cover_exact (n s : ℕ) (h3 : 3 ≤ n) (h4 : n ≠ 4) :
    RepSizeAtMost
      (fun u v : Fin n => decide (v.val = (u.val + 1) % n ∨ u.val = (v.val + 1) % n)) s ↔
      5 * n ≤ 2 * s + 2 :=
  ⟨Cyc.cycFloor2 n s h3 h4, cover_upper n s h3⟩

theorem cover_to_weight_two (n s : ℕ) (h3 : 3 ≤ n) (h4 : n ≠ 4)
    (h : RepSizeAtMost
      (fun u v : Fin n => decide (v.val = (u.val + 1) % n ∨ u.val = (v.val + 1) % n)) s) :
    ∃ C : Circuit, Monotone2 C ∧ C.size + n ≤ s ∧
      (∀ a : Fin n, C.eval (List.ofFn fun i : Fin n => decide (i = a)) = false) ∧
      (∀ a b : Fin n, a ≠ b → C.eval (List.ofFn fun i : Fin n => decide (i = a ∨ i = b)) =
        decide ((a.val + 1) % n = b.val ∨ (b.val + 1) % n = a.val)) := by
  have h5 := Cyc.cycFloor2 n s h3 h4 h
  obtain ⟨C, hM, hs, h1, h2⟩ := Star.cycle_upper n h3
  exact ⟨C, hM, by omega, h1, h2⟩

def rho {m : ℕ} (n : ℕ) (π : Equiv.Perm (Fin m)) (i : ℕ) : ℕ :=
  if i < n then i else if h2 : i - n < m then n + (π.symm ⟨i - n, h2⟩).val else i

theorem rho_lt {m : ℕ} (n : ℕ) (π : Equiv.Perm (Fin m)) (i : ℕ) (hi : i < n + m) :
    rho n π i < n + m := by
  unfold rho
  split_ifs with h1 h2
  · omega
  · have := (π.symm ⟨i - n, h2⟩).isLt
    omega
  · omega

theorem rho_ge {m : ℕ} (n : ℕ) (π : Equiv.Perm (Fin m)) (i : ℕ) (hi : n + m ≤ i) :
    rho n π i = i := by
  unfold rho
  split_ifs with h1 h2
  · omega
  · omega
  · rfl

def remap {m : ℕ} (n : ℕ) (π : Equiv.Perm (Fin m)) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (rho n π)⟩

theorem perm_run {m : ℕ} (n : ℕ) (π : Equiv.Perm (Fin m)) (gs : List Gate) :
    ∀ (w w' : List Bool), w.length = w'.length → n + m ≤ w.length →
      (∀ i, w.getD (rho n π i) false = w'.getD i false) →
      ∀ i, (Cyc.run (gs.map (remap n π)) w).getD (rho n π i) false =
        (Cyc.run gs w').getD i false := by
  induction gs with
  | nil => intro w w' _ _ h i; exact h i
  | cons g t ih =>
    intro w w' hl hL h
    have hv : (remap n π g).op.eval ((remap n π g).inputs.map fun i => w.getD i false) =
        g.op.eval (g.inputs.map fun i => w'.getD i false) := by
      unfold remap
      simp only [List.map_map]
      congr 1
      apply List.map_congr_left
      intro i _
      exact h i
    have key := ih (Cyc.step w (remap n π g))
      (Cyc.step w' g)
      (by simp [Cyc.step, hl])
      (by simp [Cyc.step]; omega)
      (by
        intro i
        unfold Cyc.step
        rw [hv]
        by_cases hi : i < w'.length
        · have hr : rho n π i < w.length := by
            by_cases hi2 : i < n + m
            · have := rho_lt n π i hi2
              omega
            · rw [rho_ge n π i (by omega)]
              omega
          rw [List.getD_append _ _ _ _ hr, List.getD_append _ _ _ _ hi]
          exact h i
        · rw [rho_ge n π i (by omega)]
          rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega), hl])
    simpa [Cyc.run] using key

theorem rep_perm {n m s : ℕ} (A : Fin n → Fin m → Bool) (π : Equiv.Perm (Fin m))
    (h : RepSizeAtMost (fun u v => A u (π.symm v)) s) : RepSizeAtMost A s := by
  obtain ⟨C, hM, hs, hR⟩ := h
  refine ⟨⟨C.gates.map (remap n π), rho n π C.output⟩, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hg
    have := hM q hq
    simpa [remap] using this
  · simpa [Circuit.size] using hs
  · intro u v
    have h0 := hR u (π v)
    simp only [Equiv.symm_apply_apply] at h0
    rw [← h0]
    have hi : ∀ i, (oneEach u v).getD (rho n π i) false = (oneEach u (π v)).getD i false := by
      intro i
      by_cases h1 : i < n
      · have e : rho n π i = i := by unfold rho; simp [h1]
        rw [e, Cyc.xval u v i h1,
          Cyc.xval u (π v) i h1]
      · by_cases h2 : i - n < m
        · have e : rho n π i = n + (π.symm ⟨i - n, h2⟩).val := by
            unfold rho; simp [h1, h2]
          have e2 : i = n + (i - n) := by omega
          have hy : (oneEach u (π v)).getD i false = decide (i - n = (π v).val) := by
            have h6 := Cyc.yval u (π v) (i - n) h2
            rwa [← e2] at h6
          rw [e, Cyc.yval u v _ (π.symm ⟨i - n, h2⟩).isLt, hy]
          apply decide_eq_decide.2
          constructor
          · intro h3
            have h4 : π.symm ⟨i - n, h2⟩ = v := Fin.ext h3
            have h5 : (⟨i - n, h2⟩ : Fin m) = π v := by rw [← h4]; simp
            exact congrArg Fin.val h5
          · intro h3
            have h5 : (⟨i - n, h2⟩ : Fin m) = π v := Fin.ext h3
            rw [h5]; simp
        · rw [rho_ge n π i (by omega)]
          rw [List.getD_eq_default _ _ (by simp [oneEach]; omega),
            List.getD_eq_default _ _ (by simp [oneEach]; omega)]
    exact perm_run n π C.gates (oneEach u v) (oneEach u (π v)) (by simp [oneEach])
      (by simp [oneEach]) hi C.output

theorem table_perm (n : ℕ) (π : Equiv.Perm (Fin n)) (s : ℕ)
    (h : RepSizeAtMost (fun u v : Fin n =>
      decide ((u.val + 1) % n = (π.symm v).val ∨ ((π.symm v).val + 1) % n = u.val)) s) :
    RepSizeAtMost
      (fun u v : Fin n => decide (v.val = (u.val + 1) % n ∨ u.val = (v.val + 1) % n)) s := by
  have h1 := rep_perm
    (fun u v : Fin n => decide ((u.val + 1) % n = v.val ∨ (v.val + 1) % n = u.val)) π h
  have e : (fun u v : Fin n => decide (v.val = (u.val + 1) % n ∨ u.val = (v.val + 1) % n)) =
      (fun u v : Fin n => decide ((u.val + 1) % n = v.val ∨ (v.val + 1) % n = u.val)) := by
    funext u v
    exact decide_eq_decide.2 ⟨fun h => h.imp Eq.symm Eq.symm, fun h => h.imp Eq.symm Eq.symm⟩
  rw [e]
  exact h1

theorem cover_exact_perm (n s : ℕ) (π : Equiv.Perm (Fin n)) (h3 : 3 ≤ n) (h4 : n ≠ 4) :
    RepSizeAtMost (fun u v : Fin n =>
      decide ((u.val + 1) % n = (π.symm v).val ∨ ((π.symm v).val + 1) % n = u.val)) s ↔
      5 * n ≤ 2 * s + 2 := by
  constructor
  · intro h
    exact Cyc.cycFloor2 n s h3 h4 (table_perm n π s h)
  · intro hs
    have hw := weight_two_upper n (s - n) h3 (by omega)
    have h := Cov.cover n (s - n)
      (fun a b : Fin n => decide ((a.val + 1) % n = b.val ∨ (b.val + 1) % n = a.val)) π
      (fun a b => decide_eq_decide.2 ⟨Or.symm, Or.symm⟩)
      (fun a => by have := succ_ne n (by omega) a; simp [this]) hw
    exact Cyc.repMono _ h (by omega)

theorem cover_to_weight_two_perm (n s : ℕ) (π : Equiv.Perm (Fin n)) (h3 : 3 ≤ n) (h4 : n ≠ 4)
    (h : RepSizeAtMost (fun u v : Fin n =>
      decide ((u.val + 1) % n = (π.symm v).val ∨ ((π.symm v).val + 1) % n = u.val)) s) :
    ∃ C : Circuit, Monotone2 C ∧ C.size + n ≤ s ∧
      (∀ a : Fin n, C.eval (List.ofFn fun i : Fin n => decide (i = a)) = false) ∧
      (∀ a b : Fin n, a ≠ b → C.eval (List.ofFn fun i : Fin n => decide (i = a ∨ i = b)) =
        decide ((a.val + 1) % n = b.val ∨ (b.val + 1) % n = a.val)) :=
  cover_to_weight_two n s h3 h4 (table_perm n π s h)

theorem perm_floor (n s : ℕ) (σ : Equiv.Perm (Fin n))
    (h2 : ∀ a, σ (σ a) ≠ a) (h4 : ∀ a, σ (σ (σ (σ a))) ≠ a)
    (h : RepSizeAtMost (fun u v : Fin n => decide (σ u = v ∨ σ v = u)) s) :
    5 * n ≤ 2 * s + 2 := by
  refine Cyc.floorG _ ?_ ?_ ?_ σ σ.injective ?_ s h
  · intro u u' hsub
    have a1 := hsub (σ u) (by simp)
    have a2 := hsub (σ.symm u) (by simp)
    simp only [decide_eq_true_eq] at a1 a2
    rcases a1 with a1 | a1
    · exact (σ.injective a1).symm
    · rcases a2 with a2 | a2
      · exfalso
        apply h4 u
        rw [a1, a2]
        simp
      · simpa using a2
  · intro v v' hsub
    have a1 := hsub (σ.symm v) (by simp)
    have a2 := hsub (σ v) (by simp)
    simp only [decide_eq_true_eq, Equiv.apply_symm_apply] at a1 a2
    rcases a1 with a1 | a1
    · exact a1
    · rcases a2 with a2 | a2
      · exfalso
        apply h4 v
        rw [a2, a1]
        simp
      · exact (σ.injective a2).symm
  · intro u v hA
    by_cases hv : v = σ u
    · refine ⟨σ.symm u, ?_, by simp⟩
      intro he
      apply h2 u
      rw [← hv, ← he]
      simp
    · exact ⟨σ u, fun he => hv he.symm, by simp⟩
  · intro u
    simp

theorem perm_weight_two_lower (n c : ℕ) (σ : Equiv.Perm (Fin n))
    (h1 : ∀ a, σ a ≠ a) (h2 : ∀ a, σ (σ a) ≠ a) (h4 : ∀ a, σ (σ (σ (σ a))) ≠ a)
    (h : ∃ C : Circuit, Monotone2 C ∧ C.size ≤ c ∧
      (∀ a : Fin n, C.eval (List.ofFn fun i : Fin n => decide (i = a)) = false) ∧
      (∀ a b : Fin n, a ≠ b → C.eval (List.ofFn fun i : Fin n => decide (i = a ∨ i = b)) =
        decide (σ a = b ∨ σ b = a))) :
    3 * n ≤ 2 * c + 2 := by
  have h0 := Cov.cover n c
    (fun a b : Fin n => decide (σ a = b ∨ σ b = a)) (Equiv.refl (Fin n))
    (fun a b => decide_eq_decide.2 ⟨Or.symm, Or.symm⟩)
    (fun a => by simp [h1 a]) h
  have h5 := perm_floor n (n + c) σ h2 h4 h0
  omega

theorem perm_weight_two_upper (n : ℕ) (σ : Equiv.Perm (Fin n)) (T : Finset (Fin n))
    (h1 : ∀ a, σ a ≠ a) (hT : ∀ a, a ∈ T ∨ σ a ∈ T) :
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ n + T.card - 1 ∧
      (∀ a : Fin n, C.eval (List.ofFn fun i : Fin n => decide (i = a)) = false) ∧
      (∀ a b : Fin n, a ≠ b → C.eval (List.ofFn fun i : Fin n => decide (i = a ∨ i = b)) =
        decide (σ a = b ∨ σ b = a)) := by
  classical
  let G : SimpleGraph (Fin n) := {
    Adj := fun u v => σ u = v ∨ σ v = u
    symm := ⟨by intro u v h; exact h.symm⟩
    loopless := ⟨by intro u h; exact h1 u (h.elim id id)⟩ }
  have cover : PEqualNP.MetaComplexity.CoverPromise.IsVertexCover G T := by
    intro u v h
    change σ u = v ∨ σ v = u at h
    rcases h with rfl | rfl
    · exact hT u
    · exact (hT v).symm
  have costE : G.edgeSet.ncard ≤ n := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    let E := (Finset.univ : Finset (Fin n)).image fun u => s(u, σ u)
    have hs : G.edgeFinset ⊆ E := by
      intro e; induction e using Sym2.inductionOn with
      | _ u v =>
        intro he
        have adj : σ u = v ∨ σ v = u := by
          have ha : G.Adj u v := by
            simpa only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using he
          exact ha
        rcases adj with rfl | rfl
        · exact Finset.mem_image.mpr ⟨u, by simp, rfl⟩
        · exact Finset.mem_image.mpr ⟨v, by simp, Sym2.eq_swap⟩
    exact (Finset.card_le_card hs).trans ((Finset.card_image_le).trans (by simp))
  obtain ⟨C, hM, hsem, hsize, -⟩ := Star.main n G T cover
  refine ⟨C, hM, by omega, ?_, ?_⟩
  · intro a
    have he := congrFun hsem (fun i : Fin n => decide (i = a))
    simpa [PEqualNP.MetaComplexity.circuitFun, PEqualNP.MetaComplexity.NestedCover.graphFun] using he
  · intro a b hab
    have he := congrFun hsem (fun i : Fin n => decide (i = a ∨ i = b))
    rw [show C.eval (List.ofFn (fun i : Fin n => decide (i = a ∨ i = b))) = _ from he]
    apply Bool.eq_iff_iff.mpr
    simp only [PEqualNP.MetaComplexity.NestedCover.graphFun, Finset.notMem_empty, false_and,
      exists_false, decide_false, Bool.false_or, decide_eq_true_eq]
    have adj : G.Adj a b ↔ (σ a = b ∨ σ b = a) := Iff.rfl
    constructor
    · rintro ⟨u, v, h, hu, hv⟩
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact (G.irrefl h).elim
      · exact adj.mp h
      · exact adj.mp h.symm
      · exact (G.irrefl h).elim
    · intro h; exact ⟨a, b, adj.mpr h, Or.inl rfl, Or.inr rfl⟩

theorem perm_exact (n : ℕ) (σ : Equiv.Perm (Fin n)) (T : Finset (Fin n))
    (h1 : ∀ a, σ a ≠ a) (h2 : ∀ a, σ (σ a) ≠ a) (h4 : ∀ a, σ (σ (σ (σ a))) ≠ a)
    (hT : ∀ a, a ∈ T ∨ σ a ∈ T) (hc : 2 * T.card ≤ n + 1) :
    (∀ s : ℕ, RepSizeAtMost (fun u v : Fin n => decide (σ u = v ∨ σ v = u)) s ↔
      5 * n ≤ 2 * s + 2) ∧
    (∀ c : ℕ, (∃ C : Circuit, Monotone2 C ∧ C.size ≤ c ∧
      (∀ a : Fin n, C.eval (List.ofFn fun i : Fin n => decide (i = a)) = false) ∧
      (∀ a b : Fin n, a ≠ b → C.eval (List.ofFn fun i : Fin n => decide (i = a ∨ i = b)) =
        decide (σ a = b ∨ σ b = a))) ↔ 3 * n ≤ 2 * c + 2) := by
  have up : ∀ c : ℕ, 3 * n ≤ 2 * c + 2 → ∃ C : Circuit, Monotone2 C ∧ C.size ≤ c ∧
      (∀ a : Fin n, C.eval (List.ofFn fun i : Fin n => decide (i = a)) = false) ∧
      (∀ a b : Fin n, a ≠ b → C.eval (List.ofFn fun i : Fin n => decide (i = a ∨ i = b)) =
        decide (σ a = b ∨ σ b = a)) := by
    intro c hc3
    obtain ⟨C, hM, hs, w1, w2⟩ := perm_weight_two_upper n σ T h1 hT
    exact ⟨C, hM, by omega, w1, w2⟩
  refine ⟨fun s => ⟨perm_floor n s σ h2 h4, fun hs => ?_⟩,
    fun c => ⟨perm_weight_two_lower n c σ h1 h2 h4, up c⟩⟩
  have h0 := Cov.cover n (s - n)
    (fun a b : Fin n => decide (σ a = b ∨ σ b = a)) (Equiv.refl (Fin n))
    (fun a b => decide_eq_decide.2 ⟨Or.symm, Or.symm⟩)
    (fun a => by simp [h1 a]) (up (s - n) (by omega))
  exact Cyc.repMono _ h0 (by omega)

end PEqualNP.Outside.L_meta_147747

theorem PEqualNP.Outside.L_meta_147747 :
    ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 9 ∧ (∀ a : Fin 7, C.eval (List.ofFn fun i : Fin 7 => decide (i = a)) = false) ∧ (∀ a b : Fin 7, a ≠ b → C.eval (List.ofFn fun i : Fin 7 => decide (i = a ∨ i = b)) = decide (b.val = (a.val + 1) % 7 ∨ a.val = (b.val + 1) % 7))) := by
  rintro ⟨C, hm, hs, h1, h2⟩
  have h := (PEqualNP.Outside.L_meta_147747.weight_two_exact 7 9 (by omega) (by omega)).mp
    ⟨C, hm, hs, h1, fun a b hab => (h2 a b hab).trans
      (decide_eq_decide.mpr ⟨fun h => h.imp Eq.symm Eq.symm, fun h => h.imp Eq.symm Eq.symm⟩)⟩
  omega
