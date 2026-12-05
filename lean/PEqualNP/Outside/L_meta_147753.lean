import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147753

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

theorem table_gap_arith (m k : ℕ) (hm : 3 ≤ m) (hk : 1 ≤ k) :
    let s := (5 * (m * k) + 1) / 2 - 1
    5 * (m * k) ≤ 2 * s + 2 ∧
      ∀ c : ℕ, m * k + k * ((m + 1) / 2) ≤ c + 1 →
        s + (m % 2) * (k / 2) ≤ c + m * k := by
  dsimp only
  have hp : 0 < m * k := Nat.mul_pos (by omega) (by omega)
  have hm2 : 2 * ((m + 1) / 2) = m + m % 2 := by omega
  have hb : m * k + 2 * ((m % 2) * (k / 2)) ≤ 2 * (k * ((m + 1) / 2)) := calc
    _ = m * k + (m % 2) * (2 * (k / 2)) := by ring
    _ ≤ m * k + (m % 2) * k :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
    _ = (m + m % 2) * k := (Nat.add_mul _ _ _).symm
    _ = _ := by rw [← hm2]; ring
  exact ⟨by omega, fun c hc => by omega⟩

namespace Paired

def coords (m k : ℕ) : Fin (m * k) ≃ Fin k × Fin m :=
  (finCongr (Nat.mul_comm m k)).trans finProdFinEquiv.symm

def nextPos {m : ℕ} (hm : 0 < m) (j : Fin m) : Fin m :=
  ⟨if j.val + 1 < m then j.val + 1 else 0, by split <;> omega⟩

def prevPos {m : ℕ} (hm : 0 < m) (j : Fin m) : Fin m :=
  ⟨if j.val = 0 then m - 1 else j.val - 1, by split <;> omega⟩

theorem next_cases {m : ℕ} (hm : 0 < m) (j : Fin m) :
    (nextPos hm j).val = j.val + 1 ∨
      (nextPos hm j).val = 0 ∧ j.val + 1 = m := by
  simp only [nextPos]
  split <;> omega

def posPerm {m : ℕ} (hm : 0 < m) : Equiv.Perm (Fin m) where
  toFun := nextPos hm
  invFun := prevPos hm
  left_inv j := by
    apply Fin.ext
    simp only [nextPos, prevPos]
    by_cases h : j.val + 1 < m
    · simp [h]
    · simp [h]
      omega
  right_inv j := by
    apply Fin.ext
    simp only [nextPos, prevPos]
    split_ifs <;> omega

def walk {m k : ℕ} (p : Equiv.Perm (Fin k)) (hm : 0 < m) : Equiv.Perm (Fin (m * k)) :=
  (coords m k).symm.permCongr (p.prodCongr (posPerm hm))

theorem coords_walk {m k : ℕ} (p : Equiv.Perm (Fin k)) (hm : 0 < m) (a : Fin (m * k)) :
    coords m k (walk p hm a) = (p (coords m k a).1, nextPos hm (coords m k a).2) := by
  exact (coords m k).apply_symm_apply _

theorem next_mod {m : ℕ} (hm : 0 < m) (j : Fin m) :
    (nextPos hm j).val = (j.val + 1) % m := by
  rcases next_cases hm j with h | ⟨h, e⟩
  · rw [Nat.mod_eq_of_lt (by have := (nextPos hm j).isLt; omega)]
    exact h
  · rw [h, e, Nat.mod_self]

theorem walk_eq_iff {m k : ℕ} (p : Equiv.Perm (Fin k)) (hm : 0 < m) (a b : Fin (m * k)) :
    walk p hm a = b ↔ (p (coords m k a).1).val = b.val / m ∧
      b.val % m = (a.val % m + 1) % m := by
  rw [← (coords m k).injective.eq_iff, coords_walk]
  rw [Prod.ext_iff, Fin.ext_iff, Fin.ext_iff, next_mod]
  change _ ∧ (a.val % m + 1) % m = b.val % m ↔ _
  tauto

theorem rotation_edge {m k : ℕ} (hm : 0 < m) (a b : Fin (m * k)) :
    (walk (Equiv.refl (Fin k)) hm a = b ∨ walk (Equiv.refl (Fin k)) hm b = a) ↔
      a.val / m = b.val / m ∧
        (b.val % m = (a.val % m + 1) % m ∨ a.val % m = (b.val % m + 1) % m) := by
  rw [walk_eq_iff, walk_eq_iff]
  change (_ ∧ _) ∨ (b.val / m = a.val / m ∧ _) ↔ _
  constructor
  · rintro (⟨h,e⟩ | ⟨h,e⟩)
    · exact ⟨h, Or.inl e⟩
    · exact ⟨h.symm, Or.inr e⟩
  · rintro ⟨h,e | e⟩
    · exact Or.inl ⟨h,e⟩
    · exact Or.inr ⟨h.symm,e⟩

theorem walk_periods {m k : ℕ} (p : Equiv.Perm (Fin k)) (hm : 3 ≤ m) (hne : m ≠ 4)
    (a : Fin (m * k)) :
    let σ : Equiv.Perm (Fin (m * k)) := walk p (by omega)
    σ a ≠ a ∧ σ (σ a) ≠ a ∧ σ (σ (σ (σ a))) ≠ a := by
  dsimp only
  have pos : 0 < m := by omega
  let j := (coords m k a).2
  let f := nextPos pos
  have step (x : Fin m) : (f x).val = x.val + 1 ∨
      (f x).val = 0 ∧ x.val + 1 = m := next_cases pos x
  have e1 : f j ≠ j := by
    intro h
    have he := congrArg Fin.val h
    rcases step j with u | u <;> omega
  have e2 : f (f j) ≠ j := by
    intro h
    have he := congrArg Fin.val h
    rcases step j with u | u <;> rcases step (f j) with v | v <;> omega
  have e4 : f (f (f (f j))) ≠ j := by
    intro h
    have he := congrArg Fin.val h
    rcases step j with u | u <;> rcases step (f j) with v | v <;>
      rcases step (f (f j)) with w | w <;> rcases step (f (f (f j))) with z | z <;> omega
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;>
    have he := congrArg (fun x => (coords m k x).2) h <;>
    simp only [coords_walk] at he
  · exact e1 he
  · exact e2 he
  · exact e4 he


def table (m k : ℕ) (u v : Fin (m * k)) : Bool :=
  decide (u.val / m = v.val / m ∧
    (v.val % m = (u.val % m + 1) % m ∨ u.val % m = (v.val % m + 1) % m))

theorem table_lower (m k s : ℕ) (hm : 3 ≤ m) (hne : m ≠ 4)
    (h : RepSizeAtMost (table m k) s) : 5 * (m * k) ≤ 2 * s + 2 := by
  let p := Equiv.refl (Fin k)
  have hp := walk_periods p hm hne
  apply perm_floor _ _ (walk p (by omega)) (fun a => (hp a).2.1) (fun a => (hp a).2.2)
  have he : (fun u v : Fin (m * k) => decide (walk p (by omega) u = v ∨ walk p (by omega) v = u)) =
      table m k := by
    funext u v
    exact decide_eq_decide.2 (rotation_edge (by omega) u v)
  exact he.symm ▸ h

def mirror (k : ℕ) : Equiv.Perm (Fin k) where
  toFun a := ⟨k - 1 - a.val, by have := a.isLt; omega⟩
  invFun a := ⟨k - 1 - a.val, by have := a.isLt; omega⟩
  left_inv a := Fin.ext (by dsimp; have := a.isLt; omega)
  right_inv a := Fin.ext (by dsimp; have := a.isLt; omega)

theorem mirror_eq {k : ℕ} (a b : Fin k) :
    (mirror k a).val = b.val ↔ a.val = (mirror k b).val := by
  change k - 1 - a.val = b.val ↔ a.val = k - 1 - b.val
  have := a.isLt
  have := b.isLt
  omega

def column (m k : ℕ) : Equiv.Perm (Fin (m * k)) :=
  (coords m k).symm.permCongr ((mirror k).prodCongr (Equiv.refl (Fin m)))

theorem coords_column {m k : ℕ} (a : Fin (m * k)) :
    coords m k (column m k a) = (mirror k (coords m k a).1, (coords m k a).2) :=
  (coords m k).apply_symm_apply _

theorem table_column {m k : ℕ} (hm : 0 < m) (u v : Fin (m * k)) :
    table m k u (column m k v) =
      decide (walk (mirror k) hm u = v ∨ walk (mirror k) hm v = u) := by
  apply decide_eq_decide.2
  rw [walk_eq_iff, walk_eq_iff]
  let x := coords m k u
  let y := coords m k v
  change (x.1.val = (coords m k (column m k v)).1.val ∧
    ((coords m k (column m k v)).2.val = (x.2.val + 1) % m ∨
      x.2.val = ((coords m k (column m k v)).2.val + 1) % m)) ↔
    ((mirror k x.1).val = y.1.val ∧ y.2.val = (x.2.val + 1) % m) ∨
    ((mirror k y.1).val = x.1.val ∧ x.2.val = (y.2.val + 1) % m)
  rw [coords_column, mirror_eq x.1 y.1]
  change (x.1.val = (mirror k y.1).val ∧ _) ↔ _
  constructor
  · rintro ⟨h, e | e⟩
    · exact Or.inl ⟨h, e⟩
    · exact Or.inr ⟨h.symm, e⟩
  · rintro (⟨h,e⟩ | ⟨h,e⟩)
    · exact ⟨h, Or.inl e⟩
    · exact ⟨h.symm, Or.inr e⟩

theorem cover_budget (m k : ℕ) :
    2 * (k / 2 * m + k % 2 * ((m + 1) / 2)) ≤ m * k + 1 := by
  have hk : 2 * (k / 2) + k % 2 = k := by omega
  calc
    _ = 2 * (k / 2) * m + k % 2 * (2 * ((m + 1) / 2)) := by ring
    _ ≤ 2 * (k / 2) * m + k % 2 * (m + 1) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
    _ = m * (2 * (k / 2) + k % 2) + k % 2 := by ring
    _ ≤ _ := by rw [hk]; omega

theorem walk_cover {m k : ℕ} (hm : 0 < m) :
    ∃ T : Finset (Fin (m * k)),
      (∀ a, a ∈ T ∨ walk (mirror k) hm a ∈ T) ∧ 2 * T.card ≤ m * k + 1 := by
  let low (p : Fin (k / 2) × Fin m) : Fin (m * k) :=
    (coords m k).symm (⟨p.1.val, by have := p.1.isLt; omega⟩, p.2)
  let mid (p : Fin (k % 2) × Fin ((m + 1) / 2)) : Fin (m * k) :=
    (coords m k).symm (⟨k / 2, by have := p.1.isLt; omega⟩,
      ⟨2 * p.2.val, by have := p.2.isLt; omega⟩)
  let T := Finset.univ.image (Sum.elim low mid)
  have low_mem (a : Fin (m * k)) (ht : (coords m k a).1.val < k / 2) : a ∈ T := by
    apply Finset.mem_image.mpr
    refine ⟨Sum.inl (⟨(coords m k a).1.val, ht⟩, (coords m k a).2), Finset.mem_univ _, ?_⟩
    exact (coords m k).symm_apply_apply a
  have mid_mem (a : Fin (m * k)) (hk : 0 < k % 2) (ht : (coords m k a).1.val = k / 2)
      (he : (coords m k a).2.val % 2 = 0) : a ∈ T := by
    let j := (coords m k a).2
    have hj := j.isLt
    change j.val % 2 = 0 at he
    let i : Fin ((m + 1) / 2) := ⟨j.val / 2, by omega⟩
    apply Finset.mem_image.mpr
    refine ⟨Sum.inr (⟨0, hk⟩, i), Finset.mem_univ _, ?_⟩
    apply (coords m k).injective
    change coords m k ((coords m k).symm _) = _
    rw [Equiv.apply_symm_apply]
    apply Prod.ext
    · exact Fin.ext ht.symm
    · apply Fin.ext
      change 2 * (j.val / 2) = j.val
      omega
  refine ⟨T, ?_, ?_⟩
  · intro a
    let t := (coords m k a).1
    let j := (coords m k a).2
    by_cases hl : t.val < k / 2
    · exact Or.inl (low_mem a hl)
    by_cases hr : (mirror k t).val < k / 2
    · exact Or.inr (low_mem _ (by rw [coords_walk]; exact hr))
    have ht := t.isLt
    have hmirror : (mirror k t).val = k - 1 - t.val := rfl
    have hk : 0 < k % 2 := by omega
    by_cases he : j.val % 2 = 0
    · exact Or.inl (mid_mem a hk (show t.val = k / 2 by omega) he)
    · apply Or.inr
      apply mid_mem _ hk
      · rw [coords_walk]
        change (mirror k t).val = k / 2
        omega
      · rw [coords_walk]
        change (nextPos hm j).val % 2 = 0
        rcases next_cases hm j with h | ⟨h,_⟩ <;> omega
  · have hcard : T.card ≤ k / 2 * m + k % 2 * ((m + 1) / 2) :=
      Finset.card_image_le.trans (by simp)
    exact (Nat.mul_le_mul_left 2 hcard).trans (cover_budget m k)

theorem table_exact (m k s : ℕ) (hm : 3 ≤ m) (hne : m ≠ 4) :
    RepSizeAtMost (table m k) s ↔ 5 * (m * k) ≤ 2 * s + 2 := by
  refine ⟨table_lower m k s hm hne, fun hs => ?_⟩
  have pos : 0 < m := by omega
  let σ := walk (mirror k) pos
  have hp := walk_periods (mirror k) hm hne
  obtain ⟨T, hT, hc⟩ := walk_cover (k := k) pos
  have he := perm_exact _ σ T (fun a => (hp a).1) (fun a => (hp a).2.1)
    (fun a => (hp a).2.2) hT hc
  apply rep_perm (table m k) (column m k).symm
  simpa only [Equiv.symm_symm, table_column pos] using (he.1 s).mpr hs

end Paired

namespace Tst

section

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Classical

abbrev Fn := (ℕ → Bool) → Bool

abbrev Ent := Fn × Fn × Fn × Bool

def bop (a p q : Bool) : Bool := if a then p && q else p || q

def Triv (f : Fn) : Prop := (∃ c : Bool, f = fun _ => c) ∨ ∃ i : ℕ, f = fun y => y i

def Src (L : List Ent) (u : Fn) : Prop := Triv u ∨ ∃ d ∈ L, d.1 = u

def Valid : List Ent → Prop
  | [] => True
  | e :: L => Valid L ∧ e.1 = (fun y => bop e.2.2.2 (e.2.1 y) (e.2.2.1 y)) ∧
      Src L e.2.1 ∧ Src L e.2.2.1

def Red (L : List Ent) : Prop :=
  Valid L ∧ (∀ e ∈ L, ¬ Triv e.1) ∧ (L.map Prod.fst).Nodup

theorem bop_idem : ∀ a q : Bool, bop a q q = q := by decide

theorem valid_append : ∀ (A B : List Ent), Valid (A ++ B) → Valid B := by
  intro A
  induction A with
  | nil => intro B h; exact h
  | cons e A ih => intro B h; exact ih B h.1

theorem valid_mid (A : List Ent) (e : Ent) (B : List Ent) (h : Valid (A ++ e :: B)) :
    e.1 = (fun y => bop e.2.2.2 (e.2.1 y) (e.2.2.1 y)) ∧ Src B e.2.1 ∧ Src B e.2.2.1 :=
  (valid_append A (e :: B) h).2

theorem mem_split {α : Type} {e : α} : ∀ {L : List α}, e ∈ L → ∃ A B, L = A ++ e :: B := by
  intro L h
  exact List.append_of_mem h

theorem chain (Pr : Fn → Prop)
    (hb : ∀ (a : Bool) (u v : Fn), Pr u → Pr v → Pr (fun y => bop a (u y) (v y))) :
    ∀ L : List Ent, Valid L →
      (∀ e ∈ L, Pr e.1 ∨ ((Triv e.2.1 → Pr e.2.1) ∧ (Triv e.2.2.1 → Pr e.2.2.1))) →
      ∀ e ∈ L, Pr e.1 := by
  intro L
  induction L with
  | nil => intro _ _ e he; simp at he
  | cons e0 L ih =>
    intro hV hyp e he
    have ihL := ih hV.1 (fun e he => hyp e (List.mem_cons_of_mem _ he))
    rcases List.mem_cons.mp he with rfl | he
    · rcases hyp e (List.mem_cons_self) with h | ⟨h1, h2⟩
      · exact h
      · obtain ⟨-, hf, hu, hv⟩ := hV
        have pu : Pr e.2.1 := by
          rcases hu with ht | ⟨d, hd, hdu⟩
          · exact h1 ht
          · rw [← hdu]; exact ihL d hd
        have pv : Pr e.2.2.1 := by
          rcases hv with ht | ⟨d, hd, hdv⟩
          · exact h2 ht
          · rw [← hdv]; exact ihL d hd
        rw [hf]; exact hb _ _ _ pu pv
    · exact ihL e he

theorem pruneE : ∀ M : List Ent, Valid M → ∃ L' : List Ent, Red L' ∧ L'.length ≤ M.length ∧
    (∀ e ∈ M, Triv e.1 ∨ ∃ d ∈ L', d.1 = e.1) ∧ (∀ d ∈ L', d ∈ M) := by
  intro M
  induction M with
  | nil => intro _; exact ⟨[], ⟨trivial, by simp, by simp⟩, le_refl _, by simp, by simp⟩
  | cons e M ih =>
    intro hV
    obtain ⟨L', hR, hlen, hcov, hsub⟩ := ih hV.1
    by_cases hx : Triv e.1 ∨ ∃ d ∈ L', d.1 = e.1
    · refine ⟨L', hR, by simp; omega, ?_, fun d hd => List.mem_cons_of_mem _ (hsub d hd)⟩
      intro e' he'
      rcases List.mem_cons.mp he' with rfl | he'
      · exact hx
      · exact hcov e' he'
    · have hsrc : ∀ u : Fn, Src M u → Src L' u := by
        intro u hu
        rcases hu with ht | ⟨d, hd, hdu⟩
        · exact Or.inl ht
        · rcases hcov d hd with ht | ⟨d', hd', hdd⟩
          · exact Or.inl (hdu ▸ ht)
          · exact Or.inr ⟨d', hd', hdd.trans hdu⟩
      refine ⟨e :: L', ⟨⟨hR.1, hV.2.1, hsrc _ hV.2.2.1, hsrc _ hV.2.2.2⟩, ?_, ?_⟩, by simp; omega, ?_, ?_⟩
      · intro e' he'
        rcases List.mem_cons.mp he' with rfl | he'
        · exact fun ht => hx (Or.inl ht)
        · exact hR.2.1 e' he'
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, hR.2.2⟩
        intro hmem
        obtain ⟨d, hd, hde⟩ := List.mem_map.mp hmem
        exact hx (Or.inr ⟨d, hd, hde⟩)
      · intro e' he'
        rcases List.mem_cons.mp he' with rfl | he'
        · exact Or.inr ⟨e', List.mem_cons_self, rfl⟩
        · rcases hcov e' he' with ht | ⟨d, hd, hdd⟩
          · exact Or.inl ht
          · exact Or.inr ⟨d, List.mem_cons_of_mem _ hd, hdd⟩
      · intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hsub d hd)


abbrev Proj (x : ℕ) : Fn := fun y => y x

def Mono (f : Fn) : Prop :=
  ∀ y y' : ℕ → Bool, (∀ k, y k = true → y' k = true) → f y = true → f y' = true

theorem bop_mono : ∀ a p q p' q' : Bool, (p = true → p' = true) → (q = true → q' = true) →
    bop a p q = true → bop a p' q' = true := by decide

theorem triv_mono {f : Fn} (h : Triv f) : Mono f := by
  rcases h with ⟨c, rfl⟩ | ⟨k, rfl⟩
  · intro y y' _ h; exact h
  · intro y y' hy h; exact hy k h


def Reads (e : Ent) (f : Fn) : Prop := e.2.1 = f ∨ e.2.2.1 = f

theorem valid_erase (B : List Ent) (w : Ent) : ∀ A : List Ent, Valid (A ++ w :: B) →
    (∀ e ∈ A, ¬ Reads e w.1) → Valid (A ++ B) := by
  intro A
  induction A with
  | nil => intro h _; exact h.1
  | cons e A ih =>
    intro h hn
    have src (u : Fn) (hu : Src (A ++ w :: B) u) (hne : u ≠ w.1) : Src (A ++ B) u := by
      rcases hu with ht | ⟨d, hd, eq⟩
      · exact Or.inl ht
      · simp only [List.mem_append, List.mem_cons] at hd
        rcases hd with hd | rfl | hd
        · exact Or.inr ⟨d, List.mem_append_left _ hd, eq⟩
        · exact False.elim (hne eq.symm)
        · exact Or.inr ⟨d, List.mem_append_right _ hd, eq⟩
    exact ⟨ih h.1 (fun d hd => hn d (List.mem_cons_of_mem _ hd)), h.2.1,
      src _ h.2.2.1 (fun he => hn e List.mem_cons_self (Or.inl he)),
      src _ h.2.2.2 (fun he => hn e List.mem_cons_self (Or.inr he))⟩

theorem mono_ent {L : List Ent} (hv : Valid L) {e : Ent} (he : e ∈ L) : Mono e.1 :=
  chain Mono (fun a _ _ hu hw y z h => bop_mono a _ _ _ _ (hu y z h) (hw y z h))
    L hv (fun _ _ => Or.inr ⟨triv_mono, triv_mono⟩) e he

def pt (a i : ℕ) := decide (i = a)
def pr (a b i : ℕ) := decide (i = a ∨ i = b)

def Away (x : ℕ) (y z : ℕ → Bool) : Prop := ∀ i, i ≠ x → y i = z i

theorem pair_away (x p : ℕ) : Away x (pt p) (pr x p) := by
  intro i hi
  simp [pt, pr, hi]

theorem agree_triv {x : ℕ} {y z : ℕ → Bool} (ha : Away x y z) {f : Fn}
    (ht : Triv f) (hne : f ≠ Proj x) : f y = f z := by
  rcases ht with ⟨b, rfl⟩ | ⟨i, rfl⟩
  · rfl
  · exact ha i (by rintro rfl; exact hne rfl)

theorem agree_chain {L : List Ent} (hv : Valid L) {x : ℕ} {y z : ℕ → Bool}
    (ha : Away x y z) (h : ∀ e ∈ L, Reads e (Proj x) → e.1 y = e.1 z) :
    ∀ e ∈ L, e.1 y = e.1 z := by
  apply chain (fun f => f y = f z) (fun a u v hu hv => congrArg₂ (bop a) hu hv) L hv
  intro e he
  by_cases hr : Reads e (Proj x)
  · exact Or.inl (h e he hr)
  · exact Or.inr ⟨fun ht => agree_triv ha ht (fun h => hr (Or.inl h)),
      fun ht => agree_triv ha ht (fun h => hr (Or.inr h))⟩

theorem oldest {α : Type} (P : α → Prop) : ∀ L : List α, (∃ e ∈ L, P e) →
    ∃ A w B, L = A ++ w :: B ∧ P w ∧ ∀ d ∈ B, ¬ P d := by
  intro L
  induction L with
  | nil => simp
  | cons e L ih =>
    intro h
    by_cases hL : ∃ d ∈ L, P d
    · obtain ⟨A,w,B,he,hw,hB⟩ := ih hL
      exact ⟨e :: A,w,B,by rw [he]; rfl,hw,hB⟩
    · obtain ⟨w,hw,hp⟩ := h
      rcases List.mem_cons.mp hw with rfl | hm
      · exact ⟨[],w,L,rfl,hp,fun d hd hh => hL ⟨d,hd,hh⟩⟩
      · exact False.elim (hL ⟨w,hm,hp⟩)

theorem bop_comm : ∀ a p q : Bool, bop a p q = bop a q p := by decide

theorem proj_inj : Function.Injective Proj := by
  intro a b h
  have eq := congrFun h (pt a)
  simpa [pt,eq_comm] using eq

def PT {n : ℕ} (E : Fin n → Fin n → Prop) (f : Fn) : Prop :=
  Mono f ∧ (∀ a : Fin n, f (pt a) = false) ∧
    ∀ a b : Fin n, a ≠ b → (f (pr a b) = true ↔ E a b)

theorem essential {n} {E : Fin n → Fin n → Prop} {f : Fn} (hf : PT E f)
    (hi : ∀ a, ¬ E a a)
    (h4 : ∀ a r, a ≠ r → ¬ E a r → ∃ p, E a p ∧ p ≠ r ∧ ¬ E r p)
    {a r : Fin n} (hne : a ≠ r) :
    ∃ y z, Away a y z ∧ y r = true ∧ z r = true ∧ f y = false ∧ f z = true := by
  by_cases h : E a r
  · exact ⟨pt r, pr a r, pair_away _ _, by simp [pt], by simp [pr], hf.2.1 r,
      (hf.2.2 a r hne).2 h⟩
  · obtain ⟨p,hp,hpr,hrp⟩ := h4 a r hne h
    have hap : a ≠ p := by
      rintro rfl
      exact hi a hp
    let z (i : ℕ) := decide (i = a.val ∨ i = r.val ∨ i = p.val)
    refine ⟨pr r p,z,?_,by simp [pr],by simp [z],?_,hf.1 (pr a p) z ?_ ((hf.2.2 a p hap).2 hp)⟩
    · intro i hi
      simp [pr,z,hi]
    · cases hval : f (pr r p)
      · rfl
      · exact False.elim (hrp ((hf.2.2 r p hpr.symm).1 hval))
    · intro i hi
      rcases of_decide_eq_true hi with h | h <;> simp [z,h]

theorem agree_outside {D : Finset Fn} {y z : ℕ → Bool}
    (ht : ∀ f, Triv f → f ∉ D → f y = f z) :
    ∀ L : List Ent, Valid L →
    (∀ e ∈ L, e.1 ∉ D → e.1 y = e.1 z ∨
      ((e.2.1 ∈ D → e.2.1 y = e.2.1 z) ∧
       (e.2.2.1 ∈ D → e.2.2.1 y = e.2.2.1 z))) →
    ∀ f, Src L f → f ∉ D → f y = f z := by
  intro L
  induction L with
  | nil =>
    intro _ _ f hs h
    rcases hs with htr | ⟨d,hd,-⟩
    · exact ht f htr h
    · simp at hd
  | cons w B ih =>
    intro hv he f hs hf
    have tail := ih hv.1 (fun d hd => he d (List.mem_cons_of_mem _ hd))
    rcases hs with htr | ⟨d,hd,rfl⟩
    · exact ht f htr hf
    rcases List.mem_cons.mp hd with rfl | hd
    · rcases he d List.mem_cons_self hf with h | ⟨hu,hv'⟩
      · exact h
      have operand (v : Fn) (hs : Src B v) (h : v ∈ D → v y = v z) : v y = v z := by
        by_cases hm : v ∈ D
        · exact h hm
        · exact tail v hs hm
      have eq := congrArg₂ (bop d.2.2.2) (operand _ hv.2.2.1 hu) (operand _ hv.2.2.2 hv')
      simpa only [hv.2.1] using eq
    · exact tail _ (Or.inr ⟨d,hd,rfl⟩) hf

theorem cut_agree {D : Finset Fn} {x : ℕ} {y z : ℕ → Bool} {L : List Ent}
    (hv : Valid L) (hx : Proj x ∈ D) (ha : Away x y z)
    (h : ∀ e ∈ L, e.1 ∉ D → ∀ d ∈ D, Reads e d → e.1 y = e.1 z) :
    ∀ f, Src L f → f ∉ D → f y = f z := by
  apply agree_outside (fun f ht hn => agree_triv ha ht (by rintro rfl; exact hn hx)) L hv
  intro e he hn
  by_cases hu : e.2.1 ∈ D
  · exact Or.inl (h e he hn _ hu (Or.inl rfl))
  by_cases hw : e.2.2.1 ∈ D
  · exact Or.inl (h e he hn _ hw (Or.inr rfl))
  exact Or.inr ⟨fun hm => (hu hm).elim, fun hm => (hw hm).elim⟩

def Sol (f : Fn) (L : List Ent) : Prop := Valid L ∧ Src L f

def Tight (f : Fn) (L : List Ent) : Prop := ∀ M, Sol f M → L.length ≤ M.length

theorem used {L : List Ent} {c d : Ent} (ht : Tight c.1 L)
    (hv : Valid L) (hc : c ∈ L) (hd : d ∈ L) (hn : d ≠ c) :
    ∃ e ∈ L, Reads e d.1 := by
  obtain ⟨A,B,rfl⟩ := mem_split hd
  by_contra h
  have hV := valid_erase B d A hv (fun e he hr => h ⟨e,List.mem_append_left _ he,hr⟩)
  have hm : c ∈ A ++ B := by
    simpa only [List.mem_append,List.mem_cons,hn.symm, false_or] using hc
  have := ht (A ++ B) ⟨hV,Or.inr ⟨c,hm,rfl⟩⟩
  simp at this

theorem minimum_red {f : Fn} (hnt : ¬ Triv f) {M : List Ent} (hM : Sol f M) :
    ∃ L : List Ent, Red L ∧ L.length ≤ M.length ∧ Tight f L ∧ ∃ c ∈ L, c.1 = f := by
  classical
  let P (n : ℕ) := ∃ L : List Ent, Sol f L ∧ L.length = n
  have hex : ∃ n, P n := ⟨M.length,M,hM,rfl⟩
  obtain ⟨A,hA,hlen⟩ := Nat.find_spec hex
  have least : Tight f A := fun B hB => hlen ▸ Nat.find_min' hex ⟨B,hB,rfl⟩
  obtain ⟨L,hR,hl,hcov,_⟩ := pruneE A hA.1
  rcases hA.2 with hx | ⟨e,he,rfl⟩
  · exact False.elim (hnt hx)
  rcases hcov e he with hx | ⟨d,hd,eq⟩
  · exact False.elim (hnt hx)
  exact ⟨L,hR,hl.trans (least M hM),fun B hB => hl.trans (least B hB),d,hd,eq⟩

def Single {n : ℕ} (a : Fin n) (u : Fn) : Prop :=
  u (pt a) = true ∧ ∀ r : Fin n, r ≠ a → u (pt r) = false

def Multi (L : List Ent) (u : Fn) : Prop :=
  ∃ d ∈ L, ∃ e ∈ L, d ≠ e ∧ Reads d u ∧ Reads e u

def Marked {n} (L : List Ent) (a : Fin n) : Prop :=
  ∃ u, (u = Proj a ∨ ∃ e ∈ L, e.1 = u) ∧ Single a u ∧ Multi L u

def Stopped {n} (E : Fin n → Fin n → Prop) (L : List Ent) (a : Fin n) : Prop :=
  (∃ g, Src L g ∧ g (fun _ => false) = false ∧ ∀ p, E a p → g (pt p) = true) ∧
  ∀ v, Src L v → v (fun _ => false) = false → v (pt a) = true → Single a v

theorem walk {n} {E : Fin n → Fin n → Prop} {L : List Ent} {c : Ent} {a : Fin n}
    (hr : Red L) (hc : c ∈ L) (hf : PT E c.1)
    (hi : ∀ b, ¬ E b b) (hn : ∃ p, E a p)
    (h4 : ∀ b r, b ≠ r → ¬ E b r → ∃ p, E b p ∧ p ≠ r ∧ ¬ E r p) :
    Marked L a ∨ Stopped E L a := by
  classical
  let leftOver (D : Finset Fn) := L.toFinset.filter fun e => e.1 ∉ D
  have go (k : ℕ) (D : Finset Fn) (u : Fn) (hk : (leftOver D).card = k)
      (ha : Proj a ∈ D) (hu : u ∈ D) (hs : ∀ f ∈ D, Single a f)
      (hw : u = Proj a ∨ ∃ e ∈ L, e.1 = u)
      (hfront : ∀ e ∈ L, e.1 ∉ D → ∀ v ∈ D, Reads e v → v = u) :
      Marked L a ∨ Stopped E L a := by
    induction k using Nat.strong_induction_on generalizing D u with
    | ind k ih =>
      by_cases hm : Multi L u
      · exact Or.inl ⟨u,hw,hs u hu,hm⟩
      have hcout : c.1 ∉ D := by
        intro h
        have hh := (hs _ h).1
        rw [hf.2.1] at hh
        contradiction
      let P (e : Ent) := e.1 ∉ D ∧ Reads e u
      have hex : ∃ e ∈ L, P e := by
        by_contra hh
        obtain ⟨p,hp⟩ := hn
        have hap : a ≠ p := by rintro rfl; exact hi a hp
        have he := cut_agree hr.1 ha (pair_away a p) (by
          intro e he ho v hv hv'
          exact False.elim (hh ⟨e,he,ho,hfront e he ho v hv hv' ▸ hv'⟩))
          c.1 (Or.inr ⟨c,hc,rfl⟩) hcout
        rw [hf.2.1, (hf.2.2 a p hap).2 hp] at he
        contradiction
      obtain ⟨A,w,B,hL,⟨hout,hread⟩,hold⟩ := oldest P L hex
      have hwL : w ∈ L := by rw [hL]; simp
      have sub (d : Ent) (hd : d ∈ B) : d ∈ L := by
        rw [hL]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hd)
      have unique (e : Ent) (he : e ∈ L) (h : Reads e u) : e = w := by
        by_contra hd
        exact hm ⟨e,he,w,hwL,hd,h,hread⟩
      have onlyW (e : Ent) (he : e ∈ L) (ho : e.1 ∉ D) (v : Fn) (hv : v ∈ D)
          (h : Reads e v) : e = w := unique e he (hfront e he ho v hv h ▸ h)
      have blocked {y z} (haway : Away a y z) (heq : w.1 y = w.1 z) :
          ∀ v, Src L v → v ∉ D → v y = v z :=
        cut_agree hr.1 ha haway (fun e he ho v hv h => onlyW e he ho v hv h ▸ heq)
      have valid : Valid (A ++ w :: B) := hL ▸ hr.1
      obtain ⟨hval,hleft,hright⟩ := valid_mid A w B valid
      obtain ⟨g,hg,hrg,eq⟩ : ∃ g, Src B g ∧ Reads w g ∧
          w.1 = fun y => bop w.2.2.2 (u y) (g y) := by
        rcases hread with h | h
        · exact ⟨_,hright,Or.inr rfl,by rw [hval,h]⟩
        · exact ⟨_,hleft,Or.inl rfl,by rw [hval,h]; funext y; exact bop_comm _ _ _⟩
      have hgOut : g ∉ D := by
        intro h
        have hgu := hfront w hwL hout g h hrg
        have he : w.1 = u := by rw [eq,hgu]; funext y; exact bop_idem _ _
        exact hout (he ▸ hu)
      have independent {y z} (haway : Away a y z) : g y = g z := by
        apply cut_agree (valid_append A (w :: B) valid).1 ha haway _ g hg hgOut
        intro e he ho v hv h
        exact False.elim (hold e he ⟨ho,hfront e (sub e he) ho v hv h ▸ h⟩)
      have hgL : Src L g := by
        rcases hg with ht | ⟨e,he,rfl⟩
        · exact Or.inl ht
        · exact Or.inr ⟨e,sub e he,rfl⟩
      have mg : Mono g := by
        rcases hgL with ht | ⟨e,he,rfl⟩
        · exact triv_mono ht
        · exact mono_ent hr.1 he
      cases hop : w.2.2.2
      · have eqOr : w.1 = fun y => u y || g y := by rw [eq,hop]; rfl
        have sw : Single a w.1 := by
          refine ⟨by simp [eqOr,(hs u hu).1],?_⟩
          intro r hra
          cases hgpt : g (pt r)
          · simp [eqOr,hgpt,(hs u hu).2 r hra]
          · obtain ⟨y,z,haway,hy,hz,hfy,hfz⟩ := essential hf hi h4 hra.symm
            have on (t : ℕ → Bool) (ht : t r = true) : g t = true :=
              mg (pt r) t (fun i hi => of_decide_eq_true hi ▸ ht) hgpt
            have hh := blocked haway (by simp [eqOr,on y hy,on z hz]) c.1
              (Or.inr ⟨c,hc,rfl⟩) hcout
            rw [hfy,hfz] at hh
            contradiction
        let D' := insert w.1 D
        have hlt : (leftOver D').card < k := by
          rw [← hk]
          apply Finset.card_lt_card
          refine (Finset.ssubset_iff_of_subset ?_).2 ?_
          · intro e he
            obtain ⟨hm,ho⟩ := Finset.mem_filter.mp he
            exact Finset.mem_filter.mpr ⟨hm,fun h => ho (Finset.mem_insert_of_mem h)⟩
          · exact ⟨w,by simp [leftOver,hwL,hout],by simp [leftOver,D']⟩
        apply ih _ hlt D' w.1 rfl (Finset.mem_insert_of_mem ha) (Finset.mem_insert_self _ _)
        · intro f h
          rcases Finset.mem_insert.mp h with rfl | h
          · exact sw
          · exact hs _ h
        · exact Or.inr ⟨w,hwL,rfl⟩
        · intro e he ho v hv h
          rcases Finset.mem_insert.mp hv with h' | h'
          · exact h'
          · have hh := onlyW e he (fun hm => ho (Finset.mem_insert_of_mem hm)) v h' h
            exact False.elim (ho (hh ▸ Finset.mem_insert_self _ _))
      · have eqAnd : w.1 = fun y => u y && g y := by rw [eq,hop]; rfl
        have gz : g (fun _ => false) = false := by
          cases h : g (fun _ => false)
          · rfl
          · have on (y : ℕ → Bool) : g y = true := mg _ y (by simp) h
            have hh : w.1 = u := by funext y; simp [eqAnd,on]
            exact False.elim (hout (hh ▸ hu))
        have away0 : Away a (pt a) (fun _ => false) := by intro i hi; simp [pt,hi]
        have ga := (independent away0).trans gz
        refine Or.inr ⟨⟨g,hgL,gz,?_⟩,?_⟩
        · intro p hp
          have hap : a ≠ p := by rintro rfl; exact hi a hp
          cases h : g (pt p)
          · have hpair := (independent (pair_away a p)).symm.trans h
            have hh := blocked (pair_away a p) (by simp [eqAnd,h,hpair]) c.1
              (Or.inr ⟨c,hc,rfl⟩) hcout
            rw [hf.2.1,(hf.2.2 a p hap).2 hp] at hh
            contradiction
          · rfl
        · intro v hv hz hvpt
          by_cases h : v ∈ D
          · exact hs v h
          · have hh := blocked away0 (by simp [eqAnd,ga,gz]) v hv h
            rw [hvpt,hz] at hh
            contradiction
  apply go _ {Proj a} (Proj a) rfl (by simp) (by simp)
  · intro f h
    obtain rfl := Finset.mem_singleton.mp h
    exact ⟨by simp [pt],fun r h => by simp [pt,show a.val ≠ r.val from fun e => h (Fin.ext e.symm)]⟩
  · exact Or.inl rfl
  · intro e he ho v hv _
    exact Finset.mem_singleton.mp hv

theorem marked_cover {n} {E : Fin n → Fin n → Prop} {L : List Ent} {c : Ent}
    (hr : Red L) (hc : c ∈ L) (hf : PT E c.1)
    (hi : ∀ a, ¬ E a a) (h2 : ∀ a, ∃ p q, p ≠ q ∧ E a p ∧ E a q)
    (h4 : ∀ a r, a ≠ r → ¬ E a r → ∃ p, E a p ∧ p ≠ r ∧ ¬ E r p) :
    ∀ a b, E a b → Marked L a ∨ Marked L b := by
  have dichotomy (a : Fin n) : Marked L a ∨ Stopped E L a := by
    obtain ⟨p,q,_,hp,_⟩ := h2 a
    exact walk hr hc hf hi ⟨p,hp⟩ h4
  intro a b hab
  rcases dichotomy a with h | ⟨⟨g,hg,hz,hon⟩,_⟩
  · exact Or.inl h
  rcases dichotomy b with h | ⟨_,hs⟩
  · exact Or.inr h
  have single := hs g hg hz (hon b hab)
  obtain ⟨p,q,hpq,hp,hq⟩ := h2 a
  have eqb (r : Fin n) (h : E a r) : r = b := by
    by_contra hn
    exact Bool.false_ne_true ((single.2 r hn).symm.trans (hon r h))
  exact False.elim (hpq ((eqb p hp).trans (eqb q hq).symm))

theorem slot_bound {n} {E : Fin n → Fin n → Prop} {L : List Ent} {c : Ent}
    (hr : Red L) (hc : c ∈ L) (hf : PT E c.1) (ht : Tight c.1 L)
    (hi : ∀ a, ¬ E a a) (hn : ∀ a, ∃ p, E a p) (M : Finset (Fin n))
    (hM : ∀ a ∈ M, Marked L a) : n + M.card ≤ L.length + 1 := by
  classical
  let D := L.toFinset
  let I := (Finset.univ : Finset (Fin n)).image fun a => Proj a.val
  let F := (L.map Prod.fst).toFinset.erase c.1
  let R := I ∪ F
  let count (f : Fn) := (D.filter fun e => Reads e f).card
  have memF {f : Fn} (h : f ∈ F) : ∃ e ∈ L, e.1 = f :=
    List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_erase.mp h).2)
  have disj : Disjoint I F := by
    apply Finset.disjoint_left.mpr
    intro f hI hF
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hI
    obtain ⟨e,he,eq⟩ := memF hF
    exact hr.2.1 e he (Or.inr ⟨a.val,eq⟩)
  have ci : I.card = n := by
    rw [Finset.card_image_of_injective _ (fun a b h => Fin.ext (proj_inj h))]
    simp
  have cf : F.card + 1 = L.length := by
    have hmem := List.mem_toFinset.mpr (List.mem_map_of_mem (f := Prod.fst) hc)
    change ((L.map Prod.fst).toFinset.erase c.1).card + 1 = _
    rw [Finset.card_erase_add_one hmem,List.toFinset_card_of_nodup hr.2.2,List.length_map]
  have cr : R.card = I.card + F.card := Finset.card_union_of_disjoint disj
  have reader (f : Fn) (h : f ∈ R) : ∃ e ∈ L, Reads e f := by
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨p,hp⟩ := hn a
      have hap : a ≠ p := by rintro rfl; exact hi a hp
      by_contra hno
      have eq := agree_chain hr.1 (pair_away a p) (fun e he h => (hno ⟨e,he,h⟩).elim) c hc
      rw [hf.2.1,(hf.2.2 a p hap).2 hp] at eq
      contradiction
    · obtain ⟨e,he,rfl⟩ := memF h
      exact used ht hr.1 hc he (fun eq => (Finset.mem_erase.mp h).1 (congrArg Prod.fst eq))
  let U := R.filter (Multi L)
  let charge (a : Fin n) : Fn := if h : Marked L a then Classical.choose h else Proj a
  have spec (a : Fin n) (ha : a ∈ M) :
      (charge a = Proj a ∨ ∃ e ∈ L, e.1 = charge a) ∧ Single a (charge a) ∧ Multi L (charge a) := by
    simpa [charge,hM a ha] using Classical.choose_spec (hM a ha)
  have cm : M.card ≤ U.card := by
    apply Finset.card_le_card_of_injOn charge
    · intro a ha
      obtain ⟨hw,hs,hm⟩ := spec a ha
      refine Finset.mem_filter.mpr ⟨?_,hm⟩
      rcases hw with h | ⟨e,he,eq⟩
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,h.symm⟩)
      · apply Finset.mem_union_right
        apply Finset.mem_erase.mpr
        refine ⟨?_,List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,he,eq⟩)⟩
        intro h
        exact Bool.false_ne_true ((hf.2.1 a).symm.trans (h ▸ hs.1))
    · intro a ha b hb eq
      by_contra h
      have hb' := (spec b hb).2.1.2 a h
      rw [← eq,(spec a ha).2.1.1] at hb'
      contradiction
  have lower : R.card + U.card ≤ ∑ f ∈ R, count f := by
    calc
      R.card + U.card = ∑ f ∈ R, (1 + if Multi L f then 1 else 0) := by
        rw [Finset.sum_add_distrib]
        simp only [U,Finset.card_filter,Finset.sum_const,smul_eq_mul,mul_one]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro f h
        by_cases hm : Multi L f
        · obtain ⟨d,hd,e,he,hne,h1,h2⟩ := hm
          have htwo : 2 ≤ count f := Finset.one_lt_card.mpr
            ⟨d,by simp [D,hd,h1],e,by simp [D,he,h2],hne⟩
          split_ifs <;> omega
        · obtain ⟨e,he,hh⟩ := reader f h
          have hpos : 0 < count f := Finset.card_pos.mpr ⟨e,by simp [D,he,hh]⟩
          simp [hm]; omega
  have swap : (∑ f ∈ R, count f) = ∑ e ∈ D, (R.filter (Reads e)).card := by
    simp only [count,Finset.card_filter]
    exact Finset.sum_comm
  have upper : (∑ e ∈ D, (R.filter (Reads e)).card) ≤ ∑ _e ∈ D, 2 := by
    apply Finset.sum_le_sum
    intro e _
    have sub : R.filter (Reads e) ⊆ {e.2.1,e.2.2.1} := by
      intro f h
      simpa [Reads,eq_comm] using (Finset.mem_filter.mp h).2
    exact (Finset.card_le_card sub).trans Finset.card_le_two
  have hD : D.card ≤ L.length := List.toFinset_card_le L
  rw [swap] at lower
  simp only [Finset.sum_const,smul_eq_mul] at upper
  omega

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w =
      wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

theorem split_at {α : Type} : ∀ (l : List α) (p : ℕ) (g : α), l[p]? = some g →
    ∃ pre post, l = pre ++ g :: post ∧ pre.length = p := by
  intro l
  induction l with
  | nil => intro p g h; simp at h
  | cons x l ih =>
    intro p g h
    cases p with
    | zero =>
      simp at h
      subst h
      exact ⟨[], l, rfl, rfl⟩
    | succ p =>
      simp at h
      obtain ⟨pre, post, rfl, rfl⟩ := ih p g h
      exact ⟨x :: pre, post, rfl, rfl⟩

theorem gate_value {d : ℕ} (C : Circuit) (x : Fin d → Bool) (p : Nat) (g : Gate)
    (hp : C.gates[p]? = some g) :
    (C.wires (List.ofFn x)).getD (d + p) false =
      g.op.eval (g.inputs.map fun a =>
        if a < d + p then (C.wires (List.ofFn x)).getD a false else false) := by
  obtain ⟨pre, post, hgs, plen⟩ := split_at C.gates p g hp
  let w := wiresFrom pre (List.ofFn x)
  have wl : w.length = d + p := by simp [w, length_wiresFrom, plen]
  simp only [Circuit.wires, hgs, List.foldl_append, List.foldl_cons]
  change (wiresFrom post (w ++ [g.op.eval (g.inputs.map (fun i => w.getD i false))])).getD
        (d + p) false = _
  rw [getD_wiresFrom _ _ _ (by simp [wl])]
  have headValue : (w ++ [g.op.eval (g.inputs.map (fun i => w.getD i false))]).getD (d + p) false =
      g.op.eval (g.inputs.map (fun i => w.getD i false)) := by rw [← wl]; simp
  rw [headValue]
  congr 1
  apply List.map_congr_left
  intro a ha
  by_cases h : a < d + p
  · simp only [h, ↓reduceIte]
    change w.getD a false = (wiresFrom post
           (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])).getD a false
    rw [getD_wiresFrom post (w ++ [_]) a (by simp [wl]; omega)]
    rw [List.getD_append _ _ _ _ (by simpa [wl] using h)]
  · simp only [h, ↓reduceIte]
    rw [List.getD_eq_default _ _ (by omega)]

def W (C : Circuit) (d : ℕ) (p : ℕ) : Fn :=
  fun y => (C.wires (List.ofFn (fun i : Fin d => y i))).getD p false

theorem W_input (C : Circuit) (d p : ℕ) (hp : p < d) : W C d p = fun y => y p := by
  funext y
  show (wiresFrom C.gates (List.ofFn (fun i : Fin d => y i))).getD p false = y p
  rw [getD_wiresFrom _ _ _ (by simpa using hp)]
  simp [hp]

theorem W_big (C : Circuit) (d p : ℕ) (hp : d + C.gates.length ≤ p) : W C d p = fun _ => false := by
  funext y
  show (wiresFrom C.gates (List.ofFn (fun i : Fin d => y i))).getD p false = false
  rw [List.getD_eq_default]
  rw [length_wiresFrom]; simpa using hp

theorem gate_ent (C : Circuit) (hm : Monotone2 C) (d p : ℕ) (g : Gate)
    (hp : C.gates[p]? = some g) :
    ∃ (u v : Fn) (a : Bool), W C d (d + p) = (fun y => bop a (u y) (v y)) ∧
      (Triv u ∨ ∃ q < p, u = W C d (d + q)) ∧ (Triv v ∨ ∃ q < p, v = W C d (d + q)) := by
  have gv : ∀ y : ℕ → Bool, W C d (d + p) y =
      g.op.eval (g.inputs.map fun a => if a < d + p then W C d a y else false) :=
    fun y => gate_value C (fun i : Fin d => y i) p g hp
  have src : ∀ a : ℕ, Triv (fun y => if a < d + p then W C d a y else false) ∨
      ∃ q < p, (fun y => if a < d + p then W C d a y else false) = W C d (d + q) := by
    intro a
    by_cases h1 : a < d
    · left; right
      refine ⟨a, ?_⟩
      funext y
      have h2 : a < d + p := by omega
      simp only [h2, ↓reduceIte]
      rw [W_input C d a h1]
    · by_cases h2 : a < d + p
      · right
        refine ⟨a - d, by omega, ?_⟩
        funext y
        have e : d + (a - d) = a := by omega
        simp only [h2, ↓reduceIte, e]
      · left; left
        exact ⟨false, by funext y; simp only [h2, ↓reduceIte]⟩
  obtain ⟨hop, hlen⟩ := hm g (List.mem_of_getElem? hp)
  have hop' : g.op = GateOp.and ∨ g.op = GateOp.or := by simpa using hop
  rcases hi : g.inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · rcases hop' with ho | ho
    · exact ⟨fun _ => true, fun _ => true, true, by funext y; rw [gv y, hi, ho]; rfl,
        Or.inl (Or.inl ⟨true, rfl⟩), Or.inl (Or.inl ⟨true, rfl⟩)⟩
    · exact ⟨fun _ => false, fun _ => false, false, by funext y; rw [gv y, hi, ho]; rfl,
        Or.inl (Or.inl ⟨false, rfl⟩), Or.inl (Or.inl ⟨false, rfl⟩)⟩
  · refine ⟨_, _, true, ?_, src a, src a⟩
    funext y
    rw [gv y, hi]
    rcases hop' with ho | ho <;> rw [ho] <;> simp [GateOp.eval, bop]
  · rcases hop' with ho | ho
    · refine ⟨_, _, true, ?_, src a, src b⟩
      funext y
      rw [gv y, hi, ho]; simp [GateOp.eval, bop]
    · refine ⟨_, _, false, ?_, src a, src b⟩
      funext y
      rw [gv y, hi, ho]; simp [GateOp.eval, bop]
  · rw [hi] at hlen; simp at hlen

theorem prog (C : Circuit) (hm : Monotone2 C) (d : ℕ) : ∀ m : ℕ, m ≤ C.gates.length →
    ∃ L : List Ent, Valid L ∧ L.length = m ∧ ∀ q < m, ∃ e ∈ L, e.1 = W C d (d + q) := by
  intro m
  induction m with
  | zero => intro _; exact ⟨[], trivial, rfl, by intro q hq; omega⟩
  | succ m ih =>
    intro hle
    obtain ⟨L, hV, hlen, hall⟩ := ih (by omega)
    have hlt : m < C.gates.length := by omega
    obtain ⟨u, v, a, hf, hu, hv⟩ := gate_ent C hm d m (C.gates[m]) (List.getElem?_eq_getElem hlt)
    have hsrc : ∀ w : Fn, (Triv w ∨ ∃ q < m, w = W C d (d + q)) → Src L w := by
      intro w hw
      rcases hw with ht | ⟨q, hq, rfl⟩
      · exact Or.inl ht
      · exact Or.inr (hall q hq)
    refine ⟨(W C d (d + m), u, v, a) :: L, ⟨hV, hf, hsrc u hu, hsrc v hv⟩, by simp [hlen], ?_⟩
    intro q hq
    by_cases hqm : q = m
    · subst hqm; exact ⟨_, List.mem_cons_self, rfl⟩
    · obtain ⟨e, he, hee⟩ := hall q (by omega)
      exact ⟨e, List.mem_cons_of_mem _ he, hee⟩

theorem wire_mono (C : Circuit) (hm : Monotone2 C) (d p : ℕ) : Mono (W C d p) := by
  by_cases h1 : p < d
  · rw [W_input C d p h1]; exact triv_mono (Or.inr ⟨p, rfl⟩)
  by_cases h2 : d + C.gates.length ≤ p
  · rw [W_big C d p h2]; exact triv_mono (Or.inl ⟨false, rfl⟩)
  obtain ⟨L, hV, -, hall⟩ := prog C hm d C.gates.length (le_refl _)
  obtain ⟨e, he, hee⟩ := hall (p - d) (by omega)
  have e' : d + (p - d) = p := by omega
  rw [e'] at hee
  rw [← hee]
  exact chain Mono (fun a u v hu hv y y' hy h => bop_mono a _ _ _ _ (hu y y' hy) (hv y y' hy) h)
    L hV (fun e _ => Or.inr ⟨triv_mono, triv_mono⟩) e he

theorem graph_lower (n : ℕ) (E : Fin n → Fin n → Prop)
    (hs : ∀ a b, E a b → E b a) (hi : ∀ a, ¬ E a a)
    (h2 : ∀ a, ∃ p q, p ≠ q ∧ E a p ∧ E a q)
    (h4 : ∀ a r, a ≠ r → ¬ E a r → ∃ p, E a p ∧ p ≠ r ∧ ¬ E r p)
    (C : Circuit) (hm : Monotone2 C)
    (h1 : ∀ a : Fin n, C.eval (List.ofFn fun i : Fin n => decide (i = a)) = false)
    (hp : ∀ a b : Fin n, a ≠ b → (C.eval (List.ofFn fun i : Fin n => decide (i = a ∨ i = b)) = true ↔ E a b)) :
    ∃ T : Finset (Fin n), (∀ a b, E a b → a ∈ T ∨ b ∈ T) ∧ n + T.card ≤ C.size + 1 := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact ⟨∅,fun a => Fin.elim0 a,by simp⟩
  let f := W C n C.output
  have test : PT E f := by
    refine ⟨wire_mono C hm _ _,?_,?_⟩
    · intro a
      simpa [f,W,pt,Circuit.eval,Fin.ext_iff] using h1 a
    · intro a b h
      simpa [f,W,pr,Circuit.eval,Fin.ext_iff] using hp a b h
  have hn (a : Fin n) : ∃ p, E a p := by
    obtain ⟨p,q,_,h,_⟩ := h2 a
    exact ⟨p,h⟩
  have hnt : ¬ Triv f := by
    let a : Fin n := ⟨0,hpos⟩
    obtain ⟨p,hp⟩ := hn a
    have hap : a ≠ p := by rintro rfl; exact hi a hp
    have on := (test.2.2 a p hap).2 hp
    rintro (⟨b,hb⟩ | ⟨i,he⟩)
    · have off := test.2.1 a
      rw [hb] at on off
      exact Bool.false_ne_true (off.symm.trans on)
    · rw [he] at on
      rcases of_decide_eq_true on with h | h
      · have off := test.2.1 a
        simp [he,pt,h] at off
      · have off := test.2.1 p
        simp [he,pt,h] at off
  obtain ⟨B,hV,hlen,hAll⟩ := prog C hm n C.gates.length le_rfl
  have src : Src B f := by
    change Src B (W C n C.output)
    by_cases h : C.output < n
    · exact Or.inl (Or.inr ⟨_,W_input _ _ _ h⟩)
    by_cases h' : n + C.gates.length ≤ C.output
    · exact Or.inl (Or.inl ⟨_,W_big _ _ _ h'⟩)
    have eq : n + (C.output - n) = C.output := by omega
    exact Or.inr (eq ▸ hAll (C.output - n) (by omega))
  obtain ⟨L,hr,hsize,ht,c,hc,he⟩ := minimum_red hnt (M := B) ⟨hV,src⟩
  let T := Finset.univ.filter (Marked L (n := n))
  have mem (a : Fin n) : a ∈ T ↔ Marked L a := by simp [T]
  have hf : PT E c.1 := he ▸ test
  refine ⟨T,?_,?_⟩
  · intro a b h
    exact ((marked_cover hr hc hf hi h2 h4 b a (hs a b h)).symm).imp (mem a).2 (mem b).2
  · have lb := slot_bound hr hc hf (he ▸ ht) hi hn T (fun a ha => (mem a).1 ha)
    change n + T.card ≤ C.gates.length + 1
    omega

end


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

def StarMono (gs : List Gate) : Prop :=
  ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

def St {n : ℕ} (G : SimpleGraph (Fin n)) (P : Fin n → Prop) (gs : List Gate)
    (fs : List ((Fin n → Bool) → Bool)) : Prop :=
  Sem gs fs ∧ fs.length = gs.length ∧ StarMono gs ∧
  (∀ j < gs.length, (gs.getD j ⟨GateOp.or, []⟩).op = GateOp.and →
    ∃ l, P l ∧ ∀ x, fs.getD j (fun _ => false) x = true → x l = true) ∧
  (∀ j < gs.length, (gs.getD j ⟨GateOp.or, []⟩).op = GateOp.and →
    ∃ c v : Fin n, G.Adj c v ∧
      fs.getD j (fun _ => false) (PEqualNP.EdgeOwnership.pairInput c v) = true ∧
      ∀ i < j, (gs.getD i ⟨GateOp.or, []⟩).op = GateOp.and →
        fs.getD i (fun _ => false) (PEqualNP.EdgeOwnership.pairInput c v) = false)

theorem st_nil {n : ℕ} (G : SimpleGraph (Fin n)) (P : Fin n → Prop) : St G P [] [] := by
  refine ⟨fun x => by simp [wf, V], rfl, by simp [StarMono], ?_, ?_⟩ <;> simp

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

theorem star_chain {n : ℕ} {G : SimpleGraph (Fin n)} {P : Fin n → Prop} :
    ∀ (rest : List (Fin n)) (gs : List Gate) (fs : List ((Fin n → Bool) → Bool)) (a : ℕ)
      (A : (Fin n → Bool) → Bool), St G P gs fs → Val fs a A →
      ∃ gs' fs' o, St G P gs' fs' ∧ (∃ fsn, fs' = fs ++ fsn) ∧
        gs'.length = gs.length + rest.length ∧
        Val fs' o (fun x => A x || rest.any (fun w => x w))
  | [], gs, fs, a, A, h, ha => ⟨gs, fs, a, h, ⟨[], by simp⟩, by simp, by simpa using ha⟩
  | w :: rest, gs, fs, a, A, h, ha => by
    obtain ⟨h1, h2⟩ := push h GateOp.or (Or.inr rfl) a w.val A (fun x => x w) ha (val_in fs w)
      (fun e => by simp at e) (fun e => by simp at e)
    obtain ⟨gs', fs', o, h3, ⟨fsn, hfs⟩, hlen, hv⟩ := star_chain rest _ _ _ _ h1 h2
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
    star_chain rest gs fs w0.val (fun x => x w0) h (val_in fs w0)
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

theorem star_main (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Finset (Fin n))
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


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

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
  obtain ⟨C, hM, hsem, hsize, -⟩ := star_main n G T cover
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

theorem perm_cover_test :
    ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
      (∀ a, σ a ≠ a) → (∀ a, σ (σ a) ≠ a) → (∀ a, σ (σ (σ (σ a))) ≠ a) →
      ∀ c : ℕ, (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧
        C.size ≤ c ∧
        (∀ a : Fin n, C.eval (List.ofFn fun i : Fin n => decide (i = a)) = false) ∧
        (∀ a b : Fin n, a ≠ b → C.eval (List.ofFn fun i : Fin n => decide (i = a ∨ i = b)) =
          decide (σ a = b ∨ σ b = a))) ↔
        ∃ T : Finset (Fin n), (∀ a, a ∈ T ∨ σ a ∈ T) ∧ n + T.card ≤ c + 1 := by
  intro n σ h1 h2 h4 c
  constructor
  · rintro ⟨C,hm,hsize,hsg,hpair⟩
    let E (a b : Fin n) := σ a = b ∨ σ b = a
    have hi (a : Fin n) : ¬ E a a := fun h => h1 a (h.elim id id)
    have neighbors (a : Fin n) : ∃ p q, p ≠ q ∧ E a p ∧ E a q := by
      refine ⟨σ a,σ.symm a,?_,Or.inl rfl,Or.inr (σ.apply_symm_apply a)⟩
      intro h
      exact h2 a ((congrArg σ h).trans (σ.apply_symm_apply a))
    have separate (a r : Fin n) (har : a ≠ r) (hn : ¬ E a r) :
        ∃ p, E a p ∧ p ≠ r ∧ ¬ E r p := by
      by_cases hf : E r (σ a)
      · refine ⟨σ.symm a,Or.inr (σ.apply_symm_apply a),?_,?_⟩
        · intro h
          exact hn (Or.inr (h ▸ σ.apply_symm_apply a))
        · have hrr : σ (σ a) = r := hf.resolve_left (fun h => har (σ.injective h).symm)
          intro hb
          rcases hb with h | h
          · apply h4 a
            rw [hrr,h,σ.apply_symm_apply]
          · exact har ((σ.apply_symm_apply a).symm.trans h)
      · exact ⟨σ a,Or.inl rfl,fun h => hn (Or.inl h),hf⟩
    obtain ⟨T,hcov,hb⟩ := PEqualNP.Outside.L_meta_147753.Tst.graph_lower n E
      (fun _ _ h => h.symm) hi neighbors separate C hm hsg (by
        intro a b h
        rw [hpair a b h,decide_eq_true_eq])
    exact ⟨T,fun a => hcov a (σ a) (Or.inl rfl),by omega⟩
  · rintro ⟨T,hcov,hb⟩
    obtain ⟨C,hm,hsize,hsg,hpair⟩ :=
      PEqualNP.Outside.L_meta_147753.Tst.perm_weight_two_upper n σ T h1 hcov
    exact ⟨C,hm,by omega,hsg,hpair⟩


def coords (m k : ℕ) : Fin (m * k) ≃ Fin k × Fin m :=
  (finCongr (Nat.mul_comm m k)).trans finProdFinEquiv.symm

def nextPos {m : ℕ} (hm : 0 < m) (j : Fin m) : Fin m :=
  ⟨if j.val + 1 < m then j.val + 1 else 0, by split <;> omega⟩

def prevPos {m : ℕ} (hm : 0 < m) (j : Fin m) : Fin m :=
  ⟨if j.val = 0 then m - 1 else j.val - 1, by split <;> omega⟩

theorem next_cases {m : ℕ} (hm : 0 < m) (j : Fin m) :
    (nextPos hm j).val = j.val + 1 ∨
      (nextPos hm j).val = 0 ∧ j.val + 1 = m := by
  simp only [nextPos]
  split <;> omega

def posPerm {m : ℕ} (hm : 0 < m) : Equiv.Perm (Fin m) where
  toFun := nextPos hm
  invFun := prevPos hm
  left_inv j := by
    apply Fin.ext
    simp only [nextPos, prevPos]
    by_cases h : j.val + 1 < m
    · simp [h]
    · simp [h]
      omega
  right_inv j := by
    apply Fin.ext
    simp only [nextPos, prevPos]
    split_ifs <;> omega

def rotation {m k : ℕ} (hm : 0 < m) : Equiv.Perm (Fin (m * k)) :=
  (coords m k).symm.permCongr ((Equiv.refl (Fin k)).prodCongr (posPerm hm))

theorem coords_rotate {m k : ℕ} (hm : 0 < m) (a : Fin (m * k)) :
    coords m k (rotation hm a) = ((coords m k a).1, nextPos hm (coords m k a).2) := by
  exact (coords m k).apply_symm_apply _

theorem next_mod {m : ℕ} (hm : 0 < m) (j : Fin m) :
    (nextPos hm j).val = (j.val + 1) % m := by
  rcases next_cases hm j with h | ⟨h, e⟩
  · rw [Nat.mod_eq_of_lt (by have := (nextPos hm j).isLt; omega)]
    exact h
  · rw [h, e, Nat.mod_self]

theorem rotation_eq_iff {m k : ℕ} (hm : 0 < m) (a b : Fin (m * k)) :
    rotation hm a = b ↔ a.val / m = b.val / m ∧
      b.val % m = (a.val % m + 1) % m := by
  rw [← (coords m k).injective.eq_iff, coords_rotate]
  rw [Prod.ext_iff, Fin.ext_iff, Fin.ext_iff, next_mod]
  change _ ∧ (a.val % m + 1) % m = b.val % m ↔ _
  tauto

theorem rotation_edge {m k : ℕ} (hm : 0 < m) (a b : Fin (m * k)) :
    (rotation hm a = b ∨ rotation hm b = a) ↔
      a.val / m = b.val / m ∧
        (b.val % m = (a.val % m + 1) % m ∨ a.val % m = (b.val % m + 1) % m) := by
  rw [rotation_eq_iff, rotation_eq_iff]
  constructor
  · rintro (⟨h,e⟩ | ⟨h,e⟩)
    · exact ⟨h, Or.inl e⟩
    · exact ⟨h.symm, Or.inr e⟩
  · rintro ⟨h,e | e⟩
    · exact Or.inl ⟨h,e⟩
    · exact Or.inr ⟨h.symm,e⟩

theorem rotation_periods {m k : ℕ} (hm : 3 ≤ m) (hne : m ≠ 4)
    (a : Fin (m * k)) :
    let σ : Equiv.Perm (Fin (m * k)) := rotation (by omega)
    σ a ≠ a ∧ σ (σ a) ≠ a ∧ σ (σ (σ (σ a))) ≠ a := by
  dsimp only
  have pos : 0 < m := by omega
  let j := (coords m k a).2
  let f := nextPos pos
  have step (x : Fin m) : (f x).val = x.val + 1 ∨
      (f x).val = 0 ∧ x.val + 1 = m := next_cases pos x
  have e1 : f j ≠ j := by
    intro h
    have he := congrArg Fin.val h
    rcases step j with u | u <;> omega
  have e2 : f (f j) ≠ j := by
    intro h
    have he := congrArg Fin.val h
    rcases step j with u | u <;> rcases step (f j) with v | v <;> omega
  have e4 : f (f (f (f j))) ≠ j := by
    intro h
    have he := congrArg Fin.val h
    rcases step j with u | u <;> rcases step (f j) with v | v <;>
      rcases step (f (f j)) with w | w <;> rcases step (f (f (f j))) with z | z <;> omega
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;>
    have he := congrArg (fun x => (coords m k x).2) h <;>
    simp only [coords_rotate] at he
  · exact e1 he
  · exact e2 he
  · exact e4 he

theorem rotation_cover_lower {m k : ℕ} (hm : 0 < m) (T : Finset (Fin (m * k)))
    (hT : ∀ a, a ∈ T ∨ rotation hm a ∈ T) :
    k * ((m + 1) / 2) ≤ T.card := by
  let block (a : Fin (m * k)) := (coords m k a).1
  let fiber (t : Fin k) := T.filter (fun a => block a = t)
  let σ : Equiv.Perm (Fin (m * k)) := rotation hm
  have each (t : Fin k) : (m + 1) / 2 ≤ (fiber t).card := by
    let B := fiber t
    let pack (j : Fin m) := (coords m k).symm (t,j)
    have blk (j : Fin m) : block (pack j) = t := by simp [block, pack]
    have cover : ∀ j : Fin m, pack j ∈ B ∪ B.image σ.symm := by
      intro j
      rcases hT (pack j) with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h, blk j⟩)
      · apply Finset.mem_union_right
        apply Finset.mem_image.mpr
        refine ⟨σ (pack j), Finset.mem_filter.mpr ⟨h, ?_⟩, σ.symm_apply_apply _⟩
        change (coords m k (rotation hm (pack j))).1 = t
        rw [coords_rotate]
        exact blk j
    have inj : Function.Injective pack := by
      intro i j h
      exact congrArg Prod.snd ((coords m k).symm.injective h)
    have hb := Finset.card_le_card_of_injOn (s := Finset.univ) pack
      (fun j _ => cover j) inj.injOn
    rw [Finset.card_fin] at hb
    have hu := Finset.card_union_le B (B.image σ.symm)
    have hi : (B.image σ.symm).card ≤ B.card := Finset.card_image_le
    change (m + 1) / 2 ≤ B.card
    omega
  have hs : T.card = ∑ t : Fin k, (fiber t).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  calc
    k * ((m + 1) / 2) = ∑ _t : Fin k, (m + 1) / 2 := by simp
    _ ≤ ∑ t : Fin k, (fiber t).card := Finset.sum_le_sum (fun t _ => each t)
    _ = T.card := hs.symm

theorem rotation_cover_upper {m k : ℕ} (hm : 0 < m) :
    ∃ T : Finset (Fin (m * k)), (∀ a, a ∈ T ∨ rotation hm a ∈ T) ∧
      T.card ≤ k * ((m + 1) / 2) := by
  let pack (p : Fin k × Fin ((m + 1) / 2)) : Fin (m * k) :=
    (coords m k).symm (p.1, ⟨2 * p.2.val, by have := p.2.isLt; omega⟩)
  let T := Finset.univ.image pack
  have mem (a : Fin (m * k)) (he : (coords m k a).2.val % 2 = 0) : a ∈ T := by
    let j := (coords m k a).2
    have hj := j.isLt
    change j.val % 2 = 0 at he
    let i : Fin ((m + 1) / 2) := ⟨j.val / 2, by omega⟩
    apply Finset.mem_image.mpr
    refine ⟨((coords m k a).1, i), Finset.mem_univ _, ?_⟩
    apply (coords m k).injective
    rw [show coords m k (pack ((coords m k a).1, i)) = _ from
      (coords m k).apply_symm_apply _]
    refine Prod.ext ?_ ?_
    · rfl
    apply Fin.ext
    change 2 * (j.val / 2) = j.val
    omega
  refine ⟨T, ?_, Finset.card_image_le.trans (by simp)⟩
  intro a
  by_cases he : (coords m k a).2.val % 2 = 0
  · exact Or.inl (mem a he)
  · apply Or.inr
    apply mem
    rw [coords_rotate]
    rcases next_cases hm (coords m k a).2 with h | ⟨h,_⟩ <;>
      change (nextPos hm (coords m k a).2).val % 2 = 0 <;> omega

theorem test_exact :
    ∀ m k c : ℕ, 3 ≤ m → m ≠ 4 →
      ((∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧
        C.size ≤ c ∧
        (∀ a : Fin (m * k), C.eval (List.ofFn fun i : Fin (m * k) => decide (i = a)) = false) ∧
        (∀ a b : Fin (m * k), a ≠ b → C.eval (List.ofFn fun i : Fin (m * k) => decide (i = a ∨ i = b)) =
          decide (a.val / m = b.val / m ∧
            (b.val % m = (a.val % m + 1) % m ∨ a.val % m = (b.val % m + 1) % m)))) ↔
        m * k + k * ((m + 1) / 2) ≤ c + 1) := by
  intro m k c hm hne
  have pos : 0 < m := by omega
  let σ : Equiv.Perm (Fin (m * k)) := PEqualNP.Outside.L_meta_147753.Tst.rotation pos
  have periods := fun a : Fin (m * k) => PEqualNP.Outside.L_meta_147753.Tst.rotation_periods hm hne a
  have test := PEqualNP.Outside.L_meta_147753.Tst.perm_cover_test (m * k) σ (fun a => (periods a).1)
    (fun a => (periods a).2.1) (fun a => (periods a).2.2) c
  simp only [σ, PEqualNP.Outside.L_meta_147753.Tst.rotation_edge] at test
  rw [test]
  constructor
  · rintro ⟨T, hT, hsize⟩
    have hcard := PEqualNP.Outside.L_meta_147753.Tst.rotation_cover_lower pos T hT
    omega
  · intro h
    obtain ⟨T, hT, hcard⟩ := PEqualNP.Outside.L_meta_147753.Tst.rotation_cover_upper (k := k) pos
    exact ⟨T, hT, by omega⟩

end Tst

theorem equal_cycles :
    ∀ m k : ℕ, 3 ≤ m → m ≠ 4 →
      (∀ s : ℕ, PEqualNP.Represents.RepSizeAtMost (fun u v : Fin (m * k) =>
          decide (u.val / m = v.val / m ∧
            (v.val % m = (u.val % m + 1) % m ∨ u.val % m = (v.val % m + 1) % m))) s ↔
        5 * (m * k) ≤ 2 * s + 2) ∧
      (∀ c : ℕ, (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧
        C.size ≤ c ∧
        (∀ a : Fin (m * k), C.eval (List.ofFn fun i : Fin (m * k) => decide (i = a)) = false) ∧
        (∀ a b : Fin (m * k), a ≠ b → C.eval (List.ofFn fun i : Fin (m * k) => decide (i = a ∨ i = b)) =
          decide (a.val / m = b.val / m ∧
            (b.val % m = (a.val % m + 1) % m ∨ a.val % m = (b.val % m + 1) % m)))) ↔
        m * k + k * ((m + 1) / 2) ≤ c + 1) ∧
      (1 ≤ k → ∃ s : ℕ, PEqualNP.Represents.RepSizeAtMost (fun u v : Fin (m * k) =>
          decide (u.val / m = v.val / m ∧
            (v.val % m = (u.val % m + 1) % m ∨ u.val % m = (v.val % m + 1) % m))) s ∧
        ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C →
          (∀ a : Fin (m * k), C.eval (List.ofFn fun i : Fin (m * k) => decide (i = a)) = false) →
          (∀ a b : Fin (m * k), a ≠ b → C.eval (List.ofFn fun i : Fin (m * k) => decide (i = a ∨ i = b)) =
            decide (a.val / m = b.val / m ∧
              (b.val % m = (a.val % m + 1) % m ∨ a.val % m = (b.val % m + 1) % m))) →
          s + (m % 2) * (k / 2) ≤ C.size + m * k) := by
  intro m k hm hne
  have ht := fun s => L_meta_147753.Paired.table_exact m k s hm hne
  have hw := fun c => L_meta_147753.Tst.test_exact m k c hm hne
  refine ⟨ht, hw, fun hk => ?_⟩
  let s := (5 * (m * k) + 1) / 2 - 1
  have ha := L_meta_147753.table_gap_arith m k hm hk
  refine ⟨s, (ht s).mpr ha.1, ?_⟩
  intro C hM hsg hpair
  exact ha.2 C.size ((hw C.size).mp ⟨C, hM, le_rfl, hsg, hpair⟩)

theorem floor_cover (n s : ℕ) (σ : Equiv.Perm (Fin n))
    (h2 : ∀ x, σ (σ x) ≠ x) (h4 : ∀ x, σ (σ (σ (σ x))) ≠ x)
    (h : RepSizeAtMost (fun u v : Fin n => decide (σ u = v ∨ σ v = u)) s) :
    ∃ R C : Finset (Fin n), (∀ x, (x ∈ R ∨ σ x ∈ C) ∧ (σ x ∈ R ∨ x ∈ C)) ∧
      n + n + R.card ≤ s + 1 ∧ n + n + C.card ≤ s + 1 := by
  by_cases hn : 2 ≤ n
  · suffices hh : ∃ R C : Finset (Fin n),
        (∀ u v : Fin n, decide (σ u = v ∨ σ v = u) = true → u ∈ R ∨ v ∈ C) ∧
        n + n + R.card ≤ s + 1 ∧ n + n + C.card ≤ s + 1 by
      obtain ⟨R,C,hRC,hr,hc⟩ := hh
      exact ⟨R,C,fun x => ⟨hRC x (σ x) (by simp), hRC (σ x) x (by simp)⟩,hr,hc⟩
    refine Cyc.coverG _ hn ?_ ?_ ?_ s h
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
  · by_cases hz : n = 0
    · subst n
      exact ⟨∅, ∅, fun x => Fin.elim0 x, by simp, by simp⟩
    · let x : Fin n := ⟨0, by omega⟩
      exact False.elim (h2 x (Fin.ext (by have := (σ (σ x)).isLt; have := x.isLt; omega)))

theorem tight_cover {n : ℕ} (σ : Equiv.Perm (Fin n)) (A B : Finset (Fin n))
    (h : ∀ x, x ∈ A ∨ σ x ∈ B) (hs : A.card + B.card ≤ n) :
    A.card + B.card = n ∧ ∀ x, x ∈ A ↔ σ x ∉ B := by
  let D := B.map σ.symm.toEmbedding
  have hd (x : Fin n) : x ∈ D ↔ σ x ∈ B := by
    change x ∈ B.map _ ↔ _
    constructor
    · rintro hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
      simpa using hy
    · intro hx
      exact Finset.mem_map.mpr ⟨σ x,hx,σ.symm_apply_apply _⟩
  have hu : A ∪ D = Finset.univ := Finset.eq_univ_of_forall (fun x =>
    Finset.mem_union.mpr ((h x).imp_right (hd x).mpr))
  have hc := Finset.card_union_add_card_inter A D
  rw [hu, Finset.card_fin] at hc
  have hD : D.card = B.card := Finset.card_map _
  have hi : A ∩ D = ∅ := Finset.card_eq_zero.mp (by omega)
  refine ⟨by omega, fun x => ⟨?_, fun hn => (h x).resolve_right hn⟩⟩
  intro hx hy
  have hm := Finset.mem_inter.mpr (And.intro hx ((hd x).mpr hy))
  rw [hi] at hm
  exact Finset.notMem_empty _ hm

theorem floor_balance (n s : ℕ) (σ : Equiv.Perm (Fin n))
    (h2 : ∀ x, σ (σ x) ≠ x) (h4 : ∀ x, σ (σ (σ (σ x))) ≠ x)
    (h : RepSizeAtMost (fun u v : Fin n => decide (σ u = v ∨ σ v = u)) s) (hs : 2 * s + 2 = 5 * n) :
    ∃ R : Finset (Fin n), (∀ x, σ (σ x) ∈ R ↔ x ∈ R) ∧ 2 * R.card = n := by
  obtain ⟨R,C,hRC,hr,hc⟩ := floor_cover n s σ h2 h4 h
  obtain ⟨hcard,hR⟩ := tight_cover σ R C (fun x => (hRC x).1) (by omega)
  obtain ⟨_,hC⟩ := tight_cover σ C R (fun x => (hRC x).2.symm) (by omega)
  refine ⟨R, fun x => ?_, by omega⟩
  have h₁ := hR x
  have h₂ := hC (σ x)
  tauto

namespace Cyc

private theorem chainT {m : ℕ} {D : BDag} {out : ℕ} (hWF : WellFormed m D)
    (hf0 : fanout D out = 0) :
    ∀ d w, m + D.length - w = d → w < m + D.length →
      (∃ p1 p2, p1 ≠ p2 ∧ Dm m D out w p1 ∧ Dm m D out w p2) →
      ∃ w', w' < m + D.length ∧ 2 ≤ fanout D w' ∧ w ≤ w' ∧ ∀ p, Dm m D out w' p ↔ Dm m D out w p := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro w hd hw ⟨p1, p2, hne, hp1, hp2⟩
    by_cases hf : 2 ≤ fanout D w
    · exact ⟨w, hw, hf, le_rfl, fun p => Iff.rfl⟩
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
        obtain ⟨w', hw', hf', hle, hi'⟩ := ih (m + D.length - (m + j1)) (by omega) (m + j1) rfl
          (by omega) ⟨p1, p2, hne, (hiff p1).1 hp1, (hiff p2).1 hp2⟩
        exact ⟨w', hw', hf', by omega, fun p => (hi' p).trans (hiff p).symm⟩

private theorem tightMin {n : ℕ} (A : Fin n → Fin n → Bool) (hn2 : 2 ≤ n)
    (hr : ∀ u u' : Fin n, (∀ c, A u c = true → A u' c = true) → u = u')
    (hc : ∀ v v' : Fin n, (∀ r, A r v = true → A r v' = true) → v = v')
    (s : ℕ) (h : RepSizeAtMost A s) :
    ∃ D out, IsMin A D out ∧ D.length ≤ s := by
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
    have h6 := hmin D out hR
    have h7 : C.gates.length ≤ s := hsz
    exact ⟨D0, out0, ⟨hR0, hmin⟩, by omega⟩

private theorem tightLive {n : ℕ} (A : Fin n → Fin n → Bool) (hn2 : 2 ≤ n)
    (hr : ∀ u u' : Fin n, (∀ c, A u c = true → A u' c = true) → u = u')
    (hc : ∀ v v' : Fin n, (∀ r, A r v = true → A r v' = true) → v = v')
    (h2 : ∀ u v, A u v = true → ∃ v2, v2 ≠ v ∧ A u v2 = true)
    (D : BDag) (out : ℕ) (hM : IsMin A D out) :
    fanout D out = 0 ∧ (∀ w, w < n + n + D.length → w ≠ out → 1 ≤ fanout D w) ∧
      ∀ u v, A u v = true → NS (n+n) D out u.val ∨ NS (n+n) D out (n+v.val) := by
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
  exact ⟨hf0, hpos, hdich⟩

private theorem fanT {m : ℕ} {D : BDag} {out : ℕ} (hWF : WellFormed m D)
    (hout : out < m + D.length) (hpos : ∀ w, w < m + D.length → w ≠ out → 1 ≤ fanout D w)
    (he : ((Finset.range (m + D.length)).filter (fun w => 2 ≤ fanout D w)).card +
      (m + D.length - 1) = 2 * D.length) (w : ℕ) (hw : w < m + D.length) : fanout D w ≤ 2 := by
  by_contra! hlarge
  have hh : ∑ i ∈ Finset.range (m + D.length),
      (((if 2 ≤ fanout D i then 1 else 0) + (if i ≠ out then 1 else 0)) +
      (if i = w then 1 else 0)) ≤ ∑ i ∈ Finset.range (m + D.length), fanout D i := by
    apply Finset.sum_le_sum
    intro i hi
    have hp := hpos i (Finset.mem_range.mp hi)
    by_cases ei : i = w
    · subst i
      split_ifs <;> omega
    · by_cases eo : i = out
      · split_ifs <;> omega
      · have := hp eo
        split_ifs <;> omega
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.card_filter,
    ← Finset.card_filter, sum_fanout m D hWF] at hh
  simp only [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_range.mpr hout),
    Finset.card_range, Finset.sum_ite_eq', Finset.mem_range, hw, ite_true] at hh
  omega

private abbrev Same (m : ℕ) (D : BDag) (out a b : ℕ) :=
  ∀ p, Dm m D out a p ↔ Dm m D out b p

private abbrev Branch (m : ℕ) (D : BDag) (w : ℕ) := w < m + D.length ∧ 2 ≤ fanout D w

private theorem branchMap {n m : ℕ} {D : BDag} {out : ℕ}
    (I : Fin n → ℕ) (hi : ∀ x, I x < m) (hf : fanout D out = 0) (hw : WellFormed m D)
    (ha : ∀ x y, (∀ p, Dm m D out (I x) p → Dm m D out (I y) p) → x = y)
    (R : Finset (Fin n)) (hR : ∀ x, x ∈ R ↔ NS m D out (I x)) :
    ∃ g : Fin n → ℕ, (∀ x ∈ R, Branch m D (g x) ∧ Same m D out (g x) (I x)) ∧
      Set.InjOn g R := by
  classical
  have hh (x : Fin n) (hx : x ∈ R) := chainT hw hf _ (I x) rfl
    (show I x < m + D.length by have := hi x; omega) ((hR x).1 hx)
  choose! g hg using hh
  refine ⟨g, fun x hx => ⟨⟨(hg x hx).1,(hg x hx).2.1⟩,(hg x hx).2.2.2⟩, ?_⟩
  intro x hx y hy he
  apply ha
  intro p hp
  have h := ((hg x hx).2.2.2 p).2 hp
  rw [he] at h
  exact ((hg y hy).2.2.2 p).1 h

private theorem imageFull {α β : Type*} [DecidableEq β] {R : Finset α} {F : Finset β}
    (g : α → β) (hg : ∀ x ∈ R, g x ∈ F) (hi : Set.InjOn g R) :
    R.card ≤ F.card ∧ (F.card ≤ R.card → ∀ w ∈ F, ∃ x ∈ R, g x = w) := by
  have sub : R.image g ⊆ F := by
    intro w hw
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hw
    exact hg x hx
  have he := Finset.card_image_of_injOn hi
  refine ⟨by rw [← he]; exact Finset.card_le_card sub, fun h w hw => ?_⟩
  have e := Finset.eq_of_subset_of_card_le sub (by omega)
  exact Finset.mem_image.mp (e.symm ▸ hw)

private theorem branchRigid {n m : ℕ} {D : BDag} {out : ℕ} {I g : Fin n → ℕ}
    {R : Finset (Fin n)} (hg : ∀ x ∈ R, Same m D out (g x) (I x))
    (hall : ∀ w, Branch m D w → ∃ x ∈ R, g x = w)
    (ha : ∀ x y, (∀ p, Dm m D out (I x) p → Dm m D out (I y) p) → x = y)
    {w z : ℕ} (hw : Branch m D w) (hz : Branch m D z)
    (h : ∀ p, Dm m D out w p → Dm m D out z p) : w = z := by
  obtain ⟨x,hx,rfl⟩ := hall w hw
  obtain ⟨y,hy,rfl⟩ := hall z hz
  exact congrArg g (ha x y (fun p hp => (hg y hy p).1 (h p ((hg x hx p).2 hp))))

private abbrev TwoPos (m : ℕ) (D : BDag) (out a : ℕ) :=
  ∀ p q, p ≠ q → Dm m D out a p → Dm m D out a q →
    ∀ t, Dm m D out a t → t = p ∨ t = q

private theorem branchTwo {m : ℕ} {D : BDag} {out : ℕ} (hwf : WellFormed m D)
    (hf : fanout D out = 0) (hmax : ∀ w, w < m + D.length → fanout D w ≤ 2)
    (hrigid : ∀ w z, Branch m D w → Branch m D z →
      (∀ p, Dm m D out w p → Dm m D out z p) → w = z)
    {w : ℕ} (hw : Branch m D w) : TwoPos m D out w := by
  classical
  let F := (Finset.range D.length).filter fun j =>
    if hj : j < D.length then (D[j]).2.1 = w ∨ (D[j]).2.2 = w else false
  have hF : F.card ≤ 2 := hmax w hw.1
  have hn : w ≠ out := by
    intro e
    have h := hw.2
    rw [e,hf] at h
    omega
  let Pred (j : ℕ) (p : Option (ℕ × Bool)) := ∃ hj : j < D.length,
    ((D[j]).2.1 = w ∨ (D[j]).2.2 = w) ∧
    (((D[j]).1 = true ∧ ∃ b, p = some (j,b) ∧ rdw D out p = w) ∨
      ((D[j]).1 = false ∧ Dm m D out (m+j) p))
  have reader (p) (hp : Dm m D out w p) : ∃ j ∈ F, Pred j p := by
    have aux (j) (hj : j < D.length) (hr : (D[j]).2.1 = w ∨ (D[j]).2.2 = w) : j ∈ F := by
      simpa [F,hj] using hr
    rcases reach_first hp.2 with e | ⟨j,hj,ho,hr,hg⟩
    · cases p with
      | none => exact (hn e.symm).elim
      | some jb =>
        obtain ⟨j,b⟩ := jb
        have hj := hp.1.1
        have hand : (D[j]).1 = true := by
          have ha := hp.1.2
          rw [getD_get D j hj] at ha
          exact ha
        have hr : (D[j]).2.1 = w ∨ (D[j]).2.2 = w := by
          cases b
          · exact Or.inl ((rdw_f D out j hj).symm.trans e)
          · exact Or.inr ((rdw_t D out j hj).symm.trans e)
        exact ⟨j,aux j hj hr,hj,hr,Or.inl ⟨hand,b,rfl,e⟩⟩
    · exact ⟨j,aux j hj hr,hj,hr,Or.inr ⟨ho,hp.1,hg⟩⟩
  have unique (j p q) (u : Pred j p) (v : Pred j q) : p = q := by
    obtain ⟨hj,hr,u⟩ := u
    obtain ⟨_,_,v⟩ := v
    obtain ⟨hl,ht,hd⟩ := hwf j hj
    rcases u with ⟨ho,b,rfl,hb⟩ | ⟨ho,hp⟩ <;> rcases v with ⟨ho',c,rfl,hc⟩ | ⟨ho',hq⟩
    · cases b <;> cases c <;> first | rfl | (simp only [rdw_f D out j hj,rdw_t D out j hj] at hb hc; omega)
    · simp_all
    · simp_all
    · by_contra hne
      obtain ⟨z,hz,hfan,hle,hi⟩ := chainT hwf hf _ (m+j) rfl (by omega) ⟨p,q,hne,hp,hq⟩
      have e := hrigid z w ⟨hz,hfan⟩ hw (fun t hh =>
        ⟨hh.1,reach_trans1 j hj ho hr ((hi t).1 hh).2⟩)
      rcases hr with he | he <;> omega
  intro p q hne hp hq t ht
  obtain ⟨i,hi,ui⟩ := reader p hp
  obtain ⟨j,hj,uj⟩ := reader q hq
  obtain ⟨k,hk,uk⟩ := reader t ht
  by_cases hki : k = i
  · subst k
    exact Or.inl (unique i t p uk ui)
  by_cases hkj : k = j
  · subst k
    exact Or.inr (unique j t q uk uj)
  have hij : i ≠ j := by
    rintro rfl
    exact hne (unique i p q ui uj)
  have hsub : ({k,i,j} : Finset ℕ) ⊆ F := by
    intro l hl
    simp only [Finset.mem_insert,Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl <;> assumption
  have hcard := Finset.card_le_card hsub
  simp [hki,hkj,hij] at hcard
  omega

private abbrev Solo (n : ℕ) (D : BDag) (a w : ℕ) :=
  vl D (inp n (fun i => decide (i = a))) w = true

private abbrev PairVal (n : ℕ) (D : BDag) (a b w : ℕ) :=
  vl D (inp n (fun i => decide (i = a ∨ i = b))) w

private theorem absorb {n : ℕ} {D : BDag} {out a : ℕ} (hw : WellFormed (n+n) D)
    (hout : out < n+n+D.length) (f : ℕ → Bool)
    (ht : ∀ p, Dm (n+n) D out a p → vl D (inp n f) (rdw D out p) = true)
    (h1 : vl D (inp n (fun i => f i || decide (i = a))) out = true) :
    vl D (inp n f) out = true := by
  cases h0 : vl D (inp n f) out with
  | true => rfl
  | false =>
    obtain ⟨p,hp,hpf,_⟩ := diffPos hw _ (inp n f) (inp_len _ _) (inp_len _ _) a
      (by intro i hi hne; rw [inp_get,inp_get]; simp [hne])
      (by intro i h; rw [inp_get] at h ⊢; simp only [Bool.and_eq_true,Bool.or_eq_true] at h ⊢
          exact ⟨h.1,Or.inl h.2⟩) out hout h1 h0
    exact Bool.noConfusion ((ht p hp).symm.trans hpf)

private abbrev Dominates (n : ℕ) (D : BDag) (out : ℕ) (I : Fin n → ℕ) :=
  ∀ x y, (∀ p, Dm (n+n) D out (I x) p → Solo n D (I y) (rdw D out p)) → x = y

private theorem sideDom {n : ℕ} {D : BDag} {out : ℕ} (hw : WellFormed (n+n) D)
    (hout : out < n+n+D.length) (I J : Fin n → ℕ) (A : Fin n → Fin n → Bool)
    (hrep : ∀ x y, PairVal n D (I x) (J y) out = A x y)
    (ha : ∀ x y, (∀ c, A x c = true → A y c = true) → x = y) : Dominates n D out I := by
  intro x y h
  apply ha
  intro c hc
  rw [← hrep] at hc ⊢
  apply absorb (a := I x) hw hout
  · intro p hp
    apply inp_mono n D _ _ _ _ (h p hp)
    intro i hi
    simp only [decide_eq_true_eq] at hi ⊢
    exact Or.inl hi
  · apply inp_mono n D _ _ _ _ hc
    intro i hi
    simp only [decide_eq_true_eq, Bool.or_eq_true] at hi ⊢
    tauto

private abbrev slot (j : ℕ) (b : Bool) := some (j,b)

private def mate : Option (ℕ × Bool) → Option (ℕ × Bool)
  | none => none
  | some (j,b) => some (j,!b)

private theorem mate_inj : Function.Injective mate := by
  have inv (p) : mate (mate p) = p := by
    rcases p with _ | ⟨j,b⟩ <;> simp [mate]
  intro p q e
  rw [← inv p, ← inv q,e]

private theorem sideMate {n : ℕ} {D : BDag} {out a b : ℕ}
    (hw : WellFormed (n+n) D) (hout : out < n+n+D.length)
    (hpair : PairVal n D a b out = true) (hoff : ¬ Solo n D b out)
    (hno : ¬ Reach (n+n) D a out) (hs : ¬ NS (n+n) D out a) :
    ∃ q, Dm (n+n) D out a q ∧ (∀ p, Dm (n+n) D out a p → p = q) ∧
      q ≠ none ∧ Solo n D b (rdw D out (mate q)) := by
  obtain ⟨q,hq⟩ := single hs
  have hx : vl D (inp n (fun i => decide (i = b) || decide (i = a))) out = true := by
    apply inp_mono n D _ _ _ _ hpair
    intro i hi
    simp only [decide_eq_true_eq,Bool.or_eq_true] at hi ⊢
    exact hi.symm
  obtain ⟨p,hp,_,hh⟩ := diffPos hw _ (inp n (fun i => decide (i = b))) (inp_len _ _) (inp_len _ _) a
    (by intro i hi hne; rw [inp_get,inp_get]; simp [hne])
    (by intro i h; rw [inp_get] at h ⊢; simp only [Bool.and_eq_true,Bool.or_eq_true] at h ⊢
        exact ⟨h.1,Or.inl h.2⟩) out hout hx (Bool.eq_false_iff.mpr hoff)
  obtain rfl := hq p hp
  rcases hh with rfl | ⟨j,b',rfl,hv⟩
  · exact (hno hp.2).elim
  · refine ⟨_,hp,hq,by simp, hv.resolve_right ?_⟩
    intro hh
    have := hq _ hh
    cases b' <;> simp at this

private theorem singletonOff {n : ℕ} {D : BDag} {out : ℕ}
    (I J : Fin n → ℕ) (A : Fin n → Fin n → Bool)
    (hrep : ∀ x y, PairVal n D (I x) (J y) out = A x y)
    (ha : ∀ x y, (∀ c, A x c = true → A y c = true) → x = y)
    (x z : Fin n) (hne : z ≠ x) : ¬ Solo n D (I x) out := by
  intro hh
  apply hne
  apply ha
  intro c _
  rw [← hrep]
  apply inp_mono n D _ _ _ _ hh
  intro i hi
  simp only [decide_eq_true_eq] at hi ⊢
  exact Or.inl hi

private theorem slotPos {m : ℕ} {D : BDag} {out a j : ℕ} (hj : j < D.length)
    (ho : (D[j]).1 = true) :
    (Dm m D out a (slot j false) ↔ Reach m D a (D[j]).2.1) ∧
    (Dm m D out a (slot j true) ↔ Reach m D a (D[j]).2.2) := by
  simp [Dm,slot,okp,hj,ho,rdw_f D out j hj,rdw_t D out j hj]

private theorem trueGateSingle {n : ℕ} {D : BDag} {out : ℕ} {I : Fin n → ℕ}
    (hw : WellFormed (n+n) D) (hf : fanout D out = 0) (hd : Dominates n D out I)
    (hall : ∀ z, Branch (n+n) D z → ∃ y, Same (n+n) D out z (I y))
    {x : Fin n} {j : ℕ} (hj : j < D.length) (ho : (D[j]).1 = true)
    (hr : Reach (n+n) D (I x) (D[j]).2.1)
    (ht : Solo n D (I x) (n+n+j)) : ¬ NS (n+n) D out (n+n+j) := by
  intro h
  obtain ⟨z,hz,hfan,hi⟩ := chain hw hf _ (n+n+j) rfl (by omega) h
  obtain ⟨y,hy⟩ := hall z ⟨hz,hfan⟩
  have eqp (p) := (hy p).symm.trans (hi p)
  have e := hd y x (fun p hp => reach_true hw _ (inp_len _ _) ((eqp p).1 hp).2 ht)
  subst y
  have bad := (eqp _).1 (((slotPos (out := out) hj ho).1).2 hr)
  have bl := reach_le hw ((slotPos hj ho).1.mp bad)
  have := (hw j hj).1
  omega

private theorem aloneGate {m : ℕ} {D : BDag} {out a j₀ : ℕ} (hwf : WellFormed m D)
    (y : List Bool) (hy : y.length = m) (hin : ∀ i, i < m → y.getD i false = true → i = a)
    (hslots : ∀ p, Dm m D out a p → p = slot j₀ false ∨ p = slot j₀ true)
    (hs : ¬ NS m D out (m+j₀)) :
    ∀ w, w < m+D.length → vl D y w = true → Reach m D a w ∨ Reach m D (m+j₀) w := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw hv
    by_cases hm : w < m
    · rw [vl_in D y hy w hm] at hv
      rw [hin w hm hv]
      exact Or.inl (.refl _)
    obtain ⟨j,rfl⟩ : ∃ j, w = m+j := ⟨w-m,by omega⟩
    have hj : j < D.length := by omega
    obtain ⟨hl,hr,_⟩ := hwf j hj
    rw [vl_gate hwf y hy j hj] at hv
    cases ho : (D[j]).1 with
    | false =>
      simp only [ho,evalOp,Bool.false_eq_true,ite_false,Bool.or_eq_true] at hv
      rcases hv with h | h
      · exact (ih _ hl (by omega) h).imp (Reach.step j hj ho (Or.inl rfl)) (Reach.step j hj ho (Or.inl rfl))
      · exact (ih _ hr (by omega) h).imp (Reach.step j hj ho (Or.inr rfl)) (Reach.step j hj ho (Or.inr rfl))
    | true =>
      by_cases he : j = j₀
      · subst j
        exact Or.inr (.refl _)
      simp only [ho,evalOp,ite_true,Bool.and_eq_true] at hv
      have bad (b : Bool) (hp : Dm m D out a (slot j b)) : False := by
        rcases hslots _ hp with e | e <;> exact he (congrArg Prod.fst (Option.some.inj e))
      have h1 := (ih _ hl (by omega) hv.1).resolve_left (fun h => bad false ((slotPos hj ho).1.mpr h))
      have h2 := (ih _ hr (by omega) hv.2).resolve_left (fun h => bad true ((slotPos hj ho).2.mpr h))
      exact (hs ⟨_,_,by simp [slot],(slotPos hj ho).1.mpr h1,(slotPos hj ho).2.mpr h2⟩).elim

private theorem mateOk {D : BDag} {p : Option (ℕ × Bool)} (hp : okp D p) : okp D (mate p) := by
  rcases p with _ | ⟨j,b⟩ <;> exact hp

private theorem mateLt {m : ℕ} {D : BDag} {out : ℕ} (hw : WellFormed m D) (hout : out < m+D.length)
    {p : Option (ℕ × Bool)} (hp : okp D p) : rdw D out (mate p) < m+D.length := by
  rcases p with _ | ⟨j,b⟩
  · exact hout
  · have hj := hp.1
    obtain ⟨hl,hr,_⟩ := hw j hj
    cases b
    · change rdw D out (some (j,true)) < _
      rw [rdw_t D out j hj]
      omega
    · change rdw D out (some (j,false)) < _
      rw [rdw_f D out j hj]
      omega

private abbrev Pin (m : ℕ) (D : BDag) (out a : ℕ) (q : Option (ℕ × Bool)) :=
  Dm m D out a q ∧ ∀ p, Dm m D out a p → p = q

private theorem pinSub {m : ℕ} {D : BDag} {out a b : ℕ} {q : Option (ℕ × Bool)}
    (ha : Pin m D out a q) (hb : Dm m D out b q) :
    ∀ p, Dm m D out a p → Dm m D out b p := fun p hp => (ha.2 p hp).symm ▸ hb

private theorem mateSlots {n : ℕ} {D : BDag} {out : ℕ} {I J : Fin n → ℕ}
    (hw : WellFormed (n+n) D) (hout : out < n+n+D.length) (hf : fanout D out = 0)
    (hd : Dominates n D out I) (hall : ∀ z, Branch (n+n) D z → ∃ y, Same (n+n) D out z (I y))
    (hanti : ∀ x y, (∀ p, Dm (n+n) D out (J x) p → Dm (n+n) D out (J y) p) → x = y)
    (x r u v : Fin n) (hx : I x < n+n) (he : Same (n+n) D out (I x) (J r))
    (h2p : TwoPos (n+n) D out (I x)) (hu : u ≠ r) (hv : v ≠ r) (huv : u ≠ v)
    {p q : Option (ℕ × Bool)} (hp : Pin (n+n) D out (J u) p) (hq : Pin (n+n) D out (J v) q)
    (htp : Solo n D (I x) (rdw D out (mate p))) (htq : Solo n D (I x) (rdw D out (mate q))) :
    ∀ t, Dm (n+n) D out (I x) t ↔ t = mate p ∨ t = mate q := by
  have hpq : p ≠ q := by
    rintro rfl
    exact huv (hanti u v (pinSub hp hq.1))
  have hmates : mate p ≠ mate q := fun e => hpq (mate_inj e)
  let y := inp n (fun i => decide (i = I x))
  have hin (i) (_ : i < n+n) (h : y.getD i false = true) : i = I x := by
    rw [inp_get] at h
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
  have hy : vl D y (I x) = true := by
    rw [vl_in D y (inp_len _ _) _ hx,inp_get]
    simp [hx]
  have hno (j) (hj : j < D.length) (ho : (D[j]).1 = true)
      (hb : Reach (n+n) D (I x) (D[j]).2.1 ∧ Reach (n+n) D (I x) (D[j]).2.2) : False := by
    have hl := (slotPos (out := out) hj ho).1.mpr hb.1
    have hr := (slotPos (out := out) hj ho).2.mpr hb.2
    have slots := h2p _ _ (by simp [slot]) hl hr
    have hg : Solo n D (I x) (n+n+j) := by
      change vl D y _ = true
      rw [vl_gate hw y (inp_len _ _) j hj,ho]
      simp [evalOp,reach_true hw y (inp_len _ _) hb.1 hy,reach_true hw y (inp_len _ _) hb.2 hy]
    have hs := trueGateSingle hw hf hd hall hj ho hb.1 hg
    have aux {u' : Fin n} {s : Option (ℕ × Bool)} (hne : u' ≠ r)
        (hpin : Pin (n+n) D out (J u') s) (ht : Solo n D (I x) (rdw D out (mate s))) :
        Dm (n+n) D out (n+n+j) (mate s) := by
      have reach := aloneGate hw y (inp_len _ _) hin slots hs _ (mateLt hw hout hpin.1.1) ht
      refine ⟨mateOk hpin.1.1,reach.resolve_left ?_⟩
      intro ha
      have eqs := slots _ ⟨mateOk hpin.1.1,ha⟩
      have hself : Dm (n+n) D out (I x) s := by
        rcases s with _ | ⟨k,b⟩
        · simp [mate,slot] at eqs
        · have ek : k = j := by
            rcases eqs with e | e <;> exact congrArg Prod.fst (Option.some.inj e)
          subst k
          cases b
          · exact hl
          · exact hr
      exact hne (hanti u' r (pinSub hpin ((he _).1 hself)))
    exact hs ⟨_,_,hmates,aux hu hp htp,aux hv hq htq⟩
  have lift {s} (hok : okp D s) (h : Solo n D (I x) (rdw D out (mate s))) :
      Dm (n+n) D out (I x) (mate s) :=
    ⟨mateOk hok,alone hw y (inp_len _ _) _ hin hno _ (mateLt hw hout hok) h⟩
  have h1 := lift hp.1.1 htp
  have h2 := lift hq.1.1 htq
  intro t
  exact ⟨h2p _ _ hmates h1 h2 t,fun h => h.elim (fun e => e ▸ h1) (fun e => e ▸ h2)⟩

private abbrev SideFull {n : ℕ} (D : BDag) (out : ℕ) (I : Fin n → ℕ) (R : Finset (Fin n)) :=
  (∀ x ∈ R, ∃ w, Branch (n+n) D w ∧ Same (n+n) D out w (I x)) ∧
  (∀ w, Branch (n+n) D w → ∃ x ∈ R, Same (n+n) D out w (I x))

private theorem sideFullOf {n : ℕ} {D : BDag} {out : ℕ} {I g : Fin n → ℕ} {R : Finset (Fin n)}
    (h : ∀ x ∈ R, Branch (n+n) D (g x) ∧ Same (n+n) D out (g x) (I x))
    (hf : ∀ w, Branch (n+n) D w → ∃ x ∈ R, g x = w) : SideFull D out I R := by
  refine ⟨fun x hx => ⟨g x,h x hx⟩,fun w hw => ?_⟩
  obtain ⟨x,hx,rfl⟩ := hf w hw
  exact ⟨x,hx,(h x hx).2⟩

private theorem tightCount {n s : ℕ} {D : BDag} {out : ℕ} (σ : Equiv.Perm (Fin n))
    (I J : Fin n → ℕ) (R C : Finset (Fin n))
    (hR : ∀ x, x ∈ R ↔ NS (n+n) D out (I x)) (hC : ∀ x, x ∈ C ↔ NS (n+n) D out (J x))
    (hI : ∀ x, I x < n+n) (hJ : ∀ x, J x < n+n)
    (aI : ∀ x y, (∀ p, Dm (n+n) D out (I x) p → Dm (n+n) D out (I y) p) → x = y)
    (aJ : ∀ x y, (∀ p, Dm (n+n) D out (J x) p → Dm (n+n) D out (J y) p) → x = y)
    (hw : WellFormed (n+n) D) (hout : out < n+n+D.length) (hf : fanout D out = 0)
    (hpos : ∀ w, w < n+n+D.length → w ≠ out → 1 ≤ fanout D w)
    (hle : D.length ≤ s) (hs : 2*s+2 = 5*n)
    (hcov : ∀ x, (x ∈ R ∨ σ x ∈ C) ∧ (x ∈ C ∨ σ x ∈ R)) :
    2 * R.card = n ∧ (∀ x, x ∈ R ↔ σ x ∉ C) ∧ (∀ x, x ∈ C ↔ σ x ∉ R) ∧
      SideFull D out I R ∧ SideFull D out J C ∧
      ∀ w, Branch (n+n) D w → TwoPos (n+n) D out w := by
  classical
  let F := (Finset.range (n+n+D.length)).filter (fun w => 2 ≤ fanout D w)
  have mem (w) : w ∈ F ↔ Branch (n+n) D w := by simp [F,Branch]
  obtain ⟨g,hg,ig⟩ := branchMap I hI hf hw aI R hR
  obtain ⟨k,hk,ik⟩ := branchMap J hJ hf hw aJ C hC
  obtain ⟨lg,sg⟩ := imageFull g (fun x hx => (mem _).2 (hg x hx).1) ig
  obtain ⟨lk,sk⟩ := imageFull k (fun x hx => (mem _).2 (hk x hx).1) ik
  have fb : F.card + (n+n+D.length-1) ≤ 2*D.length := fanBound hw hout hpos
  have hout' := hout
  obtain ⟨rc,eR⟩ := tight_cover σ R C (fun x => (hcov x).1) (by omega)
  obtain ⟨_,eC⟩ := tight_cover σ C R (fun x => (hcov x).2) (by omega)
  have gr (w) (h : Branch (n+n) D w) := sg (by omega) w ((mem w).2 h)
  have kc (w) (h : Branch (n+n) D w) := sk (by omega) w ((mem w).2 h)
  have eqF : F.card + (n+n+D.length-1) = 2*D.length := by omega
  exact ⟨by omega,eR,eC,sideFullOf hg gr,sideFullOf hk kc,fun _ h =>
    branchTwo hw hf (fanT hw hout hpos eqF)
      (fun _ _ => branchRigid (fun x hx => (hg x hx).2) gr aI) h⟩

private theorem compared {n : ℕ} {D : BDag} {out : ℕ} {I J : Fin n → ℕ} {R C : Finset (Fin n)}
    (hI : SideFull D out I R) (hJ : SideFull D out J C) {x : Fin n} (hx : x ∈ R) :
    ∃ y ∈ C, Same (n+n) D out (I x) (J y) := by
  obtain ⟨w,hw,hi⟩ := hI.1 x hx
  obtain ⟨y,hy,hj⟩ := hJ.2 w hw
  exact ⟨y,hy,fun p => (hi p).symm.trans (hj p)⟩

private theorem neighborNe {n : ℕ} (σ : Equiv.Perm (Fin n)) (h2 : ∀ x, σ (σ x) ≠ x)
    (x : Fin n) : σ x ≠ σ.symm x := by
  intro e
  exact h2 x (by rw [e,σ.apply_symm_apply])

private theorem sideDescription {n : ℕ} {D : BDag} {out : ℕ} {I J : Fin n → ℕ} {R C : Finset (Fin n)}
    (σ : Equiv.Perm (Fin n)) (h2 : ∀ x, σ (σ x) ≠ x)
    (hw : WellFormed (n+n) D) (hout : out < n+n+D.length) (hf : fanout D out = 0)
    (hd : Dominates n D out I) (hI : SideFull D out I R) (hJ : SideFull D out J C)
    (hi : ∀ x, I x < n+n) (htwo : ∀ w, Branch (n+n) D w → TwoPos (n+n) D out w)
    (hanti : ∀ x y, (∀ p, Dm (n+n) D out (J x) p → Dm (n+n) D out (J y) p) → x = y)
    (eR : ∀ x, x ∈ R ↔ σ x ∉ C) (eC : ∀ x, x ∈ C ↔ σ x ∉ R)
    (hC : ∀ x, x ∈ C ↔ NS (n+n) D out (J x))
    (hoff : ∀ x, ¬ Solo n D (I x) out) (hno : ∀ x, ¬ Reach (n+n) D (J x) out)
    (hval : ∀ x y, σ x = y ∨ σ y = x → PairVal n D (J y) (I x) out = true)
    (Q : Fin n → Option (ℕ × Bool)) (hQ : ∀ u, u ∉ C → ∀ p, Dm (n+n) D out (J u) p → p = Q u)
    (x : Fin n) (hx : x ∈ R) :
    Pin (n+n) D out (J (σ x)) (Q (σ x)) ∧ Pin (n+n) D out (J (σ.symm x)) (Q (σ.symm x)) ∧
    ∀ t, Dm (n+n) D out (I x) t ↔ t = mate (Q (σ x)) ∨ t = mate (Q (σ.symm x)) := by
  obtain ⟨r,hr,he⟩ := compared hI hJ hx
  obtain ⟨w,hw',he'⟩ := hI.1 x hx
  have two : TwoPos (n+n) D out (I x) := fun p q hn hp hq t ht =>
    htwo w hw' p q hn ((he' p).2 hp) ((he' q).2 hq) t ((he' t).2 ht)
  have aux (y : Fin n) (hy : y ∉ C) (hadj : σ x = y ∨ σ y = x) :
      Pin (n+n) D out (J y) (Q y) ∧ Solo n D (I x) (rdw D out (mate (Q y))) := by
    obtain ⟨q,hq,huniq,_,htrue⟩ := sideMate hw hout (hval x y hadj) (hoff x) (hno y)
      (fun hh => hy ((hC y).2 hh))
    rw [← hQ y hy q hq]
    exact ⟨⟨hq,huniq⟩,htrue⟩
  have hp := (eR x).1 hx
  have hm : σ.symm x ∉ C := fun h => ((eC _).1 h) (by simpa using hx)
  obtain ⟨pp,tp⟩ := aux (σ x) hp (Or.inl rfl)
  obtain ⟨pm,tm⟩ := aux (σ.symm x) hm (Or.inr (σ.apply_symm_apply x))
  refine ⟨pp,pm,mateSlots hw hout hf hd ?_ hanti x r (σ x) (σ.symm x) (hi x) he two
    (fun e => hp (e.symm ▸ hr)) (fun e => hm (e.symm ▸ hr)) (neighborNe σ h2 x) pp pm tp tm⟩
  intro z hz
  obtain ⟨y,_,hy⟩ := hI.2 z hz
  exact ⟨y,hy⟩

private abbrev Describes {n : ℕ} (D : BDag) (out : ℕ) (σ : Equiv.Perm (Fin n))
    (I J : Fin n → ℕ) (R : Finset (Fin n)) (Q : Fin n → Option (ℕ × Bool)) :=
  ∀ x ∈ R, Pin (n+n) D out (J (σ x)) (Q (σ x)) ∧ Pin (n+n) D out (J (σ.symm x)) (Q (σ.symm x)) ∧
    ∀ t, Dm (n+n) D out (I x) t ↔ t = mate (Q (σ x)) ∨ t = mate (Q (σ.symm x))

private theorem tightFinish {n : ℕ} {D : BDag} {out : ℕ} (σ : Equiv.Perm (Fin n))
    (h2 : ∀ x, σ (σ x) ≠ x) (I J : Fin n → ℕ) (R C : Finset (Fin n))
    (hcard : 2 * R.card = n) (eR : ∀ x, x ∈ R ↔ σ x ∉ C) (eC : ∀ x, x ∈ C ↔ σ x ∉ R)
    (hI : SideFull D out I R) (hJ : SideFull D out J C)
    (aI : ∀ x y, (∀ p, Dm (n+n) D out (I x) p → Dm (n+n) D out (I y) p) → x = y)
    (aJ : ∀ x y, (∀ p, Dm (n+n) D out (J x) p → Dm (n+n) D out (J y) p) → x = y)
    (P Q : Fin n → Option (ℕ × Bool))
    (dR : Describes D out σ I J R Q) (dC : Describes D out σ J I C P) :
    ∃ (S : Finset (Fin n)) (ψ : Fin n → Fin n),
      2 * S.card = n ∧ (∀ x, σ (σ x) ∈ S ↔ x ∈ S) ∧
      (∀ x ∈ S, σ (ψ x) ∉ S) ∧ (∀ x ∈ S, ∀ y ∈ S, ψ x = ψ y → x = y) ∧
      (∀ x ∈ S, ψ (σ (σ x)) = σ (σ (ψ x)) ∨ ψ (σ (σ x)) = σ.symm (σ.symm (ψ x))) := by
  classical
  have vC (x) (hx : x ∉ R) : σ x ∈ C := by by_contra hh; exact hx ((eR x).2 hh)
  have wR (x) (hx : x ∉ C) : σ x ∈ R := by by_contra hh; exact hx ((eC x).2 hh)
  have pinR (x) (hx : x ∉ R) : Pin (n+n) D out (I x) (P x) := by
    simpa only [Equiv.symm_apply_apply] using (dC _ (vC x hx)).2.1
  have pinC (x) (hx : x ∉ C) : Pin (n+n) D out (J x) (Q x) := by
    simpa only [Equiv.symm_apply_apply] using (dR _ (wR x hx)).2.1
  have edge (x) (hx : x ∉ R) : ∃ r ∈ R,
      (P x = Q (σ r) ∨ P x = Q (σ.symm r)) ∧
      (P (σ (σ x)) = Q (σ r) ∨ P (σ (σ x)) = Q (σ.symm r)) := by
    have hv := vC x hx
    obtain ⟨r,hr,he⟩ := compared hJ hI hv
    have ec := (dC _ hv).2.2
    simp only [Equiv.symm_apply_apply] at ec
    have aux (t) (hh : t = P (σ (σ x)) ∨ t = P x) : t = Q (σ r) ∨ t = Q (σ.symm r) := by
      have h := (ec (mate t)).2 (hh.imp (congrArg mate) (congrArg mate))
      exact (((dR _ hr).2.2 _).1 ((he _).1 h)).imp (@mate_inj _ _) (@mate_inj _ _)
    exact ⟨r,hr,aux _ (Or.inr rfl),aux _ (Or.inl rfl)⟩
  have minusC {r} (hr : r ∈ R) : σ.symm r ∉ C := fun hh => (eC _).1 hh (by simpa using hr)
  have pick (x) (hx : x ∉ R) : ∃ y, y ∉ C ∧ P x = Q y := by
    obtain ⟨r,hr,h1,_⟩ := edge x hx
    rcases h1 with h | h
    · exact ⟨_,(eR r).1 hr,h⟩
    · exact ⟨_,minusC hr,h⟩
  choose! ψ hψ using pick
  have unique (x) (hx : x ∉ R) (y) (hy : y ∉ C) (e : P x = Q y) : ψ x = y := by
    obtain ⟨hc,hp⟩ := hψ x hx
    apply aJ
    apply pinSub (pinC _ hc)
    rw [← hp,e]
    exact (pinC _ hy).1
  have inj (x) (hx : x ∉ R) (y) (hy : y ∉ R) (he : ψ x = ψ y) : x = y := by
    have h := (hψ x hx).2
    rw [he,← (hψ y hy).2] at h
    apply aI
    apply pinSub (pinR x hx)
    rw [h]
    exact (pinR y hy).1
  refine ⟨Rᶜ,ψ,?_,?_,?_,?_,?_⟩
  · rw [Finset.card_compl,Fintype.card_fin]
    omega
  · intro x
    simp only [Finset.mem_compl]
    have h1 := eR x
    have h2' := eC (σ x)
    tauto
  · intro x hx
    exact fun hh => (Finset.mem_compl.mp hh) (wR _ (hψ x (Finset.mem_compl.mp hx)).1)
  · intro x hx y hy
    exact inj x (Finset.mem_compl.mp hx) y (Finset.mem_compl.mp hy)
  · intro x hx
    have h := Finset.mem_compl.mp hx
    have h' := (eC _).1 (vC x h)
    obtain ⟨r,hr,ha,hb⟩ := edge x h
    have e := ha.imp (unique x h _ ((eR r).1 hr)) (unique x h _ (minusC hr))
    have e' := hb.imp (unique _ h' _ ((eR r).1 hr)) (unique _ h' _ (minusC hr))
    have diff : ψ (σ (σ x)) ≠ ψ x := fun he => h2 x (inj _ h' x h he)
    rcases e with e | e <;> rcases e' with e' | e'
    · exact (diff (e'.trans e.symm)).elim
    · exact Or.inr (by simp [e,e'])
    · exact Or.inl (by simp [e,e'])
    · exact (diff (e'.trans e.symm)).elim

private theorem labeledSingles {n : ℕ} {D : BDag} {out : ℕ} (I : Fin n → ℕ) (R : Finset (Fin n))
    (hR : ∀ x, x ∈ R ↔ NS (n+n) D out (I x)) :
    ∃ Q : Fin n → Option (ℕ × Bool), ∀ x, x ∉ R → ∀ p, Dm (n+n) D out (I x) p → p = Q x := by
  classical
  have hh (x) (hx : x ∉ R) := single (fun h => hx ((hR x).2 h))
  choose! Q hQ using hh
  exact ⟨Q,hQ⟩


private theorem pairExchange {n : ℕ} {D : BDag} {out a b c : ℕ}
    (hw : WellFormed (n+n) D) (hout : out < n+n+D.length)
    (ha : a < n+n) (hb : b < n+n) (he : Same (n+n) D out a b) :
    PairVal n D a c out = PairVal n D b c out := by
  have aux {u v : ℕ} (hv : v < n+n) (hs : ∀ p, Dm (n+n) D out u p → Dm (n+n) D out v p)
      (ht : PairVal n D u c out = true) : PairVal n D v c out = true := by
    apply subsume hw out hout u v hv hs _ (by simp)
    apply inp_mono n D _ _ _ _ ht
    intro i hi
    simp only [Bool.or_eq_true,decide_eq_true_eq] at hi ⊢
    tauto
  exact Bool.eq_iff_iff.mpr ⟨aux hb (fun p => (he p).1),aux ha (fun p => (he p).2)⟩

private theorem pairFlip {n : ℕ} (D : BDag) (a b w : ℕ) :
    PairVal n D a b w = PairVal n D b a w := by simp only [PairVal,or_comm]

private theorem soloExchange {n : ℕ} {D : BDag} {out a b : ℕ}
    (hw : WellFormed (n+n) D) (hout : out < n+n+D.length)
    (ha : a < n+n) (hb : b < n+n) (he : Same (n+n) D out a b)
    {p} (hp : okp D p) : Solo n D a (rdw D out p) ↔ Solo n D b (rdw D out p) := by
  let w := rdw D out p
  have hlt : w < n+n+D.length := by
    have hh := mateLt hw hout (mateOk hp)
    rcases p with _ | ⟨j,s⟩ <;> simpa [w,mate] using hh
  have eqv : Same (n+n) D w a b := by
    intro q
    cases q with
    | none =>
      change (True ∧ Reach _ _ _ w) ↔ (True ∧ Reach _ _ _ w)
      exact ⟨fun h => ⟨trivial,((he p).1 ⟨hp,h.2⟩).2⟩,fun h => ⟨trivial,((he p).2 ⟨hp,h.2⟩).2⟩⟩
    | some q => exact he (some q)
  have aux {u v : ℕ} (hv : v < n+n) (hs : ∀ q, Dm (n+n) D w u q → Dm (n+n) D w v q)
      (ht : Solo n D u w) : Solo n D v w := by
    apply subsume hw w hlt u v hv hs _ (by simp)
    apply inp_mono n D _ _ _ _ ht
    intro i hi
    exact Bool.or_eq_true_iff.mpr (Or.inr hi)
  exact ⟨aux hb (fun q => (eqv q).1),aux ha (fun q => (eqv q).2)⟩

private theorem pinEq {m : ℕ} {D : BDag} {out a b : ℕ} {p q}
    (hp : Pin m D out a p) (hq : Pin m D out b q) : Same m D out a b ↔ p = q := by
  constructor
  · intro h
    exact hq.2 _ ((h _).1 hp.1)
  · rintro rfl t
    exact ⟨pinSub hp hq.1 t,pinSub hq hp.1 t⟩

private theorem fanWeighted {m : ℕ} {D : BDag} (hw : WellFormed m D) (c : ℕ → ℕ) :
    ∑ w ∈ Finset.range (m+D.length), fanout D w * c w =
      ∑ j ∈ Finset.range D.length, (c (D.getD j (false,0,0)).2.1 + c (D.getD j (false,0,0)).2.2) := by
  classical
  let W := Finset.range (m+D.length)
  let G := Finset.range D.length
  let P (w j : ℕ) := (D.getD j (false,0,0)).2.1 = w ∨ (D.getD j (false,0,0)).2.2 = w
  have hf (w) : fanout D w = (G.filter (P w)).card := by
    unfold fanout
    congr 1
    ext j
    by_cases hj : j < D.length <;> simp [G,P,hj]
  have hf' (w) : fanout D w * c w = ∑ j ∈ G, if P w j then c w else 0 := by
    rw [hf,← Finset.sum_filter,Finset.sum_const,smul_eq_mul]
  simp_rw [hf']
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  obtain ⟨hl,hr,hd⟩ := hw j hj'
  have e : W.filter (fun w => P w j) = {(D[j]).2.1,(D[j]).2.2} := by
    ext w
    simp only [W,Finset.mem_filter,Finset.mem_range,P,getD_get D j hj',Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨_,h | h⟩ <;> simp [h]
    · rintro (rfl | rfl) <;> exact ⟨by omega, by simp⟩
  change ∑ w ∈ W, (if P w j then c w else 0) = _
  rw [← Finset.sum_filter,e,Finset.sum_pair hd,getD_get D j hj']

private theorem fanBudget {m : ℕ} {D : BDag} {out : ℕ} (hw : WellFormed m D)
    (ho : out < m+D.length)
    (hlive : ∀ w, w < m+D.length → w ≠ out → 1 ≤ fanout D w)
    (H : Finset ℕ) (hH : ∀ w ∈ H, Branch m D w) :
    ∃ e, m + H.card + e = D.length+1 ∧
      ∀ c : ℕ → ℕ, (∀ w, c w ≤ 2) →
      ∑ w ∈ Finset.range (m+D.length), fanout D w * c w ≤
        (∑ w ∈ Finset.range (m+D.length), c w) + (∑ w ∈ H, c w) + 2*e := by
  classical
  let W := Finset.range (m+D.length)
  let a (w : ℕ) : ℕ := if w ≠ out then 1 else 0
  let b (w : ℕ) : ℕ := if w ∈ H then 1 else 0
  let rem (w : ℕ) := fanout D w - (a w + b w)
  have sub : H ⊆ W := fun w h => Finset.mem_range.mpr (hH w h).1
  have part (w) (hw' : w ∈ W) : fanout D w = a w + b w + rem w := by
    have hl := hlive w (Finset.mem_range.mp hw')
    have hh := hH w
    dsimp [rem,a,b]
    by_cases h : w ∈ H
    · have := (hh h).2
      simp only [h,ite_true]
      split_ifs <;> omega
    · simp only [h,ite_false,Nat.add_zero]
      split_ifs <;> omega
  have ea : ∑ w ∈ W, a w = m+D.length-1 := by
    simp only [a,← Finset.card_filter,Finset.filter_ne',W,
      Finset.card_erase_of_mem (Finset.mem_range.mpr ho),Finset.card_range]
  have eh : W.filter (· ∈ H) = H := by ext w; simp only [Finset.mem_filter]; exact ⟨And.right,fun h => ⟨sub h,h⟩⟩
  have eb : ∑ w ∈ W, b w = H.card := by simp only [b,← Finset.card_filter,eh]
  have total := Finset.sum_congr rfl part
  change ∑ w ∈ W, fanout D w = _ at total
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,ea,eb] at total
  have ft := sum_fanout m D hw
  change ∑ w ∈ W, fanout D w = _ at ft
  refine ⟨∑ w ∈ W, rem w,by omega,?_⟩
  intro c hc
  have hh : ∑ w ∈ W, fanout D w * c w ≤
      ∑ w ∈ W, (c w + (if w ∈ H then c w else 0) + 2 * rem w) := by
    apply Finset.sum_le_sum
    intro w h
    have bound := Nat.mul_le_mul_left (rem w) (hc w)
    rw [part w h,Nat.add_mul,Nat.add_mul]
    dsimp [a,b]
    split_ifs <;> simp_all only [one_mul,zero_mul,Nat.zero_add,Nat.add_zero] <;> linarith only [bound]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter,eh,← Finset.mul_sum] at hh
  exact hh

private abbrev DataPos := Option (ℕ × Bool)

private theorem slotTotal {α : Type*} (I : Finset α) (K : α → Finset DataPos) (L : ℕ)
    (hk : ∀ r ∈ I, ∀ p ∈ K r, ∃ j, j < L ∧ ∃ b, p = slot j b) :
    ∑ r ∈ I, (K r).card =
      ∑ j ∈ Finset.range L, ((I.filter (fun r => slot j false ∈ K r)).card +
        (I.filter (fun r => slot j true ∈ K r)).card) := by
  classical
  let G := Finset.range L
  have aux (b : Bool) : Function.Injective (fun j : ℕ => slot j b) :=
    fun _ _ h => congrArg Prod.fst (Option.some.inj h)
  have dis : Disjoint (G.image (fun j => slot j false)) (G.image (fun j => slot j true)) := by
    apply Finset.disjoint_left.mpr
    rintro p hp hq
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨b,_,e⟩ := Finset.mem_image.mp hq
    simp [slot] at e
  let U := G.image (fun j => slot j false) ∪ G.image (fun j => slot j true)
  have eqf (r) (hr : r ∈ I) : K r = U.filter (· ∈ K r) := by
    ext p
    constructor
    · intro hp
      obtain ⟨j,hj,b,rfl⟩ := hk r hr p hp
      refine Finset.mem_filter.mpr ⟨?_,hp⟩
      cases b
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,rfl⟩)
    · exact fun h => (Finset.mem_filter.mp h).2
  calc
    _ = ∑ r ∈ I, (U.filter (· ∈ K r)).card := Finset.sum_congr rfl (fun r h => congrArg Finset.card (eqf r h))
    _ = _ := by
      rw [sum_card_filter_comm]
      dsimp only [U]
      rw [Finset.sum_union dis,Finset.sum_image (aux false).injOn,Finset.sum_image (aux true).injOn,
        Finset.sum_add_distrib]

private theorem gateCharge {α : Type*} [DecidableEq α] {m : ℕ} {D : BDag}
    (hw : WellFormed m D) (S : ℕ → Finset α) (d : ℕ → Bool → ℕ)
    (hs : ∀ j, ∀ hj : j < D.length, S (m+j) =
      if (D[j]).1 then S (D[j]).2.1 ∩ S (D[j]).2.2 else S (D[j]).2.1 ∪ S (D[j]).2.2)
    (hd : ∀ j, ∀ hj : j < D.length, ∀ b, 0 < d j b →
      (D[j]).1 = true ∧ (S (rdw D 0 (slot j b))).card = 0 ∧
        d j b ≤ min 2 (S (rdw D 0 (slot j (!b)))).card) :
    (∑ j ∈ Finset.range D.length, (d j false + d j true)) +
      (∑ j ∈ Finset.range D.length, min 2 (S (m+j)).card) ≤
        ∑ w ∈ Finset.range (m+D.length), fanout D w * min 2 (S w).card := by
  rw [fanWeighted hw,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have l := hd j hj' false
  have r := hd j hj' true
  simp only [slot,Bool.not_false,Bool.not_true,rdw_f D 0 j hj',rdw_t D 0 j hj'] at l r
  rw [getD_get D j hj',hs j hj']
  cases hop : (D[j]).1 with
  | false =>
    have hu := Finset.card_union_le (S (D[j]).2.1) (S (D[j]).2.2)
    have zl : ¬ 0 < d j false := fun h => Bool.noConfusion (hop.symm.trans (l h).1)
    have zr : ¬ 0 < d j true := fun h => Bool.noConfusion (hop.symm.trans (r h).1)
    simp only [Bool.false_eq_true,ite_false]
    omega
  | true =>
    have h₁ := Finset.card_le_card (Finset.inter_subset_left (s₁ := S (D[j]).2.1) (s₂ := S (D[j]).2.2))
    have h₂ := Finset.card_le_card (Finset.inter_subset_right (s₁ := S (D[j]).2.1) (s₂ := S (D[j]).2.2))
    simp only [hop,true_and,ite_true] at *
    by_cases l' : 0 < d j false <;> by_cases r' : 0 < d j true <;> omega

private theorem inputMass {n : ℕ} (D : BDag) (T : Finset (Fin n)) :
    (∑ w ∈ Finset.range (n+n), min 2 (T.filter (fun r => Solo n D r.val w)).card) ≤ T.card := by
  classical
  let W := Finset.range (n+n)
  have eqf (w) (hw : w ∈ W) : T.filter (fun r => Solo n D r.val w) = T.filter (fun r => w = r.val) := by
    have hl := Finset.mem_range.mp hw
    ext r
    simp only [Finset.mem_filter,Solo,vl_in D _ (inp_len _ _) w hl,inp_get,hl,decide_true,Bool.true_and,decide_eq_true_eq]
  calc
    _ ≤ ∑ w ∈ W, (T.filter (fun r => w = r.val)).card := by
      apply Finset.sum_le_sum
      intro w hw
      rw [eqf w hw]
      exact min_le_right _ _
    _ = ∑ r ∈ T, (W.filter (· = r.val)).card := sum_card_filter_comm _ _ _
    _ = T.card := by
      have h (r : Fin n) : r.val ∈ W := Finset.mem_range.mpr (by have := r.isLt; omega)
      simp [Finset.filter_eq',h]

private abbrev Edge {n : ℕ} (σ : Equiv.Perm (Fin n)) (x y : Fin n) := σ x = y ∨ σ y = x

private abbrev labelSet {n : ℕ} (σ : Equiv.Perm (Fin n)) (R C : Finset (Fin n))
    (P Q : Fin n → DataPos) (x y : Fin n) :=
  ((Finset.univ.filter (fun t => t ∉ R ∧ Edge σ t y)).image P) ∪
    ((Finset.univ.filter (fun t => t ∉ C ∧ Edge σ x t)).image Q)

private theorem memLabels {n : ℕ} {σ : Equiv.Perm (Fin n)} {R C : Finset (Fin n)}
    {P Q : Fin n → DataPos} {x y : Fin n} {p : DataPos} :
    p ∈ labelSet σ R C P Q x y ↔
      (∃ t, t ∉ R ∧ Edge σ t y ∧ P t = p) ∨ (∃ t, t ∉ C ∧ Edge σ x t ∧ Q t = p) := by
  simp only [labelSet,Finset.mem_union,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
  grind

private theorem neighborBound {n : ℕ} (σ : Equiv.Perm (Fin n)) (T : Finset (Fin n)) (t : Fin n)
    (f : Fin n → Fin n) (hi : Set.InjOn f T) (h : ∀ r ∈ T, Edge σ t (f r)) : T.card ≤ 2 := by
  classical
  have sub : T.image f ⊆ {σ t,σ.symm t} := by
    intro u hu
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hu
    rcases h r hr with e | e
    · simp [e]
    · simp [← e]
  have hh := Finset.card_le_card sub
  rw [Finset.card_image_of_injOn hi] at hh
  exact hh.trans (Finset.card_le_two)

private theorem labelBound {n : ℕ} (σ : Equiv.Perm (Fin n)) {R C T : Finset (Fin n)}
    {P Q : Fin n → DataPos} {cm : Fin n → Fin n} (hi : Set.InjOn cm T)
    (ip : ∀ x x', x ∉ R → x' ∉ R → P x = P x' → x = x')
    (iq : ∀ y y', y ∉ C → y' ∉ C → Q y = Q y' → y = y')
    (he : ∀ t u, t ∉ R → u ∉ C → P t = Q u → ∀ r ∈ T, Edge σ t (cm r) ↔ Edge σ r u)
    (p : DataPos) : (T.filter (fun r => p ∈ labelSet σ R C P Q r (cm r))).card ≤ 2 := by
  classical
  let F := T.filter (fun r => p ∈ labelSet σ R C P Q r (cm r))
  have aux (r) (hr : r ∈ F) := memLabels.mp (Finset.mem_filter.mp hr).2
  by_cases hc : ∃ u, u ∉ C ∧ Q u = p
  · obtain ⟨u,hu,hp⟩ := hc
    apply neighborBound σ F u id (fun _ _ _ _ e => e)
    intro r hr
    apply Or.symm
    rcases aux r hr with ⟨t,ht,ha,eq⟩ | ⟨v,hv,ha,eq⟩
    · exact (he t u ht hu (eq.trans hp.symm) r (Finset.mem_filter.mp hr).1).1 ha
    · exact iq v u hv hu (eq.trans hp.symm) ▸ ha
  · by_cases hr : ∃ t, t ∉ R ∧ P t = p
    · obtain ⟨t,ht,hp⟩ := hr
      apply neighborBound σ F t cm (fun a ha b hb => hi (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1)
      intro r hh
      rcases aux r hh with ⟨v,hv,ha,eq⟩ | ⟨v,hv,_,eq⟩
      · exact ip v t hv ht (eq.trans hp.symm) ▸ ha
      · exact (hc ⟨v,hv,eq⟩).elim
    · have hF : F = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro r hh
        rcases aux r hh with ⟨v,hv,_,eq⟩ | ⟨v,hv,_,eq⟩
        · exact hr ⟨v,hv,eq⟩
        · exact hc ⟨v,hv,eq⟩
      change F.card ≤ 2
      simp [hF]

private theorem costTotal {n : ℕ} {D : BDag} {out : ℕ} (hw : WellFormed (n+n) D)
    (T : Finset (Fin n)) (K : Fin n → Finset DataPos)
    (hb : ∀ p, (T.filter (fun r => p ∈ K r)).card ≤ 2)
    (hk : ∀ r ∈ T, ∀ p ∈ K r, okp D p ∧ p ≠ none ∧ Solo n D r.val (rdw D out (mate p)) ∧
      ∀ z ∈ T, ¬ Solo n D z.val (rdw D out p))
    (H : Finset ℕ) (e : ℕ)
    (hbudget : ∀ c : ℕ → ℕ, (∀ w, c w ≤ 2) →
      ∑ w ∈ Finset.range (n+n+D.length), fanout D w * c w ≤
        (∑ w ∈ Finset.range (n+n+D.length), c w) + (∑ w ∈ H, c w) + 2*e)
    (hrep : (∑ w ∈ H, min 2 (T.filter (fun r => Solo n D r.val w)).card) ≤ T.card) :
    (∑ r ∈ T, (K r).card) ≤ 2*T.card + 2*e := by
  classical
  let S (w : ℕ) := T.filter (fun r => Solo n D r.val w)
  let c (w : ℕ) := min 2 (S w).card
  let F (p : DataPos) := T.filter (fun r => p ∈ K r)
  let d (j : ℕ) (b : Bool) := (F (slot j b)).card
  have hs (j) (hj : j < D.length) : S (n+n+j) = if (D[j]).1 then
      S (D[j]).2.1 ∩ S (D[j]).2.2 else S (D[j]).2.1 ∪ S (D[j]).2.2 := by
    ext r
    cases hop : (D[j]).1 <;> simp [S,Solo,vl_gate hw _ (inp_len _ _) j hj,hop,evalOp] <;> tauto
  have hd (j) (hj : j < D.length) (b : Bool) (h : 0 < d j b) :
      (D[j]).1 = true ∧ (S (rdw D 0 (slot j b))).card = 0 ∧
        d j b ≤ min 2 (S (rdw D 0 (slot j (!b)))).card := by
    obtain ⟨r,hr⟩ := Finset.card_pos.mp h
    obtain ⟨hr',hpr⟩ := Finset.mem_filter.mp hr
    obtain ⟨hok,_,_,hz⟩ := hk r hr' _ hpr
    have ho := hok.2
    rw [getD_get D j hj] at ho
    refine ⟨ho,Finset.card_eq_zero.mpr ?_,le_min (hb _) (Finset.card_le_card ?_)⟩
    · apply Finset.eq_empty_iff_forall_notMem.mpr
      intro z hmem
      obtain ⟨ht,hv⟩ := Finset.mem_filter.mp hmem
      exact hz z ht hv
    · intro z hz'
      obtain ⟨ht,hv⟩ := Finset.mem_filter.mp hz'
      exact Finset.mem_filter.mpr ⟨ht,(hk z ht _ hv).2.2.1⟩
  have hg := gateCharge hw S d hs hd
  have ht := slotTotal T K D.length (by
    intro r hr p hp
    obtain ⟨hok,hne,_⟩ := hk r hr p hp
    rcases p with _ | ⟨j,b⟩
    · exact (hne rfl).elim
    · exact ⟨j,hok.1,b,rfl⟩)
  change (∑ r ∈ T, (K r).card) = ∑ j ∈ Finset.range D.length, (d j false + d j true) at ht
  rw [← ht] at hg
  change (∑ r ∈ T, (K r).card) + (∑ j ∈ Finset.range D.length, c (n+n+j)) ≤ _ at hg
  have hsum := hg.trans (hbudget c (fun _ => min_le_left _ _))
  rw [Finset.sum_range_add] at hsum
  have hinput := inputMass D T
  change (∑ w ∈ Finset.range (n+n), c w) ≤ T.card at hinput
  change (∑ w ∈ H, c w) ≤ T.card at hrep
  omega

private theorem repMass {n : ℕ} {D : BDag} {out : ℕ} (hw : WellFormed (n+n) D)
    (R U T : Finset (Fin n)) (g k : Fin n → ℕ)
    (ig : Set.InjOn g R) (ik : Set.InjOn k U) (dis : Disjoint (R.image g) (U.image k))
    (hg : ∀ x ∈ R, Same (n+n) D out (g x) x.val)
    (hk : ∀ y ∈ U, Same (n+n) D out (k y) (n+y.val))
    (dr : Dominates n D out Fin.val) (dc : Dominates n D out (fun y => n+y.val))
    (cm : Fin n → Fin n) (hcm : ∀ r ∈ T, Same (n+n) D out r.val (n+(cm r).val))
    (hun : ∀ r ∈ T, cm r ∉ U) (hout : out < n+n+D.length) :
    (∑ w ∈ R.image g ∪ U.image k, min 2 (T.filter (fun r => Solo n D r.val w)).card) ≤ T.card := by
  classical
  let S (w : ℕ) := T.filter (fun r => Solo n D r.val w)
  have row (x) (hx : x ∈ R) : S (g x) ⊆ T.filter (· = x) := by
    intro r hr
    obtain ⟨ht,hv⟩ := Finset.mem_filter.mp hr
    refine Finset.mem_filter.mpr ⟨ht,(dr x r ?_).symm⟩
    intro p hp
    exact reach_true hw _ (inp_len _ _) (((hg x hx p).2 hp).2) hv
  have col (y) (hy : y ∈ U) : S (k y) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro r hr
    obtain ⟨ht,hv⟩ := Finset.mem_filter.mp hr
    apply hun r ht
    suffices e : y = cm r by exact e ▸ hy
    apply dc
    intro p hp
    have hsolo : Solo n D r.val (rdw D out p) := reach_true hw _ (inp_len _ _) (((hk y hy p).2 hp).2) hv
    exact (soloExchange hw hout (by have := r.isLt; omega) (by have := (cm r).isLt; omega)
      (hcm r ht) hp.1).1 hsolo
  change (∑ w ∈ R.image g ∪ U.image k, min 2 (S w).card) ≤ T.card
  rw [Finset.sum_union dis,Finset.sum_image ig,Finset.sum_image ik]
  have z : (∑ y ∈ U, min 2 (S (k y)).card) = 0 := Finset.sum_eq_zero (fun y hy => by simp [col y hy])
  rw [z,Nat.add_zero]
  calc
    _ ≤ ∑ x ∈ R, (T.filter (· = x)).card := Finset.sum_le_sum (fun x hx =>
      (min_le_right _ _).trans (Finset.card_le_card (row x hx)))
    _ = ∑ r ∈ T, (R.filter (fun x => r = x)).card := sum_card_filter_comm _ _ _
    _ ≤ ∑ _r ∈ T, 1 := by
      apply Finset.sum_le_sum
      intro r _
      exact Finset.card_le_one.mpr (fun a ha b hb =>
        ((Finset.mem_filter.mp ha).2).symm.trans (Finset.mem_filter.mp hb).2)
    _ = _ := by simp

private theorem edgePin {n : ℕ} {D : BDag} {out : ℕ} {a b : ℕ}
    (hw : WellFormed (n+n) D) (hout : out < n+n+D.length) {p : DataPos}
    (hval : PairVal n D a b out = true) (hoff : ¬ Solo n D b out)
    (hno : ¬ Reach (n+n) D a out) (hs : ¬ NS (n+n) D out a)
    (hp : ∀ q, Dm (n+n) D out a q → q = p) :
    Pin (n+n) D out a p ∧ p ≠ none ∧ Solo n D b (rdw D out (mate p)) := by
  obtain ⟨q,hq,huniq,hn,ht⟩ := sideMate hw hout hval hoff hno hs
  rw [← hp q hq]
  exact ⟨⟨hq,huniq⟩,hn,ht⟩

private theorem labelRuns {n : ℕ} {D : BDag} {out : ℕ} (σ : Equiv.Perm (Fin n))
    {R C T : Finset (Fin n)} {P Q : Fin n → DataPos} {cm : Fin n → Fin n}
    (hw : WellFormed (n+n) D) (hout : out < n+n+D.length)
    (hr : ∀ t y, t ∉ R → Edge σ t y → Pin (n+n) D out t.val (P t) ∧
      P t ≠ none ∧ Solo n D (n+y.val) (rdw D out (mate (P t))))
    (hc : ∀ u x, u ∉ C → Edge σ x u → Pin (n+n) D out (n+u.val) (Q u) ∧
      Q u ≠ none ∧ Solo n D x.val (rdw D out (mate (Q u))))
    (dr : Dominates n D out Fin.val) (dc : Dominates n D out (fun y => n+y.val))
    (hm : ∀ r ∈ T, r ∈ R ∧ cm r ∈ C ∧ Same (n+n) D out r.val (n+(cm r).val)) :
    ∀ r ∈ T, ∀ p ∈ labelSet σ R C P Q r (cm r), okp D p ∧ p ≠ none ∧
      Solo n D r.val (rdw D out (mate p)) ∧ ∀ z ∈ T, ¬ Solo n D z.val (rdw D out p) := by
  have ex (z) (hz : z ∈ T) {q} (hq : okp D q) := soloExchange hw hout
    (by have := z.isLt; omega) (by have := (cm z).isLt; omega) (hm z hz).2.2 hq
  intro r hT p hp
  rcases memLabels.mp hp with ⟨t,ht,he,rfl⟩ | ⟨u,hu,he,rfl⟩
  · obtain ⟨pin,hn,hv⟩ := hr t _ ht he
    refine ⟨pin.1.1,hn,(ex r hT (mateOk pin.1.1)).2 hv,?_⟩
    intro z hz hv
    have eq := dr t z (fun q hq => by rw [pin.2 q hq]; exact hv)
    exact ht (eq ▸ (hm z hz).1)
  · obtain ⟨pin,hn,hv⟩ := hc u _ hu he
    refine ⟨pin.1.1,hn,hv,?_⟩
    intro z hz hv
    have hv' := (ex z hz pin.1.1).1 hv
    have eq := dc u (cm z) (fun q hq => by rw [pin.2 q hq]; exact hv')
    exact hu (eq ▸ (hm z hz).2.1)

end Cyc

open Cyc in
theorem floor_tight (n s : ℕ) (σ : Equiv.Perm (Fin n))
    (h2 : ∀ x, σ (σ x) ≠ x) (h4 : ∀ x, σ (σ (σ (σ x))) ≠ x)
    (h : RepSizeAtMost (fun u v : Fin n => decide (σ u = v ∨ σ v = u)) s) (hs : 2 * s + 2 = 5 * n) :
    ∃ (S : Finset (Fin n)) (ψ : Fin n → Fin n),
      2 * S.card = n ∧ (∀ x, σ (σ x) ∈ S ↔ x ∈ S) ∧
      (∀ x ∈ S, σ (ψ x) ∉ S) ∧ (∀ x ∈ S, ∀ y ∈ S, ψ x = ψ y → x = y) ∧
      (∀ x ∈ S, ψ (σ (σ x)) = σ (σ (ψ x)) ∨ ψ (σ (σ x)) = σ.symm (σ.symm (ψ x))) := by
  classical
  let A (x y : Fin n) := decide (σ x = y ∨ σ y = x)
  have sym (x y) : A x y = A y x := by simp only [A,or_comm]
  have hr (u u' : Fin n) (hsub : ∀ c, A u c = true → A u' c = true) : u = u' := by
    have a1 := hsub (σ u) (by simp [A])
    have a2 := hsub (σ.symm u) (by simp [A])
    simp only [A,decide_eq_true_eq] at a1 a2
    rcases a1 with a1 | a1
    · exact (σ.injective a1).symm
    · rcases a2 with a2 | a2
      · exfalso
        apply h4 u
        rw [a1,a2]
        simp
      · simpa using a2
  have hc (v v' : Fin n) (hsub : ∀ r, A r v = true → A r v' = true) : v = v' := by
    apply hr
    intro c hh
    rw [sym] at hh ⊢
    exact hsub c hh
  have hdeg (u v : Fin n) (_ : A u v = true) : ∃ w, w ≠ v ∧ A u w = true := by
    by_cases hv : v = σ u
    · exact ⟨σ.symm u,by rw [hv]; exact (neighborNe σ h2 u).symm,by simp [A]⟩
    · exact ⟨σ u,Ne.symm hv,by simp [A]⟩
  have hn : 2 ≤ n := by omega
  obtain ⟨D,out,hm,hlen⟩ := tightMin A hn hr hc s h
  obtain ⟨hf,hpos,hcov⟩ := tightLive A hn hr hc hdeg D out hm
  have hw := hm.1.1
  have hout := hm.1.2.1
  let I (x : Fin n) := x.val
  let J (x : Fin n) := n+x.val
  let R := Finset.univ.filter (fun x => NS (n+n) D out (I x))
  let C := Finset.univ.filter (fun x => NS (n+n) D out (J x))
  have hR (x) : x ∈ R ↔ NS (n+n) D out (I x) := by simp [R]
  have hC (x) : x ∈ C ↔ NS (n+n) D out (J x) := by simp [C]
  have ih (x) : I x < n+n := by dsimp [I]; have := x.isLt; omega
  have jh (x) : J x < n+n := by dsimp [J]; have := x.isLt; omega
  have ai (x y) (hh : ∀ p, Dm (n+n) D out (I x) p → Dm (n+n) D out (I y) p) : x = y :=
    hr x y (antiRow hm.1 x y hh)
  have aj (x y) (hh : ∀ p, Dm (n+n) D out (J x) p → Dm (n+n) D out (J y) p) : x = y :=
    hc x y (antiCol hm.1 x y hh)
  obtain ⟨hcard,eR,eC,fullI,fullJ,htwo⟩ := tightCount σ I J R C hR hC ih jh ai aj hw hout hf hpos hlen hs
    (fun x => ⟨(hcov x (σ x) (by simp [A])).imp (hR _).2 (hC _).2,
      (hcov (σ x) x (by simp [A])).symm.imp (hC _).2 (hR _).2⟩)
  have vij (x y) : PairVal n D (I x) (J y) out = A x y :=
    (one_inp D x y out).symm.trans (hm.1.2.2 x y)
  have vji (x y) : PairVal n D (J x) (I y) out = A x y := by
    rw [sym x y,← vij]
    unfold PairVal
    simp only [or_comm]
  have di := sideDom hw hout I J A vij hr
  have dj := sideDom hw hout J I A vji hr
  obtain ⟨P,hP⟩ := labeledSingles I R hR
  obtain ⟨Q,hQ⟩ := labeledSingles J C hC
  apply tightFinish σ h2 I J R C hcard eR eC fullI fullJ ai aj P Q
  · apply sideDescription σ h2 hw hout hf di fullI fullJ ih htwo aj eR eC hC
      (fun x => singletonOff I J A vij hr x _ (h2 x))
      (fun x => noOutCol hm.1 hc x _ (h2 x)) _ Q hQ
    intro x y hh
    rw [vji,sym y x]
    exact decide_eq_true hh
  · apply sideDescription σ h2 hw hout hf dj fullJ fullI jh htwo ai eC eR hR
      (fun x => singletonOff J I A vji hr x _ (h2 x))
      (fun x => noOutRow hm.1 hr x _ (h2 x)) _ P hP
    intro x y hh
    rw [vij,sym y x]
    exact decide_eq_true hh


open Cyc Classical in
theorem floor_data (n s : ℕ) (σ : Equiv.Perm (Fin n))
    (h2 : ∀ x, σ (σ x) ≠ x) (h4 : ∀ x, σ (σ (σ (σ x))) ≠ x)
    (h : RepSizeAtMost (fun u v : Fin n => decide (σ u = v ∨ σ v = u)) s) :
    ∃ (R C : Finset (Fin n)) (Mat : Fin n → Fin n → Prop) (qr qc : Fin n → Option (ℕ × Bool)) (m : ℕ),
      (∀ x, (x ∈ R ∨ σ x ∈ C) ∧ (σ x ∈ R ∨ x ∈ C)) ∧
      (∀ x y y', Mat x y → Mat x y' → y = y') ∧
      (∀ x x' y, Mat x y → Mat x' y → x = x') ∧
      (∀ x y, Mat x y → (x ∈ R ↔ y ∈ C)) ∧
      (∀ t t' b' b, Mat t t' → Mat b' b → ((σ t = b ∨ σ b = t) ↔ (σ b' = t' ∨ σ t' = b'))) ∧
      (∀ x x', x ∉ R → x' ∉ R → qr x = qr x' → x = x') ∧
      (∀ y y', y ∉ C → y' ∉ C → qc y = qc y' → y = y') ∧
      (∀ x y, x ∉ R → y ∉ C → (Mat x y ↔ qr x = qc y)) ∧
      (∀ I : Finset (Fin n), ∀ cm : Fin n → Fin n, (∀ r ∈ I, r ∈ R ∧ Mat r (cm r)) →
        ∑ r ∈ I, (((Finset.univ.filter (fun t : Fin n => t ∉ R ∧ (σ t = cm r ∨ σ (cm r) = t))).image qr) ∪
          ((Finset.univ.filter (fun t' : Fin n => t' ∉ C ∧ (σ r = t' ∨ σ t' = r))).image qc)).card
          ≤ 2 * I.card + 2 * m) ∧
      n + n + R.card + (Finset.univ.filter (fun y : Fin n => y ∈ C ∧ ¬ ∃ x, Mat x y)).card + m ≤ s + 1 := by
  classical
  by_cases hn : 2 ≤ n
  swap
  · by_cases hz : n = 0
    · subst n
      refine ⟨∅,∅,fun _ _ => False,fun _ => none,fun _ => none,0,?_⟩
      simp
    · let x : Fin n := ⟨0,by omega⟩
      exact False.elim (h2 x (Fin.ext (by have := (σ (σ x)).isLt; have := x.isLt; omega)))
  let A (x y : Fin n) := decide (σ x = y ∨ σ y = x)
  have sym (x y) : A x y = A y x := by simp only [A,or_comm]
  have hr (u u' : Fin n) (hsub : ∀ c, A u c = true → A u' c = true) : u = u' := by
    have a1 := hsub (σ u) (by simp [A])
    have a2 := hsub (σ.symm u) (by simp [A])
    simp only [A,decide_eq_true_eq] at a1 a2
    rcases a1 with a1 | a1
    · exact (σ.injective a1).symm
    · rcases a2 with a2 | a2
      · exfalso
        apply h4 u
        rw [a1,a2]
        simp
      · simpa using a2
  have hc (v v' : Fin n) (hsub : ∀ r, A r v = true → A r v' = true) : v = v' := by
    apply hr
    intro c hh
    rw [sym] at hh ⊢
    exact hsub c hh
  have hdeg (u v : Fin n) (_ : A u v = true) : ∃ w, w ≠ v ∧ A u w = true := by
    by_cases hv : v = σ u
    · exact ⟨σ.symm u,by rw [hv]; exact (neighborNe σ h2 u).symm,by simp [A]⟩
    · exact ⟨σ u,Ne.symm hv,by simp [A]⟩
  obtain ⟨D,out,hm,hlen⟩ := tightMin A hn hr hc s h
  obtain ⟨hf,hpos,hcov⟩ := tightLive A hn hr hc hdeg D out hm
  have hw := hm.1.1
  have hout := hm.1.2.1
  let I (x : Fin n) := x.val
  let J (x : Fin n) := n+x.val
  let R := Finset.univ.filter (fun x => NS (n+n) D out (I x))
  let C := Finset.univ.filter (fun x => NS (n+n) D out (J x))
  have hR (x) : x ∈ R ↔ NS (n+n) D out (I x) := by simp [R]
  have hC (x) : x ∈ C ↔ NS (n+n) D out (J x) := by simp [C]
  have ih (x) : I x < n+n := by dsimp [I]; have := x.isLt; omega
  have jh (x) : J x < n+n := by dsimp [J]; have := x.isLt; omega
  have ai (x y) (hh : ∀ p, Dm (n+n) D out (I x) p → Dm (n+n) D out (I y) p) : x = y :=
    hr x y (antiRow hm.1 x y hh)
  have aj (x y) (hh : ∀ p, Dm (n+n) D out (J x) p → Dm (n+n) D out (J y) p) : x = y :=
    hc x y (antiCol hm.1 x y hh)
  have vij (x y) : PairVal n D (I x) (J y) out = A x y :=
    (one_inp D x y out).symm.trans (hm.1.2.2 x y)
  have vji (x y) : PairVal n D (J x) (I y) out = A x y := by
    rw [sym x y,← vij]
    unfold PairVal
    simp only [or_comm]
  have di := sideDom hw hout I J A vij hr
  have dj := sideDom hw hout J I A vji hr
  obtain ⟨P,hP⟩ := labeledSingles I R hR
  obtain ⟨Q,hQ⟩ := labeledSingles J C hC
  let Mat (x y : Fin n) := Same (n+n) D out (I x) (J y)
  have rowPin (x y) (hx : x ∉ R) (he : Edge σ x y) := edgePin hw hout
    (show PairVal n D (I x) (J y) out = true by rw [vij]; exact decide_eq_true he)
    (singletonOff J I A vji hr y _ (h2 y)) (noOutRow hm.1 hr x _ (h2 x))
    (fun h => hx ((hR x).2 h)) (hP x hx)
  have colPin (y x) (hy : y ∉ C) (he : Edge σ x y) := edgePin hw hout
    (show PairVal n D (J y) (I x) out = true by rw [vji,sym y x]; exact decide_eq_true he)
    (singletonOff I J A vij hr x _ (h2 x)) (noOutCol hm.1 hc y _ (h2 y))
    (fun h => hy ((hC y).2 h)) (hQ y hy)
  have pr (x) (hx : x ∉ R) := (rowPin x (σ x) hx (Or.inl rfl)).1
  have pc (y) (hy : y ∉ C) := (colPin y (σ y) hy (Or.inr rfl)).1
  have ip (x z) (hx : x ∉ R) (hz : z ∉ R) (e : P x = P z) : x = z :=
    ai x z (fun p => (((pinEq (pr x hx) (pr z hz)).2 e) p).1)
  have iq (y z) (hy : y ∉ C) (hz : z ∉ C) (e : Q y = Q z) : y = z :=
    aj y z (fun p => (((pinEq (pc y hy) (pc z hz)).2 e) p).1)
  have matCol (x y z) (hxy : Mat x y) (hxz : Mat x z) : y = z :=
    aj y z (fun p hp => (hxz p).1 ((hxy p).2 hp))
  have matRow (x z y) (hxy : Mat x y) (hzy : Mat z y) : x = z :=
    ai x z (fun p hp => (hzy p).2 ((hxy p).1 hp))
  have matNS (x y) (he : Mat x y) : x ∈ R ↔ y ∈ C := by
    rw [hR,hC]
    constructor <;> rintro ⟨p,q,hne,hp,hq⟩
    · exact ⟨p,q,hne,(he p).1 hp,(he q).1 hq⟩
    · exact ⟨p,q,hne,(he p).2 hp,(he q).2 hq⟩
  have hadj (t u z b) (ht : Mat t u) (hb : Mat z b) : Edge σ t b ↔ Edge σ z u := by
    suffices A t b = A z u by simpa only [A,decide_eq_decide] using this
    calc
      A t b = PairVal n D (I t) (J b) out := (vij t b).symm
      _ = PairVal n D (J u) (J b) out := pairExchange hw hout (ih _) (jh _) ht
      _ = PairVal n D (J b) (J u) out := pairFlip _ _ _ _
      _ = PairVal n D (I z) (J u) out := (pairExchange hw hout (ih _) (jh _) hb).symm
      _ = A z u := vij _ _
  have off (x y) (hx : x ∉ R) (hy : y ∉ C) : Mat x y ↔ P x = Q y := pinEq (pr x hx) (pc y hy)
  let U := Finset.univ.filter (fun y => y ∈ C ∧ ¬ ∃ x, Mat x y)
  have un (y) (hy : y ∈ U) : y ∈ C ∧ ¬ ∃ x, Mat x y := (Finset.mem_filter.mp hy).2
  obtain ⟨g,hg,ig⟩ := branchMap I ih hf hw ai R hR
  obtain ⟨k,hk,ik⟩ := branchMap J jh hf hw aj C hC
  have ik' : Set.InjOn k U := fun _ ha _ hb => ik (un _ ha).1 (un _ hb).1
  have dis : Disjoint (R.image g) (U.image k) := by
    apply Finset.disjoint_left.mpr
    intro w hw₁ hw₂
    obtain ⟨x,hx,ex⟩ := Finset.mem_image.mp hw₁
    obtain ⟨y,hy,ey⟩ := Finset.mem_image.mp hw₂
    have eq := (hg x hx).2
    rw [ex,← ey] at eq
    exact (un y hy).2 ⟨x,fun p => (eq p).symm.trans ((hk y (un y hy).1).2 p)⟩
  let H := R.image g ∪ U.image k
  have hcH : H.card = R.card + U.card := by
    dsimp only [H]
    rw [Finset.card_union_of_disjoint dis,Finset.card_image_of_injOn ig,Finset.card_image_of_injOn ik']
  obtain ⟨e,he,budget⟩ := fanBudget hw hout hpos H (by
    intro w hh
    rcases Finset.mem_union.mp hh with h | h
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
      exact (hg x hx).1
    · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
      exact (hk y (un y hy).1).1)
  refine ⟨R,C,Mat,P,Q,e,fun x => ⟨(hcov x (σ x) (by simp [A])).imp (hR _).2 (hC _).2,
    (hcov (σ x) x (by simp [A])).imp (hR _).2 (hC _).2⟩,matCol,matRow,matNS,hadj,ip,iq,off,?_,?_⟩
  · intro T cm ht
    have hi : Set.InjOn cm T := by
      intro x hx z hz he
      exact matRow x z (cm z) (he ▸ (ht x hx).2) (ht z hz).2
    refine costTotal (out := out) hw T (fun r => labelSet σ R C P Q r (cm r)) ?_ ?_ H e budget ?_
    · exact labelBound σ hi ip iq (fun t u ht' hu eq r hr =>
        hadj t u r (cm r) ((off t u ht' hu).2 eq) (ht r hr).2)
    · exact labelRuns σ hw hout rowPin colPin di dj (fun r hr =>
        ⟨(ht r hr).1,(matNS r _ (ht r hr).2).1 (ht r hr).1,(ht r hr).2⟩)
    · exact repMass hw R U T g k ig ik' dis (fun x hx => (hg x hx).2)
        (fun y hy => (hk y (un y hy).1).2) di dj cm (fun r hr => (ht r hr).2)
        (fun r hr hmem => (un _ hmem).2 ⟨r,(ht r hr).2⟩) hout
  · change n+n+R.card+U.card+e ≤ s+1
    omega

namespace Str
open Classical


private def elems {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] : Finset α :=
  Finset.univ.filter P

private theorem in_elems {α : Type*} [Fintype α] {P : α → Prop} [DecidablePred P] {x : α} :
    x ∈ elems P ↔ P x := by simp [elems]

private def adj {α : Type*} (t : Equiv.Perm α) (x y : α) : Prop := t x = y ∨ t y = x

private def nbr {α : Type*} [DecidableEq α] (t : Equiv.Perm α) (x : α) : Finset α :=
  {t x, t.symm x}

private theorem mem_nbr {α : Type*} [DecidableEq α] {t : Equiv.Perm α} {x y : α} :
    y ∈ nbr t x ↔ adj t x y := by
  simp only [nbr, Finset.mem_insert, Finset.mem_singleton, t.eq_symm_apply, adj]
  tauto

private theorem adj_rev {α : Type*} {t : Equiv.Perm α} {x y : α} :
    adj t x y ↔ adj t y x := or_comm

private theorem adj_cycle {α : Type*} {t : Equiv.Perm α} {x y : α}
    (h : adj t x y) : t.SameCycle x y := by
  rcases h with rfl | h
  · exact Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl t x)
  · subst x
    exact (Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl t y)).symm

private theorem nbr_two {α : Type*} [DecidableEq α] {t : Equiv.Perm α}
    (h : ∀ x, t (t x) ≠ x) (x : α) : (nbr t x).card = 2 := by
  have hn : t x ≠ t.symm x := fun e => h x (by rw [e, t.apply_symm_apply])
  simp [nbr, hn]

private theorem cycle_ind {α : Type*} [Fintype α] {t : Equiv.Perm α} {x y : α}
    {P : α → Prop} (h : t.SameCycle x y) (hx : P x) (hs : ∀ a, P a → P (t a)) : P y := by
  classical
  obtain ⟨i, hpos, hle, rfl⟩ := h.exists_pow_eq t
  clear hpos hle h
  induction i with
  | zero => simpa using hx
  | succ i ih => simpa [pow_succ', Equiv.Perm.mul_apply] using hs _ ih

private def mixed {α : Type*} (t : Equiv.Perm α) (B : α → Prop) (x : α) : Prop :=
  ∃ p, t.SameCycle x p ∧ B p ∧ B (t p)

private def full {α : Type*} (t : Equiv.Perm α) (B D : α → Prop) (x : α) : Prop :=
  ¬ mixed t B x ∧ ∀ p, t.SameCycle x p → B p → D p

private def good {α : Type*} (t : Equiv.Perm α) (B D : α → Prop) (x : α) : Prop :=
  ¬ mixed t B x ∧ ∀ p, t.SameCycle x p → D p

private theorem mixed_congr {α : Type*} {t : Equiv.Perm α} {B : α → Prop} {x y : α}
    (h : t.SameCycle x y) : mixed t B x ↔ mixed t B y := by
  unfold mixed
  exact ⟨fun ⟨p, hp, hb⟩ => ⟨p, h.symm.trans hp, hb⟩,
    fun ⟨p, hp, hb⟩ => ⟨p, h.trans hp, hb⟩⟩

private theorem full_congr {α : Type*} {t : Equiv.Perm α} {B D : α → Prop} {x y : α}
    (h : t.SameCycle x y) : full t B D x ↔ full t B D y :=
  ⟨fun ⟨hm, hd⟩ => ⟨hm ∘ (mixed_congr h).mpr, fun p hp => hd p (h.trans hp)⟩,
   fun ⟨hm, hd⟩ => ⟨hm ∘ (mixed_congr h).mp, fun p hp => hd p (h.symm.trans hp)⟩⟩

private theorem good_congr {α : Type*} {t : Equiv.Perm α} {B D : α → Prop} {x y : α}
    (h : t.SameCycle x y) : good t B D x ↔ good t B D y :=
  ⟨fun ⟨hm, hd⟩ => ⟨hm ∘ (mixed_congr h).mpr, fun p hp => hd p (h.trans hp)⟩,
   fun ⟨hm, hd⟩ => ⟨hm ∘ (mixed_congr h).mp, fun p hp => hd p (h.symm.trans hp)⟩⟩

private theorem double_mixed {α : Type*} {t : Equiv.Perm α} {B : α → Prop} {x y : α}
    (h : adj t x y) (hx : B x) (hy : B y) : mixed t B x := by
  rcases h with rfl | he
  · exact ⟨x, .refl _ _, hx, hy⟩
  · exact ⟨y, adj_cycle (Or.inr he), hy, he ▸ hx⟩

private theorem adj_cover {α : Type*} {t : Equiv.Perm α} {B : α → Prop}
    (cov : ∀ x, B x ∨ B (t x)) {x y : α} (h : adj t x y) : B x ∨ B y := by
  rcases h with rfl | he
  · exact cov x
  · simpa [he, or_comm] using cov y

private theorem incl_neighbors {α : Type*} [Fintype α] {t : Equiv.Perm α}
    {D : α → Prop} {f : α → α} (two : ∀ x, t (t x) ≠ x)
    (inv : ∀ x, D x → f (f x) = x)
    (edge : ∀ x y, D x → D y → adj t x y → adj t (f x) (f y))
    {x : α} (dx : D x) (dn : ∀ y, adj t x y → D y) {z : α} (hz : adj t (f x) z) :
    ∃ y, adj t x y ∧ f y = z := by
  classical
  have hi : Set.InjOn f ↑(nbr t x) := by
    intro a ha b hb e
    simpa [inv a (dn a (mem_nbr.mp ha)), inv b (dn b (mem_nbr.mp hb))] using congrArg f e
  have eqs : (nbr t x).image f = nbr t (f x) := by
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
      exact mem_nbr.mpr (edge _ _ dx (dn _ (mem_nbr.mp hb)) (mem_nbr.mp hb))
    · rw [Finset.card_image_of_injOn hi, nbr_two two, nbr_two two]
  obtain ⟨y, hy, he⟩ := Finset.mem_image.mp (eqs ▸ mem_nbr.mpr hz : z ∈ (nbr t x).image f)
  exact ⟨y, mem_nbr.mp hy, he⟩

private theorem partner_good {α : Type*} [Fintype α] {t : Equiv.Perm α}
    {B D : α → Prop} {f : α → α} (two : ∀ x, t (t x) ≠ x)
    (dom : ∀ x, D x → D (f x)) (inv : ∀ x, D x → f (f x) = x)
    (stat : ∀ x, D x → (B (f x) ↔ B x))
    (edge : ∀ x y, D x → D y → adj t x y → adj t (f x) (f y))
    {x : α} (hx : good t B D x) : good t B D (f x) := by
  have liftAll : ∀ z, t.SameCycle (f x) z → ∃ a, t.SameCycle x a ∧ f a = z := by
    intro z hz
    apply cycle_ind hz (P := fun z => ∃ a, t.SameCycle x a ∧ f a = z) ⟨x, .refl _ _, rfl⟩
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨b, hb, he⟩ := incl_neighbors two inv edge (hx.2 _ ha)
      (fun b hb => hx.2 b (ha.trans (adj_cycle hb))) (Or.inl rfl)
    exact ⟨b, ha.trans (adj_cycle hb), he⟩
  constructor
  · rintro ⟨z, hz, bz, bt⟩
    obtain ⟨a, ha, rfl⟩ := liftAll z hz
    obtain ⟨b, hb, he⟩ := incl_neighbors two inv edge (hx.2 _ ha)
      (fun b hb => hx.2 b (ha.trans (adj_cycle hb))) (Or.inl rfl)
    have db := hx.2 b (ha.trans (adj_cycle hb))
    exact hx.1 ((mixed_congr ha).mpr (double_mixed hb ((stat _ (hx.2 _ ha)).mp bz)
      ((stat _ db).mp (he ▸ bt))))
  · intro z hz
    obtain ⟨a, ha, rfl⟩ := liftAll z hz
    exact dom a (hx.2 _ ha)

private def degreeIn {α : Type*} [DecidableEq α] (t : Equiv.Perm α)
    (A : Finset α) (x : α) := ((nbr t x) ∩ A).card

private theorem incidence {α : Type*} [DecidableEq α] (t : Equiv.Perm α) (A H : Finset α) :
    ∑ x ∈ A, degreeIn t H x = ∑ y ∈ H, degreeIn t A y := by
  classical
  have count : ∀ (J : Finset α) x, degreeIn t J x = ∑ y ∈ J, if adj t x y then 1 else 0 := by
    intro J x
    rw [Finset.sum_boole, degreeIn]
    congr 1
    ext y
    simp [mem_nbr, and_comm]
  simp only [count]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by rw [adj_rev (x := x)]

private def labs {α L : Type*} [DecidableEq α] [DecidableEq L] (t : Equiv.Perm α)
    (N : Finset α) (q : α → L) (x : α) := ((nbr t x ∩ N).image q)

private theorem count_defects {α L : Type*} [Fintype α] [DecidableEq α] [DecidableEq L]
    (t : Equiv.Perm α) (B D : α → Prop) (f : α → α) (q : α → L)
    (N V M E : Finset α)
    (hN : ∀ x, x ∈ N ↔ ¬ B x)
    (hV : ∀ x, x ∈ V ↔ full t B D x ∧ B x)
    (hM : ∀ x, x ∈ M ↔ full t B D x ∧ ¬ D x)
    (hE : ∀ x, x ∈ E ↔ mixed t B x ∧ B x ∧ ¬ D x)
    (two : ∀ x, t (t x) ≠ x) (cov : ∀ x, B x ∨ B (t x))
    (inv : ∀ x, D x → f (f x) = x) (stat : ∀ x, D x → (B (f x) ↔ B x))
    (edge : ∀ x y, D x → D y → adj t (f x) y → adj t x (f y))
    (inj : ∀ x, Set.InjOn q ↑(nbr t x ∩ N))
    (agree : ∀ x a b, D x → adj t x a → adj t (f x) b → a ∈ N → b ∈ N → q a = q b → D a)
    (m : ℕ) (bound : ∑ v ∈ V, (labs t N q v ∪ labs t N q (f v)).card ≤ 2 * V.card + 4 * m) :
    M.card ≤ E.card + 2 * m := by
  classical
  have dv : ∀ x ∈ V, D x := by
    intro x hx
    obtain ⟨hf, hb⟩ := (hV x).mp hx
    exact hf.2 x (.refl _ _) hb
  have sn : ∀ x ∈ M, x ∈ N := by
    intro x hx
    obtain ⟨hf, hd⟩ := (hM x).mp hx
    exact (hN x).mpr (fun hb => hd (hf.2 x (.refl _ _) hb))
  have allV : ∀ x ∈ M, degreeIn t V x = 2 := by
    intro x hx
    have hn : nbr t x ⊆ V := by
      intro a ha
      have he := mem_nbr.mp ha
      exact (hV _).mpr ⟨(full_congr (adj_cycle he)).mp ((hM _).mp hx).1,
        (adj_cover cov he).resolve_left ((hN x).mp (sn _ hx))⟩
    rw [degreeIn, Finset.inter_eq_left.mpr hn, nbr_two two]
  have localCount (v) (hv : v ∈ V) :
      degreeIn t M v + 2 ≤ degreeIn t E (f v) + (labs t N q v ∪ labs t N q (f v)).card := by
    have bv := ((hV v).mp hv).2
    have bf := (stat v (dv v hv)).mpr bv
    have hf := ((hV v).mp hv).1
    have enemy (y) (hy : adj t (f v) y) (by' : B y) : y ∈ E := by
      apply (hE _).mpr
      refine ⟨double_mixed (adj_rev.mp hy) by' bf, by', ?_⟩
      intro dy
      exact hf.1 (double_mixed (edge _ _ (dv _ hv) dy hy) bv ((stat _ dy).mpr by'))
    have cover : nbr t (f v) ⊆ (nbr t (f v) ∩ N) ∪ (nbr t (f v) ∩ E) := by
      intro y hy
      by_cases hb : B y
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hy, enemy _ (mem_nbr.mp hy) hb⟩)
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hy, (hN _).mpr hb⟩)
    have size := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
    rw [nbr_two two] at size
    let A := (nbr t v ∩ M).image q
    have sub : nbr t v ∩ M ⊆ nbr t v ∩ N := fun y hy =>
      Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy).1, sn y (Finset.mem_inter.mp hy).2⟩
    have cA : A.card = degreeIn t M v := Finset.card_image_of_injOn ((inj v).mono sub)
    have cL : (labs t N q (f v)).card = (nbr t (f v) ∩ N).card := Finset.card_image_of_injOn (inj _)
    have dis : Disjoint A (labs t N q (f v)) := by
      apply Finset.disjoint_left.mpr
      intro l hl hr
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hl
      obtain ⟨b, hb, he⟩ := Finset.mem_image.mp hr
      obtain ⟨an, am⟩ := Finset.mem_inter.mp ha
      obtain ⟨bn, bs⟩ := Finset.mem_inter.mp hb
      exact ((hM _).mp am).2 (agree _ _ _ (dv _ hv) (mem_nbr.mp an) (mem_nbr.mp bn) (sn _ am) bs he.symm)
    have le := Finset.card_le_card (Finset.union_subset_union_left (t := labs t N q (f v))
      (Finset.image_subset_image (f := q) sub))
    change (A ∪ labs t N q (f v)).card ≤ (labs t N q v ∪ labs t N q (f v)).card at le
    rw [Finset.card_union_of_disjoint dis, cA, cL] at le
    unfold degreeIn
    unfold degreeIn at le
    omega
  have injV : Set.InjOn f ↑V := by
    intro x hx y hy eq
    simpa [inv x (dv x hx), inv y (dv y hy)] using congrArg f eq
  have charges : ∑ v ∈ V, degreeIn t E (f v) ≤ 2 * E.card := by
    rw [← Finset.sum_image injV, incidence]
    calc
      _ ≤ ∑ _y ∈ E, 2 := Finset.sum_le_sum fun y _ =>
        (Finset.card_le_card Finset.inter_subset_left).trans_eq (nbr_two two y)
      _ = _ := by simp [Nat.mul_comm]
  have sum := Finset.sum_le_sum localCount
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, incidence t V M,
    Finset.sum_congr rfl allV] at sum
  simp only [Finset.sum_const, smul_eq_mul] at sum
  omega

private def side {α β : Type*} (r c : α → β) (p : α × Bool) : β :=
  bif p.2 then c p.1 else r p.1

private def step {α : Type*} (σ : Equiv.Perm α) : Equiv.Perm (α × Bool) where
  toFun p := (σ p.1, !p.2)
  invFun p := (σ.symm p.1, !p.2)
  left_inv p := by simp
  right_inv p := by simp

private def flipMap {α : Type*} (r c : α → α) (p : α × Bool) :=
  (side r c p, !p.2)

private theorem step_adj {α : Type*} (σ : Equiv.Perm α) (x y : α × Bool) :
    adj (step σ) x y ↔ adj σ x.1 y.1 ∧ y.2 = !x.2 := by
  rcases x with ⟨x, _ | _⟩ <;> rcases y with ⟨y, _ | _⟩ <;> simp [adj, step]

private theorem step_two {α : Type*} {σ : Equiv.Perm α} (h : ∀ x, σ (σ x) ≠ x)
    (p : α × Bool) : step σ (step σ p) ≠ p := fun e => h p.1 (congrArg Prod.fst e)

private theorem cycle_next {α : Type*} (t : Equiv.Perm α) (x : α) : t.SameCycle x (t x) :=
  adj_cycle (Or.inl rfl)

private theorem row_reach {α : Type*} [Fintype α] {σ : Equiv.Perm α} {z x : α}
    (h : (step σ).SameCycle (z, false) (x, false)) : ∃ i : ℕ, (σ ^ (2 * i)) z = x := by
  classical
  obtain ⟨k, _, _, hk⟩ := h.exists_pow_eq _
  have powers (j : ℕ) : ((step σ) ^ (2*j)) (z, false) = ((σ ^ (2*j)) z, false) := by
    induction j with
    | zero => simp
    | succ j ih =>
      simp only [Nat.mul_succ, pow_add, pow_two, Equiv.Perm.mul_apply] at *
      rw [show (step σ ^ (2*j)) (step σ (step σ (z,false))) =
            step σ (step σ ((step σ ^ (2*j)) (z,false))) by
            change ((step σ ^ (2*j) * step σ ^ 2) (z,false)) =
              ((step σ ^ 2 * step σ ^ (2*j)) (z,false))
            rw [← pow_add, Nat.add_comm, pow_add]]
      rw [ih]
      change (σ (σ ((σ ^ (2*j)) z)), false) = ((σ ^ (2*j)) (σ (σ z)), false)
      congr 1
      change (σ ^ 2 * σ ^ (2*j)) z = (σ ^ (2*j) * σ ^ 2) z
      rw [← pow_add, Nat.add_comm, pow_add]
  rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
  · have e : k = 2 * (k / 2) := by omega
    rw [e, powers] at hk
    exact ⟨_, congrArg Prod.fst hk⟩
  · have e : k = 2 * (k / 2) + 1 := by omega
    rw [e, pow_succ', Equiv.Perm.mul_apply, powers] at hk
    exact Bool.noConfusion (congrArg Prod.snd hk)

private def sl {α : Type*} [Fintype α] [DecidableEq α] (H : Finset (α × Bool)) (b : Bool) :=
  elems fun x => (x,b) ∈ H

private theorem sum_sides {α : Type*} [Fintype α] [DecidableEq α] (H : Finset (α × Bool))
    (f : α × Bool → ℕ) : ∑ p ∈ H, f p =
      (∑ x ∈ sl H false, f (x,false)) + ∑ x ∈ sl H true, f (x,true) := by
  classical
  let part (b : Bool) := (sl H b).image (fun x => (x,b))
  have mem (p : α × Bool) (b : Bool) : p ∈ part b ↔ p ∈ H ∧ p.2 = b := by
    rcases p with ⟨x,c⟩
    simp [part, sl, elems]
    aesop
  have hu : H = part false ∪ part true := by
    ext p
    cases p with | mk x b => cases b <;> simp [mem]
  have hd : Disjoint (part false) (part true) := by
    apply Finset.disjoint_left.mpr
    intro p hl hr
    exact Bool.noConfusion (((mem _ _).mp hl).2.symm.trans ((mem _ _).mp hr).2)
  rw [hu, Finset.sum_union hd]
  change _ = (∑ x ∈ sl (part false ∪ part true) false, _) + _
  rw [← hu]
  unfold part
  rw [Finset.sum_image, Finset.sum_image] <;> intro a _ b _ eq <;> exact congrArg Prod.fst eq

private theorem card_sides {α : Type*} [Fintype α] [DecidableEq α] (H : Finset (α × Bool)) :
    H.card = (sl H false).card + (sl H true).card := by
  simpa using sum_sides H (fun _ => 1)

private theorem choices {α : Type*} (Mat : α → α → Prop)
    (row : ∀ x y z, Mat x y → Mat x z → y = z)
    (col : ∀ x y z, Mat x z → Mat y z → x = y) :
    ∃ r c : α → α, (∀ x, (∃ y, Mat x y) → Mat x (r x)) ∧
      (∀ y, (∃ x, Mat x y) → Mat (c y) y) ∧
      (∀ x y, Mat x y → r x = y ∧ c y = x) := by
  classical
  let r x := if h : ∃ y, Mat x y then h.choose else x
  let c y := if h : ∃ x, Mat x y then h.choose else y
  have hr x (h : ∃ y, Mat x y) : Mat x (r x) := by simpa [r, h] using h.choose_spec
  have hc y (h : ∃ x, Mat x y) : Mat (c y) y := by simpa [c, h] using h.choose_spec
  exact ⟨r,c,hr,hc,fun x y h => ⟨row _ _ _ (hr _ ⟨_,h⟩) h, col _ _ _ (hc _ ⟨_,h⟩) h⟩⟩

private def repres {α : Type*} (σ : Equiv.Perm α) (p : α × Bool) :=
  bif p.2 then σ p.1 else p.1

private theorem repres_cycle {α : Type*} (σ : Equiv.Perm α) (p : α × Bool) :
    (step σ).SameCycle p (repres σ p, false) := by
  rcases p with ⟨x, _ | _⟩
  · exact .refl _ _
  · exact cycle_next (step σ) (x,true)

private theorem mixed_mark {α : Type*} [Fintype α] {σ : Equiv.Perm α} (B : α × Bool → Prop)
    (cov : ∀ p, B p ∨ B (step σ p)) (x : α)
    (hm : mixed (step σ) B (x,false)) :
    ∃ z, (step σ).SameCycle (x,false) (z,false) ∧ B (z,false) ∧ B (σ z,true) := by
  classical
  by_contra! hn
  obtain ⟨⟨z,b⟩, hz, hb, hnext⟩ := hm
  cases b with
  | false => exact hn z hz hb hnext
  | true =>
    have propagate : ∀ p, (step σ).SameCycle (σ z,false) p →
        (step σ).SameCycle (x,false) p ∧ (bif p.2 then ¬ B p else B p) := by
      intro p hp
      apply cycle_ind hp (P := fun p => (step σ).SameCycle (x,false) p ∧
        (bif p.2 then ¬ B p else B p))
      · exact ⟨hz.trans (cycle_next _ _), hnext⟩
      · rintro ⟨a,_ | _⟩ ⟨ha, hs⟩
        · exact ⟨ha.trans (cycle_next _ _), hn a ha hs⟩
        · exact ⟨ha.trans (cycle_next _ _), (cov _).resolve_left hs⟩
    exact (propagate (z,true) (cycle_next (step σ) (z,true)).symm).2 hb

private theorem mark_count {n : ℕ} (σ : Equiv.Perm (Fin n)) (R C : Finset (Fin n))
    (cov : ∀ x, x ∈ R ∨ σ x ∈ C) :
    (elems (fun z => z ∈ R ∧ σ z ∈ C)).card + n = R.card + C.card := by
  classical
  let H := elems (fun z => σ z ∈ C)
  have eq : H.image σ = C := by
    ext y
    simp only [Finset.mem_image, H, in_elems]
    exact ⟨fun ⟨a, h, e⟩ => e ▸ h, fun h => ⟨σ.symm y, by simpa using h, by simp⟩⟩
  have card := Finset.card_image_of_injective H σ.injective
  rw [eq] at card
  have un : R ∪ H = Finset.univ := by
    ext x
    simpa [H, elems] using cov x
  have inter : R ∩ H = elems (fun z => z ∈ R ∧ σ z ∈ C) := by ext; simp [H, elems]
  have cc := Finset.card_union_add_card_inter R H
  rw [un, inter, Finset.card_univ, Fintype.card_fin] at cc
  omega

private theorem make_marks {n : ℕ} (σ : Equiv.Perm (Fin n)) (R C : Finset (Fin n))
    (B D : Fin n × Bool → Prop) (br : ∀ x, B (x,false) ↔ x ∈ R)
    (bc : ∀ y, B (y,true) ↔ y ∈ C) (cov : ∀ p, B p ∨ B (step σ p))
    (E M : Finset (Fin n × Bool)) (hE : ∀ p, p ∈ E ↔ mixed (step σ) B p ∧ B p ∧ ¬ D p)
    (hM : ∀ p, p ∈ M ↔ full (step σ) B D p ∧ ¬ D p)
    (m : ℕ) (bound : M.card ≤ E.card + 2 * m) :
    ∃ Z : Finset (Fin n), Z.card + n ≤ R.card + C.card + (elems (fun p => B p ∧ ¬ D p)).card + 2*m ∧
      ∀ x, ¬good (step σ) B D (x,false) → ∃ z ∈ Z, ∃ i : ℕ, (σ ^ (2*i)) z = x := by
  classical
  let W := elems (fun z => z ∈ R ∧ σ z ∈ C)
  let H := elems (fun p => ¬ mixed (step σ) B p ∧ B p ∧ ¬ D p)
  let Z := W ∪ (H.image (repres σ) ∪ M.image (repres σ))
  have split : E ∪ H = elems (fun p => B p ∧ ¬ D p) := by
    ext p
    simp only [Finset.mem_union, hE, H, in_elems]
    tauto
  have dis : Disjoint E H := by
    apply Finset.disjoint_left.mpr
    exact fun p he hh => (in_elems.mp hh).1 ((hE p).mp he).1
  have ct := Finset.card_union_of_disjoint dis
  rw [split] at ct
  refine ⟨Z, ?_, ?_⟩
  · have hw : W.card + n = R.card + C.card := mark_count σ R C (fun x =>
      (cov (x,false)).imp (br _).mp (bc _).mp)
    have h1 := Finset.card_union_le W (H.image (repres σ) ∪ M.image (repres σ))
    have h2 := Finset.card_union_le (H.image (repres σ)) (M.image (repres σ))
    have h3 := Finset.card_image_le (s := H) (f := repres σ)
    have h4 := Finset.card_image_le (s := M) (f := repres σ)
    dsimp only [Z]
    omega
  intro x hx
  by_cases hm : mixed (step σ) B (x,false)
  · obtain ⟨z, hz, hb, hc⟩ := mixed_mark B cov x hm
    exact ⟨z, Finset.mem_union_left _ (in_elems.mpr ⟨(br _).mp hb, (bc _).mp hc⟩), row_reach hz.symm⟩
  have pick (p) (hp : (step σ).SameCycle (x,false) p) (h : p ∈ H ∨ p ∈ M) :
      ∃ z ∈ Z, ∃ i : ℕ, (σ ^ (2*i)) z = x := by
    refine ⟨repres σ p, Finset.mem_union_right _ (Finset.mem_union.mpr ?_),
      row_reach (hp.trans (repres_cycle _ _)).symm⟩
    exact h.imp (fun e => Finset.mem_image_of_mem _ e) (fun e => Finset.mem_image_of_mem _ e)
  by_cases hf : full (step σ) B D (x,false)
  · have hn : ¬ ∀ p, (step σ).SameCycle (x,false) p → D p := fun hd => hx ⟨hm, hd⟩
    push Not at hn
    obtain ⟨p, hp, hd⟩ := hn
    exact pick p hp (Or.inr ((hM _).mpr ⟨(full_congr hp).mp hf, hd⟩))
  · have hn : ¬ ∀ p, (step σ).SameCycle (x,false) p → B p → D p := fun hd => hf ⟨hm, hd⟩
    push Not at hn
    obtain ⟨p, hp, hb, hd⟩ := hn
    exact pick p hp (Or.inl (in_elems.mpr ⟨hm ∘ (mixed_congr hp).mpr, hb, hd⟩))

private theorem two_edges {α : Type*} {σ : Equiv.Perm α} {a b c : α}
    (h : adj σ a b) (g : adj σ b c) (ne : a ≠ c) :
    c = σ (σ a) ∨ c = σ.symm (σ.symm a) := by
  rcases h with e | e <;> rcases g with k | k
  · exact Or.inl (by rw [e,k])
  · exact False.elim (ne (σ.injective (e.trans k.symm)))
  · exact False.elim (ne (e.symm.trans k))
  · exact Or.inr (by rw [← e, ← k]; simp)

private theorem good_sets {n : ℕ} (σ : Equiv.Perm (Fin n)) (two : ∀ x, σ (σ x) ≠ x)
    (B D : Fin n × Bool → Prop) (r c : Fin n → Fin n)
    (cov : ∀ p, B p ∨ B (step σ p))
    (dom : ∀ p, D p → D (flipMap r c p))
    (inv : ∀ p, D p → flipMap r c (flipMap r c p) = p)
    (stat : ∀ p, D p → (B (flipMap r c p) ↔ B p))
    (edge : ∀ p q, D p → D q → adj (step σ) p q → adj (step σ) (flipMap r c p) (flipMap r c q))
    (Z : Finset (Fin n)) (hit : ∀ x, ¬good (step σ) B D (x,false) →
      ∃ z ∈ Z, ∃ i : ℕ, (σ ^ (2*i)) z = x) :
    ∃ S U : Finset (Fin n),
      (∀ x, x ∈ S ∨ x ∈ U ∨ ∃ z ∈ Z, ∃ i : ℕ, (σ ^ (2*i)) z = x) ∧
      (∀ x ∈ S, σ (σ x) ∈ S ∧ σ (r x) ∈ U ∧
        (r (σ (σ x)) = σ (σ (r x)) ∨ r (σ (σ x)) = σ.symm (σ.symm (r x)))) ∧
      (∀ x ∈ S, ∀ y ∈ S, r x = r y → x = y) ∧
      (∀ y ∈ U, σ (σ y) ∈ U ∧ ∃ x ∈ S, σ (r x) = y) ∧
      (∀ x ∈ S, x ∉ U) := by
  classical
  let G := good (step σ) B D
  let S := elems (fun x => G (x,false) ∧ ¬B (x,false))
  let U := elems (fun x => G (x,false) ∧ B (x,false))
  have move (p) : G p ↔ G (step σ p) := good_congr (cycle_next _ _)
  have alt (p) (gp : G p) : B (step σ p) ↔ ¬ B p :=
    ⟨fun hn hp => gp.1 ⟨p, .refl _ _, hp, hn⟩, fun hp => (cov p).resolve_left hp⟩
  have mv2 (p) (gp : G p) : G (step σ (step σ p)) ∧ (B (step σ (step σ p)) ↔ B p) := by
    have gn := (move p).mp gp
    exact ⟨(move _).mp gn, by rw [alt _ gn, alt _ gp, not_not]⟩
  have imageG (p) (gp : G p) : G (flipMap r c p) :=
    partner_good (step_two two) dom inv stat edge gp
  have din (p) (gp : G p) : D p := gp.2 _ (.refl _ _)
  have injR (x y) (hx : G (x,false)) (hy : G (y,false)) (e : r x = r y) : x = y := by
    have ex : c (r x) = x := congrArg Prod.fst (inv _ (din _ hx))
    have ey : c (r y) = y := congrArg Prod.fst (inv _ (din _ hy))
    simpa only [ex, ey] using congrArg c e
  refine ⟨S,U,?_,?_,?_,?_,?_⟩
  · intro x
    by_cases hx : G (x,false)
    · by_cases hb : B (x,false)
      · exact Or.inr (Or.inl (in_elems.mpr ⟨hx,hb⟩))
      · exact Or.inl (in_elems.mpr ⟨hx,hb⟩)
    · exact Or.inr (Or.inr (hit _ hx))
  · intro x hx
    obtain ⟨gx, bx⟩ := in_elems.mp hx
    obtain ⟨g2, b2⟩ := mv2 (x,false) gx
    have gr : G (r x,true) := imageG _ gx
    have br : ¬ B (r x,true) := bx ∘ (stat _ (din _ gx)).mp
    refine ⟨in_elems.mpr ⟨g2, bx ∘ b2.mp⟩, in_elems.mpr ⟨(move _).mp gr, (alt _ gr).mpr br⟩, ?_⟩
    have g1 := (move _).mp gx
    have e1 := edge _ _ (din _ gx) (din _ g1) (Or.inl rfl)
    have e2 := edge _ _ (din _ g1) (din _ g2) (Or.inl rfl)
    apply two_edges ((step_adj σ _ _).mp e1).1 ((step_adj σ _ _).mp e2).1
    exact fun e => two x (injR _ _ g2 gx e.symm)
  · intro x hx y hy
    exact injR x y (in_elems.mp hx).1 (in_elems.mp hy).1
  · intro y hy
    obtain ⟨gy, by'⟩ := in_elems.mp hy
    obtain ⟨g2,b2⟩ := mv2 (y,false) gy
    let p := (σ.symm y,true)
    have e : step σ p = (y,false) := by simp [step,p]
    have gp := (move p).mpr (e ▸ gy)
    have bp := (alt p gp).mp (e ▸ by')
    have fp := imageG p gp
    have dfp := (stat p (din p gp)).mp
    have hi : r (c (σ.symm y)) = σ.symm y := congrArg Prod.fst (inv _ (din _ gp))
    exact ⟨in_elems.mpr ⟨g2,b2.mpr by'⟩, c (σ.symm y), in_elems.mpr ⟨fp, bp ∘ dfp⟩, by rw [hi]; simp⟩
  · intro x hx hu
    exact (in_elems.mp hx).2 (in_elems.mp hu).2

private theorem sum_partners {α : Type*} [Fintype α] [DecidableEq α]
    (V : Finset (α × Bool)) (r c : α → α) (k : α × Bool → ℕ) (OK : α → Prop)
    (row : ∀ x ∈ sl V false, OK x)
    (col : ∀ y ∈ sl V true, OK (c y) ∧ r (c y) = y ∧ k (y,true) = k (c y,false))
    (m : ℕ) (bound : ∀ I : Finset α, (∀ x ∈ I, OK x) → ∑ x ∈ I, k (x,false) ≤ 2 * I.card + 2*m) :
    ∑ p ∈ V, k p ≤ 2 * V.card + 4*m := by
  classical
  have hi : Set.InjOn c ↑(sl V true) := by
    intro a ha b hb eq
    simpa [(col a ha).2.1, (col b hb).2.1] using congrArg r eq
  have h1 := bound _ row
  have h2 := bound ((sl V true).image c) (by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact (col y hy).1)
  rw [Finset.sum_image hi, Finset.card_image_of_injOn hi] at h2
  rw [sum_sides, card_sides, Finset.sum_congr (s₂ := sl V true) rfl (fun y hy => (col y hy).2.2)]
  omega

private theorem side_labels {n : ℕ} {L : Type*} [DecidableEq L] (σ : Equiv.Perm (Fin n))
    (R C : Finset (Fin n)) (qr qc : Fin n → L) (x : Fin n) :
    let N := elems (fun p => ¬side (fun a => a ∈ R) (fun a => a ∈ C) p)
    (labs (step σ) N (side qr qc) (x,false) =
      (Finset.univ.filter (fun y => y ∉ C ∧ (σ x = y ∨ σ y = x))).image qc) ∧
    (labs (step σ) N (side qr qc) (x,true) =
      (Finset.univ.filter (fun y => y ∉ R ∧ (σ y = x ∨ σ x = y))).image qr) := by
  classical
  dsimp only
  constructor <;> ext l <;>
    simp [labs, Finset.mem_image, Prod.exists, Bool.exists_bool, mem_nbr, step, adj, elems, side,
      and_comm, or_comm]
private theorem account {n : ℕ} (R C : Finset (Fin n)) (Mat : Fin n → Fin n → Prop)
    (r c : Fin n → Fin n)
    (hr : ∀ x, (∃ y, Mat x y) → Mat x (r x)) (hc : ∀ y, (∃ x, Mat x y) → Mat (c y) y)
    (rc : ∀ x y, Mat x y → r x = y ∧ c y = x)
    (stat : ∀ x y, Mat x y → (x ∈ R ↔ y ∈ C)) :
    let B := side (fun x => x ∈ R) (fun y => y ∈ C)
    let D := side (fun x => ∃ y, Mat x y) (fun y => ∃ x, Mat x y)
    R.card + C.card + (elems (fun p => B p ∧ ¬ D p)).card =
      2 * (R.card + (Finset.univ.filter (fun y => y ∈ C ∧ ¬ ∃ x, Mat x y)).card) := by
  classical
  dsimp only
  let A := R.filter (fun x => ∃ y, Mat x y)
  let H := C.filter (fun y => ∃ x, Mat x y)
  have bij : A.card = H.card := by
    apply Finset.card_nbij' r c
    · intro a ha
      obtain ⟨ar,hd⟩ := Finset.mem_filter.mp ha
      have m := hr _ hd
      exact Finset.mem_filter.mpr ⟨(stat _ _ m).mp ar, _, m⟩
    · intro b hb
      obtain ⟨bc,hd⟩ := Finset.mem_filter.mp hb
      have m := hc _ hd
      exact Finset.mem_filter.mpr ⟨(stat _ _ m).mpr bc, _, m⟩
    · exact fun a ha => (rc _ _ (hr _ (Finset.mem_filter.mp ha).2)).2
    · exact fun b hb => (rc _ _ (hc _ (Finset.mem_filter.mp hb).2)).1
  have sr := Finset.card_filter_add_card_filter_not (s := R) (fun x => ∃ y, Mat x y)
  have sc := Finset.card_filter_add_card_filter_not (s := C) (fun y => ∃ x, Mat x y)
  change A.card + _ = _ at sr
  change H.card + _ = _ at sc
  rw [card_sides]
  have sliceR : sl (elems (fun p => side (fun x => x ∈ R) (fun y => y ∈ C) p ∧
      ¬side (fun x => ∃ y, Mat x y) (fun y => ∃ x, Mat x y) p)) false =
      R.filter (fun x => ¬ ∃ y, Mat x y) := by ext; simp [sl, elems, side]
  have sliceC : sl (elems (fun p => side (fun x => x ∈ R) (fun y => y ∈ C) p ∧
      ¬side (fun x => ∃ y, Mat x y) (fun y => ∃ x, Mat x y) p)) true =
      C.filter (fun y => ¬ ∃ x, Mat x y) := by ext; simp [sl, elems, side]
  have cu : (Finset.univ.filter (fun y => y ∈ C ∧ ¬ ∃ x, Mat x y)) =
      C.filter (fun y => ¬ ∃ x, Mat x y) := by ext; simp
  rw [sliceR,sliceC,cu]
  omega

private theorem port_labels {n : ℕ} {L : Type*} (σ : Equiv.Perm (Fin n)) (R C : Finset (Fin n))
    (Mat : Fin n → Fin n → Prop) (qr qc : Fin n → L) (r c : Fin n → Fin n)
    (hqr : ∀ x y, x ∉ R → y ∉ R → qr x = qr y → x = y)
    (hqc : ∀ x y, x ∉ C → y ∉ C → qc x = qc y → x = y)
    (hq : ∀ x y, x ∉ R → y ∉ C → (Mat x y ↔ qr x = qc y)) :
    let B := side (fun x => x ∈ R) (fun y => y ∈ C)
    let D := side (fun x => ∃ y, Mat x y) (fun y => ∃ x, Mat x y)
    let N := elems (fun p => ¬ B p)
    (∀ p, Set.InjOn (side qr qc) ↑(nbr (step σ) p ∩ N)) ∧
    (∀ p a b, D p → adj (step σ) p a → adj (step σ) (flipMap r c p) b →
      a ∈ N → b ∈ N → side qr qc a = side qr qc b → D a) := by
  classical
  dsimp only
  constructor
  · intro p a ha b hb e
    obtain ⟨ea,na⟩ := Finset.mem_inter.mp ha
    obtain ⟨eb,nb⟩ := Finset.mem_inter.mp hb
    have ss := ((step_adj σ _ _).mp (mem_nbr.mp ea)).2.trans
      ((step_adj σ _ _).mp (mem_nbr.mp eb)).2.symm
    obtain ⟨a,ab⟩ := a
    obtain ⟨b,bb⟩ := b
    change ab = bb at ss
    subst bb
    simp only [in_elems] at na nb
    cases ab
    · exact Prod.ext (hqr _ _ na nb e) rfl
    · exact Prod.ext (hqc _ _ na nb e) rfl
  · intro p a b _ ea eb na nb e
    have sa := ((step_adj σ _ _).mp ea).2
    have sb := ((step_adj σ _ _).mp eb).2
    change b.2 = !(!p.2) at sb
    rw [Bool.not_not] at sb
    rcases p with ⟨p,pb⟩
    rcases a with ⟨a,ab⟩
    rcases b with ⟨b,bb⟩
    change ab = !pb at sa
    change bb = pb at sb
    subst ab
    subst bb
    simp only [in_elems] at na nb
    cases pb
    · exact ⟨b, (hq b a nb na).mpr e.symm⟩
    · exact ⟨b, (hq a b na nb).mpr e⟩

private theorem port_match {n : ℕ} (σ : Equiv.Perm (Fin n)) (R C : Finset (Fin n))
    (Mat : Fin n → Fin n → Prop) (r c : Fin n → Fin n)
    (hr : ∀ x, (∃ y, Mat x y) → Mat x (r x)) (hc : ∀ y, (∃ x, Mat x y) → Mat (c y) y)
    (rc : ∀ x y, Mat x y → r x = y ∧ c y = x)
    (hstat : ∀ x y, Mat x y → (x ∈ R ↔ y ∈ C))
    (hadj : ∀ t t' b' b, Mat t t' → Mat b' b → (adj σ t b ↔ adj σ b' t')) :
    let B := side (fun x => x ∈ R) (fun y => y ∈ C)
    let D := side (fun x => ∃ y, Mat x y) (fun y => ∃ x, Mat x y)
    let f := flipMap r c
    (∀ p, D p → D (f p)) ∧ (∀ p, D p → f (f p) = p) ∧
      (∀ p, D p → (B (f p) ↔ B p)) ∧
      (∀ p q, D p → D q → adj (step σ) p q → adj (step σ) (f p) (f q)) := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · rintro ⟨x,_ | _⟩ hx
    · exact ⟨x, hr _ hx⟩
    · exact ⟨x, hc _ hx⟩
  · rintro ⟨x,_ | _⟩ hx
    · exact Prod.ext (rc _ _ (hr _ hx)).2 rfl
    · exact Prod.ext (rc _ _ (hc _ hx)).1 rfl
  · rintro ⟨x,_ | _⟩ hx
    · exact (hstat _ _ (hr _ hx)).symm
    · exact hstat _ _ (hc _ hx)
  · rintro ⟨x,xb⟩ ⟨y,yb⟩ hx hy h
    obtain ⟨ha,hb⟩ := (step_adj σ _ _).mp h
    change yb = !xb at hb
    subst yb
    apply (step_adj σ _ _).mpr
    cases xb
    · exact ⟨adj_rev.mp ((hadj _ _ _ _ (hr _ hx) (hc _ hy)).mp ha), rfl⟩
    · exact ⟨(hadj _ _ _ _ (hr _ hy) (hc _ hx)).mp (adj_rev.mp ha), rfl⟩

private theorem port_budget {n : ℕ} (σ : Equiv.Perm (Fin n)) (R C : Finset (Fin n))
    (Mat : Fin n → Fin n → Prop) (qr qc : Fin n → Option (ℕ × Bool)) (r c : Fin n → Fin n)
    (hr : ∀ x, (∃ y, Mat x y) → Mat x (r x)) (hc : ∀ y, (∃ x, Mat x y) → Mat (c y) y)
    (rc : ∀ x y, Mat x y → r x = y ∧ c y = x)
    (stat : ∀ x y, Mat x y → (x ∈ R ↔ y ∈ C)) (m : ℕ)
    (hL3 : ∀ I : Finset (Fin n), ∀ cm : Fin n → Fin n, (∀ r ∈ I, r ∈ R ∧ Mat r (cm r)) →
      ∑ r ∈ I, (((Finset.univ.filter (fun t : Fin n => t ∉ R ∧ (σ t = cm r ∨ σ (cm r) = t))).image qr) ∪
        ((Finset.univ.filter (fun t' : Fin n => t' ∉ C ∧ (σ r = t' ∨ σ t' = r))).image qc)).card
        ≤ 2 * I.card + 2 * m)
    :
    let B := side (fun x => x ∈ R) (fun y => y ∈ C)
    let D := side (fun x => ∃ y, Mat x y) (fun y => ∃ x, Mat x y)
    let N := elems (fun p => ¬ B p)
    let V := elems (fun p => full (step σ) B D p ∧ B p)
    let Q := labs (step σ) N (side qr qc)
    ∑ p ∈ V, (Q p ∪ Q (flipMap r c p)).card ≤ 2 * V.card + 4*m := by
  classical
  intro B D N V Q
  let k (p : Fin n × Bool) := (Q p ∪ Q (flipMap r c p)).card
  apply sum_partners V r c k (fun x => x ∈ R ∧ Mat x (r x))
  · intro x hx
    have hh : full (step σ) B D (x,false) ∧ B (x,false) := by simpa only [sl, V, in_elems] using hx
    exact ⟨hh.2, hr _ (hh.1.2 _ (.refl _ _) hh.2)⟩
  · intro y hy
    have hh : full (step σ) B D (y,true) ∧ B (y,true) := by simpa only [sl, V, in_elems] using hy
    have mat := hc _ (hh.1.2 _ (.refl _ _) hh.2)
    have eq := (rc _ _ mat).1
    refine ⟨⟨(stat _ _ mat).mpr hh.2, eq.symm ▸ mat⟩, eq, ?_⟩
    change (Q (y,true) ∪ Q (c y,false)).card = (Q (c y,false) ∪ Q (r (c y),true)).card
    rw [eq, Finset.union_comm]
  · intro I hi
    have h := hL3 I r hi
    convert h using 1
    apply Finset.sum_congr rfl
    intro x _
    change (Q (x,false) ∪ Q (r x,true)).card = _
    rw [Finset.union_comm]
    change (labs (step σ) N (side qr qc) (r x,true) ∪ labs (step σ) N (side qr qc) (x,false)).card = _
    rw [(side_labels σ R C qr qc (r x)).2, (side_labels σ R C qr qc x).1]

theorem floor_struct {n : ℕ} (σ : Equiv.Perm (Fin n))
    (h2 : ∀ x, σ (σ x) ≠ x) (h4 : ∀ x, σ (σ (σ (σ x))) ≠ x)
    (R C : Finset (Fin n)) (Mat : Fin n → Fin n → Prop) (qr qc : Fin n → Option (ℕ × Bool)) (m s : ℕ)
    (hcov : ∀ x, (x ∈ R ∨ σ x ∈ C) ∧ (σ x ∈ R ∨ x ∈ C))
    (hfun : ∀ x y y', Mat x y → Mat x y' → y = y')
    (hinj : ∀ x x' y, Mat x y → Mat x' y → x = x')
    (hstat : ∀ x y, Mat x y → (x ∈ R ↔ y ∈ C))
    (hadj : ∀ t t' b' b, Mat t t' → Mat b' b → ((σ t = b ∨ σ b = t) ↔ (σ b' = t' ∨ σ t' = b')))
    (hqr : ∀ x x', x ∉ R → x' ∉ R → qr x = qr x' → x = x')
    (hqc : ∀ y y', y ∉ C → y' ∉ C → qc y = qc y' → y = y')
    (hq : ∀ x y, x ∉ R → y ∉ C → (Mat x y ↔ qr x = qc y))
    (hL3 : ∀ I : Finset (Fin n), ∀ cm : Fin n → Fin n, (∀ r ∈ I, r ∈ R ∧ Mat r (cm r)) →
      ∑ r ∈ I, (((Finset.univ.filter (fun t : Fin n => t ∉ R ∧ (σ t = cm r ∨ σ (cm r) = t))).image qr) ∪
        ((Finset.univ.filter (fun t' : Fin n => t' ∉ C ∧ (σ r = t' ∨ σ t' = r))).image qc)).card
        ≤ 2 * I.card + 2 * m)
    (hsize : n + n + R.card + (Finset.univ.filter (fun y : Fin n => y ∈ C ∧ ¬ ∃ x, Mat x y)).card + m ≤ s + 1) :
    ∃ (S U Z : Finset (Fin n)) (ψ : Fin n → Fin n),
      5 * n + Z.card ≤ 2 * s + 2 ∧
      (∀ x, x ∈ S ∨ x ∈ U ∨ ∃ z ∈ Z, ∃ i : ℕ, (σ ^ (2 * i)) z = x) ∧
      (∀ x ∈ S, σ (σ x) ∈ S ∧ σ (ψ x) ∈ U ∧
        (ψ (σ (σ x)) = σ (σ (ψ x)) ∨ ψ (σ (σ x)) = σ.symm (σ.symm (ψ x)))) ∧
      (∀ x ∈ S, ∀ y ∈ S, ψ x = ψ y → x = y) ∧
      (∀ y ∈ U, σ (σ y) ∈ U ∧ ∃ x ∈ S, σ (ψ x) = y) ∧
      (∀ x ∈ S, x ∉ U) := by
  classical
  have _ := h4
  obtain ⟨r,c,hr,hc,rc⟩ := choices Mat hfun hinj
  let B := side (fun x => x ∈ R) (fun y => y ∈ C)
  let D := side (fun x => ∃ y, Mat x y) (fun y => ∃ x, Mat x y)
  let t := step σ
  let f := flipMap r c
  let q := side qr qc
  let N := elems (fun p => ¬ B p)
  let V := elems (fun p => full t B D p ∧ B p)
  let M := elems (fun p => full t B D p ∧ ¬ D p)
  let E := elems (fun p => mixed t B p ∧ B p ∧ ¬ D p)
  have cov (p) : B p ∨ B (t p) := by
    rcases p with ⟨x,_ | _⟩
    · exact (hcov x).1
    · exact (hcov x).2.symm
  obtain ⟨dom, inv, stat, edge⟩ := port_match σ R C Mat r c hr hc rc hstat hadj
  obtain ⟨inj, agree⟩ := port_labels σ R C Mat qr qc r c hqr hqc hq
  have cross (x y) (dx : D x) (dy : D y) (he : adj t (f x) y) : adj t x (f y) := by
    have he' := edge (f x) y (dom x dx) dy he
    change adj t (f (f x)) (f y) at he'
    rwa [show f (f x) = x from inv _ dx] at he'
  have pay := port_budget σ R C Mat qr qc r c hr hc rc hstat m hL3
  have count := count_defects t B D f q N V M E (fun _ => in_elems) (fun _ => in_elems)
    (fun _ => in_elems) (fun _ => in_elems) (step_two h2) cov inv stat cross inj agree m pay
  obtain ⟨Z, hz, hit⟩ := make_marks σ R C B D (fun _ => Iff.rfl) (fun _ => Iff.rfl)
    cov E M (fun _ => in_elems) (fun _ => in_elems) m count
  obtain ⟨S,U,cover,forward,unique,back,dis⟩ := good_sets σ h2 B D r c cov dom inv stat edge Z hit
  refine ⟨S,U,Z,r,?_,cover,forward,unique,back,dis⟩
  have acc := account R C Mat r c hr hc rc hstat
  change R.card + C.card + (elems (fun p => B p ∧ ¬ D p)).card = _ at acc
  omega
end Str

theorem floor_general (n s : ℕ) (σ : Equiv.Perm (Fin n))
    (h2 : ∀ x, σ (σ x) ≠ x) (h4 : ∀ x, σ (σ (σ (σ x))) ≠ x)
    (h : RepSizeAtMost (fun u v : Fin n => decide (σ u = v ∨ σ v = u)) s) :
    ∃ (S U Z : Finset (Fin n)) (ψ : Fin n → Fin n),
      5 * n + Z.card ≤ 2 * s + 2 ∧
      (∀ x, x ∈ S ∨ x ∈ U ∨ ∃ z ∈ Z, ∃ i : ℕ, (σ ^ (2 * i)) z = x) ∧
      (∀ x ∈ S, σ (σ x) ∈ S ∧ σ (ψ x) ∈ U ∧
        (ψ (σ (σ x)) = σ (σ (ψ x)) ∨ ψ (σ (σ x)) = σ.symm (σ.symm (ψ x)))) ∧
      (∀ x ∈ S, ∀ y ∈ S, ψ x = ψ y → x = y) ∧
      (∀ y ∈ U, σ (σ y) ∈ U ∧ ∃ x ∈ S, σ (ψ x) = y) ∧
      (∀ x ∈ S, x ∉ U) := by
  obtain ⟨R, C, Mat, qr, qc, m, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := floor_data n s σ h2 h4 h
  exact Str.floor_struct σ h2 h4 R C Mat qr qc m s a1 a2 a3 a4 a5 a6 a7 a8 a9 a10

namespace Odd
open Classical


private theorem returns_iff {α : Type*} (p : Equiv.Perm α) (x : α) (i : ℕ) :
    (p ^ i) x = x ↔ Function.minimalPeriod p x ∣ i := by
  rw [Equiv.Perm.coe_pow]
  exact Function.isPeriodicPt_iff_minimalPeriod_dvd

private theorem exact_period_iff {α : Type*} [Finite α] (p : Equiv.Perm α)
    (x : α) {l : ℕ} (hl : 0 < l) :
    ((p ^ l) x = x ∧ ∀ i : ℕ, 0 < i → i < l → (p ^ i) x ≠ x) ↔
      Function.minimalPeriod p x = l := by
  have hp := Function.minimalPeriod_pos_of_mem_periodicPts (p.injective.mem_periodicPts x)
  have ret := (returns_iff p x _).mpr (dvd_refl (Function.minimalPeriod p x))
  constructor
  · rintro ⟨fix, least⟩
    have hle := Nat.le_of_dvd hl ((returns_iff p x l).mp fix)
    by_contra ne
    exact least _ hp (by omega) ret
  · rintro rfl
    refine ⟨ret, fun i hi hlt fix => ?_⟩
    have := Nat.le_of_dvd hi ((returns_iff p x i).mp fix)
    omega

private theorem period_pow_apply {α : Type*} [Finite α] (p : Equiv.Perm α)
    (x : α) (i : ℕ) : Function.minimalPeriod p ((p ^ i) x) = Function.minimalPeriod p x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, Function.minimalPeriod_apply
      (p.injective.mem_periodicPts _), ih]

private theorem square_period {α : Type*} (p : Equiv.Perm α) (x : α) :
    Function.minimalPeriod (p ^ 2 : Equiv.Perm α) x =
      Function.minimalPeriod p x / (Function.minimalPeriod p x).gcd 2 := by
  rw [Equiv.Perm.coe_pow]
  exact Function.minimalPeriod_iterate_eq_div_gcd (by decide)


private theorem walk_forward {α : Type*} (p : Equiv.Perm α) (y : ℕ → α)
    (step : ∀ i, y (i+1) = p (y i) ∨ y (i+1) = p.symm (y i))
    (distinct : ∀ i, y (i+2) ≠ y i) (first : y 1 = p (y 0)) :
    ∀ i, y i = (p ^ i) (y 0) := by
  have forward (i : ℕ) : y (i+1) = p (y i) := by
    induction i with
    | zero => exact first
    | succ i ih =>
      rcases step (i+1) with h | h
      · exact h
      · exact False.elim (distinct i (by rw [h, ih, p.symm_apply_apply]))
  intro i
  induction i with
  | zero => rfl
  | succ i ih => rw [forward, ih, pow_succ', Equiv.Perm.mul_apply]

private theorem walk_returns {α : Type*} (p : Equiv.Perm α) (y : ℕ → α)
    (step : ∀ i, y (i+1) = p (y i) ∨ y (i+1) = p.symm (y i))
    (distinct : ∀ i, y (i+2) ≠ y i) (i : ℕ) :
    y i = y 0 ↔ (p ^ i) (y 0) = y 0 := by
  rcases step 0 with h | h
  · rw [walk_forward p y step distinct h i]
  · have rev := walk_forward p.symm y (fun j => (step j).symm) distinct h i
    rw [rev]
    change (p⁻¹ ^ i) (y 0) = y 0 ↔ _
    rw [inv_pow]
    exact (p ^ i).symm_apply_eq.trans eq_comm

private theorem transport_period {α : Type*} (p : Equiv.Perm α)
    (S : Finset α) (ψ : α → α) (no_back : ∀ x, p (p x) ≠ x)
    (closed : ∀ x ∈ S, p x ∈ S)
    (step : ∀ x ∈ S, ψ (p x) = p (ψ x) ∨ ψ (p x) = p.symm (ψ x))
    (inj : ∀ x ∈ S, ∀ y ∈ S, ψ x = ψ y → x = y) (x : α) (hx : x ∈ S) :
    Function.minimalPeriod p (ψ x) = Function.minimalPeriod p x := by
  let a (i : ℕ) := (p ^ i) x
  have next (i : ℕ) : a (i+1) = p (a i) := by
    simp only [a, pow_succ', Equiv.Perm.mul_apply]
  have mem (i : ℕ) : a i ∈ S := by
    induction i with
    | zero => exact hx
    | succ i ih => rw [next]; exact closed _ ih
  have same (i : ℕ) : Function.minimalPeriod p (ψ x) ∣ i ↔ Function.minimalPeriod p x ∣ i := by
    rw [← returns_iff, ← returns_iff]
    have walk := walk_returns p (fun j => ψ (a j))
      (fun j => by rw [next]; exact step _ (mem j))
      (fun j e => no_back (a j) (by
        have he := inj _ (mem (j+2)) _ (mem j) e
        rwa [next, next] at he)) i
    exact walk.symm.trans ⟨fun e => inj _ (mem i) _ hx e, congrArg ψ⟩
  exact Nat.dvd_antisymm ((same _).mpr (dvd_refl _)) ((same _).mp (dvd_refl _))


private theorem even_card_of_pairing {α : Type*} [LinearOrder α] (A : Finset α)
    (f : α → α) (closed : ∀ x ∈ A, f x ∈ A) (twice : ∀ x ∈ A, f (f x) = x)
    (free : ∀ x ∈ A, f x ≠ x) : A.card % 2 = 0 := by
  classical
  let L := A.filter (fun x => x < f x)
  let R := A.filter (fun x => ¬ x < f x)
  have eq : L.card = R.card := by
    apply Finset.card_bij (fun x _ => f x)
    · intro x hx
      obtain ⟨hx,hlt⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨closed x hx, by rw [twice x hx]; exact not_lt_of_gt hlt⟩
    · intro x hx y hy e
      have h := congrArg f e
      rwa [twice x (Finset.mem_filter.mp hx).1, twice y (Finset.mem_filter.mp hy).1] at h
    · intro x hx
      obtain ⟨hx,hlt⟩ := Finset.mem_filter.mp hx
      refine ⟨f x, Finset.mem_filter.mpr ⟨closed x hx, ?_⟩, twice x hx⟩
      rw [twice x hx]
      exact lt_of_le_of_ne (le_of_not_gt hlt) (free x hx)
  have split : L.card + R.card = A.card := Finset.card_filter_add_card_filter_not _
  omega

private theorem square_fiber_iff {α : Type*} (p : Equiv.Perm α) (x : α)
    {l : ℕ} (odd : l % 2 = 1) :
    Function.minimalPeriod (p ^ 2 : Equiv.Perm α) x = l ↔
      Function.minimalPeriod p x = l ∨ Function.minimalPeriod p x = 2*l := by
  rw [square_period]
  generalize Function.minimalPeriod p x = d
  rw [Nat.gcd_comm, Nat.gcd_rec]
  rcases Nat.mod_two_eq_zero_or_one d with h | h
  · simp only [h, Nat.gcd_zero_left]
    omega
  · simp only [h, Nat.gcd_one_left, Nat.div_one]
    omega

private theorem double_period_even {n : ℕ} (p : Equiv.Perm (Fin n)) {l : ℕ} (hl : 0 < l) :
    (Finset.univ.filter (fun x : Fin n => Function.minimalPeriod p x = 2*l)).card % 2 = 0 := by
  classical
  apply even_card_of_pairing _ (p ^ l : Equiv.Perm (Fin n))
  · intro x hx
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, period_pow_apply] using hx
  · intro x hx
    have per := (Finset.mem_filter.mp hx).2
    have ret := (returns_iff p x (l+l)).mpr (by rw [per, two_mul])
    simpa only [pow_add, Equiv.Perm.mul_apply] using ret
  · intro x hx fix
    have h := Nat.le_of_dvd hl ((returns_iff p x l).mp fix)
    have per := (Finset.mem_filter.mp hx).2
    omega

private theorem odd_square_fiber {n : ℕ} (p : Equiv.Perm (Fin n)) {l : ℕ}
    (odd : l % 2 = 1)
    (count : (Finset.univ.filter (fun x : Fin n => (p ^ l) x = x ∧
      ∀ i : ℕ, 0 < i → i < l → (p ^ i) x ≠ x)).card % 2 = 1) :
    (Finset.univ.filter (fun x : Fin n =>
      Function.minimalPeriod (p ^ 2 : Equiv.Perm (Fin n)) x = l)).card % 2 = 1 := by
  classical
  have hl : 0 < l := by omega
  simp only [exact_period_iff p _ hl] at count
  simp only [square_fiber_iff p _ odd, Finset.filter_or]
  rw [Finset.card_union_of_disjoint]
  · have even := double_period_even p hl
    omega
  · apply Finset.disjoint_left.mpr
    intro x ha hb
    have ea := (Finset.mem_filter.mp ha).2
    have eb := (Finset.mem_filter.mp hb).2
    omega


private theorem odd_fiber_witness {α : Type*} [Fintype α]
    (S U Z : Finset α) (f : α → α) (period : α → ℕ)
    (cover : ∀ x, x ∈ S ∨ x ∈ U ∨ ∃ z ∈ Z, period z = period x)
    (maps : ∀ x ∈ S, f x ∈ U ∧ period (f x) = period x)
    (inj : ∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y)
    (onto : ∀ y ∈ U, ∃ x ∈ S, f x = y)
    (disj : ∀ x ∈ S, x ∉ U) {l : ℕ}
    (odd : (Finset.univ.filter (fun x => period x = l)).card % 2 = 1) :
    l ∈ Z.image period := by
  classical
  by_contra missing
  let B := Finset.univ.filter (fun x => period x = l)
  have mem (x : α) : x ∈ B ↔ period x = l := by simp [B]
  have split : B = (S ∩ B) ∪ (U ∩ B) := by
    ext x
    constructor
    · intro hx
      rcases cover x with hs | hu | ⟨z,hz,e⟩
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hs,hx⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hu,hx⟩)
      · exact False.elim (missing (Finset.mem_image.mpr ⟨z,hz,e.trans ((mem x).mp hx)⟩))
    · intro h
      rcases Finset.mem_union.mp h with h | h <;> exact (Finset.mem_inter.mp h).2
  have eq : (S ∩ B).card = (U ∩ B).card := by
    apply Finset.card_bij (fun x _ => f x)
    · intro x hx
      obtain ⟨hs,hb⟩ := Finset.mem_inter.mp hx
      obtain ⟨hu,e⟩ := maps x hs
      exact Finset.mem_inter.mpr ⟨hu,(mem _).mpr (e.trans ((mem x).mp hb))⟩
    · intro x hx y hy e
      exact inj x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1 e
    · intro y hy
      obtain ⟨hu,hb⟩ := Finset.mem_inter.mp hy
      obtain ⟨x,hs,rfl⟩ := onto y hu
      exact ⟨x,Finset.mem_inter.mpr ⟨hs,(mem x).mpr
        ((maps x hs).2.symm.trans ((mem _).mp hb))⟩,rfl⟩
  have d : Disjoint (S ∩ B) (U ∩ B) := Finset.disjoint_left.mpr
    (fun _ hx hy => disj _ (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hy).1)
  have card := congrArg Finset.card split
  rw [Finset.card_union_of_disjoint d, eq] at card
  change B.card % 2 = 1 at odd
  omega


theorem odd_count {n s : ℕ} (σ : Equiv.Perm (Fin n))
    (h2 : ∀ x, σ (σ x) ≠ x) (h4 : ∀ x, σ (σ (σ (σ x))) ≠ x)
    (S U Z : Finset (Fin n)) (ψ : Fin n → Fin n)
    (hsz : 5 * n + Z.card ≤ 2 * s + 2)
    (hall : ∀ x, x ∈ S ∨ x ∈ U ∨ ∃ z ∈ Z, ∃ i : ℕ, (σ ^ (2 * i)) z = x)
    (hS : ∀ x ∈ S, σ (σ x) ∈ S ∧ σ (ψ x) ∈ U ∧
        (ψ (σ (σ x)) = σ (σ (ψ x)) ∨ ψ (σ (σ x)) = σ.symm (σ.symm (ψ x))))
    (hinj : ∀ x ∈ S, ∀ y ∈ S, ψ x = ψ y → x = y)
    (hU : ∀ y ∈ U, σ (σ y) ∈ U ∧ ∃ x ∈ S, σ (ψ x) = y)
    (hdis : ∀ x ∈ S, x ∉ U) :
    5 * n + ((Finset.range (n + 1)).filter (fun l : ℕ => l % 2 = 1 ∧
      (Finset.univ.filter (fun x : Fin n => (σ ^ l) x = x ∧ ∀ i : ℕ, 0 < i → i < l → (σ ^ i) x ≠ x)).card % 2 = 1)).card
      ≤ 2 * s + 2 := by
  classical
  have _ := h2
  let τ : Equiv.Perm (Fin n) := σ ^ 2
  let period := Function.minimalPeriod τ
  have cover (x : Fin n) : x ∈ S ∨ x ∈ U ∨ ∃ z ∈ Z, period z = period x := by
    rcases hall x with hs | hu | ⟨z,hz,i,rfl⟩
    · exact Or.inl hs
    · exact Or.inr (Or.inl hu)
    · rw [pow_mul]
      exact Or.inr (Or.inr ⟨z,hz,(period_pow_apply τ z i).symm⟩)
  have maps (x : Fin n) (hx : x ∈ S) : σ (ψ x) ∈ U ∧ period (σ (ψ x)) = period x := by
    refine ⟨(hS x hx).2.1, ?_⟩
    have move : period (σ (ψ x)) = period (ψ x) := by
      simp only [period, τ, square_period, Function.minimalPeriod_apply
        (σ.injective.mem_periodicPts (ψ x))]
    exact move.trans (transport_period τ S ψ h4 (fun a ha => (hS a ha).1)
      (fun a ha => (hS a ha).2.2) hinj x hx)
  apply le_trans (Nat.add_le_add_left _ (5*n)) hsz
  apply le_trans (Finset.card_le_card (t := Z.image period) ?_) Finset.card_image_le
  intro l hl
  obtain ⟨_,hl,odd⟩ := Finset.mem_filter.mp hl
  exact odd_fiber_witness S U Z (fun x => σ (ψ x)) period cover maps
    (fun x hx y hy e => hinj x hx y hy (σ.injective e)) (fun y hy => (hU y hy).2)
    hdis (odd_square_fiber σ hl odd)

end Odd

open Classical in
theorem floor_odd (n s : ℕ) (σ : Equiv.Perm (Fin n))
    (h2 : ∀ x, σ (σ x) ≠ x) (h4 : ∀ x, σ (σ (σ (σ x))) ≠ x)
    (h : RepSizeAtMost (fun u v : Fin n => decide (σ u = v ∨ σ v = u)) s) :
    5 * n + ((Finset.range (n + 1)).filter (fun l : ℕ => l % 2 = 1 ∧
      (Finset.univ.filter (fun x : Fin n => (σ ^ l) x = x ∧ ∀ i : ℕ, 0 < i → i < l → (σ ^ i) x ≠ x)).card % 2 = 1)).card
      ≤ 2 * s + 2 := by
  obtain ⟨S, U, Z, ψ, a1, a2, a3, a4, a5, a6⟩ := floor_general n s σ h2 h4 h
  exact Odd.odd_count σ h2 h4 S U Z ψ a1 a2 a3 a4 a5 a6

def twoPerm {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : Equiv.Perm (Fin (a + b)) :=
  finSumFinEquiv.permCongr ((Paired.posPerm ha).sumCongr (Paired.posPerm hb))

theorem two_left {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (i : Fin a) :
    twoPerm ha hb (i.castAdd b) = (Paired.nextPos ha i).castAdd b := by
  change finSumFinEquiv (((Paired.posPerm ha).sumCongr (Paired.posPerm hb))
    (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem two_right {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (i : Fin b) :
    twoPerm ha hb (i.natAdd a) = (Paired.nextPos hb i).natAdd a := by
  change finSumFinEquiv (((Paired.posPerm ha).sumCongr (Paired.posPerm hb))
    (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

def twoTable (a b : ℕ) (u v : Fin (a + b)) : Bool :=
  decide ((u.val < a ∧ v.val < a ∧ (v.val = (u.val + 1) % a ∨ u.val = (v.val + 1) % a)) ∨
    (a ≤ u.val ∧ a ≤ v.val ∧
      (v.val - a = (u.val - a + 1) % b ∨ u.val - a = (v.val - a + 1) % b)))

theorem two_edge {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (u v : Fin (a + b)) :
    decide (twoPerm ha hb u = v ∨ twoPerm ha hb v = u) = twoTable a b u v := by
  induction u using Fin.addCases <;> induction v using Fin.addCases <;>
    simp only [two_left, two_right, twoTable, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd,
      decide_eq_decide, Paired.next_mod, Nat.add_sub_cancel_left] <;>
    rename_i i j <;> first | omega | (have h := Nat.mod_lt (i.val+1) ha; omega) | (have h := Nat.mod_lt (j.val+1) ha; omega)

theorem pos_periods {m : ℕ} (hm : 3 ≤ m) (hne : m ≠ 4) (j : Fin m) :
    let f := Paired.nextPos (show 0 < m by omega)
    f j ≠ j ∧ f (f j) ≠ j ∧ f (f (f (f j))) ≠ j := by
  dsimp only
  let f := Paired.nextPos (show 0 < m by omega)
  have step (x : Fin m) : (f x).val = x.val + 1 ∨
      (f x).val = 0 ∧ x.val + 1 = m := Paired.next_cases _ x
  change f j ≠ j ∧ f (f j) ≠ j ∧ f (f (f (f j))) ≠ j
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> have he := congrArg Fin.val h
  · rcases step j with u | u <;> omega
  · rcases step j with u | u <;> rcases step (f j) with v | v <;> omega
  · rcases step j with u | u <;> rcases step (f j) with v | v <;>
      rcases step (f (f j)) with w | w <;> rcases step (f (f (f j))) with z | z <;> omega

theorem two_periods {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (ha4 : a ≠ 4) (hb4 : b ≠ 4)
    (x : Fin (a + b)) :
    let σ := twoPerm (show 0 < a by omega) (show 0 < b by omega)
    σ x ≠ x ∧ σ (σ x) ≠ x ∧ σ (σ (σ (σ x))) ≠ x := by
  dsimp only
  induction x using Fin.addCases with
  | left i => simpa only [two_left, ne_eq, Fin.ext_iff, Fin.val_castAdd] using pos_periods ha ha4 i
  | right i => simpa only [two_right, ne_eq, Fin.ext_iff, Fin.val_natAdd, Nat.add_right_inj] using pos_periods hb hb4 i

def joinSet {a b : ℕ} (A : Finset (Fin a)) (B : Finset (Fin b)) : Finset (Fin (a + b)) :=
  (A.disjSum B).map finSumFinEquiv.toEmbedding

theorem join_left {a b : ℕ} (A : Finset (Fin a)) (B : Finset (Fin b)) (i : Fin a) :
    i.castAdd b ∈ joinSet A B ↔ i ∈ A := by
  change finSumFinEquiv.toEmbedding (Sum.inl i) ∈ (A.disjSum B).map _ ↔ _
  simp

theorem join_right {a b : ℕ} (A : Finset (Fin a)) (B : Finset (Fin b)) (i : Fin b) :
    i.natAdd a ∈ joinSet A B ↔ i ∈ B := by
  change finSumFinEquiv.toEmbedding (Sum.inr i) ∈ (A.disjSum B).map _ ↔ _
  simp

theorem split_card {a b : ℕ} (T : Finset (Fin (a + b))) :
    T.card = (Finset.univ.filter (fun i : Fin a => i.castAdd b ∈ T)).card +
      (Finset.univ.filter (fun i : Fin b => i.natAdd a ∈ T)).card := by
  let A := Finset.univ.filter (fun i : Fin a => i.castAdd b ∈ T)
  let B := Finset.univ.filter (fun i : Fin b => i.natAdd a ∈ T)
  have h : T = joinSet A B := by
    ext x
    induction x using Fin.addCases <;> simp [A, B, join_left, join_right]
  change T.card = A.card + B.card
  exact (congrArg Finset.card h).trans (by simp [joinSet])

theorem odd_constant {m : ℕ} (hm : 0 < m) (ho : m % 2 = 1) (P : Fin m → Prop)
    (h : ∀ i, P (Paired.nextPos hm (Paired.nextPos hm i)) ↔ P i) :
    ∀ i, P i ↔ P ⟨0,hm⟩ := by
  let atPos (t : ℕ) : Fin m := ⟨t % m, Nat.mod_lt _ hm⟩
  have step (t : ℕ) : Paired.nextPos hm (atPos t) = atPos (t + 1) := by
    apply Fin.ext
    rw [Paired.next_mod]
    exact Nat.mod_add_mod _ _ _
  have evenPos (k : ℕ) : P (atPos (2 * k)) ↔ P ⟨0,hm⟩ := by
    induction k with
    | zero => simp [atPos]
    | succ k ih =>
      rw [show 2 * (k + 1) = (2*k + 1) + 1 by omega, ← step, ← step, h]
      exact ih
  intro i
  by_cases hi : i.val % 2 = 0
  · have he := evenPos (i.val / 2)
    rwa [show 2 * (i.val / 2) = i.val by omega,
      show atPos i.val = i from Fin.ext (Nat.mod_eq_of_lt i.isLt)] at he
  · have he := evenPos ((i.val + m) / 2)
    rwa [show 2 * ((i.val + m) / 2) = i.val + m by omega,
      show atPos (i.val + m) = i from Fin.ext (by simp [atPos, Nat.mod_eq_of_lt])] at he

theorem constant_card {m : ℕ} (hm : 0 < m) (P : Fin m → Prop) [DecidablePred P]
    (h : ∀ i, P i ↔ P ⟨0,hm⟩) :
    (Finset.univ.filter P).card = 0 ∨ (Finset.univ.filter P).card = m := by
  by_cases hp : P ⟨0,hm⟩
  · exact Or.inr (by simp [fun i => (h i).mpr hp])
  · exact Or.inl (by simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro i _ hi; exact hp ((h i).mp hi))

theorem odd_balance_eq {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (oa : a % 2 = 1) (ob : b % 2 = 1) (R : Finset (Fin (a+b)))
    (h : ∀ x, twoPerm ha hb (twoPerm ha hb x) ∈ R ↔ x ∈ R)
    (hc : 2 * R.card = a+b) : a = b := by
  have hA := constant_card ha (fun i => i.castAdd b ∈ R)
    (odd_constant ha oa _ (fun i => by simpa only [two_left] using h (i.castAdd b)))
  have hB := constant_card hb (fun i => i.natAdd a ∈ R)
    (odd_constant hb ob _ (fun i => by simpa only [two_right] using h (i.natAdd a)))
  have hs := split_card R
  omega


theorem pos_cover_lower {m : ℕ} (hm : 0 < m) (A : Finset (Fin m))
    (h : ∀ i, i ∈ A ∨ Paired.nextPos hm i ∈ A) : (m + 1) / 2 ≤ A.card := by
  let σ := Paired.posPerm hm
  let B := A.map σ.symm.toEmbedding
  have hu : A ∪ B = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    apply Finset.mem_union.mpr
    exact (h i).imp_right (fun hi => Finset.mem_map.mpr ⟨σ i, hi, σ.symm_apply_apply i⟩)
  have hc := Finset.card_union_le A B
  rw [hu, Finset.card_fin] at hc
  have he : B.card = A.card := Finset.card_map _
  omega

theorem pos_cover_upper {m : ℕ} (hm : 0 < m) :
    ∃ A : Finset (Fin m), (∀ i, i ∈ A ∨ Paired.nextPos hm i ∈ A) ∧
      A.card ≤ (m + 1) / 2 := by
  let pack (i : Fin ((m+1)/2)) : Fin m := ⟨2*i.val, by have := i.isLt; omega⟩
  let A := Finset.univ.image pack
  have mem (i : Fin m) (hi : i.val % 2 = 0) : i ∈ A :=
    Finset.mem_image.mpr ⟨⟨i.val / 2, by have := i.isLt; omega⟩, Finset.mem_univ _,
      Fin.ext (by change 2 * (i.val / 2) = i.val; omega)⟩
  refine ⟨A, fun i => ?_, Finset.card_image_le.trans (by simp)⟩
  by_cases hi : i.val % 2 = 0
  · exact Or.inl (mem i hi)
  · apply Or.inr
    apply mem
    rcases Paired.next_cases hm i with h | ⟨h,_⟩ <;> omega

theorem two_cover_lower {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (T : Finset (Fin (a + b)))
    (h : ∀ x, x ∈ T ∨ twoPerm ha hb x ∈ T) : (a+1)/2 + (b+1)/2 ≤ T.card := by
  rw [split_card T]
  apply Nat.add_le_add
  · apply pos_cover_lower ha
    intro i
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, two_left] using h (i.castAdd b)
  · apply pos_cover_lower hb
    intro i
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, two_right] using h (i.natAdd a)

theorem two_cover_upper {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∃ T : Finset (Fin (a + b)), (∀ x, x ∈ T ∨ twoPerm ha hb x ∈ T) ∧
      T.card ≤ (a+1)/2 + (b+1)/2 := by
  obtain ⟨A,hA,cA⟩ := pos_cover_upper ha
  obtain ⟨B,hB,cB⟩ := pos_cover_upper hb
  refine ⟨joinSet A B, ?_, ?_⟩
  · intro x
    induction x using Fin.addCases with
    | left i => simpa only [two_left, join_left] using hA i
    | right i => simpa only [two_right, join_right] using hB i
  · simpa [joinSet] using Nat.add_le_add cA cB

theorem rep_cast {n m : ℕ} (h : n = m) (A : Fin m → Fin m → Bool) (s : ℕ)
    (hr : RepSizeAtMost A s) :
    RepSizeAtMost (fun u v : Fin n => A (Fin.cast h u) (Fin.cast h v)) s := by
  subst m
  exact hr

theorem equal_table_cast {a : ℕ} (ha : 0 < a) (e : a+a = a*2) (u v : Fin (a+a)) :
    Paired.table a 2 (Fin.cast e u) (Fin.cast e v) = twoTable a a u v := by
  induction u using Fin.addCases <;> induction v using Fin.addCases <;>
    simp [Paired.table, twoTable, Nat.div_eq_of_lt, Nat.mod_eq_of_lt,
      ha, Nat.not_le_of_lt]

theorem two_gap_arith (a b : ℕ) (ha : 3 ≤ a) (hb : 3 ≤ b) :
    let K := 5*(a+b) + (if a%2 = 1 ∧ b%2 = 1 ∧ a ≠ b then 2 else 0)
    let s := (K+1)/2 - 1
    K ≤ 2*s+2 ∧ ∀ c, a+b+(a+1)/2+(b+1)/2 ≤ c+1 →
      s + (if a%2 = 1 ∧ a = b then 1 else 0) ≤ c+(a+b) := by
  dsimp only
  split_ifs <;> constructor <;> intros <;> omega


theorem two_table_exact (a b s : ℕ) (ha : 3 ≤ a) (hb : 3 ≤ b) (ha4 : a ≠ 4) (hb4 : b ≠ 4) :
    RepSizeAtMost (twoTable a b) s ↔
    5 * (a+b) + (if a%2 = 1 ∧ b%2 = 1 ∧ a ≠ b then 2 else 0) ≤ 2*s+2 := by
  have pa : 0 < a := by omega
  have pb : 0 < b := by omega
  let σ := twoPerm pa pb
  have hp := two_periods ha hb ha4 hb4
  have edge (u v : Fin (a+b)) : decide (σ u = v ∨ σ v = u) = twoTable a b u v :=
    two_edge pa pb u v
  constructor
  · intro hr
    have hrep : RepSizeAtMost (fun u v => decide (σ u = v ∨ σ v = u)) s := by
      simpa only [edge] using hr
    have hf := perm_floor _ s σ (fun x => (hp x).2.1) (fun x => (hp x).2.2) hrep
    split_ifs with he
    · obtain ⟨oa,ob,hab⟩ := he
      by_contra! hl
      obtain ⟨R,hR,cR⟩ := floor_balance _ s σ (fun x => (hp x).2.1) (fun x => (hp x).2.2)
        hrep (by omega)
      exact hab (odd_balance_eq pa pb oa ob R hR cR)
    · omega
  · intro hs
    by_cases hab : a = b
    · subst b
      have e : a+a = a*2 := by omega
      have ht := (Paired.table_exact a 2 s ha ha4).mpr (by simp at hs; omega)
      have hr := rep_cast e (Paired.table a 2) s ht
      simpa only [equal_table_cast pa] using hr
    · obtain ⟨T,hT,cT⟩ := two_cover_upper pa pb
      have hc := perm_weight_two_upper _ σ T (fun x => (hp x).1) hT
      have ht := Cov.cover (a+b) (a+b+T.card-1)
        (fun u v => decide (σ u = v ∨ σ v = u)) (Equiv.refl _)
        (fun u v => decide_eq_decide.2 ⟨Or.symm, Or.symm⟩)
        (fun u => by simp [(hp u).1, σ]) hc
      change RepSizeAtMost (fun u v => decide (σ u = v ∨ σ v = u)) _ at ht
      simp only [edge] at ht
      apply Cyc.repMono _ ht
      split_ifs at hs <;> omega

theorem two_test_exact (a b c : ℕ) (ha : 3 ≤ a) (hb : 3 ≤ b) (ha4 : a ≠ 4) (hb4 : b ≠ 4) :
    (∃ C : Circuit, Monotone2 C ∧ C.size ≤ c ∧
      (∀ x : Fin (a+b), C.eval (List.ofFn fun i : Fin (a+b) => decide (i = x)) = false) ∧
      (∀ x y : Fin (a+b), x ≠ y → C.eval (List.ofFn fun i : Fin (a+b) => decide (i = x ∨ i = y)) =
        twoTable a b x y)) ↔ (a+b)+(a+1)/2+(b+1)/2 ≤ c+1 := by
  have pa : 0 < a := by omega
  have pb : 0 < b := by omega
  have hp := two_periods ha hb ha4 hb4
  have ht := Tst.perm_cover_test _ (twoPerm pa pb) (fun x => (hp x).1)
    (fun x => (hp x).2.1) (fun x => (hp x).2.2) c
  simp only [two_edge] at ht
  rw [ht]
  constructor
  · rintro ⟨T,hT,cs⟩
    have hc := two_cover_lower pa pb T hT
    omega
  · intro hc
    obtain ⟨T,hT,cs⟩ := two_cover_upper pa pb
    exact ⟨T,hT,by omega⟩

theorem two_cycles :
    ∀ a b : ℕ, 3 ≤ a → 3 ≤ b → a ≠ 4 → b ≠ 4 →
      (∀ s : ℕ, PEqualNP.Represents.RepSizeAtMost (fun u v : Fin (a + b) =>
          decide ((u.val < a ∧ v.val < a ∧ (v.val = (u.val + 1) % a ∨ u.val = (v.val + 1) % a)) ∨
            (a ≤ u.val ∧ a ≤ v.val ∧
              (v.val - a = (u.val - a + 1) % b ∨ u.val - a = (v.val - a + 1) % b)))) s ↔
        5 * (a + b) + (if a % 2 = 1 ∧ b % 2 = 1 ∧ a ≠ b then 2 else 0) ≤ 2 * s + 2) ∧
      (∀ c : ℕ, (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧
        C.size ≤ c ∧
        (∀ x : Fin (a + b), C.eval (List.ofFn fun i : Fin (a + b) => decide (i = x)) = false) ∧
        (∀ x y : Fin (a + b), x ≠ y → C.eval (List.ofFn fun i : Fin (a + b) => decide (i = x ∨ i = y)) =
          decide ((x.val < a ∧ y.val < a ∧ (y.val = (x.val + 1) % a ∨ x.val = (y.val + 1) % a)) ∨
            (a ≤ x.val ∧ a ≤ y.val ∧
              (y.val - a = (x.val - a + 1) % b ∨ x.val - a = (y.val - a + 1) % b))))) ↔
        (a + b) + (a + 1) / 2 + (b + 1) / 2 ≤ c + 1) ∧
      (∃ s : ℕ, PEqualNP.Represents.RepSizeAtMost (fun u v : Fin (a + b) =>
          decide ((u.val < a ∧ v.val < a ∧ (v.val = (u.val + 1) % a ∨ u.val = (v.val + 1) % a)) ∨
            (a ≤ u.val ∧ a ≤ v.val ∧
              (v.val - a = (u.val - a + 1) % b ∨ u.val - a = (v.val - a + 1) % b)))) s ∧
        ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C →
          (∀ x : Fin (a + b), C.eval (List.ofFn fun i : Fin (a + b) => decide (i = x)) = false) →
          (∀ x y : Fin (a + b), x ≠ y → C.eval (List.ofFn fun i : Fin (a + b) => decide (i = x ∨ i = y)) =
            decide ((x.val < a ∧ y.val < a ∧ (y.val = (x.val + 1) % a ∨ x.val = (y.val + 1) % a)) ∨
              (a ≤ x.val ∧ a ≤ y.val ∧
                (y.val - a = (x.val - a + 1) % b ∨ x.val - a = (y.val - a + 1) % b)))) →
          s + (if a % 2 = 1 ∧ a = b then 1 else 0) ≤ C.size + (a + b)) := by
  intro a b ha hb ha4 hb4
  have ht := fun s => two_table_exact a b s ha hb ha4 hb4
  have hw := fun c => two_test_exact a b c ha hb ha4 hb4
  refine ⟨ht,hw,?_⟩
  let K := 5*(a+b) + (if a%2 = 1 ∧ b%2 = 1 ∧ a ≠ b then 2 else 0)
  let s := (K+1)/2 - 1
  have h := two_gap_arith a b ha hb
  refine ⟨s,(ht s).mpr h.1,?_⟩
  intro C hM hsg hp
  exact h.2 C.size ((hw C.size).mp ⟨C,hM,le_rfl,hsg,hp⟩)

open Classical in
theorem core :
    ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)), (∀ x, σ (σ x) ≠ x) → (∀ x, σ (σ (σ (σ x))) ≠ x) →
      ∀ s : ℕ, PEqualNP.Represents.RepSizeAtMost (fun u v : Fin n => decide (σ u = v ∨ σ v = u)) s →
        5 * n + ((Finset.range (n + 1)).filter (fun l : ℕ => l % 2 = 1 ∧
      (Finset.univ.filter (fun x : Fin n => (σ ^ l) x = x ∧ ∀ i : ℕ, 0 < i → i < l → (σ ^ i) x ≠ x)).card % 2 = 1)).card
          ≤ 2 * s + 2 :=
  fun n σ h2 h4 s h => PEqualNP.Outside.L_meta_147753.floor_odd n s σ h2 h4 h

theorem period_eq_card_cycleOf {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) (x : α)
    (hx : x ∈ σ.support) :
    Function.minimalPeriod σ x = ((σ.cycleOf x).support).card := by
  have hc := Equiv.Perm.isCycleOn_support_cycleOf σ x
  have hmem : x ∈ (σ.cycleOf x).support :=
    Equiv.Perm.mem_support_cycleOf_iff.mpr ⟨Equiv.Perm.SameCycle.refl σ x, hx⟩
  apply Nat.dvd_antisymm
  · have := (hc.pow_apply_eq hmem (n := ((σ.cycleOf x).support).card)).mpr (dvd_refl _)
    rw [Equiv.Perm.coe_pow] at this
    exact Function.isPeriodicPt_iff_minimalPeriod_dvd.mp this
  · refine (hc.pow_apply_eq hmem).mp ?_
    rw [Equiv.Perm.coe_pow]
    exact Function.isPeriodicPt_minimalPeriod σ x

theorem period_card {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) (l : ℕ)
    (hl : 2 ≤ l) :
    (Finset.univ.filter (fun x : α => Function.minimalPeriod σ x = l)).card =
      l * σ.cycleType.count l := by
  have hcount : σ.cycleType.count l =
      (σ.cycleFactorsFinset.filter (fun c => l = c.support.card)).card := by
    rw [Equiv.Perm.cycleType_def, Multiset.count_map]
    rfl
  have hset : Finset.univ.filter (fun x : α => Function.minimalPeriod σ x = l) =
      (σ.cycleFactorsFinset.filter (fun c => l = c.support.card)).biUnion
        (fun c => c.support) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · intro hp
      have hx : x ∈ σ.support := by
        rw [Equiv.Perm.mem_support]
        intro hfix
        have := Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hfix
        omega
      refine ⟨σ.cycleOf x, ⟨Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hx, ?_⟩,
        Equiv.Perm.mem_support_cycleOf_iff.mpr ⟨Equiv.Perm.SameCycle.refl σ x, hx⟩⟩
      rw [← period_eq_card_cycleOf σ x hx, hp]
    · rintro ⟨c, ⟨hc, hcard⟩, hxc⟩
      have e : c = σ.cycleOf x := Equiv.Perm.cycle_is_cycleOf hxc hc
      rw [period_eq_card_cycleOf σ x (Equiv.Perm.mem_cycleFactorsFinset_support_le hc hxc), ← e, hcard]
  rw [hset, hcount, Finset.card_biUnion]
  · rw [Finset.sum_congr rfl (g := fun _ => l)
      (fun c hc => ((Finset.mem_filter.mp hc).2).symm)]
    rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  · intro c hc d hd hne
    exact (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ
      (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hd).1 hne).disjoint_support

open Classical in
theorem bridge {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset ℕ)
    (hS : ∀ l ∈ S, l ∈ σ.cycleType ∧ l % 2 = 1 ∧ σ.cycleType.count l % 2 = 1) :
    S.card ≤ ((Finset.range (n + 1)).filter (fun l : ℕ => l % 2 = 1 ∧
      (Finset.univ.filter (fun x : Fin n => (σ ^ l) x = x ∧ ∀ i : ℕ, 0 < i → i < l → (σ ^ i) x ≠ x)).card % 2 = 1)).card := by
  apply Finset.card_le_card
  intro l hl
  obtain ⟨hmem, hodd, hc⟩ := hS l hl
  have h2 : 2 ≤ l := Equiv.Perm.two_le_of_mem_cycleType hmem
  have hle : l ≤ n := by
    have a := Equiv.Perm.le_card_support_of_mem_cycleType hmem
    have b := Finset.card_le_univ σ.support
    rw [Fintype.card_fin] at b
    omega
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hodd, ?_⟩
  have e : (Finset.univ.filter (fun x : Fin n => (σ ^ l) x = x ∧
      ∀ i : ℕ, 0 < i → i < l → (σ ^ i) x ≠ x)) =
      Finset.univ.filter (fun x : Fin n => Function.minimalPeriod σ x = l) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Odd.exact_period_iff σ x (by omega)
  rw [e]
  have pc := period_card σ l h2
  have := Nat.mul_mod l (σ.cycleType.count l) 2
  rw [hodd, hc] at this
  convert this using 2

end PEqualNP.Outside.L_meta_147753

theorem PEqualNP.Outside.L_meta_147753 :
    ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
  (∀ a, σ a ≠ a) → (∀ a, σ (σ a) ≠ a) → (∀ a, σ (σ (σ (σ a))) ≠ a) →
  ∀ s : ℕ, PEqualNP.Represents.RepSizeAtMost (fun u v : Fin n => decide (σ u = v ∨ σ v = u)) s →
    5 * n + (σ.cycleType.toFinset.filter (fun l => l % 2 = 1 ∧ σ.cycleType.count l % 2 = 1)).card
      ≤ 2 * s + 2 := by
  intro n σ _ h2 h4 s h
  have key := PEqualNP.Outside.L_meta_147753.core n σ h2 h4 s h
  have b := PEqualNP.Outside.L_meta_147753.bridge σ
    (σ.cycleType.toFinset.filter (fun l => l % 2 = 1 ∧ σ.cycleType.count l % 2 = 1))
    (fun l hl => ⟨Multiset.mem_toFinset.mp (Finset.mem_filter.mp hl).1, (Finset.mem_filter.mp hl).2⟩)
  exact Nat.le_trans (Nat.add_le_add_left b _) key
