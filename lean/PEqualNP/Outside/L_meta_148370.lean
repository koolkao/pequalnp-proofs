import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148370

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

namespace Rs

open Cyc PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

theorem read_of_pair {n : ℕ} {D : BDag} (hwf : WellFormed (n + n) D)
    {a b out : ℕ} (hout : out < n + n + D.length) (hne : a ≠ out)
    (x z : List Bool) (hx : x.length = n + n) (hz : z.length = n + n)
    (hpair : ∀ i, x.getD i false = decide (i = a ∨ i = b))
    (hb : z.getD b false = true)
    (hon : vl D x out = true) (hoff : vl D z out = false) : 1 ≤ fanout D a := by
  let y := inp n (fun i => decide (i = b))
  have hy : y.length = n + n := inp_len _ _
  have hget (i : ℕ) : y.getD i false = (decide (i < n + n) && decide (i = b)) :=
    inp_get _ _ _
  have hyoff : vl D y out = false := by
    cases he : vl D y out with
    | false => rfl
    | true =>
      have h := vl_mono D y z (hy.trans hz.symm) (fun i hi => by
        rw [hget, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hi
        exact hi.2.symm ▸ hb) out he
      rw [hoff] at h
      contradiction
  have track {w : ℕ} (hr : Reach (n + n) D a w) : w = a ∨ 1 ≤ fanout D a := by
    rcases reach_first hr with he | ⟨j, hj, _, hread, _⟩
    · exact Or.inl he
    · exact Or.inr (fan_one D a j hj hread)
  rcases diffOut hwf x y hx hy a (by
    intro i hi hia
    rw [hpair, hget]
    simp [hi, hia]) (by
    intro i hi
    simp only [hget, Bool.and_eq_true, decide_eq_true_eq] at hi
    rw [hpair]
    exact decide_eq_true (Or.inr hi.2)) out hout hon hyoff with hr | ⟨j, hj, _, _, h⟩
  · exact (track hr).resolve_left (Ne.symm hne)
  · rcases h with ⟨hl, _, _⟩ | ⟨hr, _, _⟩
    · exact (track hl).elim (fun e => fan_one D a j hj (Or.inl e)) id
    · exact (track hr).elim (fun e => fan_one D a j hj (Or.inr e)) id

theorem allLive {n : ℕ} {A : Fin n → Fin n → Bool}
    (hr : ∀ u : Fin n, ∃ v u' : Fin n, A u v = true ∧ A u' v = false)
    (hc : ∀ v : Fin n, ∃ u v' : Fin n, A u v = true ∧ A u v' = false)
    {D : BDag} {out : ℕ} (hmin : IsMin A D out) :
    ∀ w, w < n + n + D.length → w ≠ out → 1 ≤ fanout D w := by
  obtain ⟨hwf, hout, hrep⟩ := hmin.1
  intro w hw hne
  by_cases hrow : w < n
  · let u : Fin n := ⟨w, hrow⟩
    obtain ⟨v, u', hv, hu'⟩ := hr u
    exact read_of_pair hwf hout hne (oneEach u v) (oneEach u' v)
      (one_len _ _) (one_len _ _) (one_get u v)
      (by rw [one_get]; simp) ((hrep u v).trans hv) ((hrep u' v).trans hu')
  by_cases hcol : w < n + n
  · let v : Fin n := ⟨w - n, by omega⟩
    have he : n + v.val = w := by dsimp [v]; omega
    obtain ⟨u, v', hu, hv'⟩ := hc v
    exact read_of_pair (b := u.val) hwf hout hne (oneEach u v) (oneEach u v')
      (one_len _ _) (one_len _ _) (fun i => by rw [one_get, he]; simp only [or_comm])
      (by rw [one_get]; simp) ((hrep u v).trans hu) ((hrep u v').trans hv')
  · obtain ⟨j, rfl⟩ : ∃ j, w = n + n + j := ⟨w - (n + n), by omega⟩
    exact minLive hmin j (by omega) hne

theorem minimum {n : ℕ} (A : Fin n → Fin n → Bool) (hn : 0 < n)
    (hr : ∀ u : Fin n, ∃ v u' : Fin n, A u v = true ∧ A u' v = false)
    (s : ℕ) (h : RepSizeAtMost A s) :
    ∃ D out, IsMin A D out ∧ D.length ≤ s := by
  classical
  obtain ⟨C, hmono, hsz, hrepC⟩ := h
  obtain ⟨D, r, hwf, hDle, hrok, hev⟩ := compile_monotone2 (n + n) C hmono
  have hval : ∀ u v, evalRef (evalBDag D (oneEach u v)) r = A u v := by
    intro u v
    rw [hev _ (one_len u v)]
    exact hrepC u v
  let u : Fin n := ⟨0, by omega⟩
  obtain ⟨v, u', hv, hu'⟩ := hr u
  cases e : r with
  | cFalse =>
    have hbad := hval u v
    simp [e, evalRef, hv] at hbad
  | cTrue =>
    have hbad := hval u' v
    simp [e, evalRef, hu'] at hbad
  | wire out =>
    rw [e] at hrok
    have hR : RepD A D out := by
      refine ⟨hwf, hrok, fun i j => ?_⟩
      have hentry := hval i j
      rw [e] at hentry
      exact hentry
    have hex : ∃ k, ∃ D' out', RepD A D' out' ∧ D'.length = k :=
      ⟨D.length, D, out, hR, rfl⟩
    obtain ⟨D₀, out₀, hR₀, hlen⟩ := Nat.find_spec hex
    have hmin : IsMin A D₀ out₀ := by
      refine ⟨hR₀, fun D' out' hR' => ?_⟩
      rw [hlen]
      exact Nat.find_min' hex ⟨D', out', hR', rfl⟩
    exact ⟨D₀, out₀, hmin, (hmin.2 D out hR).trans (hDle.trans hsz)⟩

theorem reads_all {n : ℕ} (A : Fin n → Fin n → Bool)
    (hr : ∀ u : Fin n, ∃ v u' : Fin n, A u v = true ∧ A u' v = false)
    (hc : ∀ v : Fin n, ∃ u v' : Fin n, A u v = true ∧ A u v' = false)
    (s : ℕ) (h : RepSizeAtMost A s) : n + n ≤ s + 1 := by
  by_cases hn : 0 < n
  · obtain ⟨D, out, hmin, hle⟩ := minimum A hn hr s h
    have := fanBound hmin.1.1 hmin.1.2.1 (allLive hr hc hmin)
    omega
  · omega

def loss (b : Bool) : ℕ := if b then 0 else 1

def gate (D : BDag) (j : ℕ) : BGate := D.getD j (false, 0, 0)

def slots (p : ℕ → Bool) (g : BGate) : ℕ := loss (p g.2.1) + loss (p g.2.2)

def cost (p : ℕ → Bool) (g : BGate) : ℕ := if p g.2.1 && p g.2.2 then 1 else 0

theorem gate_balance (p : ℕ → Bool) (g : BGate) :
    cost p g + slots p g ≤ 1 + loss (evalOp g.1 (p g.2.1) (p g.2.2)) := by
  cases ha : p g.2.1 <;> cases hb : p g.2.2 <;> cases ho : g.1 <;>
    simp [cost, slots, loss, evalOp, ha, hb]

theorem slot_cover {m out : ℕ} {D : BDag} (p : ℕ → Bool) (ho : p out = true)
    (hlive : ∀ w, w < m + D.length → w ≠ out → 1 ≤ fanout D w) :
    ∑ w ∈ Finset.range (m + D.length), loss (p w) ≤
      ∑ j ∈ Finset.range D.length, slots p (gate D j) := by
  classical
  let hit (w a : ℕ) := if w = a then loss (p a) else 0
  let hits (w j : ℕ) := hit w (gate D j).2.1 + hit w (gate D j).2.2
  have hwire (w : ℕ) (hw : w < m + D.length) :
      loss (p w) ≤ ∑ j ∈ Finset.range D.length, hits w j := by
    cases he : p w with
    | true => simp [loss]
    | false =>
      have hne : w ≠ out := by rintro rfl; rw [ho] at he; contradiction
      have hp := hlive w hw hne
      obtain ⟨j, hj⟩ := Finset.card_pos.mp hp
      obtain ⟨hj, hr⟩ := Finset.mem_filter.mp hj
      have hj' := Finset.mem_range.mp hj
      simp only [hj', ↓reduceDIte] at hr
      apply le_trans _ (Finset.single_le_sum (fun i _ => Nat.zero_le (hits w i)) hj)
      change loss false ≤ hit w (gate D j).2.1 + hit w (gate D j).2.2
      rw [show gate D j = D[j] from getD_get D j hj']
      rcases hr with e | e <;> simp [hit, e, he, loss]
  have hone (a : ℕ) : ∑ w ∈ Finset.range (m + D.length), hit w a ≤ loss (p a) := by
    by_cases ha : a < m + D.length <;> simp [hit, ha]
  calc
    _ ≤ ∑ w ∈ Finset.range (m + D.length), ∑ j ∈ Finset.range D.length, hits w j :=
      Finset.sum_le_sum (fun w hw => hwire w (Finset.mem_range.mp hw))
    _ = _ := Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      simpa only [hits, slots, Finset.sum_add_distrib] using
        Nat.add_le_add (hone (gate D j).2.1) (hone (gate D j).2.2)

theorem count_fold {m out : ℕ} {D : BDag} (p : ℕ → Bool) (ho : p out = true)
    (hlive : ∀ w, w < m + D.length → w ≠ out → 1 ≤ fanout D w)
    (hg : ∀ j < D.length, p (m + j) =
      evalOp (gate D j).1 (p (gate D j).2.1) (p (gate D j).2.2)) :
    (∑ j ∈ Finset.range D.length, cost p (gate D j)) +
      (∑ w ∈ Finset.range m, loss (p w)) ≤ D.length := by
  have h := slot_cover p ho hlive
  rw [Finset.sum_range_add] at h
  have hb := Finset.sum_le_sum (s := Finset.range D.length) (fun j hj => by
    have he := gate_balance p (gate D j)
    rw [← hg j (Finset.mem_range.mp hj)] at he
    exact he)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
    mul_one] at hb
  omega

def kept {n k : ℕ} (f : Fin k → Fin n) : Finset ℕ :=
  Finset.univ.image (fun a => (f a).val) ∪ Finset.univ.image (fun a => n + (f a).val)

def mask {n k : ℕ} (f : Fin k → Fin n) := inp n (fun w => decide (w ∈ kept f))

theorem mask_in {n k : ℕ} (f : Fin k → Fin n) (w : ℕ) (hw : w < n + n) :
    (mask f).getD w false = decide (w ∈ kept f) := by
  unfold mask
  rw [inp_get]
  simp [hw]

theorem under_mask {n k : ℕ} (f : Fin k → Fin n) (y z : Fin k) (w : ℕ)
    (h : (oneEach (f y) (f z)).getD w false = true) : (mask f).getD w false = true := by
  rw [one_get, decide_eq_true_eq] at h
  rcases h with rfl | rfl
  · rw [mask_in f _ (by have := (f y).isLt; omega), decide_eq_true_eq]
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩)
  · rw [mask_in f _ (by have := (f z).isLt; omega), decide_eq_true_eq]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩)

theorem killed_count {n k : ℕ} (f : Fin k → Fin n) (D : BDag) :
    2 * (n - k) ≤ ∑ w ∈ Finset.range (n + n), loss (vl D (mask f) w) := by
  have hs : kept f ⊆ Finset.range (n + n) := by
    intro i hi
    rw [Finset.mem_range]
    rcases Finset.mem_union.mp hi with h | h <;>
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h <;> have := (f a).isLt <;> omega
  have hcard : (kept f).card ≤ k + k := by
    unfold kept
    apply (Finset.card_union_le _ _).trans
    simpa using Nat.add_le_add
      (Finset.card_image_le (s := Finset.univ) (f := fun a => (f a).val))
      (Finset.card_image_le (s := Finset.univ) (f := fun a => n + (f a).val))
  have he : (∑ w ∈ Finset.range (n + n), loss (vl D (mask f) w)) =
      ((Finset.range (n + n)) \ kept f).card := by
    rw [show Finset.range (n + n) \ kept f = (Finset.range (n + n)).filter (fun w => w ∉ kept f)
      from by ext; simp]
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro w hw
    have hl := Finset.mem_range.mp hw
    rw [vl_in D (mask f) (show (mask f).length = n + n from inp_len _ _) w hl, mask_in f w hl]
    by_cases h : w ∈ kept f <;> simp [loss, h]
  rw [he, Finset.card_sdiff_of_subset hs, Finset.card_range]
  omega

def Available {k : ℕ} (gs : List Gate) (T : Fin k → Fin k → Bool) : Prop :=
  ∃ F, Has (k + k) gs F ∧ ∀ y z, F (oneEach y z) = T y z

def Binary (gs : List Gate) : Prop :=
  ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length = 2

theorem avail_ext {k : ℕ} {gs : List Gate} {T : Fin k → Fin k → Bool}
    (hs : List Gate) (h : Available gs T) : Available (gs ++ hs) T := by
  obtain ⟨F, hF, he⟩ := h
  exact ⟨F, has_ext hs hF, he⟩

theorem input_avail {n k : ℕ} (f : Fin k → Fin n) (hf : Function.Injective f)
    (D : BDag) (w : ℕ) (hw : w < n + n) (h : vl D (mask f) w = true) :
    Available [] (fun y z => vl D (oneEach (f y) (f z)) w) := by
  rw [vl_in D (mask f) (show (mask f).length = n + n from inp_len _ _) w hw, mask_in f w hw, decide_eq_true_eq] at h
  rcases Finset.mem_union.mp h with h | h
  · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h
    refine ⟨_, has_in _ a.val [] (by have := a.isLt; omega), fun y z => ?_⟩
    dsimp only
    rw [vl_in D _ (one_len (f y) (f z)) _ hw, xval y z _ a.isLt, xval (f y) (f z) _ (f a).isLt]
    simp only [← Fin.ext_iff, hf.eq_iff]
  · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h
    refine ⟨_, has_in _ (k + a.val) [] (by have := a.isLt; omega), fun y z => ?_⟩
    dsimp only
    rw [vl_in D _ (one_len (f y) (f z)) _ hw, yval y z _ a.isLt, yval (f y) (f z) _ (f a).isLt]
    simp only [← Fin.ext_iff, hf.eq_iff]

def binOp (op : Bool) : GateOp := if op then GateOp.and else GateOp.or

theorem avail_gate {k : ℕ} {gs : List Gate} {T U : Fin k → Fin k → Bool}
    (op : Bool) (ht : Available gs T) (hu : Available gs U) :
    ∃ g : Gate, Binary [g] ∧
      Available (gs ++ [g]) (fun y z => evalOp op (T y z) (U y z)) := by
  obtain ⟨F, hF, et⟩ := ht
  obtain ⟨G, hG, eu⟩ := hu
  have he : ∀ a b, (binOp op).eval [a, b] = evalOp op a b := by
    cases op
    · exact orOp
    · exact andOp
  obtain ⟨g, hop, hlen, hv⟩ := has_gate _ _ he hF hG
  refine ⟨g, ?_, _, hv, fun y z => ?_⟩
  · intro g' h
    obtain rfl : g' = g := List.mem_singleton.mp h
    exact ⟨by rw [hop]; cases op <;> simp [binOp], hlen⟩
  · simp only [et, eu]

theorem emit {k : ℕ} (p : ℕ → Bool) (T : ℕ → Fin k → Fin k → Bool)
    (hz : ∀ w, p w = false → ∀ y z, T w y z = false)
    (gs : List Gate) (g : BGate)
    (ha : p g.2.1 = true → Available gs (T g.2.1))
    (hb : p g.2.2 = true → Available gs (T g.2.2)) :
    ∃ hs, Binary hs ∧ hs.length ≤ cost p g ∧
      (evalOp g.1 (p g.2.1) (p g.2.2) = true →
        Available (gs ++ hs) (fun y z => evalOp g.1 (T g.2.1 y z) (T g.2.2 y z))) := by
  cases ea : p g.2.1 <;> cases eb : p g.2.2
  · refine ⟨[], by simp [Binary], by simp, ?_⟩
    cases g.1 <;> simp [evalOp]
  · refine ⟨[], by simp [Binary], by simp, ?_⟩
    cases op : g.1
    · simpa [evalOp, hz _ ea] using hb eb
    · simp [evalOp]
  · refine ⟨[], by simp [Binary], by simp, ?_⟩
    cases op : g.1
    · simpa [evalOp, hz _ eb] using ha ea
    · simp [evalOp]
  · obtain ⟨h, hbin, hval⟩ := avail_gate g.1 (ha ea) (hb eb)
    exact ⟨[h], hbin, by simp [cost, ea, eb], fun _ => hval⟩

theorem fold_prefix {k m : ℕ} {D : BDag} (hwf : WellFormed m D)
    (p : ℕ → Bool) (T : ℕ → Fin k → Fin k → Bool)
    (hz : ∀ w, p w = false → ∀ y z, T w y z = false)
    (hi : ∀ w < m, p w = true → Available [] (T w))
    (hp : ∀ j < D.length, p (m + j) =
      evalOp (gate D j).1 (p (gate D j).2.1) (p (gate D j).2.2))
    (ht : ∀ j < D.length, ∀ y z, T (m + j) y z =
      evalOp (gate D j).1 (T (gate D j).2.1 y z) (T (gate D j).2.2 y z)) :
    ∀ l ≤ D.length, ∃ gs, Binary gs ∧ gs.length ≤
      ∑ j ∈ Finset.range l, cost p (gate D j) ∧
      ∀ w < m + l, p w = true → Available gs (T w) := by
  intro l
  induction l with
  | zero => exact fun _ => ⟨[], by simp [Binary], by simp, by simpa using hi⟩
  | succ l ih =>
    intro hlen
    have hl : l < D.length := by omega
    obtain ⟨gs, hgs, hsize, hv⟩ := ih (by omega)
    have eg : gate D l = D[l] := getD_get D l hl
    obtain ⟨a, b, _⟩ := hwf l hl
    obtain ⟨hs, hhs, hcost, hres⟩ := emit p T hz gs (gate D l)
      (hv _ (by simpa only [eg] using a)) (hv _ (by simpa only [eg] using b))
    refine ⟨gs ++ hs, ?_, ?_, ?_⟩
    · intro g hg
      exact (List.mem_append.mp hg).elim (hgs g) (hhs g)
    · rw [List.length_append, Finset.sum_range_succ]
      omega
    · intro w hw htrue
      by_cases old : w < m + l
      · exact avail_ext hs (hv w old htrue)
      · obtain rfl : w = m + l := by omega
        have et : T (m + l) = fun y z =>
            evalOp (gate D l).1 (T (gate D l).2.1 y z) (T (gate D l).2.2 y z) :=
          funext fun y => funext (ht l hl y)
        rw [et]
        exact hres ((hp l hl).symm.trans htrue)

theorem restrict_count {n k : ℕ} (A : Fin n → Fin n → Bool) (f : Fin k → Fin n)
    (hf : Function.Injective f)
    (hr : ∀ u : Fin n, ∃ v u' : Fin n, A u v = true ∧ A u' v = false)
    (hc : ∀ v : Fin n, ∃ u v' : Fin n, A u v = true ∧ A u v' = false)
    (hne : ∃ y z : Fin k, A (f y) (f z) = true)
    (s : ℕ) (h : RepSizeAtMost A s) :
    ∃ t : ℕ, RepSizeAtMost (fun y z : Fin k => A (f y) (f z)) t ∧ t + 2 * (n - k) ≤ s := by
  obtain ⟨y₀, z₀, htrue⟩ := hne
  obtain ⟨D, out, hmin, hsize⟩ := minimum A (by have := (f y₀).isLt; omega) hr s h
  obtain ⟨hwf, hout, hrep⟩ := hmin.1
  let p := vl D (mask f)
  let T (w : ℕ) (y z : Fin k) := vl D (oneEach (f y) (f z)) w
  have hp (j : ℕ) (hj : j < D.length) : p (n + n + j) =
      evalOp (gate D j).1 (p (gate D j).2.1) (p (gate D j).2.2) := by
    rw [show gate D j = D[j] from getD_get D j hj]
    exact vl_gate hwf (mask f) (inp_len _ _) j hj
  have ht (j : ℕ) (hj : j < D.length) (y z : Fin k) : T (n + n + j) y z =
      evalOp (gate D j).1 (T (gate D j).2.1 y z) (T (gate D j).2.2 y z) := by
    rw [show gate D j = D[j] from getD_get D j hj]
    exact vl_gate hwf _ (one_len _ _) j hj
  have hpos (w : ℕ) (y z : Fin k) (htv : T w y z = true) : p w = true :=
    vl_mono D _ (mask f) ((one_len _ _).trans (inp_len n _).symm)
      (under_mask f y z) w htv
  have hz (w : ℕ) (hw : p w = false) (y z : Fin k) : T w y z = false := by
    cases he : T w y z with
    | false => rfl
    | true => have := hpos w y z he; simp_all
  have ho := hpos out y₀ z₀ ((hrep _ _).trans htrue)
  obtain ⟨gs, hm, hs, hv⟩ := fold_prefix hwf p T hz (input_avail f hf D)
    hp ht D.length le_rfl
  obtain ⟨F, hF, he⟩ := hv out hout ho
  refine ⟨gs.length, build _ gs F hm le_rfl hF (fun y z => (he y z).trans (hrep _ _)), ?_⟩
  have bound := count_fold p ho (allLive hr hc hmin) hp
  have killed : 2 * (n - k) ≤ ∑ w ∈ Finset.range (n + n), loss (p w) := killed_count f D
  omega

end Rs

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

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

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

namespace Pr
open Classical

private abbrev pt {n : ℕ} (s : Equiv.Perm (Fin n)) (x : Fin n) (i : ℕ) :=
  (⇑s)^[i] x

private theorem periodic {n : ℕ} (s : Equiv.Perm (Fin n)) (x : Fin n) :
    x ∈ Function.periodicPts s := by
  refine ⟨orderOf s, orderOf_pos s, ?_⟩
  change (⇑s)^[orderOf s] x = x
  rw [s.iterate_eq_pow, pow_orderOf_eq_one]
  rfl

private abbrev per {n : ℕ} (s : Equiv.Perm (Fin n)) (x : Fin n) :=
  ((Finset.range n).image (pt s x)).card

private theorem per_eq {n : ℕ} (s : Equiv.Perm (Fin n)) (x : Fin n) :
    per s x = Function.minimalPeriod s x := by
  let l := Function.minimalPeriod s x
  have hc : ((Finset.range l).image (pt s x)).card = l := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj h
    exact Function.iterate_injOn_Iio_minimalPeriod (Finset.mem_range.mp hi)
      (Finset.mem_range.mp hj) h
  have hb : l ≤ n := by
    rw [← hc]
    simpa using Finset.card_le_univ ((Finset.range l).image (pt s x))
  have hp : 0 < l := Function.minimalPeriod_pos_of_mem_periodicPts (periodic s x)
  have he : (Finset.range n).image (pt s x) = (Finset.range l).image (pt s x) := by
    apply Finset.Subset.antisymm
    · intro z hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_image.mpr ⟨i % l, Finset.mem_range.mpr (Nat.mod_lt _ hp),
        Function.iterate_mod_minimalPeriod_eq⟩
    · exact Finset.image_subset_image (Finset.range_mono hb)
  exact (congrArg Finset.card he).trans hc

private abbrev orb {n : ℕ} (s : Equiv.Perm (Fin n)) (x : Fin n) :=
  (Finset.range (per s x)).image (pt s x)

private theorem pos {n : ℕ} (s : Equiv.Perm (Fin n)) (x : Fin n) : 0 < per s x := by
  rw [per_eq]
  exact Function.minimalPeriod_pos_of_mem_periodicPts (periodic s x)

private theorem step {n : ℕ} (s : Equiv.Perm (Fin n)) (x : Fin n) (i : ℕ) :
    pt s x (i+1) = s (pt s x i) := Function.iterate_succ_apply' s i x

private theorem lastPt {n : ℕ} (s : Equiv.Perm (Fin n)) (x : Fin n) :
    pt s x (per s x) = x := by
  rw [per_eq]
  exact Function.isPeriodicPt_minimalPeriod s x

private theorem ptInj {n : ℕ} (s : Equiv.Perm (Fin n)) (x : Fin n)
    {i j : ℕ} (hi : i < per s x) (hj : j < per s x) (h : pt s x i = pt s x j) : i = j := by
  rw [per_eq] at hi hj
  exact Function.iterate_injOn_Iio_minimalPeriod hi hj h

private theorem memOrb {n : ℕ} (s : Equiv.Perm (Fin n)) (x z : Fin n) :
    z ∈ orb s x ↔ ∃ i < per s x, pt s x i = z := by
  simp only [orb, Finset.mem_image, Finset.mem_range]

private theorem center {n : ℕ} (s : Equiv.Perm (Fin n)) (x : Fin n) : x ∈ orb s x :=
  (memOrb s x x).2 ⟨0, pos s x, rfl⟩

private theorem cardOrb {n : ℕ} (s : Equiv.Perm (Fin n)) (x : Fin n) :
    (orb s x).card = per s x := by
  unfold orb
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj h
  exact ptInj s x (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) h

private theorem perPt {n : ℕ} (s : Equiv.Perm (Fin n)) (x : Fin n) (i : ℕ) :
    per s (pt s x i) = per s x := by
  induction i with
  | zero => rfl
  | succ i ih => rw [step, per_eq, Function.minimalPeriod_apply (periodic s _), ← per_eq, ih]

private theorem exactPer {n : ℕ} (s : Equiv.Perm (Fin n)) (x : Fin n) {l : ℕ}
    (hl : 0 < l) :
    ((s ^ l) x = x ∧ ∀ i : ℕ, 0 < i → i < l → (s ^ i) x ≠ x) ↔ per s x = l := by
  simp only [Equiv.Perm.coe_pow]
  constructor
  · rintro ⟨h, hm⟩
    have hle := Function.IsPeriodicPt.minimalPeriod_le hl (show Function.IsPeriodicPt s l x from h)
    apply le_antisymm (by simpa only [per_eq] using hle)
    exact (le_of_not_gt fun hlt => hm _ (pos s x) hlt (lastPt s x))
  · rintro rfl
    refine ⟨lastPt s x, fun i hi hlt h => ?_⟩
    rw [per_eq] at hlt
    exact (Nat.not_le_of_lt hlt) (Function.IsPeriodicPt.minimalPeriod_le hi
      (show Function.IsPeriodicPt s i x from h))

private abbrev stable {n : ℕ} (s : Equiv.Perm (Fin n)) (A : Finset (Fin n)) :=
  ∀ z, z ∈ A ↔ s z ∈ A

private theorem iterMem {n : ℕ} {s : Equiv.Perm (Fin n)} {A : Finset (Fin n)}
    (h : stable s A) (x : Fin n) (i : ℕ) : pt s x i ∈ A ↔ x ∈ A := by
  induction i with
  | zero => rfl
  | succ i ih => rw [step, ← h, ih]

private theorem stableOfMap {n : ℕ} (s : Equiv.Perm (Fin n)) (A : Finset (Fin n))
    (h : ∀ z ∈ A, s z ∈ A) : stable s A := by
  have hs : A.image s ⊆ A := by
    intro z hz
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
    exact h v hv
  have he := Finset.eq_of_subset_of_card_le hs
    (le_of_eq (Finset.card_image_of_injective A s.injective).symm)
  intro z
  refine ⟨h z, fun hz => ?_⟩
  rw [← he] at hz
  obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp hz
  exact s.injective heq ▸ hv

private theorem modPt {n : ℕ} (s : Equiv.Perm (Fin n)) (x : Fin n) (i : ℕ) :
    pt s x (i % per s x) = pt s x i := by
  rw [per_eq]
  exact Function.iterate_mod_minimalPeriod_eq

private theorem stableOrb {n : ℕ} (s : Equiv.Perm (Fin n)) (x : Fin n) :
    stable s (orb s x) := by
  apply stableOfMap
  intro z hz
  obtain ⟨i, _, rfl⟩ := (memOrb s x z).1 hz
  exact (memOrb s x _).2 ⟨(i+1) % per s x, Nat.mod_lt _ (pos s x),
    (modPt s x _).trans (step s x i)⟩

private theorem orbSub {n : ℕ} {s : Equiv.Perm (Fin n)} {A : Finset (Fin n)}
    (h : stable s A) {x : Fin n} (hx : x ∈ A) : orb s x ⊆ A := by
  intro z hz
  obtain ⟨i, _, rfl⟩ := (memOrb s x z).1 hz
  exact (iterMem h x i).2 hx

private theorem orbDisj {n : ℕ} (s : Equiv.Perm (Fin n)) {x y : Fin n}
    (hy : y ∉ orb s x) : Disjoint (orb s x) (orb s y) := by
  apply Finset.disjoint_left.mpr
  intro z hz hz'
  obtain ⟨i, _, rfl⟩ := (memOrb s y z).1 hz'
  exact hy ((iterMem (stableOrb s x) y i).1 hz)

private theorem periodOn {n : ℕ} {s : Equiv.Perm (Fin n)} {x z : Fin n}
    (h : z ∈ orb s x) : per s z = per s x := by
  obtain ⟨i, _, rfl⟩ := (memOrb s x z).1 h
  exact perPt s x i

private abbrev freq {n : ℕ} (s : Equiv.Perm (Fin n)) (A : Finset (Fin n)) (l : ℕ) :=
  (A.filter (fun x => per s x = l)).card

private abbrev lengths {n : ℕ} (s : Equiv.Perm (Fin n)) (A : Finset (Fin n)) :=
  (Finset.range (n+1)).filter (fun l => l % 2 = 1 ∧ freq s A l % 2 = 1)

private def Cover {n : ℕ} (s : Equiv.Perm (Fin n)) (A : Finset (Fin n)) (k : ℕ) : Prop :=
  ∃ (f : Fin n → Fin n) (T : Finset (Fin n)), T ⊆ A ∧
    (∀ z ∈ A, f z ∈ A ∧ f (f z) = z ∧ f (s z) = s (f z) ∧ f (s z) ≠ z ∧
      (z ∈ T ∨ f (s z) ∈ T)) ∧ 2 * T.card = k

private theorem joinCover {n : ℕ} {s : Equiv.Perm (Fin n)} {A B : Finset (Fin n)}
    {k j : ℕ} (ha : stable s A) (hb : stable s B) (hd : Disjoint A B)
    (ca : Cover s A k) (cb : Cover s B j) : Cover s (A ∪ B) (k+j) := by
  obtain ⟨f, U, hu, hf, hk⟩ := ca
  obtain ⟨g, V, hv, hg, hj⟩ := cb
  refine ⟨fun z => if z ∈ A then f z else g z, U ∪ V, Finset.union_subset_union hu hv, ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨hm, hi, hc, hn, hcov⟩ := hf z hz
      simp only [ite_eq_left hz, ite_eq_left hm, ite_eq_left ((ha z).mp hz)]
      exact ⟨Finset.mem_union_left _ hm, hi, hc, hn,
        hcov.imp (Finset.mem_union_left _) (Finset.mem_union_left _)⟩
    · have ex : ∀ {v}, v ∈ B → v ∉ A := fun h h' => Finset.disjoint_left.mp hd h' h
      obtain ⟨hm, hi, hc, hn, hcov⟩ := hg z hz
      simp only [ite_eq_right (ex hz), ite_eq_right (ex hm), ite_eq_right (ex ((hb z).mp hz))]
      exact ⟨Finset.mem_union_right _ hm, hi, hc, hn,
        hcov.imp (Finset.mem_union_right _) (Finset.mem_union_right _)⟩
  · rw [Finset.card_union_of_disjoint (hd.mono hu hv), Nat.mul_add, hk, hj]

private theorem singleCover {n : ℕ} (s : Equiv.Perm (Fin n)) (hn : ∀ z, s z ≠ z)
    (x : Fin n) : Cover s (orb s x) (per s x + per s x % 2) := by
  let l := per s x
  let t := (Finset.range ((l+1)/2)).image (fun i => pt s x (2*i))
  have takeEven (i : ℕ) (hi : i < l) (he : i % 2 = 0) : pt s x i ∈ t := by
    refine Finset.mem_image.mpr ⟨i/2, Finset.mem_range.mpr (by omega), ?_⟩
    exact congrArg (pt s x) (by omega)
  refine ⟨id, t, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    have := Finset.mem_range.mp hi
    exact (memOrb s x _).2 ⟨2*i, show 2*i < l by omega, rfl⟩
  · intro z hz
    refine ⟨hz, rfl, rfl, hn z, ?_⟩
    obtain ⟨i, hi, rfl⟩ := (memOrb s x z).1 hz
    change i < l at hi
    by_cases he : i % 2 = 0
    · exact Or.inl (takeEven i hi he)
    · right
      change s (pt s x i) ∈ t
      rw [← step]
      by_cases hs : i+1 < l
      · exact takeEven _ hs (by omega)
      · have hh : i+1 = per s x := show i+1 = l by omega
        rw [hh, lastPt]
        exact takeEven 0 (pos s x) rfl
  · have hc : t.card = (l+1)/2 := by
      unfold t
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro i hi j hj hij
      have := Finset.mem_range.mp hi
      have := Finset.mem_range.mp hj
      have he := ptInj s x (i := 2*i) (j := 2*j) (show 2*i < l by omega)
        (show 2*j < l by omega) hij
      omega
    rw [hc]
    change 2 * ((l+1)/2) = l + l % 2
    omega

private theorem ptMem {n : ℕ} (s : Equiv.Perm (Fin n)) (x : Fin n) (i : ℕ) :
    pt s x i ∈ orb s x :=
  (memOrb s x _).2 ⟨_, Nat.mod_lt _ (pos s x), modPt s x i⟩

private theorem transfer {n : ℕ} (s : Equiv.Perm (Fin n)) (x y : Fin n)
    (hp : per s x = per s y) : ∃ f : Fin n → Fin n, ∀ i, f (pt s x i) = pt s y i := by
  classical
  let f (z : Fin n) := if h : z ∈ orb s x then pt s y ((memOrb s x z).mp h).choose else y
  refine ⟨f, fun i => ?_⟩
  have h := (memOrb s x _).mp (ptMem s x i)
  have he : h.choose = i % per s x := ptInj s x h.choose_spec.1 (Nat.mod_lt _ (pos s x))
    (h.choose_spec.2.trans (modPt s x i).symm)
  simp only [f, dite_eq_left (ptMem s x i)]
  change pt s y h.choose = pt s y i
  rw [he, hp, modPt]

private theorem doubleCover {n : ℕ} (s : Equiv.Perm (Fin n)) {x y : Fin n}
    (hp : per s x = per s y) (hy : y ∉ orb s x) :
    Cover s (orb s x ∪ orb s y) (2 * per s x) := by
  obtain ⟨a, ha⟩ := transfer s x y hp
  obtain ⟨b, hb⟩ := transfer s y x hp.symm
  let f (z : Fin n) := if z ∈ orb s x then a z else b z
  have hx (i : ℕ) : f (pt s x i) = pt s y i := by
    simp only [f, ite_eq_left (ptMem s x i), ha]
  have outside (i : ℕ) : pt s y i ∉ orb s x := fun h =>
    Finset.disjoint_left.mp (orbDisj s hy) h (ptMem s y i)
  have hy' (i : ℕ) : f (pt s y i) = pt s x i := by
    simp only [f, ite_eq_right (outside i), hb]
  refine ⟨f, orb s x, Finset.subset_union_left, ?_, by rw [cardOrb]⟩
  intro z hz
  rcases Finset.mem_union.mp hz with hz | hz
  · obtain ⟨i, _, rfl⟩ := (memOrb s x z).1 hz
    rw [hx, hy', ← step, hx, ← step]
    exact ⟨Finset.mem_union_right _ (ptMem s y i), rfl, rfl,
      fun h => outside (i+1) (h ▸ ptMem s x i), Or.inl (ptMem s x i)⟩
  · obtain ⟨i, _, rfl⟩ := (memOrb s y z).1 hz
    rw [hy', hx, ← step, hy', ← step]
    exact ⟨Finset.mem_union_left _ (ptMem s x i), rfl, rfl,
      fun h => outside i (h ▸ ptMem s x (i+1)), Or.inr (ptMem s x (i+1))⟩

private theorem freqRemove {n : ℕ} {s : Equiv.Perm (Fin n)} {A B : Finset (Fin n)}
    {l : ℕ} (hB : B ⊆ A) (hper : ∀ z ∈ B, per s z = l) (m : ℕ) :
    freq s A m = freq s (A \ B) m + (if m = l then B.card else 0) := by
  have hd : Disjoint ((A \ B).filter (fun z => per s z = m))
      (B.filter (fun z => per s z = m)) :=
    Finset.sdiff_disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have h := congrArg (fun C => freq s C m) (Finset.sdiff_union_of_subset hB)
  simp only [freq, Finset.filter_union, Finset.card_union_of_disjoint hd] at h
  unfold freq
  rw [← h]
  by_cases he : m = l
  · subst m
    rw [Finset.filter_true_of_mem hper, ite_eq_left rfl]
  · rw [ite_eq_right he, Finset.filter_false_of_mem (s := B) (fun z hz h => he (h.symm.trans (hper z hz)))]
    rfl

private theorem lengthsSame {n : ℕ} {s : Equiv.Perm (Fin n)} {A B : Finset (Fin n)}
    {l : ℕ} (hB : B ⊆ A) (hper : ∀ z ∈ B, per s z = l)
    (he : l % 2 = 0 ∨ B.card % 2 = 0) : lengths s A = lengths s (A \ B) := by
  apply Finset.filter_congr
  intro m _
  rw [freqRemove hB hper]
  by_cases hm : m = l
  · subst m
    rw [ite_eq_left rfl]
    omega
  · rw [ite_eq_right hm, Nat.add_zero]

private theorem lengthsSingle {n : ℕ} {s : Equiv.Perm (Fin n)} {A : Finset (Fin n)}
    {x : Fin n} (hB : orb s x ⊆ A) (ho : per s x % 2 = 1)
    (hall : ∀ z ∈ A, per s z = per s x → z ∈ orb s x) :
    (lengths s A).card = (lengths s (A \ orb s x)).card + 1 := by
  let l := per s x
  let B := orb s x
  have hzero : freq s (A \ B) l = 0 := by
    unfold freq
    rw [Finset.filter_false_of_mem]
    · rfl
    · intro z hz he
      obtain ⟨ha, hb⟩ := Finset.mem_sdiff.mp hz
      exact hb (hall z ha he)
  have heq (m : ℕ) := freqRemove hB (fun _ h => periodOn h) m
  have hfreq : freq s A l = l := by
    rw [heq, show orb s x = B from rfl, hzero, ite_eq_left rfl, Nat.zero_add]
    exact cardOrb s x
  have hb : l ≤ n := by
    rw [show l = B.card from (cardOrb s x).symm]
    simpa using Finset.card_le_univ B
  have hm : l ∈ lengths s A :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ho, by rw [hfreq]; exact ho⟩
  have hnot : l ∉ lengths s (A \ B) := by
    intro hz
    have h := (Finset.mem_filter.mp hz).2.2
    rw [hzero] at h
    contradiction
  have he : lengths s A = insert l (lengths s (A \ B)) := by
    ext m
    by_cases h : m = l
    · subst m
      exact iff_of_true hm (Finset.mem_insert_self _ _)
    · rw [Finset.mem_insert, or_iff_right h]
      simp only [lengths, Finset.mem_filter]
      rw [heq, ite_eq_right h]
      rfl
  rw [he, Finset.card_insert_of_notMem hnot]

private theorem restore {n : ℕ} {s : Equiv.Perm (Fin n)} {A B : Finset (Fin n)}
    (ha : stable s A) (hb : stable s B) (hB : B ⊆ A) (hne : B.Nonempty)
    (ih : ∀ R ⊂ A, stable s R → Cover s R (R.card + (lengths s R).card))
    {d : ℕ} (hc : Cover s B (B.card + d))
    (hl : (lengths s A).card = (lengths s (A \ B)).card + d) :
    Cover s A (A.card + (lengths s A).card) := by
  have hr : stable s (A \ B) := by
    intro z
    simp only [Finset.mem_sdiff, ← ha z, ← hb z]
  have cr := ih _ (Finset.sdiff_ssubset hB hne) hr
  have cu := joinCover hr hb Finset.sdiff_disjoint cr hc
  rw [Finset.sdiff_union_of_subset hB] at cu
  have hsize := Finset.card_sdiff_add_card_eq_card hB
  convert cu using 1
  omega

private theorem coverAll {n : ℕ} (s : Equiv.Perm (Fin n)) (hn : ∀ z, s z ≠ z)
    (A : Finset (Fin n)) : stable s A → Cover s A (A.card + (lengths s A).card) := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    intro ha
    rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · refine ⟨id, ∅, Finset.Subset.rfl, fun z hz => (Finset.notMem_empty z hz).elim, ?_⟩
      simp [lengths, freq]
    have hB := orbSub ha hx
    by_cases hpair : per s x % 2 = 1 ∧ ∃ y ∈ A, y ∉ orb s x ∧ per s x = per s y
    · obtain ⟨_, y, hyA, hy, hp⟩ := hpair
      let B := orb s x ∪ orb s y
      have hs : B ⊆ A := Finset.union_subset hB (orbSub ha hyA)
      have he : B.card = 2 * per s x := by
        unfold B
        rw [Finset.card_union_of_disjoint (orbDisj s hy), cardOrb, cardOrb, ← hp]
        omega
      have hst : stable s B := by
        intro z
        simp only [B, Finset.mem_union, ← stableOrb s x z, ← stableOrb s y z]
      have hper : ∀ z ∈ B, per s z = per s x := by
        intro z hz
        rcases Finset.mem_union.mp hz with h | h
        · exact periodOn h
        · exact (periodOn h).trans hp.symm
      apply restore ha hst hs ⟨x, Finset.mem_union_left _ (center s x)⟩ ih (d := 0)
      · rw [Nat.add_zero, he]
        exact doubleCover s hp hy
      · rw [Nat.add_zero, lengthsSame hs hper (Or.inr (by rw [he]; omega))]
    · apply restore ha (stableOrb s x) hB ⟨x, center s x⟩ ih (d := per s x % 2)
      · rw [cardOrb]
        exact singleCover s hn x
      · by_cases ho : per s x % 2 = 1
        · rw [ho]
          apply lengthsSingle hB ho
          intro y hyA hp
          by_contra hy
          exact hpair ⟨ho, y, hyA, hy, hp.symm⟩
        · have he : per s x % 2 = 0 := by omega
          rw [he, Nat.add_zero, lengthsSame hB (fun _ h => periodOn h) (Or.inl he)]

private theorem lengthsUniv {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    lengths σ Finset.univ = (Finset.range (n + 1)).filter (fun l : ℕ => l % 2 = 1 ∧
        (Finset.univ.filter (fun x : Fin n => (σ ^ l) x = x ∧ ∀ i : ℕ, 0 < i → i < l → (σ ^ i) x ≠ x)).card % 2 = 1) := by
  apply Finset.filter_congr
  intro l _
  by_cases ho : l % 2 = 1
  · have h := Finset.filter_congr (s := Finset.univ)
      (fun x _ => (exactPer σ x (l := l) (by omega)).symm)
    simp only [freq, h]
  · simp only [ho, false_and]

theorem pair_cover {n : ℕ} (σ : Equiv.Perm (Fin n)) (h1 : ∀ x, σ x ≠ x) :
    ∃ (τ : Equiv.Perm (Fin n)) (T : Finset (Fin n)),
      (∀ x, τ (τ x) = x) ∧ (∀ x, τ (σ x) = σ (τ x)) ∧ (∀ x, τ (σ x) ≠ x) ∧
      (∀ x, x ∈ T ∨ τ (σ x) ∈ T) ∧
      2 * T.card = n + ((Finset.range (n + 1)).filter (fun l : ℕ => l % 2 = 1 ∧
        (Finset.univ.filter (fun x : Fin n => (σ ^ l) x = x ∧ ∀ i : ℕ, 0 < i → i < l → (σ ^ i) x ≠ x)).card % 2 = 1)).card := by
  obtain ⟨f, T, _, hf, hc⟩ := coverAll σ h1 Finset.univ (by intro x; simp)
  have h x := hf x (Finset.mem_univ x)
  have hi : Function.Involutive f := fun x => (h x).2.1
  refine ⟨hi.toPerm f, T, hi, fun x => (h x).2.2.1, fun x => (h x).2.2.2.1,
    fun x => (h x).2.2.2.2, ?_⟩
  simpa only [Finset.card_univ, Fintype.card_fin, lengthsUniv] using hc

end Pr

namespace Cv
open Classical

private theorem period_pos {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    0 < Function.minimalPeriod σ x :=
  Function.minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts x)

private theorem pow_period {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    (σ ^ Function.minimalPeriod σ x) x = x := by
  rw [← σ.iterate_eq_pow]
  exact Function.isPeriodicPt_minimalPeriod σ x

private theorem pow_step {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) (i : ℕ) :
    (σ ^ (i + 1)) x = σ ((σ ^ i) x) := by
  rw [pow_succ']
  rfl

private theorem period_pow {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) (i : ℕ) :
    Function.minimalPeriod σ ((σ ^ i) x) = Function.minimalPeriod σ x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_step, Function.minimalPeriod_apply (σ.injective.mem_periodicPts _), ih]

private theorem exact_period {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n)
    {l : ℕ} (hl : 0 < l) :
    ((σ ^ l) x = x ∧ ∀ i : ℕ, 0 < i → i < l → (σ ^ i) x ≠ x) ↔
      Function.minimalPeriod σ x = l := by
  have bound (i : ℕ) (hi : 0 < i) (h : (σ ^ i) x = x) :
      Function.minimalPeriod σ x ≤ i := by
    rw [← σ.iterate_eq_pow] at h
    exact Function.IsPeriodicPt.minimalPeriod_le hi h
  constructor
  · rintro ⟨h, hs⟩
    apply le_antisymm (bound l hl h)
    exact le_of_not_gt fun ht => hs _ (period_pos σ x) ht (pow_period σ x)
  · rintro rfl
    exact ⟨pow_period σ x, fun i hi ht h => (Nat.not_le_of_lt ht) (bound i hi h)⟩

private theorem orbit_inj {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n)
    {i j : ℕ} (hi : i < Function.minimalPeriod σ x) (hj : j < Function.minimalPeriod σ x)
    (h : (σ ^ i) x = (σ ^ j) x) : i = j := by
  rw [← σ.iterate_eq_pow, ← σ.iterate_eq_pow] at h
  exact Function.iterate_injOn_Iio_minimalPeriod hi hj h

private def oddSum (n : ℕ) (c : ℕ → ℕ) : ℕ :=
  ∑ l ∈ (Finset.range (n + 1)).filter (fun l : ℕ => l % 2 = 1), c l

private def covers {n : ℕ} (σ : Equiv.Perm (Fin n)) (A T : Finset (Fin n)) : Prop :=
  ∀ x ∈ A, x ∈ T ∨ σ x ∈ T

private def invariant {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Finset (Fin n)) : Prop :=
  ∀ x, x ∈ A ↔ σ x ∈ A

private def certificate {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Finset (Fin n))
    (c : ℕ → ℕ) : Prop :=
  (∀ l, (A.filter (fun x => Function.minimalPeriod σ x = l)).card = c l * l) ∧
  (∀ T, covers σ A T → A.card + oddSum n c ≤ 2 * (A ∩ T).card) ∧
  ∃ T ⊆ A, covers σ A T ∧ 2 * T.card = A.card + oddSum n c

private theorem odd_single {n k : ℕ} (hk : k ≤ n) :
    oddSum n (fun l => if l = k then 1 else 0) = k % 2 := by
  unfold oddSum
  rw [Finset.sum_ite_eq' _ k (fun _ => 1)]
  simp only [Finset.mem_filter, Finset.mem_range]
  split <;> omega

private theorem invariant_of_closed {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Finset (Fin n))
    (h : ∀ x ∈ A, σ x ∈ A) : invariant σ A := by
  have he : A.image σ = A := Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr h)
    (Finset.card_image_of_injective A σ.injective).ge
  intro x
  refine ⟨h x, fun hx => ?_⟩
  rw [← he] at hx
  obtain ⟨y, hy, e⟩ := Finset.mem_image.mp hx
  exact σ.injective e ▸ hy

private theorem cover_card {n : ℕ} (σ : Equiv.Perm (Fin n)) (A T : Finset (Fin n))
    (ha : invariant σ A) (ht : covers σ A T) :
    A.card + A.card % 2 ≤ 2 * (A ∩ T).card := by
  have sub : (A \ T).image σ ⊆ A ∩ T := by
    apply Finset.image_subset_iff.mpr
    intro x hx
    obtain ⟨hx, hn⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_inter.mpr ⟨(ha x).mp hx, (ht x hx).resolve_left hn⟩
  have le := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ σ.injective] at le
  have := Finset.card_sdiff_add_card_inter A T
  omega

private theorem alternating_cover {n k : ℕ} (σ : Equiv.Perm (Fin n)) (f : ℕ → Fin n)
    (hk : 0 < k) (loop : f k = f 0) (step : ∀ i, σ (f i) = f (i + 1))
    (inj : ∀ i < k, ∀ j < k, f i = f j → i = j) :
    ∃ T ⊆ (Finset.range k).image f, covers σ ((Finset.range k).image f) T ∧
      2 * T.card = k + k % 2 := by
  let m := (k + 1) / 2
  let T := (Finset.range m).image (fun j => f (2 * j))
  have lt (j) (hj : j ∈ Finset.range m) : 2 * j < k := by
    have := Finset.mem_range.mp hj
    dsimp [m] at this
    omega
  have mem (i : ℕ) (hi : i < k) (he : i % 2 = 0) : f i ∈ T := by
    apply Finset.mem_image.mpr
    refine ⟨i / 2, Finset.mem_range.mpr ?_, congrArg f (by omega)⟩
    dsimp [m]
    omega
  refine ⟨T, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr (lt j hj), rfl⟩
  · intro y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    have hil := Finset.mem_range.mp hi
    by_cases he : i % 2 = 0
    · exact Or.inl (mem i hil he)
    · right
      rw [step]
      by_cases hs : i + 1 < k
      · exact mem _ hs (by omega)
      · rw [show i + 1 = k by omega, loop]
        exact mem 0 hk rfl
  · have hcard : T.card = m := by
      unfold T
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro i hi j hj hij
      have := inj _ (lt i hi) _ (lt j hj) hij
      omega
    rw [hcard]
    dsimp [m]
    omega

private theorem cycle_piece {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Finset (Fin n))
    (ha : invariant σ A) (x : Fin n) (hx : x ∈ A) :
    ∃ O ⊆ A, O.Nonempty ∧ invariant σ O ∧ ∃ c, certificate σ O c := by
  let k := Function.minimalPeriod σ x
  let f := fun i : ℕ => (σ ^ i) x
  let O := (Finset.range k).image f
  have hk : 0 < k := period_pos σ x
  have hkn : k ≤ n := by simpa [k] using (Function.minimalPeriod_le_card (f := ⇑σ) (x := x))
  have loop : f k = f 0 := pow_period σ x
  have step (i : ℕ) : σ (f i) = f (i + 1) := (pow_step σ x i).symm
  have inj (i) (hi : i < k) (j) (hj : j < k) (h : f i = f j) : i = j :=
    orbit_inj σ x hi hj h
  have mem (i : ℕ) (hi : i < k) : f i ∈ O :=
    Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
  have inside (i : ℕ) : f i ∈ A := by
    induction i with
    | zero => exact hx
    | succ i ih => exact (step i) ▸ (ha _).mp ih
  have sub : O ⊆ A := Finset.image_subset_iff.mpr fun i _ => inside i
  have ho : invariant σ O := by
    apply invariant_of_closed
    intro y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    have hil := Finset.mem_range.mp hi
    rw [step]
    by_cases hs : i + 1 < k
    · exact mem _ hs
    · rw [show i + 1 = k by omega, loop]
      exact mem 0 hk
  have hcard : O.card = k := by
    unfold O
    rw [Finset.card_image_of_injOn, Finset.card_range]
    exact fun i hi j hj h => inj i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) h
  have per (y) (hy : y ∈ O) : Function.minimalPeriod σ y = k := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact period_pow σ x i
  refine ⟨O, sub, ⟨_, mem 0 hk⟩, ho, fun l => if l = k then 1 else 0, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro l
    by_cases he : l = k
    · subst l
      rw [Finset.filter_true_of_mem per, hcard]
      simp
    · rw [Finset.filter_false_of_mem (fun y hy h => he (h.symm.trans (per y hy)))]
      simp [he]
  · intro T ht
    rw [odd_single hkn, ← hcard]
    exact cover_card σ O T ho ht
  · rw [odd_single hkn, hcard]
    exact alternating_cover σ f hk loop step inj

private theorem combine {n : ℕ} (σ : Equiv.Perm (Fin n)) {A B : Finset (Fin n)}
    {a b : ℕ → ℕ} (hd : Disjoint A B) (ca : certificate σ A a) (cb : certificate σ B b) :
    certificate σ (A ∪ B) (fun l => a l + b l) := by
  obtain ⟨pa, la, U, hU, cu, eu⟩ := ca
  obtain ⟨pb, lb, V, hV, cv, ev⟩ := cb
  have hs : oddSum n (fun l => a l + b l) = oddSum n a + oddSum n b :=
    Finset.sum_add_distrib
  refine ⟨?_, ?_, ?_⟩
  · intro l
    rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd),
      pa, pb, Nat.add_mul]
  · intro T ht
    have h₁ := la T (fun x hx => ht x (Finset.mem_union_left B hx))
    have h₂ := lb T (fun x hx => ht x (Finset.mem_union_right A hx))
    rw [Finset.card_union_of_disjoint hd, hs, Finset.union_inter_distrib_right,
      Finset.card_union_of_disjoint (hd.mono Finset.inter_subset_left Finset.inter_subset_left)]
    omega
  · refine ⟨U ∪ V, Finset.union_subset_union hU hV, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with ha | hb
      · exact (cu x ha).imp (Finset.mem_union_left V) (Finset.mem_union_left V)
      · exact (cv x hb).imp (Finset.mem_union_right U) (Finset.mem_union_right U)
    · rw [Finset.card_union_of_disjoint (hd.mono hU hV), Finset.card_union_of_disjoint hd, hs]
      omega

private theorem decompose {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Finset (Fin n))
    (ha : invariant σ A) : ∃ c, certificate σ A c := by
  induction A using Finset.strongInduction with
  | H A ih =>
    rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · refine ⟨fun _ => 0, ?_, ?_, ∅, Finset.Subset.rfl, ?_, ?_⟩
      · simp
      · simp [oddSum]
      · simp [covers]
      · simp [oddSum]
    · obtain ⟨O, sub, ne, ho, b, cb⟩ := cycle_piece σ A ha x hx
      have hinv : invariant σ (A \ O) := by
        intro y
        simp only [Finset.mem_sdiff, ← ha y, ← ho y]
      obtain ⟨a, ca⟩ := ih _ (Finset.sdiff_ssubset sub ne) hinv
      have h := combine σ Finset.sdiff_disjoint ca cb
      rw [Finset.sdiff_union_of_subset sub] at h
      exact ⟨_, h⟩

private theorem point_count {n : ℕ} (σ : Equiv.Perm (Fin n)) {c : ℕ → ℕ}
    (hc : certificate σ Finset.univ c) (l : ℕ) (hl : 0 < l) :
    (Finset.univ.filter (fun x : Fin n => (σ ^ l) x = x ∧
      ∀ i : ℕ, 0 < i → i < l → (σ ^ i) x ≠ x)).card = c l * l := by
  rw [Finset.filter_congr (fun x _ => exact_period σ x hl)]
  exact hc.1 l

private theorem odd_count {n : ℕ} (σ : Equiv.Perm (Fin n)) {c : ℕ → ℕ}
    (hc : certificate σ Finset.univ c) :
    (∑ l ∈ (Finset.range (n + 1)).filter (fun l : ℕ => l % 2 = 1),
        (Finset.univ.filter (fun x : Fin n => (σ ^ l) x = x ∧
          ∀ i : ℕ, 0 < i → i < l → (σ ^ i) x ≠ x)).card / l) = oddSum n c := by
  apply Finset.sum_congr rfl
  intro l hl
  have hodd := (Finset.mem_filter.mp hl).2
  have hp : 0 < l := by omega
  rw [point_count σ hc l hp, Nat.mul_div_cancel _ hp]

theorem period_dvd {n : ℕ} (σ : Equiv.Perm (Fin n)) (l : ℕ) (hl : 0 < l) :
    l ∣ (Finset.univ.filter (fun x : Fin n => (σ ^ l) x = x ∧ ∀ i : ℕ, 0 < i → i < l → (σ ^ i) x ≠ x)).card := by
  obtain ⟨c, hc⟩ := decompose σ Finset.univ (fun _ => by simp)
  rw [point_count σ hc l hl]
  exact dvd_mul_left _ _

theorem cover_lower {n : ℕ} (σ : Equiv.Perm (Fin n)) (T : Finset (Fin n)) (hT : ∀ x, x ∈ T ∨ σ x ∈ T) :
    n + ∑ l ∈ (Finset.range (n + 1)).filter (fun l : ℕ => l % 2 = 1),
        (Finset.univ.filter (fun x : Fin n => (σ ^ l) x = x ∧ ∀ i : ℕ, 0 < i → i < l → (σ ^ i) x ≠ x)).card / l
      ≤ 2 * T.card := by
  obtain ⟨c, hc⟩ := decompose σ Finset.univ (fun _ => by simp)
  rw [odd_count σ hc]
  simpa using hc.2.1 T (fun x _ => hT x)

theorem cover_upper {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ∃ T : Finset (Fin n), (∀ x, x ∈ T ∨ σ x ∈ T) ∧
      2 * T.card = n + ∑ l ∈ (Finset.range (n + 1)).filter (fun l : ℕ => l % 2 = 1),
        (Finset.univ.filter (fun x : Fin n => (σ ^ l) x = x ∧ ∀ i : ℕ, 0 < i → i < l → (σ ^ i) x ≠ x)).card / l := by
  obtain ⟨c, hc⟩ := decompose σ Finset.univ (fun _ => by simp)
  obtain ⟨T, _, ht, he⟩ := hc.2.2
  refine ⟨T, fun x => ht x (Finset.mem_univ x), ?_⟩
  rw [odd_count σ hc]
  simpa using he

private def longPoints {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun x => σ (σ (σ (σ x))) ≠ x)

private theorem mem_long {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    x ∈ longPoints σ ↔ σ (σ (σ (σ x))) ≠ x := by
  simp [longPoints]

private theorem long_invariant {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    invariant σ (longPoints σ) := by
  intro x
  rw [mem_long, mem_long, σ.injective.ne_iff]

private theorem long_card {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (longPoints σ).card + (Finset.univ.filter (fun x : Fin n => σ (σ (σ (σ x))) = x)).card = n := by
  simpa [longPoints, Nat.add_comm] using
    (Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun x : Fin n => σ (σ (σ (σ x))) = x))

private abbrev exactAt {n : ℕ} (σ : Equiv.Perm (Fin n)) (l : ℕ) (x : Fin n) : Prop :=
  (σ ^ l) x = x ∧ ∀ i : ℕ, 0 < i → i < l → (σ ^ i) x ≠ x

private theorem odd_exact_long {n : ℕ} (σ : Equiv.Perm (Fin n)) (h1 : ∀ x, σ x ≠ x)
    {l : ℕ} (hl : l % 2 = 1) {x : Fin n} (hx : exactAt σ l x) : x ∈ longPoints σ := by
  apply (mem_long σ x).2
  intro hs
  have hp : Function.IsPeriodicPt (⇑σ) 4 x := hs
  have hd := hp.minimalPeriod_dvd
  rw [(exact_period σ x (by omega : 0 < l)).mp hx] at hd
  have hb := Nat.le_of_dvd (by decide : 0 < 4) hd
  rcases (by omega : l = 1 ∨ l = 3) with rfl | rfl
  · exact h1 x (by simpa using hx.1)
  · norm_num at hd

private theorem long_odd_count {n : ℕ} (σ : Equiv.Perm (Fin n)) (h1 : ∀ x, σ x ≠ x)
    {c : ℕ → ℕ} (hc : certificate σ (longPoints σ) c) :
    (∑ l ∈ (Finset.range (n + 1)).filter (fun l : ℕ => l % 2 = 1),
        (Finset.univ.filter (fun x : Fin n => (σ ^ l) x = x ∧ ∀ i : ℕ, 0 < i → i < l → (σ ^ i) x ≠ x)).card / l) = oddSum n c := by
  apply Finset.sum_congr rfl
  intro l hl
  have ho := (Finset.mem_filter.mp hl).2
  have hp : 0 < l := by omega
  have he : Finset.univ.filter (fun x : Fin n => (σ ^ l) x = x ∧ ∀ i : ℕ, 0 < i → i < l → (σ ^ i) x ≠ x) =
      (longPoints σ).filter (fun x => Function.minimalPeriod σ x = l) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨odd_exact_long σ h1 ho h, (exact_period σ x hp).mp h⟩,
      fun h => (exact_period σ x hp).mpr h.2⟩
  rw [he, hc.1, Nat.mul_div_cancel _ hp]

theorem cover_lower_long {n : ℕ} (σ : Equiv.Perm (Fin n)) (h1 : ∀ x, σ x ≠ x) (T : Finset (Fin n))
    (hT : ∀ x, σ (σ (σ (σ x))) ≠ x → x ∈ T ∨ σ x ∈ T) :
    n + ∑ l ∈ (Finset.range (n + 1)).filter (fun l : ℕ => l % 2 = 1),
        (Finset.univ.filter (fun x : Fin n => (σ ^ l) x = x ∧ ∀ i : ℕ, 0 < i → i < l → (σ ^ i) x ≠ x)).card / l
      ≤ 2 * T.card + (Finset.univ.filter (fun x : Fin n => σ (σ (σ (σ x))) = x)).card := by
  obtain ⟨c, hc⟩ := decompose σ (longPoints σ) (long_invariant σ)
  rw [long_odd_count σ h1 hc]
  have h := hc.2.1 T (fun x hx => hT x ((mem_long σ x).mp hx))
  have hs : (longPoints σ ∩ T).card ≤ T.card := Finset.card_le_card Finset.inter_subset_right
  have hn := long_card σ
  omega

theorem cover_upper_long {n : ℕ} (σ : Equiv.Perm (Fin n)) (h1 : ∀ x, σ x ≠ x) :
    ∃ T : Finset (Fin n), (∀ x, σ (σ (σ (σ x))) ≠ x → x ∈ T ∨ σ x ∈ T) ∧
      2 * T.card + (Finset.univ.filter (fun x : Fin n => σ (σ (σ (σ x))) = x)).card =
        n + ∑ l ∈ (Finset.range (n + 1)).filter (fun l : ℕ => l % 2 = 1),
          (Finset.univ.filter (fun x : Fin n => (σ ^ l) x = x ∧ ∀ i : ℕ, 0 < i → i < l → (σ ^ i) x ≠ x)).card / l := by
  obtain ⟨c, hc⟩ := decompose σ (longPoints σ) (long_invariant σ)
  obtain ⟨T, _, ht, he⟩ := hc.2.2
  refine ⟨T, fun x hx => ht x ((mem_long σ x).mpr hx), ?_⟩
  rw [long_odd_count σ h1 hc]
  have hn := long_card σ
  omega

private theorem enumerate_invariant {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Finset (Fin n))
    (ha : invariant σ A) :
    ∃ (f : Fin A.card → Fin n) (ρ : Equiv.Perm (Fin A.card)), Function.Injective f ∧
      (∀ x, (∃ y, f y = x) ↔ x ∈ A) ∧ ∀ y, f (ρ y) = σ (f y) := by
  let e := A.equivFin
  let p := σ.subtypePerm (p := fun x => x ∈ A) (fun x => (ha x).symm)
  let f := fun y : Fin A.card => (e.symm y).val
  refine ⟨f, e.permCongr p, Subtype.val_injective.comp e.symm.injective, ?_, ?_⟩
  · intro x
    constructor
    · rintro ⟨y, rfl⟩
      exact (e.symm y).property
    · intro hx
      exact ⟨e ⟨x, hx⟩, by simp [f]⟩
  · intro y
    simp only [f, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    rfl

private theorem exact_transport {n k : ℕ} (σ : Equiv.Perm (Fin n)) (ρ : Equiv.Perm (Fin k))
    (f : Fin k → Fin n) (hi : Function.Injective f) (hs : ∀ y, f (ρ y) = σ (f y))
    (l : ℕ) (y : Fin k) : exactAt ρ l y ↔ exactAt σ l (f y) := by
  have powers (i : ℕ) : f ((ρ ^ i) y) = (σ ^ i) (f y) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_step, pow_step σ, hs, ih]
  have fixed (i : ℕ) : (ρ ^ i) y = y ↔ (σ ^ i) (f y) = f y := by
    rw [← powers, hi.eq_iff]
  simp only [exactAt, ne_eq, fixed]

private theorem odd_card_transport {n k : ℕ} (σ : Equiv.Perm (Fin n)) (h1 : ∀ x, σ x ≠ x)
    (ρ : Equiv.Perm (Fin k)) (f : Fin k → Fin n) (hi : Function.Injective f)
    (hr : ∀ x, (∃ y, f y = x) ↔ x ∈ longPoints σ) (hs : ∀ y, f (ρ y) = σ (f y))
    (l : ℕ) (hl : l % 2 = 1) :
    (Finset.univ.filter (exactAt ρ l)).card = (Finset.univ.filter (exactAt σ l)).card := by
  have he : (Finset.univ.filter (exactAt ρ l)).image f = Finset.univ.filter (exactAt σ l) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (exact_transport σ ρ f hi hs l y).mp hy
    · intro hx
      obtain ⟨y, rfl⟩ := (hr x).mpr (odd_exact_long σ h1 hl hx)
      exact ⟨y, (exact_transport σ ρ f hi hs l y).mpr hx, rfl⟩
  rw [← he, Finset.card_image_of_injective _ hi]

private theorem odd_card_bound {k : ℕ} (ρ : Equiv.Perm (Fin k)) (l : ℕ) (hl : l % 2 = 1)
    (hc : (Finset.univ.filter (exactAt ρ l)).card % 2 = 1) : l ≤ k := by
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (exactAt ρ l)).card)
  have he := (exact_period ρ y (by omega : 0 < l)).mp (Finset.mem_filter.mp hy).2
  simpa [← he] using (Function.minimalPeriod_le_card (f := ⇑ρ) (x := y))

private theorem odd_range_transport {n k : ℕ} (σ : Equiv.Perm (Fin n)) (ρ : Equiv.Perm (Fin k))
    (hk : k ≤ n) (hc : ∀ l, l % 2 = 1 →
      (Finset.univ.filter (exactAt ρ l)).card = (Finset.univ.filter (exactAt σ l)).card) :
    ((Finset.range (k + 1)).filter (fun l => l % 2 = 1 ∧
      (Finset.univ.filter (exactAt ρ l)).card % 2 = 1)) =
    ((Finset.range (n + 1)).filter (fun l => l % 2 = 1 ∧
      (Finset.univ.filter (exactAt σ l)).card % 2 = 1)) := by
  ext l
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hb, ho, hp⟩
    exact ⟨by omega, ho, (hc l ho) ▸ hp⟩
  · rintro ⟨_, ho, hp⟩
    rw [← hc l ho] at hp
    exact ⟨Nat.lt_succ_of_le (odd_card_bound ρ l ho hp), ho, hp⟩

theorem sub_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (h1 : ∀ x, σ x ≠ x) :
    ∃ (k : ℕ) (f : Fin k → Fin n) (ρ : Equiv.Perm (Fin k)),
      Function.Injective f ∧ (∀ x, (∃ y, f y = x) ↔ σ (σ (σ (σ x))) ≠ x) ∧ (∀ y, f (ρ y) = σ (f y)) ∧
      k + (Finset.univ.filter (fun x : Fin n => σ (σ (σ (σ x))) = x)).card = n ∧
      ((Finset.range (k + 1)).filter (fun l : ℕ => l % 2 = 1 ∧
        (Finset.univ.filter (fun x : Fin k => (ρ ^ l) x = x ∧ ∀ i : ℕ, 0 < i → i < l → (ρ ^ i) x ≠ x)).card % 2 = 1)).card =
      ((Finset.range (n + 1)).filter (fun l : ℕ => l % 2 = 1 ∧
        (Finset.univ.filter (fun x : Fin n => (σ ^ l) x = x ∧ ∀ i : ℕ, 0 < i → i < l → (σ ^ i) x ≠ x)).card % 2 = 1)).card := by
  obtain ⟨f, ρ, hi, hr, hs⟩ := enumerate_invariant σ (longPoints σ) (long_invariant σ)
  have hn := long_card σ
  refine ⟨_, f, ρ, hi, fun x => (hr x).trans (mem_long σ x), hs, hn, ?_⟩
  exact congrArg Finset.card (odd_range_transport σ ρ (by omega)
    (odd_card_transport σ h1 ρ f hi hr hs))

end Cv

namespace Wt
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
    {a : Fin n} (h4 : ∀ r, a ≠ r → ¬ E a r → ∃ p, E a p ∧ p ≠ r ∧ ¬ E r p)
    {r : Fin n} (hne : a ≠ r) :
    ∃ y z, Away a y z ∧ y r = true ∧ z r = true ∧ f y = false ∧ f z = true := by
  by_cases h : E a r
  · exact ⟨pt r, pr a r, pair_away _ _, by simp [pt], by simp [pr], hf.2.1 r,
      (hf.2.2 a r hne).2 h⟩
  · obtain ⟨p,hp,hpr,hrp⟩ := h4 r hne h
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
    (h4 : ∀ r, a ≠ r → ¬ E a r → ∃ p, E a p ∧ p ≠ r ∧ ¬ E r p) :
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

theorem marked_cover {n} {E : Fin n → Fin n → Prop} {S : Fin n → Prop} {L : List Ent} {c : Ent}
    (hr : Red L) (hc : c ∈ L) (hf : PT E c.1)
    (hi : ∀ a, ¬ E a a) (h2 : ∀ a, S a → ∃ p q, p ≠ q ∧ E a p ∧ E a q)
    (h4 : ∀ a, S a → ∀ r, a ≠ r → ¬ E a r → ∃ p, E a p ∧ p ≠ r ∧ ¬ E r p) :
    ∀ a b, S a → S b → E a b → Marked L a ∨ Marked L b := by
  have dichotomy (a : Fin n) (ha : S a) : Marked L a ∨ Stopped E L a := by
    obtain ⟨p,q,_,hp,_⟩ := h2 a ha
    exact walk hr hc hf hi ⟨p,hp⟩ (h4 a ha)
  intro a b ha hb hab
  rcases dichotomy a ha with h | ⟨⟨g,hg,hz,hon⟩,_⟩
  · exact Or.inl h
  rcases dichotomy b hb with h | ⟨_,hs⟩
  · exact Or.inr h
  have single := hs g hg hz (hon b hab)
  obtain ⟨p,q,hpq,hp,hq⟩ := h2 a ha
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

theorem graph_lower_local (n : ℕ) (E : Fin n → Fin n → Prop) (L : Fin n → Prop)
    (hs : ∀ a b, E a b → E b a) (hi : ∀ a, ¬ E a a)
    (h0 : ∀ a, ∃ p, E a p)
    (h2 : ∀ a, L a → ∃ p q, p ≠ q ∧ E a p ∧ E a q)
    (h4 : ∀ a, L a → ∀ r, a ≠ r → ¬ E a r → ∃ p, E a p ∧ p ≠ r ∧ ¬ E r p)
    (hL : ∀ a b, L a → E a b → L b)
    (C : Circuit) (hm : Monotone2 C)
    (h1 : ∀ a : Fin n, C.eval (List.ofFn fun i : Fin n => decide (i = a)) = false)
    (hp : ∀ a b : Fin n, a ≠ b → (C.eval (List.ofFn fun i : Fin n => decide (i = a ∨ i = b)) = true ↔ E a b)) :
    ∃ T : Finset (Fin n), (∀ a b, L a → E a b → a ∈ T ∨ b ∈ T) ∧ n + T.card ≤ C.size + 1 := by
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
  have hnt : ¬ Triv f := by
    let a : Fin n := ⟨0,hpos⟩
    obtain ⟨p,hp⟩ := h0 a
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
  obtain ⟨D,hr,hsize,ht,c,hc,he⟩ := minimum_red hnt (M := B) ⟨hV,src⟩
  let T := Finset.univ.filter fun a => L a ∧ Marked D a
  have mem (a : Fin n) : a ∈ T ↔ L a ∧ Marked D a := by simp [T]
  have hf : PT E c.1 := he ▸ test
  refine ⟨T,?_,?_⟩
  · intro a b ha hab
    have hb := hL a b ha hab
    have cover := marked_cover hr hc hf hi h2 h4 b a hb ha (hs a b hab)
    exact cover.symm.imp (fun h => (mem a).2 ⟨ha,h⟩) (fun h => (mem b).2 ⟨hb,h⟩)
  · have lb := slot_bound hr hc hf (he ▸ ht) hi h0 T (fun a ha => ((mem a).1 ha).2)
    change n + T.card ≤ C.gates.length + 1
    omega

theorem graph_lower (n : ℕ) (E : Fin n → Fin n → Prop)
    (hs : ∀ a b, E a b → E b a) (hi : ∀ a, ¬ E a a)
    (h2 : ∀ a, ∃ p q, p ≠ q ∧ E a p ∧ E a q)
    (h4 : ∀ a r, a ≠ r → ¬ E a r → ∃ p, E a p ∧ p ≠ r ∧ ¬ E r p)
    (C : Circuit) (hm : Monotone2 C)
    (h1 : ∀ a : Fin n, C.eval (List.ofFn fun i : Fin n => decide (i = a)) = false)
    (hp : ∀ a b : Fin n, a ≠ b → (C.eval (List.ofFn fun i : Fin n => decide (i = a ∨ i = b)) = true ↔ E a b)) :
    ∃ T : Finset (Fin n), (∀ a b, E a b → a ∈ T ∨ b ∈ T) ∧ n + T.card ≤ C.size + 1 := by
  have h0 (a : Fin n) : ∃ p, E a p := by
    obtain ⟨p,_,_,hp,_⟩ := h2 a
    exact ⟨p,hp⟩
  obtain ⟨T,hcov,hsize⟩ := graph_lower_local n E (fun _ => True) hs hi h0
    (fun a _ => h2 a) (fun a _ => h4 a) (fun _ _ _ _ => trivial) C hm h1 hp
  exact ⟨T,fun a b => hcov a b trivial,hsize⟩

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

abbrev Signal (n : ℕ) := (Fin n → Bool) → Bool

def Budget {n : ℕ} (F : Signal n) (k : ℕ) : Prop :=
  (∀ x, F x = false) ∨ ∃ gs fs o, Sem gs fs ∧ StarMono gs ∧ Val fs o F ∧ gs.length + 1 ≤ k

def Extension {n : ℕ} (F : Signal n) (k : ℕ) : Prop :=
  ∀ (gs : List Gate) (fs : List (Signal n)), Sem gs fs → StarMono gs →
    ∃ ds ts o, Sem (gs ++ ds) (fs ++ ts) ∧ StarMono (gs ++ ds) ∧
      Val (fs ++ ts) o F ∧ ds.length + 1 ≤ k

theorem upper_gate {n : ℕ} {gs : List Gate} {fs : List (Signal n)}
    (hs : Sem gs fs) (hm : StarMono gs) (op : GateOp) (hop : op = .and ∨ op = .or)
    {a b : ℕ} {A B : Signal n} (ha : Val fs a A) (hb : Val fs b B) :
    Sem (gs ++ [⟨op, [a, b]⟩]) (fs ++ [fun x => op.eval [A x, B x]]) ∧
    StarMono (gs ++ [⟨op, [a, b]⟩]) ∧
    Val (fs ++ [fun x => op.eval [A x, B x]]) (n + fs.length) (fun x => op.eval [A x, B x]) := by
  refine ⟨sem_snoc hs op a b A B ha hb, ?_, val_new _ _⟩
  intro g hg
  rcases List.mem_append.1 hg with h | h
  · exact hm g h
  · obtain rfl := List.mem_singleton.1 h
    rcases hop with rfl | rfl <;> simp

theorem budget_extend {n k m : ℕ} {F G H : Signal n}
    (h : Budget F k) (g : Extension G m) (e : ∀ x, (F x || G x) = H x) :
    Budget H (k + m) := by
  right
  rcases h with h | ⟨gs, fs, o, hs, hm, hv, hl⟩
  · obtain ⟨ds, ts, p, hs, hm, hv, hl⟩ := g [] [] (fun x => by simp [wf, V]) (by simp [StarMono])
    simp only [List.nil_append] at hs hm hv
    exact ⟨ds, ts, p, hs, hm, val_congr hv (fun x => by simpa [h x] using e x), by omega⟩
  · obtain ⟨ds, ts, p, hs', hm', hv', hl'⟩ := g gs fs hs hm
    obtain ⟨hs'', hm'', hv''⟩ := upper_gate hs' hm' .or (Or.inr rfl) (val_ext hv ts) hv'
    refine ⟨_, _, _, hs'', hm'', val_congr hv'' (fun x => by simpa [GateOp.eval] using e x), ?_⟩
    simp only [List.length_append, List.length_singleton]
    omega

theorem extension_pair {n : ℕ} (a b : Fin n) {F : Signal n}
    (e : ∀ x, (x a && x b) = F x) : Extension F 2 := by
  intro gs fs hs hm
  obtain ⟨hs', hm', hv⟩ := upper_gate hs hm .and (Or.inl rfl) (val_in fs a) (val_in fs b)
  exact ⟨_, _, _, hs', hm', val_congr hv (fun x => by simpa [GateOp.eval] using e x), by simp⟩

theorem extension_square {n : ℕ} (a b c d : Fin n) {F : Signal n}
    (e : ∀ x, ((x a || x c) && (x b || x d)) = F x) : Extension F 4 := by
  intro gs fs hs hm
  obtain ⟨h₁, m₁, v₁⟩ := upper_gate hs hm .or (Or.inr rfl) (val_in fs a) (val_in fs c)
  obtain ⟨h₂, m₂, v₂⟩ := upper_gate h₁ m₁ .or (Or.inr rfl) (val_in _ b) (val_in _ d)
  obtain ⟨h₃, m₃, v₃⟩ := upper_gate h₂ m₂ .and (Or.inl rfl) (val_ext v₁ _) v₂
  have v := val_congr v₃ (fun x => by simpa [GateOp.eval] using e x)
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h₃ m₃ v
  exact ⟨_, _, _, h₃, m₃, v, by simp⟩

def directedValue {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) (x : Fin n → Bool) : Bool :=
  decide (∃ u ∈ S, x u = true ∧ x (σ u) = true)

theorem covered_budget {n : ℕ} (σ : Equiv.Perm (Fin n)) (S T : Finset (Fin n))
    (h1 : ∀ a, σ a ≠ a) (hc : ∀ a ∈ S, a ∈ T ∨ σ a ∈ T) :
    Budget (directedValue σ S) (S.card + T.card) := by
  classical
  let G : SimpleGraph (Fin n) := {
    Adj := fun u v => (u ∈ S ∧ σ u = v) ∨ (v ∈ S ∧ σ v = u)
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun u h => h.elim (fun p => h1 u p.2) (fun p => h1 u p.2)⟩ }
  have cover : ∀ u v, G.Adj u v → u ∈ T ∨ v ∈ T := by
    intro u v h
    rcases h with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
    · exact hc u hu
    · exact (hc v hv).symm
  have cost : G.edgeSet.ncard ≤ S.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    suffices G.edgeFinset ⊆ S.image (fun u => s(u, σ u)) from
      (Finset.card_le_card this).trans Finset.card_image_le
    intro z
    induction z using Sym2.inductionOn with
    | _ u v =>
      intro hz
      have h : G.Adj u v := by
        simpa only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using hz
      rcases h with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
      · exact Finset.mem_image.mpr ⟨u, hu, rfl⟩
      · exact Finset.mem_image.mpr ⟨v, hv, Sym2.eq_swap⟩
  have eqv (x : Fin n → Bool) : decide (∃ c ∈ T, gad G T c x = true) = directedValue σ S x := by
    rw [any_gad cover x, Bool.eq_iff_iff]
    simp only [NestedCover.graphFun, Finset.notMem_empty, false_and, exists_false,
      decide_false, Bool.false_or, directedValue, decide_eq_true_eq]
    constructor
    · rintro ⟨u, v, h, hu, hv⟩
      rcases h with ⟨hs, rfl⟩ | ⟨hs, rfl⟩
      · exact ⟨u, hs, hu, hv⟩
      · exact ⟨v, hs, hv, hu⟩
    · rintro ⟨u, hs, hu, hv⟩
      exact ⟨u, σ u, Or.inl ⟨hs, rfl⟩, hu, hv⟩
  obtain ⟨gs, fs, st, h⟩ := build G T T (subset_refl _)
  rcases h with ⟨_, he⟩ | ⟨o, hv, hl⟩
  · left
    intro x
    rw [← eqv]
    simp only [decide_eq_false_iff_not]
    rintro ⟨c, hc', hg⟩
    rw [gad_empty (he c hc')] at hg
    exact Bool.false_ne_true hg
  · right
    have bound := (sumN_le G T).trans cost
    exact ⟨gs, fs, o, st.1, st.2.2.1, val_congr hv eqv, by omega⟩

theorem cycle_budget {n : ℕ} (σ : Equiv.Perm (Fin n)) (T : Finset (Fin n))
    (h1 : ∀ a, σ a ≠ a)
    (hT : ∀ a, σ (σ a) ≠ a → σ (σ (σ (σ a))) ≠ a → a ∈ T ∨ σ a ∈ T)
    (S : Finset (Fin n)) (closed : ∀ a ∈ S, σ a ∈ S) :
    Budget (directedValue σ S) (S.card + T.card) := by
  classical
  induction S using Finset.strongInductionOn
  rename_i S ih
  by_cases hc : ∀ a ∈ S, a ∈ T ∨ σ a ∈ T
  · exact covered_budget σ S T h1 hc
  have peel (B : Finset (Fin n)) (sub : B ⊆ S) (hne : B.Nonempty)
      (back : ∀ u, σ u ∈ B → u ∈ B) (g : Extension (directedValue σ B) B.card) :
      Budget (directedValue σ S) (S.card + T.card) := by
    have hcB := Finset.card_sdiff_add_card_eq_card sub
    have hpos := Finset.card_pos.mpr hne
    have hlt : S \ B ⊂ S := ssubset_of_subset_of_ne Finset.sdiff_subset (by
      intro eq
      rw [eq] at hcB
      omega)
    have smaller := ih (S \ B) hlt (fun u hu => Finset.mem_sdiff.mpr
      ⟨closed u (Finset.mem_sdiff.mp hu).1, fun h => (Finset.mem_sdiff.mp hu).2 (back u h)⟩)
    have eqv (x : Fin n → Bool) :
        (directedValue σ (S \ B) x || directedValue σ B x) = directedValue σ S x := by
      rw [Bool.eq_iff_iff]
      simp only [directedValue, Bool.or_eq_true, decide_eq_true_eq, Finset.mem_sdiff]
      constructor
      · rintro (⟨u, hu, hv⟩ | ⟨u, hu, hv⟩)
        · exact ⟨u, hu.1, hv⟩
        · exact ⟨u, sub hu, hv⟩
      · rintro ⟨u, hu, hv⟩
        by_cases hb : u ∈ B
        · exact Or.inr ⟨u, hb, hv⟩
        · exact Or.inl ⟨u, ⟨hu, hb⟩, hv⟩
    have result := budget_extend smaller g eqv
    rwa [show (S \ B).card + T.card + B.card = S.card + T.card by omega] at result
  push Not at hc
  obtain ⟨a, ha, haT, hbT⟩ := hc
  have hb := closed a ha
  by_cases h2 : σ (σ a) = a
  · let B : Finset (Fin n) := {a, σ a}
    have mem (u : Fin n) : u ∈ B ↔ u = a ∨ u = σ a := by simp [B]
    have size : B.card = 2 := by simp [B, (h1 a).symm]
    apply peel B
    · intro u hu
      rcases (mem u).mp hu with rfl | rfl
      · exact ha
      · exact hb
    · exact ⟨a, (mem a).mpr (Or.inl rfl)⟩
    · intro u hu
      apply (mem u).mpr
      rcases (mem _).mp hu with e | e
      · exact Or.inr (σ.injective (e.trans h2.symm))
      · exact Or.inl (σ.injective e)
    · rw [size]
      apply extension_pair a (σ a)
      intro x
      apply Bool.eq_iff_iff.mpr
      simp [directedValue, B, h2, Bool.and_eq_true]
      tauto
  · have h4 : σ (σ (σ (σ a))) = a := by
      by_contra hn
      exact (hT a h2 hn).elim haT hbT
    let b := σ a
    let c := σ b
    let d := σ c
    have hd : σ d = a := h4
    have hba : b ≠ a := h1 a
    have hca : c ≠ a := h2
    have hcb : c ≠ b := h1 b
    have hdc : d ≠ c := h1 c
    have hdb : d ≠ b := fun e => hca (σ.injective e)
    have hda : d ≠ a := fun e => hba ((congrArg σ e).symm.trans hd)
    have hcS := closed b hb
    have hdS := closed c hcS
    let B : Finset (Fin n) := {a, b, c, d}
    have mem (u : Fin n) : u ∈ B ↔ u = a ∨ u = b ∨ u = c ∨ u = d := by simp [B]
    have size : B.card = 4 := by
      simp [B, hba.symm, hca.symm, hcb.symm, hdc.symm, hdb.symm, hda.symm]
    apply peel B
    · intro u hu
      rcases (mem u).mp hu with e | e | e | e
      · exact e ▸ ha
      · exact e ▸ hb
      · exact e ▸ hcS
      · exact e ▸ hdS
    · exact ⟨a, (mem a).mpr (Or.inl rfl)⟩
    · intro u hu
      apply (mem u).mpr
      rcases (mem _).mp hu with e | e | e | e
      · exact Or.inr (Or.inr (Or.inr (σ.injective (e.trans hd.symm))))
      · exact Or.inl (σ.injective e)
      · exact Or.inr (Or.inl (σ.injective e))
      · exact Or.inr (Or.inr (Or.inl (σ.injective e)))
    · rw [size]
      apply extension_square a b c d
      intro x
      apply Bool.eq_iff_iff.mpr
      simp only [directedValue, B, Finset.exists_mem_insert, Finset.mem_singleton, exists_eq_left,
        decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true, hd]
      change (_ ∨ _) ∧ (_ ∨ _) ↔
        (x a = true ∧ x b = true) ∨ (x b = true ∧ x c = true) ∨
        (x c = true ∧ x d = true) ∨ (x d = true ∧ x a = true)
      tauto

theorem test_upper_all (n : ℕ) (σ : Equiv.Perm (Fin n)) (T : Finset (Fin n))
    (h1 : ∀ a, σ a ≠ a)
    (hT : ∀ a, σ (σ a) ≠ a → σ (σ (σ (σ a))) ≠ a → a ∈ T ∨ σ a ∈ T) :
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ n + T.card - 1 ∧
      (∀ a : Fin n, C.eval (List.ofFn fun i : Fin n => decide (i = a)) = false) ∧
      (∀ a b : Fin n, a ≠ b → C.eval (List.ofFn fun i : Fin n => decide (i = a ∨ i = b)) =
        decide (σ a = b ∨ σ b = a)) := by
  classical
  have h := cycle_budget σ T h1 hT Finset.univ (fun _ _ => Finset.mem_univ _)
  simp only [Finset.card_univ, Fintype.card_fin] at h
  obtain ⟨C, hm, hs, he⟩ : ∃ C : Circuit, Monotone2 C ∧ C.size ≤ n + T.card - 1 ∧
      ∀ x, C.eval (List.ofFn x) = directedValue σ Finset.univ x := by
    rcases h with hz | ⟨gs, fs, o, hsem, hm, hv, hl⟩
    · refine ⟨⟨[], n⟩, by simp [Monotone2], by simp [Circuit.size], fun x => ?_⟩
      rw [hz]
      show (List.ofFn x).getD n false = false
      exact List.getD_eq_default _ _ (by simp)
    · refine ⟨⟨gs, o⟩, hm, ?_, fun x => ?_⟩
      · change gs.length ≤ _
        omega
      · show (wf gs (List.ofFn x)).getD o false = _
        rw [hsem, hv.2]
  refine ⟨C, hm, hs, ?_, ?_⟩
  · intro a
    rw [he]
    simp [directedValue, h1]
  · intro a b _
    rw [he, Bool.eq_iff_iff]
    simp only [directedValue, decide_eq_true_eq, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨u, rfl | rfl, e | e⟩
      · exact (h1 u e).elim
      · exact Or.inl e
      · exact Or.inr e
      · exact (h1 u e).elim
    · rintro (e | e)
      · exact ⟨a, Or.inl rfl, Or.inr e⟩
      · exact ⟨b, Or.inr rfl, Or.inl e⟩

theorem test_all (n : ℕ) (σ : Equiv.Perm (Fin n)) (h1 : ∀ a, σ a ≠ a) (c : ℕ) :
    (∃ C : Circuit, Monotone2 C ∧ C.size ≤ c ∧
      (∀ a : Fin n, C.eval (List.ofFn fun i : Fin n => decide (i = a)) = false) ∧
      (∀ a b : Fin n, a ≠ b → C.eval (List.ofFn fun i : Fin n => decide (i = a ∨ i = b)) =
        decide (σ a = b ∨ σ b = a))) ↔
      ∃ T : Finset (Fin n), (∀ a, σ (σ (σ (σ a))) ≠ a → a ∈ T ∨ σ a ∈ T) ∧ n + T.card ≤ c + 1 := by
  constructor
  · rintro ⟨C,hm,hsize,hsg,hpair⟩
    let E (a b : Fin n) := σ a = b ∨ σ b = a
    let L (a : Fin n) := σ (σ (σ (σ a))) ≠ a
    have hi (a : Fin n) : ¬ E a a := fun h => h1 a (h.elim id id)
    have h0 (a : Fin n) : ∃ p, E a p := ⟨σ a,Or.inl rfl⟩
    have neighbors (a : Fin n) (ha : L a) : ∃ p q, p ≠ q ∧ E a p ∧ E a q := by
      refine ⟨σ a,σ.symm a,?_,Or.inl rfl,Or.inr (σ.apply_symm_apply a)⟩
      intro h
      have h2 : σ (σ a) = a := (congrArg σ h).trans (σ.apply_symm_apply a)
      exact ha (by rw [h2,h2])
    have separate (a : Fin n) (ha : L a) (r : Fin n) (har : a ≠ r) (hn : ¬ E a r) :
        ∃ p, E a p ∧ p ≠ r ∧ ¬ E r p := by
      by_cases hf : E r (σ a)
      · refine ⟨σ.symm a,Or.inr (σ.apply_symm_apply a),?_,?_⟩
        · intro h
          exact hn (Or.inr (h ▸ σ.apply_symm_apply a))
        · have hrr : σ (σ a) = r := hf.resolve_left (fun h => har (σ.injective h).symm)
          intro hb
          rcases hb with h | h
          · apply ha
            rw [hrr,h,σ.apply_symm_apply]
          · exact har ((σ.apply_symm_apply a).symm.trans h)
      · exact ⟨σ a,Or.inl rfl,fun h => hn (Or.inl h),hf⟩
    have closed (a b : Fin n) (ha : L a) (hab : E a b) : L b := by
      intro hb
      rcases hab with h | h
      · subst h
        exact ha (σ.injective hb)
      · subst h
        exact ha (congrArg σ hb)
    obtain ⟨T,hcov,hb⟩ := graph_lower_local n E L
      (fun _ _ h => h.symm) hi h0 neighbors separate closed C hm hsg (by
        intro a b h
        rw [hpair a b h,decide_eq_true_eq])
    exact ⟨T,fun a ha => hcov a (σ a) ha (Or.inl rfl),by omega⟩
  · rintro ⟨T,hcov,hb⟩
    obtain ⟨C,hm,hsize,hsg,hpair⟩ := test_upper_all n σ T h1 (fun a _ h => hcov a h)
    exact ⟨C,hm,by omega,hsg,hpair⟩

end Wt

theorem count_split (S : Finset ℕ) (f : ℕ → ℕ) (hd : ∀ l ∈ S, l % 2 = 1 ∧ l ∣ f l) :
    ∑ l ∈ S, f l / l = (S.filter (fun l => f l % 2 = 1)).card + 2 * ∑ l ∈ S, f l / l / 2 := by
  rw [Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l hl => ?_
  obtain ⟨ho, m, hm⟩ := hd l hl
  have hl0 : 0 < l := by omega
  have hmod : (l * m) % 2 = m % 2 := by
    rw [Nat.mul_mod, ho, Nat.one_mul, Nat.mod_mod]
  rw [hm, Nat.mul_div_cancel_left m hl0, hmod]
  split_ifs <;> omega

theorem odd_filter_le (k : ℕ) (p : ℕ → Prop) [DecidablePred p] (hp : ∀ l, p l → l % 2 = 1) :
    ((Finset.range (k + 1)).filter p).card ≤ k := by
  have hsub : (Finset.range (k + 1)).filter p ⊆ (Finset.range (k + 1)).erase 0 := by
    intro l hl
    obtain ⟨hr, hl⟩ := Finset.mem_filter.1 hl
    have := hp l hl
    exact Finset.mem_erase.2 ⟨by omega, hr⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_range.2 (by omega)), Finset.card_range] at hc
  omega

theorem half_cover {n : ℕ} (w : Equiv.Perm (Fin n)) (S T : Finset (Fin n))
    (hS : ∀ x ∈ S, w x ∈ S) (hT : ∀ x ∈ S, x ∈ T ∨ w x ∈ T) : S.card ≤ 2 * (S ∩ T).card := by
  have sub : (S \ T).image w ⊆ S ∩ T := by
    apply Finset.image_subset_iff.mpr
    intro x hx
    obtain ⟨hx, hn⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_inter.mpr ⟨hS x hx, (hT x hx).resolve_left hn⟩
  have le := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ w.injective] at le
  have := Finset.card_sdiff_add_card_inter S T
  omega

theorem twist_upper_all (n : ℕ) (σ τ : Equiv.Perm (Fin n)) (T : Finset (Fin n))
    (hinv : ∀ x, τ (τ x) = x) (hcom : ∀ x, τ (σ x) = σ (τ x)) (hfix : ∀ x, τ (σ x) ≠ x)
    (hT : ∀ x, σ (σ (σ (σ x))) ≠ x → x ∈ T ∨ τ (σ x) ∈ T) :
    RepSizeAtMost (fun u v : Fin n => decide (σ u = v ∨ σ v = u)) (n + (n + T.card - 1)) := by
  let w : Equiv.Perm (Fin n) := σ.trans τ
  have hw : ∀ x, w x = τ (σ x) := fun x => rfl
  have hw2 : ∀ x, w (w x) = σ (σ x) := fun x => by rw [hw, hw, hcom, hinv]
  have hw4 : ∀ x, w (w (w (w x))) = σ (σ (σ (σ x))) := fun x => by rw [hw2, hw2]
  have hc := Wt.test_upper_all n w T hfix (fun a _ h => hT a (by rwa [hw4] at h))
  have ht := Cov.cover n (n + T.card - 1) (fun u v => decide (w u = v ∨ w v = u)) τ
    (fun u v => decide_eq_decide.2 ⟨Or.symm, Or.symm⟩) (fun u => by simp [hw, hfix u]) hc
  have hsymm : ∀ v, τ.symm v = τ v := fun v => by
    rw [Equiv.symm_apply_eq]
    exact (hinv v).symm
  have e : (fun u v : Fin n => decide (w u = τ.symm v ∨ w (τ.symm v) = u)) =
      fun u v : Fin n => decide (σ u = v ∨ σ v = u) := by
    funext u v
    rw [hsymm, hw, hw, hcom (τ v), hinv]
    exact decide_eq_decide.2 (or_congr_left τ.injective.eq_iff)
  rw [← e]
  exact ht

open Classical in
theorem all_exact (n : ℕ) (σ : Equiv.Perm (Fin n)) (h1 : ∀ x, σ x ≠ x) :
    (∀ s : ℕ, RepSizeAtMost (fun u v : Fin n => decide (σ u = v ∨ σ v = u)) s ↔
      5 * n + ((Finset.range (n + 1)).filter (fun l : ℕ => l % 2 = 1 ∧
        (Finset.univ.filter (fun x : Fin n => (σ ^ l) x = x ∧ ∀ i : ℕ, 0 < i → i < l → (σ ^ i) x ≠ x)).card % 2 = 1)).card
        ≤ 2 * s + 2 + (Finset.univ.filter (fun x : Fin n => σ (σ (σ (σ x))) = x)).card) ∧
    (∀ c : ℕ, (∃ C : Circuit, Monotone2 C ∧ C.size ≤ c ∧
        (∀ a : Fin n, C.eval (List.ofFn fun i : Fin n => decide (i = a)) = false) ∧
        (∀ a b : Fin n, a ≠ b → C.eval (List.ofFn fun i : Fin n => decide (i = a ∨ i = b)) =
          decide (σ a = b ∨ σ b = a))) ↔
      3 * n + ∑ l ∈ (Finset.range (n + 1)).filter (fun l : ℕ => l % 2 = 1),
        (Finset.univ.filter (fun x : Fin n => (σ ^ l) x = x ∧ ∀ i : ℕ, 0 < i → i < l → (σ ^ i) x ≠ x)).card / l
        ≤ 2 * c + 2 + (Finset.univ.filter (fun x : Fin n => σ (σ (σ (σ x))) = x)).card) ∧
    (∃ s : ℕ, RepSizeAtMost (fun u v : Fin n => decide (σ u = v ∨ σ v = u)) s ∧
      ∀ C : Circuit, Monotone2 C →
        (∀ a : Fin n, C.eval (List.ofFn fun i : Fin n => decide (i = a)) = false) →
        (∀ a b : Fin n, a ≠ b → C.eval (List.ofFn fun i : Fin n => decide (i = a ∨ i = b)) =
          decide (σ a = b ∨ σ b = a)) →
        s + ∑ l ∈ (Finset.range (n + 1)).filter (fun l : ℕ => l % 2 = 1),
          (Finset.univ.filter (fun x : Fin n => (σ ^ l) x = x ∧ ∀ i : ℕ, 0 < i → i < l → (σ ^ i) x ≠ x)).card / l / 2
          ≤ C.size + n) := by
  obtain ⟨τ, T, hinv, hcom, hfix, hT, hcard⟩ := Pr.pair_cover σ h1
  let w : Equiv.Perm (Fin n) := σ.trans τ
  have hw : ∀ x, w x = τ (σ x) := fun x => rfl
  have hw2 : ∀ x, w (w x) = σ (σ x) := fun x => by rw [hw, hw, hcom, hinv]
  have hw4 : ∀ x, w (w (w (w x))) = σ (σ (σ (σ x))) := fun x => by rw [hw2, hw2]
  have hstep : ∀ x, σ (σ (σ (σ (w x)))) = w x → σ (σ (σ (σ x))) = x := fun x h => by
    rw [← hw4] at h ⊢
    exact w.injective h
  have hback : ∀ x, σ (σ (σ (σ x))) = x → σ (σ (σ (σ (w x)))) = w x := fun x h => by
    rw [← hw4] at h ⊢
    exact congrArg w h
  let S : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => σ (σ (σ (σ x))) = x)
  let T' : Finset (Fin n) := T.filter (fun x : Fin n => σ (σ (σ (σ x))) ≠ x)
  have hT' : ∀ x, σ (σ (σ (σ x))) ≠ x → x ∈ T' ∨ τ (σ x) ∈ T' := fun x hx =>
    (hT x).imp (fun h => Finset.mem_filter.2 ⟨h, hx⟩)
      (fun h => Finset.mem_filter.2 ⟨h, fun e => hx (hstep x e)⟩)
  have hhalf : S.card ≤ 2 * (S ∩ T).card := half_cover w S T
    (fun x hx => Finset.mem_filter.2 ⟨Finset.mem_univ _, hback x (Finset.mem_filter.1 hx).2⟩)
    (fun x _ => hT x)
  have hsplitT : T'.card + (S ∩ T).card ≤ T.card := by
    have hd : Disjoint T' (S ∩ T) := Finset.disjoint_left.2 fun x hx hx' =>
      (Finset.mem_filter.1 hx).2 (Finset.mem_filter.1 (Finset.mem_inter.1 hx').1).2
    rw [← Finset.card_union_of_disjoint hd]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) Finset.inter_subset_right)
  have hTn : T'.card ≤ n := by
    simpa using Finset.card_le_univ T'
  have hSn : S.card ≤ n := by
    simpa using Finset.card_le_univ S
  have hup := twist_upper_all n σ τ T' hinv hcom hfix hT'
  obtain ⟨T2, hT2, hcard2⟩ := Cv.cover_upper_long σ h1
  have hTn2 : T2.card ≤ n := by
    simpa using Finset.card_le_univ T2
  have hsplit := count_split ((Finset.range (n + 1)).filter (fun l : ℕ => l % 2 = 1))
    (fun l => (Finset.univ.filter (fun x : Fin n => (σ ^ l) x = x ∧ ∀ i : ℕ, 0 < i → i < l → (σ ^ i) x ≠ x)).card)
    (fun l hl => ⟨(Finset.mem_filter.1 hl).2, Cv.period_dvd σ l (by have := (Finset.mem_filter.1 hl).2; omega)⟩)
  rw [Finset.filter_filter] at hsplit
  have hr : ∀ u : Fin n, ∃ v u' : Fin n,
      decide (σ u = v ∨ σ v = u) = true ∧ decide (σ u' = v ∨ σ v = u') = false :=
    fun u => ⟨σ u, σ u, decide_eq_true (Or.inl rfl), decide_eq_false (fun h => h1 _ (h.elim id id))⟩
  have hc : ∀ v : Fin n, ∃ u v' : Fin n,
      decide (σ u = v ∨ σ v = u) = true ∧ decide (σ u = v' ∨ σ v' = u) = false :=
    fun v => ⟨σ v, σ v, decide_eq_true (Or.inr rfl), decide_eq_false (fun h => h1 _ (h.elim id id))⟩
  have lower : ∀ s : ℕ, RepSizeAtMost (fun u v : Fin n => decide (σ u = v ∨ σ v = u)) s →
      5 * n + ((Finset.range (n + 1)).filter (fun l : ℕ => l % 2 = 1 ∧
        (Finset.univ.filter (fun x : Fin n => (σ ^ l) x = x ∧ ∀ i : ℕ, 0 < i → i < l → (σ ^ i) x ≠ x)).card % 2 = 1)).card
        ≤ 2 * s + 2 + S.card := by
    intro s h
    obtain ⟨k, f, ρ, hf, hrange, hint, hk, hu⟩ := Cv.sub_perm σ h1
    have hule := odd_filter_le k (fun l : ℕ => l % 2 = 1 ∧
        (Finset.univ.filter (fun x : Fin k => (ρ ^ l) x = x ∧ ∀ i : ℕ, 0 < i → i < l → (ρ ^ i) x ≠ x)).card % 2 = 1)
      (fun l hl => hl.1)
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · have := Rs.reads_all _ hr hc s h
      change k + S.card = n at hk
      omega
    · let y0 : Fin k := ⟨0, hkpos⟩
      obtain ⟨t, ht, hts⟩ := Rs.restrict_count _ f hf hr hc
        ⟨y0, ρ y0, decide_eq_true (Or.inl (hint y0).symm)⟩ s h
      have e : (fun y z : Fin k => decide (σ (f y) = f z ∨ σ (f z) = f y)) =
          fun y z : Fin k => decide (ρ y = z ∨ ρ z = y) := by
        funext y z
        rw [← hint, ← hint]
        exact decide_eq_decide.2 (or_congr hf.eq_iff hf.eq_iff)
      rw [e] at ht
      have hlong : ∀ y, σ (σ (σ (σ (f y)))) ≠ f y := fun y => (hrange (f y)).1 ⟨y, rfl⟩
      have h2ρ : ∀ y, ρ (ρ y) ≠ y := fun y hy => by
        have h := congrArg f hy
        simp only [hint] at h
        exact hlong y (by rw [h, h])
      have h4ρ : ∀ y, ρ (ρ (ρ (ρ y))) ≠ y := fun y hy => by
        have h := congrArg f hy
        simp only [hint] at h
        exact hlong y h
      have hfl := floor_odd k t ρ h2ρ h4ρ ht
      change k + S.card = n at hk
      omega
  have table : ∀ s : ℕ, RepSizeAtMost (fun u v : Fin n => decide (σ u = v ∨ σ v = u)) s ↔
      5 * n + ((Finset.range (n + 1)).filter (fun l : ℕ => l % 2 = 1 ∧
        (Finset.univ.filter (fun x : Fin n => (σ ^ l) x = x ∧ ∀ i : ℕ, 0 < i → i < l → (σ ^ i) x ≠ x)).card % 2 = 1)).card
        ≤ 2 * s + 2 + S.card := fun s =>
    ⟨lower s, fun hs => Cyc.repMono _ hup (by omega)⟩
  have test : ∀ c : ℕ, (∃ C : Circuit, Monotone2 C ∧ C.size ≤ c ∧
        (∀ a : Fin n, C.eval (List.ofFn fun i : Fin n => decide (i = a)) = false) ∧
        (∀ a b : Fin n, a ≠ b → C.eval (List.ofFn fun i : Fin n => decide (i = a ∨ i = b)) =
          decide (σ a = b ∨ σ b = a))) ↔
      3 * n + ∑ l ∈ (Finset.range (n + 1)).filter (fun l : ℕ => l % 2 = 1),
        (Finset.univ.filter (fun x : Fin n => (σ ^ l) x = x ∧ ∀ i : ℕ, 0 < i → i < l → (σ ^ i) x ≠ x)).card / l
        ≤ 2 * c + 2 + S.card := fun c => by
    rw [Wt.test_all n σ h1 c]
    constructor
    · rintro ⟨R, hR, hc⟩
      have := Cv.cover_lower_long σ h1 R hR
      change _ ≤ 2 * R.card + S.card at this
      omega
    · intro hc
      change 2 * T2.card + S.card = _ at hcard2
      exact ⟨T2, hT2, by omega⟩
  refine ⟨table, test, n + (n + T'.card - 1), hup, ?_⟩
  intro C hM hsg hp
  have := (test C.size).1 ⟨C, hM, le_rfl, hsg, hp⟩
  change 2 * T2.card + S.card = _ at hcard2
  omega

open Classical in
theorem class_exact (n : ℕ) (σ : Equiv.Perm (Fin n))
    (h2 : ∀ x, σ (σ x) ≠ x) (h4 : ∀ x, σ (σ (σ (σ x))) ≠ x) :
    (∀ s : ℕ, RepSizeAtMost (fun u v : Fin n => decide (σ u = v ∨ σ v = u)) s ↔
      5 * n + ((Finset.range (n + 1)).filter (fun l : ℕ => l % 2 = 1 ∧
        (Finset.univ.filter (fun x : Fin n => (σ ^ l) x = x ∧ ∀ i : ℕ, 0 < i → i < l → (σ ^ i) x ≠ x)).card % 2 = 1)).card
        ≤ 2 * s + 2) ∧
    (∀ c : ℕ, (∃ C : Circuit, Monotone2 C ∧ C.size ≤ c ∧
        (∀ a : Fin n, C.eval (List.ofFn fun i : Fin n => decide (i = a)) = false) ∧
        (∀ a b : Fin n, a ≠ b → C.eval (List.ofFn fun i : Fin n => decide (i = a ∨ i = b)) =
          decide (σ a = b ∨ σ b = a))) ↔
      3 * n + ∑ l ∈ (Finset.range (n + 1)).filter (fun l : ℕ => l % 2 = 1),
        (Finset.univ.filter (fun x : Fin n => (σ ^ l) x = x ∧ ∀ i : ℕ, 0 < i → i < l → (σ ^ i) x ≠ x)).card / l
        ≤ 2 * c + 2) := by
  have h1 : ∀ x, σ x ≠ x := fun x hx => h2 x (by rw [hx, hx])
  have hq : (Finset.univ.filter (fun x : Fin n => σ (σ (σ (σ x))) = x)).card = 0 := by
    rw [Finset.card_eq_zero]
    exact Finset.filter_false_of_mem fun x _ => h4 x
  have h := all_exact n σ h1
  rw [hq] at h
  exact ⟨h.1, h.2.1⟩

open Classical

abbrev table {n : ℕ} (p : Equiv.Perm (Fin n)) := fun a b : Fin n => decide (p a = b ∨ p b = a)

abbrev fixed {n : ℕ} (p : Equiv.Perm (Fin n)) := Finset.univ.filter (fun x => p x = x)

abbrev fourth {n : ℕ} (p : Equiv.Perm (Fin n)) := Finset.univ.filter (fun x => p (p (p (p x))) = x)

abbrev freq {n : ℕ} (p : Equiv.Perm (Fin n)) (l : ℕ) [DecidablePred (Cv.exactAt p l)] :=
  (Finset.univ.filter (fun x : Fin n => (p ^ l) x = x ∧ ∀ i : ℕ, 0 < i → i < l → (p ^ i) x ≠ x)).card

def wireMap (k n : ℕ) (φ : ℕ → ℕ) (i : ℕ) := if i < k then φ i else i - k + n

def mapGate (φ : ℕ → ℕ) (g : Gate) : Gate := ⟨g.op, g.inputs.map φ⟩

def reindex (C : Circuit) (k n : ℕ) (φ : ℕ → ℕ) : Circuit :=
  ⟨C.gates.map (mapGate (wireMap k n φ)), wireMap k n φ C.output⟩

theorem reindex_size (C : Circuit) (k n : ℕ) (φ : ℕ → ℕ) : (reindex C k n φ).size = C.size := by
  simp [reindex, Circuit.size]

theorem reindex_mono {C : Circuit} (h : Monotone2 C) (k n : ℕ) (φ : ℕ → ℕ) :
    Monotone2 (reindex C k n φ) := by
  intro g hg
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
  simpa [mapGate] using h a ha

private theorem map_read (x y z : List Bool) (φ : ℕ → ℕ) (N : ℕ) (hz : z.length ≤ N)
    (hf : ∀ i < x.length, φ i < y.length ∨ y.length + N ≤ φ i)
    (hv : ∀ i < x.length, y.getD (φ i) false = x.getD i false) (i : ℕ) :
    (y ++ z).getD (wireMap x.length y.length φ i) false = (x ++ z).getD i false := by
  unfold wireMap
  split_ifs with hi
  · rw [List.getD_append _ _ _ _ hi]
    rcases hf i hi with h | h
    · rw [List.getD_append _ _ _ _ h, hv i hi]
    · rw [List.getD_eq_default _ _ (by simp; omega)]
      rw [← hv i hi, List.getD_eq_default _ _ (by omega)]
  · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega)]
    simp

private theorem map_run (gs : List Gate) (x y : List Bool) (φ : ℕ → ℕ) (N : ℕ)
    (hf : ∀ i < x.length, φ i < y.length ∨ y.length + N ≤ φ i)
    (hv : ∀ i < x.length, y.getD (φ i) false = x.getD i false) (z : List Bool)
    (hz : z.length + gs.length ≤ N) :
    ∃ t : List Bool, t.length ≤ N ∧ Cyc.run gs (x ++ z) = x ++ t ∧
      Cyc.run (gs.map (mapGate (wireMap x.length y.length φ))) (y ++ z) = y ++ t := by
  induction gs generalizing z with
  | nil => exact ⟨z, by simpa using hz, rfl, rfl⟩
  | cons g gs ih =>
    let b := g.op.eval (g.inputs.map fun i => (x ++ z).getD i false)
    have he : Cyc.step (y ++ z) (mapGate (wireMap x.length y.length φ) g) = y ++ (z ++ [b]) := by
      simp only [Cyc.step, mapGate, List.map_map, Function.comp_def, List.append_assoc,
        map_read x y z φ N (by omega) hf hv, b]
    have hx : Cyc.step (x ++ z) g = x ++ (z ++ [b]) := by simp [Cyc.step, b]
    obtain ⟨t, ht, h1, h2⟩ := ih (z ++ [b]) (by simp at hz ⊢; omega)
    exact ⟨t, ht, by simpa only [Cyc.run, List.foldl_cons, hx] using h1,
      by simpa only [Cyc.run, List.map_cons, List.foldl_cons, he] using h2⟩

theorem reindex_eval (C : Circuit) (x y : List Bool) (φ : ℕ → ℕ)
    (hf : ∀ i < x.length, φ i < y.length ∨ y.length + C.size ≤ φ i)
    (hv : ∀ i < x.length, y.getD (φ i) false = x.getD i false) :
    (reindex C x.length y.length φ).eval y = C.eval x := by
  obtain ⟨t, ht, h1, h2⟩ := map_run C.gates x y φ C.size hf hv [] (by simp [Circuit.size])
  simp only [List.append_nil] at h1 h2
  change (Cyc.run _ y).getD _ false = (Cyc.run _ x).getD _ false
  unfold reindex
  rw [h1, h2]
  exact map_read x y t φ _ ht hf hv _

theorem moving_perm {n : ℕ} (p : Equiv.Perm (Fin n)) :
    ∃ (k : ℕ) (g : Fin k → Fin n) (r : Equiv.Perm (Fin k)), Function.Injective g ∧
      (∀ x, (∃ y, g y = x) ↔ p x ≠ x) ∧ (∀ y, g (r y) = p (g y)) ∧
      (∀ y, r y ≠ y) ∧ k + (fixed p).card = n ∧
      (fourth r).card + (fixed p).card = (fourth p).card ∧
      ∀ l, 1 < l → freq r l = freq p l := by
  let A := Finset.univ.filter (fun x => p x ≠ x)
  obtain ⟨g, r, hi, hr, hs⟩ := Cv.enumerate_invariant p A (by
    intro x
    simp [A])
  have rangeG (x) : (∃ y, g y = x) ↔ p x ≠ x := by simpa [A] using hr x
  refine ⟨A.card, g, r, hi, rangeG, hs, ?_, ?_, ?_, ?_⟩
  · intro y h
    exact ((rangeG _).1 ⟨y, rfl⟩) ((hs y).symm.trans (congrArg g h))
  · simpa [fixed, A, Nat.add_comm] using
      (Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun x => p x = x))
  · have e : (fourth r).image g = (fourth p).filter (fun x => p x ≠ x) := by
      ext x
      simp only [Finset.mem_image, fourth, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨by simpa only [hs] using congrArg g hy, (rangeG _).1 ⟨y, rfl⟩⟩
      · rintro ⟨hx, hm⟩
        obtain ⟨y, rfl⟩ := (rangeG _).2 hm
        exact ⟨y, hi (by simpa only [hs] using hx), rfl⟩
    have d : (fourth p).filter (fun x => p x = x) = fixed p := by
      ext x
      simp only [fourth, fixed, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨And.right, fun h => ⟨by simp only [h], h⟩⟩
    have h := Finset.card_filter_add_card_filter_not (s := fourth p) (fun x => p x = x)
    rw [d, ← e, Finset.card_image_of_injective _ hi] at h
    omega
  · intro l hl
    have e : (Finset.univ.filter (Cv.exactAt r l)).image g = Finset.univ.filter (Cv.exactAt p l) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact (Cv.exact_transport p r g hi hs l y).1 hy
      · intro hx
        obtain ⟨y, rfl⟩ := (rangeG _).2 (by simpa using hx.2 1 (by decide) hl)
        exact ⟨y, (Cv.exact_transport p r g hi hs l y).2 hx, rfl⟩
    exact (Finset.card_image_of_injective _ hi).symm.trans (congrArg Finset.card e)

abbrev oddLens (n : ℕ) := (Finset.range (n+1)).filter (fun l => l % 2 = 1)
abbrev longOdds (n : ℕ) := (Finset.range (n+1)).filter (fun l => l % 2 = 1 ∧ 1 < l)

theorem freq_bound {k : ℕ} (r : Equiv.Perm (Fin k)) {l : ℕ} (hl : 0 < l) (hk : k < l) :
    freq r l = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_false_of_mem
  intro x _ hx
  have he := (Cv.exact_period r x hl).1 hx
  have hb := Function.minimalPeriod_le_card (f := ⇑r) (x := x)
  simp only [Fintype.card_fin, he] at hb
  omega

theorem odd_transport {k n : ℕ} (r : Equiv.Perm (Fin k)) (p : Equiv.Perm (Fin n))
    (hk : k ≤ n) (hr : ∀ y, r y ≠ y) (hf : ∀ l, 1 < l → freq r l = freq p l) :
    ((Finset.range (k+1)).filter (fun l => l % 2 = 1 ∧ freq r l % 2 = 1)).card =
      ((Finset.range (n+1)).filter (fun l => l % 2 = 1 ∧ 1 < l ∧ freq p l % 2 = 1)).card ∧
    ∑ l ∈ oddLens k, freq r l / l = ∑ l ∈ longOdds n, freq p l / l := by
  have h1 : freq r 1 = 0 := by
    apply Finset.card_eq_zero.mpr
    exact Finset.filter_false_of_mem fun x _ h => hr x (by simpa using h.1)
  constructor
  · congr 1
    ext l
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hb, ho, h⟩
      have hl : 1 < l := by
        by_contra! hle
        obtain rfl : l = 1 := by omega
        omega
      exact ⟨by omega, ho, hl, hf l hl ▸ h⟩
    · rintro ⟨_, ho, hl, h⟩
      rw [← hf l hl] at h
      exact ⟨by by_contra! hb; rw [freq_bound r (by omega) (by omega)] at h; omega, ho, h⟩
  · have incl : longOdds k ⊆ oddLens k := fun l h =>
      Finset.mem_filter.2 ⟨(Finset.mem_filter.1 h).1, (Finset.mem_filter.1 h).2.1⟩
    have incl' : longOdds k ⊆ longOdds n := fun l h =>
      Finset.mem_filter.2 ⟨Finset.mem_range.2 (by have := Finset.mem_range.1 (Finset.mem_filter.1 h).1; omega),
        (Finset.mem_filter.1 h).2⟩
    calc
      _ = ∑ l ∈ longOdds k, freq r l / l := (Finset.sum_subset incl (by
        intro l hl hn
        obtain ⟨hb, ho⟩ := Finset.mem_filter.1 hl
        have : ¬ 1 < l := fun h => hn (Finset.mem_filter.2 ⟨hb, ho, h⟩)
        obtain rfl : l = 1 := by omega
        simp [h1])).symm
      _ = ∑ l ∈ longOdds k, freq p l / l := Finset.sum_congr rfl fun l hl => by
        rw [hf l (Finset.mem_filter.1 hl).2.2]
      _ = _ := Finset.sum_subset incl' (by
        intro l hl hn
        have ho := (Finset.mem_filter.1 hl).2
        have hb : k < l := by
          by_contra! h
          exact hn (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ho⟩)
        rw [← hf l ho.2, freq_bound r (by omega) hb, Nat.zero_div])

theorem reindex_optional {k n : ℕ} (C : Circuit) (hm : Monotone2 C) (g : Fin k → Option (Fin n)) :
    ∃ D : Circuit, Monotone2 D ∧ D.size = C.size ∧ ∀ y : Fin n → Bool,
      D.eval (List.ofFn y) = C.eval (List.ofFn fun i => ((g i).map y).getD false) := by
  let φ (i : ℕ) := if h : i < k then ((g ⟨i,h⟩).map Fin.val).getD (n + C.size) else 0
  refine ⟨_, reindex_mono hm k n φ, reindex_size .., fun y => ?_⟩
  let x (i : Fin k) := ((g i).map y).getD false
  have hf (i : ℕ) (hi : i < k) : φ i < n ∨ n + C.size ≤ φ i := by
    cases h : g ⟨i,hi⟩ with
    | none => simp [φ, hi, h]
    | some a => simp [φ, hi, h]
  have hv (i : ℕ) (hi : i < k) : (List.ofFn y).getD (φ i) false = (List.ofFn x).getD i false := by
    cases h : g ⟨i,hi⟩ with
    | none => simp [φ, hi, h, x, List.getD_eq_getElem?_getD]
    | some a => simp [φ, hi, h, x, List.getD_eq_getElem?_getD]
  simpa only [List.length_ofFn] using reindex_eval C (List.ofFn x) (List.ofFn y) φ
    (by simpa only [List.length_ofFn] using hf) (by simpa only [List.length_ofFn] using hv)

theorem circuit_false_of_le {C : Circuit} (hm : Monotone2 C) {x y : List Bool} (hl : x.length = y.length)
    (hle : ∀ i, x.getD i false = true → y.getD i false = true) (hy : C.eval y = false) :
    C.eval x = false := by
  have rebuild (a : List Bool) : (List.ofFn fun i : Fin a.length => a.getD i false) = a := by
    apply List.ext_getElem <;> simp_all
  have h := Wt.wire_mono C hm x.length C.output (fun i => x.getD i false) (fun i => y.getD i false) hle
  unfold Wt.W at h
  rw [rebuild, hl, rebuild] at h
  cases hx : C.eval x with
  | false => rfl
  | true => exact Bool.noConfusion ((h hx).symm.trans hy)

abbrev passing {n : ℕ} (p : Equiv.Perm (Fin n)) (C : Circuit) :=
  (∀ a : Fin n, C.eval (List.ofFn fun i : Fin n => decide (i = a)) = false) ∧
  (∀ a b : Fin n, a ≠ b → C.eval (List.ofFn fun i : Fin n => decide (i = a ∨ i = b)) = table p a b)

abbrev testSize {n : ℕ} (p : Equiv.Perm (Fin n)) (c : ℕ) :=
  ∃ C : Circuit, Monotone2 C ∧ C.size ≤ c ∧ passing p C

theorem table_intertwine {k n : ℕ} (p : Equiv.Perm (Fin n)) (r : Equiv.Perm (Fin k)) (g : Fin k → Fin n)
    (hi : Function.Injective g) (hs : ∀ y, g (r y) = p (g y)) (a b : Fin k) :
    table p (g a) (g b) = table r a b := by
  simp only [table, ← hs, hi.eq_iff]

theorem test_restrict {k n c : ℕ} (p : Equiv.Perm (Fin n)) (r : Equiv.Perm (Fin k)) (g : Fin k → Fin n)
    (hi : Function.Injective g) (hs : ∀ y, g (r y) = p (g y)) (h : testSize p c) : testSize r c := by
  obtain ⟨C, hm, hsize, h1, h2⟩ := h
  let back (x : Fin n) : Option (Fin k) := if h : ∃ a, g a = x then some h.choose else none
  have back_eq (x : Fin n) (a : Fin k) : back x = some a ↔ x = g a := by
    unfold back
    split_ifs with h
    · simp only [Option.some.injEq]
      exact ⟨fun e => h.choose_spec.symm.trans (congrArg g e), fun e => hi (h.choose_spec.trans e)⟩
    · simp only [false_iff]
      exact fun e => h ⟨a,e.symm⟩
  obtain ⟨D, hd, hsz, he⟩ := reindex_optional C hm back
  refine ⟨D, hd, by omega, fun a => ?_, fun a b hab => ?_⟩
  · rw [he]
    refine Eq.trans ?_ (h1 (g a))
    congr 1
    apply congrArg List.ofFn
    funext x
    cases hx : back x with
    | none => simp [← back_eq, hx]
    | some y => simp [← back_eq, hx]
  · rw [he, ← table_intertwine p r g hi hs, ← h2 (g a) (g b) (hi.ne hab)]
    congr 1
    apply congrArg List.ofFn
    funext x
    cases hx : back x with
    | none => simp [← back_eq, hx]
    | some y => simp [← back_eq, hx]

theorem fixed_row {n : ℕ} (p : Equiv.Perm (Fin n)) {a : Fin n} (ha : p a = a) (b : Fin n) :
    table p a b = decide (a = b) := by
  apply decide_eq_decide.2
  rw [ha]
  exact ⟨fun h => h.elim id (fun e => (p.injective (e.trans ha.symm)).symm), Or.inl⟩

theorem table_symm {n : ℕ} (p : Equiv.Perm (Fin n)) (a b : Fin n) : table p a b = table p b a :=
  decide_eq_decide.2 ⟨Or.symm, Or.symm⟩

theorem test_extend {k n c : ℕ} (p : Equiv.Perm (Fin n)) (r : Equiv.Perm (Fin k)) (g : Fin k → Fin n)
    (hi : Function.Injective g) (hr : ∀ x, (∃ y, g y = x) ↔ p x ≠ x) (hs : ∀ y, g (r y) = p (g y))
    (hk : 0 < k) (h : testSize r c) : testSize p c := by
  obtain ⟨C, hm, hsize, h1, h2⟩ := h
  obtain ⟨D, hd, hsz, he⟩ := reindex_optional C hm (fun y => some (g y))
  simp only [Option.map_some, Option.getD_some] at he
  have hz : C.eval (List.ofFn fun _ : Fin k => false) = false :=
    circuit_false_of_le hm (by simp) (by intro i; simp [List.getD_eq_getElem?_getD, List.getElem?_ofFn])
      (h1 ⟨0,hk⟩)
  have miss {a : Fin n} (h : ¬ ∃ y, g y = a) (i : Fin k) : g i ≠ a := fun e => h ⟨i,e⟩
  refine ⟨D, hd, by omega, fun a => ?_, fun a b hab => ?_⟩
  · rw [he]
    by_cases ha : ∃ y, g y = a
    · obtain ⟨y, rfl⟩ := ha
      simpa only [hi.eq_iff] using h1 y
    · simpa only [miss ha, decide_false] using hz
  · rw [he]
    by_cases ha : ∃ y, g y = a
    · obtain ⟨y,rfl⟩ := ha
      by_cases hb : ∃ z, g z = b
      · obtain ⟨z,rfl⟩ := hb
        rw [table_intertwine p r g hi hs]
        simpa only [hi.eq_iff] using h2 y z (fun e => hab (congrArg g e))
      · have fix := not_ne_iff.mp (fun h => hb ((hr b).2 h))
        rw [table_symm, fixed_row p fix, decide_eq_false (Ne.symm hab)]
        simpa only [hi.eq_iff, miss hb, or_false] using h1 y
    · have fix := not_ne_iff.mp (fun h => ha ((hr a).2 h))
      rw [fixed_row p fix, decide_eq_false hab]
      by_cases hb : ∃ z, g z = b
      · obtain ⟨z,rfl⟩ := hb
        simpa only [hi.eq_iff, miss ha, false_or] using h1 z
      · simpa only [miss ha, miss hb, or_false, decide_false] using hz

def grid {n : ℕ} (x y : Fin n → Bool) := List.ofFn x ++ List.ofFn y

private theorem grid_left {n : ℕ} (x y : Fin n → Bool) (a : Fin n) :
    (grid x y).getD a false = x a := by
  unfold grid
  rw [List.getD_append _ _ _ _ (by simp)]
  simp

private theorem grid_right {n : ℕ} (x y : Fin n → Bool) (a : Fin n) :
    (grid x y).getD (n + a) false = y a := by
  unfold grid
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp

private theorem grid_le {n : ℕ} {x y X Y : Fin n → Bool}
    (h : ∀ i, x i = true → X i = true) (h' : ∀ i, y i = true → Y i = true) (i : ℕ) :
    (grid x y).getD i false = true → (grid X Y).getD i false = true := by
  by_cases h1 : i < n
  · simpa only [grid_left x y ⟨i,h1⟩, grid_left X Y ⟨i,h1⟩] using h ⟨i,h1⟩
  by_cases h2 : i < n+n
  · let a : Fin n := ⟨i-n, by omega⟩
    have e : i = n+a.val := by dsimp [a]; omega
    rw [e,grid_right,grid_right]
    exact h' a
  · rw [List.getD_eq_default _ _ (by simp [grid]; omega)]
    simp

theorem embed_grid {k n : ℕ} (g : Fin k → Fin n) (C : Circuit) (hm : Monotone2 C) :
    ∃ D : Circuit, Monotone2 D ∧ D.size = C.size ∧ ∀ x y : Fin n → Bool,
      D.eval (grid x y) = C.eval (grid (x ∘ g) (y ∘ g)) := by
  let φ (i : ℕ) := if h : i < k then (g ⟨i,h⟩).val else
    if h' : i-k < k then n + (g ⟨i-k,h'⟩).val else 0
  refine ⟨_, reindex_mono hm (k+k) (n+n) φ, reindex_size .., fun x y => ?_⟩
  have hφ (i : ℕ) (hi : i < k+k) : φ i < n+n := by
    unfold φ
    split_ifs with h h'
    · have := (g ⟨i,h⟩).isLt
      omega
    · have := (g ⟨i-k,h'⟩).isLt
      omega
    · omega
  have hv (i : ℕ) (hi : i < k+k) : (grid x y).getD (φ i) false = (grid (x ∘ g) (y ∘ g)).getD i false := by
    by_cases h : i < k
    · simp only [φ, h, dite_true, grid_left, grid_left (x ∘ g) (y ∘ g) ⟨i,h⟩, Function.comp_apply]
    · let a : Fin k := ⟨i-k, by omega⟩
      have e : i = k+a.val := by dsimp [a]; omega
      have e' : φ i = n + (g a).val := by simp [φ, h, show i-k < k by omega, a]
      rw [e', grid_right, e, grid_right]
      rfl
  apply (by simpa only [grid, List.length_append, List.length_ofFn] using
    reindex_eval C (grid (x ∘ g) (y ∘ g)) (grid x y) φ)
  · intro i hi
    exact Or.inl (hφ i hi)
  · exact hv

abbrev hot {n : ℕ} (a : Fin n) := fun i : Fin n => decide (i = a)

theorem moving_table {k n t : ℕ} (p : Equiv.Perm (Fin n)) (r : Equiv.Perm (Fin k)) (g : Fin k → Fin n)
    (hi : Function.Injective g) (hr : ∀ x, (∃ y, g y = x) ↔ p x ≠ x) (hs : ∀ y, g (r y) = p (g y))
    (h1 : ∀ y, r y ≠ y) (hk : 0 < k) (h : RepSizeAtMost (table r) t) :
    RepSizeAtMost (fun a b => table p a b && decide (p a ≠ a)) t := by
  obtain ⟨C, hm, hsz, hc⟩ := h
  obtain ⟨D, hd, hsize, he⟩ := embed_grid g C hm
  have rep (a b : Fin k) : C.eval (grid (hot a) (hot b)) = table r a b := hc a b
  have hdg (a : Fin k) : C.eval (grid (hot a) (hot a)) = false := by rw [rep]; simp [table,h1]
  have empty (a : Fin n) (ha : ¬ ∃ y, g y = a) : hot a ∘ g = fun _ => false := by
    funext i
    exact decide_eq_false fun e => ha ⟨i,e⟩
  have single (a : Fin k) : hot (g a) ∘ g = hot a := by funext i; simp [hot, hi.eq_iff]
  have vanish (a : Fin k) (x y : Fin k → Bool)
      (hx : ∀ i, x i = true → hot a i = true) (hy : ∀ i, y i = true → hot a i = true) :
      C.eval (grid x y) = false :=
    circuit_false_of_le hm (by simp [grid]) (grid_le hx hy) (hdg a)
  refine ⟨D, hd, by omega, fun a b => ?_⟩
  change D.eval (grid (hot a) (hot b)) = (table p a b && decide (p a ≠ a))
  rw [he]
  by_cases ha : ∃ y, g y = a
  · obtain ⟨u,rfl⟩ := ha
    have hu := (hr _).1 ⟨u,rfl⟩
    rw [decide_eq_true hu, Bool.and_true, single]
    by_cases hb : ∃ y, g y = b
    · obtain ⟨v,rfl⟩ := hb
      rw [single, rep, table_intertwine p r g hi hs]
    · have fix := not_ne_iff.mp (fun h => hb ((hr b).2 h))
      have ne : b ≠ g u := fun e => hb ⟨u,e.symm⟩
      rw [empty b hb, table_symm, fixed_row p fix, decide_eq_false ne]
      exact vanish u (hot u) (fun _ => false) (fun _ => id) (by simp)
  · have fix := not_ne_iff.mp (fun h => ha ((hr a).2 h))
    rw [decide_eq_false (not_not_intro fix), Bool.and_false, empty a ha]
    by_cases hb : ∃ y, g y = b
    · obtain ⟨v,rfl⟩ := hb
      rw [single]
      exact vanish v (fun _ => false) (hot v) (by simp) (fun _ => id)
    · rw [empty b hb]
      exact vanish ⟨0,hk⟩ (fun _ => false) (fun _ => false) (by simp) (by simp)

abbrev spot {n : ℕ} (i a b : Fin n) := decide (a = i ∧ b = i)

private theorem has_spot {n : ℕ} (i : Fin n) (gs : List Gate) :
    ∃ (g : Gate) (F : List Bool → Bool), g.op = GateOp.and ∧ g.inputs.length = 2 ∧
      Cyc.Has (n+n) (gs ++ [g]) F ∧ ∀ a b, F (oneEach a b) = spot i a b := by
  obtain ⟨g, hop, hl, hv⟩ := Cyc.has_gate GateOp.and _ Cyc.andOp
    (Cyc.has_in (n+n) i.val gs (by have := i.isLt; omega))
    (Cyc.has_in (n+n) (n+i.val) gs (by have := i.isLt; omega))
  refine ⟨g, _, hop, hl, hv, fun a b => ?_⟩
  simp only [Cyc.xval a b _ i.isLt, Cyc.yval a b _ i.isLt, spot, Bool.decide_and, ← Fin.ext_iff]
  simp only [eq_comm]

private theorem single_spot {n : ℕ} (i : Fin n) : RepSizeAtMost (spot i) 1 := by
  obtain ⟨g, F, hop, hl, hv, he⟩ := has_spot i []
  exact Cyc.build _ _ F (by simpa using And.intro (Or.inl hop : g.op = GateOp.and ∨ g.op = GateOp.or) hl)
    (by simp) hv he

theorem append_spot {n t : ℕ} (A : Fin n → Fin n → Bool) (i : Fin n)
    (htrue : ∃ a b, A a b = true) (h : RepSizeAtMost A t) :
    RepSizeAtMost (fun a b => A a b || spot i a b) (t+2) := by
  obtain ⟨C, hm, hsz, hc⟩ := h
  obtain ⟨a,b,hab⟩ := htrue
  have hout : C.output < n+n+C.gates.length := by
    by_contra! hh
    have hf := (hc a b).trans hab
    change (Cyc.run C.gates (oneEach a b)).getD C.output false = true at hf
    rw [List.getD_eq_default _ _ (by simpa [Cyc.run_len, oneEach] using hh)] at hf
    contradiction
  have old : Cyc.Has (n+n) C.gates C.eval := ⟨C.output, hout, fun _ _ => rfl⟩
  obtain ⟨g, F, hop, hl, hv, he⟩ := has_spot i C.gates
  obtain ⟨q, hq, hql, o, _, hval⟩ := Cyc.has_gate GateOp.or _ Cyc.orOp (Cyc.has_ext [g] old) hv
  refine ⟨⟨C.gates ++ [g] ++ [q], o⟩, ?_, ?_, fun a b => ?_⟩
  · intro z hz
    simp only [List.mem_append, List.mem_singleton] at hz
    rcases hz with (hz | rfl) | rfl
    · exact hm z hz
    · simp [hop,hl]
    · simp [hq,hql]
  · simpa only [Circuit.size, List.length_append, List.length_singleton] using Nat.add_le_add_right hsz 2
  · exact (hval _ (by simp [oneEach])).trans (by simp only [he, hc a b])

theorem add_diagonal {n t : ℕ} (A : Fin n → Fin n → Bool) (S : Finset (Fin n))
    (htrue : ∃ a b, A a b = true) (h : RepSizeAtMost A t) :
    RepSizeAtMost (fun a b => A a b || decide (a = b ∧ a ∈ S)) (t + 2*S.card) := by
  induction S using Finset.induction_on with
  | empty => simpa using h
  | @insert i S hi ih =>
    have ht : ∃ a b, (A a b || decide (a = b ∧ a ∈ S)) = true := by
      obtain ⟨a,b,hb⟩ := htrue
      exact ⟨a,b,by simp [hb]⟩
    have H := append_spot _ i ht ih
    have e (a b : Fin n) : ((A a b || decide (a = b ∧ a ∈ S)) || spot i a b) =
        (A a b || decide (a = b ∧ a ∈ insert i S)) := by
      by_cases hab : a = b
      · subst b
        by_cases hm : a ∈ S <;> by_cases he : a = i <;> simp [spot, hm, he]
      · have hn : ¬ (a = i ∧ b = i) := fun h => hab (h.1.trans h.2.symm)
        simp [spot,hn,hab]
    simpa only [e, Finset.card_insert_of_notMem hi, Nat.mul_succ, Nat.add_assoc] using H

theorem table_extend {k n t : ℕ} (p : Equiv.Perm (Fin n)) (r : Equiv.Perm (Fin k)) (g : Fin k → Fin n)
    (hi : Function.Injective g) (hr : ∀ x, (∃ y, g y = x) ↔ p x ≠ x) (hs : ∀ y, g (r y) = p (g y))
    (h1 : ∀ y, r y ≠ y) (hk : 0 < k) (h : RepSizeAtMost (table r) t) :
    RepSizeAtMost (table p) (t + 2*(fixed p).card) := by
  let y : Fin k := ⟨0,hk⟩
  have ht := moving_table p r g hi hr hs h1 hk h
  have hpos : (table p (g y) (p (g y)) && decide (p (g y) ≠ g y)) = true := by
    rw [decide_eq_true ((hr _).1 ⟨y,rfl⟩)]
    simp [table]
  have H := add_diagonal _ (fixed p) ⟨_,_,hpos⟩ ht
  have eq (a b : Fin n) : ((table p a b && decide (p a ≠ a)) || decide (a = b ∧ a ∈ fixed p)) = table p a b := by
    by_cases ha : p a = a
    · simp [fixed_row p ha, fixed, ha]
    · simp [fixed, ha]
  simpa only [eq] using H

theorem diagonal_table {n : ℕ} (h : 0 < n) :
    RepSizeAtMost (fun a b : Fin n => decide (a = b)) (2*n-1) := by
  let i : Fin n := ⟨0,h⟩
  let S := (Finset.univ : Finset (Fin n)).erase i
  have H := add_diagonal (spot i) S ⟨i,i,by simp [spot]⟩ (single_spot i)
  have hs : S.card = n-1 := by simp [S]
  have e (a b : Fin n) : (spot i a b || decide (a = b ∧ a ∈ S)) = decide (a = b) := by
    by_cases ha : a = i
    · subst a
      simp [spot, S, eq_comm]
    · simp [spot, S, ha]
  simpa only [e, hs, show 1+2*(n-1) = 2*n-1 by omega] using H

theorem table_rows {n : ℕ} (p : Equiv.Perm (Fin n)) (hn : n ≠ 1) (a : Fin n) :
    ∃ b a' : Fin n, table p a b = true ∧ table p a' b = false := by
  by_cases ha : p a = a
  · have hn2 : 1 < n := by have := a.isLt; omega
    have ex : ∃ b : Fin n, b ≠ a := by
      by_cases h : a.val = 0
      · exact ⟨⟨1,hn2⟩, fun e => by have := congrArg Fin.val e; simp [h] at this⟩
      · exact ⟨⟨0,by omega⟩, fun e => h (congrArg Fin.val e.symm)⟩
    obtain ⟨b,hb⟩ := ex
    exact ⟨a,b,by simp [table,ha],by rw [table_symm, fixed_row p ha, decide_eq_false hb.symm]⟩
  · exact ⟨p a,p a,by simp [table],by simp [table,p.injective.ne ha]⟩

theorem table_cols {n : ℕ} (p : Equiv.Perm (Fin n)) (hn : n ≠ 1) (b : Fin n) :
    ∃ a b' : Fin n, table p a b = true ∧ table p a b' = false := by
  obtain ⟨a,b',h1,h2⟩ := table_rows p hn b
  exact ⟨a,b',(table_symm p a b).trans h1,(table_symm p a b').trans h2⟩

theorem identity_test {n c : ℕ} (p : Equiv.Perm (Fin n)) (h : ∀ x, p x = x) : testSize p c := by
  let C : Circuit := ⟨[],n⟩
  have he (x : Fin n → Bool) : C.eval (List.ofFn x) = false :=
    List.getD_eq_default (n := n) (List.ofFn x) false (by simp)
  refine ⟨C, by simp [C,Monotone2], by simp [C,Circuit.size], fun a => he _, fun a b hab => ?_⟩
  rw [he, fixed_row p (h a), decide_eq_false hab]

abbrev unpaired (n : ℕ) (F : ℕ → ℕ) :=
  ((Finset.range (n+1)).filter (fun l => l % 2 = 1 ∧ 1 < l ∧ F l % 2 = 1)).card

abbrev oldUnpaired (k : ℕ) (F : ℕ → ℕ) :=
  ((Finset.range (k+1)).filter (fun l => l % 2 = 1 ∧ F l % 2 = 1)).card

theorem table_lower {n : ℕ} (p : Equiv.Perm (Fin n)) (hn : n ≠ 1) (s : ℕ)
    (h : RepSizeAtMost (table p) s) :
    5*n + unpaired n (fun l => freq p l) ≤ 2*s + 2 + (fourth p).card := by
  obtain ⟨k,g,r,hi,hr,hs,h1,hk,hq,hf⟩ := moving_perm p
  obtain ⟨hu,_⟩ := odd_transport r p (by omega) h1 hf
  change oldUnpaired k _ = unpaired n _ at hu
  have qbound : (fourth r).card ≤ k := by simpa using Finset.card_le_univ (fourth r)
  rcases Nat.eq_zero_or_pos k with hzero | hpos
  · have bound := odd_filter_le k (fun l => l % 2 = 1 ∧ freq r l % 2 = 1) (fun _ h => h.1)
    change oldUnpaired k _ ≤ k at bound
    have := Rs.reads_all _ (table_rows p hn) (table_cols p hn) s h
    omega
  · let y : Fin k := ⟨0,hpos⟩
    obtain ⟨t, ht, hcost⟩ := Rs.restrict_count _ g hi (table_rows p hn) (table_cols p hn)
      ⟨y, r y, by rw [table_intertwine p r g hi hs]; simp [table]⟩ s h
    have hrep : RepSizeAtMost (table r) t := by
      simpa only [table_intertwine p r g hi hs] using ht
    have hb := ((all_exact k r h1).1 t).1 hrep
    change 5*k + oldUnpaired k (fun l => freq r l) ≤ 2*t+2+(fourth r).card at hb
    rw [hu] at hb
    omega

theorem table_upper {n : ℕ} (p : Equiv.Perm (Fin n)) (s : ℕ)
    (h : 5*n + unpaired n (fun l => freq p l) ≤ 2*s + 2 + (fourth p).card) :
    RepSizeAtMost (table p) s := by
  obtain ⟨k,g,r,hi,hr,hs,h1,hk,hq,hf⟩ := moving_perm p
  obtain ⟨hu,_⟩ := odd_transport r p (by omega) h1 hf
  change oldUnpaired k _ = unpaired n _ at hu
  have qbound : (fourth r).card ≤ k := by simpa using Finset.card_le_univ (fourth r)
  rcases Nat.eq_zero_or_pos k with hzero | hpos
  · have fix (x : Fin n) : p x = x := by
      by_contra hne
      obtain ⟨y,_⟩ := (hr x).2 hne
      have := y.isLt
      omega
    rcases Nat.eq_zero_or_pos n with hn | hn
    · exact ⟨⟨[],0⟩,by simp [Monotone2],by simp [Circuit.size],fun a => by have := a.isLt; omega⟩
    · have e : table p = (fun a b => decide (a = b)) := by funext a b; exact fixed_row p (fix a) b
      rw [e]
      exact Cyc.repMono _ (diagonal_table hn) (by omega)
  · let t := s - 2*(fixed p).card
    have hb : 5*k + oldUnpaired k (fun l => freq r l) ≤ 2*t+2+(fourth r).card := by
      dsimp [t]
      omega
    have ht := ((all_exact k r h1).1 t).2 hb
    exact Cyc.repMono _ (table_extend p r g hi hr hs h1 hpos ht) (by dsimp [t]; omega)

theorem test_exact {n : ℕ} (p : Equiv.Perm (Fin n)) (c : ℕ) :
    testSize p c ↔ 3*n + ∑ l ∈ longOdds n, freq p l / l ≤ 2*c+2+(fourth p).card+2*(fixed p).card := by
  obtain ⟨k,g,r,hi,hr,hs,h1,hk,hq,hf⟩ := moving_perm p
  obtain ⟨_,ho⟩ := odd_transport r p (by omega) h1 hf
  have baseTest : testSize r c ↔ 3*k + ∑ l ∈ oddLens k, freq r l / l ≤ 2*c+2+(fourth r).card :=
    (all_exact k r h1).2.1 c
  constructor
  · intro h
    have := baseTest.1 (test_restrict p r g hi hs h)
    omega
  · intro h
    rcases Nat.eq_zero_or_pos k with hz | hpos
    · apply identity_test
      intro x
      by_contra hne
      obtain ⟨y,_⟩ := (hr x).2 hne
      have := y.isLt
      omega
    · exact test_extend p r g hi hr hs hpos (baseTest.2 (by omega))

theorem perm_exact (n : ℕ) (σ : Equiv.Perm (Fin n)) (hn : n ≠ 1) :
      (∀ s : ℕ, PEqualNP.Represents.RepSizeAtMost (fun u v : Fin n => decide (σ u = v ∨ σ v = u)) s ↔
        5 * n + ((Finset.range (n + 1)).filter (fun l : ℕ => l % 2 = 1 ∧ 1 < l ∧
          (Finset.univ.filter (fun x : Fin n => (σ ^ l) x = x ∧ ∀ i : ℕ, 0 < i → i < l → (σ ^ i) x ≠ x)).card % 2 = 1)).card
          ≤ 2 * s + 2 + (Finset.univ.filter (fun x : Fin n => σ (σ (σ (σ x))) = x)).card) ∧
      (∀ c : ℕ, (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ c ∧
          (∀ a : Fin n, C.eval (List.ofFn fun i : Fin n => decide (i = a)) = false) ∧
          (∀ a b : Fin n, a ≠ b → C.eval (List.ofFn fun i : Fin n => decide (i = a ∨ i = b)) =
            decide (σ a = b ∨ σ b = a))) ↔
        3 * n + ∑ l ∈ (Finset.range (n + 1)).filter (fun l : ℕ => l % 2 = 1 ∧ 1 < l),
          (Finset.univ.filter (fun x : Fin n => (σ ^ l) x = x ∧ ∀ i : ℕ, 0 < i → i < l → (σ ^ i) x ≠ x)).card / l
          ≤ 2 * c + 2 + (Finset.univ.filter (fun x : Fin n => σ (σ (σ (σ x))) = x)).card +
            2 * (Finset.univ.filter (fun x : Fin n => σ x = x)).card) ∧
      (∃ s : ℕ, PEqualNP.Represents.RepSizeAtMost (fun u v : Fin n => decide (σ u = v ∨ σ v = u)) s ∧
        ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C →
          (∀ a : Fin n, C.eval (List.ofFn fun i : Fin n => decide (i = a)) = false) →
          (∀ a b : Fin n, a ≠ b → C.eval (List.ofFn fun i : Fin n => decide (i = a ∨ i = b)) =
            decide (σ a = b ∨ σ b = a)) →
          s + ∑ l ∈ (Finset.range (n + 1)).filter (fun l : ℕ => l % 2 = 1 ∧ 1 < l),
            (Finset.univ.filter (fun x : Fin n => (σ ^ l) x = x ∧ ∀ i : ℕ, 0 < i → i < l → (σ ^ i) x ≠ x)).card / l / 2
            ≤ C.size + n + (Finset.univ.filter (fun x : Fin n => σ x = x)).card) := by
  let F := fun l => freq σ l
  let U := unpaired n F
  let H := ∑ l ∈ longOdds n, F l / l / 2
  let O := ∑ l ∈ longOdds n, F l / l
  let q := (fourth σ).card
  let f := (fixed σ).card
  have split : O = U + 2*H := by
    have h := count_split (longOdds n) F (fun l hl =>
      ⟨(Finset.mem_filter.1 hl).2.1,Cv.period_dvd σ l (by have := (Finset.mem_filter.1 hl).2.2; omega)⟩)
    simpa only [longOdds, Finset.filter_filter, and_assoc] using h
  have tab (s : ℕ) : RepSizeAtMost (table σ) s ↔ 5*n+U ≤ 2*s+2+q :=
    ⟨table_lower σ hn s,table_upper σ s⟩
  refine ⟨tab, test_exact σ, ?_⟩
  let s := (5*n+U-(q+1))/2
  refine ⟨s, (tab s).2 (by dsimp [s]; omega), ?_⟩
  intro C hm hsg hpr
  have ht : 3*n+O ≤ 2*C.size+2+q+2*f := (test_exact σ C.size).1 ⟨C,hm,le_rfl,hsg,hpr⟩
  change s+H ≤ C.size+n+f
  have hq : q ≤ n := by simpa [q] using Finset.card_le_univ (fourth σ)
  rcases Nat.eq_zero_or_pos n with hz | hp
  · have hH : H = 0 := by simp [H,longOdds,hz]
    have hU : U = 0 := by simp [U,unpaired,hz]
    dsimp [s]
    omega
  · dsimp [s]
    omega


open Classical in
theorem core :
    ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)), n ≠ 1 →
      (∀ s : ℕ, PEqualNP.Represents.RepSizeAtMost (fun u v : Fin n => decide (σ u = v ∨ σ v = u)) s ↔
        5 * n + ((Finset.range (n + 1)).filter (fun l : ℕ => l % 2 = 1 ∧ 1 < l ∧
          (Finset.univ.filter (fun x : Fin n => (σ ^ l) x = x ∧ ∀ i : ℕ, 0 < i → i < l → (σ ^ i) x ≠ x)).card % 2 = 1)).card
          ≤ 2 * s + 2 + (Finset.univ.filter (fun x : Fin n => σ (σ (σ (σ x))) = x)).card) ∧
      (∀ c : ℕ, (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ c ∧
          (∀ a : Fin n, C.eval (List.ofFn fun i : Fin n => decide (i = a)) = false) ∧
          (∀ a b : Fin n, a ≠ b → C.eval (List.ofFn fun i : Fin n => decide (i = a ∨ i = b)) =
            decide (σ a = b ∨ σ b = a))) ↔
        3 * n + ∑ l ∈ (Finset.range (n + 1)).filter (fun l : ℕ => l % 2 = 1 ∧ 1 < l),
          (Finset.univ.filter (fun x : Fin n => (σ ^ l) x = x ∧ ∀ i : ℕ, 0 < i → i < l → (σ ^ i) x ≠ x)).card / l
          ≤ 2 * c + 2 + (Finset.univ.filter (fun x : Fin n => σ (σ (σ (σ x))) = x)).card +
            2 * (Finset.univ.filter (fun x : Fin n => σ x = x)).card) ∧
      (∃ s : ℕ, PEqualNP.Represents.RepSizeAtMost (fun u v : Fin n => decide (σ u = v ∨ σ v = u)) s ∧
        ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C →
          (∀ a : Fin n, C.eval (List.ofFn fun i : Fin n => decide (i = a)) = false) →
          (∀ a b : Fin n, a ≠ b → C.eval (List.ofFn fun i : Fin n => decide (i = a ∨ i = b)) =
            decide (σ a = b ∨ σ b = a)) →
          s + ∑ l ∈ (Finset.range (n + 1)).filter (fun l : ℕ => l % 2 = 1 ∧ 1 < l),
            (Finset.univ.filter (fun x : Fin n => (σ ^ l) x = x ∧ ∀ i : ℕ, 0 < i → i < l → (σ ^ i) x ≠ x)).card / l / 2
            ≤ C.size + n + (Finset.univ.filter (fun x : Fin n => σ x = x)).card) :=
  fun n σ hn => PEqualNP.Outside.L_meta_148370.perm_exact n σ hn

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
theorem bridge_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (σ.cycleType.toFinset.filter (fun l => l % 2 = 1 ∧ σ.cycleType.count l % 2 = 1)).card =
    ((Finset.range (n + 1)).filter (fun l : ℕ => l % 2 = 1 ∧ 1 < l ∧
      (Finset.univ.filter (fun x : Fin n => (σ ^ l) x = x ∧ ∀ i : ℕ, 0 < i → i < l → (σ ^ i) x ≠ x)).card % 2 = 1)).card := by
  have key : ∀ l : ℕ, 2 ≤ l → (Finset.univ.filter (fun x : Fin n => (σ ^ l) x = x ∧
      ∀ i : ℕ, 0 < i → i < l → (σ ^ i) x ≠ x)).card = l * σ.cycleType.count l := by
    intro l h2
    have e : (Finset.univ.filter (fun x : Fin n => (σ ^ l) x = x ∧
        ∀ i : ℕ, 0 < i → i < l → (σ ^ i) x ≠ x)) =
        Finset.univ.filter (fun x : Fin n => Function.minimalPeriod σ x = l) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Odd.exact_period_iff σ x (by omega)
    rw [e]
    have pc := period_card σ l h2
    convert pc using 2
  congr 1
  ext l
  simp only [Finset.mem_filter, Finset.mem_range, Multiset.mem_toFinset]
  constructor
  · rintro ⟨hmem, hodd, hc⟩
    have h2 : 2 ≤ l := Equiv.Perm.two_le_of_mem_cycleType hmem
    have hle : l ≤ n := by
      have a := Equiv.Perm.le_card_support_of_mem_cycleType hmem
      have b := Finset.card_le_univ σ.support
      rw [Fintype.card_fin] at b
      omega
    refine ⟨by omega, hodd, by omega, ?_⟩
    rw [key l h2, Nat.mul_mod, hodd, hc]
  · rintro ⟨_, hodd, h1l, hc⟩
    have h2 : 2 ≤ l := by omega
    rw [key l h2, Nat.mul_mod, hodd] at hc
    have hcount : σ.cycleType.count l % 2 = 1 := by omega
    exact ⟨Multiset.count_pos.mp (by omega), hodd, hcount⟩

end PEqualNP.Outside.L_meta_148370

theorem PEqualNP.Outside.L_meta_148370 :
    ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)), n ≠ 1 →
  ∀ s : ℕ, PEqualNP.Represents.RepSizeAtMost (fun u v : Fin n => decide (σ u = v ∨ σ v = u)) s ↔
    5 * n + (σ.cycleType.toFinset.filter (fun l => l % 2 = 1 ∧ σ.cycleType.count l % 2 = 1)).card
      ≤ 2 * s + 2 + (Finset.univ.filter (fun a : Fin n => σ (σ (σ (σ a))) = a)).card := by
  intro n σ hn s
  have key := (PEqualNP.Outside.L_meta_148370.core n σ hn).1 s
  rw [PEqualNP.Outside.L_meta_148370.bridge_eq σ]
  exact key
