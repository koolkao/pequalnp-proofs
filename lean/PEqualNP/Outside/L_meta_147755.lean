import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147755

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

inductive Reach (m : ℕ) (D : BDag) : ℕ → ℕ → Prop
  | refl (w : ℕ) : Reach m D w w
  | step {a w : ℕ} (j : ℕ) (hj : j < D.length) (hor : (D[j]).1 = false)
      (hrd : (D[j]).2.1 = w ∨ (D[j]).2.2 = w) (h : Reach m D a w) : Reach m D a (m + j)

theorem reach_le {m : ℕ} {D : BDag} (hWF : WellFormed m D) {a x : ℕ} (h : Reach m D a x) :
    a ≤ x := by
  induction h with
  | refl => exact le_rfl
  | step j hj hor hrd h' ih =>
    obtain ⟨h1, h2, _⟩ := hWF j hj
    rcases hrd with e | e <;> omega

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

def inp (n : ℕ) (f : ℕ → Bool) : List Bool := (List.range (n)).map f

theorem inp_len (n : ℕ) (f : ℕ → Bool) : (inp n f).length = n := by simp [inp]

theorem inp_get (n : ℕ) (f : ℕ → Bool) (i : ℕ) :
    (inp n f).getD i false = (decide (i < n) && f i) := by
  unfold inp
  by_cases h : i < n
  · simp [List.getD_eq_getElem?_getD, h]
  · rw [List.getD_eq_default _ _ (by simp; omega)]
    simp [h]

theorem one_len {n m : ℕ} (u : Fin n) (v : Fin m) : (oneEach u v).length = n + m := by simp [oneEach]

theorem one_get {n m : ℕ} (u : Fin n) (v : Fin m) (i : ℕ) :
    (oneEach u v).getD i false = decide (i = u.val ∨ i = n + v.val) := by
  have hu := u.isLt
  have hv := v.isLt
  by_cases h1 : i < n
  · rw [xval u v i h1]
    have : i ≠ n + v.val := by omega
    simp [this]
  · by_cases h2 : i < n + m
    · obtain ⟨b, rfl⟩ : ∃ b, i = n + b := ⟨i - n, by omega⟩
      rw [yval u v b (by omega)]
      have : n + b ≠ u.val := by omega
      simp [this]
    · rw [List.getD_eq_default _ _ (by rw [one_len]; omega)]
      have e1 : i ≠ u.val := by omega
      have e2 : i ≠ n + v.val := by omega
      simp [e1, e2]

def RepD {n m : ℕ} (A : Fin n → Fin m → Bool) (D : BDag) (out : ℕ) : Prop :=
  WellFormed (n + m) D ∧ out < n + m + D.length ∧ ∀ u v, vl D (oneEach u v) out = A u v

theorem fan_one (D : BDag) (w j : ℕ) (hj : j < D.length)
    (h : (D[j]).2.1 = w ∨ (D[j]).2.2 = w) : 1 ≤ fanout D w := by
  unfold fanout
  apply Finset.card_pos.mpr
  refine ⟨j, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_range, hj, ↓reduceDIte, true_and]
  exact h

def IsMin {n m : ℕ} (A : Fin n → Fin m → Bool) (D : BDag) (out : ℕ) : Prop :=
  RepD A D out ∧ ∀ D' out', RepD A D' out' → D.length ≤ D'.length

theorem minLive {n m : ℕ} {A : Fin n → Fin m → Bool} {D : BDag} {out : ℕ} (hM : IsMin A D out)
    (j : ℕ) (hj : j < D.length) (hne : n + m + j ≠ out) : 1 ≤ fanout D (n + m + j) := by
  by_contra h0
  have hdead : fanout D (n + m + j) = 0 := by omega
  obtain ⟨⟨hWF, hlt, hrep⟩, hmin⟩ := hM
  obtain ⟨hWF', hlen', hev'⟩ := eraseGate_spec (n + m) D hWF j hj hdead
  have hR' : RepD A (eraseGate (n + m) D j) (shiftW (n + m + j) out) := by
    refine ⟨hWF', ?_, fun u v => ?_⟩
    · rw [hlen']; simp only [shiftW]; split_ifs <;> omega
    · have := hev' (oneEach u v) (one_len u v) out hlt hne.symm
      unfold vl
      rw [this]
      exact hrep u v
  have := hmin _ _ hR'
  omega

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

theorem proj_inj : Function.Injective Proj := by
  intro a b h
  have eq := congrFun h (pt a)
  simpa [pt,eq_comm] using eq

def PT {n : ℕ} (E : Fin n → Fin n → Prop) (f : Fn) : Prop :=
  (∀ a : Fin n, f (pt a) = false) ∧
    ∀ a b : Fin n, a ≠ b → (f (pr a b) = true ↔ E a b)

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

theorem slot_bound {n} {E : Fin n → Fin n → Prop} {L : List Ent} {c : Ent}
    (hr : Red L) (hc : c ∈ L) (hf : PT E c.1) (ht : Tight c.1 L)
    (hi : ∀ a, ¬ E a a) (hn : ∀ a, ∃ p, E a p) : n ≤ L.length + 1 := by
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
      rw [hf.1,(hf.2 a p hap).2 hp] at eq
      contradiction
    · obtain ⟨e,he,rfl⟩ := memF h
      exact used ht hr.1 hc he (fun eq => (Finset.mem_erase.mp h).1 (congrArg Prod.fst eq))
  have lower : R.card ≤ ∑ f ∈ R, count f := by
    calc
      R.card = ∑ _f ∈ R, 1 := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro f h
        obtain ⟨e,he,hh⟩ := reader f h
        exact Finset.card_pos.mpr ⟨e,by simp [D,he,hh]⟩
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

theorem graph_lower_weak (n : ℕ) (E : Fin n → Fin n → Prop)
    (hi : ∀ a, ¬ E a a) (hn : ∀ a, ∃ p, E a p)
    (C : Circuit) (hm : Monotone2 C)
    (h1 : ∀ a : Fin n, C.eval (List.ofFn fun i : Fin n => decide (i = a)) = false)
    (hp : ∀ a b : Fin n, a ≠ b → (C.eval (List.ofFn fun i : Fin n => decide (i = a ∨ i = b)) = true ↔ E a b)) :
    n ≤ C.size + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact Nat.zero_le _
  let f := W C n C.output
  have test : PT E f := by
    constructor
    · intro a
      simpa [f,W,pt,Circuit.eval,Fin.ext_iff] using h1 a
    · intro a b h
      simpa [f,W,pr,Circuit.eval,Fin.ext_iff] using hp a b h
  have hnt : ¬ Triv f := by
    let a : Fin n := ⟨0,hpos⟩
    obtain ⟨p,hp⟩ := hn a
    have hap : a ≠ p := by rintro rfl; exact hi a hp
    have on := (test.2 a p hap).2 hp
    rintro (⟨b,hb⟩ | ⟨i,he⟩)
    · have off := test.1 a
      rw [hb] at on off
      exact Bool.false_ne_true (off.symm.trans on)
    · rw [he] at on
      rcases of_decide_eq_true on with h | h
      · have off := test.1 a
        simp [he,pt,h] at off
      · have off := test.1 p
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
  have hf : PT E c.1 := he ▸ test
  have lb := slot_bound hr hc hf (he ▸ ht) hi hn
  change n ≤ C.gates.length + 1
  omega

def squareWire (k t : ℕ) := 4 * k + (3 * t + 2)

def accWire (k t : ℕ) :=
  if t = 0 then squareWire k 0 else 4 * k + (3 * k + (t - 1))

def squareGate (k t s : ℕ) : Gate :=
  let a := 4 * t
  let n := 4 * k + 3 * t
  if s = 0 then ⟨.or, [a, a + 2]⟩
  else if s = 1 then ⟨.or, [a + 1, a + 3]⟩
  else ⟨.and, [n, n + 1]⟩

def gateAt (k p : ℕ) : Gate :=
  if p < 3 * k then squareGate k (p / 3) (p % 3)
  else
    let j := p - 3 * k
    ⟨.or, [accWire k j, squareWire k (j + 1)]⟩

def squares (k : ℕ) : Circuit :=
  ⟨(List.range (4 * k - 1)).map (gateAt k), accWire k (k - 1)⟩

theorem squares_mono (k : ℕ) : Monotone2 (squares k) := by
  intro g hg
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hg
  unfold gateAt
  split
  · unfold squareGate
    dsimp only
    split
    · simp
    · split <;> simp
  · simp

theorem binary_value {k p a b : ℕ} {op : GateOp} (hp : p < 4 * k - 1)
    (hg : gateAt k p = ⟨op, [a, b]⟩)
    (ha : a < 4 * k + p) (hb : b < 4 * k + p) (y : ℕ → Bool) :
    W (squares k) (4 * k) (4 * k + p) y =
      op.eval [W (squares k) (4 * k) a y, W (squares k) (4 * k) b y] := by
  have h : (squares k).gates[p]? = some (gateAt k p) := by
    simp [squares, hp]
  rw [hg] at h
  simpa [W, ha, hb] using gate_value (squares k) (fun i : Fin (4 * k) => y i) p _ h

def squareValue (y : ℕ → Bool) (t : ℕ) : Bool :=
  (y (4 * t) || y (4 * t + 2)) && (y (4 * t + 1) || y (4 * t + 3))

theorem square_value {k t : ℕ} (ht : t < k) (y : ℕ → Bool) :
    W (squares k) (4 * k) (squareWire k t) y = squareValue y t := by
  let w := W (squares k) (4 * k)
  have idx (s : ℕ) (hs : s < 3) :
      gateAt k (3 * t + s) = squareGate k t s := by
    have h : 3 * t + s < 3 * k := by omega
    simp only [gateAt, h, ↓reduceIte]
    congr 1 <;> omega
  have val (s : ℕ) (hs : s < 3) (op : GateOp) (a b : ℕ)
      (h : squareGate k t s = ⟨op, [a, b]⟩)
      (ha : a < 4 * k + (3 * t + s)) (hb : b < 4 * k + (3 * t + s)) :
      w (4 * k + (3 * t + s)) y = op.eval [w a y, w b y] :=
    binary_value (by omega) ((idx s hs).trans h) ha hb y
  have he := val 0 (by decide) .or (4 * t) (4 * t + 2) rfl (by omega) (by omega)
  have ho := val 1 (by decide) .or (4 * t + 1) (4 * t + 3) rfl (by omega) (by omega)
  have hb := val 2 (by decide) .and (4 * k + 3 * t) (4 * k + 3 * t + 1) rfl
    (by omega) (by omega)
  change w (4 * k + (3 * t + 2)) y = _
  simp only [Nat.add_assoc, Nat.add_zero, GateOp.eval, List.any_cons, List.all_cons,
    List.any_nil, List.all_nil, id_eq, Bool.or_false, Bool.and_true] at he ho hb
  rw [hb, he, ho]
  have input (i : ℕ) (hi : i < 4 * k) : w i y = y i :=
    congrFun (W_input _ _ _ hi) y
  rw [input _ (by omega), input _ (by omega), input _ (by omega), input _ (by omega)]
  rfl

theorem acc_value {k t : ℕ} (ht : t < k) (y : ℕ → Bool) :
    W (squares k) (4 * k) (accWire k t) y = true ↔
      ∃ s ≤ t, squareValue y s = true := by
  induction t with
  | zero => simp [accWire, square_value ht]
  | succ t ih =>
    have h : gateAt k (3 * k + t) = ⟨.or, [accWire k t, squareWire k (t + 1)]⟩ := by
      simp [gateAt]
    have ha : accWire k t < 4 * k + (3 * k + t) := by
      unfold accWire squareWire
      split <;> omega
    have hb : squareWire k (t + 1) < 4 * k + (3 * k + t) := by
      unfold squareWire
      omega
    have hv := binary_value (by omega) h ha hb y
    simp only [accWire, Nat.succ_ne_zero, ite_false, Nat.add_one_sub_one] at ⊢
    rw [hv, square_value ht]
    simp only [GateOp.eval, List.any_cons, List.any_nil, id_eq, Bool.or_false,
      Bool.or_eq_true, ih (by omega)]
    constructor
    · rintro (⟨s, hs, hv'⟩ | hv')
      · exact ⟨s, by omega, hv'⟩
      · exact ⟨t + 1, le_rfl, hv'⟩
    · rintro ⟨s, hs, hv'⟩
      by_cases hst : s ≤ t
      · exact Or.inl ⟨s, hst, hv'⟩
      · obtain rfl : s = t + 1 := by omega
        exact Or.inr hv'

def Adj (a b : ℕ) : Prop :=
  a / 4 = b / 4 ∧ (b % 4 = (a % 4 + 1) % 4 ∨ a % 4 = (b % 4 + 1) % 4)

theorem square_single (a t : ℕ) : squareValue (pt a) t ≠ true := by
  intro h
  simp only [squareValue, pt, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  omega

theorem square_pair (a b t : ℕ) :
    squareValue (pr a b) t = true ↔ a / 4 = t ∧ Adj a b := by
  simp only [squareValue, pr, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Adj]
  omega

theorem test_upper (k : ℕ) : ∃ C : Circuit, Monotone2 C ∧ C.size ≤ 4 * k - 1 ∧
    (∀ a : Fin (4 * k), C.eval (List.ofFn fun i : Fin (4 * k) => decide (i = a)) = false) ∧
    (∀ a b : Fin (4 * k), a ≠ b →
      C.eval (List.ofFn fun i : Fin (4 * k) => decide (i = a ∨ i = b)) =
        decide (a.val / 4 = b.val / 4 ∧
          (b.val % 4 = (a.val % 4 + 1) % 4 ∨ a.val % 4 = (b.val % 4 + 1) % 4))) := by
  refine ⟨squares k, squares_mono k, by simp [squares, Circuit.size], ?_, ?_⟩
  · intro a
    have ha := a.isLt
    have off : W (squares k) (4 * k) (accWire k (k - 1)) (pt a) = false := by
      cases h : W (squares k) (4 * k) (accWire k (k - 1)) (pt a)
      · rfl
      · obtain ⟨s, _, hs⟩ := (acc_value (by omega) _).mp h
        exact (square_single a s hs).elim
    simpa only [W, pt, squares, Circuit.eval, Fin.ext_iff] using off
  · intro a b _
    have ha := a.isLt
    have pair : W (squares k) (4 * k) (accWire k (k - 1)) (pr a b) = true ↔ Adj a b := by
      rw [acc_value (by omega)]
      constructor
      · rintro ⟨s, _, hs⟩
        exact ((square_pair a b s).mp hs).2
      · intro hab
        exact ⟨a.val / 4, by omega, (square_pair _ _ _).mpr ⟨rfl, hab⟩⟩
    apply Bool.eq_iff_iff.mpr
    simpa only [W, pr, squares, Circuit.eval, Fin.ext_iff, decide_eq_true_eq, Adj] using pair

theorem adj_irrefl (a : ℕ) : ¬ Adj a a := by unfold Adj; omega

theorem adj_neighbor {k : ℕ} (a : Fin (4 * k)) : ∃ p : Fin (4 * k), Adj a p := by
  have ha := a.isLt
  refine ⟨⟨4 * (a.val / 4) + (a.val % 4 + 1) % 4, by omega⟩, ?_⟩
  unfold Adj
  dsimp only
  omega

theorem test_exact :
    ∀ k c : ℕ,
      ((∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧
        C.size ≤ c ∧
        (∀ a : Fin (4 * k), C.eval (List.ofFn fun i : Fin (4 * k) => decide (i = a)) = false) ∧
        (∀ a b : Fin (4 * k), a ≠ b → C.eval (List.ofFn fun i : Fin (4 * k) => decide (i = a ∨ i = b)) =
          decide (a.val / 4 = b.val / 4 ∧
            (b.val % 4 = (a.val % 4 + 1) % 4 ∨ a.val % 4 = (b.val % 4 + 1) % 4)))) ↔
        4 * k ≤ c + 1) := by
  intro k c
  constructor
  · rintro ⟨C, hm, hs, h1, h2⟩
    have lb := graph_lower_weak (4 * k)
      (fun a b => Adj a b)
      (fun a => adj_irrefl a)
      adj_neighbor C hm h1 (by
        intro a b hab
        rw [h2 a b hab, decide_eq_true_eq]
        rfl)
    omega
  · intro h
    obtain ⟨C, hm, hs, h1, h2⟩ := test_upper k
    exact ⟨C, hm, by omega, h1, h2⟩

open PEqualNP.Represents
open Cyc

theorem read_of_pair {l : ℕ} {D : BDag} (hwf : WellFormed l D)
    {a b out : ℕ} (hout : out < l + D.length) (hne : a ≠ out)
    (x z : List Bool) (hx : x.length = l) (hz : z.length = l)
    (hpair : ∀ i, x.getD i false = decide (i = a ∨ i = b))
    (hb : z.getD b false = true)
    (hon : vl D x out = true) (hoff : vl D z out = false) : 1 ≤ fanout D a := by
  let y := inp l (fun i => decide (i = b))
  have hy : y.length = l := inp_len _ _
  have hget (i : ℕ) : y.getD i false = (decide (i < l) && decide (i = b)) :=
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
  have track {w : ℕ} (hr : Reach l D a w) : w = a ∨ 1 ≤ fanout D a := by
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

theorem minimal_table_bound {n m : ℕ} {A : Fin n → Fin m → Bool}
    (hr : ∀ u : Fin n, ∃ v : Fin m, A u v = true ∧ ∃ u' : Fin n, A u' v = false)
    (hc : ∀ v : Fin m, ∃ u : Fin n, A u v = true ∧ ∃ v' : Fin m, A u v' = false)
    {D : BDag} {out : ℕ} (hmin : IsMin A D out) : n + m ≤ D.length + 1 := by
  obtain ⟨hwf, hout, hrep⟩ := hmin.1
  have hpos : ∀ w, w < n + m + D.length → w ≠ out → 1 ≤ fanout D w := by
    intro w hw hne
    by_cases hrow : w < n
    · let u : Fin n := ⟨w, hrow⟩
      obtain ⟨v, hv, u', hu'⟩ := hr u
      exact read_of_pair hwf hout hne (oneEach u v) (oneEach u' v)
        (one_len _ _) (one_len _ _) (one_get u v)
        (by rw [one_get]; simp) ((hrep u v).trans hv) ((hrep u' v).trans hu')
    by_cases hcol : w < n + m
    · let v : Fin m := ⟨w - n, by omega⟩
      have he : n + v.val = w := by dsimp [v]; omega
      obtain ⟨u, hu, v', hv'⟩ := hc v
      exact read_of_pair (b := u.val) hwf hout hne (oneEach u v) (oneEach u v')
        (one_len _ _) (one_len _ _) (fun i => by rw [one_get, he]; simp only [or_comm])
        (by rw [one_get]; simp) ((hrep u v).trans hu) ((hrep u v').trans hv')
    · obtain ⟨j, rfl⟩ : ∃ j, w = n + m + j := ⟨w - (n + m), by omega⟩
      exact minLive hmin j (by omega) hne
  have := fanBound hwf hout hpos
  omega

theorem rep_reads_all {n m : ℕ} (A : Fin n → Fin m → Bool)
    (hr : ∀ u : Fin n, ∃ v : Fin m, A u v = true ∧ ∃ u' : Fin n, A u' v = false)
    (hc : ∀ v : Fin m, ∃ u : Fin n, A u v = true ∧ ∃ v' : Fin m, A u v' = false)
    (s : ℕ) (h : RepSizeAtMost A s) : n + m ≤ s + 1 := by
  classical
  by_cases hn : n = 0
  · by_cases hm : m = 0
    · omega
    · obtain ⟨u, _⟩ := hc ⟨0, by omega⟩
      have := u.isLt
      omega
  obtain ⟨C, hmono, hsz, hrepC⟩ := h
  obtain ⟨D, r, hwf, hDle, hrok, hev⟩ := compile_monotone2 (n + m) C hmono
  have hval : ∀ u v, evalRef (evalBDag D (oneEach u v)) r = A u v := by
    intro u v
    rw [hev _ (one_len u v)]
    exact hrepC u v
  let u : Fin n := ⟨0, by omega⟩
  obtain ⟨v, hv, u', hu'⟩ := hr u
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
    have := minimal_table_bound hr hc hmin
    have := hmin.2 D out hR
    have : C.gates.length ≤ s := hsz
    omega

def cycleTable (k : ℕ) (u v : Fin (4 * k)) : Bool :=
  decide (u.val / 4 = v.val / 4 ∧
    (v.val % 4 = (u.val % 4 + 1) % 4 ∨ u.val % 4 = (v.val % 4 + 1) % 4))

theorem cycleTable_symm (k : ℕ) (u v : Fin (4 * k)) : cycleTable k u v = cycleTable k v u := by
  apply Bool.eq_iff_iff.mpr
  simp only [cycleTable, decide_eq_true_eq]
  constructor <;> rintro ⟨hblock, hedge⟩ <;> exact ⟨hblock.symm, hedge.symm⟩

theorem cycleTable_diag (k : ℕ) (u : Fin (4 * k)) : cycleTable k u u = false := by
  exact decide_eq_false (adj_irrefl u)

theorem table_exact (k s : ℕ) : RepSizeAtMost (cycleTable k) s ↔ 8 * k ≤ s + 1 := by
  constructor
  · intro h
    have row (u : Fin (4 * k)) : ∃ v, cycleTable k u v = true ∧ ∃ u', cycleTable k u' v = false := by
      obtain ⟨v, hv⟩ := adj_neighbor u
      exact ⟨v, decide_eq_true hv, v, cycleTable_diag k v⟩
    have col (v : Fin (4 * k)) : ∃ u, cycleTable k u v = true ∧ ∃ v', cycleTable k u v' = false := by
      obtain ⟨u, hu, _⟩ := row v
      exact ⟨u, (cycleTable_symm k u v).trans hu, u, cycleTable_diag k u⟩
    have := rep_reads_all (cycleTable k) row col s h
    omega
  · intro hs
    have h := Cov.cover (4 * k) (4 * k - 1) (cycleTable k) (Equiv.refl _)
      (cycleTable_symm k) (cycleTable_diag k) (test_upper k)
    exact repMono (cycleTable k) h (by omega)

theorem core :
    ∀ k : ℕ,
      (∀ s : ℕ, PEqualNP.Represents.RepSizeAtMost (fun u v : Fin (4 * k) =>
          decide (u.val / 4 = v.val / 4 ∧
            (v.val % 4 = (u.val % 4 + 1) % 4 ∨ u.val % 4 = (v.val % 4 + 1) % 4))) s ↔ 8 * k ≤ s + 1) ∧
      (∀ c : ℕ, (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧
        C.size ≤ c ∧
        (∀ a : Fin (4 * k), C.eval (List.ofFn fun i : Fin (4 * k) => decide (i = a)) = false) ∧
        (∀ a b : Fin (4 * k), a ≠ b → C.eval (List.ofFn fun i : Fin (4 * k) => decide (i = a ∨ i = b)) =
          decide (a.val / 4 = b.val / 4 ∧
            (b.val % 4 = (a.val % 4 + 1) % 4 ∨ a.val % 4 = (b.val % 4 + 1) % 4)))) ↔
        4 * k ≤ c + 1) ∧
      (1 ≤ k → ∃ s : ℕ, PEqualNP.Represents.RepSizeAtMost (fun u v : Fin (4 * k) =>
          decide (u.val / 4 = v.val / 4 ∧
            (v.val % 4 = (u.val % 4 + 1) % 4 ∨ u.val % 4 = (v.val % 4 + 1) % 4))) s ∧
        (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C →
          (∀ a : Fin (4 * k), C.eval (List.ofFn fun i : Fin (4 * k) => decide (i = a)) = false) →
          (∀ a b : Fin (4 * k), a ≠ b → C.eval (List.ofFn fun i : Fin (4 * k) => decide (i = a ∨ i = b)) =
            decide (a.val / 4 = b.val / 4 ∧
              (b.val % 4 = (a.val % 4 + 1) % 4 ∨ a.val % 4 = (b.val % 4 + 1) % 4))) →
          s ≤ C.size + 4 * k) ∧
        ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧
          (∀ a : Fin (4 * k), C.eval (List.ofFn fun i : Fin (4 * k) => decide (i = a)) = false) ∧
          (∀ a b : Fin (4 * k), a ≠ b → C.eval (List.ofFn fun i : Fin (4 * k) => decide (i = a ∨ i = b)) =
            decide (a.val / 4 = b.val / 4 ∧
              (b.val % 4 = (a.val % 4 + 1) % 4 ∨ a.val % 4 = (b.val % 4 + 1) % 4))) ∧
          C.size + 4 * k = s) := by
  intro k
  refine ⟨PEqualNP.Outside.L_meta_147755.table_exact k, PEqualNP.Outside.L_meta_147755.test_exact k, ?_⟩
  intro hk
  refine ⟨8 * k - 1, (PEqualNP.Outside.L_meta_147755.table_exact k _).mpr (by omega), ?_, ?_⟩
  · intro C hm hsingle hpair
    have := (PEqualNP.Outside.L_meta_147755.test_exact k C.size).mp ⟨C, hm, le_rfl, hsingle, hpair⟩
    omega
  · obtain ⟨C, hm, hsize, hsingle, hpair⟩ := PEqualNP.Outside.L_meta_147755.test_upper k
    have := (PEqualNP.Outside.L_meta_147755.test_exact k C.size).mp ⟨C, hm, le_rfl, hsingle, hpair⟩
    exact ⟨C, hm, hsingle, hpair, by omega⟩

end PEqualNP.Outside.L_meta_147755

theorem PEqualNP.Outside.L_meta_147755 :
    ∀ k : ℕ, 1 ≤ k →
  (∀ s : ℕ, PEqualNP.Represents.RepSizeAtMost
      (fun u v : Fin (4 * k) => decide (u.val / 4 = v.val / 4 ∧
        (v.val % 4 = (u.val % 4 + 1) % 4 ∨ u.val % 4 = (v.val % 4 + 1) % 4))) s ↔ 8 * k ≤ s + 1) ∧
  (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C →
    (∀ a : Fin (4 * k), C.eval (List.ofFn fun i : Fin (4 * k) => decide (i = a)) = false) →
    (∀ a b : Fin (4 * k), a ≠ b →
      C.eval (List.ofFn fun i : Fin (4 * k) => decide (i = a ∨ i = b)) =
        decide (a.val / 4 = b.val / 4 ∧
          (b.val % 4 = (a.val % 4 + 1) % 4 ∨ a.val % 4 = (b.val % 4 + 1) % 4))) →
    4 * k ≤ C.size + 1) ∧
  (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size + 1 = 4 * k ∧
    (∀ a : Fin (4 * k), C.eval (List.ofFn fun i : Fin (4 * k) => decide (i = a)) = false) ∧
    (∀ a b : Fin (4 * k), a ≠ b →
      C.eval (List.ofFn fun i : Fin (4 * k) => decide (i = a ∨ i = b)) =
        decide (a.val / 4 = b.val / 4 ∧
          (b.val % 4 = (a.val % 4 + 1) % 4 ∨ a.val % 4 = (b.val % 4 + 1) % 4)))) := by
  intro k hk
  have T := PEqualNP.Outside.L_meta_147755.core k
  have lower : ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C →
      (∀ a : Fin (4 * k), C.eval (List.ofFn fun i : Fin (4 * k) => decide (i = a)) = false) →
      (∀ a b : Fin (4 * k), a ≠ b →
        C.eval (List.ofFn fun i : Fin (4 * k) => decide (i = a ∨ i = b)) =
          decide (a.val / 4 = b.val / 4 ∧
            (b.val % 4 = (a.val % 4 + 1) % 4 ∨ a.val % 4 = (b.val % 4 + 1) % 4))) →
      4 * k ≤ C.size + 1 := by
    intro C hC hsg hpair
    exact (T.2.1 C.size).mp ⟨C, hC, Nat.le_refl _, hsg, hpair⟩
  refine ⟨T.1, lower, ?_⟩
  obtain ⟨C, hC, hsize, hsg, hpair⟩ := (T.2.1 (4 * k - 1)).mpr (by omega)
  have hlow := lower C hC hsg hpair
  exact ⟨C, hC, by omega, hsg, hpair⟩
