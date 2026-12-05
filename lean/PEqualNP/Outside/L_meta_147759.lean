import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147759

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

theorem andOp : ∀ a b : Bool, GateOp.and.eval [a, b] = (a && b) := by
  intro a b; simp [GateOp.eval]

theorem orOp : ∀ a b : Bool, GateOp.or.eval [a, b] = (a || b) := by
  intro a b; simp [GateOp.eval]

theorem getD_get (D : BDag) (j : ℕ) (hj : j < D.length) : D.getD j (false, 0, 0) = D[j] := by
  simp [List.getD_eq_getElem?_getD, hj]

end Cyc

namespace Rs

open Cyc PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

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

theorem allLive {n m : ℕ} {A : Fin n → Fin m → Bool}
    (hr : ∀ u : Fin n, ∃ (v : Fin m) (u' : Fin n), A u v = true ∧ A u' v = false)
    (hc : ∀ v : Fin m, ∃ (u : Fin n) (v' : Fin m), A u v = true ∧ A u v' = false)
    {D : BDag} {out : ℕ} (hmin : IsMin A D out) :
    ∀ w, w < n + m + D.length → w ≠ out → 1 ≤ fanout D w := by
  obtain ⟨hwf, hout, hrep⟩ := hmin.1
  intro w hw hne
  by_cases hrow : w < n
  · let u : Fin n := ⟨w, hrow⟩
    obtain ⟨v, u', hv, hu'⟩ := hr u
    exact read_of_pair hwf hout hne (oneEach u v) (oneEach u' v)
      (one_len _ _) (one_len _ _) (one_get u v)
      (by rw [one_get]; simp) ((hrep u v).trans hv) ((hrep u' v).trans hu')
  by_cases hcol : w < n + m
  · let v : Fin m := ⟨w - n, by omega⟩
    have he : n + v.val = w := by dsimp [v]; omega
    obtain ⟨u, v', hu, hv'⟩ := hc v
    exact read_of_pair (b := u.val) hwf hout hne (oneEach u v) (oneEach u v')
      (one_len _ _) (one_len _ _) (fun i => by rw [one_get, he]; simp only [or_comm])
      (by rw [one_get]; simp) ((hrep u v).trans hu) ((hrep u v').trans hv')
  · obtain ⟨j, rfl⟩ : ∃ j, w = n + m + j := ⟨w - (n + m), by omega⟩
    exact minLive hmin j (by omega) hne

theorem minimum {n m : ℕ} (A : Fin n → Fin m → Bool) (hn : 0 < n)
    (hr : ∀ u : Fin n, ∃ (v : Fin m) (u' : Fin n), A u v = true ∧ A u' v = false)
    (s : ℕ) (h : RepSizeAtMost A s) :
    ∃ D out, IsMin A D out ∧ D.length ≤ s := by
  classical
  obtain ⟨C, hmono, hsz, hrepC⟩ := h
  obtain ⟨D, r, hwf, hDle, hrok, hev⟩ := compile_monotone2 (n + m) C hmono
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

theorem reads_all {n m : ℕ} (A : Fin n → Fin m → Bool)
    (hr : ∀ u : Fin n, ∃ (v : Fin m) (u' : Fin n), A u v = true ∧ A u' v = false)
    (hc : ∀ v : Fin m, ∃ (u : Fin n) (v' : Fin m), A u v = true ∧ A u v' = false)
    (s : ℕ) (h : RepSizeAtMost A s) : n + m ≤ s + 1 := by
  by_cases hn : 0 < n
  · obtain ⟨D, out, hmin, hle⟩ := minimum A hn hr s h
    have := fanBound hmin.1.1 hmin.1.2.1 (allLive hr hc hmin)
    omega
  · by_cases hm : m = 0
    · omega
    · obtain ⟨u, _⟩ := hc ⟨0, by omega⟩
      have := u.isLt
      omega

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

def kept {n m k j : ℕ} (f : Fin k → Fin n) (g : Fin j → Fin m) : Finset ℕ :=
  Finset.univ.image (fun a => (f a).val) ∪ Finset.univ.image (fun a => n + (g a).val)

def mask {n m k j : ℕ} (f : Fin k → Fin n) (g : Fin j → Fin m) := inp (n + m) (fun w => decide (w ∈ kept f g))

theorem mask_in {n m k j : ℕ} (f : Fin k → Fin n) (g : Fin j → Fin m) (w : ℕ) (hw : w < n + m) :
    (mask f g).getD w false = decide (w ∈ kept f g) := by
  unfold mask
  rw [inp_get]
  simp [hw]

theorem under_mask {n m k j : ℕ} (f : Fin k → Fin n) (g : Fin j → Fin m) (y : Fin k) (z : Fin j) (w : ℕ)
    (h : (oneEach (f y) (g z)).getD w false = true) : (mask f g).getD w false = true := by
  rw [one_get, decide_eq_true_eq] at h
  rcases h with rfl | rfl
  · rw [mask_in f g _ (by have := (f y).isLt; omega), decide_eq_true_eq]
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩)
  · rw [mask_in f g _ (by have := (g z).isLt; omega), decide_eq_true_eq]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩)

theorem killed_count {n m k j : ℕ} (f : Fin k → Fin n) (g : Fin j → Fin m)
    (hf : Function.Injective f) (hg : Function.Injective g) (D : BDag) :
    (n - k) + (m - j) ≤ ∑ w ∈ Finset.range (n + m), loss (vl D (mask f g) w) := by
  have hs : kept f g ⊆ Finset.range (n + m) := by
    intro i hi
    rw [Finset.mem_range]
    rcases Finset.mem_union.mp hi with h | h
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h
      have := (f a).isLt
      omega
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h
      have := (g a).isLt
      omega
  have hcard : (kept f g).card ≤ k + j := by
    unfold kept
    apply (Finset.card_union_le _ _).trans
    simpa using Nat.add_le_add
      (Finset.card_image_le (s := Finset.univ) (f := fun a => (f a).val))
      (Finset.card_image_le (s := Finset.univ) (f := fun a => n + (g a).val))
  have he : (∑ w ∈ Finset.range (n + m), loss (vl D (mask f g) w)) =
      ((Finset.range (n + m)) \ kept f g).card := by
    rw [show Finset.range (n + m) \ kept f g = (Finset.range (n + m)).filter (fun w => w ∉ kept f g)
      from by ext; simp]
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro w hw
    have hl := Finset.mem_range.mp hw
    rw [vl_in D (mask f g) (show (mask f g).length = n + m from inp_len _ _) w hl, mask_in f g w hl]
    by_cases h : w ∈ kept f g <;> simp [loss, h]
  have hk : k ≤ n := by simpa using Fintype.card_le_of_injective f hf
  have hj : j ≤ m := by simpa using Fintype.card_le_of_injective g hg
  rw [he, Finset.card_sdiff_of_subset hs, Finset.card_range]
  omega

def Available {k j : ℕ} (gs : List Gate) (T : Fin k → Fin j → Bool) : Prop :=
  ∃ F, Has (k + j) gs F ∧ ∀ y z, F (oneEach y z) = T y z

def Binary (gs : List Gate) : Prop :=
  ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length = 2

theorem avail_ext {k j : ℕ} {gs : List Gate} {T : Fin k → Fin j → Bool}
    (hs : List Gate) (h : Available gs T) : Available (gs ++ hs) T := by
  obtain ⟨F, hF, he⟩ := h
  exact ⟨F, has_ext hs hF, he⟩

theorem input_avail {n m k j : ℕ} (f : Fin k → Fin n) (g : Fin j → Fin m) (hf : Function.Injective f) (hg : Function.Injective g)
    (D : BDag) (w : ℕ) (hw : w < n + m) (h : vl D (mask f g) w = true) :
    Available [] (fun y z => vl D (oneEach (f y) (g z)) w) := by
  rw [vl_in D (mask f g) (show (mask f g).length = n + m from inp_len _ _) w hw, mask_in f g w hw, decide_eq_true_eq] at h
  rcases Finset.mem_union.mp h with h | h
  · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h
    refine ⟨_, has_in _ a.val [] (by have := a.isLt; omega), fun y z => ?_⟩
    dsimp only
    rw [vl_in D _ (one_len (f y) (g z)) _ hw, xval y z _ a.isLt, xval (f y) (g z) _ (f a).isLt]
    simp only [← Fin.ext_iff, hf.eq_iff]
  · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h
    refine ⟨_, has_in _ (k + a.val) [] (by have := a.isLt; omega), fun y z => ?_⟩
    dsimp only
    rw [vl_in D _ (one_len (f y) (g z)) _ hw, yval y z _ a.isLt, yval (f y) (g z) _ (g a).isLt]
    simp only [← Fin.ext_iff, hg.eq_iff]

def binOp (op : Bool) : GateOp := if op then GateOp.and else GateOp.or

theorem avail_gate {k j : ℕ} {gs : List Gate} {T U : Fin k → Fin j → Bool}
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

theorem emit {k j : ℕ} (p : ℕ → Bool) (T : ℕ → Fin k → Fin j → Bool)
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

theorem fold_prefix {k j m : ℕ} {D : BDag} (hwf : WellFormed m D)
    (p : ℕ → Bool) (T : ℕ → Fin k → Fin j → Bool)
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

theorem restrict_count {n m k j : ℕ} (A : Fin n → Fin m → Bool) (f : Fin k → Fin n) (g : Fin j → Fin m)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hr : ∀ u : Fin n, ∃ (v : Fin m) (u' : Fin n), A u v = true ∧ A u' v = false)
    (hc : ∀ v : Fin m, ∃ (u : Fin n) (v' : Fin m), A u v = true ∧ A u v' = false)
    (hne : ∃ (y : Fin k) (z : Fin j), A (f y) (g z) = true)
    (s : ℕ) (h : RepSizeAtMost A s) :
    ∃ t : ℕ, RepSizeAtMost (fun (y : Fin k) (z : Fin j) => A (f y) (g z)) t ∧ t + (n - k) + (m - j) ≤ s := by
  obtain ⟨y₀, z₀, htrue⟩ := hne
  obtain ⟨D, out, hmin, hsize⟩ := minimum A (by have := (f y₀).isLt; omega) hr s h
  obtain ⟨hwf, hout, hrep⟩ := hmin.1
  let p := vl D (mask f g)
  let T (w : ℕ) (y : Fin k) (z : Fin j) := vl D (oneEach (f y) (g z)) w
  have hp (i : ℕ) (hj : i < D.length) : p (n + m + i) =
      evalOp (gate D i).1 (p (gate D i).2.1) (p (gate D i).2.2) := by
    rw [show gate D i = D[i] from getD_get D i hj]
    exact vl_gate hwf (mask f g) (inp_len _ _) i hj
  have ht (i : ℕ) (hj : i < D.length) (y : Fin k) (z : Fin j) : T (n + m + i) y z =
      evalOp (gate D i).1 (T (gate D i).2.1 y z) (T (gate D i).2.2 y z) := by
    rw [show gate D i = D[i] from getD_get D i hj]
    exact vl_gate hwf _ (one_len _ _) i hj
  have hpos (w : ℕ) (y : Fin k) (z : Fin j) (htv : T w y z = true) : p w = true :=
    vl_mono D _ (mask f g) ((one_len _ _).trans (inp_len (n + m) _).symm)
      (under_mask f g y z) w htv
  have hz (w : ℕ) (hw : p w = false) (y : Fin k) (z : Fin j) : T w y z = false := by
    cases he : T w y z with
    | false => rfl
    | true => have := hpos w y z he; simp_all
  have ho := hpos out y₀ z₀ ((hrep _ _).trans htrue)
  obtain ⟨gs, hm, hs, hv⟩ := fold_prefix hwf p T hz (input_avail f g hf hg D)
    hp ht D.length le_rfl
  obtain ⟨F, hF, he⟩ := hv out hout ho
  refine ⟨gs.length, build _ gs F hm le_rfl hF (fun y z => (he y z).trans (hrep _ _)), ?_⟩
  have bound := count_fold p ho (allLive hr hc hmin) hp
  have killed : (n - k) + (m - j) ≤ ∑ w ∈ Finset.range (n + m), loss (p w) := killed_count f g hf hg D
  omega

end Rs

theorem core :
    ∀ (n m k j : ℕ) (A : Fin n → Fin m → Bool) (f : Fin k → Fin n) (g : Fin j → Fin m),
      Function.Injective f → Function.Injective g →
      (∀ u : Fin n, ∃ (v : Fin m) (u' : Fin n), A u v = true ∧ A u' v = false) →
      (∀ v : Fin m, ∃ (u : Fin n) (v' : Fin m), A u v = true ∧ A u v' = false) →
      (∃ (y : Fin k) (z : Fin j), A (f y) (g z) = true) →
      ∀ s : ℕ, PEqualNP.Represents.RepSizeAtMost A s →
        ∃ t : ℕ, PEqualNP.Represents.RepSizeAtMost (fun (y : Fin k) (z : Fin j) => A (f y) (g z)) t ∧
          t + (n - k) + (m - j) ≤ s :=
  fun n m k j A f g hf hg hr hc hne s h =>
    @PEqualNP.Outside.L_meta_147759.Rs.restrict_count n m k j A f g hf hg hr hc hne s h

end PEqualNP.Outside.L_meta_147759

theorem PEqualNP.Outside.L_meta_147759 :
    ∀ (n m k j : ℕ) (A : Fin n → Fin m → Bool) (f : Fin k → Fin n) (g : Fin j → Fin m),
  Function.Injective f → Function.Injective g →
  (∀ a, ∃ b, A a b = true ∧ ∃ a', A a' b = false) →
  (∀ b, ∃ a, A a b = true ∧ ∃ b', A a b' = false) →
  (∃ y z, A (f y) (g z) = true) →
  ∀ s : ℕ, PEqualNP.Represents.RepSizeAtMost A s →
    ∃ t : ℕ, PEqualNP.Represents.RepSizeAtMost (fun (y : Fin k) (z : Fin j) => A (f y) (g z)) t ∧
      t + (n - k) + (m - j) ≤ s := by
  intro n m k j A f g hf hg hr hc hne s h
  refine PEqualNP.Outside.L_meta_147759.core n m k j A f g hf hg (fun a => ?_) (fun b => ?_) hne s h
  · obtain ⟨b, hb, a', ha'⟩ := hr a
    exact ⟨b, a', hb, ha'⟩
  · obtain ⟨a, ha, b', hb'⟩ := hc b
    exact ⟨a, b', ha, hb'⟩
