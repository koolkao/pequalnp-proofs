import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171428

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

variable {X : Type} {n : ℕ}

def run (gs : List Gate) (w : List Bool) : List Bool :=
  (Circuit.mk gs 0).wires w

theorem runCat (gs hs : List Gate) (w : List Bool) :
    run (gs ++ hs) w = run hs (run gs w) := by
  simp [run, Circuit.wires, List.foldl_append]

theorem runLen (gs : List Gate) (w : List Bool) :
    (run gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [run, Circuit.wires]
  | cons g gs ih =>
    change (run gs (w ++ [_])).length = _
    rw [ih]
    simp
    omega

def OK (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

def negs (gs : List Gate) := (gs.filter (fun g => g.op.eval [true] = false)).length

def Has (v : X → Fin n → Bool) (gs : List Gate) (f : X → Bool) : Prop :=
  ∃ i < n + gs.length, ∀ x, (run gs (List.ofFn (v x))).getD i false = f x

def Grows (v : X → Fin n → Bool) (G H : List Gate) (a b : ℕ) : Prop :=
  H.length ≤ G.length + a ∧ negs H ≤ negs G + b ∧
  ((∀ g ∈ G, OK g) → ∀ g ∈ H, OK g) ∧
  ∀ ⦃f⦄, Has v G f → Has v H f

theorem stay (v : X → Fin n → Bool) (G : List Gate) : Grows v G G 0 0 :=
  ⟨by simp, by simp, id, fun _ h => h⟩

variable {v : X → Fin n → Bool} {G H K : List Gate} {a b c d : ℕ}

theorem Grows.keep (h : Grows v G H a b) {f} (hf : Has v G f) : Has v H f :=
  h.2.2.2 hf

theorem Grows.join (h : Grows v G H a b) (j : Grows v H K c d) :
    Grows v G K (a + c) (b + d) :=
  ⟨by have := h.1; have := j.1; omega, by have := h.2.1; have := j.2.1; omega,
   j.2.2.1 ∘ h.2.2.1, fun _ hf => j.keep (h.keep hf)⟩

theorem Grows.bound (h : Grows v G H a b) (ha : a ≤ c) (hb : b ≤ d) :
    Grows v G H c d :=
  ⟨by have := h.1; omega, by have := h.2.1; omega, h.2.2⟩

def Builds (v : X → Fin n → Bool) (G : List Gate) (a b : ℕ) (P : List Gate → Prop) :=
  ∃ H, Grows v G H a b ∧ P H

theorem gate {fs : List (X → Bool)} (op : GateOp)
    (hf : ∀ f ∈ fs, Has v G f) (hok : OK ⟨op, List.range fs.length⟩) :
    Builds v G 1 (if op.eval [true] = false then 1 else 0)
      (fun H => Has v H (fun x => op.eval (fs.map (fun f => f x)))) := by
  classical
  let pick (f : X → Bool) := if h : Has v G f then h.choose else 0
  let g : Gate := ⟨op, fs.map pick⟩
  have hval (f) (h : Has v G f) (x : X) :
      (run G (List.ofFn (v x))).getD (pick f) false = f x := by
    simpa [pick, h] using h.choose_spec.2 x
  have he (x : X) : run (G ++ [g]) (List.ofFn (v x)) =
      run G (List.ofFn (v x)) ++ [op.eval (fs.map (fun f => f x))] := by
    rw [runCat]
    change _ ++ [op.eval ((fs.map pick).map _)] = _
    rw [List.map_map]
    congr 3
    apply List.map_congr_left
    intro f hm
    exact hval f (hf f hm) x
  refine ⟨G ++ [g], ⟨by simp, ?_, ?_, ?_⟩, n + G.length, by simp, ?_⟩
  · by_cases ht : op.eval [true] = false <;> simp [negs, List.filter_append, g, ht]
  · intro h i hi
    simp only [List.mem_append, List.mem_singleton] at hi
    rcases hi with hi | rfl
    · exact h i hi
    · exact ⟨hok.1, by simpa [g] using (show (List.range fs.length).length ≤ 2 from hok.2)⟩
  · intro f hf'
    obtain ⟨i, hi, h⟩ := hf'
    refine ⟨i, by simp; omega, fun x => ?_⟩
    rw [he, List.getD_append _ _ _ _ (by simpa [runLen] using hi), h]
  · intro x
    rw [he]
    have hl : (run G (List.ofFn (v x))).length = n + G.length := by simp [runLen]
    rw [← hl]
    simp

theorem conjGate {f g : X → Bool} (hf : Has v G f) (hg : Has v G g) :
    Builds v G 1 0 (fun H => Has v H (fun x => f x && g x)) := by
  simpa [GateOp.eval] using gate (fs := [f,g]) .and (by simpa using And.intro hf hg)
    (by simp [OK])

theorem disjGate {f g : X → Bool} (hf : Has v G f) (hg : Has v G g) :
    Builds v G 1 0 (fun H => Has v H (fun x => f x || g x)) := by
  simpa [GateOp.eval] using gate (fs := [f,g]) .or (by simpa using And.intro hf hg)
    (by simp [OK])

theorem notGate {f : X → Bool} (hf : Has v G f) :
    Builds v G 1 1 (fun H => Has v H (fun x => !(f x))) := by
  simpa [GateOp.eval] using gate (fs := [f]) .not (by simpa using hf) (by simp [OK])

theorem constants (v : X → Fin n → Bool) (G : List Gate) :
    Builds v G 2 0 (fun H => Has v H (fun _ => false) ∧ Has v H (fun _ => true)) := by
  obtain ⟨H, h, hf⟩ := gate (v := v) (G := G) (fs := []) .or (by simp) (by simp [OK])
  obtain ⟨K, j, ht⟩ := gate (v := v) (G := H) (fs := []) .and (by simp) (by simp [OK])
  exact ⟨K, h.join j, j.keep hf, ht⟩

theorem batch (m : ℕ) (F : ℕ → X → Bool)
    (step : ∀ i < m, ∀ H, (∀ {f}, Has v G f → Has v H f) →
      Builds v H a b (fun K => Has v K (F i))) :
    Builds v G (m * a) (m * b) (fun H => ∀ i < m, Has v H (F i)) := by
  induction m with
  | zero => exact ⟨G, by simpa using stay v G, by simp⟩
  | succ m ih =>
    obtain ⟨H, h, hs⟩ := ih (fun i hi => step i (by omega))
    obtain ⟨K, j, hk⟩ := step m (by omega) H h.keep
    refine ⟨K, by simpa [Nat.succ_mul] using h.join j, fun i hi => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
    · exact j.keep (hs i hi)
    · exact hk

theorem inputWire (v : X → Fin n → Bool) (i : Fin n) :
    Has v [] (fun x => v x i) := by
  refine ⟨i, by simp, fun x => ?_⟩
  change (List.ofFn (v x)).getD i.val false = _
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

def weight (v : X → Fin n → Bool) (I : Finset (Fin n)) (x : X) :=
  (I.filter (fun i => v x i = true)).card

theorem weightIns (I : Finset (Fin n)) {i} (hi : i ∉ I) (x : X) :
    weight v (insert i I) x = weight v I x + (if v x i then 1 else 0) := by
  cases h : v x i <;> simp [weight, Finset.filter_insert, h, hi]

theorem thresholds (I : Finset (Fin n)) (ht : Has v G (fun _ => true))
    (hf : Has v G (fun _ => false)) (inputs : ∀ i, Has v G (fun x => v x i)) :
    Builds v G (I.card * (2*n)) 0
      (fun H => ∀ k : ℕ, Has v H (fun x => decide (k ≤ weight v I x))) := by
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨G, by simpa using stay v G, fun k => ?_⟩
    cases k <;> simp [weight, ht, hf]
  | @insert i I hi ih =>
    obtain ⟨H, h, row⟩ := ih
    let F (j : ℕ) (x : X) := decide (j+1 ≤ weight v (insert i I) x)
    have step (j : ℕ) (K : List Gate) (keep : ∀ {f}, Has v H f → Has v K f) :
        Builds v K 2 0 (fun M => Has v M (F j)) := by
      obtain ⟨L, l, hl⟩ := conjGate (keep (row j)) (keep (h.keep (inputs i)))
      obtain ⟨M, m, hm⟩ := disjGate (l.keep (keep (row (j+1)))) hl
      refine ⟨M, l.join m, ?_⟩
      convert hm using 1
      funext x
      apply Bool.eq_iff_iff.mpr
      cases hx : v x i <;> simp [F, weightIns I hi, hx]; omega
    obtain ⟨K, j, hk⟩ := batch n F (fun i _ => step i)
    refine ⟨K, (h.join j).bound (by rw [Finset.card_insert_of_notMem hi]; exact le_of_eq (by ring))
      (by simp), fun k => ?_⟩
    cases k with
    | zero => simpa using j.keep (h.keep ht)
    | succ k =>
      by_cases hk' : k < n
      · exact hk k hk'
      · have hw (x : X) : weight v (insert i I) x ≤ n := by
          simpa [weight] using (Finset.card_le_univ ((insert i I).filter (fun i => v x i = true)))
        simpa [show ∀ x, ¬ k+1 ≤ weight v (insert i I) x from fun x => by have := hw x; omega]
          using j.keep (h.keep hf)

theorem invert (r : ℕ) (u : X → ℕ) (hu : ∀ x, u x < 2^r)
    (pos : ∀ j : ℕ, Has v G (fun x => decide (j ≤ u x)))
    (ht : Has v G (fun _ => true)) (hf : Has v G (fun _ => false)) :
    Builds v G (5*(2^r-1)) r (fun H => ∀ j : ℕ, Has v H (fun x => decide (u x < j))) := by
  induction r generalizing G u with
  | zero =>
    refine ⟨G, by simpa using stay v G, fun j => ?_⟩
    have hz : ∀ x, u x = 0 := fun x => by specialize hu x; simpa using hu
    cases j <;> simp [hz, ht, hf]
  | succ r ih =>
    let h := 2^r
    have hp : 0 < h := pow_pos (by decide) _
    have hu' (x) : u x < h + h := by simpa [h, pow_succ, Nat.mul_two] using hu x
    let remn (x : X) := if u x < h then u x else u x - h
    have hr (x) : remn x < h := by
      have := hu' x
      dsimp [remn]
      split <;> omega
    obtain ⟨A, a, ha⟩ := notGate (pos h)
    have bit : Has v A (fun x => decide (u x < h)) := by simpa only [← decide_not, Nat.not_le] using ha
    let F (j : ℕ) (x : X) := decide (j ≤ remn x)
    have step (j : ℕ) (B : List Gate) (keep : ∀ {f}, Has v A f → Has v B f) :
        Builds v B 2 0 (fun K => Has v K (F j)) := by
      obtain ⟨C, c, hc⟩ := conjGate (keep (a.keep (pos j))) (keep bit)
      obtain ⟨K, k, hk⟩ := disjGate hc (c.keep (keep (a.keep (pos (h+j)))))
      refine ⟨K, c.join k, ?_⟩
      convert hk using 1
      funext x
      apply Bool.eq_iff_iff.mpr
      by_cases hx : u x < h <;> simp [F, remn, hx] <;> omega
    obtain ⟨B, b, hb⟩ := batch h F (fun i _ => step i)
    have row (j : ℕ) : Has v B (F j) := by
      by_cases hj : j < h
      · exact hb j hj
      · have hh (x : X) : ¬ j ≤ remn x := by have := hr x; omega
        simpa [F, hh] using b.keep (a.keep hf)
    obtain ⟨C, c, hc⟩ := ih remn hr row (b.keep (a.keep ht)) (b.keep (a.keep hf))
    let Q (j : ℕ) (x : X) := decide (u x < j)
    have out (j : ℕ) (_hj : j < h+h) (D : List Gate)
        (keep : ∀ {f}, Has v C f → Has v D f) : Builds v D 1 0 (fun K => Has v K (Q j)) := by
      have bit' := keep (c.keep (b.keep bit))
      by_cases hj' : j < h
      · obtain ⟨K, k, hk⟩ := conjGate bit' (keep (hc j))
        refine ⟨K, k, ?_⟩
        convert hk using 1
        funext x
        apply Bool.eq_iff_iff.mpr
        by_cases hx : u x < h <;> simp [Q, remn, hx]; omega
      · obtain ⟨K, k, hk⟩ := disjGate bit' (keep (hc (j-h)))
        refine ⟨K, k, ?_⟩
        convert hk using 1
        funext x
        apply Bool.eq_iff_iff.mpr
        by_cases hx : u x < h <;> simp [Q, remn, hx] <;> omega
    obtain ⟨D, d, hd⟩ := batch (h+h) Q out
    have grow := ((a.join b).join c).join d
    refine ⟨D, grow.bound ?_ (by simp; omega), fun j => ?_⟩
    · change 1 + h*2 + 5*(h-1) + (h+h)*1 ≤ 5*(h*2-1)
      omega
    · by_cases hj : j < h+h
      · exact hd j hj
      · have hh (x : X) : u x < j := by have := hu' x; omega
        simpa [hh] using grow.keep ht

theorem selectTerms (m : ℕ) (p q : ℕ → X → Bool)
    (hp : ∀ j < m, Has v G (p j)) (hq : ∀ j < m, Has v G (q j))
    (hf : Has v G (fun _ => false)) :
    Builds v G (2*m) 0 (fun H => ∃ f, Has v H f ∧
      ∀ x, f x = true ↔ ∃ j < m, p j x = true ∧ q j x = true) := by
  induction m with
  | zero => exact ⟨G, by simpa using stay v G, _, hf, by simp⟩
  | succ m ih =>
    obtain ⟨A, a, f, h, he⟩ := ih (fun j hj => hp j (by omega)) (fun j hj => hq j (by omega))
    obtain ⟨B, b, hb⟩ := conjGate (a.keep (hp m (by omega))) (a.keep (hq m (by omega)))
    obtain ⟨C, c, hc⟩ := disjGate (b.keep h) hb
    refine ⟨C, ((a.join b).join c).bound (by omega) (by decide), _, hc, fun x => ?_⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, he]
    constructor
    · rintro (⟨j, hj, h⟩ | h)
      · exact ⟨j, by omega, h⟩
      · exact ⟨m, by omega, h⟩
    · rintro ⟨j, hj, h⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | rfl
      · exact Or.inl ⟨j, hj, h⟩
      · exact Or.inr h

theorem complements (e W : ℕ) (u : X → ℕ) (hw : ∀ x, weight v Finset.univ x = e + u x)
    (hu : ∀ x, u x < W) (neg : ∀ j : ℕ, Has v G (fun x => decide (u x < j)))
    (ht : Has v G (fun _ => true)) (hf : Has v G (fun _ => false))
    (inputs : ∀ i, Has v G (fun x => v x i)) :
    Builds v G (n*(n*(2*n)+2*W)) 0 (fun H => ∀ i, Has v H (fun x => !(v x i))) := by
  let F (j : ℕ) : X → Bool := if hj : j < n then fun x => !(v x ⟨j,hj⟩) else fun _ => true
  have step (j : ℕ) (hj : j < n) (A : List Gate) (keep : ∀ {f}, Has v G f → Has v A f) :
      Builds v A (n*(2*n)+2*W) 0 (fun H => Has v H (F j)) := by
    let i : Fin n := ⟨j,hj⟩
    let I := Finset.univ.erase i
    obtain ⟨B, b, hb⟩ := thresholds I (keep ht) (keep hf) (fun t => keep (inputs t))
    obtain ⟨C, c, f, h, he⟩ := selectTerms W
      (fun k x => decide (e+k ≤ weight v I x)) (fun k x => decide (u x < k+1))
      (fun k _ => hb (e+k)) (fun k _ => b.keep (keep (neg (k+1)))) (b.keep (keep hf))
    have hs : I.card ≤ n := by simpa using Finset.card_le_univ I
    refine ⟨C, (b.join c).bound (Nat.add_le_add_right (Nat.mul_le_mul_right _ hs) _) (by decide), ?_⟩
    have eq : F j = f := by
      funext x
      have hw' := weightIns (v := v) I (i := i) (by simp [I]) x
      rw [show insert i I = Finset.univ by simp [I], hw] at hw'
      apply Bool.eq_iff_iff.mpr
      rw [he]
      simp only [decide_eq_true_eq]
      simp only [F, dite_eq_left hj]
      change (!(v x i)) = true ↔ _
      cases hx : v x i <;> simp [hx] at hw' ⊢
      · exact ⟨u x, hu x, by omega, by omega⟩
      · omega
    rwa [eq]
  obtain ⟨H, h, hh⟩ := batch n F step
  exact ⟨H, by simpa using h, fun i => by simpa [F] using hh i i.isLt⟩

def Both (v : X → Fin n → Bool) (G : List Gate) (f : X → Bool) : Prop :=
  Has v G f ∧ Has v G (fun x => !(f x))

theorem Both.keep (grow : Grows v G H a b) {f} (h : Both v G f) : Both v H f :=
  ⟨grow.keep h.1, grow.keep h.2⟩

theorem Both.flip {f} (h : Both v G f) : Both v G (fun x => !(f x)) :=
  ⟨h.2, by simpa using h.1⟩

theorem bothAnd {f g} (p : Both v G f) (q : Both v G g) :
    Builds v G 2 0 (fun H => Both v H (fun x => f x && g x)) := by
  obtain ⟨A, a, ha⟩ := conjGate p.1 q.1
  obtain ⟨B, b, hb⟩ := disjGate (a.keep p.2) (a.keep q.2)
  exact ⟨B, a.join b, b.keep ha, by simpa using hb⟩

theorem bothOr {f g} (p : Both v G f) (q : Both v G g) :
    Builds v G 2 0 (fun H => Both v H (fun x => f x || g x)) := by
  obtain ⟨A, a, ha⟩ := disjGate p.1 q.1
  obtain ⟨B, b, hb⟩ := conjGate (a.keep p.2) (a.keep q.2)
  exact ⟨B, a.join b, b.keep ha, by simpa using hb⟩

theorem reuse {f} (hf : Both v G f) : Builds v G 2 0 (fun H => Both v H f) :=
  ⟨G, (stay v G).bound (by decide) (by decide), hf⟩

theorem dual (fs : List (X → Bool)) (op : GateOp)
    (hop : op = .and ∨ op = .or ∨ op = .not) (hl : fs.length ≤ 2)
    (hs : ∀ f ∈ fs, Both v G f) (zero : Both v G (fun _ => false)) :
    Builds v G 2 0 (fun H => Both v H (fun x => op.eval (fs.map (fun f => f x)))) := by
  rcases fs with _ | ⟨p, _ | ⟨q, _ | ⟨t,l⟩⟩⟩
  · rcases hop with rfl | rfl | rfl
    · exact reuse zero.flip
    · exact reuse zero
    · exact reuse zero.flip
  · have hp := hs p (by simp)
    rcases hop with rfl | rfl | rfl
    · simpa [GateOp.eval] using reuse hp
    · simpa [GateOp.eval] using reuse hp
    · exact reuse hp.flip
  · have hp := hs p (by simp)
    have hq := hs q (by simp)
    rcases hop with rfl | rfl | rfl
    · simpa [GateOp.eval] using bothAnd hp hq
    · simpa [GateOp.eval] using bothOr hp hq
    · exact reuse hp.flip
  · simp at hl

theorem simulate (gs : List Gate) (valid : ∀ g ∈ gs, OK g)
    (w : X → List Bool) (m : ℕ) (len : ∀ x, (w x).length = m)
    (old : ∀ i : ℕ, Both v G (fun x => (w x).getD i false))
    (zero : Both v G (fun _ => false)) :
    Builds v G (2*gs.length) 0 (fun H => ∀ i : ℕ,
      Both v H (fun x => (run gs (w x)).getD i false)) := by
  induction gs generalizing G w m with
  | nil => exact ⟨G, by simpa using stay v G, old⟩
  | cons g gs ih =>
    have hg := valid g (by simp)
    let fs := g.inputs.map (fun i x => (w x).getD i false)
    let val (x : X) := g.op.eval (fs.map (fun f => f x))
    have hs : ∀ f ∈ fs, Both v G f := by
      intro f hf
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf
      exact old i
    obtain ⟨A, a, ha⟩ := dual fs g.op hg.1 (by simpa [fs] using hg.2) hs zero
    let next (x : X) := w x ++ [val x]
    have hn (i : ℕ) : Both v A (fun x => (next x).getD i false) := by
      by_cases hi : i = m
      · subst i
        have he (x : X) : (next x).getD m false = val x := by
          rw [← len x]
          simp [next]
        simpa only [he] using ha
      · have he (x : X) : (next x).getD i false = (w x).getD i false := by
          by_cases h : i < m
          · exact List.getD_append _ _ _ _ (by rwa [len])
          · rw [List.getD_eq_default _ _ (by simp [next,len]; omega),
                List.getD_eq_default _ _ (by rw [len]; omega)]
        simpa only [he] using Both.keep a (old i)
    obtain ⟨B, b, hb⟩ := ih (fun t ht => valid t (by simp [ht])) next (m+1)
      (by simp [next,len]) hn (Both.keep a zero)
    refine ⟨B, (a.join b).bound (by simp; omega) (by decide), fun i => ?_⟩
    have he (x : X) : run (g::gs) (w x) = run gs (next x) := by
      change run gs (_ ++ [_]) = _
      simp [next, val, fs, List.map_map, Function.comp_def]
    simpa only [he] using hb i

theorem buildWindow {e W : ℕ} (hW : 1 ≤ W) (hN : e+W ≤ n+1)
    (lo : ∀ x, e ≤ weight v Finset.univ x) (hi : ∀ x, weight v Finset.univ x ≤ e+W-1)
    (D : Circuit) (hD : FanInTwo D) :
    ∃ C : Circuit, FanInTwo C ∧ negs C.gates ≤ Nat.clog 2 W ∧
      C.size ≤ 2*D.size + 4*(n+1)^3 ∧ ∀ x, C.eval (List.ofFn (v x)) = D.eval (List.ofFn (v x)) := by
  let u (x : X) := weight v Finset.univ x - e
  have hw (x : X) : weight v Finset.univ x = e+u x := by have := lo x; dsimp [u]; omega
  have hu (x : X) : u x < W := by have := hi x; have := hw x; omega
  obtain ⟨A, a, af, at'⟩ := constants v []
  obtain ⟨B, b, row⟩ := thresholds Finset.univ at' af (fun i => a.keep (inputWire v i))
  have pos (j : ℕ) : Has v B (fun x => decide (j ≤ u x)) := by
    simpa only [hw, Nat.add_le_add_iff_left] using row (e+j)
  let r := Nat.clog 2 W
  have powHi : W ≤ 2^r := Nat.le_pow_clog (by decide) W
  have powLo : 2^r - 1 ≤ 2*n := by
    by_cases h : W = 1
    · simp [r,h]
    · have hp := Nat.pow_pred_clog_lt_self 2 (x := W) (by omega)
      have hr : 0 < r := Nat.clog_pos (by decide) (by omega)
      change 2^r.pred < W at hp
      rw [← Nat.succ_pred_eq_of_pos hr, pow_succ]
      omega
  obtain ⟨C, c, hc⟩ := invert r u (fun x => lt_of_lt_of_le (hu x) powHi) pos
    (b.keep at') (b.keep af)
  have abc := (a.join b).join c
  obtain ⟨K, k, hk⟩ := complements e W u hw hu hc (c.keep (b.keep at')) (c.keep (b.keep af))
    (fun i => abc.keep (inputWire v i))
  have pre := abc.join k
  have zero : Both v K (fun _ => false) := ⟨k.keep (c.keep (b.keep af)), k.keep (c.keep (b.keep at'))⟩
  have start (i : ℕ) : Both v K (fun x => (List.ofFn (v x)).getD i false) := by
    by_cases hi : i < n
    · have he (x : X) : (List.ofFn (v x)).getD i false = v x ⟨i,hi⟩ := by
        rw [List.getD_eq_getElem _ _ (by simpa using hi)]
        simp
      simp only [he]
      exact ⟨pre.keep (inputWire v _), hk _⟩
    · have he (x : X) : (List.ofFn (v x)).getD i false = false :=
        List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt hi)
      simpa only [he] using zero
  obtain ⟨L, l, hl⟩ := simulate D.gates hD (fun x => List.ofFn (v x)) n (by simp) start zero
  have allG := pre.join l
  obtain ⟨o, _, ho⟩ := (hl D.output).1
  refine ⟨⟨L,o⟩, allG.2.2.1 (by simp), ?_, ?_, ho⟩
  · simpa [negs,r] using allG.2.1
  · have hlen := allG.1
    simp only [List.length_nil, zero_add, Finset.card_univ, Fintype.card_fin] at hlen
    change L.length ≤ 2*D.gates.length + 4*(n+1)^3
    have h1 : n*(n*(2*n)+2*W) ≤ n*(n*(2*n)+2*(n+1)) := by
      apply Nat.mul_le_mul_left
      omega
    nlinarith only [hlen, h1, powLo, Nat.zero_le (n^3), Nat.zero_le (n^2)]

end PEqualNP.Outside.L_meta_171428

theorem PEqualNP.Outside.L_meta_171428 : ∀ (n s e W : ℕ) (f : (Fin n → Bool) → Bool),
  1 ≤ W → e + W ≤ n + 1 →
  PEqualNP.MetaComplexity.HasCircuitSize n f s →
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    (C.gates.filter (fun g => g.op.eval [true] = false)).length ≤ Nat.clog 2 W ∧
    C.size ≤ 2 * s + 4 * (n + 1) ^ 3 ∧
    ∀ x : Fin n → Bool,
      e ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card →
      (Finset.univ.filter (fun i : Fin n => x i = true)).card ≤ e + W - 1 →
      C.eval (List.ofFn x) = f x := by
  intro n s e W f hW hN h
  obtain ⟨D, hD, hs, he⟩ := h
  let wt (x : Fin n → Bool) := (Finset.univ.filter (fun i => x i = true)).card
  let X := {x : Fin n → Bool // e ≤ wt x ∧ wt x ≤ e + W - 1}
  let v (x : X) := x.val
  obtain ⟨C, hC, hn, hc, eq⟩ := PEqualNP.Outside.L_meta_171428.buildWindow
    (v := v) hW hN (fun x => x.property.1) (fun x => x.property.2) D hD
  refine ⟨C, hC, hn, by omega, fun x lo hi => ?_⟩
  exact (eq ⟨x,lo,hi⟩).trans (he x)
