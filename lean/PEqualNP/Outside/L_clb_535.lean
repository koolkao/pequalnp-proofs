import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_535

open PEqualNP.CircuitLowerBounds

private def run (gs : List Gate) (w : List Bool) :=
  gs.foldl (fun s g => s ++ [g.op.eval (g.inputs.map (fun j => s.getD j false))]) w

private def ok (gs : List Gate) :=
  ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set _) ∧ g.inputs.length ≤ 2

private theorem okAppend {gs hs : List Gate} (hg : ok gs) (hh : ok hs) : ok (gs ++ hs) := by
  intro g h
  rcases List.mem_append.mp h with h | h
  · exact hg g h
  · exact hh g h

private theorem runAppend (gs hs : List Gate) (w : List Bool) :
    run (gs ++ hs) w = run hs (run gs w) := by simp [run]

private theorem runLength (gs : List Gate) (w : List Bool) :
    (run gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [run]
  | cons g gs ih =>
    change (run gs (w ++ [_])).length = _
    rw [ih]
    simp
    omega

private theorem runOld (gs : List Gate) (w : List Bool) {j : ℕ} (hj : j < w.length) :
    (run gs w).getD j false = w.getD j false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (run gs (w ++ [_])).getD j false = _
    rw [ih (w ++ [_]) (by simp; omega)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

private def keep (a j : ℕ) := if j < a then j else a + 1

private theorem readKeep (w : List Bool) (b : Bool) (j : ℕ) :
    (w ++ [b]).getD (keep w.length j) false = w.getD j false := by
  by_cases h : j < w.length
  · simp [keep, h, List.getD_eq_getElem?_getD, List.getElem?_append_left]
  · rw [List.getD_eq_default w _ (by omega)]
    apply List.getD_eq_default
    simp [keep, h]

private theorem readNew (w : List Bool) (b : Bool) :
    (w ++ [b]).getD w.length false = b := by
  simp [List.getD_eq_getElem?_getD]

private theorem readOther (w : List Bool) (b : Bool) (j : ℕ) (hj : j ≠ w.length) :
    (w ++ [b]).getD j false = w.getD j false := by
  by_cases h : j < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, h]
  · rw [List.getD_eq_default w _ (by omega), List.getD_eq_default]
    simp
    omega

private theorem simulate {α : Type} (gs : List Gate) (hg : ok gs)
    (a b out : ℕ) (f : ℕ → ℕ) (x y : α → List Bool)
    (hx : ∀ z, (x z).length = a) (hy : ∀ z, (y z).length = b)
    (hf : ∀ z j, (y z).getD (f j) false = (x z).getD j false) :
    ∃ hs : List Gate, ∃ k : ℕ, ok hs ∧ hs.length = gs.length ∧
      ∀ z, (run hs (y z)).getD k false = (run gs (x z)).getD out false := by
  induction gs generalizing a b f x y with
  | nil => exact ⟨[], f out, by simp [ok], rfl, fun z => hf z out⟩
  | cons g gs ih =>
    let q : Gate := ⟨g.op, g.inputs.map f⟩
    let val (z : α) := g.op.eval (g.inputs.map (fun j => (x z).getD j false))
    have hval (z : α) : q.op.eval (q.inputs.map (fun j => (y z).getD j false)) = val z := by
      simp only [q, val, List.map_map, Function.comp_def, hf]
    let f' (j : ℕ) := if j = a then b else keep b (f j)
    have hf' (z : α) (j : ℕ) :
        (y z ++ [val z]).getD (f' j) false = (x z ++ [val z]).getD j false := by
      by_cases hj : j = a
      · simp only [f', hj, ↓reduceIte, ← hx z, ← hy z, readNew]
      · rw [show f' j = keep b (f j) by simp [f', hj], ← hy z, readKeep,
          readOther _ _ _ (by simpa [hx] using hj), hf]
    obtain ⟨hs, k, hm, hl, he⟩ := ih (fun p hp => hg p (by simp [hp])) (a+1) (b+1) f'
      (fun z => x z ++ [val z]) (fun z => y z ++ [val z]) (by simp [hx]) (by simp [hy]) hf'
    refine ⟨q :: hs, k, ?_, by simp [hl], ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · simpa [q] using hg g (by simp)
      · exact hm p hp
    · intro z
      change (run hs (y z ++ [q.op.eval _])).getD k false = (run gs (x z ++ [val z])).getD out false
      rw [hval, he]

private theorem readInput {m : ℕ} (z : Fin m → Bool) (j : Fin m) :
    (List.ofFn z).getD j.val false = z j := by
  simp [List.getD_eq_getElem?_getD, j.isLt]

private abbrev Bit (r : ℕ) := (Fin r → Bool) → Bool

private def Known {r : ℕ} (g : List Gate) (f : Bit r) :=
  ∃ i, i < r + g.length ∧ ∀ x, (run g (List.ofFn x)).getD i false = f x

private def Next (g h : List Gate) (n : ℕ) :=
  ∃ t, h = g ++ t ∧ ok t ∧ t.length ≤ n

private theorem same (g : List Gate) : Next g g 0 :=
  ⟨[], by simp, by simp [ok], by simp⟩

private theorem chain {g h l : List Gate} {a b c : ℕ} (p : Next g h a)
    (q : Next h l b) (bound : a+b ≤ c) : Next g l c := by
  obtain ⟨s,rfl,hs,ha⟩ := p
  obtain ⟨t,rfl,ht,hb⟩ := q
  exact ⟨s++t, List.append_assoc .., okAppend hs ht, by simp; omega⟩

private theorem carry {r : ℕ} {g h : List Gate} {n : ℕ} (p : Next g h n)
    {f : Bit r} (hf : Known g f) : Known h f := by
  obtain ⟨t,rfl,_,_⟩ := p
  obtain ⟨i,hi,he⟩ := hf
  refine ⟨i, by simp; omega, fun x => ?_⟩
  rw [runAppend, runOld _ _ (by simpa [runLength] using hi), he]

private theorem gate {r : ℕ} (g : List Gate) (op : GateOp)
    (hop : op ∈ ({GateOp.and, GateOp.or} : Set _))
    (w : List ℕ) (hw : w.length ≤ 2) (f : Bit r)
    (hf : ∀ x, op.eval (w.map (fun i => (run g (List.ofFn x)).getD i false)) = f x) :
    ∃ h, Next g h 1 ∧ Known h f := by
  refine ⟨g ++ [⟨op,w⟩], ⟨_,rfl,?_,by simp⟩,r+g.length,by simp,?_⟩
  · intro j hj
    obtain rfl := List.mem_singleton.mp hj
    exact ⟨hop, hw⟩
  · intro x
    rw [runAppend]
    change ((run g (List.ofFn x)) ++ [_]).getD _ false = _
    rw [show r+g.length = (run g (List.ofFn x)).length by simp [runLength]]
    simpa [List.getD_eq_getElem?_getD] using hf x

private theorem andG {r : ℕ} {g : List Gate} {a b : Bit r}
    (ha : Known g a) (hb : Known g b) :
    ∃ h, Next g h 1 ∧ Known h (fun x => a x && b x) := by
  obtain ⟨i,_,hi⟩ := ha
  obtain ⟨j,_,hj⟩ := hb
  exact gate g .and (by simp) [i,j] (by simp) _ (by intro x; simp only [List.map_cons, List.map_nil, hi, hj]; simp [GateOp.eval])

private theorem orG {r : ℕ} {g : List Gate} {a b : Bit r}
    (ha : Known g a) (hb : Known g b) :
    ∃ h, Next g h 1 ∧ Known h (fun x => a x || b x) := by
  obtain ⟨i,_,hi⟩ := ha
  obtain ⟨j,_,hj⟩ := hb
  exact gate g .or (by simp) [i,j] (by simp) _ (by intro x; simp only [List.map_cons, List.map_nil, hi, hj]; simp [GateOp.eval])


private theorem many {r m : ℕ} (n : ℕ) (g : List Gate) (f : Fin m → Bit r)
    (one : ∀ i h u, Next g h u → ∃ l, Next h l n ∧ Known l (f i)) :
    ∃ h, Next g h (m*n) ∧ ∀ i, Known h (f i) := by
  induction m with
  | zero => exact ⟨g, by simpa using same g, fun i => i.elim0⟩
  | succ m ih =>
    obtain ⟨h,p,v⟩ := ih (fun i => f i.castSucc) (fun i => one i.castSucc)
    obtain ⟨l,q,z⟩ := one (Fin.last m) h _ p
    exact ⟨l,chain p q (by rw [Nat.succ_mul]),Fin.lastCases z (fun i => carry q (v i))⟩

private abbrev Input (n : ℕ) := Fin n → Bool
private def value {n : ℕ} (C : Circuit) (x : Input n) := C.eval (List.ofFn x)

private def errors {n : ℕ} (f : Bit n) (l : List Circuit) (x : Input n) :=
  l.countP (fun C => decide (value C x ≠ f x))

private noncomputable def weight {n : ℕ} (A : Input n → Prop) (f : Bit n) (l : List Circuit)
    (x : Input n) : ℝ := by
  classical
  exact if A x then 2^(errors f l x) else 0

private theorem nonnegW {n : ℕ} (A : Input n → Prop) (f : Bit n) (l : List Circuit)
    (x : Input n) : 0 ≤ weight A f l x := by
  classical
  simp only [weight]
  split <;> positivity

private theorem rounds {n S : ℕ} (A : Input n → Prop) (f : Bit n) (hx : ∃ x, A x)
    (weak : ∀ μ : Input n → ℝ, (∀ x, 0 ≤ μ x) → (∀ x, μ x ≠ 0 → A x) →
      ∑ x, μ x = 1 → ∃ C : Circuit, ok C.gates ∧ C.size ≤ S ∧
        (2:ℝ)/3 ≤ ∑ x, if value C x = f x then μ x else 0)
    (t : ℕ) : ∃ l : List Circuit, l.length = t ∧ (∀ C ∈ l, ok C.gates ∧ C.size ≤ S) ∧
      (∑ x, weight A f l x) ≤ 2^n*(4/3:ℝ)^t := by
  classical
  induction t with
  | zero =>
    refine ⟨[],rfl,by simp,?_⟩
    calc
      _ ≤ ∑ _ : Input n, (1:ℝ) := Finset.sum_le_sum (by
        intro x _
        by_cases h : A x <;> simp [weight,errors,h])
      _ = _ := by simp [Input]
  | succ t ih =>
    obtain ⟨l,len,hl,hs⟩ := ih
    let w := weight A f l
    let W := ∑ x, w x
    have hW : 0 < W := by
      obtain ⟨x,hx⟩ := hx
      have hh : 0 < w x := by simp [w,weight,hx]
      exact lt_of_lt_of_le hh (Finset.single_le_sum (fun y _ => nonnegW A f l y) (Finset.mem_univ x))
    obtain ⟨C,hC,hsize,good⟩ := weak (fun x => w x / W)
      (fun x => div_nonneg (nonnegW _ _ _ _) hW.le) (by
        intro x hw
        by_contra h
        simp [w,weight,h] at hw) (by
        simp only [div_eq_mul_inv, ← Finset.sum_mul]
        exact mul_inv_cancel₀ hW.ne')
    let G := ∑ x, if value C x = f x then w x else 0
    have norm : (∑ x, if value C x = f x then w x / W else 0) = G/W := by
      simp only [G,div_eq_mul_inv,Finset.sum_mul,ite_mul,zero_mul]
    rw [norm, le_div_iff₀ hW] at good
    have update (x : Input n) : weight A f (C::l) x =
        2*w x - (if value C x = f x then w x else 0) := by
      by_cases ha : A x <;> by_cases he : value C x = f x <;>
        simp [w,weight,ha,errors,he,pow_succ] <;> ring
    refine ⟨C::l,by simp [len],by
      intro D hD
      rcases List.mem_cons.mp hD with rfl|hD
      · exact ⟨hC,hsize⟩
      · exact hl D hD,?_⟩
    have eqw : (∑ x, weight A f (C::l) x) = 2*W-G := by
      simp only [update,Finset.sum_sub_distrib,← Finset.mul_sum,W,G]
    rw [eqw,pow_succ]
    change W ≤ _ at hs
    linarith

private def votes {n : ℕ} (l : List Circuit) (x : Input n) := l.countP (fun C => value C x)

private theorem majority {n : ℕ} {A : Input n → Prop} {f : Bit n} (hn : 1 ≤ n)
    (l : List Circuit) (len : l.length = 12*n)
    (hs : (∑ x, weight A f l x) ≤ 2^n*(4/3:ℝ)^(12*n)) (x : Input n) (hx : A x) :
    decide (6*n ≤ votes l x) = f x := by
  classical
  have ht : (2:ℝ)^n*(4/3:ℝ)^(12*n) < (2:ℝ)^(6*n) := by
    rw [pow_mul,← mul_pow,pow_mul]
    apply pow_lt_pow_left₀ _ _ (by omega)
    · norm_num
    · norm_num
  have hh := Finset.single_le_sum (fun y _ => nonnegW A f l y) (Finset.mem_univ x)
  have he : errors f l x < 6*n := by
    by_contra! h
    have lo := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h
    rw [show weight A f l x = 2^(errors f l x) by simp [weight,hx]] at hh
    linarith
  have rel : if f x then votes l x + errors f l x = l.length else errors f l x = votes l x := by
    clear hs hh len he
    induction l with
    | nil => simp [votes,errors]
    | cons C l ih =>
      cases hf : f x <;> cases hv : value C x <;>
        simp [votes,errors,hf,hv] at ih ⊢ <;> omega
  cases hf : f x <;> simp [hf] at rel ⊢ <;> omega

private theorem appendCircuit {n : ℕ} (C : Circuit) (hC : ok C.gates) (g : List Gate) :
    ∃ h, Next g h (C.size+1) ∧ Known h (value (n := n) C) := by
  let w (x : Input n) := run g (List.ofFn x)
  let b := n+g.length
  have hw x : (w x).length = b := by simp [w,b,runLength]
  let idx (j : ℕ) := if j < n then j else b
  obtain ⟨rs,out,hm,hlen,he⟩ := simulate C.gates hC n b C.output idx List.ofFn w
    (by simp) hw (by
      intro x j
      by_cases h : j < n
      · simp only [idx,h,↓reduceIte,w]
        exact runOld _ _ (by simpa using h)
      · simp only [idx,h,↓reduceIte]
        rw [List.getD_eq_default _ _ (hw x).le, List.getD_eq_default _ _ (by simp; omega)])
  have p : Next g (g++rs) C.size := ⟨rs,rfl,hm,hlen.le⟩
  obtain ⟨h,ph,hh⟩ := gate (g++rs) .or (by simp) [out] (by simp) (value (n := n) C) (by
    intro x
    simp only [List.map_cons,List.map_nil,GateOp.eval,List.any_cons,id_eq,List.any_nil,Bool.or_false,runAppend]
    exact he x)
  exact ⟨h,chain p ph le_rfl,hh⟩

private def threshold {n : ℕ} (l : List Circuit) (j : ℕ) (x : Input n) := decide (j ≤ votes l x)

private theorem thresholdStep {n : ℕ} (l : List Circuit) (C : Circuit) (j : ℕ) (x : Input n) :
    (threshold l (j+1) x || (value C x && threshold l j x)) = threshold (C::l) (j+1) x := by
  apply Bool.eq_iff_iff.mpr
  have hc : votes (C::l) x = votes l x + (if value C x then 1 else 0) := List.countP_cons
  cases h : value C x <;> simp [threshold,hc,h]; omega

private theorem accumulate {n S : ℕ} (b : ℕ) (l : List Circuit)
    (hl : ∀ C ∈ l, ok C.gates ∧ C.size ≤ S) :
    ∃ gs, ok gs ∧ gs.length ≤ 2+l.length*(S+1+2*b) ∧
      ∀ j ≤ b, Known gs (threshold (n := n) l j) := by
  induction l with
  | nil =>
    obtain ⟨a,ha,hfalse⟩ := gate (r := n) [] .or (by simp) [] (by simp) (fun _ => false) (by intro; rfl)
    obtain ⟨g,hg,htrue⟩ := gate (r := n) a .and (by simp) [] (by simp) (fun _ => true) (by intro; rfl)
    obtain ⟨u,hu,hm,hlen⟩ := chain ha hg (by decide : 1+1 ≤ 2)
    have heq : g = u := by simpa using hu
    refine ⟨g,heq ▸ hm,by simpa [heq] using hlen,fun j _ => ?_⟩
    cases j with
    | zero =>
      change Known g (fun x => decide (0 ≤ votes [] x))
      simpa using htrue
    | succ j =>
      change Known g (fun x => decide (j+1 ≤ votes [] x))
      simpa [votes] using carry hg hfalse
  | cons C l ih =>
    obtain ⟨gs,hm,hlen,ht⟩ := ih (fun D hD => hl D (by simp [hD]))
    obtain ⟨hC,hsize⟩ := hl C (by simp)
    obtain ⟨p,hp,hv⟩ := appendCircuit (n := n) C hC gs
    obtain ⟨g,hg,hpos⟩ := many (r := n) (m := b) 2 p (fun j => threshold (C::l) (j.val+1))
      (by
        intro j a u ha
        obtain ⟨a',ha',hand⟩ := andG (carry ha hv) (carry ha (carry hp (ht j (by omega))))
        have hold := carry ha' (carry ha (carry hp (ht (j.val+1) (by omega))))
        obtain ⟨a'',ha'',hor⟩ := orG hold hand
        exact ⟨a'',chain ha' ha'' (by decide),by simpa only [thresholdStep] using hor⟩)
    obtain ⟨u,hu,hum,hus⟩ := chain hp hg (le_rfl : C.size+1+b*2 ≤ _)
    refine ⟨g,by rw [hu]; exact okAppend hm hum,?_,fun j hj => ?_⟩
    · rw [hu,List.length_append,List.length_cons,Nat.succ_mul]
      omega
    · cases j with
      | zero =>
        have hz (q : List Circuit) : threshold (n := n) q 0 = fun _ => true := by funext x; simp [threshold]
        simpa only [hz] using carry hg (carry hp (ht 0 (by omega)))
      | succ j => exact hpos ⟨j,by omega⟩

end PEqualNP.Outside.L_clb_535

theorem PEqualNP.Outside.L_clb_535 : ∀ (n e top S : ℕ) (f : (Fin n → Bool) → Bool),
  1 ≤ n → 1 ≤ S →
  (∀ x y : Fin n → Bool,
    e ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card →
    (Finset.univ.filter (fun i : Fin n => y i = true)).card ≤ top →
    (∀ i : Fin n, x i = true → y i = true) → f x = true → f y = true) →
  (∀ μ : (Fin n → Bool) → ℝ,
    (∀ x : Fin n → Bool, 0 ≤ μ x) →
    (∀ x : Fin n → Bool, μ x ≠ 0 →
      e ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card ∧
      (Finset.univ.filter (fun i : Fin n => x i = true)).card ≤ top) →
    ∑ x : Fin n → Bool, μ x = 1 →
    ∃ M : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 M ∧ M.size ≤ S ∧
      (2 : ℝ) / 3 ≤ ∑ x : Fin n → Bool, (if M.eval (List.ofFn x) = f x then μ x else 0)) →
  ∃ M : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 M ∧ M.size ≤ 13 * n * S + (13 * n) ^ 2 ∧
    ∀ x : Fin n → Bool,
      e ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card →
      (Finset.univ.filter (fun i : Fin n => x i = true)).card ≤ top →
      M.eval (List.ofFn x) = f x := by
  open PEqualNP.Outside.L_clb_535 in
  classical
  intro n e top S f hn _ _ weak
  let A (x : Input n) := e ≤ (Finset.univ.filter (fun i => x i = true)).card ∧
    (Finset.univ.filter (fun i => x i = true)).card ≤ top
  by_cases hx : ∃ x, A x
  · obtain ⟨l,len,hl,hs⟩ := rounds A f hx weak (12*n)
    obtain ⟨gs,hm,hlen,ht⟩ := accumulate (n := n) (6*n) l hl
    obtain ⟨o,_,he⟩ := ht (6*n) le_rfl
    refine ⟨⟨gs,o⟩,hm,?_,fun x hlo hhi => ?_⟩
    · change gs.length ≤ _
      rw [len] at hlen
      nlinarith [Nat.zero_le (n*S),Nat.mul_self_le_mul_self hn]
    · exact (he x).trans (majority hn l len hs x ⟨hlo,hhi⟩)
  · exact ⟨⟨[],0⟩,by simp [PEqualNP.MetaComplexity.Monotone2],Nat.zero_le _,fun x hl hh => (hx ⟨x,hl,hh⟩).elim⟩
