import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_609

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

theorem inputWire (v : X → Fin n → Bool) (i : Fin n) :
    Has v [] (fun x => v x i) := by
  refine ⟨i, by simp, fun x => ?_⟩
  change (List.ofFn (v x)).getD i.val false = _
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

def parity (u v : Bool) := (u || v) && !(u && v)

theorem half {p q : X → Bool} (hp : Has v G p) (hq : Has v G q) :
    Builds v G 4 1 (fun H => Has v H (fun x => parity (p x) (q x)) ∧
      Has v H (fun x => p x && q x)) := by
  obtain ⟨A, hA, ha⟩ := conjGate hp hq
  obtain ⟨B, hB, hb⟩ := disjGate (hA.keep hp) (hA.keep hq)
  obtain ⟨C, hC, hc⟩ := notGate (hB.keep ha)
  obtain ⟨D, hD, hd⟩ := conjGate (hC.keep hb) hc
  exact ⟨D, ((hA.join hB).join hC).join hD, hd, hD.keep (hC.keep (hB.keep ha))⟩

def weight (L : List (ℕ × (X → Bool))) (x : X) : ℕ :=
  (L.map (fun t => 2 ^ t.1 * (t.2 x).toNat)).sum

def countBits (L : List (X → Bool)) (x : X) : ℕ :=
  (L.map (fun f => (f x).toNat)).sum

theorem full {p q c : X → Bool} (hp : Has v G p) (hq : Has v G q) (hc : Has v G c) :
    ∃ H s t, Grows v G H 9 2 ∧ Has v H s ∧ Has v H t ∧
      ∀ x, (p x).toNat + (q x).toNat + (c x).toNat = (s x).toNat + 2*(t x).toNat := by
  obtain ⟨A, hA, ht, hg⟩ := half hp hq
  obtain ⟨B, hB, hs, hh⟩ := half ht (hA.keep hc)
  obtain ⟨D, hD, hd⟩ := disjGate (hB.keep hg) hh
  refine ⟨D, _, _, (hA.join hB).join hD, hD.keep hs, hd, fun x => ?_⟩
  cases p x <;> cases q x <;> cases c x <;> decide

theorem compress (L : List (X → Bool)) (hz : Has v G (fun _ => false))
    (hl : ∀ f ∈ L, Has v G f) :
    ∃ H s T d, Grows v G H (9*T.length) d ∧ Has v H s ∧
      (∀ f ∈ T, Has v H f) ∧ 2*T.length ≤ L.length ∧
      ∀ x, countBits L x = (s x).toNat + 2 * countBits T x := by
  match L with
  | [] => exact ⟨G, _, [], 0, stay v G, hz, by simp, by simp, by simp [countBits]⟩
  | [p] => exact ⟨G, p, [], 0, stay v G, hl p (by simp), by simp, by simp, by simp [countBits]⟩
  | p :: q :: R =>
    obtain ⟨H,s,T,d,hH,hs,hT,hL,he⟩ := compress R hz (fun f hf => hl f (by simp [hf]))
    obtain ⟨K,u,t,hK,hu,ht,hv⟩ := full (hH.keep (hl p (by simp))) (hH.keep (hl q (by simp))) hs
    refine ⟨K,u,t::T,_, (hH.join hK).bound (by simp; omega) (le_refl _), hu, ?_, ?_, ?_⟩
    · intro f h
      rcases List.mem_cons.mp h with rfl | hm
      · exact ht
      · exact hK.keep (hT f hm)
    · simp only [List.length_cons]
      omega
    · intro x
      have eqn := he x
      have eqs := hv x
      simp only [countBits, List.map_cons, List.sum_cons] at eqn ⊢
      omega

theorem splitTerms (L : List (ℕ × (X → Bool))) (hl : ∀ t ∈ L, Has v G t.2) :
    ∃ P Q, (∀ f ∈ P, Has v G f) ∧ (∀ t ∈ Q, Has v G t.2) ∧
      P.length + Q.length = L.length ∧
      ∀ x, weight L x = countBits P x + 2 * weight Q x := by
  induction L with
  | nil => exact ⟨[], [], by simp, by simp, rfl, by simp [weight, countBits]⟩
  | cons t L ih =>
    obtain ⟨P,Q,hP,hQ,hlen,he⟩ := ih (fun t ht => hl t (by simp [ht]))
    obtain ⟨k,f⟩ := t
    have hf := hl (k,f) (by simp)
    cases k with
    | zero =>
      refine ⟨f::P,Q,?_,hQ,by simp; omega,fun x => ?_⟩
      · simpa using And.intro hf hP
      · have h := he x
        simp [weight, countBits] at h ⊢
        omega
    | succ k =>
      refine ⟨P,(k,f)::Q,hP,?_,by simp; omega,fun x => ?_⟩
      · simpa using And.intro hf hQ
      · have h := he x
        simp [weight, countBits, pow_succ] at h ⊢
        linarith only [h, mul_assoc (2^k) 2 (f x).toNat]

theorem columns (w : ℕ) (L : List (ℕ × (X → Bool))) (hz : Has v G (fun _ => false))
    (hl : ∀ t ∈ L, Has v G t.2) :
    ∃ H d, Grows v G H (9*L.length) d ∧
      ∀ i < w, Has v H (fun x => (weight L x).testBit i) := by
  induction w generalizing L G with
  | zero => exact ⟨G,0,(stay v G).bound (by omega) (by omega), by simp⟩
  | succ w ih =>
    obtain ⟨P,Q,hP,hQ,hlen,he⟩ := splitTerms L hl
    obtain ⟨H,s,T,d,hH,hs,hT,hL,hv⟩ := compress P hz hP
    let R := T.map (fun f => (0,f)) ++ Q
    have hr : ∀ t ∈ R, Has v H t.2 := by
      intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp ht
        exact hT f hf
      · exact hH.keep (hQ t ht)
    obtain ⟨K,e,hK,hk⟩ := ih R (hH.keep hz) hr
    have eqn (x) : weight L x = Nat.bit (s x) (weight R x) := by
      rw [he,hv,Nat.bit_val]
      simp [weight, R, countBits, List.map_map, Function.comp_def]
      omega
    refine ⟨K,_,(hH.join hK).bound (by simp [R]; omega) (le_refl _),fun i hi => ?_⟩
    simp only [eqn]
    cases i with
    | zero => simpa only [Nat.testBit_bit_zero] using hK.keep hs
    | succ i => simpa only [Nat.testBit_bit_succ] using hk i (by omega)

theorem constantTerms (w m : ℕ) (hm : m < 2^w) (ht : Has v G (fun _ => true)) :
    ∃ L : List (ℕ × (X → Bool)), L.length ≤ w ∧
      (∀ t ∈ L, Has v G t.2) ∧ ∀ x, weight L x = m := by
  induction w generalizing m with
  | zero =>
    have : m = 0 := by simpa using hm
    exact ⟨[], by simp, by simp, by simp [weight, this]⟩
  | succ w ih =>
    by_cases h : m < 2^w
    · obtain ⟨L, hl, hh, he⟩ := ih m h
      exact ⟨L, by omega, hh, he⟩
    · rw [pow_succ] at hm
      obtain ⟨L, hl, hh, he⟩ := ih (m - 2^w) (by omega)
      refine ⟨(w,fun _ => true)::L, by simp; omega, ?_, fun x => ?_⟩
      · intro t hmem
        rcases List.mem_cons.mp hmem with rfl | hmem
        · exact ht
        · exact hh t hmem
      · change 2^w * Bool.toNat true + weight L x = m
        rw [he]
        simp
        omega

theorem inputTerms (G : List Gate) (s : Finset (Fin n))
    (hbase : ∀ i : Fin n, Has (id : (Fin n → Bool) → Fin n → Bool) G (fun x => x i)) :
    ∃ H d, ∃ L : List (ℕ × ((Fin n → Bool) → Bool)),
      Grows (id : (Fin n → Bool) → Fin n → Bool) G H s.card d ∧
      L.length = 2 * s.card ∧ (∀ t ∈ L, Has id H t.2) ∧
      ∀ x, weight L x + 3 * (s.filter (fun i => x i = true)).card = 3 * s.card := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨G, 0, [], by simpa using stay (id : (Fin n → Bool) → Fin n → Bool) G,
      by simp, by simp, by simp [weight]⟩
  | @insert i s hi ih =>
    obtain ⟨H, d, L, hH, hl, hh, he⟩ := ih
    obtain ⟨J, hJ, hj⟩ := notGate (hH.keep (hbase i))
    let f (x : Fin n → Bool) := !(x i)
    rw [Finset.card_insert_of_notMem hi]
    refine ⟨J, _, (0, f)::(1, f)::L, hH.join hJ, by simp [hl]; omega, ?_, fun x => ?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact hj
      rcases List.mem_cons.mp ht with rfl | ht
      · exact hj
      exact hJ.keep (hh t ht)
    · have hs := he x
      have hni : i ∉ s.filter (fun j => x j = true) := by simp [hi]
      change 2^0 * (f x).toNat + (2^1 * (f x).toNat + weight L x) + _ = _
      cases hx : x i <;> simp [f, hx, Finset.filter_insert, hni] <;> omega

theorem build (n w K : ℕ) (hw : 0 < w) :
    ∃ (C : Circuit) (out : Fin w → ℕ), FanInTwo C ∧
      C.size ≤ 12 * n * (Nat.log 2 n + 2) + 12 * w ∧
      ∀ (x : Fin n → Bool) (i : Fin w), (C.wires (List.ofFn x)).getD (out i) false =
        (Int.toNat (((K : ℤ) - (3 * ((Finset.univ.filter (fun j : Fin n => x j = true)).card : ℤ) + 2)) %
          2^w)).testBit i := by
  let v := (id : (Fin n → Bool) → Fin n → Bool)
  obtain ⟨A, ha, hz⟩ := gate (v := v) (G := []) (fs := []) .or (by simp) (by simp [OK])
  have hz' : Has v A (fun _ => false) := hz
  obtain ⟨B, hb, ht⟩ := notGate hz'
  have ht' : Has v B (fun _ => true) := ht
  have hab := ha.join hb
  obtain ⟨D, _, L, hd, hl, hL, he⟩ := inputTerms B Finset.univ
    (fun i => hab.keep (inputWire v i))
  simp only [Finset.card_univ, Fintype.card_fin] at hd hl he
  let k : ℤ := (K : ℤ) - 2 - 3*n
  let m := (k % (2:ℤ)^w).toNat
  have hp : 0 < (2:ℤ)^w := by positivity
  have hm : (m : ℤ) = k % (2:ℤ)^w := Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hp))
  have hlt : m < 2^w := by
    exact_mod_cast (show (m : ℤ) < (2:ℤ)^w by rw [hm]; exact Int.emod_lt_of_pos _ hp)
  obtain ⟨P, hplen, hP, hval⟩ := constantTerms w m hlt (hd.keep ht')
  obtain ⟨J, _, hj, row⟩ := columns w (P ++ L) (hd.keep (hb.keep hz')) (by
    intro t hmem
    exact (List.mem_append.mp hmem).elim (hP t) (hL t))
  have grow := (hab.join hd).join hj
  classical
  refine ⟨⟨J, 0⟩, fun i => (row i i.isLt).choose, grow.2.2.1 (by simp), ?_, fun x i => ?_⟩
  · change J.length ≤ _
    have hlen := grow.1
    simp only [List.length_nil, List.length_append, hl] at hlen
    have := Nat.mul_le_mul_left (12*n) (show 2 ≤ Nat.log 2 n + 2 by omega)
    omega
  · refine ((row i i.isLt).choose_spec.2 x).trans ?_
    have hsum : weight (P ++ L) x = m + weight L x := by
      simpa only [weight, List.map_append, List.sum_append] using
        congrArg (fun z => z + weight L x) (hval x)
    let e := (Finset.univ.filter (fun j : Fin n => x j = true)).card
    have hx : weight L x + 3*e = 3*n := he x
    have hx' : (weight L x : ℤ) + 3*(e : ℤ) = 3*(n : ℤ) := by exact_mod_cast hx
    have har : k + (weight L x : ℤ) = (K : ℤ) - (3*(e : ℤ) + 2) := by dsimp [k]; omega
    have hmod : (weight (P ++ L) x : ℤ) % (2:ℤ)^w =
        ((K : ℤ) - (3*(e : ℤ) + 2)) % (2:ℤ)^w := by
      rw [hsum, Nat.cast_add, hm, Int.emod_add_emod, har]
    change _ = (Int.toNat (((K : ℤ) - (3*(e : ℤ) + 2)) % (2:ℤ)^w)).testBit _
    rw [← hmod, ← Nat.cast_ofNat (R := ℤ) (n := 2), ← Nat.cast_pow,
      ← Int.natCast_emod, Int.toNat_natCast, Nat.testBit_mod_two_pow]
    simp [i.isLt]

end PEqualNP.Outside.L_clb_609

theorem PEqualNP.Outside.L_clb_609 : ∀ n w K : ℕ, ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (out : Fin w → ℕ),
  PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 * n * (Nat.log 2 n + 2) + 12 * w ∧
  ∀ (x : Fin n → Bool) (i : Fin w),
    (C.wires (List.ofFn x)).getD (out i) false =
      Nat.testBit (Int.toNat (((K : ℤ) - (3 * ((Finset.univ.filter (fun j : Fin n => x j = true)).card : ℤ) + 2)) %
        2 ^ w)) (i : ℕ) := by
  intro n w K
  by_cases hw : 0 < w
  · exact L_clb_609.build n w K hw
  · have : w = 0 := by omega
    subst w
    exact ⟨⟨[], 0⟩, Fin.elim0, by simp [MetaComplexity.FanInTwo],
      Nat.zero_le _, fun _ i => i.elim0⟩
