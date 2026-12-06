import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_605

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

def box (z : Bool) (I J : List ℕ) : List (Bool × ℕ × ℕ) :=
  I.flatMap (fun i => J.map (fun j => (z,i,j)))

def patternBits (t : ℕ) :=
  let I := List.range t
  box false I I ++ box true I [t] ++ box true [t] I ++ box false [t] [t]

def piece (p q : ℕ → X → Bool) (t : Bool × ℕ × ℕ) : ℕ × (X → Bool) :=
  (t.2.1 + t.2.2, fun x => if t.1 then !(p t.2.1 x && q t.2.2 x) else p t.2.1 x && q t.2.2 x)

theorem buildPieces (p q : ℕ → X → Bool) (L : List (Bool × ℕ × ℕ))
    (hl : ∀ t ∈ L, Has v G (p t.2.1) ∧ Has v G (q t.2.2)) :
    ∃ H d, Grows v G H (2*L.length) d ∧ ∀ t ∈ L, Has v H (piece p q t).2 := by
  induction L generalizing G with
  | nil => exact ⟨G,0,stay v G,by simp⟩
  | cons t L ih =>
    obtain ⟨H,d,hH,hL⟩ := ih (fun t ht => hl t (by simp [ht]))
    obtain ⟨hp,hq⟩ := hl t (by simp)
    obtain ⟨K,hK,hf⟩ := conjGate (hH.keep hp) (hH.keep hq)
    cases hz : t.1 with
    | false =>
      refine ⟨K,_,(hH.join hK).bound (by simp) (le_refl _),?_⟩
      exact List.forall_mem_cons.mpr ⟨by simpa [piece,hz] using hf, fun u hu => hK.keep (hL u hu)⟩
    | true =>
      obtain ⟨M,hM,hm⟩ := notGate hf
      refine ⟨M,_,((hH.join hK).join hM).bound (by simp; omega) (le_refl _),?_⟩
      exact List.forall_mem_cons.mpr ⟨by simpa [piece,hz] using hm, fun u hu => hM.keep (hK.keep (hL u hu))⟩

theorem boxLength (z : Bool) (I J : List ℕ) : (box z I J).length = I.length * J.length := by
  induction I with
  | nil => simp [box]
  | cons i I ih => simp [box, Nat.succ_mul, Nat.add_comm]

theorem patternLength (t : ℕ) : (patternBits t).length = (t+1)^2 := by
  simp [patternBits, boxLength]
  ring

theorem boxMem {t : Bool × ℕ × ℕ} {z I J} (h : t ∈ box z I J) :
    t.2.1 ∈ I ∧ t.2.2 ∈ J := by
  obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp h
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
  exact ⟨hi,hj⟩

theorem patternMem {k : ℕ} {t : Bool × ℕ × ℕ} (h : t ∈ patternBits k) :
    t.2.1 ≤ k ∧ t.2.2 ≤ k := by
  simp only [patternBits, List.mem_append] at h
  rcases h with ((h | h) | h) | h <;> have hh := boxMem h <;>
    simp only [List.mem_range, List.mem_singleton] at hh <;> omega

def mag (I : List ℕ) (p : ℕ → Bool) : ℤ :=
  (I.map (fun i => (2:ℤ)^i * (p i).toNat)).sum

def mass (I : List ℕ) : ℤ := (I.map (fun i => (2:ℤ)^i)).sum

theorem piecesAppend (p q : ℕ → X → Bool) (I J : List (Bool × ℕ × ℕ)) (x : X) :
    (weight ((I ++ J).map (piece p q)) x : ℤ) =
      (weight (I.map (piece p q)) x : ℤ) + weight (J.map (piece p q)) x := by
  simp [weight]

theorem pieceHead (p q : ℕ → X → Bool) (z : Bool) (i j : ℕ) (L : List (Bool × ℕ × ℕ)) (x : X) :
    (weight (((z,i,j)::L).map (piece p q)) x : ℤ) =
    (if z then (2:ℤ)^i * 2^j - (2:ℤ)^i * (p i x).toNat * (2^j * (q j x).toNat)
      else (2:ℤ)^i * (p i x).toNat * (2^j * (q j x).toNat)) +
      weight (L.map (piece p q)) x := by
  cases z <;> cases hp : p i x <;> cases hq : q j x <;> simp [weight,piece,hp,hq,pow_add]

theorem rowValue (p q : ℕ → X → Bool) (z : Bool) (i : ℕ) (J : List ℕ) (x : X) :
    (weight ((J.map (fun j => (z,i,j))).map (piece p q)) x : ℤ) =
    (if z then (2:ℤ)^i * mass J - (2:ℤ)^i * (p i x).toNat * mag J (fun j => q j x)
      else (2:ℤ)^i * (p i x).toNat * mag J (fun j => q j x)) := by
  induction J with
  | nil => cases z <;> simp [weight, mass, mag]
  | cons j J ih =>
    rw [List.map_cons, pieceHead, ih]
    cases z <;> simp [mass,mag] <;> ring

theorem boxValue (p q : ℕ → X → Bool) (z : Bool) (I J : List ℕ) (x : X) :
    (weight ((box z I J).map (piece p q)) x : ℤ) =
    (if z then mass I * mass J - mag I (fun j => p j x) * mag J (fun j => q j x)
      else mag I (fun j => p j x) * mag J (fun j => q j x)) := by
  induction I with
  | nil => cases z <;> simp [box, weight, mass, mag]
  | cons i I ih =>
    change (weight (((J.map (fun j => (z,i,j))) ++ box z I J).map _) x : ℤ) = _
    rw [piecesAppend, rowValue, ih]
    cases z <;> simp [mass,mag] <;> ring

theorem massRange (t : ℕ) : mass (List.range t) = 2^t - 1 := by
  induction t with
  | zero => simp [mass]
  | succ t ih =>
    simp only [List.range_succ, mass, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, pow_succ] at ih ⊢
    linarith

def grid (p q : ℕ → X → Bool) (t : ℕ) : List (ℕ × (X → Bool)) :=
  (t+1,fun _ => true) :: (2*t+1,fun _ => true) :: (patternBits t).map (piece p q)

def signedVal (t : ℕ) (p : ℕ → Bool) : ℤ :=
  mag (List.range t) p - (2:ℤ)^t * (p t).toNat

theorem gridValue (p q : ℕ → X → Bool) (t : ℕ) (x : X) :
    (weight (grid p q t) x : ℤ) =
      signedVal t (fun i => p i x) * signedVal t (fun j => q j x) + 2^(2*(t+1)) := by
  change (↑(2^(t+1)*true.toNat + (2^(2*t+1)*true.toNat + weight ((patternBits t).map (piece p q)) x)) : ℤ) = _
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Bool.toNat_true,
    mul_one, patternBits, piecesAppend, boxValue, Bool.false_eq_true, ite_false, ite_true, massRange, signedVal]
  simp only [mag, mass, List.map_singleton, List.sum_singleton]
  rw [show 2*(t+1) = t+t+2 by omega, two_mul t]
  simp only [pow_add]
  ring

theorem signedSpec (t : ℕ) (p : ℕ → Bool) :
    signedVal t p =
      (Finset.range (t+1)).sum (fun j => if p j then (2:ℤ)^j else 0) -
      (if p t then (2:ℤ)^(t+1) else 0) := by
  have h : mag (List.range t) p = (Finset.range t).sum (fun j => if p j then (2:ℤ)^j else 0) := by
    unfold mag
    rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    apply Finset.sum_congr rfl
    intro j _
    cases p j <;> simp
  rw [signedVal, h, Finset.sum_range_succ]
  cases p t <;> simp [pow_succ]
  ring

theorem gridBits (p q : ℕ → X → Bool) (t : ℕ) (x : X) (i : Fin (2*(t+1))) :
    (weight (grid p q t) x).testBit i =
    (Int.toNat ((signedVal t (fun j => p j x) * signedVal t (fun j => q j x)) %
      2^(2*(t+1)))).testBit i := by
  have h := congrArg (fun z : ℤ => z % 2^(2*(t+1))) (gridValue p q t x)
  change (weight (grid p q t) x : ℤ) % _ = (_ + _) % _ at h
  simp only [Int.add_emod_right] at h
  have md : (2:ℤ)^(2*(t+1)) = ((2^(2*(t+1)) : ℕ) : ℤ) := by norm_cast
  rw [← h, md, ← Int.natCast_emod, Int.toNat_natCast, Nat.testBit_mod_two_pow]
  simp [i.isLt]

theorem circuitFor (t : ℕ) (ht : 1 ≤ t) :
    ∃ (C : Circuit) (out : Fin (2*(t+1)) → ℕ), FanInTwo C ∧ C.size ≤ 16*(t+1)^2 ∧
    ∀ (x : Fin (2*(t+1)) → Bool) (i : Fin (2*(t+1))),
      (C.wires (List.ofFn x)).getD (out i) false =
      (Int.toNat ((signedVal t (fun j => (List.ofFn x).getD j false) *
        signedVal t (fun j => (List.ofFn x).getD (t+1+j) false)) % 2^(2*(t+1)))).testBit i := by
  let v (x : Fin (2*(t+1)) → Bool) := x
  let p (j : ℕ) (x : Fin (2*(t+1)) → Bool) := (List.ofFn x).getD j false
  let q (j : ℕ) := p (t+1+j)
  have inp (i : ℕ) (hi : i < 2*(t+1)) : Has v [] (p i) := by
    convert inputWire v ⟨i, hi⟩ using 1
    funext x
    change (List.ofFn x).getD i false = x ⟨i,hi⟩
    rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using hi), List.getElem_ofFn]
  obtain ⟨A,ha,hz⟩ := gate (v := v) (G := []) (fs := []) .or (by simp) (by simp [OK])
  have zero : Has v A (fun _ => false) := hz
  obtain ⟨B,hb,ho⟩ := notGate zero
  have one : Has v B (fun _ => true) := ho
  have hAB := ha.join hb
  obtain ⟨D,_,hd,hw⟩ := buildPieces p q (patternBits t) (G := B) (v := v) (by
    intro a hm
    have h := patternMem hm
    exact ⟨hAB.keep (inp _ (by omega)),hAB.keep (inp _ (by omega))⟩)
  have hg : ∀ u ∈ grid p q t, Has v D u.2 := by
    intro u hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hd.keep one
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hd.keep one
    obtain ⟨a,ham,rfl⟩ := List.mem_map.mp hm
    exact hw a ham
  obtain ⟨K,_,hk,row⟩ := columns (2*(t+1)) (grid p q t) (hd.keep (hb.keep zero)) hg
  have grow := ((hAB.join hd).join hk)
  classical
  refine ⟨⟨K,0⟩,fun i => (row i i.isLt).choose,grow.2.2.1 (by simp),?_,fun x i => ?_⟩
  · have h := grow.1
    simp [grid,patternLength] at h
    change K.length ≤ _
    nlinarith [Nat.mul_self_le_mul_self ht]
  · exact ((row i i.isLt).choose_spec.2 x).trans (gridBits p q t x i)

end PEqualNP.Outside.L_clb_605

theorem PEqualNP.Outside.L_clb_605 : ∀ b : ℕ, 1 ≤ b → ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (out : Fin (2 * b) → ℕ),
  PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 * b ^ 2 ∧
  ∀ (x : Fin (2 * b) → Bool) (i : Fin (2 * b)),
    (C.wires (List.ofFn x)).getD (out i) false =
      Nat.testBit (Int.toNat ((((Finset.range b).sum (fun j => if (List.ofFn x).getD j false = true then (2 : ℤ) ^ j else 0) -
          (if (List.ofFn x).getD (b - 1) false = true then (2 : ℤ) ^ b else 0)) *
        ((Finset.range b).sum (fun j => if (List.ofFn x).getD (b + j) false = true then (2 : ℤ) ^ j else 0) -
          (if (List.ofFn x).getD (b + (b - 1)) false = true then (2 : ℤ) ^ b else 0))) % 2 ^ (2 * b))) (i : ℕ) := by
  intro b hb
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  cases t with
  | zero =>
    refine ⟨⟨[⟨.and,[0,1]⟩],0⟩,fun i => 2 + i.val,?_,by decide,?_⟩
    · simp [MetaComplexity.FanInTwo]
    · decide
  | succ t =>
    obtain ⟨C,out,hC,hsize,hv⟩ := L_clb_605.circuitFor (t+1) (by omega)
    refine ⟨C,out,hC,hsize,fun x i => ?_⟩
    simpa only [L_clb_605.signedSpec, Nat.succ_sub_one] using hv x i
