import Mathlib.Data.Nat.Dist
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25764


private abbrev Col := Fin 64
private abbrev Row := Fin 3
private abbrev Val := Fin 4
private abbrev Dom := Fin 8
private abbrev Lab := Fin 4
private abbrev Pool := Fin 16
private abbrev Word := Dom × Dom × Dom

private def valAt (i : Row) (x : Col) : Val :=
  ⟨(x.val / 4 ^ i.val) % 4, Nat.mod_lt _ (by decide)⟩

private def label (a b : Bool) : Lab := ⟨a.toNat + 2 * b.toNat, by cases a <;> cases b <;> decide⟩

private def lhs (x : Col) : Lab :=
  label (((valAt 0 x).val.testBit 1) != ((valAt 1 x).val.testBit 0))
    (((valAt 1 x).val.testBit 1) != ((valAt 2 x).val.testBit 0))

private def rhs (x : Col) : Lab :=
  label (((valAt 0 x).val.testBit 0) != ((valAt 1 x).val.testBit 1))
    (((valAt 1 x).val.testBit 0) != ((valAt 2 x).val.testBit 1))

private def permits (m : Dom) (v : Val) : Bool :=
  if v = 0 then m == 7 else m.val.testBit (v.val - 1)

private def entry (w : Word) (i : Row) : Dom :=
  if i = 0 then w.1 else if i = 1 then w.2.1 else w.2.2

private def replaceAt (w : Word) (i : Row) (m : Dom) : Word :=
  if i = 0 then (m,w.2) else if i = 1 then (w.1,m,w.2.2) else (w.1,w.2.1,m)

private def single (t : Row) : Dom := ⟨2 ^ t.val, by fin_cases t <;> decide⟩

private def dom0 (x : Dom) : Nat :=
  match (x : Nat) with
  | 0 => 0
  | 1 => 2459565876494606882
  | 2 => 4919131752989213764
  | 3 => 7378697629483820646
  | 4 => 9838263505978427528
  | 5 => 12297829382473034410
  | 6 => 14757395258967641292
  | _ => 18446744073709551615

private def stripe0 (x : Val) : Nat :=
  match (x : Nat) with
  | 0 => 1229782938247303441
  | 1 => 2459565876494606882
  | 2 => 4919131752989213764
  | _ => 9838263505978427528

private def dom1 (x : Dom) : Nat :=
  match (x : Nat) with
  | 0 => 0
  | 1 => 67555025218437360
  | 2 => 1080880403494997760
  | 3 => 1148435428713435120
  | 4 => 17294086455919964160
  | 5 => 17361641481138401520
  | 6 => 18374966859414961920
  | _ => 18446744073709551615

private def stripe1 (x : Val) : Nat :=
  match (x : Nat) with
  | 0 => 4222189076152335
  | 1 => 67555025218437360
  | 2 => 1080880403494997760
  | _ => 17294086455919964160

private def dom2 (x : Dom) : Nat :=
  match (x : Nat) with
  | 0 => 0
  | 1 => 4294901760
  | 2 => 281470681743360
  | 3 => 281474976645120
  | 4 => 18446462598732840960
  | 5 => 18446462603027742720
  | 6 => 18446744069414584320
  | _ => 18446744073709551615

private def stripe2 (x : Val) : Nat :=
  match (x : Nat) with
  | 0 => 65535
  | 1 => 4294901760
  | 2 => 281470681743360
  | _ => 18446462598732840960

private def lefts (x : Pool) : Nat :=
  match (x : Nat) with
  | 0 => 0
  | 1 => 14051231678186127555
  | 2 => 4323455900980346940
  | 3 => 18374687579166474495
  | 4 => 55102025238823680
  | 5 => 14106333703424951235
  | 6 => 4378557926219170620
  | 7 => 18429789604405298175
  | 8 => 16954469304253440
  | 9 => 14068186147490380995
  | 10 => 4340410370284600380
  | 11 => 18391642048470727935
  | 12 => 72056494543077120
  | 13 => 14123288172729204675
  | 14 => 4395512395523424060
  | _ => 18446744073709551615

private def rights (x : Pool) : Nat :=
  match (x : Nat) with
  | 0 => 0
  | 1 => 11551909309831252485
  | 2 => 5809732167517472010
  | 3 => 17361641477348724495
  | 4 => 721994334543585360
  | 5 => 12273903644374837845
  | 6 => 6531726502061057370
  | 7 => 18083635811892309855
  | 8 => 363108261817241760
  | 9 => 11915017571648494245
  | 10 => 6172840429334713770
  | 11 => 17724749739165966255
  | 12 => 1085102596360827120
  | 13 => 12637011906192079605
  | 14 => 6894834763878299130
  | _ => 18446744073709551615


private def doms (w : Word) : Nat := dom0 w.1 &&& dom1 w.2.1 &&& dom2 w.2.2
private def stripe (i : Row) (v : Val) : Nat :=
  if i = 0 then stripe0 v else if i = 1 then stripe1 v else stripe2 v

private theorem stripeSpec : ∀ (i : Row) (v : Val) (x : Col),
    (stripe i v).testBit x = true ↔ valAt i x = v := by decide

private theorem domSpec (w : Word) (x : Col) :
    (doms w).testBit x = true ↔ ∀ i, permits (entry w i) (valAt i x) = true := by
  have p : ∀ (m : Dom) (x : Col),
      ((dom0 m).testBit x = permits m (valAt 0 x)) ∧
      ((dom1 m).testBit x = permits m (valAt 1 x)) ∧
      ((dom2 m).testBit x = permits m (valAt 2 x)) := by decide
  simp only [doms, Nat.testBit_and, Bool.and_eq_true, (p _ _).1, (p _ _).2.1, (p _ _).2.2]
  constructor
  · rintro ⟨⟨ha,hb⟩,hc⟩ i
    fin_cases i <;> assumption
  · intro h
    exact ⟨⟨h 0,h 1⟩,h 2⟩

private theorem leftSpec : ∀ (s : Pool) (x : Col),
    (lefts s).testBit x = s.val.testBit (lhs x) := by decide

private theorem rightSpec : ∀ (s : Pool) (x : Col),
    (rights s).testBit x = s.val.testBit (rhs x) := by decide

private theorem band (a b : Nat) (x : Col) (ha : a.testBit x = true) (hb : b.testBit x = true) :
    (a &&& b).testBit x = true := by simp [Nat.testBit_and, ha, hb]

private theorem overlap {a b : Nat} {x : Col} (ha : a.testBit x = true) (hb : b.testBit x = true) :
    a &&& b ≠ 0 := by
  intro h
  have e := band _ _ _ ha hb
  simp [h] at e

private def filterRow (a : Nat) (i : Row) : Nat :=
  if a &&& stripe i 1 != 0 && a &&& stripe i 2 != 0 && a &&& stripe i 3 != 0 then
    18446744073709551615
  else (stripe i 1 ||| stripe i 2 ||| stripe i 3)

private def prune (a : Nat) : Nat := a &&& filterRow a 0 &&& filterRow a 1 &&& filterRow a 2

private def allBits : Pool := 15

private def constrained (s : Pool) (w : Word) : Nat :=
  prune (prune (lefts s &&& doms w))

private def positive (m : Dom) : Dom := if m = 1 then 1 else if m = 2 then 2 else 7

private def exactCols (s : Pool) (w : Word) : Nat :=
  lefts s &&& doms (positive w.1,positive w.2.1,positive w.2.2) &&& 17213020425657778176

private def encodePool (b c d e : Bool) : Pool :=
  ⟨b.toNat + 2*c.toNat + 4*d.toNat + 8*e.toNat, by
    have h (k : Bool) : k.toNat ≤ 1 := by cases k <;> decide
    have := h b
    have := h c
    have := h d
    have := h e
    omega⟩

private def tag (r : Lab) : Pool := ⟨2^r.val, by fin_cases r <;> decide⟩

private def nextPool (s : Pool) (w : Word) : Pool :=
  let a := exactCols s w
  encodePool (a &&& rights 1 != 0) (a &&& rights 2 != 0)
    (a &&& rights 4 != 0) (a &&& rights 8 != 0)

private def covered (a : Nat) (v : Pool) : Bool := a &&& rights v == a

private def checkStep (s : Pool) (w : Word) : Bool :=
  let v := nextPool s w
  covered (constrained s w) v ||
    [0,1,2].any (fun (i : Row) => [0,1,2].any (fun (t : Row) =>
      (entry w i).val.testBit t && entry w i != single t &&
      covered (constrained allBits (replaceAt w i (single t))) v))


private def allDom : List Dom := [0,1,2,3,4,5,6,7]
private def allPool : List Pool := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem tableOk :
    (allPool.all (fun s => allDom.all (fun a => allDom.all (fun b =>
       allDom.all (fun c => checkStep s (a,b,c)))))) = true := by decide +kernel

private theorem steps (s : Pool) (a b c : Dom) : checkStep s (a,b,c) = true := by
  have d : ∀ m : Dom, m ∈ allDom := by decide
  have p : ∀ v : Pool, v ∈ allPool := by decide
  have h := tableOk
  simp only [List.all_eq_true] at h
  exact h _ (p s) _ (d a) _ (d b) _ (d c)

private theorem hasColumn {a : Nat} {r : Lab} (h : a &&& rights (tag r) ≠ 0) :
    ∃ x : Col, a.testBit x = true ∧ rhs x = r := by
  by_contra! hn
  apply h
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and]
  simp only [Nat.zero_testBit]
  by_cases hk : k < 64
  · let x : Col := ⟨k,hk⟩
    have hs := rightSpec (tag r) x
    have ht : ∀ (r q : Lab), (tag r).val.testBit q = decide (q = r) := by decide
    change (a.testBit x && (rights (tag r)).testBit x) = false
    rw [hs, ht]
    cases ha : a.testBit x
    · rfl
    · simp [hn x ha]
  · have hlim : ∀ r : Lab, rights (tag r) < 2^64 := by decide
    have hb : (rights (tag r)).testBit k = false := by
      apply Nat.testBit_lt_two_pow
      exact (hlim r).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    simp [hb]

private theorem nextSpec {s : Pool} {w : Word} {r : Lab}
    (h : (nextPool s w).val.testBit r = true) :
    ∃ x : Col, (exactCols s w).testBit x = true ∧ rhs x = r := by
  apply hasColumn
  have spec : ∀ (b c d e : Bool) (r : Lab), (encodePool b c d e).val.testBit r =
      (if r = 0 then b else if r = 1 then c else if r = 2 then d else e) := by decide
  unfold nextPool at h
  rw [spec] at h
  fin_cases r <;> simpa [tag] using h

private def value (t : Row) : Val := ⟨t.val+1, by omega⟩

private abbrev Mark := ℕ → Col
private abbrev Family := Set Mark
private def Repairs (F : Family) (j : ℕ) :=
  ∀ x ∈ F, ∀ i : Row, valAt i (x j) = 0 → ∀ t : Row, ∃ y ∈ F, valAt i (y j) = value t

private theorem survives {F : Family} {j : ℕ} {a : Nat} (hr : Repairs F j)
    (ha : ∀ x ∈ F, a.testBit (x j) = true) :
    ∀ x ∈ F, (prune a).testBit (x j) = true := by
  intro x hx
  have row (i : Row) : (filterRow a i).testBit (x j) = true := by
    unfold filterRow
    split
    · exact (by decide : ∀ k : Col, (18446744073709551615 : Nat).testBit k = true) _
    · rename_i h
      rw [Nat.testBit_or, Nat.testBit_or]
      by_cases hz : valAt i (x j) = 0
      · have present (t : Row) : a &&& stripe i (value t) ≠ 0 := by
          obtain ⟨y,hy,hv⟩ := hr x hx i hz t
          exact overlap (ha y hy) ((stripeSpec i _ _).2 hv)
        apply False.elim
        apply h
        simp only [Bool.and_eq_true, bne_iff_ne]
        exact ⟨⟨present 0,present 1⟩,present 2⟩
      · have hc : valAt i (x j) = 1 ∨ valAt i (x j) = 2 ∨ valAt i (x j) = 3 :=
          (by decide : ∀ v : Val, v ≠ 0 → v = 1 ∨ v = 2 ∨ v = 3) _ hz
        rcases hc with h₁ | h₂ | h₃
        · simp [(stripeSpec _ _ _).2 h₁]
        · simp [(stripeSpec _ _ _).2 h₂]
        · simp [(stripeSpec _ _ _).2 h₃]
  exact band _ _ _ (band _ _ _ (band _ _ _ (ha x hx) (row 0)) (row 1)) (row 2)

private theorem transfer {F : Family} {j : ℕ} {s v : Pool} {w : Word}
    (hr : Repairs F j) (hs : ∀ x ∈ F, s.val.testBit (lhs (x j)) = true)
    (hw : ∀ x ∈ F, ∀ i, permits (entry w i) (valAt i (x j)) = true)
    (hc : covered (constrained s w) v = true) :
    ∀ x ∈ F, v.val.testBit (rhs (x j)) = true := by
  have h := survives hr (survives hr (fun x hx => band _ _ _ ((leftSpec ..).trans (hs x hx))
    ((domSpec _ _).2 (hw x hx))))
  intro x hx
  have he : constrained s w &&& rights v = constrained s w := by simpa [covered] using hc
  have ht := congrArg (fun a : Nat => a.testBit (x j)) he
  change (constrained s w &&& rights v).testBit (x j) = (constrained s w).testBit (x j) at ht
  rw [Nat.testBit_and, show (constrained s w).testBit (x j) = true from h x hx, rightSpec] at ht
  simpa using ht

private def Valid (n : ℕ) (w : ℕ → Word) (F : Family) :=
  F.Nonempty ∧ (∀ j < n, Repairs F j) ∧
    (∀ x ∈ F, ∀ j, j+1 < n → rhs (x j) = lhs (x (j+1))) ∧
    (∀ j < n, ∀ x ∈ F, ∀ i, permits (entry (w j) i) (valAt i (x j)) = true)

private def boundary (x : Mark) : ℕ → Lab
  | 0 => lhs (x 0)
  | j+1 => rhs (x j)

private theorem walk {n : ℕ} {w : ℕ → Word} (P : ℕ → Lab → Prop)
    (start : ∀ r, P 0 r)
    (advance : ∀ j < n, ∀ (s : Pool) (x : Col), (exactCols s (w j)).testBit x = true →
      P j (lhs x) → P (j+1) (rhs x))
    (base : ∃ F, Valid n w F)
    (marked : ∀ j < n, ∀ i t : Row, (entry (w j) i).val.testBit t = true →
      entry (w j) i ≠ single t → ∃ F, Valid n w F ∧
        ∀ x ∈ F, valAt i (x j) = value t) : ∃ r, P n r := by
  have aux (j : ℕ) (hj : j ≤ n) : ∃ (s : Pool) (F : Family), Valid n w F ∧
      (∀ r : Lab, s.val.testBit r = true → P j r) ∧
      (∀ x ∈ F, s.val.testBit (boundary x j) = true) := by
    induction j with
    | zero =>
      obtain ⟨F,hF⟩ := base
      exact ⟨15,F,hF,fun r _ => start r,fun x _ =>
        (by decide : ∀ r : Lab, (15 : Nat).testBit r = true) _⟩
    | succ j ih =>
      have hj' : j < n := by omega
      obtain ⟨s,F,hF,hP,hL⟩ := ih (by omega)
      let v := nextPool s (w j)
      have hQ (r : Lab) (hr : v.val.testBit r = true) : P (j+1) r := by
        obtain ⟨x,hx,rfl⟩ := nextSpec hr
        have hl : s.val.testBit (lhs x) = true := by
          simp only [exactCols,Nat.testBit_and,Bool.and_eq_true,leftSpec] at hx
          exact hx.1.1
        exact advance j hj' s x hx (hP _ hl)
      have hc := steps s (w j).1 (w j).2.1 (w j).2.2
      change checkStep s (w j) = true at hc
      simp only [checkStep, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, bne_iff_ne] at hc
      rcases hc with h | ⟨i,_,t,_,⟨hen,hne⟩,ht⟩
      · refine ⟨v,F,hF,hQ,transfer (hF.2.1 _ hj') ?_ (hF.2.2.2 j hj') h⟩
        intro x hx
        have he : boundary x j = lhs (x j) := by
          cases j with
          | zero => rfl
          | succ k => exact hF.2.2.1 x hx k hj'
        exact he ▸ hL x hx
      · obtain ⟨F',hf',hval⟩ := marked j hj' i t hen hne
        refine ⟨v,F',hf',hQ,transfer (hf'.2.1 _ hj') (fun x _ =>
          (by decide : ∀ r : Lab, allBits.val.testBit r = true) _) ?_ ht⟩
        intro x hx k
        have repl : ∀ (a b c : Dom) (i k : Row) (m : Dom),
            entry (replaceAt (a,b,c) i m) k = if k = i then m else entry (a,b,c) k := by
          intro a b c i k m
          fin_cases i <;> fin_cases k <;> rfl
        rw [repl (w j).1 (w j).2.1 (w j).2.2]
        split
        · rename_i he
          subst k
          rw [hval x hx]
          exact (by decide : ∀ t : Row, permits (single t) (value t) = true) _
        · exact hf'.2.2.2 j hj' x hx k
  obtain ⟨s,F,hF,hP,hL⟩ := aux n le_rfl
  obtain ⟨x,hx⟩ := hF.1
  exact ⟨_,hP _ (hL x hx)⟩

private def shape (r : Lab) (i : ℕ) : ℤ :=
  let b : ℤ := if r.val.testBit 0 then 1 else -1
  let c : ℤ := if r.val.testBit 1 then b else -b
  match i with
  | 0 => 0
  | 1 => 1
  | 2 => 1+b
  | _ => 1+b+c

private def shift (x : Col) : ℤ := if valAt 0 x = 2 then -1 else 1
private def turn (x : Col) : ℤ := if valAt 0 x = 3 then -1 else 1
private def other (x : Col) (i : ℕ) : ℤ := shift x + turn x * shape (rhs x) i

private theorem shapeUnit : ∀ (r : Lab) (i : Row), |shape r (i.val+1) - shape r i| = 1 := by decide

private theorem localShape : ∀ (x : Col), (∀ i, valAt i x ≠ 0) →
    (∀ i : Fin 4, |other x i - shape (lhs x) i| = 1) ∧
    (∀ i : Row, (valAt i x = 1 → shape (lhs x) i ≠ other x (i.val+1)) ∧
                (valAt i x = 2 → other x i ≠ shape (lhs x) (i.val+1))) := by decide

private theorem exactFacts {s : Pool} {w : Word} {x : Col}
    (hx : (exactCols s w).testBit x = true) :
    (∀ i, valAt i x ≠ 0) ∧ ∀ i, (entry w i = 1 → valAt i x = 1) ∧
                                  (entry w i = 2 → valAt i x = 2) := by
  simp only [exactCols,Nat.testBit_and,Bool.and_eq_true] at hx
  have p : ∀ x : Col, (17213020425657778176 : Nat).testBit x = true →
      ∀ i, valAt i x ≠ 0 := by decide
  refine ⟨p _ hx.2,?_⟩
  intro i
  have h := (domSpec _ _).1 hx.1.2 i
  have eq : entry (positive w.1,positive w.2.1,positive w.2.2) i = positive (entry w i) := by
    fin_cases i <;> rfl
  rw [eq] at h
  exact (by decide : ∀ (m : Dom) (v : Val), permits (positive m) v = true →
    (m = 1 → v = 1) ∧ (m = 2 → v = 2)) _ _ h

private def HGood (D : ℕ → ℕ → ℕ) (j : ℕ) (H : ℕ → ℕ → ℤ) :=
  (∀ i k, i < 4 → k < j → |H i (k+1) - H i k| = 1) ∧
  (∀ i k, i < 3 → k ≤ j → |H (i+1) k - H i k| = 1) ∧
  (∀ i k, i < 3 → k < j → (D i k = 1 → H i k ≠ H (i+1) (k+1)) ∧
                            (D i k = 2 → H i (k+1) ≠ H (i+1) k))

private def Realizes (D : ℕ → ℕ → ℕ) (j : ℕ) (r : Lab) :=
  ∃ (H : ℕ → ℕ → ℤ) (a b : ℤ), HGood D j H ∧ (b = 1 ∨ b = -1) ∧
    ∀ i < 4, H i j = a + b * shape r i

private theorem realizeZero (D : ℕ → ℕ → ℕ) (r : Lab) : Realizes D 0 r := by
  refine ⟨fun i _ => shape r i,0,1,⟨?_,?_,?_⟩,Or.inl rfl,by simp⟩
  · omega
  · intro i k hi _
    exact shapeUnit r ⟨i,hi⟩
  · omega

private theorem unitAffine (a b x y : ℤ) (hs : b = 1 ∨ b = -1) (h : |x-y| = 1) :
    |(a+b*x)-(a+b*y)| = 1 := by
  rcases hs with rfl | rfl <;> simp only [one_mul,neg_one_mul,abs_eq_max_neg] at * <;> omega

private theorem realizeMore {D : ℕ → ℕ → ℕ} {j : ℕ} {x : Col} (hp : Realizes D j (lhs x))
    (hn : ∀ i, valAt i x ≠ 0)
    (hc : ∀ i : Row, (D i j = 1 → valAt i x = 1) ∧ (D i j = 2 → valAt i x = 2)) :
    Realizes D (j+1) (rhs x) := by
  obtain ⟨H,a,b,⟨hor,ver,dia⟩,hb,hcol⟩ := hp
  let J (i k : ℕ) := if k = j+1 then a+b*other x i else H i k
  have old (i k : ℕ) (hk : k ≤ j) : J i k = H i k := by simp [J, show k ≠ j+1 by omega]
  have newc (i : ℕ) : J i (j+1) = a+b*other x i := by simp [J]
  have ht : turn x = 1 ∨ turn x = -1 := by unfold turn; split <;> simp
  obtain ⟨hside,hdiag⟩ := localShape x hn
  refine ⟨J,a+b*shift x,b*turn x,⟨?_,?_,?_⟩,?_,?_⟩
  · intro i k hi hk
    by_cases he : k = j
    · subst k
      rw [newc, old _ _ le_rfl, hcol _ hi]
      exact unitAffine _ _ _ _ hb (hside ⟨i,hi⟩)
    · rw [old _ _ (by omega), old _ _ (by omega)]
      exact hor _ _ hi (by omega)
  · intro i k hi hk
    by_cases he : k = j+1
    · subst k
      rw [newc,newc]
      apply unitAffine _ _ _ _ hb
      exact unitAffine _ _ _ _ ht (shapeUnit (rhs x) ⟨i,hi⟩)
    · rw [old _ _ (by omega), old _ _ (by omega)]
      exact ver _ _ hi (by omega)
  · intro i k hi hk
    by_cases he : k = j
    · subst k
      rw [old _ _ le_rfl, old _ _ le_rfl, newc,newc,hcol _ (by omega),hcol _ (by omega)]
      have hd := hdiag ⟨i,hi⟩
      have f := hc ⟨i,hi⟩
      constructor
      · intro h
        have e := hd.1 (f.1 h)
        change shape (lhs x) i ≠ other x (i+1) at e
        rcases hb with rfl | rfl <;> simpa using e
      · intro h
        have e := hd.2 (f.2 h)
        change other x i ≠ shape (lhs x) (i+1) at e
        rcases hb with rfl | rfl <;> simpa using e
    · simp only [old _ k (by omega),old _ (k+1) (by omega)]
      exact dia _ _ hi (by omega)
  · rcases hb with rfl | rfl <;> rcases ht with h | h <;> simp [h]
  · intro i _
    rw [newc,other]
    ring

private theorem heights {n : ℕ} {D : ℕ → ℕ → ℕ} {w : ℕ → Word}
    (fixed : ∀ j < n, ∀ i : Row, (D i j = 1 → entry (w j) i = 1) ∧
                                   (D i j = 2 → entry (w j) i = 2))
    (base : ∃ F, Valid n w F)
    (marked : ∀ j < n, ∀ i t : Row, (entry (w j) i).val.testBit t = true →
      entry (w j) i ≠ single t → ∃ F, Valid n w F ∧
        ∀ x ∈ F, valAt i (x j) = value t) : ∃ H, HGood D n H := by
  obtain ⟨_,H,_,_,hH,_,_⟩ := walk (Realizes D) (realizeZero D) (fun j hj _ _ hx hp =>
    realizeMore hp (exactFacts hx).1 (fun i =>
      ⟨((exactFacts hx).2 i).1 ∘ (fixed j hj i).1, ((exactFacts hx).2 i).2 ∘ (fixed j hj i).2⟩))
    base marked
  exact ⟨H,hH⟩

private abbrev Flags := ℕ → ℕ → ℕ → Bool
private abbrev Grid := ℕ → ℕ → ℕ

private def flags (a b c : Bool) : Dom :=
  ⟨a.toNat + 2*b.toNat + 4*c.toNat, by cases a <;> cases b <;> cases c <;> decide⟩

private def domAt (D : Grid) (a : Flags) (i j : ℕ) : Dom :=
  if D i j = 1 then 1 else if D i j = 2 then 2 else flags (a i j 0) (a i j 1) (a i j 2)

private def palette (D : Grid) (a : Flags) (j : ℕ) : Word :=
  (domAt D a 0 j, domAt D a 1 j, domAt D a 2 j)

private theorem palEntry (D : Grid) (a : Flags) (i : Row) (j : ℕ) :
    entry (palette D a j) i = domAt D a i j := by fin_cases i <;> rfl

private theorem flagBit (a : Flags) (i j : ℕ) (t : Row) :
    (flags (a i j 0) (a i j 1) (a i j 2)).val.testBit t = a i j t := by
  have p : ∀ (b c d : Bool) (t : Row), (flags b c d).val.testBit t =
      if t = 0 then b else if t = 1 then c else d := by decide
  rw [p]
  fin_cases t <;> rfl

private def cut (a : Flags) (i j t : ℕ) : Flags := fun k l v =>
  if k = i ∧ l = j then decide (v = t) else a k l v

private def Compatible (n : ℕ) (w : ℕ → Word) (x : Mark) :=
  (∀ j, j+1 < n → rhs (x j) = lhs (x (j+1))) ∧
  (∀ j < n, ∀ i, permits (entry (w j) i) (valAt i (x j)) = true)

private def Included (D : Grid) (n : ℕ) (a b : Flags) :=
  ∀ (i : Row) (j : ℕ), j < n → D i j = 0 → ∀ t : Row, a i j t = true → b i j t = true

private theorem widen {D : Grid} {n : ℕ} {a b : Flags} {x : Mark}
    (hd : ∀ (i : Row) j, j < n → D i j ≤ 2) (hab : Included D n a b)
    (hx : Compatible n (palette D a) x) : Compatible n (palette D b) x := by
  refine ⟨hx.1,?_⟩
  intro j hj i
  have h := hx.2 j hj i
  rw [palEntry] at h ⊢
  by_cases h₁ : D i j = 1
  · simpa only [domAt,h₁,ite_true] using h
  by_cases h₂ : D i j = 2
  · simpa [domAt,h₂] using h
  have h₀ : D i j = 0 := by have := hd i j hj; omega
  simp only [domAt,ite_eq_right h₁,ite_eq_right h₂] at h ⊢
  apply (by decide : ∀ (m k : Dom), (∀ t : Row, m.val.testBit t = true → k.val.testBit t = true) →
    ∀ v : Val, permits m v = true → permits k v = true) _ _ ?_ _ h
  intro t
  rw [flagBit,flagBit]
  exact hab i j hj h₀ t

private theorem cutInc {D : Grid} {n : ℕ} {a : Flags} {i j t : ℕ}
    (ht : a i j t = true) : Included D n (cut a i j t) a := by
  intro k l _ _ v h
  unfold cut at h
  split at h
  · obtain ⟨hk,hl⟩ := ‹_ ∧ _›
    have hv : v.val = t := of_decide_eq_true h
    simpa only [hk,hl,hv] using ht
  · exact h

private theorem atCut {D : Grid} {n : ℕ} {a : Flags} {i t : Row} {j : ℕ} {x : Mark}
    (hj : j < n) (hd : D i j = 0) (hx : Compatible n (palette D (cut a i j t)) x) :
    valAt i (x j) = value t := by
  have h := hx.2 j hj i
  rw [palEntry] at h
  simp only [domAt,hd,show (0:ℕ) ≠ 1 by decide,show (0:ℕ) ≠ 2 by decide,ite_false,
    cut,and_self,ite_true] at h
  have spec : ∀ (t : Row) (v : Val), permits
      (flags (decide (0 = t.val)) (decide (1 = t.val)) (decide (2 = t.val))) v = true →
        v = value t := by decide
  exact spec t _ h

private theorem validWide {D : Grid} {n : ℕ} {a b : Flags} {F : Family}
    (hd : ∀ (i : Row) j, j < n → D i j ≤ 2) (hab : Included D n a b)
    (hf : Valid n (palette D a) F) : Valid n (palette D b) F :=
  ⟨hf.1,hf.2.1,hf.2.2.1,fun j hj x hx => (widen hd hab
    ⟨hf.2.2.1 x hx,fun k hk => hf.2.2.2 k hk x hx⟩).2 j hj⟩

private def bitVal (m a : Bool) : Val :=
  ⟨m.toNat+2*a.toNat, by cases m <;> cases a <;> decide⟩

private def triple (a b c : Val) : Col :=
  ⟨a.val+4*b.val+16*c.val,by omega⟩

private def cellVal (C M A i j : ℕ) : Val :=
  bitVal (M.testBit (i*C+j)) (A.testBit (i*C+j))

private def painted (C M A : ℕ) (j : ℕ) : Col :=
  triple (cellVal C M A 0 j) (cellVal C M A 1 j) (cellVal C M A 2 j)

private theorem paintAt (C M A j : ℕ) (i : Row) :
    valAt i (painted C M A j) = cellVal C M A i j := by
  have h : ∀ (a b c : Val), valAt 0 (triple a b c) = a ∧
      valAt 1 (triple a b c) = b ∧ valAt 2 (triple a b c) = c := by decide
  fin_cases i
  · exact (h ..).1
  · exact (h ..).2.1
  · exact (h ..).2.2

private def Raw (R C : ℕ) (D : Grid) (a : Flags) (M A : ℕ) : Prop :=
    (∀ i : ℕ, i < R → ∀ j : ℕ, j < C → i + 1 < R → j + 1 < C →
       (D i j = 1 → M.testBit (i * C + j) = true ∧ A.testBit (i * C + j) = false) ∧
       (D i j = 2 → M.testBit (i * C + j) = false ∧ A.testBit (i * C + j) = true) ∧
       (D i j = 0 →
          (a i j 0 = true ∧ M.testBit (i * C + j) = true ∧ A.testBit (i * C + j) = false) ∨
          (a i j 1 = true ∧ M.testBit (i * C + j) = false ∧ A.testBit (i * C + j) = true) ∨
          (a i j 2 = true ∧ M.testBit (i * C + j) = true ∧ A.testBit (i * C + j) = true) ∨
          (a i j 0 = true ∧ a i j 1 = true ∧ a i j 2 = true ∧ M.testBit (i * C + j) = false ∧ A.testBit (i * C + j) = false))) ∧
    (∀ i : ℕ, i < R → ∀ j : ℕ, j < C → i + 2 < R → j + 2 < C →
       (M.testBit (i * C + j) != M.testBit ((i + 1) * C + (j + 1))) = (A.testBit (i * C + (j + 1)) != A.testBit ((i + 1) * C + j)))

private theorem decode {R C : ℕ} {D : Grid} {a : Flags} {M A : ℕ} (hR : R = 4)
    (hd : ∀ (i : Row) j, j < C-1 → D i j ≤ 2) (h : Raw R C D a M A) :
    Compatible (C-1) (palette D a) (painted C M A) := by
  have bits : ∀ (m b : Bool), (bitVal m b).val.testBit 0 = m ∧ (bitVal m b).val.testBit 1 = b := by decide
  constructor
  · intro j hj
    have perm : ∀ (m z b y : Bool), (m != z) = (b != y) → (m != y) = (b != z) := by decide
    have pair (i : ℕ) (hi : i < 2) := perm _ _ _ _ (h.2 i (by omega) j (by omega) (by omega) (by omega))
    simp only [rhs,lhs,paintAt,cellVal,(bits _ _).1,(bits _ _).2]
    exact congrArg₂ label (pair 0 (by decide)) (pair 1 (by decide))
  · intro j hj i
    have hi := i.isLt
    have hc := h.1 i (by omega) j (by omega) (by omega) (by omega)
    rw [palEntry,paintAt]
    by_cases h₁ : D i j = 1
    · obtain ⟨hm,ha⟩ := hc.1 h₁
      simp only [domAt, h₁, ite_true, cellVal, hm, ha]
      decide
    by_cases h₂ : D i j = 2
    · obtain ⟨hm,ha⟩ := hc.2.1 h₂
      simp only [domAt, h₂, ite_true, cellVal, hm, ha]
      decide
    have h₀ : D i j = 0 := by have := hd i j hj; omega
    have blank : ∀ (p q r m b : Bool),
        (p = true ∧ m = true ∧ b = false) ∨ (q = true ∧ m = false ∧ b = true) ∨
        (r = true ∧ m = true ∧ b = true) ∨ (p = true ∧ q = true ∧ r = true ∧ m = false ∧ b = false) →
        permits (flags p q r) (bitVal m b) = true := by decide
    simpa only [domAt, ite_eq_right h₁, ite_eq_right h₂, cellVal] using blank _ _ _ _ _ (hc.2.2 h₀)

private theorem innerFamily {D : Grid} {n : ℕ} {a b : Flags}
    (hd : ∀ (i : Row) j, j < n → D i j ≤ 2) (hab : Included D n b a)
    (base : ∃ x, Compatible n (palette D b) x)
    (hits : ∀ (i t : Row) (j : ℕ), j < n → D i j = 0 → b i j t = true →
      ∃ x, Compatible n (palette D (cut b i j t)) x) : ∃ F, Valid n (palette D a) F := by
  let F : Family := {x | Compatible n (palette D b) x}
  refine ⟨F,validWide hd hab ⟨base,?_,fun _ hx => hx.1,fun j hj _ hx => hx.2 j hj⟩⟩
  intro j hj x hx i hz t
  have h := hx.2 j hj i
  rw [palEntry,hz] at h
  have hall : domAt D b i j = 7 := (by decide : ∀ m : Dom, permits m 0 = true → m = 7) _ h
  have h₁ : D i j ≠ 1 := by intro he; simp [domAt,he] at hall
  have h₂ : D i j ≠ 2 := by intro he; simp [domAt,he] at hall
  have h₀ : D i j = 0 := by have := hd i j hj; omega
  simp only [domAt,ite_eq_right h₁,ite_eq_right h₂] at hall
  have ht : b i j t = true := by
    rw [← flagBit b i j t, hall]
    exact (by decide : ∀ t : Row, (7 : Dom).val.testBit t = true) _
  obtain ⟨y,hy⟩ := hits i t j hj h₀ ht
  exact ⟨y,widen hd (cutInc ht) hy,atCut hj h₀ hy⟩

private theorem lineBound {N : ℕ} (g : ℕ → ℤ)
    (h : ∀ x, x + 1 < N → g (x + 1) - g x ≤ 1 ∧ g x - g (x + 1) ≤ 1)
    (a b : ℕ) (ha : a < N) (hb : b < N) :
    |g a - g b| ≤ (Nat.dist a b : ℤ) := by
  have aux (u v : ℕ) (huv : u ≤ v) (hv : v < N) :
      g u - g v ≤ (v : ℤ) - u ∧ g v - g u ≤ (v : ℤ) - u := by
    induction v with
    | zero => have hu : u = 0 := by omega
              simp [hu]
    | succ v ih =>
      by_cases he : u = v + 1
      · simp [he]
      · have hp := ih (by omega) (by omega)
        have hn := h v hv
        push_cast
        omega
  rw [abs_le]
  rcases le_total a b with hab | hba
  · have ht := aux a b hab hb
    simp [Nat.dist, Nat.sub_eq_zero_of_le hab]
    omega
  · have ht := aux b a hba ha
    simp [Nat.dist, Nat.sub_eq_zero_of_le hba]
    omega

private abbrev Field := ℕ → ℕ → ℤ

private def Fits (h f : Field) (i j : ℕ) (v : ℤ × ℤ) :=
  h i j = v.2 + v.1 * f i j ∧
  h i (j+1) = v.2 + v.1 * f i (j+1) ∧
  h (i+1) j = v.2 + v.1 * f (i+1) j ∧
  h (i+1) (j+1) = v.2 + v.1 * f (i+1) (j+1)

private theorem fitsAt {h f i j v} (hv : Fits h f i j v) {a b : ℕ}
    (ha : a ≤ 1) (hb : b ≤ 1) :
    h (i+a) (j+b) = v.2 + v.1 * f (i+a) (j+b) := by
  obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
  all_goals obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
  exacts [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2]

private def Form (d : ℕ) (a b c e : ℤ) :=
  (d = 1 → b = c ∧ a + e = 2*b ∧ |b-a| = 1) ∧
  (d = 2 → a = e ∧ b + c = 2*a ∧ |a-b| = 1)

private theorem cellFit {h f : Field} {i j : ℕ} {d : ℕ} (hd : d = 1 ∨ d = 2)
    (hf : Form d (f i j) (f i (j+1)) (f (i+1) j) (f (i+1) (j+1)))
    (ht : |h i (j+1) - h i j| = 1)
    (hl : |h (i+1) j - h i j| = 1)
    (hr : |h (i+1) (j+1) - h i (j+1)| = 1)
    (hb : |h (i+1) (j+1) - h (i+1) j| = 1)
    (hg : (d = 1 → h i j ≠ h (i+1) (j+1)) ∧ (d = 2 → h i (j+1) ≠ h (i+1) j)) :
    ∃ v : ℤ × ℤ, (v.1 = 1 ∨ v.1 = -1) ∧ Fits h f i j v := by
  rcases hd with hd' | hd'
  · obtain ⟨h₁,h₂,h₃⟩ := hf.1 hd'
    have hn := hg.1 hd'
    simp only [abs_eq_max_neg] at ht hl hr hb h₃
    by_cases hh : h i (j+1) - h i j = f i (j+1) - f i j
    · refine ⟨(1,h i j - f i j), Or.inl rfl, ?_⟩
      simp only [Fits, one_mul]; omega
    · refine ⟨(-1,h i j + f i j), Or.inr rfl, ?_⟩
      simp only [Fits, neg_one_mul]; omega
  · obtain ⟨h₁,h₂,h₃⟩ := hf.2 hd'
    have hn := hg.2 hd'
    simp only [abs_eq_max_neg] at ht hl hr hb h₃
    by_cases hh : h i (j+1) - h i j = f i (j+1) - f i j
    · refine ⟨(1,h i j - f i j), Or.inl rfl, ?_⟩
      simp only [Fits, one_mul]; omega
    · refine ⟨(-1,h i j + f i j), Or.inr rfl, ?_⟩
      simp only [Fits, neg_one_mul]; omega

private theorem agree {u v : ℤ × ℤ} {a b c d : ℤ} (hn : |b-a| = 1)
    (h₁ : a = u.2 + u.1*c) (h₂ : b = u.2 + u.1*d)
    (h₃ : a = v.2 + v.1*c) (h₄ : b = v.2 + v.1*d) : u = v := by
  have hcd : c ≠ d := by
    rintro rfl
    rw [h₁,h₂] at hn
    simp at hn
  have hz : (u.1-v.1)*(c-d) = 0 := by linarith only [h₁,h₂,h₃,h₄]
  have he := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hcd))
  exact Prod.ext he (by rw [he] at h₁; omega)

private def Adj (i j k l : ℕ) :=
  (k = i ∧ (l = j+1 ∨ j = l+1)) ∨ (l = j ∧ (k = i+1 ∨ i = k+1))

private theorem neighbors {h f : Field} {i j k l : ℕ} {u v : ℤ × ℤ}
    (hu : Fits h f i j u) (hv : Fits h f k l v) (adj : Adj i j k l)
    (ht : |h i (j+1) - h i j| = 1) (hl : |h (i+1) j - h i j| = 1)
    (hr : |h (i+1) (j+1) - h i (j+1)| = 1)
    (hb : |h (i+1) (j+1) - h (i+1) j| = 1) : u = v := by
  rcases adj with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
  · exact agree hr hu.2.1 hu.2.2.2 hv.1 hv.2.2.1
  · exact agree hl hu.1 hu.2.2.1 hv.2.1 hv.2.2.2
  · exact agree hb hu.2.2.1 hu.2.2.2 hv.1 hv.2.1
  · exact agree ht hu.1 hu.2.1 hv.2.2.1 hv.2.2.2

private theorem globalBound {R C : ℕ} (h : Field)
    (hor : ∀ i j, i < R → j+1 < C → |h i (j+1) - h i j| = 1)
    (ver : ∀ i j, i+1 < R → j < C → |h (i+1) j - h i j| = 1)
    (i j k l : ℕ) (hi : i < R) (hj : j < C) (hk : k < R) (hl : l < C) :
    |h i j - h k l| ≤ ((Nat.dist i k + Nat.dist j l : ℕ) : ℤ) := by
  have a := lineBound (fun x => h x j) (N := R) (fun x hx => by
    have := abs_le.mp (ver x j hx hj).le
    omega) i k hi hk
  have b := lineBound (h k) (N := C) (fun y hy => by
    have := abs_le.mp (hor k y hk hy).le
    omega) j l hj hl
  exact (abs_sub_le _ (h k j) _).trans (by push_cast; exact add_le_add a b)

def pack : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n+1, b => Nat.bit (b 0) (pack n (fun j => b (j+1)))

theorem pack_lt (n : Nat) (b : Nat → Bool) : pack n b < 2^n := by
  induction n generalizing b with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.bit_lt_two_pow_succ_iff.mpr (ih _)

theorem pack_bit (n : Nat) (b : Nat → Bool) (j : Nat) (hj : j < n) :
    (pack n b).testBit j = b j := by
  induction n generalizing b j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => exact Nat.testBit_bit_zero _ _
    | succ j => exact (Nat.testBit_bit_succ _ _ _).trans (ih _ _ (by omega))

private def Pattern (d a b c e : ℕ) :=
  (d = 1 ∧ ((b = a+1 ∧ c = a+1 ∧ e = a+2) ∨
    (a = b+1 ∧ a = c+1 ∧ a = e+2))) ∨
  (d = 2 ∧ ((b = a+1 ∧ a = c+1 ∧ e = a) ∨
    (a = b+1 ∧ c = a+1 ∧ e = a)))

private theorem patternForm {d a b c e : ℕ} (hp : Pattern d a b c e) :
    (d = 1 ∨ d = 2) ∧ Form d a b c e := by
  simp only [Pattern] at hp
  simp only [Form, abs_eq_max_neg]
  omega

private theorem ring {n : ℕ} (u c : ℕ → ℕ) (z : ℕ → ℤ)
    (h : ∀ t < n, (u t : ℤ) + z ((t+1) % n) ≤ c t + z t) :
    ((List.range n).map u).sum ≤ ((List.range n).map c).sum := by
  have aux (m : ℕ) (hm : m ≤ n) :
      (((List.range m).map u).sum : ℤ) + z (m % n) ≤
      (((List.range m).map c).sum : ℤ) + z 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hl : m < n := by omega
      have prev := ih hl.le
      rw [Nat.mod_eq_of_lt hl] at prev
      have next := h m hl
      simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil,
        List.sum_append, List.sum_cons, List.sum_nil, add_zero, Nat.cast_add]
      omega
  have full := aux n le_rfl
  rw [Nat.mod_self] at full
  omega

private theorem groupFits {R C N G : ℕ} (H : Field) (ff : ℕ → Field)
    (cg ci cj cp : ℕ → ℕ)
    (top : ∀ i j, i < R → j+1 < C → |H i (j+1) - H i j| = 1)
    (left : ∀ i j, i+1 < R → j < C → |H (i+1) j - H i j| = 1)
    (bounds : ∀ k < N, ci k + 1 < R ∧ cj k + 1 < C)
    (root : ∀ k < N, k < G → cg k = k)
    (par : ∀ k < N, G ≤ k → cp k < k ∧ cg (cp k) = cg k ∧
      Adj (ci k) (cj k) (ci (cp k)) (cj (cp k)))
    (cell : ∀ k < N, ∃ w : ℤ × ℤ, (w.1 = 1 ∨ w.1 = -1) ∧
      Fits H (ff (cg k)) (ci k) (cj k) w) :
    ∃ w : ℕ → ℤ × ℤ, ∀ k < N, cg k < G ∧
      ((w (cg k)).1 = 1 ∨ (w (cg k)).1 = -1) ∧
      Fits H (ff (cg k)) (ci k) (cj k) (w (cg k)) := by
  classical
  have allCells (k : ℕ) : ∃ w : ℤ × ℤ, (w.1 = 1 ∨ w.1 = -1) ∧
      (k < N → Fits H (ff (cg k)) (ci k) (cj k) w) := by
    by_cases hk : k < N
    · obtain ⟨w,hs,hw⟩ := cell k hk
      exact ⟨w,hs,fun _ => hw⟩
    · exact ⟨(1,0),Or.inl rfl,fun h => (hk h).elim⟩
  choose w sign fit using allCells
  have climb (k : ℕ) (hk : k < N) : cg k < G ∧ w k = w (cg k) := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases hkg : k < G
      · simp [root k hk hkg, hkg]
      · obtain ⟨hp,hg,ha⟩ := par k hk (by omega)
        have hpN := hp.trans hk
        obtain ⟨hlt,he⟩ := ih _ hp hpN
        rw [hg] at hlt he
        have pf := fit _ hpN
        rw [hg] at pf
        obtain ⟨hi,hj⟩ := bounds k hk
        have eq := neighbors (fit k hk) pf ha
          (top _ _ (by omega) hj) (left _ _ hi (by omega))
          (left _ _ hi hj) (top _ _ hi hj)
        exact ⟨hlt,eq.trans he⟩
  refine ⟨w,?_⟩
  intro k hk
  obtain ⟨hb,he⟩ := climb k hk
  exact ⟨hb,sign _,he ▸ fit k hk⟩

private theorem signedDiff {s o x y : ℤ} {a b : ℕ} {v : Bool}
    (hs : s = 1 ∨ s = -1) (hb : v = decide (s = -1))
    (hx : x = o + s * a) (hy : y = o + s * b) :
    ((if v = true then b else a : ℕ) : ℤ) - (if v = true then a else b : ℕ) = x-y := by
  rcases hs with rfl | rfl <;> subst v <;> norm_num at hx hy ⊢ <;> omega

private theorem linkBound {a b c d : ℕ} {x y z : ℤ}
    (diff : (a : ℤ) - b = x - y) (bound : -((c+d : ℕ) : ℤ) ≤ y-z) :
    (a : ℤ) + z ≤ ((b+c+d : ℕ) : ℤ) + x := by
  push_cast at *
  omega

set_option maxHeartbeats 1000000 in
private theorem reject (R C : ℕ) (X : List (List ℕ)) (G : ℕ) (K : List (List ℕ)) (F : List (List (List ℕ))) (W : List (List (List ℕ))) (T2 : ℕ) (S2 : List ℕ) (U : List ℕ) (U0 : List (List ℕ)) (V : List (List (List ℕ))) :
  let D : ℕ → ℕ → ℕ := fun i j => (X.getD i []).getD j 0
  let cg : ℕ → ℕ := fun k => (K.getD k []).getD 0 0
  let ci : ℕ → ℕ := fun k => (K.getD k []).getD 1 0
  let cj : ℕ → ℕ := fun k => (K.getD k []).getD 2 0
  let cp : ℕ → ℕ := fun k => (K.getD k []).getD 3 0
  let f : ℕ → ℕ → ℕ → ℕ := fun g i j => ((F.getD g []).getD i []).getD j 0
  let hp : ℕ → ℕ → ℕ → ℕ := fun v t x => ((W.getD v []).getD t []).getD x 0
  let si : ℕ → ℕ → ℕ := fun v t => ci (hp v t 0) + hp v t 1 / 2
  let sj : ℕ → ℕ → ℕ := fun v t => cj (hp v t 0) + hp v t 1 % 2
  let ei : ℕ → ℕ → ℕ := fun v t => ci (hp v t 2) + hp v t 3 / 2
  let ej : ℕ → ℕ → ℕ := fun v t => cj (hp v t 2) + hp v t 3 % 2
  let up : ℕ → ℕ → ℕ := fun v t => if v.testBit (cg (hp v t 0)) = true then f (cg (hp v t 0)) (ei v t) (ej v t) else f (cg (hp v t 0)) (si v t) (sj v t)
  let dn : ℕ → ℕ → ℕ := fun v t => if v.testBit (cg (hp v t 0)) = true then f (cg (hp v t 0)) (si v t) (sj v t) else f (cg (hp v t 0)) (ei v t) (ej v t)
  let gap : ℕ → ℕ → ℕ := fun a b => (a - b) + (b - a)
  let al : ℕ → ℕ → ℕ → ℕ → Bool := fun T i j t => T.testBit (3 * (i * C + j) + t)
  let one : (ℕ → ℕ → ℕ → Bool) → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool := fun a i0 j0 t0 i j t => if i = i0 ∧ j = j0 then decide (t = t0) else a i j t
  let solok : (ℕ → ℕ → ℕ → Bool) → ℕ → ℕ → Prop := fun a M A =>
    (∀ i : ℕ, i < R → ∀ j : ℕ, j < C → i + 1 < R → j + 1 < C →
       (D i j = 1 → M.testBit (i * C + j) = true ∧ A.testBit (i * C + j) = false) ∧
       (D i j = 2 → M.testBit (i * C + j) = false ∧ A.testBit (i * C + j) = true) ∧
       (D i j = 0 →
          (a i j 0 = true ∧ M.testBit (i * C + j) = true ∧ A.testBit (i * C + j) = false) ∨
          (a i j 1 = true ∧ M.testBit (i * C + j) = false ∧ A.testBit (i * C + j) = true) ∨
          (a i j 2 = true ∧ M.testBit (i * C + j) = true ∧ A.testBit (i * C + j) = true) ∨
          (a i j 0 = true ∧ a i j 1 = true ∧ a i j 2 = true ∧ M.testBit (i * C + j) = false ∧ A.testBit (i * C + j) = false))) ∧
    (∀ i : ℕ, i < R → ∀ j : ℕ, j < C → i + 2 < R → j + 2 < C →
       (M.testBit (i * C + j) != M.testBit ((i + 1) * C + (j + 1))) = (A.testBit (i * C + (j + 1)) != A.testBit ((i + 1) * C + j)))
  let l1ok : (ℕ → ℕ → ℕ → Bool) → ℕ → List ℕ → List (List ℕ) → Prop := fun a0 T S0 S =>
    (∀ i : ℕ, i < R → ∀ j : ℕ, j < C → i + 1 < R → j + 1 < C → D i j = 0 →
       (al T i j 0 = true ∨ al T i j 1 = true ∨ al T i j 2 = true) ∧
       (∀ t : ℕ, t < 3 → al T i j t = true →
          a0 i j t = true ∧
          solok (one (al T) i j t) ((S.getD (3 * (i * C + j) + t) []).getD 0 0) ((S.getD (3 * (i * C + j) + t) []).getD 1 0))) ∧
    solok (al T) (S0.getD 0 0) (S0.getD 1 0)
  ¬ ((R = 4 ∧ 2 ≤ C) ∧
  (∀ i : ℕ, i < R → ∀ j : ℕ, j < C → D i j ≤ 2) ∧
  (∀ k : ℕ, k < K.length →
     ci k + 1 < R ∧ cj k + 1 < C ∧
     (k < G → cg k = k) ∧
     (G ≤ k → cp k < k ∧ cg (cp k) = cg k ∧
        ((ci (cp k) = ci k ∧ (cj (cp k) = cj k + 1 ∨ cj (cp k) + 1 = cj k)) ∨
         (cj (cp k) = cj k ∧ (ci (cp k) = ci k + 1 ∨ ci (cp k) + 1 = ci k)))) ∧
     ((D (ci k) (cj k) = 1 ∧
        ((f (cg k) (ci k) (cj k + 1) = f (cg k) (ci k) (cj k) + 1 ∧ f (cg k) (ci k + 1) (cj k) = f (cg k) (ci k) (cj k) + 1 ∧ f (cg k) (ci k + 1) (cj k + 1) = f (cg k) (ci k) (cj k) + 2) ∨
         (f (cg k) (ci k) (cj k) = f (cg k) (ci k) (cj k + 1) + 1 ∧ f (cg k) (ci k) (cj k) = f (cg k) (ci k + 1) (cj k) + 1 ∧ f (cg k) (ci k) (cj k) = f (cg k) (ci k + 1) (cj k + 1) + 2))) ∨
      (D (ci k) (cj k) = 2 ∧
        ((f (cg k) (ci k) (cj k + 1) = f (cg k) (ci k) (cj k) + 1 ∧ f (cg k) (ci k) (cj k) = f (cg k) (ci k + 1) (cj k) + 1 ∧ f (cg k) (ci k + 1) (cj k + 1) = f (cg k) (ci k) (cj k)) ∨
         (f (cg k) (ci k) (cj k) = f (cg k) (ci k) (cj k + 1) + 1 ∧ f (cg k) (ci k + 1) (cj k) = f (cg k) (ci k) (cj k) + 1 ∧ f (cg k) (ci k + 1) (cj k + 1) = f (cg k) (ci k) (cj k)))))) ∧
  (∀ v : ℕ, v < 2 ^ G →
     (∀ t : ℕ, t < (W.getD v []).length →
        hp v t 0 < K.length ∧ hp v t 2 < K.length ∧ cg (hp v t 0) = cg (hp v t 2) ∧ hp v t 1 < 4 ∧ hp v t 3 < 4) ∧
     ((List.range (W.getD v []).length).map (fun t => dn v t + gap (ei v t) (si v ((t + 1) % (W.getD v []).length)) + gap (ej v t) (sj v ((t + 1) % (W.getD v []).length)))).sum
       < ((List.range (W.getD v []).length).map (fun t => up v t)).sum) ∧
  (∀ i : ℕ, i < R → ∀ j : ℕ, j < C → i + 1 < R → j + 1 < C → D i j = 0 →
     (al T2 i j 0 = true ∨ al T2 i j 1 = true ∨ al T2 i j 2 = true) ∧
     (∀ t : ℕ, t < 3 → al T2 i j t = true →
        l1ok (one (al T2) i j t) (U.getD (3 * (i * C + j) + t) 0) (U0.getD (3 * (i * C + j) + t) []) (V.getD (3 * (i * C + j) + t) []))) ∧
  solok (al T2) (S2.getD 0 0) (S2.getD 1 0)) := by
  classical
  intro D cg ci cj cp f hp si sj ei ej up dn gap al one solok l1ok cert
  obtain ⟨⟨hR,hC⟩,boundD,cells,rings,outer,baseline⟩ := cert
  let n := C-1
  have rowLt (i : Row) : i.val+1 < R := by have := i.isLt; omega
  have colLt (j : ℕ) (hj : j < n) : j+1 < C := by dsimp [n] at hj; omega
  have hd (i : Row) (j : ℕ) (hj : j < n) : D i j ≤ 2 :=
    boundD i (by have := rowLt i; omega) j (by have := colLt j hj; omega)
  have inner (a : Flags) (T : ℕ) (B : List ℕ) (S : List (List ℕ))
      (hh : l1ok a T B S) : ∃ F, Valid n (palette D a) F := by
    apply innerFamily (b := al T) hd
    · intro i j hj he t ht
      exact ((hh.1 i (by have := rowLt i; omega) j (by have := colLt j hj; omega)
        (rowLt i) (colLt j hj) he).2 t t.isLt ht).1
    · exact ⟨_,decode hR hd hh.2⟩
    · intro i t j hj he ht
      have raw := ((hh.1 i (by have := rowLt i; omega) j (by have := colLt j hj; omega)
        (rowLt i) (colLt j hj) he).2 t t.isLt ht).2
      exact ⟨_,decode hR hd raw⟩
  have get (i t : Row) (j : ℕ) (hj : j < n) (he : D i j = 0) (ht : al T2 i j t = true) :
      ∃ F, Valid n (palette D (al T2)) F ∧ ∀ x ∈ F, valAt i (x j) = value t := by
    have h := ((outer i (by have := rowLt i; omega) j (by have := colLt j hj; omega)
      (rowLt i) (colLt j hj) he).2 t t.isLt ht)
    obtain ⟨F,hF⟩ := inner (cut (al T2) i j t) _ _ _ h
    refine ⟨F,validWide hd (cutInc ht) hF,?_⟩
    intro x hx
    exact atCut hj he ⟨hF.2.2.1 x hx,fun k hk => hF.2.2.2 k hk x hx⟩
  have base : ∃ F, Valid n (palette D (al T2)) F := by
    by_cases yes : ∃ (i : Row) (j : ℕ), j < n ∧ D i j = 0
    · obtain ⟨i,j,hj,he⟩ := yes
      have h := (outer i (by have := rowLt i; omega) j (by have := colLt j hj; omega)
        (rowLt i) (colLt j hj) he).1
      obtain ⟨t,ht⟩ : ∃ t : Row, al T2 i j t = true := by
        rcases h with h | h | h
        · exact ⟨0,h⟩
        · exact ⟨1,h⟩
        · exact ⟨2,h⟩
      obtain ⟨F,hF,_⟩ := get i t j hj he ht
      exact ⟨F,hF⟩
    · apply inner (al T2) T2 S2 []
      refine ⟨?_,baseline⟩
      intro i _ j _ hi hj he
      exact False.elim (yes ⟨⟨i,by omega⟩,j,by dsimp [n]; omega,he⟩)
  obtain ⟨H,hH⟩ := heights (D := D) (w := palette D (al T2)) (n := n) (by
    intro j hj i
    rw [palEntry]
    exact ⟨fun h => by simp [domAt,h],fun h => by simp [domAt,h]⟩) base (by
      intro j hj i t hen hne
      have nd := (by decide : ∀ (m : Dom) (t : Row), m.val.testBit t = true → m ≠ single t →
        m ≠ 1 ∧ m ≠ 2) _ _ hen hne
      rw [palEntry] at nd hen
      have h₁ : D i j ≠ 1 := by intro h; simp [domAt,h] at nd
      have h₂ : D i j ≠ 2 := by intro h; simp [domAt,h] at nd
      have he : D i j = 0 := by have := hd i j hj; omega
      exact get i t j hj he (by simpa only [domAt,ite_eq_right h₁,ite_eq_right h₂,flagBit] using hen))
  let ff (g : ℕ) : Field := fun i j => (f g i j : ℤ)
  have top (i j : ℕ) (hi : i < R) (hj : j+1 < C) : |H i (j+1) - H i j| = 1 :=
    hH.1 i j (by omega) (by dsimp [n]; omega)
  have left (i j : ℕ) (hi : i+1 < R) (hj : j < C) : |H (i+1) j - H i j| = 1 :=
    hH.2.1 i j (by omega) (by dsimp [n]; omega)
  have dia (i j : ℕ) (hi : i+1 < R) (hj : j+1 < C) := hH.2.2 i j (by omega) (by dsimp [n]; omega)
  have bounds (k : ℕ) (hk : k < K.length) : ci k + 1 < R ∧ cj k + 1 < C :=
    ⟨(cells k hk).1,(cells k hk).2.1⟩
  obtain ⟨w,hw⟩ := groupFits (N := K.length) (G := G) H ff cg ci cj cp top left bounds
    (fun k hk => (cells k hk).2.2.1) (by
      intro k hk hG
      obtain ⟨hl,hg,ha⟩ := (cells k hk).2.2.2.1 hG
      refine ⟨hl,hg,?_⟩
      rcases ha with ⟨h,h' | h'⟩ | ⟨h,h' | h'⟩
      · exact Or.inl ⟨h,Or.inl h'⟩
      · exact Or.inl ⟨h,Or.inr h'.symm⟩
      · exact Or.inr ⟨h,Or.inl h'⟩
      · exact Or.inr ⟨h,Or.inr h'.symm⟩) (by
      intro k hk
      obtain ⟨hi,hj⟩ := bounds k hk
      have pat : Pattern (D (ci k) (cj k)) (f (cg k) (ci k) (cj k))
          (f (cg k) (ci k) (cj k + 1)) (f (cg k) (ci k + 1) (cj k))
          (f (cg k) (ci k + 1) (cj k + 1)) := (cells k hk).2.2.2.2
      obtain ⟨hd,hf⟩ := patternForm pat
      exact cellFit (h := H) (f := ff (cg k)) hd hf (top _ _ (by omega) hj)
        (left _ _ hi (by omega)) (left _ _ hi hj) (top _ _ hi hj)
        ⟨(dia _ _ hi hj).1,
         (dia _ _ hi hj).2⟩)
  let bits (g : ℕ) := decide ((w g).1 = -1)
  let v := pack G bits
  obtain ⟨links,strict⟩ := rings v (pack_lt G bits)
  let n := (W.getD v []).length
  have corner (k a : ℕ) (hk : k < K.length) (ha : a < 4) :
      H (ci k + a / 2) (cj k + a % 2) = (w (cg k)).2 +
        (w (cg k)).1 * (f (cg k) (ci k + a / 2) (cj k + a % 2) : ℤ) :=
    fitsAt (hw k hk).2.2 (by omega) (by omega)
  have inside (k a : ℕ) (hk : k < K.length) (ha : a < 4) :
      ci k + a / 2 < R ∧ cj k + a % 2 < C := by
    obtain ⟨hi,hj⟩ := bounds k hk
    omega
  have diff (t : ℕ) (ht : t < n) : (up v t : ℤ) - dn v t =
      H (si v t) (sj v t) - H (ei v t) (ej v t) := by
    obtain ⟨h₀,h₂,hg,h₁,h₃⟩ := links t ht
    have hs := corner _ _ h₀ h₁
    have he := corner _ _ h₂ h₃
    change H (si v t) (sj v t) = _ at hs
    change H (ei v t) (ej v t) = _ at he
    rw [← hg] at he
    have bit := pack_bit G bits _ (hw _ h₀).1
    change v.testBit (cg (hp v t 0)) = decide ((w (cg (hp v t 0))).1 = -1) at bit
    exact signedDiff (hw _ h₀).2.1 bit hs he
  apply (Nat.not_lt_of_ge ?_) strict
  apply ring (n := n) (z := fun t => H (si v t) (sj v t))
  intro t ht
  let p := (t+1) % n
  have hpt : p < n := Nat.mod_lt _ (by omega)
  obtain ⟨_,hk,_,_,ha⟩ := links t ht
  obtain ⟨hl,_,_,hb,_⟩ := links p hpt
  obtain ⟨hi,hj⟩ := inside _ _ hk ha
  obtain ⟨hi',hj'⟩ := inside _ _ hl hb
  have hdist := globalBound H top left (ei v t) (ej v t) (si v p) (sj v p) hi hj hi' hj'
  have lower := (abs_le.mp hdist).1
  change (up v t : ℤ) + H (si v p) (sj v p) ≤
    ((dn v t + gap (ei v t) (si v p) + gap (ej v t) (sj v p) : ℕ) : ℤ) +
    H (si v t) (sj v t)
  exact linkBound (diff t ht) lower

end PEqualNP.Outside.L_lib_25764

theorem PEqualNP.Outside.L_lib_25764 : ¬ (∃ (R C : ℕ) (X : List (List ℕ)) (G : ℕ) (K : List (List ℕ)) (F : List (List (List ℕ))) (W : List (List (List ℕ))) (T2 : ℕ) (S2 : List ℕ) (U : List ℕ) (U0 : List (List ℕ)) (V : List (List (List ℕ))),
  let D : ℕ → ℕ → ℕ := fun i j => (X.getD i []).getD j 0
  let cg : ℕ → ℕ := fun k => (K.getD k []).getD 0 0
  let ci : ℕ → ℕ := fun k => (K.getD k []).getD 1 0
  let cj : ℕ → ℕ := fun k => (K.getD k []).getD 2 0
  let cp : ℕ → ℕ := fun k => (K.getD k []).getD 3 0
  let f : ℕ → ℕ → ℕ → ℕ := fun g i j => ((F.getD g []).getD i []).getD j 0
  let hp : ℕ → ℕ → ℕ → ℕ := fun v t x => ((W.getD v []).getD t []).getD x 0
  let si : ℕ → ℕ → ℕ := fun v t => ci (hp v t 0) + hp v t 1 / 2
  let sj : ℕ → ℕ → ℕ := fun v t => cj (hp v t 0) + hp v t 1 % 2
  let ei : ℕ → ℕ → ℕ := fun v t => ci (hp v t 2) + hp v t 3 / 2
  let ej : ℕ → ℕ → ℕ := fun v t => cj (hp v t 2) + hp v t 3 % 2
  let up : ℕ → ℕ → ℕ := fun v t => if v.testBit (cg (hp v t 0)) = true then f (cg (hp v t 0)) (ei v t) (ej v t) else f (cg (hp v t 0)) (si v t) (sj v t)
  let dn : ℕ → ℕ → ℕ := fun v t => if v.testBit (cg (hp v t 0)) = true then f (cg (hp v t 0)) (si v t) (sj v t) else f (cg (hp v t 0)) (ei v t) (ej v t)
  let gap : ℕ → ℕ → ℕ := fun a b => (a - b) + (b - a)
  let al : ℕ → ℕ → ℕ → ℕ → Bool := fun T i j t => T.testBit (3 * (i * C + j) + t)
  let one : (ℕ → ℕ → ℕ → Bool) → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool := fun a i0 j0 t0 i j t => if i = i0 ∧ j = j0 then decide (t = t0) else a i j t
  let solok : (ℕ → ℕ → ℕ → Bool) → ℕ → ℕ → Prop := fun a M A =>
    (∀ i : ℕ, i < R → ∀ j : ℕ, j < C → i + 1 < R → j + 1 < C →
       (D i j = 1 → M.testBit (i * C + j) = true ∧ A.testBit (i * C + j) = false) ∧
       (D i j = 2 → M.testBit (i * C + j) = false ∧ A.testBit (i * C + j) = true) ∧
       (D i j = 0 →
          (a i j 0 = true ∧ M.testBit (i * C + j) = true ∧ A.testBit (i * C + j) = false) ∨
          (a i j 1 = true ∧ M.testBit (i * C + j) = false ∧ A.testBit (i * C + j) = true) ∨
          (a i j 2 = true ∧ M.testBit (i * C + j) = true ∧ A.testBit (i * C + j) = true) ∨
          (a i j 0 = true ∧ a i j 1 = true ∧ a i j 2 = true ∧ M.testBit (i * C + j) = false ∧ A.testBit (i * C + j) = false))) ∧
    (∀ i : ℕ, i < R → ∀ j : ℕ, j < C → i + 2 < R → j + 2 < C →
       (M.testBit (i * C + j) != M.testBit ((i + 1) * C + (j + 1))) = (A.testBit (i * C + (j + 1)) != A.testBit ((i + 1) * C + j)))
  let l1ok : (ℕ → ℕ → ℕ → Bool) → ℕ → List ℕ → List (List ℕ) → Prop := fun a0 T S0 S =>
    (∀ i : ℕ, i < R → ∀ j : ℕ, j < C → i + 1 < R → j + 1 < C → D i j = 0 →
       (al T i j 0 = true ∨ al T i j 1 = true ∨ al T i j 2 = true) ∧
       (∀ t : ℕ, t < 3 → al T i j t = true →
          a0 i j t = true ∧
          solok (one (al T) i j t) ((S.getD (3 * (i * C + j) + t) []).getD 0 0) ((S.getD (3 * (i * C + j) + t) []).getD 1 0))) ∧
    solok (al T) (S0.getD 0 0) (S0.getD 1 0)
  (R = 4 ∧ 2 ≤ C) ∧
  (∀ i : ℕ, i < R → ∀ j : ℕ, j < C → D i j ≤ 2) ∧
  (∀ k : ℕ, k < K.length →
     ci k + 1 < R ∧ cj k + 1 < C ∧
     (k < G → cg k = k) ∧
     (G ≤ k → cp k < k ∧ cg (cp k) = cg k ∧
        ((ci (cp k) = ci k ∧ (cj (cp k) = cj k + 1 ∨ cj (cp k) + 1 = cj k)) ∨
         (cj (cp k) = cj k ∧ (ci (cp k) = ci k + 1 ∨ ci (cp k) + 1 = ci k)))) ∧
     ((D (ci k) (cj k) = 1 ∧
        ((f (cg k) (ci k) (cj k + 1) = f (cg k) (ci k) (cj k) + 1 ∧ f (cg k) (ci k + 1) (cj k) = f (cg k) (ci k) (cj k) + 1 ∧ f (cg k) (ci k + 1) (cj k + 1) = f (cg k) (ci k) (cj k) + 2) ∨
         (f (cg k) (ci k) (cj k) = f (cg k) (ci k) (cj k + 1) + 1 ∧ f (cg k) (ci k) (cj k) = f (cg k) (ci k + 1) (cj k) + 1 ∧ f (cg k) (ci k) (cj k) = f (cg k) (ci k + 1) (cj k + 1) + 2))) ∨
      (D (ci k) (cj k) = 2 ∧
        ((f (cg k) (ci k) (cj k + 1) = f (cg k) (ci k) (cj k) + 1 ∧ f (cg k) (ci k) (cj k) = f (cg k) (ci k + 1) (cj k) + 1 ∧ f (cg k) (ci k + 1) (cj k + 1) = f (cg k) (ci k) (cj k)) ∨
         (f (cg k) (ci k) (cj k) = f (cg k) (ci k) (cj k + 1) + 1 ∧ f (cg k) (ci k + 1) (cj k) = f (cg k) (ci k) (cj k) + 1 ∧ f (cg k) (ci k + 1) (cj k + 1) = f (cg k) (ci k) (cj k)))))) ∧
  (∀ v : ℕ, v < 2 ^ G →
     (∀ t : ℕ, t < (W.getD v []).length →
        hp v t 0 < K.length ∧ hp v t 2 < K.length ∧ cg (hp v t 0) = cg (hp v t 2) ∧ hp v t 1 < 4 ∧ hp v t 3 < 4) ∧
     ((List.range (W.getD v []).length).map (fun t => dn v t + gap (ei v t) (si v ((t + 1) % (W.getD v []).length)) + gap (ej v t) (sj v ((t + 1) % (W.getD v []).length)))).sum
       < ((List.range (W.getD v []).length).map (fun t => up v t)).sum) ∧
  (∀ i : ℕ, i < R → ∀ j : ℕ, j < C → i + 1 < R → j + 1 < C → D i j = 0 →
     (al T2 i j 0 = true ∨ al T2 i j 1 = true ∨ al T2 i j 2 = true) ∧
     (∀ t : ℕ, t < 3 → al T2 i j t = true →
        l1ok (one (al T2) i j t) (U.getD (3 * (i * C + j) + t) 0) (U0.getD (3 * (i * C + j) + t) []) (V.getD (3 * (i * C + j) + t) []))) ∧
  solok (al T2) (S2.getD 0 0) (S2.getD 1 0)) := by
  rintro ⟨R,C,X,G,K,F,W,T2,S2,U,U0,V,h⟩
  exact PEqualNP.Outside.L_lib_25764.reject R C X G K F W T2 S2 U U0 V h
