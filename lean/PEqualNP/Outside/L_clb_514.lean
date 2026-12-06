import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_514

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def run (gs : List Gate) (w : List Bool) :=
  gs.foldl (fun s g => s ++ [g.op.eval (g.inputs.map (fun j => s.getD j false))]) w

private def ok (gs : List Gate) :=
  ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set _) ∧ g.inputs.length ≤ 2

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
    (hop : op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set _))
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

private theorem notG {r : ℕ} {g : List Gate} {a : Bit r} (ha : Known g a) :
    ∃ h, Next g h 1 ∧ Known h (fun x => !(a x)) := by
  obtain ⟨i,_,hi⟩ := ha
  exact gate g .not (by simp) [i] (by simp) _ (by intro x; simp only [List.map_cons, List.map_nil, hi]; rfl)

private theorem xorG {r : ℕ} {g : List Gate} {a b : Bit r}
    (ha : Known g a) (hb : Known g b) :
    ∃ h, Next g h 4 ∧ Known h (fun x => xor (a x) (b x)) := by
  obtain ⟨g₁,p,u⟩ := andG ha hb
  obtain ⟨g₂,q,v⟩ := notG u
  obtain ⟨g₃,s,t⟩ := orG (carry q (carry p ha)) (carry q (carry p hb))
  obtain ⟨g₄,e,z⟩ := andG t (carry s v)
  refine ⟨_,chain (chain (chain p q (le_refl _)) s (le_refl _)) e (by decide),?_⟩
  convert z using 1
  funext x
  cases a x <;> cases b x <;> rfl

private theorem muxG {r : ℕ} {g : List Gate} {a b c : Bit r}
    (ha : Known g a) (hb : Known g b) (hc : Known g c) :
    ∃ h, Next g h 4 ∧ Known h (fun x => if a x then b x else c x) := by
  obtain ⟨g₁,p,u⟩ := notG ha
  obtain ⟨g₂,q,v⟩ := andG u (carry p hc)
  obtain ⟨g₃,s,t⟩ := andG (carry q (carry p ha)) (carry q (carry p hb))
  obtain ⟨g₄,e,z⟩ := orG t (carry s v)
  refine ⟨_,chain (chain (chain p q (le_refl _)) s (le_refl _)) e (by decide),?_⟩
  convert z using 1
  funext x
  cases a x <;> cases b x <;> cases c x <;> rfl

private theorem many {r m : ℕ} (n : ℕ) (g : List Gate) (f : Fin m → Bit r)
    (one : ∀ i h u, Next g h u → ∃ l, Next h l n ∧ Known l (f i)) :
    ∃ h, Next g h (m*n) ∧ ∀ i, Known h (f i) := by
  induction m with
  | zero => exact ⟨g, by simpa using same g, fun i => i.elim0⟩
  | succ m ih =>
    obtain ⟨h,p,v⟩ := ih (fun i => f i.castSucc) (fun i => one i.castSucc)
    obtain ⟨l,q,z⟩ := one (Fin.last m) h _ p
    exact ⟨l,chain p q (by rw [Nat.succ_mul]),Fin.lastCases z (fun i => carry q (v i))⟩

private abbrev F := ZMod 2
private abbrev Input (r : ℕ) := Fin r → Bool
private def bit (a : F) : Bool := decide (a = 1)

private theorem bin (a : F) : a = 0 ∨ a = 1 := by revert a; decide
private theorem bitMul (a b : F) : bit (a*b) = (bit a && bit b) := by revert a b; decide
private theorem bitSub (a b : F) : bit (a-b) = xor (bit a) (bit b) := by revert a b; decide

private theorem subG {r : ℕ} {g : List Gate} {a b c : Input r → F}
    (ha : Known g (fun x => bit (a x))) (hb : Known g (fun x => bit (b x)))
    (hc : Known g (fun x => bit (c x))) :
    ∃ h, Next g h 5 ∧ Known h (fun x => bit (a x - b x * c x)) := by
  obtain ⟨h,p,t⟩ := andG hb hc
  obtain ⟨l,q,z⟩ := xorG (carry p ha) t
  exact ⟨l,chain p q (by decide),by simpa only [bitSub,bitMul] using z⟩

private theorem grid {m k r : ℕ} (n : ℕ) (g : List Gate) (f : Fin m → Fin k → Bit r)
    (one : ∀ j i h u, Next g h u → ∃ l, Next h l n ∧ Known l (f j i)) :
    ∃ h, Next g h (m*(k*n)) ∧ ∀ j i, Known h (f j i) := by
  induction m with
  | zero => exact ⟨g, by simpa using same g, fun j => j.elim0⟩
  | succ m ih =>
    obtain ⟨h,p,v⟩ := ih (fun j => f j.castSucc) (fun j => one j.castSucc)
    obtain ⟨l,q,z⟩ := many n h (f (Fin.last m))
      (fun i h' _ pp => one _ i h' _ (chain p pp (le_refl _)))
    exact ⟨l,chain p q (by rw [Nat.succ_mul]),Fin.lastCases z (fun j i => carry q (v j i))⟩

private theorem pivot {m k r : ℕ} (g : List Gate)
    (a : Fin m → Fin (k+1) → Input r → F)
    (zeroBit : Known g (fun _ : Input r => bit 0))
    (ha : ∀ j i, Known g (fun x => bit (a j i x))) :
    ∃ h, ∃ p : Fin k → Input r → F, Next g h (m*(k*4)) ∧ (∀ i, Known h (fun x => bit (p i x))) ∧
      ∀ x, (∀ j, a j 0 x = 0) ∨ ∃ j, a j 0 x = 1 ∧ ∀ i : Fin k, p i x = a j i.succ x := by
  induction m with
  | zero => exact ⟨g,fun _ _ => 0,by simpa using same g,fun _ => zeroBit,fun _ => Or.inl (fun j => j.elim0)⟩
  | succ m ih =>
    obtain ⟨h,p,e,hp,hs⟩ := ih (fun j => a j.castSucc) (fun j => ha j.castSucc)
    let j := Fin.last m
    let pick (i : Fin k) (x : Input r) := if a j 0 x = 1 then a j i.succ x else p i x
    obtain ⟨l,q,hq⟩ := many 4 h (fun i x => bit (pick i x)) (by
      intro i l n t
      obtain ⟨l',t',ht⟩ := muxG (carry t (carry e (ha j 0))) (carry t (carry e (ha j i.succ)))
        (carry t (hp i))
      refine ⟨l',t',?_⟩
      convert ht using 1
      funext x
      by_cases hh : a j 0 x = 1 <;> simp [bit,pick,hh])
    refine ⟨l,pick,chain e q (by rw [Nat.succ_mul]),hq,fun x => ?_⟩
    rcases bin (a j 0 x) with hj | hj
    · rcases hs x with hall | ⟨i,hi,hrow⟩
      · exact Or.inl (Fin.lastCases hj hall)
      · exact Or.inr ⟨i.castSucc,hi,fun t => by simpa [pick,hj] using hrow t⟩
    · exact Or.inr ⟨j,hj,fun t => by simp [pick,hj]⟩

private def val {k : ℕ} (a : Fin (k+1) → F) (y : Fin k → F) :=
  (∑ i, a i.castSucc * y i) + a (Fin.last k)

private theorem valSucc {k : ℕ} (a : Fin (k+2) → F) (y : Fin (k+1) → F) :
    val a y = a 0 * y 0 + val (fun i => a i.succ) (fun i => y i.succ) := by
  rw [val,Fin.sum_univ_succ]
  change (_ + _) + _ = _ + (_ + _)
  exact add_assoc ..

private theorem valSub {k : ℕ} (a p : Fin (k+1) → F) (c : F) (y : Fin k → F) :
    val (fun i => a i - c * p i) y = val a y - c * val p y := by
  simp only [val,sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum]
  ring

private def Sol {m k : ℕ} (a : Fin m → Fin (k+1) → F) :=
  ∃ y : Fin k → F, ∀ j, val (a j) y = 0

private theorem lowerSol {m k : ℕ} (a : Fin m → Fin (k+2) → F) (p : Fin (k+1) → F)
    (hp : (∀ j, a j 0 = 0) ∨ ∃ j, a j 0 = 1 ∧ ∀ i, p i = a j i.succ) :
    Sol a ↔ Sol (fun j i => a j i.succ - a j 0 * p i) := by
  constructor
  · rintro ⟨y,hy⟩
    let z (i : Fin k) := y i.succ
    have eqn (j : Fin m) : a j 0 * y 0 + val (fun i => a j i.succ) z = 0 := by
      simpa only [valSucc (a j) y] using hy j
    refine ⟨z,fun j => ?_⟩
    rw [valSub]
    rcases hp with h | ⟨u,hu,hp⟩
    · simpa [h j] using eqn j
    · have he := eqn u
      rw [hu,one_mul,← funext hp] at he
      linear_combination eqn j - a j 0 * he
  · rintro ⟨z,hz⟩
    refine ⟨Fin.cons (-val p z) z, fun j => ?_⟩
    have he := hz j
    rw [valSub] at he
    rw [valSucc]
    simpa [Fin.cons_zero,Fin.cons_succ,sub_eq_add_neg,add_comm] using he

private theorem zeroCase {r m : ℕ} (g : List Gate) (a : Fin m → Input r → F)
    (hz : Known g (fun _ : Input r => false)) (ha : ∀ j, Known g (fun x => bit (a j x))) :
    ∃ h, Next g h m ∧ Known h (fun x => decide (¬ ∀ j, a j x = 0)) := by
  classical
  induction m with
  | zero => exact ⟨g,same g,by simpa using hz⟩
  | succ m ih =>
    obtain ⟨h,p,hp⟩ := ih (fun j => a j.castSucc) (fun j => ha j.castSucc)
    obtain ⟨l,q,hl⟩ := orG hp (carry p (ha (Fin.last m)))
    refine ⟨l,chain p q (le_refl _),?_⟩
    convert hl using 1
    funext x
    simp only [Fin.forall_fin_succ']
    rcases bin (a (Fin.last m) x) with hj | hj <;> simp [bit,hj]

open Classical in
private theorem solve {r m k : ℕ} (g : List Gate)
    (a : Fin m → Fin (k+1) → Input r → F)
    (hz : Known g (fun _ : Input r => false))
    (ha : ∀ j i, Known g (fun x => bit (a j i x))) :
    ∃ h, Next g h (m*((k+1)*(5*k+1))) ∧
      Known h (fun x => decide (¬ Sol (fun j i => a j i x))) := by
  classical
  induction k generalizing g with
  | zero =>
    obtain ⟨h,p,v⟩ := zeroCase g (fun j => a j 0) hz (fun j => ha j 0)
    refine ⟨h,by simpa using p,?_⟩
    simpa [Sol,val] using v
  | succ k ih =>
    obtain ⟨h,p,e,hp,hs⟩ := pivot g a hz ha
    let b (j : Fin m) (i : Fin (k+1)) (x : Input r) := a j i.succ x - a j 0 x * p i x
    obtain ⟨l,q,hl⟩ := grid 5 h (fun j i x => bit (b j i x)) (by
      intro j i t n he
      exact subG (carry he (carry e (ha j i.succ))) (carry he (carry e (ha j 0))) (carry he (hp i)))
    obtain ⟨l',q',hl'⟩ := ih l b (carry q (carry e hz)) hl
    refine ⟨l',chain (chain e q (le_refl _)) q' ?_,?_⟩
    · ring_nf
      omega
    · convert hl' using 1
      funext x
      simp only [b,lowerSol (fun j i => a j i x) (fun i => p i x) (hs x)]

private theorem compress {d r : ℕ} (a : Matrix (Fin r) (Fin d) F) :
    ∃ k ≤ min d r, ∃ c : Matrix (Fin r) (Fin k) F, Set.range c.mulVec = Set.range a.mulVec := by
  classical
  let U := a.mulVecLin.range
  let E := (Module.finBasis F U).equivFun.symm
  let L := U.subtype.comp E.toLinearMap
  refine ⟨Module.finrank F U,le_min a.rank_le_width a.rank_le_height,LinearMap.toMatrix' L,?_⟩
  ext v
  constructor
  · rintro ⟨y, rfl⟩
    rw [LinearMap.toMatrix'_mulVec]
    exact (E y).property
  · rintro ⟨y,rfl⟩
    let u : U := a.mulVecLin.rangeRestrict y
    refine ⟨E.symm u,?_⟩
    rw [LinearMap.toMatrix'_mulVec]
    change (E (E.symm u)).val = _
    rw [E.apply_symm_apply]
    rfl

private theorem bounded {r k : ℕ}
    (c : Matrix (Fin r) (Fin k) F) (b : Fin r → F) :
    HasCircuitSize r (fun x => decide (¬ ∃ y : Fin k → F, ∀ j, x j = true → c.mulVec y j = b j))
      (1+r*((k+1)*(5*k+1))) := by
  classical
  let coeff (j : Fin r) : Fin (k+1) → F := Fin.lastCases (-b j) (c j)
  let a (j : Fin r) (i : Fin (k+1)) (x : Input r) := if x j then coeff j i else 0
  have eqn (x : Input r) (y : Fin k → F) (j : Fin r) :
      val (fun i => a j i x) y = 0 ↔ (x j = true → c.mulVec y j = b j) := by
    have test : ∀ u v : F, u + v = 0 ↔ u = v := by decide
    cases hj : x j <;> simp [a,coeff,val,hj,Matrix.mulVec,dotProduct,test]
  obtain ⟨g,e,hz⟩ := gate (r := r) [] .or (by simp) [] (by simp) (fun _ => false) (by simp [GateOp.eval])
  have knownInput (j : Fin r) : Known g (fun x => x j) := by
    apply carry e
    exact ⟨j,by simp,fun x => by simp [run,List.getD_eq_getElem?_getD,j.isLt]⟩
  have ha (j : Fin r) (i : Fin (k+1)) : Known g (fun x => bit (a j i x)) := by
    rcases bin (coeff j i) with h | h
    · simpa [a,h,bit] using hz
    · convert knownInput j using 1
      funext x
      cases h' : x j <;> simp [a,h,h',bit]
  obtain ⟨l,q,i,_,hv⟩ := solve g a hz ha
  obtain ⟨t,ht,hok,hlen⟩ := chain e q (le_refl _)
  simp only [List.nil_append] at ht
  subst l
  refine ⟨⟨t,i⟩,hok,hlen,fun x => ?_⟩
  change (run t (List.ofFn x)).getD i false = _
  rw [hv]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact not_congr (exists_congr (fun y => forall_congr' (eqn x y)))

end PEqualNP.Outside.L_clb_514

theorem PEqualNP.Outside.L_clb_514 : ∀ (r d : ℕ) (a : Fin r → Fin d → ZMod 2) (b : Fin r → ZMod 2),
  PEqualNP.MetaComplexity.HasCircuitSize r
    (fun x : Fin r → Bool =>
      decide (¬ ∃ y : Fin d → ZMod 2, ∀ j : Fin r, x j = true → ∑ i : Fin d, a j i * y i = b j))
    (r * (min d r + 1) * (8 * min d r + 11)) := by
  open PEqualNP.Outside.L_clb_514 in
  classical
  intro r d a b
  cases r with
  | zero =>
    refine ⟨⟨[],0⟩,by simp [PEqualNP.MetaComplexity.FanInTwo],by simp [PEqualNP.CircuitLowerBounds.Circuit.size],?_⟩
    intro x
    simp [PEqualNP.CircuitLowerBounds.Circuit.eval,PEqualNP.CircuitLowerBounds.Circuit.wires]
  | succ r =>
    let A : Matrix (Fin (r+1)) (Fin d) (ZMod 2) := a
    obtain ⟨k,hk,c,he⟩ := compress A
    obtain ⟨C,hC,hs,hv⟩ := bounded c b
    refine ⟨C,hC,hs.trans ?_,fun x => ?_⟩
    · let n := min d (r+1)
      change 1 + (r+1)*((k+1)*(5*k+1)) ≤ (r+1)*(n+1)*(8*n+11)
      have hm := Nat.mul_le_mul (Nat.add_le_add_right hk 1) (show 5*k+1 ≤ 5*n+1 by dsimp [n]; omega)
      calc
        _ ≤ 1 + (r+1)*((n+1)*(5*n+1)) := by gcongr
        _ ≤ _ := by ring_nf; omega
    · rw [hv]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      apply not_congr
      constructor
      · rintro ⟨y,hy⟩
        obtain ⟨z,hz⟩ := he.subset (Set.mem_range_self y)
        exact ⟨z,fun j hj => (congrFun hz j).trans (hy j hj)⟩
      · rintro ⟨y,hy⟩
        obtain ⟨z,hz⟩ := he.symm.subset (Set.mem_range_self y)
        exact ⟨z,fun j hj => (congrFun hz j).trans (hy j hj)⟩
