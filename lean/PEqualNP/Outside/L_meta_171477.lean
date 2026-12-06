import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171477

open MetaComplexity

private def count {n} (D : Fin n → Bool) : DMFormula n → ℕ
  | .lit i _ => if D i then 1 else 0
  | .and f g | .or f g => count D f + count D g

private noncomputable def joinVals {X : Type} (op : Bool → Bool → Bool)
    (A B : Finset (X → Bool)) : Finset (X → Bool) := by
  classical
  exact A ∪ B ∪ (A ×ˢ B).image (fun z x => op (z.1 x) (z.2 x))

private theorem joinSize {X : Type} (op : Bool → Bool → Bool)
    (A B : Finset (X → Bool)) :
    (joinVals op A B).card + 1 ≤ (A.card + 1) * (B.card + 1) := by
  classical
  unfold joinVals
  have h := Finset.card_union_le (A ∪ B) ((A ×ˢ B).image (fun z x => op (z.1 x) (z.2 x)))
  have h' := Finset.card_image_le (s := A ×ˢ B) (f := fun z x => op (z.1 x) (z.2 x))
  rw [Finset.card_product] at h'
  nlinarith [Finset.card_union_le A B]

private noncomputable def vals {n} {X : Type} (D : Fin n → Bool) (v : Fin n → X → Bool) :
    DMFormula n → Finset (X → Bool)
  | .lit i b => if D i then {fun x => if b then v i x else !(v i x)} else ∅
  | .and f g => joinVals (· && ·) (vals D v f) (vals D v g)
  | .or f g => joinVals (· || ·) (vals D v f) (vals D v g)

private theorem valsSize {n} {X : Type} (D : Fin n → Bool) (v : Fin n → X → Bool)
    (f : DMFormula n) : (vals D v f).card + 1 ≤ 2 ^ count D f := by
  induction f with
  | lit i b => cases h : D i <;> simp [vals, count, h]
  | and f g hf hg | or f g hf hg =>
    simp only [vals, count, pow_add]
    exact (joinSize _ _ _).trans (Nat.mul_le_mul hf hg)

private def represents {X : Type} (A : Finset (X → Bool)) (v : X → Bool) : Prop :=
  (∃ c : Bool, v = fun _ => c) ∨ v ∈ A

private theorem joinRep {X : Type} {A B : Finset (X → Bool)} {u v : X → Bool}
    (b : Bool) (hu : represents A u) (hv : represents B v) :
    let op := if b then Bool.and else Bool.or
    represents (joinVals op A B) (fun x => op (u x) (v x)) := by
  classical
  dsimp only
  rcases hu with ⟨c,rfl⟩ | hu <;> rcases hv with ⟨d,rfl⟩ | hv
  · exact Or.inl ⟨_,rfl⟩
  · cases b <;> cases c <;> simp_all [represents, joinVals]
  · cases b <;> cases d <;> simp_all [represents, joinVals]
  · right
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨(_, _), Finset.mem_product.mpr ⟨hu,hv⟩, rfl⟩

private theorem valsRep {n} {X : Type} (D : Fin n → Bool) (v z : Fin n → X → Bool)
    (hz : ∀ i, if D i then z i = v i else ∃ c, z i = fun _ => c)
    (f : DMFormula n) : represents (vals D v f) (fun x => f.eval (fun i => z i x)) := by
  induction f with
  | lit i b =>
    have h := hz i
    cases hd : D i <;> simp only [hd, Bool.false_eq_true, ite_false, ite_true] at h
    · obtain ⟨c,h⟩ := h
      exact Or.inl ⟨if b then c else !c, by simp [DMFormula.eval,h]⟩
    · right
      simp [vals, DMFormula.eval, hd,h]
  | and f g hf hg => exact joinRep true hf hg
  | or f g hf hg => exact joinRep false hf hg

private theorem manyVals {n} {X : Type} [Fintype X] (hx : 2 ≤ Fintype.card X)
    (D : Fin n → Bool) (v : Fin n → X → Bool) (f : DMFormula n)
    (h : ∀ M : X → Bool, ∃ z : Fin n → X → Bool,
      (∀ i, if D i then z i = v i else ∃ c, z i = fun _ => c) ∧
      ∀ x, f.eval (fun i => z i x) = M x) :
    Fintype.card X ≤ count D f := by
  classical
  let A := vals D v f
  let B := (Finset.univ : Finset Bool).image (fun c (_ : X) => c)
  have hall : A ∪ B = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro M
    obtain ⟨z,hz,he⟩ := h M
    have hr := valsRep D v z hz f
    rw [show (fun x => f.eval (fun i => z i x)) = M from funext he] at hr
    rcases hr with ⟨c,rfl⟩ | hm
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ c))
    · exact Finset.mem_union_left _ hm
  have hcard := Finset.card_union_le A B
  rw [hall] at hcard
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool] at hcard
  have hb : B.card ≤ 2 := Finset.card_image_le.trans (by simp)
  have ha : A.card + 1 ≤ 2 ^ count D f := valsSize D v f
  by_contra! hlt
  have ht := Nat.pow_le_pow_right (by decide : 0 < 2) (show count D f + 1 ≤ Fintype.card X by omega)
  have hl := Nat.pow_le_pow_right (by decide : 0 < 2) hx
  rw [pow_succ] at ht
  omega

private abbrev Ed (n : ℕ) := (j : Fin n) × Fin j.val

private abbrev N (n : ℕ) := n * (n - 1) / 2

private theorem stepN (j : ℕ) : N j + j = N (j+1) := by
  simp only [N, ← Nat.choose_two_right]
  simpa [Nat.add_comm] using (Nat.choose_succ_succ j 1).symm

private theorem monoN {i j : ℕ} (h : i ≤ j) : N i ≤ N j := by
  simpa only [N, ← Nat.choose_two_right] using Nat.choose_le_choose 2 h

private def enc {n} (e : Ed n) : Fin (N n) :=
  ⟨N e.1.val + e.2.val, (Nat.add_lt_add_left e.2.isLt _).trans_le
    ((stepN _).le.trans (monoN e.1.isLt))⟩

private theorem encInj {n} : Function.Injective (@enc n) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ he
  have h := congrArg Fin.val he
  change N i.val + u.val = N j.val + v.val at h
  have aux {b c : Fin n} (t : Fin b.val) (hbc : b < c) : N b.val + t.val < N c.val :=
    (Nat.add_lt_add_left t.isLt _).trans_le ((stepN _).le.trans (monoN hbc))
  have hij : i = j := by
    rcases lt_trichotomy i j with hh | hh | hh
    · have := aux u hh
      omega
    · exact hh
    · have := aux v hh
      omega
  subst j
  have : u = v := Fin.ext (by omega)
  simp [this]

private noncomputable def edgeEquiv (n : ℕ) : Ed n ≃ Fin (N n) :=
  Equiv.ofBijective enc ((Fintype.bijective_iff_injective_and_card enc).2 ⟨encInj, by
    simp only [Ed,Fintype.card_sigma,Fintype.card_fin]
    exact (Fin.sum_univ_eq_sum_range id n).trans (Finset.sum_range_id n)⟩)

private def lo {n} (e : Ed n) : Fin n := ⟨e.2, e.2.isLt.trans e.1.isLt⟩

private noncomputable def graphBit {n} (R : Fin n → Fin n → Bool) (i : Fin (N n)) : Bool :=
  let e := (edgeEquiv n).symm i
  R (lo e) e.1

private theorem readBit {n} (R : Fin n → Fin n → Bool) (i j : Fin n) (h : i.val < j.val) :
    (List.ofFn (graphBit R)).getD (N j.val + i.val) false = R i j := by
  let e : Ed n := ⟨j,⟨i,h⟩⟩
  have hb : N j.val + i.val < N n := (enc e).isLt
  rw [List.getD_eq_getElem, List.getElem_ofFn]
  · change (let t := (edgeEquiv n).symm (edgeEquiv n e); R (lo t) t.1) = _
    rw [Equiv.symm_apply_apply]
    rfl
  · simpa using hb

private abbrev Addr (a : ℕ) := Fin a → Fin 3
private abbrev Test (a : ℕ) := Bool → Addr a
private abbrev Label (a : ℕ) := Bool × Fin a × Fin 3
private abbrev Vertex (a d : ℕ) := (Unit ⊕ Label a) ⊕ ((Bool × Addr a) ⊕ Fin d)
private abbrev Color (a d : ℕ) := (Unit ⊕ (Bool × Fin a)) ⊕ (Bool ⊕ Fin d)

private def ctr {a d} : Vertex a d := .inl (.inl ())
private def lab {a d} (l : Label a) : Vertex a d := .inl (.inr l)
private def sel {a d} (b : Bool) (w : Addr a) : Vertex a d := .inr (.inl (b,w))
private def pad {a d} (i : Fin d) : Vertex a d := .inr (.inr i)

private def color {a d} : Vertex a d → Color a d
  | .inl (.inl _) => .inl (.inl ())
  | .inl (.inr (b,i,_)) => .inl (.inr (b,i))
  | .inr (.inl (b,_)) => .inr (.inl b)
  | .inr (.inr i) => .inr (.inr i)

private def testOf {a} (u v : Addr a) : Test a := fun b => if b then v else u

private def req {a d} (M : Test a → Bool) (q : Test a) : Vertex a d → Vertex a d → Prop
  | .inl (.inl _), .inl (.inr (b,i,t)) => q b i = t
  | .inr (.inl (b,w)), .inl (.inr (c,i,t)) => b = c → w i = t
  | .inr (.inl (false,u)), .inr (.inl (true,v)) => M (testOf u v) = true
  | _, _ => True

private noncomputable def adj {a d} (M : Test a → Bool) (q : Test a) (u v : Vertex a d) : Bool := by
  classical
  exact decide (color u ≠ color v ∧ req M q u v ∧ req M q v u)

private theorem adjSym {a d} (M : Test a → Bool) (q : Test a) (u v : Vertex a d) :
    adj M q u v = adj M q v u := by
  classical
  simp only [adj, decide_eq_decide]
  tauto

private def chosen {a d} (q : Test a) : Color a d → Vertex a d
  | .inl (.inl _) => ctr
  | .inl (.inr (b,i)) => lab (b,i,q b i)
  | .inr (.inl b) => sel b (q b)
  | .inr (.inr i) => pad i

private theorem chosenColor {a d} (q : Test a) (c : Color a d) :
    color (chosen q c) = c := by
  rcases c with ((⟨⟩|⟨_,_⟩)|(_|_)) <;> rfl

private theorem chosenReq {a d} {M : Test a → Bool} {q : Test a} (h : M q = true)
    (c c' : Color a d) : req M q (chosen q c) (chosen q c') := by
  have he : testOf (q false) (q true) = q := by funext b; cases b <;> rfl
  rcases c with ((⟨⟩|⟨b,i⟩)|(b|i)) <;> rcases c' with ((⟨⟩|⟨t,j⟩)|(t|j)) <;>
    simp [chosen, ctr, lab, sel, pad, req] <;>
    first | rintro rfl; rfl | cases b <;> cases t <;> simp [he,h]

private theorem colorCard (a d : ℕ) : Fintype.card (Color a d) = 2*a+3+d := by
  simp [Color]; omega

private theorem recover {a d} (M : Test a → Bool) (q : Test a)
    (v : Color a d → Vertex a d) (hc : ∀ c, color (v c) = c)
    (hr : ∀ c c', c ≠ c' → req M q (v c) (v c')) : M q = true := by
  let C : Color a d := .inl (.inl ())
  let L (b : Bool) (i : Fin a) : Color a d := .inl (.inr (b,i))
  let W (b : Bool) : Color a d := .inr (.inl b)
  have hC : v C = ctr := by
    have h := hc C
    rcases hv : v C with ((⟨⟩|⟨b,i,t⟩)|(⟨b,w⟩|j)) <;> simp [hv,color,C] at h
    rfl
  have hL (b i) : v (L b i) = lab (b,i,q b i) := by
    have h := hc (L b i)
    have r := hr C (L b i) (by simp [C,L])
    rw [hC] at r
    rcases hv : v (L b i) with ((⟨⟩|⟨b',i',t⟩)|(⟨b',w⟩|j)) <;>
      simp [hv,color,L] at h
    obtain ⟨rfl,rfl⟩ := h
    have ht : q b' i' = t := by simpa only [hv,ctr,req] using r
    rw [ht]
    rfl
  have hW (b) : v (W b) = sel b (q b) := by
    have h := hc (W b)
    rcases hv : v (W b) with ((⟨⟩|⟨b',i,t⟩)|(⟨b',w⟩|j)) <;>
      simp [hv,color,W] at h
    subst b'
    have hw : w = q b := by
      funext i
      have r := hr (W b) (L b i) (by simp [W,L])
      simpa [hv,hL,lab,req] using r
    simp [sel,hw]
  have r := hr (W false) (W true) (by simp [W])
  rw [hW,hW] at r
  have he : testOf (q false) (q true) = q := by funext b; cases b <;> rfl
  simpa [sel,req,he] using r

private theorem realize {A B : Type} [Fintype A] [Fintype B] [Nonempty B] {n}
    (p : A ↪ Fin n) (hsize : Fintype.card A + Fintype.card B ≤ n) :
    ∃ g : Fin n → A ⊕ B, Function.Surjective g ∧ ∀ i x, g i = .inl x ↔ i = p x := by
  classical
  let R := Set.range p
  let e := Equiv.ofInjective p p.injective
  have hcard : Fintype.card B ≤ Fintype.card ↥(Rᶜ) := by
    rw [Fintype.card_compl_set, ← Fintype.card_congr e, Fintype.card_fin]
    omega
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le hcard
  let t := Function.invFun j
  have ht := Function.leftInverse_invFun j.injective
  let g (i : Fin n) : A ⊕ B := if h : i ∈ R then .inl (e.symm ⟨i,h⟩) else .inr (t ⟨i,h⟩)
  have hp (x) : g (p x) = .inl x := by
    have h : p x ∈ R := ⟨x,rfl⟩
    simp only [g,dite_eq_left h]
    exact congrArg Sum.inl (e.symm_apply_apply x)
  refine ⟨g, ?_, ?_⟩
  · rintro (x|y)
    · exact ⟨p x,hp x⟩
    · exact ⟨(j y).val, by simpa only [g,dite_eq_right (j y).property] using congrArg Sum.inr (ht y)⟩
  · intro i x
    refine ⟨?_, fun h => h ▸ hp x⟩
    intro h
    by_cases hi : i ∈ R
    · simp only [g,dite_eq_left hi,Sum.inl.injEq] at h
      have he := e.symm_apply_eq.mp h
      exact congrArg Subtype.val he
    · simp [g,hi] at h

private abbrev cliquePred {n} (k : ℕ) (x : Fin (N n) → Bool) :=
  ∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, i.val < j.val →
    (List.ofFn x).getD (N j.val + i.val) false = true

private theorem graphEval {n a d k} (g : Fin n → Vertex a d) (hg : Function.Surjective g)
    (hk : Fintype.card (Color a d) = k) (M : Test a → Bool) (q : Test a) :
    cliquePred k (graphBit (fun i j => adj M q (g i) (g j))) ↔ M q = true := by
  classical
  constructor
  · rintro ⟨S,hS,hed⟩
    have ha (i j : S) (hij : i ≠ j) : adj M q (g i) (g j) = true := by
      have hn : i.val ≠ j.val := fun h => hij (Subtype.ext h)
      rcases lt_or_gt_of_ne hn with h|h
      · exact (readBit _ i.val j.val h).symm.trans (hed i i.property j j.property h)
      · rw [adjSym]
        exact (readBit _ j.val i.val h).symm.trans (hed j j.property i i.property h)
    let f (i : S) := color (g i)
    have hin : Function.Injective f := by
      intro i j hf
      by_contra hn
      have h := ha i j hn
      simp only [adj,decide_eq_true_eq] at h
      exact h.1 hf
    have hbij := (Fintype.bijective_iff_injective_and_card f).2 ⟨hin,by simp [hS,hk]⟩
    let e := Equiv.ofBijective f hbij
    refine recover M q (fun c => g (e.symm c)) (fun c => e.apply_symm_apply c) ?_
    intro c c' hcc
    have h := ha (e.symm c) (e.symm c') (fun h => hcc (e.symm.injective h))
    exact (of_decide_eq_true h).2.1
  · intro h
    let t (c : Color a d) := Function.surjInv hg (chosen q c)
    have ht (c) : g (t c) = chosen q c := Function.surjInv_eq hg _
    have hin : Function.Injective t := by
      intro c c' hh
      have eq := congrArg (fun i => color (g i)) hh
      simpa only [ht,chosenColor] using eq
    refine ⟨Finset.univ.image t, by rw [Finset.card_image_of_injective _ hin,Finset.card_univ,hk], ?_⟩
    intro i hi j hj hij
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨c',_,rfl⟩ := Finset.mem_image.mp hj
    rw [readBit _ _ _ hij]
    have hc : c ≠ c' := fun hh => (Nat.ne_of_lt hij) (congrArg (fun x => (t x).val) hh)
    simp [adj,ht,chosenColor,hc,chosenReq h]

private def reads {a d} : Vertex a d → Vertex a d → Option (Label a)
  | .inl (.inl _), .inl (.inr l) => some l
  | .inl (.inr l), .inl (.inl _) => some l
  | _, _ => none

private theorem readsSome {a d} (u v : Vertex a d) (l : Label a) :
    reads u v = some l ↔ (u = ctr ∧ v = lab l) ∨ (v = ctr ∧ u = lab l) := by
  rcases u with ((⟨⟩|l')|(s|i)) <;> rcases v with ((⟨⟩|l'')|(s'|j)) <;> simp [reads,ctr,lab]

private def digit {a} (l : Label a) (q : Test a) : Bool := decide (q l.1 l.2.1 = l.2.2)

private theorem adjRead {a d} {u v : Vertex a d} {l : Label a} (h : reads u v = some l)
    (M : Test a → Bool) (q : Test a) : adj M q u v = digit l q := by
  rcases (readsSome _ _ _).1 h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp [ctr,lab,adj,req,color,digit]

private theorem reqFixed {a d} {u v : Vertex a d} (h : reads u v = none)
    (M : Test a → Bool) (q q' : Test a) : req M q u v ↔ req M q' u v := by
  rcases u with ((⟨⟩|l)|(⟨b,w⟩|i)) <;> rcases v with ((⟨⟩|l')|(⟨b',w'⟩|j)) <;>
    first | rfl | contradiction | cases b <;> cases b' <;> rfl

private theorem readsComm {a d} (u v : Vertex a d) : reads u v = reads v u := by
  rcases u with ((⟨⟩|l)|(s|i)) <;> rcases v with ((⟨⟩|l')|(s'|j)) <;> rfl

private theorem adjFixed {a d} {u v : Vertex a d} (h : reads u v = none)
    (M : Test a → Bool) (q q' : Test a) : adj M q u v = adj M q' u v := by
  classical
  simp only [adj,decide_eq_decide]
  rw [reqFixed h M q q', reqFixed ((readsComm v u).trans h) M q q']

private noncomputable def starAt {n a} (p : (Unit ⊕ Label a) ↪ Fin n)
    (e : Ed n) : Option (Label a) := by
  classical
  exact if h : ∃ l, (e.1 = p (.inl ()) ∧ lo e = p (.inr l)) ∨
      (lo e = p (.inl ()) ∧ e.1 = p (.inr l)) then some h.choose else none

private theorem starReads {n a d} {p : (Unit ⊕ Label a) ↪ Fin n} {g : Fin n → Vertex a d}
    (hp : ∀ i x, g i = .inl x ↔ i = p x) (e : Ed n) :
    reads (g (lo e)) (g e.1) = starAt p e := by
  classical
  have he (l : Label a) : reads (g (lo e)) (g e.1) = some l ↔
      (e.1 = p (.inl ()) ∧ lo e = p (.inr l)) ∨
      (lo e = p (.inl ()) ∧ e.1 = p (.inr l)) := by
    rw [readsSome]
    simp only [ctr,lab,hp]
    tauto
  unfold starAt
  split
  next h => exact (he _).2 h.choose_spec
  next h =>
    cases hv : reads (g (lo e)) (g e.1) with
    | none => rfl
    | some l => exact False.elim (h ⟨l,(he l).1 hv⟩)

private theorem starBound {n a d k} (ha : 2 ≤ a) (hk : Fintype.card (Color a d) = k)
    (hsz : Fintype.card (Unit ⊕ Label a) + Fintype.card ((Bool × Addr a) ⊕ Fin d) ≤ n)
    (p : (Unit ⊕ Label a) ↪ Fin n) (f : DMFormula (N n))
    (hf : ∀ x, f.eval x = decide (cliquePred k x)) :
    9 ^ a ≤ count (fun i => (starAt p ((edgeEquiv n).symm i)).isSome) f := by
  classical
  obtain ⟨g,hg,hp⟩ := realize p hsz
  let key (i : Fin (N n)) := starAt p ((edgeEquiv n).symm i)
  let v (i : Fin (N n)) (q : Test a) := ((key i).map (fun l => digit l q)).getD false
  have hcard : Fintype.card (Test a) = 9 ^ a := by
    simp only [Test,Addr,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  rw [← hcard]
  apply manyVals (v := v)
  · rw [hcard]
    exact (by decide : 2 ≤ 9^2).trans (Nat.pow_le_pow_right (by decide) ha)
  intro M
  let z (i : Fin (N n)) (q : Test a) := graphBit (fun u w => adj M q (g u) (g w)) i
  refine ⟨z, ?_, ?_⟩
  · intro i
    change if (key i).isSome then z i = v i else ∃ c, z i = fun _ => c
    let e := (edgeEquiv n).symm i
    have hh : reads (g (lo e)) (g e.1) = key i := starReads hp e
    cases h : key i with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
      refine ⟨z i (fun _ _ => 0), funext (fun q => ?_)⟩
      exact adjFixed (hh.trans h) M q _
    | some l =>
      simp only [Option.isSome_some, ite_true]
      funext q
      change adj M q (g (lo e)) (g e.1) = _
      rw [adjRead (hh.trans h)]
      simp [v,h]
  · intro q
    rw [hf]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact graphEval g hg hk M q

private abbrev Bl (n a : ℕ) := (j : Fin n) × Fin (j.val / (6*a))

private noncomputable def digitIx (a : ℕ) : Label a ≃ Fin (6*a) :=
  Fintype.equivFinOfCardEq (by simp [Label]; omega)

private noncomputable def offset {n a} (b : Bl n a) (l : Label a) : ℕ :=
  6*a*b.2.val + (digitIx a l).val

private theorem offsetLt {n a} (b : Bl n a) (l : Label a) : offset b l < b.1.val := by
  have ht := Nat.mul_le_mul_left (6*a) b.2.isLt
  rw [Nat.mul_succ] at ht
  have hd := Nat.div_mul_le_self b.1.val (6*a)
  rw [Nat.mul_comm] at hd
  have := (digitIx a l).isLt
  unfold offset
  omega

private noncomputable def pin {n a} (b : Bl n a) : (Unit ⊕ Label a) ↪ Fin n where
  toFun
    | .inl _ => b.1
    | .inr l => ⟨offset b l,(offsetLt b l).trans b.1.isLt⟩
  inj' := by
    rintro (⟨⟩|l) (⟨⟩|l') h
    · rfl
    · have hh : b.1.val = offset b l' := congrArg Fin.val h
      have := offsetLt b l'
      omega
    · have hh : offset b l = b.1.val := congrArg Fin.val h
      have := offsetLt b l
      omega
    · have hh : offset b l = offset b l' := congrArg Fin.val h
      exact congrArg Sum.inr ((digitIx a).injective (Fin.ext (Nat.add_left_cancel hh)))

private theorem identify {n a} (ha : 0 < 6*a) (b : Bl n a) (e : Ed n)
    (h : (starAt (pin b) e).isSome = true) : b.1 = e.1 ∧ b.2.val = e.2.val / (6*a) := by
  classical
  unfold starAt at h
  split at h
  next hh =>
    obtain ⟨l, hl|hl⟩ := hh
    · have hc : e.1 = b.1 := hl.1
      have ho : e.2.val = offset b l := congrArg Fin.val hl.2
      exact ⟨hc.symm, by rw [ho,offset,Nat.mul_add_div ha,Nat.div_eq_of_lt (digitIx a l).isLt,Nat.add_zero]⟩
    · have hc : e.2.val = b.1.val := congrArg Fin.val hl.1
      have ho : e.1.val = offset b l := congrArg Fin.val hl.2
      have := offsetLt b l
      have := e.2.isLt
      omega
  next => contradiction

private theorem disjointCost {n a} (ha : 0 < 6*a) (f : DMFormula (N n)) :
    ∑ b : Bl n a, count (fun i => (starAt (pin b) ((edgeEquiv n).symm i)).isSome) f ≤
      f.leaves := by
  classical
  induction f with
  | lit i pol =>
    simp only [count,DMFormula.leaves,Finset.sum_boole,Nat.cast_id]
    apply Finset.card_le_one.mpr
    intro b hb c hc
    obtain ⟨h₁,h₂⟩ := identify ha b _ (Finset.mem_filter.mp hb).2
    obtain ⟨h₃,h₄⟩ := identify ha c _ (Finset.mem_filter.mp hc).2
    rcases b with ⟨j,v⟩
    rcases c with ⟨k,w⟩
    have hj : j = k := h₁.trans h₃.symm
    subst k
    exact congrArg (Sigma.mk j) (Fin.ext (h₂.trans h₄.symm))
  | and f g hf hg | or f g hf hg =>
    simpa only [count,DMFormula.leaves,Finset.sum_add_distrib] using Nat.add_le_add hf hg

private theorem blocksCard (n a : ℕ) (ha : 0 < 6*a) :
    N n / (6*a) ≤ Fintype.card (Bl n a) + n := by
  apply Nat.div_le_of_le_mul
  simp only [Bl,Fintype.card_sigma,Fintype.card_fin,Nat.mul_add,Finset.mul_sum]
  have hn : N n = ∑ i : Fin n, i.val :=
    ((Fin.sum_univ_eq_sum_range id n).trans (Finset.sum_range_id n)).symm
  rw [hn]
  calc
    _ ≤ ∑ i : Fin n, (6*a*(i.val/(6*a)) + 6*a) := by
      apply Finset.sum_le_sum
      intro i _
      have := Nat.div_add_mod i.val (6*a)
      have := Nat.mod_lt i.val ha
      omega
    _ = _ := by simp [Finset.sum_add_distrib,Nat.mul_comm]

private theorem finish {n k a s : ℕ} (ha : 2 ≤ a) (hn : n = 4 * 3 ^ a)
    (hlo : 2*a+3 ≤ k) (hhi : k+4*a ≤ 2*3^a+2)
    (hs : HasLeafSize (N n) (fun x => decide (cliquePred k x)) s) :
    N n / (6*a) * 9^a ≤ s + n*9^a := by
  classical
  obtain ⟨f,hfs,hf⟩ := hs
  let d := k-(2*a+3)
  have hk : Fintype.card (Color a d) = k := by rw [colorCard]; dsimp [d]; omega
  have hsz : Fintype.card (Unit ⊕ Label a) + Fintype.card ((Bool × Addr a) ⊕ Fin d) ≤ n := by
    simp [Label,Addr,d]
    omega
  have hpos : 0 < 6*a := by omega
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Bl n a)))
    (fun b _ => starBound ha hk hsz (pin b) f hf)
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul] at hsum
  have hb := (hsum.trans (disjointCost hpos f)).trans hfs
  have ht := Nat.mul_le_mul_right (9^a) (blocksCard n a hpos)
  rw [Nat.add_mul] at ht
  omega

end PEqualNP.Outside.L_meta_171477

theorem PEqualNP.Outside.L_meta_171477 : ∀ (n k a s : ℕ), 2 ≤ a → n = 4 * 3 ^ a → 2 * a + 3 ≤ k → k + 4 * a ≤ 2 * 3 ^ a + 2 →
  PEqualNP.MetaComplexity.HasLeafSize (n * (n - 1) / 2) (fun x : Fin (n * (n - 1) / 2) → Bool => decide (∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) s →
  n * (n - 1) / 2 / (6 * a) * 9 ^ a ≤ s + n * 9 ^ a := by
  intro n k a s
  exact PEqualNP.Outside.L_meta_171477.finish
