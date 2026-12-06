import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_532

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

private theorem mux (lo hi bit : ℕ) (w : List Bool) (a : ℕ) (ha : w.length = a)
    (hl : lo < a) :
    (run [⟨.and, [bit, hi]⟩, ⟨.or, [lo, a]⟩] w).getD (a+1) false =
      (w.getD lo false || (w.getD bit false && w.getD hi false)) := by
  subst a
  let v := w.getD bit false && w.getD hi false
  change ((w ++ [GateOp.and.eval _]) ++ [GateOp.or.eval _]).getD (w.length + 1) false = _
  have h : GateOp.and.eval ([bit, hi].map (fun j => w.getD j false)) = v := by
    simp [GateOp.eval, v]
  rw [h]
  have he : w.length + 1 = (w ++ [v]).length := by simp
  rw [he, readNew]
  change GateOp.or.eval ([lo, w.length].map (fun i => (w ++ [GateOp.and.eval ([bit, hi].map (fun j => w.getD j false))]).getD i false)) = _
  rw [h]
  have hold : (w ++ [v]).getD lo false = w.getD lo false := readOther _ _ _ (by omega)
  simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, id_eq, hold, readNew,
    List.any_nil, Bool.or_false]
  rfl

private theorem leafCircuit {m : ℕ} (s : Finset (Fin m))
    (f : (Fin m → Bool) → Bool)
    (hf : ∀ y z, (∀ j ∈ s, y j ≤ z j) → f y ≤ f z)
    (a : ℕ) (w : (Fin m → Bool) → List Bool)
    (ha : m ≤ a) (hw : ∀ z, (w z).length = a)
    (hz : ∀ z (j : Fin m), (w z).getD j.val false = z j) :
    ∃ gs : List Gate, ∃ k : ℕ, ok gs ∧ gs.length ≤ (s.card+1) * 2^(s.card+1) ∧
      k < a + gs.length ∧ ∀ z, (run gs (w z)).getD k false = f z := by
  classical
  induction s using Finset.induction_on generalizing f a w with
  | empty =>
    let b := f (fun _ => false)
    have same z : b = f z := le_antisymm (hf _ _ (by simp)) (hf _ _ (by simp))
    let op := if b then GateOp.and else GateOp.or
    refine ⟨[⟨op, []⟩], a, ?_, by simp, by simp, ?_⟩
    · intro g hg
      obtain rfl := List.mem_singleton.mp hg
      cases h : b <;> simp [op, h]
    · intro z
      rw [← same z]
      change (w z ++ [op.eval []]).getD a false = b
      rw [← hw z, readNew]
      cases h : b <;> simp [op, h, GateOp.eval]
  | @insert j s hjs ih =>
    let F (b : Bool) (z : Fin m → Bool) := f (Function.update z j b)
    have hF b : ∀ y z, (∀ k ∈ s, y k ≤ z k) → F b y ≤ F b z := by
      intro y z h
      apply hf
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · simp
      · have hne : k ≠ j := fun eq => hjs (eq ▸ hk)
        simpa [Function.update_of_ne hne] using h k hk
    obtain ⟨ls, lo, ml, sl, il, el⟩ := ih (F false) (hF false) a w ha hw hz
    let w₁ z := run ls (w z)
    have hw₁ z : (w₁ z).length = a + ls.length := by simp only [w₁, runLength, hw]
    have hz₁ z (k : Fin m) : (w₁ z).getD k.val false = z k := by
      dsimp only [w₁]
      rw [runOld _ _ (by rw [hw]; exact lt_of_lt_of_le k.isLt ha), hz]
    obtain ⟨rs, hi, mr, sr, _, er⟩ := ih (F true) (hF true) (a + ls.length) w₁
      (by omega) hw₁ hz₁
    let a₂ := a + ls.length + rs.length
    let qs : List Gate := [⟨.and, [j.val, hi]⟩, ⟨.or, [lo, a₂]⟩]
    have mq : ok qs := by
      intro g hg
      simp only [qs, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> simp
    refine ⟨ls ++ rs ++ qs, a₂+1, okAppend (okAppend ml mr) mq, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hjs]
      simp only [List.length_append, qs, List.length_cons, List.length_nil]
      have hp : 0 < 2^(s.card+1) := by positivity
      rw [pow_succ 2 (s.card+1)]
      nlinarith
    · simp [a₂, qs, Nat.add_assoc]
    · intro z
      rw [runAppend, runAppend]
      change (run qs (run rs (w₁ z))).getD (a₂+1) false = _
      rw [mux _ _ _ _ _ (by rw [runLength, hw₁]) (by dsimp [a₂]; omega),
        runOld rs _ (by rwa [hw₁]), er, runOld rs _ (by rw [hw₁]; have := j.isLt; omega),
        hz₁, show (w₁ z).getD lo false = F false z from el z]
      have ff : F false z ≤ F true z := by
        apply hf
        intro k _
        by_cases he : k = j
        · subst k
          simp
        · simp [Function.update_of_ne he]
      cases hj : z j with
      | false =>
        have he := Function.update_eq_self j z
        rw [hj] at he
        simp [F, he]
      | true =>
        have he := Function.update_eq_self j z
        rw [hj] at he
        have hh : (F false z || F true z) = F true z := by
          have hh := Bool.le_iff_imp.mp ff
          cases h₁ : F false z <;> cases h₂ : F true z <;> simp [*] at *
        simpa [F, he] using hh

private theorem readInput {m : ℕ} (z : Fin m → Bool) (j : Fin m) :
    (List.ofFn z).getD j.val false = z j := by
  simp [List.getD_eq_getElem?_getD, j.isLt]

private theorem allLeaves {m c t : ℕ} (s : Fin t → Finset (Fin m))
    (f : Fin t → (Fin m → Bool) → Bool) (hs : ∀ i, (s i).card < c)
    (hf : ∀ i y z, (∀ j ∈ s i, y j ≤ z j) → f i y ≤ f i z) :
    ∃ gs : List Gate, ∃ k : Fin t → ℕ, ok gs ∧ gs.length ≤ t * (c * 2^c) ∧
      ∀ i, k i < m + gs.length ∧ ∀ z, (run gs (List.ofFn z)).getD (k i) false = f i z := by
  induction t with
  | zero => exact ⟨[], Fin.elim0, by simp [ok], by simp, fun i => i.elim0⟩
  | succ t ih =>
    obtain ⟨gs, k, hm, hl, he⟩ := ih (fun i => s i.castSucc) (fun i => f i.castSucc)
      (fun i => hs i.castSucc) (fun i => hf i.castSucc)
    let w (z : Fin m → Bool) := run gs (List.ofFn z)
    have hw z : (w z).length = m + gs.length := by simp [w, runLength]
    have hz z (j : Fin m) : (w z).getD j.val false = z j := by
      dsimp only [w]
      rw [runOld _ _ (by simp), readInput]
    let i := Fin.last t
    obtain ⟨rs, r, hr, hrl, hir, her⟩ := leafCircuit (s i) (f i) (hf i)
      (m + gs.length) w (by omega) hw hz
    have hc : (s i).card + 1 ≤ c := hs i
    have hbound := hrl.trans (Nat.mul_le_mul hc (Nat.pow_le_pow_right (by decide : 0 < 2) hc))
    refine ⟨gs ++ rs, Fin.lastCases r k, okAppend hm hr, ?_, ?_⟩
    · rw [List.length_append, Nat.succ_mul]
      omega
    · apply Fin.lastCases
      · simp only [Fin.lastCases_last, List.length_append]
        exact ⟨by omega, fun z => by rw [runAppend]; exact her z⟩
      · intro j
        simp only [Fin.lastCases_castSucc, List.length_append]
        obtain ⟨hj, ej⟩ := he j
        refine ⟨by omega, fun z => ?_⟩
        rw [runAppend, runOld _ _ (by simpa [runLength] using hj), ej]

private abbrev GC (q : ℕ) := Bool × Finset (Fin (q+1))

private def clip (q i : ℕ) : Fin (q+1) := ⟨min q i, by omega⟩

private noncomputable def enc (q : ℕ) (g : Gate) : GC q := by
  classical
  exact (decide (g.op = .and), (g.inputs.map (clip q)).toFinset)

private noncomputable def dec {q : ℕ} (c : GC q) : Gate :=
  ⟨if c.1 then .and else .or, c.2.toList.map Fin.val⟩

private theorem clipRead {w : List Bool} {q : ℕ} (hw : w.length ≤ q) (i : ℕ) :
    w.getD (clip q i).val false = w.getD i false := by
  by_cases hi : i ≤ q
  · simp [clip, hi]
  · simp only [clip, min_eq_left (by omega : q ≤ i)]
    rw [List.getD_eq_default _ _ hw, List.getD_eq_default _ _ (by omega)]

private theorem normGate {q : ℕ} (g : Gate) (hg : g.op ∈ ({GateOp.and, GateOp.or} : Set _))
    (w : List Bool) (hw : w.length ≤ q) :
    let h := dec (enc q g)
    h.op.eval (h.inputs.map (fun i => w.getD i false)) =
      g.op.eval (g.inputs.map (fun i => w.getD i false)) := by
  classical
  rcases g with ⟨op, ins⟩
  rcases hg with h|h <;> change op = _ at h <;> subst op <;>
    apply Bool.eq_iff_iff.mpr <;> simp [enc, dec, GateOp.eval, -List.getD_eq_getElem?_getD, clipRead hw]

private theorem normRun (q : ℕ) (gs : List Gate) (hg : ok gs) (w : List Bool)
    (hw : w.length + gs.length ≤ q) :
    run (gs.map (fun g => dec (enc q g))) w = run gs w := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change run _ (w ++ [_]) = run gs (w ++ [_])
    rw [normGate g (hg g (by simp)).1 w (by omega)]
    exact ih (fun p hp => hg p (by simp [hp])) _ (by simp_all; omega)

private abbrev Code (m s : ℕ) := (Fin s → Option (GC (m+s))) × Fin (m+s+1)

private noncomputable def decode {m s : ℕ} (z : Code m s) : Circuit :=
  ⟨((List.ofFn z.1).filterMap id).map dec, z.2.val⟩

private theorem canonical {m s : ℕ} (C : Circuit) (hm : ok C.gates) (hs : C.size ≤ s) :
    ∃ z : Code m s, ∀ x : Fin m → Bool, (decode z).eval (List.ofFn x) = C.eval (List.ofFn x) := by
  let q := m+s
  let l := (C.gates.map (fun g => some (enc q g))) ++ List.replicate (s-C.size) none
  have hl : l.length = s := by simp [l, Circuit.size] at *; omega
  let z : Code m s := (fun i => l[i.val]'(by rw [hl]; exact i.isLt), clip q C.output)
  refine ⟨z, fun x => ?_⟩
  have hz : List.ofFn z.1 = l := by apply List.ext_getElem (by simp [hl]); simp [z]
  change (run (((List.ofFn z.1).filterMap id).map dec) (List.ofFn x)).getD _ false = _
  rw [hz]
  simp only [l, List.filterMap_append, List.filterMap_map, Function.comp_def,
    List.filterMap_replicate, id_eq, List.append_nil]
  rw [show List.filterMap (fun g => some (enc q g)) C.gates = C.gates.map (enc q) from congrFun List.filterMap_eq_map C.gates]
  change (run ((C.gates.map (enc q)).map dec) (List.ofFn x)).getD (clip q C.output).val false = _
  simp only [List.map_map, Function.comp_def]
  rw [normRun q C.gates hm _ (by simpa [q, Circuit.size] using Nat.add_le_add_left hs m)]
  exact clipRead (by simp [runLength,q,Circuit.size] at *; omega) _

private abbrev Bits (n : ℕ) := Fin n → Bool

private def rail {r : ℕ} (x : Bits r) : Bits (r+r) := Fin.addCases x (fun i => !x i)

private theorem railOrder {r : ℕ} {u v : Bits r} (h : rail u ≤ rail v) : u = v := by
  funext i
  have a := h (Fin.castAdd r i)
  have b := h (Fin.natAdd r i)
  simp only [rail, Fin.addCases_left, Fin.addCases_right] at a b
  rw [Bool.le_iff_imp] at a b
  cases hu : u i <;> cases hv : v i <;> simp_all

private def fits {r : ℕ} (f : Bits r → Bool) (C : Circuit) :=
  ok C.gates ∧ ∀ x, C.eval (List.ofFn (rail x)) = f x

private theorem realizable {r : ℕ} (f : Bits r → Bool) : ∃ C, fits f C := by
  classical
  let h (y : Bits (r+r)) := decide (∃ x, f x = true ∧ rail x ≤ y)
  have hh y z (hyz : ∀ j ∈ (Finset.univ : Finset (Fin (r+r))), y j ≤ z j) : h y ≤ h z := by
    apply Bool.le_iff_imp.mpr
    simp only [h, decide_eq_true_eq]
    rintro ⟨x,hx,hxy⟩
    exact ⟨x,hx,le_trans hxy (fun i => hyz i (Finset.mem_univ _))⟩
  obtain ⟨gs,k,hm,_,_,he⟩ := leafCircuit Finset.univ h hh (r+r) List.ofFn (by rfl)
    (by simp) readInput
  refine ⟨⟨gs,k⟩,hm,fun x => ?_⟩
  change (run gs _).getD k false = f x
  rw [he]
  apply Bool.eq_iff_iff.mpr
  simp only [h, decide_eq_true_eq]
  exact ⟨fun ⟨y,hy,hyx⟩ => railOrder hyx ▸ hy, fun hx => ⟨x,hx,le_rfl⟩⟩

private theorem hard {r s : ℕ} (h : (2*r+s+3)*(s+1) < 2^r) :
    ∃ f : Bits r → Bool, ∀ C, fits f C → s < C.size := by
  classical
  by_contra! bad
  let ev (z : Code (r+r) s) (x : Bits r) := (decode z).eval (List.ofFn (rail x))
  have onto : Function.Surjective ev := by
    intro f
    obtain ⟨C,⟨hm,he⟩,hs⟩ := bad f
    obtain ⟨z,hz⟩ := canonical (m := r+r) C hm hs
    exact ⟨z,funext (fun x => (hz (rail x)).trans (he x))⟩
  have count := Fintype.card_le_of_surjective ev onto
  simp [Code, GC, Bits, Fintype.card_finset] at count
  let q := r+r+s+1
  have hq : q ≤ 2^(q+2) := by exact le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by decide) (by omega))
  have ho : 2 * 2^q + 1 ≤ 2^(q+2) := by have hp : 0 < 2^q := pow_pos (by decide) _; simp only [pow_add]; omega
  have hb := Nat.mul_le_mul (Nat.pow_le_pow_left ho s) hq
  have hh : 2^(2^r) ≤ (2^(q+2))^s * 2^(q+2) := by
    apply le_trans _ hb
    simpa [q, Nat.mul_comm, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using count
  rw [← pow_succ, ← pow_mul] at hh
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hh
  exact (Nat.not_le_of_lt h) (by convert this using 1; dsimp [q]; ring)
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

private theorem evalMono (op : GateOp) (hop : op ∈ ({GateOp.and,GateOp.or} : Set _))
    (l : List ℕ) (a b : ℕ → Bool) (hab : ∀ j, a j ≤ b j) :
    op.eval (l.map a) ≤ op.eval (l.map b) := by
  rw [Bool.le_iff_imp]
  rcases hop with he|he <;> change op = _ at he <;> subst op <;> simp [GateOp.eval]
  · exact fun h j hj => Bool.le_iff_imp.mp (hab j) (h j hj)
  · exact fun j hj h => ⟨j,hj,Bool.le_iff_imp.mp (hab j) h⟩

private theorem splitRun {k m : ℕ} (gs : List Gate) (hg : ok gs) (out : Fin k → ℕ)
    (w : Fin k → Bits m → List Bool) (a : ℕ) (ha : ∀ i x, (w i x).length = a)
    (ord : ∀ i j : Fin k, i < j → ∀ x y u, (w i x).getD u false ≤ (w j y).getD u false)
    (p : Fin k → List Gate) (hp : ∀ i, ok (p i))
    (hc : ∀ i (b : Bool), Known (p i) (fun _ : Bits m => b))
    (hv : ∀ i u, Known (p i) (fun x => (w i x).getD u false)) :
    ∃ t : Fin k → List Gate, (∀ i, ok (t i)) ∧
      (∑ i, (t i).length) ≤ (∑ i, (p i).length) + gs.length ∧
      ∀ i, Known (t i) (fun x => (run gs (w i x)).getD (out i) false) := by
  classical
  induction gs generalizing w a p with
  | nil => exact ⟨p,hp,by simp,fun i => hv i (out i)⟩
  | cons g gs ih =>
    let v i x := g.op.eval (g.inputs.map (fun u => (w i x).getD u false))
    let V (i : Fin k) := ∃ x y, v i x ≠ v i y
    have vo i j hij x y : v i x ≤ v j y := evalMono _ (hg g (by simp)).1 _ _ _ (ord i j hij x y)
    have uniq i j (hi : V i) (hj : V j) (hij : i < j) : False := by
      obtain ⟨x,y,hxy⟩ := hi
      obtain ⟨z,b,hzb⟩ := hj
      have a₁ := vo i j hij x z
      have a₂ := vo i j hij y z
      have a₃ := vo i j hij x b
      have a₄ := vo i j hij y b
      exact (by decide : ∀ a b c d : Bool, a ≠ b → c ≠ d → a ≤ c → b ≤ c → a ≤ d → b ≤ d → False) _ _ _ _ hxy hzb a₁ a₂ a₃ a₄
    have step i : ∃ t, Next (p i) t (if V i then 1 else 0) ∧ Known t (v i) := by
      by_cases h : V i
      · simp only [h, ↓reduceIte]
        choose idx _ he using hv i
        apply gate _ g.op (hg g (by simp)).1 (g.inputs.map idx) (by simpa using (hg g (by simp)).2)
        intro x
        simp only [List.map_map, Function.comp_def, he, v]
      · refine ⟨p i, by simpa [h] using same (p i), ?_⟩
        have eqv : v i = fun _ => v i (fun _ => false) := funext (fun x => by
          by_contra hne
          exact h ⟨x,_,hne⟩)
        rw [eqv]
        exact hc _ _
    choose t ht hval using step
    have hsum : (∑ i, if V i then 1 else 0 : ℕ) ≤ 1 := by
      by_cases h : ∃ i, V i
      · obtain ⟨i,hi⟩ := h
        rw [Finset.sum_eq_single i]
        · simp [hi]
        · intro j _ hji
          have hn : ¬ V j := fun hj => (lt_or_gt_of_ne hji).elim (uniq j i hj hi) (uniq i j hi hj)
          simp [hn]
        · simp
      · push Not at h
        simp [h]
    have hsz : (∑ i, (t i).length) ≤ (∑ i, (p i).length) + 1 := calc
      _ ≤ ∑ i, ((p i).length + if V i then 1 else 0) := by
        apply Finset.sum_le_sum
        intro i _
        obtain ⟨u,he,_,hu⟩ := ht i
        simp only [he, List.length_append]
        omega
      _ ≤ _ := by rw [Finset.sum_add_distrib]; omega
    let w' i x := w i x ++ [v i x]
    have read i x u : (w' i x).getD u false = if u = a then v i x else (w i x).getD u false := by
      by_cases h : u = a
      · simp [w', h, ← ha i x]
      · simpa [w',h] using readOther (w i x) (v i x) u (by simpa [ha] using h)
    obtain ⟨l,hl,hlen,hres⟩ := ih (fun g' h' => hg g' (by simp [h'])) w' (a+1)
      (by simp [w',ha]) (by
        intro i j hij x y u
        simp only [read]
        split <;> first | apply vo _ _ hij | apply ord _ _ hij)
      t (fun i => by obtain ⟨_,he,hm,_⟩ := ht i; rw [he]; exact okAppend (hp i) hm)
      (fun i b => carry (ht i) (hc i b)) (fun i u => by
        simp only [read]
        by_cases h : u = a
        · simpa [h] using hval i
        · simpa [h] using carry (ht i) (hv i u))
    exact ⟨l,hl,by simp only [List.length_cons]; omega,hres⟩

private abbrev width (k m : ℕ) := k + k*m
private def sel {k m : ℕ} (i : Fin k) : Fin (width k m) := Fin.castAdd _ i
private def dat {k m : ℕ} (i : Fin k) (j : Fin m) : Fin (width k m) :=
  Fin.natAdd k (finProdFinEquiv (i,j))

private def slice {k m : ℕ} (i : Fin k) (x : Bits m) : Bits (width k m) :=
  Fin.addCases (fun _ => false) (fun u =>
    let p := finProdFinEquiv.symm u
    if p.1 < i then true else if p.1 = i then x p.2 else false)

private theorem sliceSel {k m : ℕ} (i j : Fin k) (x : Bits m) : slice i x (sel j) = false :=
  Fin.addCases_left _
private theorem sliceDat {k m : ℕ} (i j : Fin k) (x : Bits m) (u : Fin m) :
    slice i x (dat j u) = if j < i then true else if j = i then x u else false := by
  simp only [slice, dat, Fin.addCases_right, Equiv.symm_apply_apply]

private theorem coords {k m : ℕ} (u : Fin (width k m)) :
    (∃ i, u = sel i) ∨ ∃ i j, u = dat i j := by
  refine Fin.addCases (fun i => Or.inl ⟨i,rfl⟩) (fun t => ?_) u
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective t
  exact Or.inr ⟨i,j,rfl⟩

private def mix {k m : ℕ} (x : Bits (width k m)) (u : Fin m) :=
  decide (∃ i : Fin k, x (sel i) = true ∧ x (dat i u) = true)

private theorem mixRaise {k m : ℕ} (i : Fin k) (x : Bits m) :
    mix (Function.update (slice i x) (sel i) true) = x := by
  funext u
  apply Bool.eq_iff_iff.mpr
  simp only [mix, decide_eq_true_eq]
  have disj (j : Fin k) : dat j u ≠ sel (m := m) i := by
    intro he
    have h := congrArg Fin.val he
    simp only [dat,sel,Fin.val_natAdd,Fin.val_castAdd] at h
    have := i.isLt
    omega
  simp only [Function.update_of_ne (disj _), sliceDat]
  constructor
  · rintro ⟨j,hj,h⟩
    by_cases he : j = i
    · simpa [he] using h
    · have hn : sel (m := m) j ≠ sel i := fun e => he (Fin.ext (congrArg (fun z : Fin (width k m) => z.val) e))
      simp [Function.update_of_ne hn, sliceSel] at hj
  · intro h
    exact ⟨i,by simp,by simp [h]⟩

private def cost (k : ℕ) := (2*k+1)*2^(2*k+1)

private theorem upper {k m : ℕ} (C : Circuit) (hm : ok C.gates) :
    ∃ G : Circuit, ok G.gates ∧ G.size ≤ m * cost k + C.size ∧
      ∀ x : Bits (width k m), G.eval (List.ofFn x) = C.eval (List.ofFn (mix x)) := by
  classical
  let s (u : Fin m) := (Finset.univ.image (sel (k := k) (m := m))) ∪
    (Finset.univ.image (fun i : Fin k => dat i u))
  have hl u : (s u).card < 2*k+1 := by
    have h := Finset.card_union_le (Finset.univ.image (sel (k := k) (m := m)))
      (Finset.univ.image (fun i : Fin k => dat i u))
    have h₁ := Finset.card_image_le (s := Finset.univ) (f := sel (k := k) (m := m))
    have h₂ := Finset.card_image_le (s := Finset.univ) (f := fun i : Fin k => dat i u)
    simp only [Finset.card_univ,Fintype.card_fin] at h₁ h₂
    dsimp only [s]
    omega
  obtain ⟨gs,idx,hg,hlen,hs⟩ := allLeaves s (fun u x => mix x u) hl (by
    intro u y z h
    rw [Bool.le_iff_imp]
    simp only [mix, decide_eq_true_eq]
    rintro ⟨i,hi,hj⟩
    exact ⟨i,Bool.le_iff_imp.mp (h _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))) hi,
      Bool.le_iff_imp.mp (h _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))) hj⟩)
  let b := width k m + gs.length
  let w (x : Bits (width k m)) := run gs (List.ofFn x)
  have hw x : (w x).length = b := by simp [w,b,runLength]
  let idx' (j : ℕ) := if h : j < m then idx ⟨j,h⟩ else b
  obtain ⟨rs,o,hr,len,he⟩ := simulate C.gates hm m b C.output idx'
    (fun x => List.ofFn (mix x)) w (by simp) hw (by
      intro x j
      by_cases h : j < m
      · simp only [idx',h,↓reduceDIte]
        exact ((hs ⟨j,h⟩).2 x).trans (readInput (mix x) ⟨j,h⟩).symm
      · simp only [idx',h,↓reduceDIte]
        rw [List.getD_eq_default _ _ (hw x).le, List.getD_eq_default _ _ (by simp; omega)])
  refine ⟨⟨gs++rs,o⟩, okAppend hg hr, ?_, fun x => ?_⟩
  · simpa [Circuit.size,len,cost] using Nat.add_le_add_right hlen C.gates.length
  · change (run (gs++rs) _).getD _ _ = _
    rw [runAppend]
    exact he x

private theorem start {m : ℕ} :
    ∃ gs, ok gs ∧ gs.length ≤ 2 ∧ (∀ b : Bool, Known gs (fun _ : Bits m => b)) ∧
      ∀ j : Fin m, Known gs (fun x => x j) := by
  obtain ⟨a,ha,hfalse⟩ := gate (r := m) [] .or (by simp) [] (by simp) (fun _ => false) (by intro; rfl)
  obtain ⟨b,hb,htrue⟩ := gate (r := m) a .and (by simp) [] (by simp) (fun _ => true) (by intro; rfl)
  have hab := chain ha hb (by decide : 1+1 ≤ 2)
  obtain ⟨t,ht,hm,hlen⟩ := hab
  have he : b = t := by simpa using ht
  refine ⟨b,he ▸ hm,he ▸ hlen,fun v => ?_,fun j => ?_⟩
  · cases v with
    | false => exact carry hb hfalse
    | true => exact htrue
  · exact ⟨j.val,by have := j.isLt; omega,fun x => by rw [runOld _ _ (by simp),readInput]⟩

private theorem lower {r k : ℕ} (f : Bits r → Bool) (C : Circuit) (hfit : fits f C)
    (minimal : ∀ E, fits f E → C.size ≤ E.size)
    (N : Circuit) (o : Fin (width k (r+r)) → ℕ) (hN : ok N.gates)
    (he : ∀ i (x : Bits (width k (r+r))), (N.wires (List.ofFn x)).getD (o i) false =
      C.eval (List.ofFn (mix (Function.update x i true)))) :
    k*C.size ≤ 2*k + N.size := by
  classical
  let m := r+r
  let n := width k m
  obtain ⟨gs,hg,hlen,hc,hv⟩ := start (m := m)
  let w (i : Fin k) (x : Bits m) := List.ofFn (slice i x)
  have ord (i j : Fin k) (hij : i < j) (x y : Bits m) (u : ℕ) :
      (w i x).getD u false ≤ (w j y).getD u false := by
    by_cases hu : u < n
    · change (List.ofFn (slice i x)).getD _ _ ≤ (List.ofFn (slice j y)).getD _ _
      rw [readInput (slice i x) ⟨u,hu⟩,readInput (slice j y) ⟨u,hu⟩]
      rcases coords (k := k) (m := m) ⟨u,hu⟩ with ⟨a,ha⟩ | ⟨a,b,ha⟩
      · rw [ha,sliceSel,sliceSel]
      · rw [ha,sliceDat,sliceDat]
        by_cases h : a < j
        · simp [h]
        · have hh : ¬ a < i := fun hai => h (hai.trans hij)
          have hn : a ≠ i := fun eq => h (eq ▸ hij)
          simp [hh,hn]
    · rw [List.getD_eq_default _ _ (by simp [w,n,m] at *; omega)]
      exact Bool.false_le _
  have inputs (i : Fin k) (u : ℕ) : Known gs (fun x => (w i x).getD u false) := by
    by_cases hu : u < n
    · have hr (x : Bits m) : (w i x).getD u false = slice i x ⟨u,hu⟩ := readInput (slice i x) ⟨u,hu⟩
      simp only [hr]
      rcases coords (k := k) (m := m) ⟨u,hu⟩ with ⟨a,ha⟩ | ⟨a,b,ha⟩
      · simp only [ha,sliceSel]; exact hc false
      · simp only [ha,sliceDat]
        by_cases h : a < i
        · simpa [h] using hc true
        · by_cases eq : a = i
          · simpa [h,eq] using hv b
          · simpa [h,eq] using hc false
    · have hr (x : Bits m) : (w i x).getD u false = false :=
        List.getD_eq_default _ _ (by simp [w,n,m] at *; omega)
      simp only [hr]
      exact hc false
  obtain ⟨t,ht,hs,hres⟩ := splitRun N.gates hN (fun i => o (sel i)) w n (by simp [w,n])
    ord (fun _ => gs) (fun _ => hg) (fun _ => hc) inputs
  have le i : C.size ≤ (t i).length := by
    obtain ⟨out,_,ho⟩ := hres i
    apply minimal ⟨t i,out⟩
    refine ⟨ht i,fun x => ?_⟩
    change (run (t i) _).getD out false = _
    rw [ho]
    exact (he (sel i) (slice i (rail x))).trans (by rw [mixRaise,hfit.2])
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => le i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hh hs
  exact hh.trans (hs.trans (Nat.add_le_add_right (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left k hlen) _))

private theorem expGrowth (A D : ℕ) : ∃ r : ℕ, A*(r+1)^D < 2^r := by
  let B := A*3^D*(D+1).factorial
  let t := B+D+2
  have ht : 0 < t := by dsimp [t]; omega
  have hb : B < t := by dsimp [t]; omega
  have hd : D+1 ≤ t := by dsimp [t]; omega
  have key := Nat.pow_sub_le_descFactorial (2*t) (D+1)
  rw [Nat.descFactorial_eq_factorial_mul_choose] at key
  have ha : t^(D+1) ≤ (D+1).factorial * 2^(2*t) :=
    (Nat.pow_le_pow_left (by omega : t ≤ 2*t+1-(D+1)) _).trans
      (key.trans (Nat.mul_le_mul_left _ (Nat.choose_le_two_pow ..)))
  refine ⟨2*t,?_⟩
  have hz := Nat.mul_lt_mul_of_pos_right hb (pow_pos ht D)
  have hc := Nat.pow_le_pow_left (by omega : 2*t+1 ≤ 3*t) D
  rw [mul_pow] at hc
  apply Nat.lt_of_mul_lt_mul_left (a := (D+1).factorial)
  calc
    _ ≤ (D+1).factorial * (A*(3^D*t^D)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)
    _ = B*t^D := by dsimp [B]; ring
    _ < t^(D+1) := by simpa [pow_succ, Nat.mul_comm] using hz
    _ ≤ _ := ha

private theorem largeHard (A D : ℕ) :
    ∃ (r : ℕ) (f : Bits r → Bool) (C : Circuit), fits f C ∧ A*(r+1)^(D+1) < C.size ∧
      ∀ E, fits f E → C.size ≤ E.size := by
  classical
  obtain ⟨r,hr⟩ := expGrowth ((A+5)*(A+1)) ((D+1)+(D+1))
  let P := (r+1)^(D+1)
  have hp : r+1 ≤ P := Nat.le_pow (by omega)
  have h₁ : 2*r+A*P+3 ≤ (A+5)*P := by nlinarith
  have h₂ : A*P+1 ≤ (A+1)*P := by nlinarith
  obtain ⟨f,hf⟩ := hard (r := r) (s := A*P) (lt_of_le_of_lt (Nat.mul_le_mul h₁ h₂) (by
    simpa [P,pow_add,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hr))
  obtain ⟨E,he⟩ := realizable f
  have exi : ∃ s, ∃ C : Circuit, fits f C ∧ C.size = s := ⟨_,E,he,rfl⟩
  obtain ⟨C,hc,hsize⟩ := Nat.find_spec exi
  exact ⟨r,f,C,hc,hf C hc, fun T hT => hsize ▸ Nat.find_min' exi ⟨T,hT,rfl⟩⟩

end PEqualNP.Outside.L_clb_532

theorem PEqualNP.Outside.L_clb_532 : ∀ c d : ℕ, ∃ (n S : ℕ) (g : (Fin n → Bool) → Bool) (G : PEqualNP.CircuitLowerBounds.Circuit),
  PEqualNP.MetaComplexity.Monotone2 G ∧ G.size ≤ S ∧ (∀ x : Fin n → Bool, G.eval (List.ofFn x) = g x) ∧
  ∀ (N : PEqualNP.CircuitLowerBounds.Circuit) (o : Fin n → ℕ),
    PEqualNP.MetaComplexity.Monotone2 N →
    (∀ (i : Fin n) (x : Fin n → Bool),
      (N.wires (List.ofFn x)).getD (o i) false = g (Function.update x i true)) →
    c * S + n ^ d < N.size := by
  open PEqualNP.Outside.L_clb_532 in
  intro c d
  let k := c+1
  let A := c*2*cost k + (2*k)^d + 2*k
  obtain ⟨r,f,C,hc,hbig,hmin⟩ := largeHard A d
  let m := r+r
  let n := width k m
  obtain ⟨G,hG,hsize,hval⟩ := upper (k := k) (m := m) C hc.1
  refine ⟨n,G.size,fun x => C.eval (List.ofFn (mix x)),G,hG,le_rfl,hval,?_⟩
  intro N o hN ho
  have hl := lower f C hc hmin N o hN ho
  let P := (r+1)^(d+1)
  have hp : r+1 ≤ P := Nat.le_pow (by omega)
  have hn : n ≤ (2*k)*(r+1) := by dsimp [n,width,m]; nlinarith
  have hp' : (r+1)^d ≤ P := Nat.pow_le_pow_right (by omega) (by omega)
  have hn' : n^d ≤ (2*k)^d*P := by
    have h := Nat.pow_le_pow_left hn d
    rw [mul_pow] at h
    exact h.trans (Nat.mul_le_mul_left _ hp')
  have hm : c*(m*cost k) ≤ (c*2*cost k)*P := by
    have h := Nat.mul_le_mul_left (c*2*cost k) (show r ≤ P by omega)
    dsimp [m]
    nlinarith only [h]
  have hk : 2*k ≤ 2*k*P := by nlinarith [Nat.mul_le_mul_left (2*k) (show 1 ≤ P by omega)]
  have hob : c*(m*cost k)+n^d+2*k < C.size := by
    change A*P < _ at hbig
    dsimp [A] at hbig
    nlinarith only [hm,hn',hk,hbig]
  have hcs := Nat.mul_le_mul_left c hsize
  change (c+1)*C.size ≤ 2*k+N.size at hl
  nlinarith only [hl,hcs,hob]
