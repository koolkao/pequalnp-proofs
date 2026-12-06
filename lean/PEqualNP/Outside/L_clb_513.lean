import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_513

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private theorem chooseRep {m B n t ρ c : ℕ} (blk : Fin n → Fin m)
    (I : Fin t → Finset (Fin n)) (hB : 1 ≤ B)
    (hb : ∀ u, (Finset.univ.filter (fun j => blk j = u)).card = B)
    (hI : ∀ i, (I i).card ≤ ρ) (hsmall : t * ρ ^ c < c.factorial * B ^ c) :
    ∃ r : Fin m → Fin n, (∀ u, blk (r u) = u) ∧
      ∀ i, (Finset.univ.filter (fun u => r u ∈ I i)).card < c := by
  classical
  let F (u : Fin m) := Finset.univ.filter (fun j => blk j = u)
  let R := Fintype.piFinset F
  have hR : R.card = B ^ m := by simp [R, Fintype.card_piFinset, F, hb]
  have spec {r : Fin m → Fin n} (hr : r ∈ R) (u : Fin m) : blk (r u) = u := by
    simpa [F] using Fintype.mem_piFinset.mp hr u
  by_cases hcm : c ≤ m
  · let bad (S : Finset (Fin n)) := R.filter (fun r => ∀ j ∈ S, r (blk j) = j)
    have single (S : Finset (Fin n)) (hS : S.card = c) : (bad S).card ≤ B ^ (m-c) := by
      by_cases hn : (bad S).Nonempty
      · obtain ⟨r₀, hr₀⟩ := hn
        have fixed := (Finset.mem_filter.mp hr₀).2
        let U := S.image blk
        have hU : U.card = c := by
          rw [← hS]
          apply Finset.card_image_of_injOn
          intro a ha b hb' hab
          simpa [fixed a ha, fixed b hb'] using congrArg r₀ hab
        let T (u : Fin m) := if u ∈ U then {r₀ u} else F u
        have sub : bad S ⊆ Fintype.piFinset T := by
          intro r hr
          obtain ⟨hr, hf⟩ := Finset.mem_filter.mp hr
          apply Fintype.mem_piFinset.mpr
          intro u
          by_cases hu : u ∈ U
          · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
            simp [T, hu, hf j hj, fixed j hj]
          · simpa [T, hu] using Fintype.mem_piFinset.mp hr u
        have cardT (u : Fin m) : (T u).card = if u ∈ U then 1 else B := by
          split_ifs with hu <;> simp [T, hu, F, hb]
        have hcpl : (Finset.univ.filter (fun u => u ∉ U)) = Finset.univ \ U := by
          ext
          simp
        calc
          _ ≤ _ := Finset.card_le_card sub
          _ = B ^ (m-c) := by
            rw [Fintype.card_piFinset]
            simp_rw [cardT]
            rw [Finset.prod_ite, hcpl, Finset.prod_const, Finset.prod_const,
              Finset.card_sdiff_of_subset (Finset.subset_univ U)]
            simp [hU]
      · simp [Finset.not_nonempty_iff_eq_empty.mp hn]
    let fail (i : Fin t) := ((I i).powersetCard c).biUnion bad
    have hfail (i : Fin t) : (fail i).card ≤ ρ.choose c * B ^ (m-c) := by
      calc
        _ ≤ _ := Finset.card_biUnion_le
        _ ≤ ∑ _j ∈ (I i).powersetCard c, B ^ (m-c) :=
          Finset.sum_le_sum (fun j hj => single j (Finset.mem_powersetCard.mp hj).2)
        _ ≤ _ := by
          simp only [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard]
          exact Nat.mul_le_mul_right _ (Nat.choose_le_choose c (hI i))
    have hc : t * ρ.choose c < B ^ c := by
      have hh := Nat.descFactorial_le_pow ρ c
      rw [Nat.descFactorial_eq_factorial_mul_choose] at hh
      have : c.factorial * (t * ρ.choose c) < c.factorial * B ^ c := by
        calc
          _ = t * (c.factorial * ρ.choose c) := by ring
          _ ≤ _ := Nat.mul_le_mul_left t hh
          _ < _ := hsmall
      exact Nat.lt_of_mul_lt_mul_left this
    have hall : (Finset.univ.biUnion fail).card < R.card := by
      calc
        _ ≤ _ := Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin t, ρ.choose c * B ^ (m-c) := Finset.sum_le_sum (fun i _ => hfail i)
        _ = (t * ρ.choose c) * B ^ (m-c) := by simp [Nat.mul_assoc]
        _ < B ^ c * B ^ (m-c) := Nat.mul_lt_mul_of_pos_right hc (by positivity)
        _ = _ := by rw [← pow_add, Nat.add_sub_of_le hcm, hR]
    obtain ⟨r, hr, hgood⟩ := Finset.exists_mem_notMem_of_card_lt_card hall
    refine ⟨r, spec hr, fun i => ?_⟩
    by_contra! hlarge
    obtain ⟨U, hU, hcard⟩ := Finset.exists_subset_card_eq hlarge
    let S := U.image r
    have hS : S ∈ (I i).powersetCard c := by
      apply Finset.mem_powersetCard.mpr
      constructor
      · intro j hj
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hj
        exact (Finset.mem_filter.mp (hU hu)).2
      · rw [Finset.card_image_of_injective _ (Function.LeftInverse.injective (spec hr)), hcard]
    apply hgood
    apply Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ?_⟩
    apply Finset.mem_biUnion.mpr ⟨S, hS, ?_⟩
    apply Finset.mem_filter.mpr ⟨hr, ?_⟩
    intro j hj
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hj
    rw [spec hr]
  · have hn : 0 < R.card := by rw [hR]; positivity
    obtain ⟨r, hr⟩ := Finset.card_pos.mp hn
    refine ⟨r, spec hr, fun i => ?_⟩
    have hu := Finset.card_filter_le Finset.univ (fun u => r u ∈ I i)
    simp only [Finset.card_univ, Fintype.card_fin] at hu
    omega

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

private def restrictBits {m n : ℕ} (blk : Fin n → Fin m) (r : Fin m → Fin n)
    (z : Fin m → Bool) (j : Fin n) := if r (blk j) = j then z (blk j) else false

private theorem assemble {m n t : ℕ} (blk : Fin n → Fin m) (r : Fin m → Fin n)
    (gs : List Gate) (k : Fin t → ℕ) (hg : ok gs)
    (f : Fin t → (Fin m → Bool) → Bool)
    (he : ∀ i z, (run gs (List.ofFn z)).getD (k i) false = f i z)
    (M : Circuit) (hm : Monotone2 M) :
    ∃ D : Circuit, Monotone2 D ∧ D.size = gs.length + M.size ∧ ∀ z,
      D.eval (List.ofFn z) = M.eval (List.ofFn (restrictBits blk r z) ++ List.ofFn (fun i => f i z)) := by
  let a := m + gs.length
  let X z := List.ofFn (restrictBits blk r z) ++ List.ofFn (fun i => f i z)
  let W (z : Fin m → Bool) := run gs (List.ofFn z)
  have hw z : (W z).length = a := by simp [W, a, runLength]
  have hx z : (X z).length = n+t := by simp [X]
  let wire (j : ℕ) := if h : j < n then
      if r (blk ⟨j,h⟩) = ⟨j,h⟩ then (blk ⟨j,h⟩).val else a
    else if h' : j-n < t then k ⟨j-n,h'⟩ else a
  have matchWire z j : (W z).getD (wire j) false = (X z).getD j false := by
    have dead : (W z).getD a false = false := List.getD_eq_default _ _ (by rw [hw])
    by_cases hj : j < n
    · rw [show (X z).getD j false = restrictBits blk r z ⟨j,hj⟩ by
            dsimp only [X]
            rw [List.getD_append _ _ _ _ (by simpa using hj)]
            exact readInput _ ⟨j,hj⟩]
      by_cases ht : r (blk ⟨j,hj⟩) = ⟨j,hj⟩
      · simp only [wire, hj, ↓reduceDIte, ht, ↓reduceIte, restrictBits]
        exact (runOld _ _ (by simp)).trans (readInput _ _)
      · simpa only [wire, hj, ↓reduceDIte, restrictBits, ht, ↓reduceIte] using dead
    · by_cases ht : j-n < t
      · simp only [wire, hj, ht, ↓reduceDIte]
        dsimp only [X]
        rw [List.getD_append_right _ _ _ _ (by simp; omega), List.length_ofFn]
        exact (he ⟨j-n,ht⟩ z).trans (readInput (fun i => f i z) ⟨j-n,ht⟩).symm
      · simp only [wire, hj, ht, ↓reduceDIte, dead]
        exact (List.getD_eq_default _ _ (by rw [hx]; omega)).symm
  obtain ⟨hs, o, hms, hls, hes⟩ := simulate M.gates hm (n+t) a M.output wire X W hx hw matchWire
  refine ⟨⟨gs ++ hs, o⟩, okAppend hg hms, ?_, ?_⟩
  · simp [Circuit.size, hls]
  · intro z
    change (run (gs ++ hs) (List.ofFn z)).getD o false = _
    rw [runAppend]
    exact hes z

end PEqualNP.Outside.L_clb_513

theorem PEqualNP.Outside.L_clb_513 : ∀ (m B n t ρ c e d L : ℕ) (h : (Fin m → Bool) → Bool) (blk : Fin n → Fin m)
  (v : Fin t → Fin e → (Fin d → ZMod 2)) (τ : Fin t → (Fin d → ZMod 2)) (lab : Fin t → Fin e → Fin n)
  (M : PEqualNP.CircuitLowerBounds.Circuit),
  1 ≤ B → 1 ≤ c →
  (∀ u : Fin m, (Finset.univ.filter (fun i : Fin n => blk i = u)).card = B) →
  (∀ y z : Fin m → Bool, (∀ u : Fin m, y u ≤ z u) → h y ≤ h z) →
  (∀ D : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 D →
    (∀ z : Fin m → Bool, D.eval (List.ofFn z) = h z) → L ≤ D.size) →
  (∀ i : Fin t, (Finset.univ.image (lab i)).card ≤ ρ) →
  t * ρ ^ c < Nat.factorial c * B ^ c →
  PEqualNP.MetaComplexity.Monotone2 M →
  (∀ (x : Fin n → Bool) (b : Fin t → Bool),
    (∀ i : Fin t, b i = true ↔
      τ i ∈ Submodule.span (ZMod 2) (Set.image (v i) {j : Fin e | x (lab i j) = true})) →
    M.eval (List.ofFn x ++ List.ofFn b) =
      h (fun u : Fin m => decide (∃ i : Fin n, blk i = u ∧ x i = true))) →
  L ≤ M.size + t * c * 2 ^ c := by
  open PEqualNP.Outside.L_clb_513 in
  classical
  intro m B n t ρ c e d L h blk v τ lab M hB _ hb _ lower hI hsmall hm computes
  let I (i : Fin t) := Finset.univ.image (lab i)
  obtain ⟨r, hr, hs⟩ := chooseRep blk I hB hb hI hsmall
  let s (i : Fin t) := Finset.univ.filter (fun u => r u ∈ I i)
  let x := restrictBits blk r
  let rows (i : Fin t) (z : Fin m → Bool) :=
    Set.image (v i) {j : Fin e | x z (lab i j) = true}
  let f (i : Fin t) (z : Fin m → Bool) :=
    decide (τ i ∈ Submodule.span (ZMod 2) (rows i z))
  have mono i y z (hle : ∀ u ∈ s i, y u ≤ z u) : f i y ≤ f i z := by
    apply Bool.le_iff_imp.mpr
    intro hy
    apply decide_eq_true
    apply Submodule.span_mono (s := rows i y) _ (of_decide_eq_true hy)
    rintro p ⟨j, hj, rfl⟩
    refine ⟨j, ?_, rfl⟩
    change restrictBits blk r z (lab i j) = true
    change restrictBits blk r y (lab i j) = true at hj
    by_cases he : r (blk (lab i j)) = lab i j
    · simp only [restrictBits, he, ↓reduceIte] at hj ⊢
      apply Bool.le_iff_imp.mp (hle _ _) hj
      apply Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [he]
      exact Finset.mem_image_of_mem (lab i) (Finset.mem_univ j)
    · simp [restrictBits, he] at hj
  obtain ⟨gs, k, hg, hlen, he⟩ := allLeaves s f hs mono
  obtain ⟨D, hD, hsz, hEval⟩ := assemble blk r gs k hg f (fun i => (he i).2) M hm
  have hcomp z : D.eval (List.ofFn z) = h z := by
    rw [hEval, computes (x z) (fun i => f i z) (fun i => by simp [f, rows, x])]
    apply congrArg h
    funext u
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_iff]
    constructor
    · rintro ⟨j, hu, hj⟩
      by_cases he : r (blk j) = j
      · rw [hu] at he
        simpa [x, restrictBits, hu, he] using hj
      · simp [x, restrictBits, he] at hj
    · intro hz
      exact ⟨r u, hr u, by simp [x, restrictBits, hr, hz]⟩
  have hL := lower D hD hcomp
  rw [hsz] at hL
  rw [Nat.mul_assoc]
  omega
