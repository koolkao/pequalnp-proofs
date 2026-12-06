import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25561

open PEqualNP.UniformTemplate

private abbrev code {n r : ℕ} (f : Fin r → Fin n) : Fin (n ^ r) :=
  finFunctionFinEquiv f

private theorem readCode {n r : ℕ} (f : Fin r → Fin n) (i : Fin r) :
    dig n (code f) (i.val + 1) = (f i).val := by
  exact congrArg (fun g : Fin r → Fin n => (g i).val)
    (finFunctionFinEquiv.symm_apply_apply f)

private theorem writeCode {n r : ℕ} (f : Fin r → Fin n) (i : Fin r) (v : Fin n) :
    setDig n (code f) (i.val + 1) v = code (Function.update f i v) := by
  rw [setDig, readCode]
  simp only [Nat.add_sub_cancel, code, finFunctionFinEquiv_apply]
  rw [← Finset.sum_erase_add Finset.univ (fun j : Fin r => (f j).val * n ^ j.val)
    (Finset.mem_univ i),
    ← Finset.sum_erase_add Finset.univ
      (fun j : Fin r => (Function.update f i v j).val * n ^ j.val) (Finset.mem_univ i)]
  simp only [Nat.add_sub_cancel, Function.update_self]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

private def move {n r : ℕ} (σ : Equiv.Perm (Fin r → Fin n)) (i : ℕ) : ℕ :=
  if h : i < n ^ r then code (σ (finFunctionFinEquiv.symm (⟨i, h⟩ : Fin (n ^ r)))) else i

private theorem moveCode {n r : ℕ} (σ : Equiv.Perm (Fin r → Fin n)) (f : Fin r → Fin n) :
    move (r := r) σ (code f) = code (σ f) := by
  unfold move
  rw [dite_eq_left (code f).isLt]
  change (code (σ (finFunctionFinEquiv.symm (finFunctionFinEquiv f)))).val = _
  rw [Equiv.symm_apply_apply]

private theorem moveSmall {n r : ℕ} (σ : Equiv.Perm (Fin r → Fin n)) (i : ℕ) :
    move (r := r) σ i < n ^ r ↔ i < n ^ r := by
  by_cases h : i < n ^ r
  · rw [move, dite_eq_left h]
    exact iff_of_true
      (code (σ (finFunctionFinEquiv.symm (⟨i, h⟩ : Fin (n ^ r))))).isLt h
  · simp [move, h]

private theorem moveOnto {n r : ℕ} (σ : Equiv.Perm (Fin r → Fin n)) :
    Function.Surjective (move (r := r) σ) := by
  intro i
  by_cases hi : i < n ^ r
  · let f := finFunctionFinEquiv.symm (⟨i, hi⟩ : Fin (n ^ r))
    refine ⟨code (σ.symm f), ?_⟩
    rw [moveCode]
    rw [Equiv.apply_symm_apply]
    exact congrArg Fin.val (finFunctionFinEquiv.apply_symm_apply _)
  · exact ⟨i, by simp [move, hi]⟩

private theorem bitMask (N : ℕ) (p : ℕ → Bool) (i : ℕ) :
    (maskOf N p).testBit i = (decide (i < N) && p i) := by
  induction N with
  | zero => simp [maskOf]
  | succ k ih =>
    simp only [maskOf, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at *
    split
    next h =>
      rw [Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases he : i = k
      · subst i
        simp [h]
      · have hlt : i < k + 1 ↔ i < k := by omega
        simp [hlt, Ne.symm he]
    next h =>
      rw [ih]
      by_cases he : i = k
      · subst i
        simp_all
      · have hlt : i < k + 1 ↔ i < k := by omega
        simp only [hlt]

private def Related {n : ℕ} (r : ℕ) (σ : Equiv.Perm (Fin r → Fin n)) (x y : ℕ) : Prop :=
  ∀ i, x.testBit i = y.testBit (move (r := r) σ i)

private theorem maskRelated {n r : ℕ} {σ : Equiv.Perm (Fin r → Fin n)} {p q : ℕ → Bool}
    (h : ∀ f : Fin r → Fin n, p (code f) = q (code (σ f))) :
    Related r σ (maskOf (n ^ r) p) (maskOf (n ^ r) q) := by
  intro i
  simp only [bitMask, moveSmall]
  by_cases hi : i < n ^ r
  · let f := finFunctionFinEquiv.symm (⟨i, hi⟩ : Fin (n ^ r))
    have hf : (code f).val = i := congrArg Fin.val (finFunctionFinEquiv.apply_symm_apply _)
    simp only [hi, decide_true, Bool.true_and]
    rw [← hf, moveCode]
    exact h f
  · simp [hi]

private theorem zeroRelated {n r : ℕ} (σ : Equiv.Perm (Fin r → Fin n)) : Related r σ 0 0 := by
  intro i
  simp

private theorem getRelated {n r : ℕ} {σ : Equiv.Perm (Fin r → Fin n)} {xs ys : List ℕ}
    (h : List.Forall₂ (Related r σ) xs ys) (i : ℕ) :
    Related r σ (getRel xs i) (getRel ys i) := by
  unfold getRel
  generalize i - 1 = j
  induction h generalizing j with
  | nil => simpa using zeroRelated (r := r) σ
  | cons h _ ih =>
    cases j with
    | zero => exact h
    | succ j => exact ih j

private def coord {r a : ℕ} (ha : 1 ≤ a ∧ a ≤ r) : Fin r :=
  ⟨a - 1, by omega⟩

private theorem coordVal {r a : ℕ} (ha : 1 ≤ a ∧ a ≤ r) :
    (coord ha).val + 1 = a := by unfold coord; simp; omega

private theorem readAt {r n a : ℕ} (f : Fin r → Fin n) (ha : 1 ≤ a ∧ a ≤ r) :
    dig n (code f) a = (f (coord ha)).val := by
  simpa only [coordVal] using readCode f (coord ha)

private theorem anyCode {r n a : ℕ} (f : Fin r → Fin n) (w : ℕ) (ha : 1 ≤ a ∧ a ≤ r) :
    ((List.range n).any fun v => w.testBit (setDig n (code f) a v)) = true ↔
    ∃ v : Fin n, w.testBit (code (Function.update f (coord ha) v)) = true := by
  have hw (v : Fin n) := writeCode f (coord ha) v
  simp only [coordVal] at hw
  rw [List.any_eq_true]
  constructor
  · rintro ⟨v, hv, h⟩
    let t : Fin n := ⟨v, List.mem_range.mp hv⟩
    exact ⟨t, (hw t) ▸ h⟩
  · rintro ⟨v, hv⟩
    exact ⟨v.val, List.mem_range.mpr v.isLt, (hw v).symm ▸ hv⟩

private theorem maskBound (w : ℕ) (p : ℕ → Bool) : maskOf w p < 2^w := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  simp [bitMask, Nat.not_lt.mpr hi]

private theorem colors {n m : ℕ} : threeCol n m = true ↔
    ∃ c : Fin n → Fin 3, ∀ x y : Fin n, adj m x y = true → c x ≠ c y := by
  unfold threeCol
  simp only [List.any_eq_true, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨a, _, ha⟩
    refine ⟨fun x => ⟨dig 3 a (x.val+1), Nat.mod_lt _ (by decide : 0 < 3)⟩, ?_⟩
    intro x y h e
    have eqv := congrArg Fin.val e
    have hh := ha x x.isLt y y.isLt
    change dig 3 a (x.val+1) = dig 3 a (y.val+1) at eqv
    simp [h, eqv] at hh
  · rintro ⟨c, hc⟩
    let a := finFunctionFinEquiv c
    have readDig (i : Fin n) : dig 3 a (i.val+1) = (c i).val :=
      congrArg (fun g : Fin n → Fin 3 => (g i).val) (finFunctionFinEquiv.symm_apply_apply c)
    refine ⟨a, a.isLt, ?_⟩
    intro x hx y hy
    rw [readDig ⟨x, hx⟩, readDig ⟨y, hy⟩]
    by_cases h : adj m x y = true
    · have hn := hc ⟨x, hx⟩ ⟨y, hy⟩ h
      simpa [h] using (Fin.val_ne_of_ne hn)
    · simp_all

private def tri (m : ℕ) := m * (m-1) / 2

private theorem tri_succ (m : ℕ) : tri (m+1) = tri m + m := by
  simp only [tri, ← Nat.choose_two_right, Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]

private theorem tri_mono {a b : ℕ} (h : a ≤ b) : tri a ≤ tri b := by
  simpa only [tri, ← Nat.choose_two_right] using Nat.choose_le_choose 2 h

private theorem pair_eq {i j : ℕ} (h : i ≤ j) : pairIdx i j = tri j + i := by
  simp [pairIdx, tri, min_eq_left h, max_eq_right h]

private theorem pair_sym (i j : ℕ) : pairIdx i j = pairIdx j i := by
  simp only [pairIdx, min_comm i j, max_comm i j]

private theorem pair_unique {i j a b : ℕ} (h : i < j) (h' : a < b)
    (he : pairIdx i j = pairIdx a b) : i = a ∧ j = b := by
  rw [pair_eq h.le, pair_eq h'.le] at he
  have aux {i j a b : ℕ} (h : i < j) (he : tri j + i = tri b + a) : b ≤ j := by
    by_contra! hn
    have hh := tri_mono hn
    rw [tri_succ] at hh
    omega
  have := aux h he
  have := aux h' he.symm
  obtain rfl : j = b := by omega
  omega

private theorem pair_lt {N : ℕ} {i j : Fin N} (h : i < j) : pairIdx i j < tri N := by
  rw [pair_eq (show i.val ≤ j.val from h.le)]
  have hh := tri_mono j.isLt
  rw [tri_succ] at hh
  have : i.val < j.val := h
  omega

private def tr (s : ℕ → ℕ) (b : Bool) : Rule → Rule
  | .E a c => .E (s a) (s c)
  | .eq a c => .eq (s a) (s c)
  | .lt a c => if b then .lt (s c) (s a) else .lt (s a) (s c)
  | .ex a i => .ex (s a) i
  | t => t

private abbrev Valid (r a : ℕ) := 1 ≤ a ∧ a ≤ r

private theorem wfMap {r d : ℕ} {o : Bool} {s : ℕ → ℕ} (b : Bool)
    (hs : ∀ a, Valid r a → Valid r (s a)) (T : List Rule) (j : ℕ)
    (hw : wfAux r d o j T = true) : wfAux r d o j (T.map (tr s b)) = true := by
  induction T generalizing j with
  | nil => rfl
  | cons t ts ih =>
    simp only [wfAux, Bool.and_eq_true] at hw
    simp only [List.map_cons, wfAux, Bool.and_eq_true]
    refine ⟨?_, ih (j+1) hw.2⟩
    have hh := hw.1
    cases t <;> cases b <;> simp [tr] at hh ⊢ <;> first | exact hh | exact ⟨hs _ hh.1, hs _ hh.2⟩ | exact ⟨hs _ hh.1, hh.2⟩ | exact ⟨⟨hh.1.1, hs _ hh.1.2⟩, hs _ hh.2⟩ | exact ⟨⟨hh.1.1, hs _ hh.2⟩, hs _ hh.1.2⟩

private theorem formed {r : ℕ} {o : Bool} {s : ℕ → ℕ} (b : Bool)
    (hs : ∀ a, Valid r a → Valid r (s a)) {T : List Rule} (h : WellFormed r o T = true) :
    WellFormed r o (T.map (tr s b)) = true := by
  simp only [WellFormed, Bool.and_eq_true] at h ⊢
  simpa only [List.isEmpty_map, List.length_map] using And.intro h.1 (wfMap b hs T 0 h.2)

private theorem exTrans {r n a a' w z : ℕ} (p : Equiv.Perm (Fin r)) (v : Equiv.Perm (Fin n))
    (ha : Valid r a) (hb : Valid r a') (hc : p (coord ha) = coord hb)
    (h : Related r (p.arrowCongr v) w z) :
    Related r (p.arrowCongr v)
      (maskOf (n ^ r) fun t => (List.range n).any fun j => w.testBit (setDig n t a j))
      (maskOf (n ^ r) fun t => (List.range n).any fun j => z.testBit (setDig n t a' j)) := by
  apply maskRelated
  intro f
  let F := p.arrowCongr v
  rw [Bool.eq_iff_iff, anyCode f w ha, anyCode (F f) z hb]
  have transfer (u : Fin n) :
      w.testBit (code (Function.update f (coord ha) u)) =
      z.testBit (code (Function.update (F f) (coord hb) (v u))) := by
    rw [h, moveCode]
    congr 2
    apply congrArg code
    funext k
    obtain ⟨i,rfl⟩ := p.surjective k
    by_cases he : i = coord ha
    · subst i
      simp [F, Equiv.arrowCongr_apply, hc.symm]
    · have hne : p i ≠ coord hb := fun e => he (p.injective (e.trans hc.symm))
      simp [F, Equiv.arrowCongr_apply, Function.update_of_ne, he, hne]
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨v u, (transfer u).symm.trans hu⟩
  · rintro ⟨u, hu⟩
    exact ⟨v.symm u, (transfer (v.symm u)).trans (by simpa only [Equiv.apply_symm_apply] using hu)⟩

private theorem evalTrans {n r m m' d j : ℕ} {s : ℕ → ℕ} {o b : Bool}
    (p : Equiv.Perm (Fin r)) (v : Equiv.Perm (Fin n))
    (hs : ∀ a, Valid r a → Valid r (s a)) (hc : ∀ a (ha : Valid r a), p (coord ha) = coord (hs a ha))
    (hadj : ∀ u t : Fin n, adj m u t = adj m' (v u) (v t))
    (hlt : ∀ u t : Fin n, decide (u < t) = if b then decide (v t < v u) else decide (v u < v t))
    {ps qs xs ys : List ℕ} (hp : List.Forall₂ (Related r (p.arrowCongr v)) ps qs)
    (hx : List.Forall₂ (Related r (p.arrowCongr v)) xs ys) (rl : Rule) (hw : wfAux r d o j [rl] = true) :
    Related r (p.arrowCongr v) (evalRule n r m ps xs rl) (evalRule n r m' qs ys (tr s b rl)) := by
  have read (f : Fin r → Fin n) (a) (ha : Valid r a) :
      dig n (code ((p.arrowCongr v) f)) (s a) = (v (f (coord ha))).val := by
    rw [readAt _ (hs a ha), ← hc a ha]
    simp [Equiv.arrowCongr_apply]
  cases rl with
  | E a c =>
    simp [wfAux] at hw
    apply maskRelated
    intro f
    rw [readAt f hw.1, readAt f hw.2, read f a hw.1, read f c hw.2]
    exact hadj _ _
  | eq a c =>
    simp [wfAux] at hw
    apply maskRelated
    intro f
    rw [readAt f hw.1, readAt f hw.2, read f a hw.1, read f c hw.2]
    simp [Fin.val_inj]
  | lt a c =>
    simp [wfAux] at hw
    cases b <;> apply maskRelated <;> intro f <;>
      rw [readAt f hw.1.2, readAt f hw.2, read f a hw.1.2, read f c hw.2] <;>
      exact hlt _ _
  | and i k =>
    intro t
    simp only [tr, evalRule, Nat.testBit_and, getRelated hx i t, getRelated hx k t]
  | or i k =>
    intro t
    simp only [tr, evalRule, Nat.testBit_or, getRelated hx i t, getRelated hx k t]
  | not i =>
    intro t
    simp only [tr, evalRule, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, moveSmall, getRelated hx i t]
  | ex a i =>
    simp [wfAux] at hw
    exact exTrans p v hw.1 (hs _ hw.1) (hc _ hw.1) (getRelated hx i)
  | prev i => exact getRelated hp i
private theorem foldTrans {n r m m' d : ℕ} {o : Bool} {g : Rule → Rule} {R : ℕ → ℕ → Prop}
    (step : ∀ j rl, wfAux r d o j [rl] = true → ∀ ps qs xs ys, List.Forall₂ R ps qs →
      List.Forall₂ R xs ys → R (evalRule n r m ps xs rl) (evalRule n r m' qs ys (g rl)))
    {ps qs : List ℕ} (hp : List.Forall₂ R ps qs) (T : List Rule) (j : ℕ)
    (hw : wfAux r d o j T = true) (xs ys : List ℕ) (hx : List.Forall₂ R xs ys) :
    List.Forall₂ R
      (T.foldl (fun cur rl => cur ++ [evalRule n r m ps cur rl]) xs)
      ((T.map g).foldl (fun cur rl => cur ++ [evalRule n r m' qs cur rl]) ys) := by
  induction T generalizing j xs ys with
  | nil => exact hx
  | cons rl rest ih =>
    simp only [wfAux, Bool.and_eq_true] at hw
    apply ih (j + 1) hw.2
    apply List.rel_append hx
    refine .cons (step j rl ?_ _ _ _ _ hp hx) .nil
    simpa only [wfAux, Bool.and_true] using hw.1

private theorem allRelated {n r x y : ℕ} {σ : Equiv.Perm (Fin r → Fin n)}
    (h : Related r σ x y) :
    (x == 2 ^ (n ^ r) - 1) = (y == 2 ^ (n ^ r) - 1) := by
  have full : Related r σ (2 ^ (n ^ r) - 1) (2 ^ (n ^ r) - 1) := by
    intro i
    simp only [Nat.testBit_two_pow_sub_one, moveSmall]
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq]
  constructor
  · rintro rfl
    apply Nat.eq_of_testBit_eq
    intro j
    obtain ⟨i, rfl⟩ := moveOnto (r := r) σ j
    exact (h i).symm.trans (full i)
  · rintro rfl
    exact Nat.eq_of_testBit_eq fun i => (h i).trans (full i).symm

private theorem answerTrans {n r m m' : ℕ} {o b : Bool} {T : List Rule} {s : ℕ → ℕ}
    (hw : WellFormed r o T = true) (p : Equiv.Perm (Fin r)) (v : Equiv.Perm (Fin n))
    (hs : ∀ a, Valid r a → Valid r (s a)) (hc : ∀ a (ha : Valid r a), p (coord ha) = coord (hs a ha))
    (hadj : ∀ u t : Fin n, adj m u t = adj m' (v u) (v t))
    (hlt : ∀ u t : Fin n, decide (u < t) = if b then decide (v t < v u) else decide (v u < v t)) :
    answer n r m T = answer n r m' (T.map (tr s b)) := by
  let R := Related r (p.arrowCongr v)
  have it (k : ℕ) (xs ys : List ℕ) (hx : List.Forall₂ R xs ys) :
      List.Forall₂ R (iter n r m T k xs) (iter n r m' (T.map (tr s b)) k ys) := by
    induction k generalizing xs ys with
    | zero => exact hx
    | succ k ih =>
      apply ih
      simp only [WellFormed, Bool.and_eq_true] at hw
      exact foldTrans (fun _ rl h _ _ _ _ hp hx => evalTrans p v hs hc hadj hlt hp hx rl h)
        hx T 0 hw.2 [] [] .nil
  have zeros (l : List Rule) :
      List.Forall₂ R (l.map fun _ => 0) ((l.map (tr s b)).map fun _ => 0) := by
    induction l with
    | nil => exact .nil
    | cons _ _ ih => exact .cons (zeroRelated _) ih
  unfold answer
  rw [List.length_map]
  exact allRelated (getRelated (it _ _ _ (zeros T)) T.length)

private theorem mapped {T U : List Rule} (g : Rule → Rule) (hl : U.length = T.length)
    (h : ∀ j, j < T.length → U.getD j (.prev 0) = g (T.getD j (.prev 0))) : U = T.map g := by
  apply List.ext_getElem (by simpa only [List.length_map] using hl)
  intro j hj hk
  have h' : j < T.length := hl ▸ hj
  simpa only [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ h', List.getElem_map] using h j h'

private theorem renameAnswer {n r m : ℕ} {o : Bool} {T : List Rule} (hw : WellFormed r o T = true)
    (s : ℕ → ℕ) (hs : ∀ a, Valid r a → Valid r (s a))
    (hin : ∀ a b, Valid r a → Valid r b → s a = s b → a = b) :
    answer n r m (T.map (tr s false)) = answer n r m T := by
  let f (i : Fin r) := coord (hs (i.val+1) ⟨by omega, by omega⟩)
  have hi : Function.Injective f := by
    intro i j he
    have e := congrArg (fun k : Fin r => k.val + 1) he
    simp only [f, coordVal] at e
    have eqv := hin _ _ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ e
    exact Fin.ext (by omega)
  let p := Equiv.ofBijective f ⟨hi, Finite.surjective_of_injective hi⟩
  apply (answerTrans hw p (Equiv.refl _) hs ?_ (fun _ _ => rfl) (fun _ _ => rfl)).symm
  intro a ha
  apply Fin.ext
  change s ((coord ha).val + 1) - 1 = s a - 1
  rw [coordVal]

private def Mirror (n m m' : ℕ) := ∀ u t : Fin n, adj m u t = adj m' u.rev t.rev

private theorem mirrorSym {n m m'} (h : Mirror n m m') : Mirror n m' m := by
  intro u t
  simpa only [Fin.rev_rev] using (h u.rev t.rev).symm

private theorem mirrorAnswer {n r m m' : ℕ} {o : Bool} {T : List Rule} (hw : WellFormed r o T = true)
    (h : Mirror n m m') : answer n r m T = answer n r m' (T.map (tr id true)) := by
  apply answerTrans hw (Equiv.refl _) Fin.revPerm (fun _ ha => ha) (fun _ _ => rfl) h
  intro u t
  change decide (u < t) = decide (t.rev < u.rev)
  simp

private theorem mirrorColors {n m m' : ℕ} (h : Mirror n m m') : threeCol n m = threeCol n m' := by
  have one {x y} (hh : Mirror n x y) (hx : threeCol n x = true) : threeCol n y = true := by
    obtain ⟨c,hc⟩ := colors.mp hx
    exact colors.mpr ⟨fun u => c u.rev, fun u t he => hc _ _ ((mirrorSym hh u t).symm.trans he)⟩
  exact Bool.eq_iff_iff.mpr ⟨one h, one (mirrorSym h)⟩

private theorem adjSym (m u t : ℕ) : adj m u t = adj m t u := by
  simp only [adj, pair_sym u t, (bne_comm : (u != t) = (t != u))]

private theorem mirrorExists (n m : ℕ) : ∃ z, z < 2 ^ tri n ∧ Mirror n m z := by
  let p (k : ℕ) := decide (∃ i j : Fin n, i < j ∧ pairIdx i j = k ∧ adj m i.rev j.rev = true)
  let z := maskOf (tri n) p
  refine ⟨z, maskBound _ _, mirrorSym ?_⟩
  have asc (i j : Fin n) (hij : i < j) : adj z i j = adj m i.rev j.rev := by
    have hn : i.val ≠ j.val := Nat.ne_of_lt hij
    apply Bool.eq_iff_iff.mpr
    change ((i.val != j.val) && (maskOf (tri n) p).testBit (pairIdx i j)) = true ↔ _
    rw [bne_iff_ne.mpr hn, Bool.true_and, bitMask, decide_eq_true (pair_lt hij), Bool.true_and]
    change decide (∃ a b : Fin n, a < b ∧ pairIdx a b = pairIdx i j ∧ adj m a.rev b.rev = true) = true ↔ _
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨a,b,hab,he,hh⟩
      obtain ⟨ea,eb⟩ := pair_unique (show a.val < b.val from hab) (show i.val < j.val from hij) he
      obtain rfl := Fin.ext ea
      obtain rfl := Fin.ext eb
      exact hh
    · exact fun he => ⟨i,j,hij,rfl,he⟩
  intro u t
  rcases lt_trichotomy u t with h | rfl | h
  · exact asc _ _ h
  · simp [adj]
  · rw [adjSym z, adjSym m]
    exact asc _ _ h

private theorem mirrorRight {r : ℕ} {o : Bool} {T : List Rule} (hw : WellFormed r o T = true)
    (N : ℕ) : rightTo N r (T.map (tr id true)) = rightTo N r T := by
  apply Bool.eq_iff_iff.mpr
  simp only [rightTo, List.all_eq_true, List.mem_range, beq_iff_eq]
  constructor <;> intro h k hk m _
  · obtain ⟨z,hz,hm⟩ := mirrorExists (k+1) m
    exact (mirrorAnswer hw hm).trans ((h k hk z hz).trans (mirrorColors hm).symm)
  · obtain ⟨z,hz,hm⟩ := mirrorExists (k+1) m
    exact (mirrorAnswer hw (mirrorSym hm)).symm.trans ((h k hk z hz).trans (mirrorColors hm).symm)
private theorem constantMask (N : ℕ) :
    maskOf N (fun _ => false) = 0 ∧ maskOf N (fun _ => true) = 2^N-1 := by
  constructor <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp [bitMask, Nat.testBit_two_pow_sub_one]

private theorem swaps (n r m : ℕ) (prv cur : List ℕ) (a b : ℕ) :
    evalRule n r m prv cur (.E a b) = evalRule n r m prv cur (.E b a) ∧
    evalRule n r m prv cur (.eq a b) = evalRule n r m prv cur (.eq b a) ∧
    evalRule n r m prv cur (.and a b) = evalRule n r m prv cur (.and b a) ∧
    evalRule n r m prv cur (.or a b) = evalRule n r m prv cur (.or b a) ∧
    evalRule n r m prv cur (.E a a) = 0 ∧ evalRule n r m prv cur (.lt a a) = 0 ∧
    evalRule n r m prv cur (.eq a a) = 2 ^ (n ^ r) - 1 := by
  refine ⟨congrArg (maskOf (n^r)) (funext fun t => adjSym m (dig n t a) (dig n t b)), ?_, Nat.and_comm _ _, Nat.or_comm _ _, ?_, ?_, ?_⟩
  · apply congrArg (maskOf _)
    funext t
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    exact eq_comm
  · simpa only [evalRule, adj, bne_self_eq_false, Bool.false_and] using (constantMask (n^r)).1
  · simpa only [evalRule, lt_self_iff_false, decide_false] using (constantMask (n^r)).1
  · simpa only [evalRule, beq_self_eq_true] using (constantMask (n^r)).2

end PEqualNP.Outside.L_lib_25561


theorem PEqualNP.Outside.L_lib_25561 : ∀ (n r m : ℕ) (ordered : Bool) (T : List PEqualNP.UniformTemplate.Rule),
  PEqualNP.UniformTemplate.WellFormed r ordered T = true →
  (∀ (σ : ℕ → ℕ) (Tp : List PEqualNP.UniformTemplate.Rule),
    (∀ a : ℕ, 1 ≤ a → a ≤ r → 1 ≤ σ a ∧ σ a ≤ r) →
    (∀ a b : ℕ, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r → σ a = σ b → a = b) →
    Tp.length = T.length →
    (∀ j : ℕ, j < T.length →
      (∀ a b : ℕ, T.getD j (PEqualNP.UniformTemplate.Rule.prev 0) = PEqualNP.UniformTemplate.Rule.E a b → Tp.getD j (PEqualNP.UniformTemplate.Rule.prev 0) = PEqualNP.UniformTemplate.Rule.E (σ a) (σ b)) ∧
      (∀ a b : ℕ, T.getD j (PEqualNP.UniformTemplate.Rule.prev 0) = PEqualNP.UniformTemplate.Rule.eq a b → Tp.getD j (PEqualNP.UniformTemplate.Rule.prev 0) = PEqualNP.UniformTemplate.Rule.eq (σ a) (σ b)) ∧
      (∀ a b : ℕ, T.getD j (PEqualNP.UniformTemplate.Rule.prev 0) = PEqualNP.UniformTemplate.Rule.lt a b → Tp.getD j (PEqualNP.UniformTemplate.Rule.prev 0) = PEqualNP.UniformTemplate.Rule.lt (σ a) (σ b)) ∧
      (∀ a i : ℕ, T.getD j (PEqualNP.UniformTemplate.Rule.prev 0) = PEqualNP.UniformTemplate.Rule.ex a i → Tp.getD j (PEqualNP.UniformTemplate.Rule.prev 0) = PEqualNP.UniformTemplate.Rule.ex (σ a) i) ∧
      ((∀ a b : ℕ, T.getD j (PEqualNP.UniformTemplate.Rule.prev 0) ≠ PEqualNP.UniformTemplate.Rule.E a b ∧ T.getD j (PEqualNP.UniformTemplate.Rule.prev 0) ≠ PEqualNP.UniformTemplate.Rule.eq a b ∧ T.getD j (PEqualNP.UniformTemplate.Rule.prev 0) ≠ PEqualNP.UniformTemplate.Rule.lt a b ∧ T.getD j (PEqualNP.UniformTemplate.Rule.prev 0) ≠ PEqualNP.UniformTemplate.Rule.ex a b) → Tp.getD j (PEqualNP.UniformTemplate.Rule.prev 0) = T.getD j (PEqualNP.UniformTemplate.Rule.prev 0))) →
    PEqualNP.UniformTemplate.WellFormed r ordered Tp = true ∧ PEqualNP.UniformTemplate.answer n r m Tp = PEqualNP.UniformTemplate.answer n r m T) ∧
  (∀ (m' : ℕ) (Tr : List PEqualNP.UniformTemplate.Rule),
    (∀ u v : ℕ, u < n → v < n → PEqualNP.UniformTemplate.adj m' u v = PEqualNP.UniformTemplate.adj m (n - 1 - u) (n - 1 - v)) →
    Tr.length = T.length →
    (∀ j : ℕ, j < T.length →
      (∀ a b : ℕ, T.getD j (PEqualNP.UniformTemplate.Rule.prev 0) = PEqualNP.UniformTemplate.Rule.lt a b → Tr.getD j (PEqualNP.UniformTemplate.Rule.prev 0) = PEqualNP.UniformTemplate.Rule.lt b a) ∧
      ((∀ a b : ℕ, T.getD j (PEqualNP.UniformTemplate.Rule.prev 0) ≠ PEqualNP.UniformTemplate.Rule.lt a b) → Tr.getD j (PEqualNP.UniformTemplate.Rule.prev 0) = T.getD j (PEqualNP.UniformTemplate.Rule.prev 0))) →
    PEqualNP.UniformTemplate.WellFormed r ordered Tr = true ∧ PEqualNP.UniformTemplate.answer n r m' Tr = PEqualNP.UniformTemplate.answer n r m T ∧
    ∀ N : ℕ, PEqualNP.UniformTemplate.rightTo N r Tr = PEqualNP.UniformTemplate.rightTo N r T) ∧
  (∀ (prv cur : List ℕ) (a b : ℕ),
    PEqualNP.UniformTemplate.evalRule n r m prv cur (PEqualNP.UniformTemplate.Rule.E a b) = PEqualNP.UniformTemplate.evalRule n r m prv cur (PEqualNP.UniformTemplate.Rule.E b a) ∧
    PEqualNP.UniformTemplate.evalRule n r m prv cur (PEqualNP.UniformTemplate.Rule.eq a b) = PEqualNP.UniformTemplate.evalRule n r m prv cur (PEqualNP.UniformTemplate.Rule.eq b a) ∧
    PEqualNP.UniformTemplate.evalRule n r m prv cur (PEqualNP.UniformTemplate.Rule.and a b) = PEqualNP.UniformTemplate.evalRule n r m prv cur (PEqualNP.UniformTemplate.Rule.and b a) ∧
    PEqualNP.UniformTemplate.evalRule n r m prv cur (PEqualNP.UniformTemplate.Rule.or a b) = PEqualNP.UniformTemplate.evalRule n r m prv cur (PEqualNP.UniformTemplate.Rule.or b a) ∧
    PEqualNP.UniformTemplate.evalRule n r m prv cur (PEqualNP.UniformTemplate.Rule.E a a) = 0 ∧
    PEqualNP.UniformTemplate.evalRule n r m prv cur (PEqualNP.UniformTemplate.Rule.lt a a) = 0 ∧
    PEqualNP.UniformTemplate.evalRule n r m prv cur (PEqualNP.UniformTemplate.Rule.eq a a) = 2 ^ (n ^ r) - 1) := by
  intro n r m o T hw
  refine ⟨?_, ?_, L_lib_25561.swaps n r m⟩
  · intro s U hs hi hl ht
    have hU : U = T.map (L_lib_25561.tr s false) := by
      apply L_lib_25561.mapped _ hl
      intro j hj
      obtain ⟨hE, heq, hlt, hex, hrest⟩ := ht j hj
      generalize T.getD j (.prev 0) = t at *
      cases t <;> first | exact hE _ _ rfl | exact heq _ _ rfl | exact hlt _ _ rfl |
        exact hex _ _ rfl | exact hrest (by intros; simp)
    subst U
    have hs' (a) (h : L_lib_25561.Valid r a) := hs a h.1 h.2
    exact ⟨L_lib_25561.formed false hs' hw, L_lib_25561.renameAnswer hw s hs'
      (fun a b ha hb => hi a b ha.1 ha.2 hb.1 hb.2)⟩
  · intro z U hg hl ht
    have hU : U = T.map (L_lib_25561.tr id true) := by
      apply L_lib_25561.mapped _ hl
      intro j hj
      obtain ⟨hlt, hrest⟩ := ht j hj
      generalize T.getD j (.prev 0) = t at *
      cases t <;> first | exact hlt _ _ rfl | exact hrest (by intros; simp)
    subst U
    have hm : L_lib_25561.Mirror n z m := by
      intro u v
      simpa only [Fin.val_rev, Nat.sub_sub, Nat.add_comm 1] using hg u v u.isLt v.isLt
    exact ⟨L_lib_25561.formed true (fun _ ha => ha) hw,
      (L_lib_25561.mirrorAnswer hw (L_lib_25561.mirrorSym hm)).symm, L_lib_25561.mirrorRight hw⟩
