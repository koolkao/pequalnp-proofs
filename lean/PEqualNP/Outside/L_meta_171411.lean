import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171411

open Equiv Equiv.Perm

variable {α : Type} [Fintype α] [DecidableEq α]

private def Family (H : Subgroup (Perm α)) (t : ℕ) : Prop :=
  ∃ (R : Finset α) (ι : Type) (f : ι → Perm α),
    R.card ≤ 2 * t ∧ Nat.card ι = 2 ^ t ∧
    Function.Injective (fun i => (f i : Perm α ⧸ H)) ∧
    (∀ i x, x ∉ R → f i x = x) ∧
    (∀ i, f i * f i = 1) ∧
    (∀ i j, ∃ k, f i * f j = f k)

omit [Fintype α] [DecidableEq α] in
private theorem emptyFamily (H : Subgroup (Perm α)) : Family H 0 := by
  refine ⟨∅, Unit, fun _ => 1, by simp, by simp, ?_, by simp, by simp, ?_⟩
  · exact fun _ _ _ => Subsingleton.elim _ _
  · exact fun _ _ => ⟨(), one_mul _⟩

omit [DecidableEq α] in
private theorem rankBound {H : Subgroup (Perm α)} {t : ℕ}
    (h : Family H t) : t ≤ Nat.log 2 H.index := by
  obtain ⟨_, ι, f, _, hc, hi, _⟩ := h
  apply Nat.le_log_of_pow_le (by decide)
  rw [← hc, Subgroup.index_eq_card]
  exact Nat.card_le_card_of_injective _ hi

omit [Fintype α] in
private theorem extendFamily {H : Subgroup (Perm α)} {t : ℕ}
    {R : Finset α} {ι : Type} (f : ι → Perm α)
    (hr : R.card ≤ 2 * t) (hc : Nat.card ι = 2 ^ t)
    (hi : Function.Injective (fun i => (f i : Perm α ⧸ H)))
    (hf : ∀ i x, x ∉ R → f i x = x) (hs : ∀ i, f i * f i = 1)
    (hm : ∀ i j, ∃ k, f i * f j = f k)
    (x y : α) (hx : x ∉ R) (hy : y ∉ R)
    (hd : ∀ i j, (f i : Perm α ⧸ H) ≠ ↑(swap x y * f j)) :
    Family H (t + 1) := by
  classical
  let d (b : Bool) : Perm α := if b then swap x y else 1
  let e (p : Bool × ι) := d p.1 * f p.2
  have hcomm i b : Commute (f i) (d b) := by
    cases b
    · simp [d]
    · change f i * swap x y = swap x y * f i
      rw [mul_swap_eq_swap_mul, hf i x hx, hf i y hy]
  have hprod b c : d b * d c = d (Bool.xor b c) := by
    cases b <;> cases c <;> simp [d]
  refine ⟨insert x (insert y R), Bool × ι, e, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := Finset.card_insert_le x (insert y R)
    have := Finset.card_insert_le y R
    omega
  · rw [Nat.card_prod, hc, pow_succ, mul_comm]
    simp [Nat.card_eq_fintype_card]
  · rintro ⟨b,i⟩ ⟨c,j⟩ h
    cases b <;> cases c <;> simp only [e, d, Bool.false_eq_true, ite_false, one_mul,
      ite_true] at h
    · exact Prod.ext rfl (hi h)
    · exact (hd i j h).elim
    · exact (hd j i h.symm).elim
    · exact Prod.ext rfl (hi (QuotientGroup.mk_mul_left_cancel_iff.mp h))
  · rintro ⟨b,i⟩ z hz
    simp only [Finset.mem_insert, not_or] at hz
    cases b <;> simp [e, d, mul_apply, hf i z hz.2.2, swap_apply_of_ne_of_ne hz.1 hz.2.1]
  · rintro ⟨b,i⟩
    change d b * f i * (d b * f i) = 1
    rw [(hcomm i b).mul_mul_mul_comm, hs, mul_one]
    cases b <;> simp [d]
  · rintro ⟨b,i⟩ ⟨c,j⟩
    obtain ⟨k,hk⟩ := hm i j
    refine ⟨(Bool.xor b c,k), ?_⟩
    change d b * f i * (d c * f j) = d (Bool.xor b c) * f k
    rw [(hcomm i c).mul_mul_mul_comm, hprod, hk]

private theorem evenList
    (K : Subgroup (Perm α))
    (hpair : ∀ a b : Perm α, a.IsSwap → b.IsSwap → a * b ∈ K)
    (l : List (Perm α)) (hl : ∀ a ∈ l, IsSwap a) (he : sign l.prod = 1) :
    l.prod ∈ K := by
  match l with
  | [] => exact K.one_mem
  | [a] =>
    have ha := (hl a (by simp)).sign_eq
    simp only [List.prod_singleton, ha] at he
    exact (by decide : (-1 : ℤˣ) ≠ 1) he |>.elim
  | a :: b :: rest =>
    have ha := hl a (by simp)
    have hb := hl b (by simp)
    have hr : sign rest.prod = 1 := by
      simpa [ha.sign_eq, hb.sign_eq] using he
    simpa only [List.prod_cons, ← mul_assoc] using
      K.mul_mem (hpair a b ha hb)
        (evenList K hpair rest (fun c hc => hl c (by simp [hc])) hr)

private theorem evenFromThree
    (K : Subgroup (Perm α)) (h : ∀ c : Perm α, IsThreeCycle c → c ∈ K)
    (g : Perm α) (hg : sign g = 1) : g ∈ K := by
  have hle : Subgroup.closure {c : Perm α | IsThreeCycle c} ≤ K :=
    (Subgroup.closure_le K).mpr (fun c hc => h c hc)
  obtain ⟨⟨l, hl, hs⟩⟩ := truncSwapFactors g
  subst g
  exact evenList K (fun _ _ ha hb => hle (ha.mul_mem_closure_three_cycles hb)) l hs hg

private theorem finishFamily {H : Subgroup (Perm α)} {R : Finset α}
    {ι : Type} (f : ι → Perm α)
    (hf : ∀ i x, x ∉ R → f i x = x) (hs : ∀ i, f i * f i = 1)
    (hm : ∀ i j, ∃ k, f i * f j = f k)
    (hc : ∀ x ∉ R, ∀ y ∉ R, ∃ i, f i * swap x y ∈ H)
    (g : Perm α) (hfix : ∀ r ∈ R, g r = r) (he : sign g = 1) : g ∈ H := by
  classical
  let A := {x : α // x ∉ R}
  let emb : Perm A →* Perm α := ofSubtype
  have comm (i : ι) (x y : A) : Commute (f i) (swap x.val y.val) := by
    change f i * swap x.val y.val = _
    rw [mul_swap_eq_swap_mul, hf i x x.property, hf i y y.property]
  have hthree (c : Perm A) (ht : c.IsThreeCycle) : emb c ∈ H := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < c.support.card by rw [ht.card_support]; decide)
    let y := c x
    let z := c y
    have hfac : emb c = swap x.val y.val * swap y.val z.val := by
      calc
        emb c = emb (swap x y * swap y z) := congrArg emb (ht.eq_swap_mul_swap_iff_mem_support.mpr hx)
        _ = _ := by rw [map_mul]; exact congrArg₂ (· * ·) (ofSubtype_swap_eq x y) (ofSubtype_swap_eq y z)
    obtain ⟨i, hi⟩ := hc x x.property y y.property
    obtain ⟨j, hj⟩ := hc y y.property z z.property
    obtain ⟨k, hk⟩ := hm i j
    have hmem := H.mul_mem hi hj
    rw [(comm j x y).symm.mul_mul_mul_comm, hk, ← hfac] at hmem
    have hcom : Commute (f k) (emb c) := hfac ▸ (comm k x y).mul_right (comm k y z)
    have hfour := H.pow_mem hmem 4
    have htwo : f k ^ 2 = 1 := by rw [pow_two, hs]
    have hthree : emb c ^ 3 = 1 := by
      rw [← map_pow, ← ht.orderOf, pow_orderOf_eq_one, map_one]
    rwa [hcom.mul_pow, show f k ^ 4 = 1 by rw [show 4 = 2 * 2 by decide, pow_mul, htwo, one_pow],
      one_mul, show emb c ^ 4 = emb c by rw [pow_succ, hthree, one_mul]] at hfour
  have hg : g ∈ emb.range := by
    apply mem_range_ofSubtype_iff.mpr
    intro x hx hr
    exact mem_support.mp hx (hfix x hr)
  obtain ⟨c, rfl⟩ := hg
  apply evenFromThree (H.comap emb) hthree c
  exact (sign_ofSubtype c).symm.trans he

private theorem solve (s : ℕ) (H : Subgroup (Perm α)) (hidx : H.index ≤ s) :
    ∃ R : Finset α, R.card ≤ 2 * Nat.log 2 s ∧
      ∀ g : Perm α, (∀ r ∈ R, g r = r) → sign g = 1 → g ∈ H := by
  classical
  let t := Nat.findGreatest (Family H) (Nat.log 2 H.index)
  have ht : Family H t := Nat.findGreatest_spec (Nat.zero_le _) (emptyFamily H)
  have hmax : ¬ Family H (t + 1) := by
    intro h
    have := Nat.le_findGreatest (rankBound h) h
    change t + 1 ≤ t at this
    omega
  obtain ⟨R, ι, f, hr, hc, hi, hf, hs, hm⟩ := ht
  refine ⟨R, hr.trans (Nat.mul_le_mul_left 2 ?_), finishFamily f hf hs hm ?_⟩
  · exact (Nat.findGreatest_le _).trans (Nat.log_mono_right hidx)
  · intro x hx y hy
    have hn : ¬ ∀ i j, (f i : Perm α ⧸ H) ≠ ↑(swap x y * f j) :=
      fun hd => hmax (extendFamily f hr hc hi hf hs hm x y hx hy hd)
    push Not at hn
    obtain ⟨i, j, hij⟩ := hn
    have hh := QuotientGroup.eq.mp hij
    obtain ⟨k, hk⟩ := hm i j
    refine ⟨k, ?_⟩
    have hcomm : f j * swap x y = swap x y * f j := by
      rw [mul_swap_eq_swap_mul, hf j x hx, hf j y hy]
    rwa [inv_eq_of_mul_eq_one_left (hs i), ← hcomm, ← mul_assoc, hk] at hh

open scoped Pointwise

private def Mid (b : ℕ) (A : Finset α) :=
  2 * b ≤ A.card ∧ A.card + 2 * b ≤ Fintype.card α

private def Trace (b : ℕ) (S : Finset α) (f : Finset α → Bool) :=
  ∀ A D, Mid b A → Mid b D → (∀ x ∈ S, x ∈ A ↔ x ∈ D) → f A = f D

private theorem interpolate {b : ℕ} {A D U : Finset α} (hu : U.card ≤ 2*b) (hd : Mid b D) :
    ∃ Y : Finset α, Y.card = D.card ∧ ∀ x ∈ U, x ∈ Y ↔ x ∈ A := by
  classical
  have hk := Finset.card_le_card (Finset.inter_subset_right (s₁ := A) (s₂ := U))
  have hl : D.card - (A ∩ U).card ≤ Uᶜ.card := by
    rw [Finset.card_compl]
    obtain ⟨_, h⟩ := hd
    omega
  obtain ⟨F,hF,hc⟩ := Finset.exists_subset_card_eq hl
  have hdis : Disjoint (α := Finset _) (A ∩ U) F := Finset.disjoint_left.mpr fun _ h h' =>
    (Finset.mem_compl.mp (hF h')) (Finset.mem_inter.mp h).2
  refine ⟨(A ∩ U) ∪ F, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdis, hc]
    have := hd.1
    omega
  · intro x hx
    have hn : x ∉ F := fun h => (Finset.mem_compl.mp (hF h)) hx
    simp [hx, hn]

private theorem transport {S A D : Finset α} (hc : A.card = D.card)
    (hS : ∀ x ∈ S, x ∈ A ↔ x ∈ D) (hr : S.card + 2 ≤ A.card) :
    ∃ p : Perm α, (∀ x ∈ S, p x = x) ∧ sign p = 1 ∧ A.image p = D := by
  classical
  let E := {x : α // x ∉ S}
  let a := A.subtype (· ∉ S)
  let d := D.subtype (· ∉ S)
  have filterOut (T : Finset α) : T.filter (· ∉ S) = T \ S := by ext; simp
  have hinter : A ∩ S = D ∩ S := by
    ext x
    by_cases hx : x ∈ S
    · simp [hx, hS x hx]
    · simp [hx]
  have ha : a.card = d.card := by
    simp only [a, d, Finset.card_subtype, filterOut]
    have h := Finset.card_sdiff_add_card_inter A S
    rw [hinter] at h
    have := Finset.card_sdiff_add_card_inter D S
    omega
  let e : ↥a ≃ ↥d := Finset.equivOfCardEq ha
  let q : Perm E := e.extendSubtype
  let p : Perm α := ofSubtype q
  have fix : ∀ x ∈ S, p x = x := fun _ hx => ofSubtype_apply_of_not_mem q (not_not.mpr hx)
  have mapMem (x : α) : p x ∈ D ↔ x ∈ A := by
    by_cases hx : x ∈ S
    · rw [fix x hx, hS x hx]
    · let y : E := ⟨x,hx⟩
      change ofSubtype q y.val ∈ D ↔ y.val ∈ A
      rw [ofSubtype_apply_coe]
      rw [← Finset.mem_subtype (p := (· ∉ S)) (a := q y), ← Finset.mem_subtype (p := (· ∉ S)) (a := y)]
      change e.extendSubtype y ∈ d ↔ y ∈ a
      by_cases hy : y ∈ a
      · rw [extendSubtype_apply_of_mem e y hy]
        exact iff_of_true (e ⟨y,hy⟩).property hy
      · rw [extendSubtype_apply_of_not_mem e y hy]
        exact iff_of_false (e.toCompl ⟨y,hy⟩).property hy
  have img : A.image p = D := by
    ext x
    obtain ⟨y,rfl⟩ := p.surjective x
    simpa using (mapMem y).symm
  rcases Int.units_eq_one_or (sign p) with he|he
  · exact ⟨p,fix,he,img⟩
  · have hl : 1 < (A \ S).card := by
      have := Finset.card_le_card_sdiff_add_card (s := A) (t := S)
      omega
    obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp hl
    obtain ⟨hx,hxs⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hy,hys⟩ := Finset.mem_sdiff.mp hy
    have keep : A.image (swap x y) = A := by
      ext z
      obtain ⟨u,rfl⟩ := (swap x y).surjective z
      simp only [Finset.mem_image, (swap x y).injective.eq_iff, exists_eq_right]
      by_cases h : u = x
      · simp [h, hx, hy]
      by_cases h' : u = y
      · simp [h', hx, hy]
      · rw [swap_apply_of_ne_of_ne h h']
    refine ⟨p * swap x y, ?_, by simp [he, sign_swap hne], ?_⟩
    · intro z hz
      have hzx : z ≠ x := fun h => hxs (h ▸ hz)
      have hzy : z ≠ y := fun h => hys (h ▸ hz)
      rw [mul_apply, swap_apply_of_ne_of_ne hzx hzy, fix z hz]
    · change A.image (p ∘ swap x y) = D
      rw [← Finset.image_image, keep, img]

private def Invar (S : Finset α) (f : Finset α → Bool) :=
  ∀ (p : Perm α), (∀ x ∈ S, p x = x) → sign p = 1 → ∀ A, f (A.image p) = f A

private def translate (p : Perm α) (f : Finset α → Bool) (A : Finset α) :=
  f (A.image (p⁻¹ : Perm α))

omit [Fintype α] in
private theorem transMul (p q : Perm α) (f : Finset α → Bool) :
    translate (p*q) f = translate p (translate q f) := by
  funext A
  simp only [translate, mul_inv_rev, coe_mul, Finset.image_image]

omit [Fintype α] in
private theorem transOne (f : Finset α → Bool) : translate 1 f = f := by
  funext A
  simp [translate]

private theorem supportOfPool (s : ℕ) (f : Finset α → Bool) (pool : Finset (Finset α → Bool))
    (hp : ∀ p : Perm α, translate p f ∈ pool) (hc : pool.card ≤ s) :
    ∃ S : Finset α, S.card ≤ 2 * Nat.log 2 s ∧ Invar S f := by
  classical
  let H : Subgroup (Perm α) := {
    carrier := {p | translate p f = f}
    one_mem' := transOne f
    mul_mem' := fun {p q} (hp : translate p f = f) (hq : translate q f = f) => by
      change translate (p*q) f = f
      rw [transMul, hq, hp]
    inv_mem' := fun {p} (hp : translate p f = f) => by
      change translate p⁻¹ f = f
      calc
        _ = translate p⁻¹ (translate p f) := by rw [hp]
        _ = f := by rw [← transMul, inv_mul_cancel, transOne] }
  have hi : H.index ≤ s := by
    let lift (a : Perm α ⧸ H) : ↥pool := ⟨translate a.out f, hp _⟩
    have inj : Function.Injective lift := by
      intro a b h
      have eqv : translate a.out f = translate b.out f := congrArg Subtype.val h
      have hmem : a.out⁻¹ * b.out ∈ H := by
        change translate _ f = f
        rw [transMul, ← eqv, ← transMul, inv_mul_cancel, transOne]
      exact a.out_eq.symm.trans ((QuotientGroup.eq.mpr hmem).trans b.out_eq)
    rw [Subgroup.index_eq_card]
    exact (Nat.card_le_card_of_injective lift inj).trans (by simpa [Nat.card_eq_fintype_card] using hc)
  obtain ⟨S,hs,h⟩ := solve s H hi
  refine ⟨S,hs,fun p hfix he A => ?_⟩
  have hh : translate p⁻¹ f = f := H.inv_mem (h p hfix he)
  simpa [translate] using congrFun hh A

private theorem transfer {b : ℕ} {S T : Finset α} {g f : Finset α → Bool} {A D : Finset α}
    (hb : 2 ≤ b) (hs : S.card ≤ b) (ht : T.card ≤ b) (hinv : Invar S g)
    (hf : Trace b T f) (ha : Mid b A) (hd : Mid b D) (agree : ∀ x ∈ S, x ∈ A ↔ x ∈ D)
    (force : ∀ Y, f Y = f A → g Y = g A) : g A = g D := by
  classical
  have hu := Finset.card_union_le (s := S) (t := T)
  obtain ⟨Y,hc,hy⟩ := interpolate (A := A) (U := S ∪ T) (by omega) hd
  have hym : Mid b Y := by simpa only [Mid, hc] using (show Mid b D from hd)
  obtain ⟨p,hp,he,himg⟩ := transport hc
    (fun x hx => (hy x (Finset.mem_union_left _ hx)).trans (agree x hx)) (by have := hd.1; omega)
  have hval := hf Y A hym ha (fun x hx => hy x (Finset.mem_union_right _ hx))
  rw [← himg, hinv p hp he, force Y hval]

open PEqualNP.CircuitLowerBounds

private def Forces {β : Type} (g : β → Bool) (f : ℕ → β → Bool) (rs : List ℕ) (A : β) :=
  ∃ r ∈ rs, ∀ Y, f r Y = f r A → g Y = g A

private def num (N : ℕ) := N*(N-1)/2
private def idx {N : ℕ} (i j : Fin N) := UniformTemplate.pairIdx i.val j.val
private theorem num_step (j : ℕ) : num (j+1) = num j + j := by
  simp only [num, ← Nat.choose_two_right, Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]
private theorem num_mono {i j : ℕ} (h : i ≤ j) : num i ≤ num j := by
  simpa only [num, ← Nat.choose_two_right] using Nat.choose_le_choose 2 h
private theorem idx_sort {N} {i j : Fin N} (h : i < j) : idx i j = num j + i := by
  simp [idx, UniformTemplate.pairIdx, num, min_eq_left (Fin.le_iff_val_le_val.mp h.le),
    max_eq_right (Fin.le_iff_val_le_val.mp h.le)]
private theorem idx_comm {N} (i j : Fin N) : idx i j = idx j i := by
  simp only [idx, UniformTemplate.pairIdx, min_comm i.val j.val, max_comm i.val j.val]
private theorem idx_bound {N} {i j : Fin N} (h : i < j) : idx i j < num N := by
  have := num_mono j.isLt
  rw [num_step] at this
  rw [idx_sort h]
  have := (show i.val < j.val from h)
  omega
private theorem idx_total {N w : ℕ} (h : w < num N) :
    ∃ i j : Fin N, i < j ∧ idx i j = w := by
  induction N with
  | zero => simp [num] at h
  | succ N ih =>
    by_cases lt : w < num N
    · obtain ⟨i,j,hij,he⟩ := ih lt
      exact ⟨i.castSucc,j.castSucc, hij, he⟩
    · rw [num_step] at h
      let i : Fin (N+1) := ⟨w-num N, by omega⟩
      have hij : i < Fin.last N := by change w-num N < N; omega
      refine ⟨i, Fin.last N, hij, ?_⟩
      rw [idx_sort hij]
      change num N + (w-num N) = w
      omega

private def step (ws : List Bool) (g : Gate) :=
  ws ++ [g.op.eval (g.inputs.map (fun i => ws.getD i false))]
private theorem fold_len (gs : List Gate) (ws : List Bool) :
    (gs.foldl step ws).length = ws.length + gs.length := by
  induction gs generalizing ws with
  | nil => simp
  | cons g gs ih => simp [ih, step]; omega
private theorem fold_old (gs : List Gate) (ws : List Bool) (w : ℕ) (h : w < ws.length) :
    (gs.foldl step ws).getD w false = ws.getD w false := by
  induction gs generalizing ws with
  | nil => rfl
  | cons g gs ih =>
    change (gs.foldl step (step ws g)).getD w false = _
    rw [ih _ (by simp [step]; omega)]
    exact List.getD_append _ _ _ _ h

private def opAt (n : ℕ) (C : Circuit) (w : ℕ) :=
  (C.gates.map Gate.op).getD (w-n) GateOp.and
private def reads (n : ℕ) (C : Circuit) (w : ℕ) :=
  (C.gates.map Gate.inputs).getD (w-n) []
private def early (n : ℕ) (C : Circuit) := ∀ w, n ≤ w → w < n+C.gates.length →
  ∀ c ∈ reads n C w, c < w
private def plainOp (o : GateOp) := o ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)
private def plainC (n : ℕ) (C : Circuit) := ∀ w, n ≤ w → w < n+C.gates.length →
  plainOp (opAt n C w) ∧ (opAt n C w = GateOp.not → (reads n C w).length = 1)
private def src : GateOp → Bool
  | .or => true
  | _ => false
private def dst : GateOp → Bool
  | .and => false
  | _ => true
private theorem gate_test (g : GateOp) (l : List ℕ) (f : ℕ → Bool) (h : plainOp g)
    (hs : g = GateOp.not → l.length = 1) :
    g.eval (l.map f) = dst g ↔ ∃ c ∈ l, f c = src g := by
  change g = .and ∨ g = .or ∨ g = .not at h
  rcases h with rfl | rfl | rfl
  · simp [GateOp.eval, dst, src, List.all_eq_false]
  · simp [GateOp.eval, dst, src, List.any_eq_true]
  · obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp (hs rfl)
    simp [GateOp.eval, dst, src]

private def valAt {β : Type} {N : ℕ} (X : β → Fin (num N) → Bool)
    (C : Circuit) (w : ℕ) (A : β) :=
  (C.wires (List.ofFn (X A))).getD w false

private def edge {N : ℕ} (x : Fin (num N) → Bool) (i j : Fin N) :=
  (List.ofFn x).getD (idx i j) false

private theorem inputVal {β : Type} {N : ℕ} (X : β → Fin (num N) → Bool)
    (C : Circuit) (A : β) {i j : Fin N} (h : i ≠ j) :
    valAt X C (idx i j) A = edge (X A) i j := by
  apply fold_old
  rw [List.length_ofFn]
  rcases lt_or_gt_of_ne h with h | h
  · exact idx_bound h
  · rw [idx_comm]; exact idx_bound h

private theorem gate_val {β : Type} {N : ℕ} {X : β → Fin (num N) → Bool} {C : Circuit} (A : β)
    (e : early (num N) C) (p : plainC (num N) C)
    {w : ℕ} (lo : num N ≤ w) (hi : w < num N + C.gates.length) :
    valAt X C w A = dst (opAt (num N) C w) ↔
      ∃ c ∈ reads (num N) C w, valAt X C c A = src (opAt (num N) C w) := by
  let j := w-num N
  have hj : j < C.gates.length := by dsimp [j]; omega
  let g := C.gates[j]
  have hop : opAt (num N) C w = g.op := by
    simp only [opAt, List.getD_eq_getElem _ _ (by simpa using hj : j < (C.gates.map Gate.op).length),
      List.getElem_map, j, g]
  have hrd : reads (num N) C w = g.inputs := by
    simp only [reads, List.getD_eq_getElem _ _ (by simpa using hj : j < (C.gates.map Gate.inputs).length),
      List.getElem_map, j, g]
  have hp := p w lo hi
  rw [hop, hrd] at hp ⊢
  let ws := (C.gates.take j).foldl step (List.ofFn (X A))
  have len : ws.length = w := by
    simp only [ws, fold_len, List.length_ofFn, List.length_take, min_eq_left hj.le, j]
    omega
  have wires : C.wires (List.ofFn (X A)) =
      (C.gates.drop (j+1)).foldl step (step ws g) := by
    unfold Circuit.wires
    change C.gates.foldl step _ = _
    conv_lhs => rw [← List.take_append_drop j C.gates, List.foldl_append,
      List.drop_eq_getElem_cons hj]
    rfl
  have old (c : ℕ) (hc : c < w) : valAt X C c A = ws.getD c false := by
    unfold valAt
    rw [wires, fold_old _ _ _ (by simp [step, len]; omega)]
    exact List.getD_append _ _ _ _ (len ▸ hc)
  have here : valAt X C w A = g.op.eval (g.inputs.map (fun i => ws.getD i false)) := by
    unfold valAt
    rw [wires, fold_old _ _ _ (by simp [step, len])]
    simp [step, List.getD_eq_getElem?_getD, len]
  rw [here, gate_test _ _ _ hp.1 hp.2]
  apply exists_congr
  intro c
  have hc (h : c ∈ g.inputs) := old c (e w lo hi c (hrd ▸ h))
  exact and_congr_right (fun h => by rw [hc h])


private def auto {N : ℕ} (C : Circuit) (p : Perm (Fin N)) (s : ℕ → ℕ) :=
  (∀ i j : Fin N, i < j → s (idx i j) = idx (p i) (p j)) ∧
  (∀ w : ℕ, num N ≤ w → w < num N+C.gates.length →
    num N ≤ s w ∧ s w < num N+C.gates.length ∧ opAt (num N) C (s w) = opAt (num N) C w ∧
    (reads (num N) C (s w)).toFinset = (reads (num N) C w).toFinset.image s) ∧
  s C.output = C.output

private theorem bool_eq {a b target : Bool} (h : (a = target ↔ b = target)) : a = b := by
  cases a <;> cases b <;> cases target <;> simp_all

private theorem out_bad {β : Type} {N} (X : β → Fin (num N) → Bool) (C : Circuit) (w : ℕ) (h : num N+C.gates.length ≤ w)
    (A : β) : valAt X C w A = false := by
  apply List.getD_eq_default
  change (C.gates.foldl step (List.ofFn (X A))).length ≤ w
  simpa only [fold_len, List.length_ofFn] using h


private theorem gateForce {β : Type} {g : β → Bool} {f : ℕ → β → Bool} {rs : List ℕ}
    {t u : Bool} (hv : ∀ Y, g Y = t ↔ ∃ i ∈ rs, f i Y = u)
    (A D : β) (hd : g A ≠ g D) : Forces g f rs A ∨ Forces g f rs D := by
  have force (Y : β) (hh : g Y = t) : Forces g f rs Y := by
    obtain ⟨i,hi,h⟩ := (hv Y).mp hh
    exact ⟨i,hi,fun Z hz => ((hv Z).mpr ⟨i,hi,hz.trans h⟩).trans hh.symm⟩
  by_cases h : g A = t
  · exact Or.inl (force A h)
  · apply Or.inr (force D ?_)
    cases ha : g A <;> cases hb : g D <;> cases t <;> simp_all

private theorem moveWire {α : Type} [DecidableEq α] {N : ℕ} {C : Circuit}
    {X : Finset α → Fin (num N) → Bool} (e : early (num N) C) (pl : plainC (num N) C)
    {q : Perm (Fin N)} {p : Perm α} {s : ℕ → ℕ} (au : auto C q s)
    (eqv : ∀ A i j, i ≠ j → edge (X (A.image p)) (q i) (q j) = edge (X A) i j)
    (A : Finset α) (w : ℕ) (hw : w < num N + C.gates.length) :
    valAt X C (s w) (A.image p) = valAt X C w A := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases lo : w < num N
    · obtain ⟨i,j,h,rfl⟩ := idx_total lo
      rw [au.1 i j h, inputVal X C _ (q.injective.ne h.ne), inputVal X C _ h.ne]
      exact eqv A i j h.ne
    have hl := Nat.le_of_not_gt lo
    obtain ⟨hs,hu,ho,hr⟩ := au.2.1 w hl hw
    have mem (c : ℕ) : c ∈ reads (num N) C (s w) ↔ ∃ a ∈ reads (num N) C w, s a = c := by
      simpa only [List.mem_toFinset, Finset.mem_image] using
        (show c ∈ (reads (num N) C (s w)).toFinset ↔ c ∈ (reads (num N) C w).toFinset.image s by rw [hr])
    apply bool_eq (target := dst (opAt (num N) C w))
    nth_rw 1 [← ho]
    rw [gate_val _ e pl hs hu, gate_val _ e pl hl hw, ho]
    constructor
    · rintro ⟨_,hc,hv⟩
      obtain ⟨a,ha,rfl⟩ := (mem _).mp hc
      have lt := e w hl hw a ha
      exact ⟨a,ha,(ih a lt (lt_trans lt hw)) ▸ hv⟩
    · rintro ⟨a,ha,hv⟩
      have lt := e w hl hw a ha
      exact ⟨s a,(mem _).mpr ⟨a,ha,rfl⟩,by rw [ih a lt (lt_trans lt hw), hv]⟩
private theorem traceWires {b s N : ℕ} {C : Circuit} {X : Finset α → Fin (num N) → Bool}
    (hb : 2 ≤ b) (hlog : 2 * Nat.log 2 s ≤ b) (hsize : C.size ≤ s)
    (e : early (num N) C) (pl : plainC (num N) C)
    (input : ∀ w < num N, ∃ T : Finset α, T.card ≤ b ∧ Trace b T (valAt X C w))
    (move : ∀ p : Perm α, ∀ w, num N ≤ w → w < num N + C.gates.length →
      ∃ j : Fin C.gates.length, translate p (valAt X C w) = valAt X C (num N + j))
    (w : ℕ) (hw : w < num N + C.gates.length) :
    ∃ S : Finset α, S.card ≤ b ∧ Trace b S (valAt X C w) := by
  classical
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases lo : w < num N
    · exact input w lo
    have hl := Nat.le_of_not_gt lo
    let F (j : Fin C.gates.length) := valAt X C (num N + j)
    let pool := Finset.univ.image F
    have hp (p : Perm α) : translate p (valAt X C w) ∈ pool := by
      obtain ⟨j,h⟩ := move p w hl hw
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,h.symm⟩
    have hc : pool.card ≤ s := (Finset.card_image_le).trans (by simpa [Circuit.size] using hsize)
    obtain ⟨S,hs,hinv⟩ := supportOfPool s _ pool hp hc
    refine ⟨S,hs.trans hlog,?_⟩
    intro A D ha hd agree
    by_contra h
    have fromForce {A D : Finset α} (ha : Mid b A) (hd : Mid b D)
        (agree : ∀ x ∈ S, x ∈ A ↔ x ∈ D)
        (force : Forces (valAt X C w) (valAt X C) (reads (num N) C w) A) :
        valAt X C w A = valAt X C w D := by
      obtain ⟨i,hi,hf⟩ := force
      have lt := e w hl hw i hi
      obtain ⟨T,ht,hT⟩ := ih i lt (lt_trans lt hw)
      exact transfer hb (hs.trans hlog) ht hinv hT ha hd agree hf
    rcases gateForce (fun Y => gate_val (X := X) Y e pl hl hw) A D h with hA|hD
    · exact h (fromForce ha hd agree hA)
    · exact h (fromForce hd ha (fun x hx => (agree x hx).symm) hD).symm

private def up {N : ℕ} {B : Finset (Fin N)} (A : Finset ↥B) : Finset (Fin N) :=
  A.map (Function.Embedding.subtype (· ∈ B))

private theorem up_sub {N : ℕ} {B : Finset (Fin N)} (A : Finset ↥B) : up A ⊆ B := by
  intro i hi
  obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hi
  exact x.property

private theorem up_move {N : ℕ} {B : Finset (Fin N)} (A : Finset ↥B) (p : Perm ↥B) :
    up (A.image p) = (up A).image (ofSubtype p) := by
  simp only [up, Finset.map_eq_image, Finset.image_image]
  congr 1
  funext x
  exact (ofSubtype_apply_coe p x).symm

private theorem up_down {N : ℕ} {B A : Finset (Fin N)} (h : A ⊆ B) :
    up (A.subtype (· ∈ B)) = A := by
  rw [up, Finset.subtype_map]
  exact Finset.filter_eq_self.mpr h

private theorem inputTrace {N b : ℕ} {B : Finset (Fin N)} {C : Circuit}
    {X : Finset (Fin N) → Fin (num N) → Bool} (hb : 2 ≤ b)
    (locality : ∀ A ⊆ B, ∀ D ⊆ B, ∀ i j, i ≠ j → A ∩ {i,j} = D ∩ {i,j} →
      edge (X A) i j = edge (X D) i j)
    (w : ℕ) (hw : w < num N) :
    ∃ S : Finset ↥B, S.card ≤ b ∧ Trace b S (valAt (X ∘ up) C w) := by
  classical
  obtain ⟨i,j,hij,rfl⟩ := idx_total hw
  let T : Finset (Fin N) := {i,j}
  refine ⟨T.subtype (· ∈ B),?_,?_⟩
  · rw [Finset.card_subtype]
    have h := Finset.card_filter_le T (fun x => x ∈ B)
    have h' := Finset.card_insert_le i {j}
    simp only [Finset.card_singleton] at h'
    exact h.trans (h'.trans hb)
  · intro A D _ _ agree
    rw [inputVal _ _ _ hij.ne, inputVal _ _ _ hij.ne]
    apply locality _ (up_sub A) _ (up_sub D) i j hij.ne
    ext z
    change z ∈ up A ∩ T ↔ z ∈ up D ∩ T
    by_cases ht : z ∈ T
    · simp only [Finset.mem_inter, ht, and_true]
      by_cases hz : z ∈ B
      · let x : ↥B := ⟨z,hz⟩
        have hm (Y : Finset ↥B) : z ∈ up Y ↔ x ∈ Y :=
          Finset.mem_map' (Function.Embedding.subtype (· ∈ B)) (s := Y) (a := x)
        exact (hm A).trans ((agree x (Finset.mem_subtype.mpr ht)).trans (hm D).symm)
      · exact iff_of_false (fun h => hz (up_sub A h)) (fun h => hz (up_sub D h))
    · simp [ht]
private theorem finish {N s : ℕ} {C : Circuit} {B : Finset (Fin N)}
    {X : Finset (Fin N) → Fin (num N) → Bool} (e : early (num N) C) (pl : plainC (num N) C)
    (sy : ∀ p : Perm (Fin N), (∀ v ∉ B, p v = v) → ∃ σ, auto C p σ)
    (hsize : C.size ≤ s)
    (eqv : ∀ p : Perm (Fin N), (∀ v ∉ B, p v = v) → ∀ A ⊆ B, ∀ i j, i ≠ j →
      edge (X (A.image p)) (p i) (p j) = edge (X A) i j)
    (loc : ∀ A ⊆ B, ∀ D ⊆ B, ∀ i j, i ≠ j → A ∩ {i,j} = D ∩ {i,j} →
      edge (X A) i j = edge (X D) i j)
    {A D : Finset (Fin N)} (haB : A ⊆ B) (hdB : D ⊆ B)
    (ha : 2 * max 2 (2 * Nat.log 2 s) ≤ A.card)
    (ha' : A.card + 2 * max 2 (2 * Nat.log 2 s) ≤ B.card)
    (hd : 2 * max 2 (2 * Nat.log 2 s) ≤ D.card)
    (hd' : D.card + 2 * max 2 (2 * Nat.log 2 s) ≤ B.card) :
    C.eval (List.ofFn (X A)) = C.eval (List.ofFn (X D)) := by
  classical
  let b := max 2 (2 * Nat.log 2 s)
  have hb : 2 ≤ b := le_max_left _ _
  let V := X ∘ (up (B := B))
  let a := A.subtype (· ∈ B)
  let d := D.subtype (· ∈ B)
  have ua : up a = A := up_down haB
  have ud : up d = D := up_down hdB
  have cardUp (Y : Finset ↥B) : (up Y).card = Y.card := Finset.card_map _
  have am : Mid b a := by simpa [Mid, ← cardUp a, ua, b] using And.intro ha ha'
  have dm : Mid b d := by simpa [Mid, ← cardUp d, ud, b] using And.intro hd hd'
  change valAt X C C.output A = valAt X C C.output D
  rw [← ua, ← ud]
  change valAt V C C.output a = valAt V C C.output d
  by_cases hw : C.output < num N + C.gates.length
  · have moves (p : Perm ↥B) : ∃ σ, auto C (ofSubtype p) σ ∧
        ∀ Y w, w < num N + C.gates.length → valAt V C (σ w) (Y.image p) = valAt V C w Y := by
      have hfix (v : Fin N) (hv : v ∉ B) : ofSubtype p v = v := ofSubtype_apply_of_not_mem p hv
      obtain ⟨σ,hσ⟩ := sy (ofSubtype p) hfix
      refine ⟨σ,hσ,moveWire e pl hσ ?_⟩
      intro Y i j hij
      change edge (X (up (Y.image p))) _ _ = edge (X (up Y)) _ _
      rw [up_move]
      exact eqv _ hfix _ (up_sub Y) i j hij
    have moveGate (p : Perm ↥B) (w : ℕ) (hl : num N ≤ w) (hu : w < num N + C.gates.length) :
        ∃ j : Fin C.gates.length, translate p (valAt V C w) = valAt V C (num N + j) := by
      obtain ⟨σ,hσ,hv⟩ := moves p
      obtain ⟨h₁,h₂,_⟩ := hσ.2.1 w hl hu
      let j : Fin C.gates.length := ⟨σ w - num N, by omega⟩
      refine ⟨j,?_⟩
      have hj : num N + j.val = σ w := by dsimp [j]; omega
      rw [hj]
      funext Y
      have hm := hv (Y.image (p⁻¹ : Perm ↥B)) w hu
      have same : (Y.image (p⁻¹ : Perm ↥B)).image p = Y := by
        rw [Finset.image_image, ← coe_mul, mul_inv_cancel, coe_one, Finset.image_id]
      rw [same] at hm
      exact hm.symm
    obtain ⟨T,ht,hT⟩ := traceWires hb (le_max_right _ _) hsize e pl
      (inputTrace hb loc) moveGate C.output hw
    have inv : Invar ∅ (valAt V C C.output) := by
      intro p _ _ Y
      obtain ⟨σ,hσ,hv⟩ := moves p
      simpa only [hσ.2.2] using hv Y C.output hw
    exact transfer hb (by simp) ht inv hT am dm (by simp) (fun _ h => h)
  · rw [out_bad V C _ (by omega), out_bad V C _ (by omega)]
end PEqualNP.Outside.L_meta_171411

theorem PEqualNP.Outside.L_meta_171411 : ∀ (N : ℕ),
  let n := N * (N - 1) / 2
  let op := fun (D : PEqualNP.CircuitLowerBounds.Circuit) (w : ℕ) => (D.gates.map PEqualNP.CircuitLowerBounds.Gate.op).getD (w - n) PEqualNP.CircuitLowerBounds.GateOp.and
  let rd := fun (D : PEqualNP.CircuitLowerBounds.Circuit) (w : ℕ) => (D.gates.map PEqualNP.CircuitLowerBounds.Gate.inputs).getD (w - n) []
  let Earlier := fun (D : PEqualNP.CircuitLowerBounds.Circuit) => ∀ w : ℕ, n ≤ w → w < n + D.gates.length → ∀ r ∈ rd D w, r < w
  let Plain := fun (D : PEqualNP.CircuitLowerBounds.Circuit) => ∀ w : ℕ, n ≤ w → w < n + D.gates.length → op D w ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and, PEqualNP.CircuitLowerBounds.GateOp.or, PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧ (op D w = PEqualNP.CircuitLowerBounds.GateOp.not → (rd D w).length = 1)
  let Sym := fun (D : PEqualNP.CircuitLowerBounds.Circuit) (π : Equiv.Perm (Fin N)) => ∃ σ : ℕ → ℕ,
    (∀ i j : Fin N, i < j → σ (PEqualNP.UniformTemplate.pairIdx (i : ℕ) (j : ℕ)) = PEqualNP.UniformTemplate.pairIdx ((π i : Fin N) : ℕ) ((π j : Fin N) : ℕ)) ∧
    (∀ w : ℕ, n ≤ w → w < n + D.gates.length → n ≤ σ w ∧ σ w < n + D.gates.length ∧ op D (σ w) = op D w ∧
      (rd D (σ w)).toFinset = (rd D w).toFinset.image σ) ∧
    (∀ w w' : ℕ, w < n + D.gates.length → w' < n + D.gates.length → σ w = σ w' → w = w') ∧
    σ D.output = D.output
  let edge := fun (y : Fin n → Bool) (i j : Fin N) => (List.ofFn y).getD (PEqualNP.UniformTemplate.pairIdx (i : ℕ) (j : ℕ)) false
  ∀ (s : ℕ) (B : Finset (Fin N)) (C : PEqualNP.CircuitLowerBounds.Circuit) (X : Finset (Fin N) → Fin n → Bool),
  Earlier C → Plain C →
  (∀ π : Equiv.Perm (Fin N), (∀ v : Fin N, v ∉ B → π v = v) → Sym C π) →
  1 ≤ s → C.size ≤ s →
  (∀ π : Equiv.Perm (Fin N), (∀ v : Fin N, v ∉ B → π v = v) → ∀ A ⊆ B, ∀ i j : Fin N, i ≠ j →
    edge (X (A.image π)) (π i) (π j) = edge (X A) i j) →
  (∀ A ⊆ B, ∀ A' ⊆ B, ∀ i j : Fin N, i ≠ j → A ∩ {i, j} = A' ∩ {i, j} → edge (X A) i j = edge (X A') i j) →
  ∀ A ⊆ B, ∀ A' ⊆ B,
    2 * max 2 (2 * Nat.log 2 s) ≤ A.card → A.card + 2 * max 2 (2 * Nat.log 2 s) ≤ B.card →
    2 * max 2 (2 * Nat.log 2 s) ≤ A'.card → A'.card + 2 * max 2 (2 * Nat.log 2 s) ≤ B.card →
    C.eval (List.ofFn (X A)) = C.eval (List.ofFn (X A')) := by
  intro N
  dsimp only
  intro s B C X he hp hs _ hc hX hl A hA D hD ha ha' hd hd'
  apply L_meta_171411.finish (C := C) (X := X) he hp _ hc hX hl hA hD ha ha' hd hd'
  intro p hfix
  obtain ⟨σ,hpair,hgate,_,hout⟩ := hs p hfix
  exact ⟨σ,hpair,hgate,hout⟩
