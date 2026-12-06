import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_787_aux
open PEqualNP.CircuitLowerBounds

def W (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = W C.gates x := rfl

theorem W_concat (gs : List Gate) (g : Gate) (x : List Bool) :
    W (gs ++ [g]) x = W gs x ++ [g.op.eval (g.inputs.map fun i => (W gs x).getD i false)] := by
  simp [W, List.foldl_append]

theorem W_length (gs : List Gate) (x : List Bool) : (W gs x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [W]
  | append_singleton gs g ih => rw [W_concat]; simp [ih]; omega

theorem W_prefix (A B : List Gate) (x : List Bool) : ∃ T, W (A ++ B) x = W A x ++ T := by
  induction B using List.reverseRecOn with
  | nil => exact ⟨[], by simp⟩
  | append_singleton B g ih =>
    obtain ⟨T, hT⟩ := ih
    refine ⟨T ++ [g.op.eval (g.inputs.map fun i => (W (A ++ B) x).getD i false)], ?_⟩
    rw [← List.append_assoc, W_concat, hT, List.append_assoc]

theorem W_getD_prefix (A B : List Gate) (x : List Bool) (i : Nat) (hi : i < x.length + A.length) :
    (W (A ++ B) x).getD i false = (W A x).getD i false := by
  obtain ⟨T, hT⟩ := W_prefix A B x
  have h : i < (W A x).length := by rw [W_length]; exact hi
  rw [hT, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem W_input (A : List Gate) (x : List Bool) (i : Nat) (hi : i < x.length) :
    (W A x).getD i false = x.getD i false := by
  have := W_getD_prefix [] A x i (by simpa using hi)
  simpa [W] using this

theorem W_last (A : List Gate) (g : Gate) (x : List Bool) :
    (W (A ++ [g]) x).getD (x.length + A.length) false =
      g.op.eval (g.inputs.map fun i => (W A x).getD i false) := by
  rw [W_concat, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [W_length]), W_length]
  simp

theorem W_beyond (A : List Gate) (x : List Bool) (i : Nat) (hi : x.length + A.length ≤ i) :
    (W A x).getD i false = false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [W_length]; exact hi)]
  rfl

theorem bool_step (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or)
    (f h : ℕ → Bool) (hm : ∀ i ∈ g.inputs, f i = true → h i = true) :
    g.op.eval (g.inputs.map f) = true → g.op.eval (g.inputs.map h) = true := by
  rcases hg with hg | hg
  · simp [hg, GateOp.eval] at *
    aesop
  · simp [hg, GateOp.eval] at *
    aesop

def val (gs : List Gate) (x : List Bool) (t : ℕ) := (W gs x).getD t false

theorem val_mono (gs : List Gate) (hg : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (x y : List Bool) (hl : x.length = y.length)
    (hm : ∀ i, x.getD i false = true → y.getD i false = true) :
    ∀ t, val gs x t = true → val gs y t = true := by
  induction gs using List.reverseRecOn with
  | nil => exact hm
  | append_singleton gs g ih =>
    have hp := ih (fun a ha => hg a (List.mem_append_left _ ha))
    intro t
    unfold val
    rcases lt_trichotomy t (x.length + gs.length) with h | rfl | h
    · rw [W_getD_prefix _ _ _ _ h, W_getD_prefix _ _ _ _ (by omega)]
      exact hp t
    · rw [W_last, hl, W_last]
      exact bool_step _ (hg _ (by simp)) _ _ (fun i _ => hp i)
    · rw [W_beyond _ x t (by simp; omega)]
      simp

def Pred (n : ℕ) (gs : List Gate) (t : ℕ) : Finset ℕ :=
  match gs[t - n]? with
  | some g => g.inputs.toFinset.filter (· < t)
  | none => ∅

theorem pred_step (n : ℕ) (gs : List Gate)
    (hg : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2)
    (t : ℕ) (ht : n ≤ t) :
    (Pred n gs t).card ≤ 2 ∧ (∀ i ∈ Pred n gs t, i < t) ∧
    ∀ x y : List Bool, x.length = n → y.length = n →
      (∀ i ∈ Pred n gs t, val gs x i = true → val gs y i = true) →
        val gs x t = true → val gs y t = true := by
  by_cases hj : t - n < gs.length
  · let a := gs.take (t-n)
    let g := gs[t-n]
    let b := gs.drop (t-n+1)
    have he : gs = (a ++ [g]) ++ b := by
      simp [a, b, g]
    have ha : a.length = t-n := by simp [a, Nat.min_eq_left (Nat.le_of_lt hj)]
    have hgr := hg g (List.getElem_mem ..)
    have hd : Pred n gs t = g.inputs.toFinset.filter (· < t) := by simp [Pred, hj, g]
    refine ⟨hd ▸ (Finset.card_filter_le ..).trans ((List.toFinset_card_le _).trans hgr.2), ?_, ?_⟩
    · intro i hi; rw [hd] at hi; exact (Finset.mem_filter.mp hi).2
    · intro x y hx hy hm
      have ex (z : List Bool) (hz : z.length = n) : val gs z t =
          g.op.eval (g.inputs.map fun i => (W a z).getD i false) := by
        rw [val, he, W_getD_prefix _ _ _ _ (by simp; omega)]
        convert W_last a g z using 2; omega
      rw [ex x hx, ex y hy]
      apply bool_step _ hgr.1
      intro i hi
      by_cases hi' : i < t
      · have h := hm i (hd ▸ Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hi, hi'⟩)
        unfold val at h
        rw [he, List.append_assoc, W_getD_prefix _ _ _ _ (by omega),
          W_getD_prefix _ _ _ _ (by omega)] at h
        exact h
      · rw [W_beyond _ _ _ (by omega)]
        simp
  · have ht' : n + gs.length ≤ t := by omega
    simp [Pred, List.getElem?_eq_none (Nat.le_of_not_lt hj)]
    intro x y hx hy
    change (W gs x).getD t false = true → _
    rw [W_beyond _ _ _ (by omega)]
    simp

theorem cut {β : Type} (pred : ℕ → Finset ℕ) (D : Finset ℕ)
    (hd : ∀ t ∈ D, (pred t).card ≤ 2 ∧ ∀ i ∈ pred t, i < t)
    (R : β → ℕ → Prop) (hr : ∀ t ∈ D, ∀ z, (∀ i ∈ pred t, R z i) → R z t)
    (O : Finset ℕ) :
    ∃ F : Finset ℕ, Disjoint F D ∧ F.card ≤ O.card + D.card ∧
      (∀ i ∈ F, i ∈ O ∨ ∃ t ∈ D, i < t) ∧ (∀ z, (∀ i ∈ F, R z i) → ∀ i ∈ O, R z i) := by
  classical
  induction D using Finset.induction_on_max generalizing O with
  | empty => exact ⟨O, by simp, by simp, fun i hi => Or.inl hi, fun _ => id⟩
  | insert t D hmax ih =>
    have ht : t ∉ D := fun h => (lt_irrefl t) (hmax t h)
    have hp := hd t (Finset.mem_insert_self ..)
    let U := if t ∈ O then O.erase t ∪ pred t else O
    have hut : t ∉ U := by
      dsimp [U]; split_ifs with h
      · simp only [Finset.mem_union, Finset.notMem_erase _ _, false_or]
        exact fun e => (lt_irrefl _) (hp.2 _ e)
      · assumption
    obtain ⟨F, hf, hc, hb, hs⟩ := ih (fun i hi => hd i (Finset.mem_insert_of_mem hi))
      (fun i hi => hr i (Finset.mem_insert_of_mem hi)) U
    refine ⟨F, Finset.disjoint_left.mpr ?_, ?_, ?_, ?_⟩
    · intro i hi h
      rcases Finset.mem_insert.mp h with rfl | hm
      · rcases hb _ hi with h | ⟨j, hj, h⟩
        · exact hut h
        · exact (lt_asymm h (hmax _ hj))
      · exact Finset.disjoint_left.mp hf hi hm
    · rw [Finset.card_insert_of_notMem ht]
      by_cases h : t ∈ O
      · have h1 := Finset.card_union_le (O.erase t) (pred t)
        have h2 := Finset.card_erase_add_one h
        simp only [U, ite_eq_left h] at hc
        omega
      · simp only [U, ite_eq_right h] at hc; omega
    · intro i hi
      rcases hb _ hi with hu | ⟨j, hj, hij⟩
      · dsimp [U] at hu
        split_ifs at hu with h
        · rcases Finset.mem_union.mp hu with e | e
          · exact Or.inl (Finset.mem_erase.mp e).2
          · exact Or.inr ⟨t, Finset.mem_insert_self .., hp.2 _ e⟩
        · exact Or.inl hu
      · exact Or.inr ⟨j, Finset.mem_insert_of_mem hj, hij⟩
    · intro z h i hi
      have h' := hs z h
      by_cases htO : t ∈ O
      · simp only [U, ite_eq_left htO] at h'
        by_cases hit : i = t
        · subst i; exact hr _ (Finset.mem_insert_self ..) z (fun j hj => h' _ (Finset.mem_union_right _ hj))
        · exact h' _ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hit, hi⟩))
      · exact h' _ (by simpa [U, htO] using hi)

def sig {n : ℕ} (gs : List Gate) (xs : Fin n → List Bool) (t : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun p => val gs (xs p) t = true

def pool {n : ℕ} (gs : List Gate) (xs : Fin n → List Bool) (S : Finset (Fin n)) : Finset ℕ :=
  (Finset.Ico n (n + gs.length)).filter fun t => 2 ≤ (sig gs xs t).card ∧ sig gs xs t ⊆ S

theorem two_charge {n : ℕ} (gs : List Gate)
    (hg : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2)
    (xs : Fin n → List Bool) (xl : ∀ p, (xs p).length = n)
    (S : Finset (Fin n)) (K a b : ℕ)
    (raw : ∀ t < n, sig gs xs t ⊆ S → (sig gs xs t).card ≤ 1)
    (hos : ∀ p ∈ S, val gs (xs p) a = true ∨ val gs (xs p) b = true)
    (quiet : ∀ U : Finset (Fin n), U.card ≤ K → Disjoint U S →
      ∃ y : List Bool, y.length = n ∧ (val gs y a = false ∧ val gs y b = false) ∧
        ∀ u ∈ U, ∀ t, val gs (xs u) t = true → val gs y t = true) :
    min (K+1) S.card ≤ (pool gs xs S).card + 2 := by
  classical
  let D := pool gs xs S
  change min (K+1) S.card ≤ D.card + 2
  by_contra! bad
  have hk : D.card + 2 ≤ K := by omega
  have hd : D.card + 2 < S.card := by omega
  let R := fun (z : Fin n × {l : List Bool // l.length = n}) t =>
    val gs (xs z.1) t = true → val gs z.2.val t = true
  have step (t : ℕ) (ht : t ∈ D) := pred_step n gs hg t (Finset.mem_Ico.mp (Finset.mem_filter.mp ht).1).1
  obtain ⟨F, hf, hc, _, hsim⟩ := cut (Pred n gs) D (fun t ht => ⟨(step t ht).1, (step t ht).2.1⟩)
    R (fun t ht z => (step t ht).2.2 _ _ (xl _) z.2.property) {a,b}
  have hc2 : ({a,b} : Finset ℕ).card ≤ 2 := Finset.card_le_two
  have hf2 : F.card ≤ D.card + 2 := by omega
  have hs (t : ℕ) (ht : t ∈ F) (hsub : sig gs xs t ⊆ S) : (sig gs xs t).card ≤ 1 := by
    by_cases h : t < n
    · exact raw _ h hsub
    by_cases hh : t < n + gs.length
    · by_contra! hbig
      exact Finset.disjoint_left.mp hf ht (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hh⟩, by omega, hsub⟩)
    · have he : sig gs xs t = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p hp
        have hval := (Finset.mem_filter.mp hp).2
        change (W gs (xs p)).getD t false = true at hval
        rw [W_beyond _ _ _ (by rw [xl]; omega)] at hval
        contradiction
      simp [he]
  let A := F.filter fun t => sig gs xs t ⊆ S
  let B := F.filter fun t => ¬ sig gs xs t ⊆ S
  let L := A.biUnion (sig gs xs)
  have hl : L.card ≤ F.card := calc
    L.card ≤ ∑ t ∈ A, (sig gs xs t).card := Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ A, 1 := Finset.sum_le_sum fun t ht => hs t (Finset.mem_filter.mp ht).1 (Finset.mem_filter.mp ht).2
    _ ≤ F.card := by simpa [A] using Finset.card_filter_le F (fun t => sig gs xs t ⊆ S)
  obtain ⟨p, hps, hp⟩ : ∃ p ∈ S, p ∉ L := by
    by_contra! h
    have h' := Finset.card_le_card h
    omega
  have ex (t : {t // t ∈ B}) : ∃ u ∈ sig gs xs t, u ∉ S := by
    have h := (Finset.mem_filter.mp t.property).2
    exact Finset.not_subset.mp h
  choose f hfs hfo using ex
  let U := B.attach.image f
  have hu : U.card ≤ K := calc
    U.card ≤ B.attach.card := Finset.card_image_le
    _ = B.card := Finset.card_attach
    _ ≤ F.card := Finset.card_filter_le .. 
    _ ≤ K := by omega
  have hdis : Disjoint U S := by
    apply Finset.disjoint_left.mpr
    intro u hu
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hu
    exact hfo t
  obtain ⟨y, hy, hyf, hym⟩ := quiet U hu hdis
  have hh := hsim (p, ⟨y, hy⟩) (fun t ht hval => by
    by_cases h : sig gs xs t ⊆ S
    · exact False.elim (hp (Finset.mem_biUnion.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, h⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval⟩⟩))
    · let j : {t // t ∈ B} := ⟨t, Finset.mem_filter.mpr ⟨ht, h⟩⟩
      exact hym (f j) (Finset.mem_image.mpr ⟨j, Finset.mem_attach .., rfl⟩) t (Finset.mem_filter.mp (hfs j)).2)
  rcases hos p hps with ha | hb
  · exact Bool.noConfusion (hyf.1.symm.trans (hh a (by simp) ha))
  · exact Bool.noConfusion (hyf.2.symm.trans (hh b (by simp) hb))

theorem sum_pool {n m : ℕ} (gs : List Gate) (xs : Fin n → List Bool)
    (S : Fin m → Finset (Fin n)) (Q : Finset (Fin m))
    (h : ∀ i ∈ Q, ∀ j ∈ Q, i ≠ j → (S i ∩ S j).card ≤ 1) :
    ∑ i ∈ Q, (pool gs xs (S i)).card ≤ gs.length := by
  classical
  have hd : (↑Q : Set (Fin m)).PairwiseDisjoint (fun i => pool gs xs (S i)) := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro t ht ht'
    obtain ⟨hbig, h1⟩ := (Finset.mem_filter.mp ht).2
    have h2 := (Finset.mem_filter.mp ht').2.2
    have hc := Finset.card_le_card (Finset.subset_inter h1 h2)
    have := h i hi j hj hij
    omega
  rw [← Finset.card_biUnion hd]
  have hh : Q.biUnion (fun i => pool gs xs (S i)) ⊆ Finset.Ico n (n+gs.length) := by
    intro t ht
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp ht
    exact (Finset.mem_filter.mp hi).1
  simpa using Finset.card_le_card hh

def inp {n : ℕ} (Y : Finset (Fin n)) := List.ofFn fun p : Fin n => decide (p ∈ Y)

theorem inp_len {n : ℕ} (Y : Finset (Fin n)) : (inp Y).length = n := by simp [inp]

theorem inp_read {n : ℕ} (Y : Finset (Fin n)) (i : ℕ) :
    (inp Y).getD i false = decide (∃ p ∈ Y, p.val = i) := by
  by_cases hi : i < n
  · let p : Fin n := ⟨i, hi⟩
    have hh : (∃ p ∈ Y, p.val = i) ↔ p ∈ Y := by
      constructor
      · rintro ⟨v, hv, he⟩
        exact (show v = p from Fin.ext he) ▸ hv
      · exact fun h => ⟨p, h, rfl⟩
    simp [inp, List.getD_eq_getElem?_getD, hi, hh, p]
  · have h : ¬ ∃ p ∈ Y, p.val = i := by rintro ⟨p, _, rfl⟩; exact hi p.isLt
    simp [inp, List.getD_eq_getElem?_getD, hi, h]

theorem lift_val {n : ℕ} (gs : List Gate) (hg : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    {U V : Finset (Fin n)} (hu : U ⊆ V) (t : ℕ) :
    val gs (inp U) t = true → val gs (inp V) t = true := by
  apply val_mono gs hg _ _ (by simp [inp_len])
  intro i
  simp only [inp_read, decide_eq_true_eq]
  exact fun ⟨p, hp, he⟩ => ⟨p, hu hp, he⟩

theorem minus_inter {n m : ℕ} (S : Fin m → Finset (Fin n)) (Z : Finset (Fin n))
    (h : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1) (i j : Fin m) (hij : i ≠ j) :
    ((S i \ Z) ∩ (S j \ Z)).card ≤ 1 :=
  (Finset.card_le_card (Finset.inter_subset_inter Finset.sdiff_subset Finset.sdiff_subset)).trans (h i j hij)

theorem read_fin {n : ℕ} (U : Finset (Fin n)) (p : Fin n) :
    (inp U).getD p.val false = decide (p ∈ U) := by
  simp [inp, List.getD_eq_getElem?_getD]

theorem inp_weight {n : ℕ} (U : Finset (Fin n)) : (inp U).count true = U.card := by
  rw [List.count_eq_countP, inp, List.countP_ofFn]
  congr 1
  ext i
  simp

theorem guarded {n m : ℕ} (C : Circuit) (S : Fin m → Finset (Fin n))
    (A B H : Fin m → ℕ) (Z : Finset (Fin n)) (Q : Finset (Fin m)) (k : ℕ)
    (hg : ∀ g ∈ C.gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2)
    (hp : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1)
    (he : ∀ i (x : List Bool), x.length = n →
      (val C.gates x (A i) || (val C.gates x (B i) && !val C.gates x (H i))) =
        decide (∃ p ∈ S i, x.getD p.val false = true))
    (hq : ∀ i ∈ Q, ∀ U : Finset (Fin n), Disjoint U (Z ∪ S i) → U.card ≤ k →
      val C.gates (inp U) (H i) = false) :
    ∑ i ∈ Q, min (k+1) (S i \ Z).card ≤ C.size + 2 * Q.card := by
  classical
  let X := fun p : Fin n => ({p} : Finset (Fin n)) \ Z
  let xs := fun p => inp (X p)
  have hi (i : Fin m) (hi : i ∈ Q) : min (k+1) (S i \ Z).card ≤
      (pool C.gates xs (S i \ Z)).card + 2 := by
    apply two_charge C.gates hg xs (fun _ => inp_len _) _ k (A i) (B i)
    · intro t ht _
      apply Finset.card_le_one.mpr
      have hf (p : Fin n) (hp : p ∈ sig C.gates xs t) : p.val = t := by
        have hh := (Finset.mem_filter.mp hp).2
        change (W C.gates (inp (X p))).getD t false = true at hh
        rw [W_input _ _ _ (by rw [inp_len]; exact ht), inp_read, decide_eq_true_eq] at hh
        obtain ⟨v,hv,e⟩ := hh
        have hvp := Finset.mem_singleton.mp (Finset.mem_sdiff.mp hv).1
        exact hvp ▸ e
      exact fun p hp q hq => Fin.ext ((hf p hp).trans (hf q hq).symm)
    · intro p hp
      have hh := he i (xs p) (inp_len _)
      obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hp
      have ex : ∃ v ∈ S i, (xs p).getD v.val false = true :=
        ⟨p,h1,by change (inp (X p)).getD p.val false = true; rw [read_fin]; simp [X, h2]⟩
      rw [decide_eq_true ex, Bool.or_eq_true, Bool.and_eq_true] at hh
      exact hh.imp_right And.left
    · intro U hu hdis
      let V := U \ Z
      have hv : Disjoint V (Z ∪ S i) := by
        apply Finset.disjoint_left.mpr
        intro u h1 h2
        obtain ⟨h3,h4⟩ := Finset.mem_sdiff.mp h1
        exact Finset.disjoint_left.mp hdis h3 (Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp h2).resolve_left h4,h4⟩)
      have hH := hq i hi V hv ((Finset.card_le_card Finset.sdiff_subset).trans hu)
      have hh := he i (inp V) (inp_len _)
      have hzero : ¬ ∃ v ∈ S i, (inp V).getD v.val false = true := by
        rintro ⟨v,hv',hval⟩
        rw [read_fin, decide_eq_true_eq] at hval
        exact Finset.disjoint_left.mp hv hval (Finset.mem_union_right _ hv')
      rw [decide_eq_false hzero, hH] at hh
      simp only [Bool.not_false, Bool.and_true, Bool.or_eq_false_iff] at hh
      refine ⟨inp V, inp_len _, hh, ?_⟩
      intro u hu t
      apply lift_val C.gates (fun g hg' => (hg g hg').1)
      intro p hp
      obtain ⟨hp1,hp2⟩ := Finset.mem_sdiff.mp hp
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_singleton.mp hp1 ▸ hu, hp2⟩
  have hh := Finset.sum_le_sum hi
  rw [Finset.sum_add_distrib] at hh
  have hb := sum_pool C.gates xs (fun i => S i \ Z) Q (fun i _ j _ h => minus_inter S Z hp i j h)
  simp only [Finset.sum_const, smul_eq_mul] at hh
  unfold Circuit.size
  omega
theorem count_sets {n : ℕ} (a : Fin n) (D : Finset (Fin n)) (ha : a ∉ D) :
    (Finset.univ.filter (fun Z : Finset (Fin n) => a ∈ Z ∧ Disjoint Z D)).card =
    2 ^ (((Finset.univ \ D).erase a).card) := by
  classical
  rw [← Finset.card_powerset]
  refine Finset.card_bij' (fun Z _ => Z.erase a) (fun V _ => insert a V) ?_ ?_ ?_ ?_
  · intro Z hZ
    obtain ⟨_, h⟩ := (Finset.mem_filter.mp hZ).2
    apply Finset.mem_powerset.mpr
    intro p hp
    obtain ⟨hn,hp⟩ := Finset.mem_erase.mp hp
    exact Finset.mem_erase.mpr ⟨hn,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,Finset.disjoint_left.mp h hp⟩⟩
  · intro V hV
    have hh := Finset.mem_powerset.mp hV
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_insert_self ..,Finset.disjoint_left.mpr ?_⟩
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hv
    · exact ha
    · exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp (hh hv)).2).2
  · intro Z hZ
    exact Finset.insert_erase (Finset.mem_filter.mp hZ).2.1
  · intro V hV
    apply Finset.erase_insert
    exact fun h => Finset.notMem_erase _ _ (Finset.mem_powerset.mp hV h)

theorem count_one {n : ℕ} (a : Fin n) :
    (∑ Z : Finset (Fin n), if a ∈ Z then 1 else 0) = 2 ^ (n-1) := by
  rw [Finset.sum_boole]
  simpa using count_sets a ∅ (by simp)

theorem count_two {n : ℕ} (a p : Fin n) (hp : p ≠ a) :
    (∑ Z : Finset (Fin n), if a ∈ Z ∧ p ∉ Z then 1 else 0) = 2 ^ (n-2) := by
  rw [Finset.sum_boole]
  have h := count_sets a {p} (by simpa using hp.symm)
  rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem (by simp [hp.symm])] at h
  simpa [Nat.sub_sub] using h

theorem row_avg {n : ℕ} (a : Fin n) (S : Finset (Fin n)) :
    2 ^ (n-2) * (S.card - min S.card 2) ≤
      ∑ Z : Finset (Fin n), if a ∈ Z then (S \ Z).card else 0 := by
  classical
  have hc : S.card - min S.card 2 ≤ (S.erase a).card := by
    by_cases h : a ∈ S
    · rw [Finset.card_erase_of_mem h]; omega
    · rw [Finset.erase_eq_of_notMem h]; omega
  calc
    _ ≤ 2 ^ (n-2) * (S.erase a).card := Nat.mul_le_mul_left _ hc
    _ = ∑ p ∈ S.erase a, ∑ Z : Finset (Fin n), if a ∈ Z ∧ p ∉ Z then 1 else 0 := by
      symm
      calc
        _ = ∑ _p ∈ S.erase a, 2 ^ (n-2) := Finset.sum_congr rfl (fun p hp => count_two _ _ (Finset.mem_erase.mp hp).1)
        _ = _ := by simp [Nat.mul_comm]
    _ = _ := Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro Z _
      by_cases hz : a ∈ Z
      · simp only [hz, true_and, ite_true, Finset.sum_boole]
        apply Finset.card_le_card
        exact fun p hp => Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).2,(Finset.mem_filter.mp hp).2⟩
      · simp [hz]

theorem average {n m : ℕ} (S : Fin m → Finset (Fin n)) (g : Fin m → Fin n) (c : ℕ)
    (h : ∀ Z : Finset (Fin n), (∑ i with g i ∈ Z, (S i \ Z).card) ≤
      c + 2 * (Finset.univ.filter fun i => g i ∈ Z).card) :
    ∑ i, (S i).card ≤ 4 * (c + m) + ∑ i, min (S i).card 2 := by
  classical
  by_cases hn : n < 2
  · have hh (i : Fin m) : min (S i).card 2 = (S i).card := by
      have := Finset.card_le_univ (S i)
      simp at this
      omega
    simp only [hh]
    omega
  let r := 2 ^ (n-2)
  have hh : 2 ^ n = 4 * r := by
    rw [show n = (n-2)+2 by omega] at ⊢
    simp [r, pow_add, Nat.mul_comm]
  have h1 : 2 ^ (n-1) = 2*r := by
    rw [show n-1 = (n-2)+1 by omega, pow_succ, Nat.mul_comm]
  have hr : 0 < r := by dsimp [r]; positivity
  have H := calc
    r * ∑ i, ((S i).card - min (S i).card 2) ≤
        ∑ i, ∑ Z : Finset (Fin n), if g i ∈ Z then (S i \ Z).card else 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => row_avg (g i) (S i)
    _ = _ := Finset.sum_comm
    _ ≤ ∑ Z : Finset (Fin n), (c + 2 * (Finset.univ.filter fun i => g i ∈ Z).card) := by
      apply Finset.sum_le_sum
      intro Z _
      rw [← Finset.sum_filter]
      exact h Z
    _ = 2 ^ n * c + 2 * (∑ i, ∑ Z : Finset (Fin n), if g i ∈ Z then 1 else 0) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm (f := fun i (Z : Finset (Fin n)) => if g i ∈ Z then 1 else 0)]
      simp [Finset.sum_boole]
    _ = r * (4 * (c+m)) := by
      simp only [count_one, hh, h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      ring
  have hb := Nat.le_of_mul_le_mul_left H hr
  have hs : (∑ i, (S i).card) = (∑ i, ((S i).card - min (S i).card 2)) + ∑ i, min (S i).card 2 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    omega
  omega

end PEqualNP.Outside.L_meta_787_aux

theorem PEqualNP.Outside.L_meta_787 :
∀ (n m : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) (S : Fin m → Finset (Fin n))
    (A B H : Fin m → ℕ) (g : Fin m → Fin n),
  (∀ g ∈ C.gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨
      g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length = 2) →
  (∀ i j : Fin m, i ≠ j → (S i ∩ S j).card ≤ 1) →
  (∀ (i : Fin m) (x : List Bool), x.length = n →
    ((C.wires x).getD (A i) false ||
      ((C.wires x).getD (B i) false && !(C.wires x).getD (H i) false)) =
      decide (∃ j ∈ S i, x.getD j.val false = true)) →
  (∀ (i : Fin m) (x : List Bool), x.length = n →
    (C.wires x).getD (H i) false = x.getD (g i).val false) →
  ∑ i, (S i).card ≤ 4 * (C.size + m) + ∑ i, min (S i).card 2 := by
  intro n m C S A B H g hg hp he hH
  apply L_meta_787_aux.average S g C.size
  intro Z
  let Q := Finset.univ.filter fun i => g i ∈ Z
  have hh := L_meta_787_aux.guarded C S A B H Z Q n (fun g h => ⟨(hg g h).1,(hg g h).2.le⟩) hp he (by
    intro i hi U hU _
    change (C.wires _).getD _ false = false
    rw [hH _ _ (L_meta_787_aux.inp_len _), L_meta_787_aux.read_fin, decide_eq_false_iff_not]
    exact fun h => Finset.disjoint_left.mp hU h (Finset.mem_union_left _ (Finset.mem_filter.mp hi).2))
  have hc (i : Fin m) : (S i \ Z).card ≤ n + 1 := by
    have := Finset.card_le_univ (S i \ Z)
    simp at this
    omega
  simpa only [min_eq_right (hc _)] using hh
