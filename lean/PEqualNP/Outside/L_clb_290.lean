import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_290

private def innerSum {D : Type} [Fintype D] (x y : D → ℝ) : ℝ :=
  ∑ z, x z * y z

private theorem orth_bound {A D : Type} [Fintype A] [Fintype D]
    (c : D) (x : A → D → ℝ) (t : ℝ)
    (hc : ∀ i, x i c = 1) (ho : ∀ i j, i ≠ j → innerSum (x i) (x j) = 0)
    (hn : ∀ i, innerSum (x i) (x i) ≤ t) :
    (Fintype.card A : ℝ)^2 ≤ Fintype.card A * t := by
  classical
  have hsum : (∑ z, (∑ i, x i z) * (∑ i, x i z)) = ∑ i, innerSum (x i) (x i) := by
    simp_rw [Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    change (∑ j, innerSum (x i) (x j)) = _
    exact Finset.sum_eq_single i (fun j _ h => ho i j h.symm) (by simp)
  have h := Finset.single_le_sum (f := fun z => (∑ i, x i z) * (∑ i, x i z))
    (fun z _ => mul_self_nonneg _) (Finset.mem_univ c)
  rw [hsum] at h
  calc
    _ = (∑ i, x i c) * (∑ i, x i c) := by simp [hc, pow_two]
    _ ≤ _ := h
    _ ≤ ∑ _ : A, t := Finset.sum_le_sum (fun i _ => hn i)
    _ = _ := by simp

private def tensor {D : Type} (x y : D → ℝ) (z : D × D) : ℝ :=
  x z.1 * y z.2

private theorem tensor_inner {D : Type} [Fintype D] (a b c d : D → ℝ) :
    innerSum (tensor a b) (tensor c d) = innerSum a c * innerSum b d := by
  simp only [innerSum, Fintype.sum_prod_type, tensor, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private def around (i j : Fin 5) : Prop := i + 1 = j ∨ j + 1 = i

private theorem pentagon : ∀ i j : Fin 5, i ≠ j →
    around i j ∨ around (2*i) (2*j) := by
  unfold around
  decide

private def joined {m : ℕ} (a b : Fin m × Fin 5) : Prop :=
  a.1 ≠ b.1 ∨ around a.2 b.2

private theorem join_bound {m : ℕ} {D : Type} [Fintype D] (c : D)
    (x : (Fin m × Fin 5) → D → ℝ) (t : ℝ)
    (hc : ∀ i, x i c = 1) (ho : ∀ a b, joined a b → innerSum (x a) (x b) = 0)
    (hn : ∀ i, innerSum (x i) (x i) ≤ t) (hm : 0 < m) :
    5 * (m : ℝ)^2 ≤ t^2 := by
  let f (p : Fin m × Fin m × Fin 5) := (p.1, p.2.2)
  let g (p : Fin m × Fin m × Fin 5) := (p.2.1, 2 * p.2.2)
  have hzero (a : Fin m × Fin 5) : 0 ≤ innerSum (x a) (x a) :=
    Finset.sum_nonneg (fun z _ => mul_self_nonneg _)
  have h := orth_bound (c,c) (fun p => tensor (x (f p)) (x (g p))) (t*t)
    (by simp [tensor, hc]) (by
      rintro ⟨i,j,s⟩ ⟨i',j',s'⟩ h
      rw [tensor_inner]
      apply mul_eq_zero.mpr
      by_cases hi : i = i'
      · subst i'
        by_cases hj : j = j'
        · subst j'
          have hs : s ≠ s' := by rintro rfl; exact h rfl
          rcases pentagon s s' hs with hh | hh
          · exact Or.inl (ho _ _ (Or.inr hh))
          · exact Or.inr (ho _ _ (Or.inr hh))
        · exact Or.inr (ho _ _ (Or.inl hj))
      · exact Or.inl (ho _ _ (Or.inl hi))) (fun p => by
        rw [tensor_inner]
        exact mul_le_mul (hn _) (hn _) (hzero _) (le_trans (hzero (f p)) (hn _)))
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat] at h
  have hp : 0 < (m : ℝ) * ((m : ℝ) * 5) := by positivity
  rw [pow_two] at h
  have h' := le_of_mul_le_mul_left h hp
  nlinarith

private theorem join_clique {m : ℕ} (s : Finset (Fin m × Fin 5))
    (hs : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → joined a b) : s.card ≤ 2*m := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  calc
    _ ≤ ∑ _ : Fin m, 2 := by
      apply Finset.sum_le_sum
      intro i _
      let f := s.filter fun a => a.1 = i
      let q := f.image Prod.snd
      have ht : ∀ a ∈ q, ∀ b ∈ q, a ≠ b → around a b := by
        intro a ha b hb hab
        obtain ⟨⟨i₁,a₁⟩,hfa,ea⟩ := Finset.mem_image.mp (show a ∈ f.image Prod.snd from ha)
        obtain ⟨⟨i₂,b₂⟩,hfb,eb⟩ := Finset.mem_image.mp (show b ∈ f.image Prod.snd from hb)
        subst a b
        obtain ⟨h₁,hfi⟩ := Finset.mem_filter.mp hfa
        obtain ⟨h₂,he⟩ := Finset.mem_filter.mp hfb
        exact (hs _ h₁ _ h₂ (fun h => hab (congrArg Prod.snd h))).resolve_left (fun hn => hn (hfi.trans he.symm))
      have hb : ∀ a : Finset (Fin 5), (∀ i ∈ a, ∀ j ∈ a, i ≠ j → around i j) → a.card ≤ 2 := by
        unfold around
        decide
      exact le_trans (Finset.card_le_card_of_injOn Prod.snd
        (fun a ha => Finset.mem_image_of_mem _ ha)
        (fun a ha b hb e => Prod.ext ((Finset.mem_filter.mp ha).2.trans
          (Finset.mem_filter.mp hb).2.symm) e)) (hb q ht)
    _ = 2*m := by simp [Nat.mul_comm]

private def bit (x : List Bool) (i : ℕ) : ℕ := if x.getD i false then 1 else 0

private def tally (x : List Bool) (i : ℕ) := (x.take i).count true

private theorem tally_step (x : List Bool) {i : ℕ} (hi : i < x.length) :
    tally x (i+1) = tally x i + bit x i := by
  simp only [tally, bit, List.take_succ_eq_append_getElem hi, List.count_append,
    List.getD_eq_getElem _ _ hi]
  cases x[i] <;> simp

private def nxt {k : ℕ} (i : Fin k) : Fin k :=
  ⟨(i.val+1)%k, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

private def stepOK {k : ℕ} (x : List Bool) (a b : Fin k × Fin 2) : Prop :=
  nxt a.1 = b.1 →
    (a.2.val + bit x a.1.val + (if a.1.val+1 = k then 1 else 0))%2 = b.2.val

private def pathAdj {k : ℕ} (x : List Bool) (a b : Fin k × Fin 2) : Prop :=
  a.1 ≠ b.1 ∧ stepOK x a b ∧ stepOK x b a

private theorem path_transversal {k : ℕ} (hk : 2 ≤ k) (x : List Bool) (hx : x.length = k) :
    (∃ s : Fin k → Fin 2, ∀ i, stepOK x (i,s i) (nxt i,s (nxt i))) ↔
    x.count true % 2 = 1 := by
  constructor
  · rintro ⟨s,hs⟩
    let z : Fin k := ⟨0,by omega⟩
    have aux (i : ℕ) (hi : i < k) : (s ⟨i,hi⟩).val = ((s z).val + tally x i)%2 := by
      induction i with
      | zero => simp [tally,z, Nat.mod_eq_of_lt (s z).isLt]
      | succ i ih =>
        let j : Fin k := ⟨i,by omega⟩
        have he : nxt j = ⟨i+1, hi⟩ := Fin.ext (Nat.mod_eq_of_lt hi)
        have hh := hs j rfl
        change ((s j).val + bit x i + (if i+1 = k then 1 else 0))%2 = (s (nxt j)).val at hh
        simp only [he, show i+1 ≠ k by omega, ↓reduceIte] at hh
        rw [tally_step x (by omega)]
        have hprev := ih j.isLt
        change (s j).val = _ at hprev
        omega
    let j : Fin k := ⟨k-1,by omega⟩
    have hj : j.val+1 = k := by dsimp [j]; omega
    have he : nxt j = z := Fin.ext (by simp [nxt,hj,z])
    have hh := hs j rfl
    change ((s j).val + bit x j.val + (if j.val+1=k then 1 else 0))%2 = (s (nxt j)).val at hh
    simp only [he,hj,↓reduceIte] at hh
    have hprev := aux j.val j.isLt
    change (s j).val = _ at hprev
    have ht := tally_step x (i := j.val) (by omega)
    rw [hj] at ht
    have hend : tally x k = x.count true := by simp [tally,← hx]
    omega
  · intro h
    let s (i : Fin k) : Fin 2 := ⟨tally x i.val % 2, Nat.mod_lt _ (by decide)⟩
    refine ⟨s, fun i _ => ?_⟩
    change (tally x i.val % 2 + bit x i.val + (if i.val+1 = k then 1 else 0))%2 =
      tally x ((i.val+1)%k) % 2
    have ht := tally_step x (i := i.val) (by omega)
    by_cases he : i.val+1=k
    · simp only [he, Nat.mod_self, ↓reduceIte]
      rw [he, show tally x k = x.count true by simp [tally,← hx]] at ht
      have hz : tally x 0 = 0 := by simp [tally]
      rw [hz]
      omega
    · have hl : i.val+1 < k := by omega
      simp only [Nat.mod_eq_of_lt hl,he,↓reduceIte]
      omega

private theorem nxt_ne {k : ℕ} (hk : 2 ≤ k) (i : Fin k) : nxt i ≠ i := by
  intro h
  have h' := congrArg Fin.val h
  change (i.val+1)%k = i.val at h'
  by_cases he : i.val+1=k
  · rw [he,Nat.mod_self] at h'
    omega
  · rw [Nat.mod_eq_of_lt (by omega)] at h'
    omega

private theorem path_clique {k : ℕ} (hk : 2 ≤ k) (x : List Bool) (hx : x.length = k) :
    (∃ S : Finset (Fin k × Fin 2), S.card = k ∧
     ∀ a ∈ S, ∀ b ∈ S, a ≠ b → pathAdj x a b) ↔ x.count true % 2 = 1 := by
  classical
  rw [← path_transversal hk x hx]
  constructor
  · rintro ⟨S,hcard,hS⟩
    have hin : Set.InjOn Prod.fst (S : Set (Fin k × Fin 2)) := by
      intro a ha b hb he
      by_contra hn
      exact (hS a ha b hb hn).1 he
    have hall := Finset.eq_univ_of_card (S.image Prod.fst) (by
      rw [Finset.card_image_iff.mpr hin,hcard,Fintype.card_fin])
    have hex (i : Fin k) : ∃ b : Fin 2, (i,b) ∈ S := by
      obtain ⟨⟨j,b⟩,hj,e⟩ := Finset.mem_image.mp (show i ∈ S.image Prod.fst by simp [hall])
      exact ⟨b,e ▸ hj⟩
    choose s hs using hex
    exact ⟨s, fun i => (hS _ (hs i) _ (hs (nxt i))
      (fun e => nxt_ne hk i (congrArg Prod.fst e).symm)).2.1⟩
  · rintro ⟨s,hs⟩
    let f (i : Fin k) := (i,s i)
    have hin : Function.Injective f := fun _ _ h => congrArg Prod.fst h
    refine ⟨Finset.univ.image f,by simp [Finset.card_image_of_injective _ hin],?_⟩
    intro a ha b hb hn
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
    refine ⟨fun h => hn (congrArg f h),?_,?_⟩
    · rintro (rfl : nxt i = j)
      exact hs i rfl
    · rintro (rfl : nxt j = i)
      exact hs j rfl

private theorem high_join {V : Type} [DecidableEq V] (u : ℕ)
    (g : Finset (Finset V)) (f : Fin (124*2^u) × Fin 5 → V) (hf : Function.Injective f)
    (hg : ∀ a b, joined a b → ({f a,f b} : Finset V) ∈ g) :
    ¬ ∃ t : ℝ, t < ((2^(u+8) : ℕ) : ℝ) ∧ ∃ d : ℕ, ∃ c : Fin d, ∃ x : V → Fin d → ℝ,
      (∀ i, x i c = 1) ∧
      (∀ i j, i ≠ j → ({i,j} : Finset V) ∈ g → innerSum (x i) (x j) = 0) ∧
      (∀ i, innerSum (x i) (x i) ≤ t) := by
  rintro ⟨t,ht,d,c,x,hc,ho,hn⟩
  have harr : ∀ i : Fin 5, ¬ around i i := by unfold around; decide
  have h := join_bound c (fun a => x (f a)) t (fun _ => hc _) (fun a b hab =>
    ho _ _ (fun e => by
      obtain rfl := hf e
      exact hab.elim (fun h => h rfl) (harr a.2)) (hg a b hab)) (fun _ => hn _) (by positivity)
  have hn0 : 0 ≤ t := le_trans (Finset.sum_nonneg (fun z _ => mul_self_nonneg _))
    (hn (f (⟨0,by positivity⟩,0)))
  push_cast at h ht
  rw [pow_add] at ht
  norm_num at ht h
  nlinarith [mul_self_lt_mul_self hn0 ht, sq_pos_of_pos (show 0 < (2:ℝ)^u by positivity)]

open PEqualNP.CircuitLowerBounds

private def run (gs : List Gate) (w : List Bool) :=
  gs.foldl (fun a g => a ++ [g.op.eval (g.inputs.map fun i => a.getD i false)]) w

private def levels (gs : List Gate) (w : List ℕ) :=
  gs.foldl (fun a g => a ++ [(g.inputs.map fun i => a.getD i 0).foldr max 0 + 1]) w

private def shiftGate (k : ℕ) (g : Gate) : Gate := ⟨g.op,g.inputs.map (k+·)⟩

private theorem shiftRun (a b : List Bool) (gs : List Gate) :
    run (gs.map (shiftGate a.length)) (a++b) = a++run gs b := by
  induction gs generalizing b with
  | nil => rfl
  | cons g gs ih =>
    have he : (g.inputs.map (a.length+·)).map (fun j => (a++b).getD j false) = g.inputs.map (fun j => b.getD j false) := by
      simp [List.map_map,Function.comp_def,List.getD_eq_getElem?_getD,List.getElem?_append]
    change run (gs.map _) ((a++b)++[g.op.eval _]) = _
    simp only [shiftGate] at ⊢
    rw [he,List.append_assoc,ih]
    rfl

private theorem max_shift (l : List ℕ) (a b : ℕ → ℕ) (h : ∀ i, a i ≤ b i + 1) :
    (l.map a).foldr max 0 ≤ (l.map b).foldr max 0 + 1 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, max_le_iff]
    specialize h i
    omega

private theorem shift_levels (gs : List Gate) (k : ℕ) (a b : List ℕ)
    (hl : a.length = k+b.length) (hle : ∀ i, a.getD (k+i) 0 ≤ b.getD i 0 + 1) :
    ∀ i, (levels (gs.map (shiftGate k)) a).getD (k+i) 0 ≤ (levels gs b).getD i 0 + 1 := by
  induction gs generalizing a b with
  | nil => exact hle
  | cons g gs ih =>
    let da := (g.inputs.map fun i => a.getD (k+i) 0).foldr max 0 + 1
    let db := (g.inputs.map fun i => b.getD i 0).foldr max 0 + 1
    have hd : da ≤ db+1 := Nat.add_le_add_right (max_shift _ _ _ hle) 1
    simp only [List.map_cons, levels, List.foldl_cons,shiftGate,List.map_map,Function.comp_def]
    apply ih (a++[da]) (b++[db]) (by simp [hl,Nat.add_assoc])
    intro i
    by_cases hi : i < b.length
    · rw [List.getD_append _ _ _ _ hi, List.getD_append _ _ _ _ (by omega)]
      exact hle _
    · rw [List.getD_append_right _ _ _ _ (by omega : a.length ≤ k+i),
          List.getD_append_right _ _ _ _ (by omega : b.length ≤ i)]
      rw [hl,Nat.add_sub_add_left]
      cases i-b.length with
      | zero => exact hd
      | succ n => simp [List.getD_eq_getElem?_getD]

private def gateBit (x : List Bool) (g : Gate) :=
  g.op.eval (g.inputs.map fun i => x.getD i false)

private theorem run_front (gs : List Gate) (x w : List Bool)
    (h : ∀ g ∈ gs, ∀ i ∈ g.inputs, i < x.length) :
    run gs (x++w) = x++w++gs.map (gateBit x) := by
  induction gs generalizing w with
  | nil => simp [run]
  | cons g gs ih =>
    have he : g.inputs.map (fun i => (x++w).getD i false) = g.inputs.map (fun i => x.getD i false) :=
      List.map_congr_left (fun i hi => List.getD_append _ _ _ _ (h _ (by simp) i hi))
    change run gs ((x++w)++[g.op.eval _]) = _
    rw [he,List.append_assoc,ih _ (fun g hg => h g (by simp [hg]))]
    simp [gateBit,List.append_assoc]

private theorem levels_front (gs : List Gate) (k : ℕ) (w : List ℕ)
    (h : ∀ g ∈ gs, ∀ i ∈ g.inputs, i < k) :
    levels gs (List.replicate k 0 ++ w) =
      List.replicate k 0 ++ w ++ List.replicate gs.length 1 := by
  induction gs generalizing w with
  | nil => simp [levels]
  | cons g gs ih =>
    let a := List.replicate k 0
    have zero (i : ℕ) (hi : i ∈ g.inputs) : (a++w).getD i 0 = 0 := by
      have hh := h g (by simp) i hi
      rw [List.getD_append _ _ _ _ (by simpa [a] using hh), List.getD_replicate _ hh]
    have he : (g.inputs.map fun i => (a++w).getD i 0).foldr max 0 = 0 := by
      rw [List.map_congr_left zero]
      induction g.inputs with
      | nil => rfl
      | cons i l ih => simpa using ih
    change levels gs ((a++w)++[_+1]) = _
    rw [he,List.append_assoc]
    change levels gs (List.replicate k 0 ++ _) = _
    rw [ih _ (fun g hg => h g (by simp [hg]))]
    simp [List.replicate_succ,List.append_assoc]

private theorem compose {k : ℕ} (C : Circuit) (gs : List Gate)
    (hw : ∀ g ∈ gs, ∀ i ∈ g.inputs, i < k)
    (hop : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) :
    ∃ P : Circuit, (∀ g ∈ P.gates, g.op = GateOp.and ∨ g.op = GateOp.or ∨
      g.op = GateOp.not ∨ ∃ h ∈ C.gates, h.op = g.op) ∧ P.size = gs.length+C.size ∧
      P.depth k ≤ C.depth gs.length + 1 ∧
      ∀ x : List Bool, x.length = k → P.eval x = C.eval (gs.map (gateBit x)) := by
  let P : Circuit := ⟨gs ++ C.gates.map (shiftGate k), k+C.output⟩
  refine ⟨P,?_,by simp [P,Circuit.size],?_,?_⟩
  · intro g hg
    rcases List.mem_append.mp hg with hh | hh
    · rcases hop g hh with h | h | h <;> simp [h]
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hh
      exact Or.inr (Or.inr (Or.inr ⟨b,hb,rfl⟩))
  · have hf := levels_front gs k [] hw
    simp only [List.append_nil] at hf
    change (levels (gs++_) _).getD _ _ ≤ (levels C.gates _).getD _ _ + 1
    simp only [levels,List.foldl_append] at hf ⊢
    rw [hf]
    apply shift_levels
    · simp
    · intro i
      rw [List.getD_append_right _ _ _ _ (by simp)]
      simp only [List.length_replicate,Nat.add_sub_cancel_left]
      by_cases hi : i < gs.length
      · rw [List.getD_replicate _ hi,List.getD_replicate _ hi]
      · simp [List.getD_eq_getElem?_getD,hi]
  · intro x hx
    subst k
    have hf := run_front gs x [] hw
    simp only [List.append_nil] at hf
    change (run (gs++_) x).getD _ _ = (run C.gates _).getD _ _
    simp only [run,List.foldl_append] at hf ⊢
    rw [hf]
    change (run (C.gates.map (shiftGate x.length)) (x++_)).getD (x.length+C.output) _ =
      (run C.gates _).getD C.output false
    rw [shiftRun,List.getD_append_right _ _ _ _ (by omega),Nat.add_sub_cancel_left]

private theorem one_bit (k : ℕ) (i : Fin k) (h : Bool → Bool) :
    ∃ g : Gate, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧
      (∀ j ∈ g.inputs, j < k) ∧ ∀ x, gateBit x g = h (x.getD i.val false) := by
  cases hf : h false <;> cases ht : h true
  · refine ⟨⟨.or,[]⟩,Or.inr (Or.inl rfl),by simp,fun x => ?_⟩
    cases x.getD i.val false <;> simp [gateBit,GateOp.eval,hf,ht]
  · refine ⟨⟨.or,[i.val]⟩,Or.inr (Or.inl rfl),by simp,fun x => ?_⟩
    cases e : x.getD i.val false <;> simp [gateBit,GateOp.eval,hf,ht] <;> exact e
  · refine ⟨⟨.not,[i.val]⟩,Or.inr (Or.inr rfl),by simp,fun x => ?_⟩
    cases e : x.getD i.val false <;> simp [gateBit,GateOp.eval,hf,ht] <;> exact e
  · refine ⟨⟨.and,[]⟩,Or.inl rfl,by simp,fun x => ?_⟩
    cases x.getD i.val false <;> simp [gateBit,GateOp.eval,hf,ht]

private theorem no_two_cycle {k : ℕ} (hk : 3 ≤ k) (i : Fin k) :
    nxt (nxt i) ≠ i := by
  intro h
  have e := congrArg Fin.val h
  change (((i.val+1)%k+1)%k) = i.val at e
  by_cases h1 : i.val+1 = k
  · simp only [h1,Nat.mod_self,Nat.zero_add,Nat.mod_eq_of_lt (by omega : 1<k)] at e
    omega
  · rw [Nat.mod_eq_of_lt (by omega : i.val+1 < k)] at e
    by_cases h2 : i.val+1+1=k
    · rw [h2,Nat.mod_self] at e
      omega
    · rw [Nat.mod_eq_of_lt (by omega)] at e
      omega

private theorem path_literal {k : ℕ} (hk : 3 ≤ k) (a b : Fin k × Fin 2) :
    ∃ i : Fin k, ∃ h : Bool → Bool, ∀ x : List Bool,
      pathAdj x a b ↔ h (x.getD i.val false) = true := by
  classical
  let f (a b : Fin k × Fin 2) (w : Bool) :=
    decide ((a.2.val + (if w then 1 else 0) + (if a.1.val+1=k then 1 else 0))%2 = b.2.val)
  by_cases e : a.1 = b.1
  · exact ⟨a.1,fun _ => false,fun _ => by simp [pathAdj,e]⟩
  by_cases h₁ : nxt a.1 = b.1
  · have h₂ : nxt b.1 ≠ a.1 := by rw [← h₁]; exact no_two_cycle hk _
    exact ⟨a.1,f a b,fun x => by simp [pathAdj,e,stepOK,h₁,h₂,f,bit]⟩
  by_cases h₂ : nxt b.1 = a.1
  · exact ⟨b.1,f b a,fun x => by simp [pathAdj,e,stepOK,h₁,h₂,f,bit]⟩
  exact ⟨a.1,fun _ => true,fun x => by simp [pathAdj,e,stepOK,h₁,h₂]⟩

private theorem reduce_circuit {E : Type} [DecidableEq E] {k : ℕ} (es : List E)
    (graph : List Bool → Finset E)
    (lit : ∀ e, ∃ i : Fin k, ∃ f : Bool → Bool, ∀ x : List Bool,
      x.length = k → (e ∈ graph x ↔ f (x.getD i.val false) = true))
    (C : Circuit) (hc : ∀ x : List Bool, x.length = k →
      (C.eval (es.map (fun e => decide (e ∈ graph x))) = true ↔ x.count true % 2 = 1)) :
    ∃ P : Circuit, (∀ g ∈ P.gates, g.op = GateOp.and ∨ g.op = GateOp.or ∨
      g.op = GateOp.not ∨ ∃ h ∈ C.gates, h.op = g.op) ∧ P.size = es.length + C.size ∧
      P.depth k ≤ C.depth es.length + 1 ∧
      P.Decides ({x : List Bool | x.count true % 2 = 1} : Language Bool) k := by
  choose i f hl using lit
  choose g hg hw he using fun e => one_bit k (i e) (f e)
  obtain ⟨P,hop,hs,hd,hP⟩ := compose C (es.map g)
    (fun b hb => by obtain ⟨e,_,rfl⟩ := List.mem_map.mp hb; exact hw e)
    (fun b hb => by obtain ⟨e,_,rfl⟩ := List.mem_map.mp hb; exact hg e)
  refine ⟨P,hop,by simpa using hs,by simpa using hd,fun x hx => ?_⟩
  rw [hP x hx,List.map_map]
  have hmap : es.map (gateBit x ∘ g) = es.map (fun e => decide (e ∈ graph x)) := by
    apply List.map_congr_left
    intro e _
    simp only [Function.comp_apply,he,hl e x hx, Bool.decide_eq_true]
  rw [hmap]
  exact hc x hx

private abbrev Block (r : ℕ) := Fin r × Fin 5
private abbrev Ed (T : Type) := Finset (Finset T)
private abbrev allE (T : Type) [Fintype T] := (Finset.univ : Finset T).powersetCard 2
private abbrev Valid {T : Type} (g : Ed T) := ∀ e ∈ g, e.card = 2
private def Clq {T : Type} [DecidableEq T] (k : ℕ) (g : Ed T) :=
  ∃ s : Finset T, s.card = k ∧ ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ({a,b} : Finset T) ∈ g

private theorem clqIff {T : Type} [Fintype T] [DecidableEq T] (k : ℕ) (g : Ed T) :
    (∃ s ∈ (Finset.univ : Finset T).powersetCard k, s.powersetCard 2 ⊆ g) ↔ Clq k g := by
  simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and]
  constructor
  · rintro ⟨s,hs,h⟩
    exact ⟨s,hs,fun a ha b hb hn => h (Finset.mem_powersetCard.mpr
      ⟨by intro i hi; simp at hi; rcases hi with rfl | rfl <;> assumption, by simp [hn]⟩)⟩
  · rintro ⟨s,hs,h⟩
    refine ⟨s,hs,fun e he => ?_⟩
    obtain ⟨sub,card⟩ := Finset.mem_powersetCard.mp he
    obtain ⟨a,b,hn,rfl⟩ := Finset.card_eq_two.mp card
    exact h a (sub (by simp)) b (sub (by simp)) hn

private def liftE {A B : Type} (f : A ↪ B) (g : Ed A) : Ed B :=
  g.map (Finset.mapEmbedding f).toEmbedding
private def mix {A B : Type} [DecidableEq A] [DecidableEq B] (g : Ed A) (h : Ed B) : Ed (A ⊕ B) :=
  liftE .inl g ∪ liftE .inr h

private theorem liftMem {A B : Type} (f : A ↪ B) (g : Ed A) (e : Finset B) :
    e ∈ liftE f g ↔ ∃ s ∈ g, s.map f = e := Finset.mem_map
private theorem inMapped {A B : Type} (f : A ↪ B) (g : Ed A) (s : Finset A) :
    s.map f ∈ liftE f g ↔ s ∈ g := by simp [liftMem, Finset.map_injective f |>.eq_iff]
private theorem mixValid {A B : Type} [DecidableEq A] [DecidableEq B] {g : Ed A} {h : Ed B}
    (hg : Valid g) (hh : Valid h) : Valid (mix g h) := by
  intro e he
  rcases Finset.mem_union.mp he with he | he
  · obtain ⟨s,hs,rfl⟩ := (liftMem _ _ _).mp he
    simpa using hg s hs
  · obtain ⟨s,hs,rfl⟩ := (liftMem _ _ _).mp he
    simpa using hh s hs

private theorem mixCard {A B : Type} [DecidableEq A] [DecidableEq B] (g : Ed A) (h : Ed B)
    (hg : Valid g) : (mix g h).card = g.card + h.card := by
  unfold mix
  rw [Finset.card_union_of_disjoint]
  · simp [liftE]
  · apply Finset.disjoint_left.mpr
    intro e hl hr
    obtain ⟨s,hs,rfl⟩ := (liftMem _ _ _).mp hl
    obtain ⟨t,_,he⟩ := (liftMem _ _ _).mp hr
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < s.card by rw [hg s hs]; decide)
    have hm : Sum.inl a ∈ t.map (Function.Embedding.inr : B ↪ A ⊕ B) := by
      rw [he]; exact Finset.mem_map_of_mem _ ha
    simp at hm

private theorem mixLeft {A B : Type} [DecidableEq A] [DecidableEq B] (g : Ed A) (h : Ed B)
    (a b : A) : ({Sum.inl a,Sum.inl b} : Finset (A ⊕ B)) ∈ mix g h ↔ {a,b} ∈ g := by
  classical
  have eqn : ({a,b} : Finset A).map (Function.Embedding.inl : A ↪ A ⊕ B) =
      {Sum.inl a,Sum.inl b} := by simp
  rw [mix, Finset.mem_union, ← eqn, inMapped]
  refine or_iff_left ?_
  rintro he
  obtain ⟨t,_,ht⟩ := (liftMem _ _ _).mp he
  have hm : Sum.inl a ∈ t.map (Function.Embedding.inr : B ↪ A ⊕ B) := by rw [ht,eqn]; simp
  simp at hm

private theorem mixRight {A B : Type} [DecidableEq A] [DecidableEq B] (g : Ed A) (h : Ed B)
    (a b : B) : ({Sum.inr a,Sum.inr b} : Finset (A ⊕ B)) ∈ mix g h ↔ {a,b} ∈ h := by
  classical
  have eqn : ({a,b} : Finset B).map (Function.Embedding.inr : B ↪ A ⊕ B) =
      {Sum.inr a,Sum.inr b} := by simp
  rw [mix, Finset.mem_union, ← eqn, inMapped]
  refine or_iff_right ?_
  rintro he
  obtain ⟨t,_,ht⟩ := (liftMem _ _ _).mp he
  have hm : Sum.inr a ∈ t.map (Function.Embedding.inl : A ↪ A ⊕ B) := by rw [ht,eqn]; simp
  simp at hm

private theorem mixClq {A B : Type} [DecidableEq A] [DecidableEq B] (g : Ed A) (h : Ed B)
    (k : ℕ) : Clq k (mix g h) ↔ Clq k g ∨ Clq k h := by
  constructor
  · rintro ⟨s,hs,hp⟩
    have cross (a : A) (ha : a ∈ s.toLeft) (b : B) (hb : b ∈ s.toRight) : False := by
      have hm := hp _ (Finset.mem_toLeft.mp ha) _ (Finset.mem_toRight.mp hb) (by simp)
      rcases Finset.mem_union.mp hm with hm | hm
      · obtain ⟨t,_,ht⟩ := (liftMem _ _ _).mp hm
        have : Sum.inr b ∈ t.map (Function.Embedding.inl : A ↪ A ⊕ B) := by rw [ht]; simp
        simp at this
      · obtain ⟨t,_,ht⟩ := (liftMem _ _ _).mp hm
        have : Sum.inl a ∈ t.map (Function.Embedding.inr : B ↪ A ⊕ B) := by rw [ht]; simp
        simp at this
    have card := s.card_toLeft_add_card_toRight
    by_cases hl : s.toLeft.Nonempty
    · obtain ⟨a,ha⟩ := hl
      have : s.toRight = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (cross a ha)
      simp [this] at card
      exact Or.inl ⟨_,card.trans hs,fun i hi j hj hn => (mixLeft ..).mp
        (hp _ (Finset.mem_toLeft.mp hi) _ (Finset.mem_toLeft.mp hj) (by simpa))⟩
    · have : s.toLeft = ∅ := Finset.not_nonempty_iff_eq_empty.mp hl
      simp [this] at card
      exact Or.inr ⟨_,card.trans hs,fun i hi j hj hn => (mixRight ..).mp
        (hp _ (Finset.mem_toRight.mp hi) _ (Finset.mem_toRight.mp hj) (by simpa))⟩
  · rintro (⟨s,hs,hp⟩ | ⟨s,hs,hp⟩)
    · refine ⟨s.map .inl,by simpa,?_⟩
      intro x hx y hy hn
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hy
      exact (mixLeft ..).mpr (hp _ hi _ hj (fun e => hn (congrArg _ e)))
    · refine ⟨s.map .inr,by simpa,?_⟩
      intro x hx y hy hn
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hy
      exact (mixRight ..).mpr (hp _ hi _ hj (fun e => hn (congrArg _ e)))
private noncomputable def edges {T : Type} [Fintype T] [DecidableEq T] (R : T → T → Prop) : Ed T := by
  classical exact (allE T).filter fun e => ∀ a ∈ e, ∀ b ∈ e, a ≠ b → R a b
private theorem edgesValid {T : Type} [Fintype T] [DecidableEq T] (R : T → T → Prop) : Valid (edges R) := by
  classical
  intro e he
  exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2
private theorem pairEdges {T : Type} [Fintype T] [DecidableEq T] {R : T → T → Prop}
    (sym : ∀ a b, R a b → R b a) {a b : T} (hn : a ≠ b) :
    ({a,b} : Finset T) ∈ edges R ↔ R a b := by
  classical
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2 _ (by simp) _ (by simp) hn
  · intro h
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp [hn]⟩,?_⟩
    intro i hi j hj hij
    simp at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> first | contradiction | exact h | exact sym _ _ h

private theorem adjSym {r : ℕ} (a b : Block r) : joined a b → joined b a := by
  rintro (h | h)
  · exact Or.inl (Ne.symm h)
  · exact Or.inr (Or.symm h)

private abbrev Pads (m : ℕ) := Fin 4 × Fin m
private def diff {m : ℕ} (a b : Pads m) := a.1 ≠ b.1
private theorem padSmall {m k : ℕ} (hk : 4 < k) {g : Ed (Pads m)}
    (sub : g ⊆ edges diff) : ¬Clq k g := by
  rintro ⟨s,hs,hp⟩
  have h := Finset.card_le_card_of_injOn (s := s) (t := Finset.univ) Prod.fst
    (fun _ _ => Finset.mem_univ _) (by
      intro a ha b hb he
      by_contra hn
      exact ((pairEdges (R := diff) (fun _ _ => Ne.symm) hn).mp (sub (hp _ ha _ hb hn))) he)
  simp [hs] at h
  omega

private def colors : Fin 5 → Fin 4 × Fin 4 := ![(0,1),(0,2),(0,3),(1,2),(1,3)]
private theorem colLt : ∀ i, (colors i).1 < (colors i).2 := by decide
private theorem colInj : ∀ i j, colors i = colors j → i = j := by decide
private theorem padCount (m : ℕ) : 5*m*m ≤ (edges (@diff m)).card := by
  classical
  let fn (p : Fin 5 × Fin m × Fin m) : Finset (Pads m) :=
    {((colors p.1).1,p.2.1),((colors p.1).2,p.2.2)}
  have mem p : fn p ∈ edges diff := by
    have h := (colLt p.1).ne
    exact (pairEdges (R := diff) (fun _ _ => Ne.symm) (fun he => h (congrArg Prod.fst he))).mpr h
  have inj : Function.Injective fn := by
    rintro ⟨i,a,b⟩ ⟨j,c,d⟩ he
    have h1 : ((colors i).1,a) ∈ fn (j,c,d) := by rw [← he]; simp [fn]
    have h2 : ((colors i).2,b) ∈ fn (j,c,d) := by rw [← he]; simp [fn]
    simp [fn] at h1 h2
    have hi := colLt i
    have hj := colLt j
    rcases h1 with ⟨e1,rfl⟩ | ⟨e1,rfl⟩ <;> rcases h2 with ⟨e2,rfl⟩ | ⟨e2,rfl⟩
    all_goals first | exact False.elim (by omega) | exact congrArg (fun q => (q,_,_)) (colInj _ _ (Prod.ext e1 e2))
  have h := Fintype.card_le_of_injective (fun p => (⟨fn p,mem p⟩ : ↥(edges (@diff m))))
    (fun _ _ he => inj (congrArg Subtype.val he))
  simpa [Nat.mul_assoc] using h
private abbrev Lit {A B : Type} (p : Finset A → B → Prop) :=
  ∀ e, (∀ X, p X e) ∨ (∀ X, ¬p X e) ∨ (∃ a, ∀ X, p X e ↔ a ∈ X) ∨
    (∃ a, ∀ X, p X e ↔ a ∉ X)

private abbrev One {A : Type} (p : Finset A → Prop) :=
  (∀ X, p X) ∨ (∀ X, ¬p X) ∨ (∃ a, ∀ X, p X ↔ a ∈ X) ∨ (∃ a, ∀ X, p X ↔ a ∉ X)
private theorem equivOne {A : Type} {p q : Finset A → Prop}
    (he : ∀ X, p X ↔ q X) (h : One q) : One p := by
  have : p = q := funext fun X => propext (he X)
  rwa [this]
private theorem constOne {A : Type} (p : Prop) : One (fun _ : Finset A => p) := by
  by_cases h : p
  · exact Or.inl fun _ => h
  · exact Or.inr (Or.inl fun _ => h)
private theorem mapLit {A B : Type} (f : A ↪ B) : Lit (fun X e => e ∈ X.map f) := by
  classical
  intro e
  by_cases h : ∃ a, f a = e
  · obtain ⟨a,rfl⟩ := h
    exact Or.inr (Or.inr (Or.inl ⟨a,fun _ => by simp⟩))
  · exact Or.inr (Or.inl fun X hx => by obtain ⟨a,_,ea⟩ := Finset.mem_map.mp hx; exact h ⟨a,ea⟩)
private theorem padLit {A B : Type} [DecidableEq B] (f : A ↪ B) (p : Finset B) :
    Lit (fun X e => e ∈ p \ X.map f) := by
  classical
  intro e
  by_cases he : e ∈ p
  · by_cases h : ∃ a, f a = e
    · obtain ⟨a,rfl⟩ := h
      exact Or.inr (Or.inr (Or.inr ⟨a,fun _ => by simp [he]⟩))
    · exact Or.inl fun X => Finset.mem_sdiff.mpr ⟨he,fun hx => by
        obtain ⟨a,_,ea⟩ := Finset.mem_map.mp hx
        exact h ⟨a,ea⟩⟩
  · exact Or.inr (Or.inl fun X hx => he (Finset.mem_sdiff.mp hx).1)
private theorem mixLit {A B I : Type} [DecidableEq A] [DecidableEq B]
    (g : Finset I → Ed A) (h : Finset I → Ed B) (vg : ∀ X, Valid (g X))
    (lg : Lit (fun X e => e ∈ g X)) (lh : Lit (fun X e => e ∈ h X)) :
    Lit (fun X e => e ∈ mix (g X) (h X)) := by
  classical
  intro e
  by_cases hl : ∃ X, e ∈ liftE Function.Embedding.inl (g X)
  · obtain ⟨X,hx⟩ := hl
    obtain ⟨s,hs,rfl⟩ := (liftMem _ _ _).mp hx
    apply equivOne (q := fun Y => s ∈ g Y) _ (lg s)
    intro Y
    dsimp only
    rw [mix,Finset.mem_union,inMapped]
    apply or_iff_left
    intro hm
    obtain ⟨t,_,he⟩ := (liftMem _ _ _).mp hm
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < s.card by rw [vg X s hs]; decide)
    have : Sum.inl a ∈ t.map (Function.Embedding.inr : B ↪ A ⊕ B) := by rw [he]; exact Finset.mem_map_of_mem _ ha
    simp at this
  · by_cases hr : ∃ t : Finset B, t.map Function.Embedding.inr = e
    · obtain ⟨t,rfl⟩ := hr
      apply equivOne (q := fun Y => t ∈ h Y) _ (lh t)
      intro Y
      dsimp only
      rw [mix,Finset.mem_union,inMapped,or_iff_right (fun hm => hl ⟨Y,hm⟩)]
    · exact Or.inr (Or.inl fun X hm => by
        rcases Finset.mem_union.mp hm with hx | hx
        · exact hl ⟨X,hx⟩
        · obtain ⟨t,_,he⟩ := (liftMem _ _ _).mp hx
          exact hr ⟨t,he⟩)

private theorem pathSym {k : ℕ} (x : List Bool) (a b : Fin k × Fin 2) :
    pathAdj x a b → pathAdj x b a := fun h => ⟨h.1.symm,h.2.2,h.2.1⟩

private theorem pathGraph {k : ℕ} (hk : 2 ≤ k) (x : List Bool) (hx : x.length = k) :
    Clq k (edges (@pathAdj k x)) ↔ x.count true % 2 = 1 := by
  rw [← path_clique hk x hx]
  unfold Clq
  constructor
  · rintro ⟨S,hs,h⟩
    exact ⟨S,hs,fun a ha b hb hn => (pairEdges (pathSym x) hn).mp (h a ha b hb hn)⟩
  · rintro ⟨S,hs,h⟩
    exact ⟨S,hs,fun a ha b hb hn => (pairEdges (pathSym x) hn).mpr (h a ha b hb hn)⟩

private theorem combineLit {k : ℕ} (hk : 0 < k) {A E : Type} [DecidableEq A] [DecidableEq E]
    (X : List Bool → Finset A) (F : Finset A → Finset E)
    (hX : ∀ a, ∃ i : Fin k, ∃ f : Bool → Bool, ∀ x : List Bool,
       a ∈ X x ↔ f (x.getD i.val false) = true)
    (hF : Lit (fun Y e => e ∈ F Y)) :
    ∀ e, ∃ i : Fin k, ∃ f : Bool → Bool, ∀ x : List Bool,
       x.length = k → (e ∈ F (X x) ↔ f (x.getD i.val false) = true) := by
  intro e
  rcases hF e with h | h | ⟨a,h⟩ | ⟨a,h⟩
  · exact ⟨⟨0,hk⟩,fun _ => true,fun x _ => by simp [h]⟩
  · exact ⟨⟨0,hk⟩,fun _ => false,fun x _ => by simp [h]⟩
  · obtain ⟨i,f,hf⟩ := hX a
    exact ⟨i,f,fun x _ => (h _).trans (hf x)⟩
  · obtain ⟨i,f,hf⟩ := hX a
    exact ⟨i,fun b => !(f b),fun x _ => by simp [h,hf]⟩


private noncomputable def pathSet (k : ℕ) (x : List Bool) : Finset ↥(allE (Fin k × Fin 2)) := by
  classical exact Finset.univ.filter fun a => a.val ∈ edges (@pathAdj k x)

private theorem pathSetMem {k : ℕ} (a : ↥(allE (Fin k × Fin 2))) (x : List Bool) :
    a ∈ pathSet k x ↔ a.val ∈ edges (@pathAdj k x) := by
  classical simp [pathSet]

private theorem pathSrc (k : ℕ) (x : List Bool) :
    (pathSet k x).map (Function.Embedding.subtype _) = edges (@pathAdj k x) := by
  classical
  apply Finset.ext
  intro e
  constructor
  · intro he
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp he
    exact (pathSetMem a x).mp ha
  · intro he
    let a : ↥(allE (Fin k × Fin 2)) := ⟨e,Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _,edgesValid (@pathAdj k x) e he⟩⟩
    exact Finset.mem_map.mpr ⟨a,(pathSetMem a x).mpr he,rfl⟩

private theorem pathSetLit {k : ℕ} (hk : 3 ≤ k) (a : ↥(allE (Fin k × Fin 2))) :
    ∃ i : Fin k, ∃ f : Bool → Bool, ∀ x : List Bool,
      a ∈ pathSet k x ↔ f (x.getD i.val false) = true := by
  obtain ⟨b,c,hn,he⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp a.property).2
  obtain ⟨i,f,hf⟩ := path_literal hk b c
  exact ⟨i,f,fun x => by rw [pathSetMem,he,pairEdges (pathSym x) hn]; exact hf x⟩

end PEqualNP.Outside.L_clb_290

set_option maxHeartbeats 2500000 in
open PEqualNP.Outside.L_clb_290 in
theorem PEqualNP.Outside.L_clb_290 : ∀ u : ℕ,
let k := 2^(u+8)
let v := 4*k^2
∃ (V : Type) (fv : Fintype V) (eqv : DecidableEq V),
letI : Fintype V := fv
letI : DecidableEq V := eqv
let U := (Finset.univ : Finset V).powersetCard 2
let es := U.toList
let clique := fun g : Finset (Finset V) =>
  ∃ S ∈ (Finset.univ : Finset V).powersetCard k, S.powersetCard 2 ⊆ g
let low := fun g : Finset (Finset V) =>
  ∃ t : ℝ, t < (k : ℝ) ∧ ∃ d : ℕ, ∃ c : Fin d, ∃ x : V → Fin d → ℝ,
    (∀ i, x i c = 1) ∧
    (∀ i j, i ≠ j → ({i,j} : Finset V) ∈ g →
      (Finset.univ.sum fun z => x i z * x j z) = 0) ∧
    (∀ i, (Finset.univ.sum fun z => x i z * x i z) ≤ t)
Fintype.card V = v ∧
∀ C : PEqualNP.CircuitLowerBounds.Circuit,
(∀ g ∈ U.powersetCard (v.choose 2/2), ¬ low g →
   (C.eval (es.map fun e => decide (e∈g)) = true ↔ clique g)) →
∃ P : PEqualNP.CircuitLowerBounds.Circuit,
  (∀ g ∈ P.gates,
    g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨
    g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨
    g.op = PEqualNP.CircuitLowerBounds.GateOp.not ∨
    ∃ h ∈ C.gates, h.op = g.op) ∧
  P.size = v.choose 2 + C.size ∧
  P.depth k ≤ C.depth (v.choose 2) + 1 ∧
  P.Decides ({x : List Bool | x.count true % 2 = 1} : Language Bool) k := by
  classical
  intro u
  dsimp only
  let s := 2^u
  let k := 2^(u+8)
  let r := 124*s
  let m := k^2-283*s
  let v := 4*k^2
  let W := Fin k × Fin 2
  let V := W ⊕ (Block r ⊕ Pads m)
  have hs : 0 < s := by dsimp [s]; positivity
  have ks : k = 256*s := by simp [k,s,pow_add,Nat.mul_comm]
  have big : 256 ≤ k := by omega
  have hk2 : 256*k ≤ k^2 := by nlinarith [Nat.mul_le_mul_right k big]
  have eqm : m+283*s=k^2 := by dsimp [m]; omega
  have gap : 2*r < k := by dsimp [r]; omega
  have hw : Fintype.card W = 2*k := by simp [W,Nat.mul_comm]
  have hv : Fintype.card V = v := by
    simp [V,W,Block,Pads,v,r]
    omega
  refine ⟨V,inferInstance,inferInstance,hv,?_⟩
  let A := allE W
  let U := allE V
  let n := (2*k).choose 2
  let H := edges (@joined r)
  let pool := edges (@diff m)
  let target := v.choose 2 / 2
  have ac : Fintype.card ↥A = n := by simp [A,hw,n]
  have uc : U.toList.length = v.choose 2 := by simp [U,Finset.card_powersetCard,hv]
  have th : target = k^2*(4*k^2-1) := by
    dsimp [target,v]
    rw [Nat.choose_two_right,Nat.div_div_eq_div_mul,Nat.mul_assoc]
    exact Nat.mul_div_cancel_left _ (by decide)
  have tt : target + k^2 = 4*(k^2)^2 := by
    rw [th]
    have h0 : 1 ≤ 4*k^2 := by omega
    have hh := congrArg (k^2 * ·) (Nat.sub_add_cancel h0)
    simp only [Nat.mul_add,Nat.mul_one] at hh
    nlinarith only [hh]
  have hcap : target ≤ pool.card := by
    have h1 : 9*k^2 ≤ 10*m := by omega
    have h2 := Nat.mul_self_le_mul_self h1
    have h3 := padCount m
    change 5*m*m ≤ pool.card at h3
    nlinarith only [h2,h3,tt]
  have used : H.card + n ≤ target := by
    have hsub : H ⊆ allE (Block r) := Finset.filter_subset _ _
    have h := Finset.card_le_card hsub
    rw [Finset.card_powersetCard] at h
    simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin] at h
    have hh := h.trans (Nat.choose_le_pow _ _)
    have hn : n ≤ (2*k)^2 := Nat.choose_le_pow _ _
    have h4 : 30 ≤ k^2 := by omega
    have h5 := Nat.mul_le_mul_right (k^2) h4
    have h6 := Nat.mul_self_le_mul_self (show r ≤ k by omega)
    nlinarith only [hh,hn,tt,h5,h6]
  obtain ⟨p,ps,pc⟩ := Finset.exists_subset_card_eq (show target-H.card ≤ pool.card by omega)
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le (α := ↥A) (β := ↥p)
    (by rw [ac,Fintype.card_coe,pc]; omega)
  let put : ↥A ↪ Finset (Pads m) := emb.trans (Function.Embedding.subtype _)
  let val : ↥A ↪ Finset W := Function.Embedding.subtype _
  let src (X : Finset ↥A) := X.map val
  let pad (X : Finset ↥A) := p \ X.map put
  let F (X : Finset ↥A) := mix (src X) (mix H (pad X))
  have vs X : Valid (src X) := by
    intro e he
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp he
    exact (Finset.mem_powersetCard.mp a.property).2
  have vh : Valid H := edgesValid _
  have sp X : pad X ⊆ pool := (Finset.sdiff_subset).trans ps
  have vp X : Valid (pad X) := fun e he => edgesValid _ e (sp X he)
  have lit : Lit (fun X e => e ∈ F X) := mixLit _ _ vs (mapLit val)
    (mixLit _ _ (fun _ => vh) (fun e => constOne (e ∈ H)) (padLit put p))

  have layer (Y : Finset ↥A) : F Y ∈ U.powersetCard target := by
    apply Finset.mem_powersetCard.mpr
    constructor
    · intro e he
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,(show Valid (F Y) from mixValid (vs Y) (mixValid vh (vp Y))) e he⟩
    · change (mix (src Y) (mix H (pad Y))).card = target
      have sub : Y.map put ⊆ p := by
        intro e he
        obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp he
        exact (emb a).property
      have xc := Finset.card_le_card sub
      simp only [Finset.card_map] at xc
      rw [mixCard _ _ (vs Y),mixCard _ _ vh]
      simp only [src,pad,Finset.card_map,Finset.card_sdiff_of_subset sub,pc]
      omega

  let X := pathSet k
  have hsrc (x : List Bool) : src (X x) = edges (@pathAdj k x) := pathSrc k x
  intro C hC
  have res := reduce_circuit U.toList (fun x => F (X x))
    (combineLit (by omega : 0 < k) X F (pathSetLit (by omega)) lit) C
  rw [uc] at res
  apply res
  intro x hx
  refine (hC (F (X x)) (layer (X x)) ?_).trans ?_
  · let inc (a : Block r) : V := Sum.inr (Sum.inl a)
    apply high_join u _ inc (fun _ _ h => Sum.inl.inj (Sum.inr.inj h))
    intro a b hab
    have hn : a ≠ b := by
      rintro rfl
      have hf : ∀ i : Fin 5, ¬around i i := by unfold around; decide
      exact hab.elim (fun h => h rfl) (hf _)
    exact (mixRight ..).mpr ((mixLeft ..).mpr ((pairEdges adjSym hn).mpr hab))
  · rw [clqIff]
    change Clq k (mix _ (mix H (pad (X x)))) ↔ _
    rw [mixClq,mixClq]
    have hh : ¬Clq k H := by
      rintro ⟨S,hS,h⟩
      have bound := join_clique S (fun a ha b hb hn => (pairEdges adjSym hn).mp (h a ha b hb hn))
      omega
    have hp := padSmall (show 4 < k by omega) (sp (X x))
    rw [or_iff_left (show ¬(Clq k H ∨ Clq k (pad (X x))) from fun h => h.elim hh hp)]
    rw [hsrc]
    exact pathGraph (by omega) x hx
