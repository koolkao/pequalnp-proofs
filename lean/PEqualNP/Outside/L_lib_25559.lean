import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25559

open PEqualNP.UniformTemplate

private theorem coloring {n m : ℕ} : threeCol n m = true ↔
    ∃ c : ℕ → Fin 3, ∀ u < n, ∀ v < n, adj m u v = true → c u ≠ c v := by
  simp only [threeCol, List.any_eq_true, List.mem_range, List.all_eq_true,
    Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  constructor
  · rintro ⟨k, _, h⟩
    refine ⟨fun i => ⟨dig 3 k (i+1), Nat.mod_lt _ (by decide)⟩, ?_⟩
    intro u hu v hv he hc
    exact ((h u hu v hv).resolve_left (by simp [he])) (congrArg Fin.val hc)
  · rintro ⟨c, h⟩
    let f : Fin n → Fin 3 := fun i => c i
    let k := finFunctionFinEquiv f
    have hd (u : Fin n) : dig 3 k (u.val+1) = (c u).val :=
      congrArg (fun g : Fin n → Fin 3 => (g u).val) (finFunctionFinEquiv.symm_apply_apply f)
    refine ⟨k, k.isLt, ?_⟩
    intro u hu v hv
    by_cases he : adj m u v = true
    · right
      rw [hd ⟨u,hu⟩, hd ⟨v,hv⟩]
      exact fun e => h u hu v hv he (Fin.ext e)
    · exact Or.inl (Bool.eq_false_iff.mpr he)

private theorem adjComm (m u v : ℕ) : adj m u v = adj m v u := by
  simp [adj, pairIdx, min_comm, max_comm, bne_comm]

private abbrev K := ZMod 3

private def Pat {α : Type} (E : α → α → Prop) (x y z a b d f : α) : Prop :=
  E y a ∧ E z a ∧ E x b ∧ E z b ∧ E x d ∧ E y d ∧ E x f ∧ E y f ∧
  E a b ∧ E a f ∧ E b d

private theorem patSum : ∀ x y z a b d f : K,
    Pat (· ≠ ·) x y z a b d f → x + y + z = 0 := by
  change ∀ x y z a b d f : Fin 3, Pat (· ≠ ·) x y z a b d f → x + y + z = 0
  unfold Pat
  decide

private theorem patExtend : ∀ x y z : K, x + y + z = 0 →
    ∃ a b d f : K, Pat (· ≠ ·) x y z a b d f := by
  change ∀ x y z : Fin 3, x + y + z = 0 → ∃ a b d f, Pat (· ≠ ·) x y z a b d f
  unfold Pat
  decide

private theorem patMap {α β : Type} {E : α → α → Prop} {F : β → β → Prop}
    {x y z a b d f : α} (c : α → β) (h : ∀ u v, E u v → F (c u) (c v))
    (p : Pat E x y z a b d f) : Pat F (c x) (c y) (c z) (c a) (c b) (c d) (c f) := by
  unfold Pat at *
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩ := p
  exact ⟨h _ _ h1,h _ _ h2,h _ _ h3,h _ _ h4,h _ _ h5,h _ _ h6,h _ _ h7,
    h _ _ h8,h _ _ h9,h _ _ h10,h _ _ h11⟩

private abbrev Triple := ℕ × ℕ × ℕ
private abbrev Size (nv : ℕ) (cl : List Triple) := 3 + nv + 4 * cl.length
private def Links (nv j : ℕ) (t : Triple) (u v : ℕ) :=
  (u = t.2.1 ∧ v = 3 + nv + 4*j) ∨ (u = t.2.2 ∧ v = 3 + nv + 4*j) ∨
  (u = t.1 ∧ v = 4 + nv + 4*j) ∨ (u = t.2.2 ∧ v = 4 + nv + 4*j) ∨
  (u = t.1 ∧ v = 5 + nv + 4*j) ∨ (u = t.2.1 ∧ v = 5 + nv + 4*j) ∨
  (u = t.1 ∧ v = 6 + nv + 4*j) ∨ (u = t.2.1 ∧ v = 6 + nv + 4*j) ∨
  (u = 3 + nv + 4*j ∧ v = 4 + nv + 4*j) ∨
  (u = 3 + nv + 4*j ∧ v = 6 + nv + 4*j) ∨ (u = 4 + nv + 4*j ∧ v = 5 + nv + 4*j)
private def Img (nv : ℕ) (cl : List Triple) (u v : ℕ) := (u < v ∧ v < 3) ∨
  ∃ j t, cl[j]? = some t ∧ Links nv j t u v
private abbrev TripOK (nv : ℕ) (cl : List Triple) := ∀ t ∈ cl,
  t.1 < 3+nv ∧ t.2.1 < 3+nv ∧ t.2.2 < 3+nv ∧
  t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2
private abbrev Matches (nv : ℕ) (cl : List Triple) (m : ℕ) :=
  ∀ u v : ℕ, u < Size nv cl → v < Size nv cl →
    (adj m u v = true ↔ Img nv cl u v ∨ Img nv cl v u)

private abbrev Occ (n m : ℕ) (x y z : Fin n) :=
  ∃ a b d f : Fin n, Pat (fun u v : Fin n => adj m u v = true) x y z a b d f

private def Good (n m : ℕ) := ∃ c : Fin n → K,
  (∀ i : Fin n, i.val < 3 → c i = (i.val : K)) ∧
  ∀ x y z, Occ n m x y z → c x + c y + c z = 0

private theorem normalize {n m : ℕ} (hn : 3 ≤ n)
    (ht : ∀ i j : ℕ, i < j → j < 3 → adj m i j = true) (hc : threeCol n m = true) :
    Good n m := by
  classical
  obtain ⟨c,h⟩ := coloring.mp hc
  let g : Fin 3 → Fin 3 := fun i => c i
  have hg : Function.Injective g := by
    intro i j e
    by_contra hij
    rcases lt_or_gt_of_ne hij with hl | hl
    · exact h i (by omega) j (by omega) (ht i j hl j.isLt) e
    · exact h j (by omega) i (by omega) (ht j i hl i.isLt) e.symm
  let p := Equiv.ofBijective g ((Finite.injective_iff_bijective).mp hg)
  let C (i : Fin n) : K := p.symm (c i)
  refine ⟨C, ?_, ?_⟩
  · intro i hi
    change p.symm (g ⟨i.val,hi⟩) = _
    rw [show g ⟨i.val,hi⟩ = p ⟨i.val,hi⟩ from rfl, Equiv.symm_apply_apply]
    exact Fin.ext (Nat.mod_eq_of_lt hi).symm
  · rintro x y z ⟨a,b,d,f,hp⟩
    apply patSum _ _ _ _ _ _ _ (patMap C _ hp)
    exact fun u v he e => h u u.isLt v v.isLt he (p.symm.injective e)

private theorem realize {nv cl m} (ok : TripOK nv cl) (hm : Matches nv cl m)
    (good : Good (Size nv cl) m) : threeCol (Size nv cl) m = true := by
  classical
  obtain ⟨c,hpin,hsum⟩ := good
  let n := Size nv cl
  let C (u : ℕ) : K := if h : u < n then c ⟨u,h⟩ else 0
  have hpat (j : ℕ) (t : Triple) (hj : cl[j]? = some t) : ∃ a b d f : K,
      Pat (· ≠ ·) (C t.1) (C t.2.1) (C t.2.2) a b d f := by
    obtain ⟨hjl,hjt⟩ := List.getElem?_eq_some_iff.mp hj
    have hbounds := ok t (hjt ▸ List.getElem_mem hjl)
    dsimp [n,Size] at *
    let V (u : ℕ) (h : u < Size nv cl) : Fin (Size nv cl) := ⟨u,h⟩
    apply patExtend
    simp only [C, n, dite_eq_left (show t.1 < Size nv cl by dsimp [Size]; omega),
      dite_eq_left (show t.2.1 < Size nv cl by dsimp [Size]; omega),
      dite_eq_left (show t.2.2 < Size nv cl by dsimp [Size]; omega)]
    apply hsum
    refine ⟨V (3+nv+4*j) (by dsimp [Size]; omega), V (4+nv+4*j) (by dsimp [Size]; omega),
      V (5+nv+4*j) (by dsimp [Size]; omega), V (6+nv+4*j) (by dsimp [Size]; omega), ?_⟩
    unfold Pat
    repeat' apply And.intro
    all_goals
      apply (hm _ _ (by dsimp [V,Size]; omega) (by dsimp [V,Size]; omega)).2
      exact Or.inl (Or.inr ⟨j,t,hj,by unfold Links; repeat' (first | exact Or.inl ⟨rfl,rfl⟩ | exact ⟨rfl,rfl⟩ | apply Or.inr)⟩)
  have hw (j : ℕ) : ∃ g : Fin 4 → K, ∀ t, cl[j]? = some t →
      Pat (· ≠ ·) (C t.1) (C t.2.1) (C t.2.2) (g 0) (g 1) (g 2) (g 3) := by
    cases he : cl[j]? with
    | none => simp
    | some t =>
      obtain ⟨a,b,d,f,H⟩ := hpat j t he
      exact ⟨![a,b,d,f],fun t' hh => (Option.some.inj hh) ▸ H⟩
  choose g hg using hw
  let D (u : ℕ) : K := if u < 3+nv then C u else
    g ((u-(3+nv))/4) ⟨(u-(3+nv))%4,Nat.mod_lt _ (by decide)⟩
  have hD (j : ℕ) (k : Fin 4) : D (3+nv+4*j+k.val) = g j k := by
    dsimp [D]
    rw [ite_eq_right (by omega)]
    congr 2 <;> omega
  have htri (i : ℕ) (hi : i < 3) : D i = (i : K) := by
    have hin : i < n := by dsimp [n,Size]; omega
    simp only [D,ite_eq_left (show i < 3+nv by omega),C,dite_eq_left hin]
    exact hpin _ hi
  have proper (u v) (he : Img nv cl u v) : D u ≠ D v := by
    rcases he with ⟨h1,h2⟩ | ⟨j,t,hj,he⟩
    · rw [htri u (by omega), htri v h2]
      intro e
      have he' := congrArg (fun k : Fin 3 => k.val) e
      change u % 3 = v % 3 at he'
      omega
    · have hmem := List.getElem_mem (List.getElem?_eq_some_iff.mp hj).1
      rw [(List.getElem?_eq_some_iff.mp hj).2] at hmem
      obtain ⟨hx,hy,hz,_⟩ := ok _ hmem
      have hp := hg j t hj
      have h0 := hD j 0
      have h1 := hD j 1
      have h2 := hD j 2
      have h3 := hD j 3
      change D (3+nv+4*j) = _ at h0
      change D (3+nv+4*j+1) = _ at h1
      change D (3+nv+4*j+2) = _ at h2
      change D (3+nv+4*j+3) = _ at h3
      rw [show 3+nv+4*j+1 = 4+nv+4*j by omega] at h1
      rw [show 3+nv+4*j+2 = 5+nv+4*j by omega] at h2
      rw [show 3+nv+4*j+3 = 6+nv+4*j by omega] at h3
      have dx : D t.1 = C t.1 := ite_eq_left hx
      have dy : D t.2.1 = C t.2.1 := ite_eq_left hy
      have dz : D t.2.2 = C t.2.2 := ite_eq_left hz
      unfold Pat at hp
      obtain ⟨p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10⟩ := hp
      unfold Links at he
      rcases he with h|h|h|h|h|h|h|h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h <;>
        simp only [h0,h1,h2,h3,dx,dy,dz] <;> assumption
  apply coloring.mpr
  refine ⟨D,fun u hu v hv he => ?_⟩
  exact ((hm u v hu hv).mp he).elim (proper u v) (fun h => (proper v u h).symm)

private abbrev V (n : ℕ) := Fin n
private abbrev R (n : ℕ) := V n × V n × V n
private abbrev Sys (n : ℕ) := (R n → V n → K) × (R n → K)

private def pin {n} (r : R n) := r.1 = r.2.1 ∧ r.1 = r.2.2 ∧ r.1.val < 3
private noncomputable def start (n m : ℕ) : Sys n := by
  classical
  let single (i j : V n) : K := if i = j then 1 else 0
  exact (fun r i => if pin r then single r.1 i else if Occ n m r.1 r.2.1 r.2.2 then
    single r.1 i + single r.2.1 i + single r.2.2 i else 0,
    fun r => if pin r then (r.1.val : K) else 0)

private def Sat {n} (M : Sys n) := ∃ x : V n → K, ∀ r, ∑ i, M.1 r i * x i = M.2 r

private theorem startSat (n m : ℕ) : Sat (start n m) ↔ Good n m := by
  classical
  have hthree : ∀ z : K, z + z + z = 0 := by
    change ∀ z : Fin 3, z + z + z = 0
    decide
  have hs (r : R n) (x : V n → K) :
      (∑ i, (start n m).1 r i * x i = (start n m).2 r) ↔
      (if pin r then x r.1 = (r.1.val : K) else Occ n m r.1 r.2.1 r.2.2 →
        x r.1 + x r.2.1 + x r.2.2 = 0) := by
    by_cases hp : pin r <;> by_cases ho : Occ n m r.1 r.2.1 r.2.2 <;>
      simp [start,hp,ho,add_mul,Finset.sum_add_distrib,ite_mul]
  apply exists_congr
  intro x
  simp only [hs]
  constructor
  · intro h
    constructor
    · intro i hi
      simpa [pin,hi] using h (i,i,i)
    · intro i j k ho
      by_cases hp : pin (i,j,k)
      · change i = j ∧ i = k ∧ _ at hp
        obtain ⟨rfl,rfl,_⟩ := hp
        exact hthree _
      · exact (by simpa [hp] using h (i,j,k) : Occ n m i j k → _) ho
  · rintro ⟨h1,h2⟩ r
    split
    next hp => exact h1 _ hp.2.2
    next => exact h2 _ _ _

private def before {n} (p r : R n) : Prop := p.1 < r.1 ∨
    (p.1 = r.1 ∧ (p.2.1 < r.2.1 ∨ (p.2.1 = r.2.1 ∧ p.2.2 < r.2.2)))

private def First {n} (M : Sys n) (k : V n) (p : R n) :=
  M.1 p k ≠ 0 ∧ ∀ r, before r p → M.1 r k = 0

private def rankRow {n} (p : R n) := (p.1.val * n + p.2.1.val) * n + p.2.2.val

private theorem rankLt {n} {p r : R n} (h : before p r) : rankRow p < rankRow r := by
  have lower (a b i j : ℕ) (ha : a < b) (hi : i < n) : a*n+i < b*n+j := by
    have := Nat.mul_le_mul_right n ha
    rw [Nat.succ_mul] at this
    omega
  rcases h with h | ⟨h,h'|⟨h',h''⟩⟩
  · exact lower _ _ _ _ (lower _ _ _ _ h p.2.1.isLt) p.2.2.isLt
  · apply lower _ _ _ _ _ p.2.2.isLt
    rw [h]
    exact Nat.add_lt_add_left h' _
  · unfold rankRow
    rw [h,h']
    exact Nat.add_lt_add_left h'' _

private theorem firstUnique {n} {M : Sys n} {k : V n} {p r : R n}
    (h : First M k p) (g : First M k r) : p = r := by
  by_contra e
  have hor : before p r ∨ before r p := by
    unfold before
    rcases lt_trichotomy p.1 r.1 with a|a|a
    · tauto
    · rcases lt_trichotomy p.2.1 r.2.1 with b|b|b
      · tauto
      · rcases lt_trichotomy p.2.2 r.2.2 with c|c|c
        · tauto
        · exact False.elim (e (Prod.ext a (Prod.ext b c)))
        · exact Or.inr (Or.inr ⟨a.symm,Or.inr ⟨b.symm,c⟩⟩)
      · exact Or.inr (Or.inr ⟨a.symm,Or.inl b⟩)
    · tauto
  exact hor.elim (fun H => h.1 (g.2 _ H)) (fun H => g.1 (h.2 _ H))

private theorem hasFirst {n} (M : Sys n) (k : V n) (h : ∃ r, M.1 r k ≠ 0) :
    ∃ p, First M k p := by
  classical
  have H : ∃ i, ∃ p, M.1 p k ≠ 0 ∧ rankRow p = i := by
    obtain ⟨r,hr⟩ := h
    exact ⟨_,r,hr,rfl⟩
  obtain ⟨p,hp,hr⟩ := Nat.find_spec H
  refine ⟨p,hp,fun r hlt => ?_⟩
  by_contra hn
  exact Nat.find_min H (hr ▸ rankLt hlt) ⟨r,hn,rfl⟩

private def elimRow {n} (M : Sys n) (k : V n) (p : R n) : Sys n :=
  (fun r i => M.1 r i - M.1 r k / M.1 p k * M.1 p i,
   fun r => M.2 r - M.1 r k / M.1 p k * M.2 p)

private noncomputable def stepM {n} (M : Sys n) (k : V n) : Sys n := by
  classical
  exact if h : ∃ p, First M k p then elimRow M k h.choose else M

private theorem stepYes {n} {M : Sys n} {k : V n} {p : R n} (h : First M k p) :
    stepM M k = elimRow M k p := by
  classical
  simp only [stepM,dite_eq_left (show ∃ p, First M k p from ⟨p,h⟩)]
  rw [firstUnique (Exists.choose_spec _) h]

private theorem rowSum {n} (M : Sys n) (k : V n) (p r : R n) (x : V n → K) :
    ∑ i, (elimRow M k p).1 r i * x i =
    (∑ i, M.1 r i * x i) - M.1 r k / M.1 p k * ∑ i, M.1 p i * x i := by
  simp only [elimRow,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc]

private theorem stepSat {n} (M : Sys n) (k : V n) : Sat (stepM M k) ↔ Sat M := by
  classical
  by_cases hp : ∃ p, First M k p
  · obtain ⟨p,hp⟩ := hp
    rw [stepYes hp]
    constructor
    · rintro ⟨x,h⟩
      let δ := (M.2 p - ∑ i, M.1 p i * x i) / M.1 p k
      refine ⟨fun i => x i + if i = k then δ else 0,fun r => ?_⟩
      simp only [mul_add,Finset.sum_add_distrib,mul_ite,mul_zero,Finset.sum_ite_eq',
        Finset.mem_univ,ite_true]
      have hr := h r
      rw [rowSum] at hr
      change _ = M.2 r - M.1 r k / M.1 p k * M.2 p at hr
      dsimp [δ]
      field_simp [hp.1] at hr ⊢
      linear_combination hr
    · rintro ⟨x,h⟩
      exact ⟨x,fun r => by rw [rowSum,h,h]; rfl⟩
  · simp [stepM,hp]

private noncomputable def stage (n m : ℕ) : ℕ → Sys n
  | 0 => start n m
  | k+1 => if h : k < n then stepM (stage n m k) ⟨k,h⟩ else stage n m k

private theorem stageSat (n m k : ℕ) : Sat (stage n m k) ↔ Good n m := by
  induction k with
  | zero => exact startSat n m
  | succ k ih =>
    simp only [stage]
    split
    · exact stepSat _ _ |>.trans ih
    · exact ih

private theorem cleared {n m k} (r : R n) (i : V n) (hi : i.val < k) :
    (stage n m k).1 r i = 0 := by
  classical
  induction k generalizing r with
  | zero => omega
  | succ k ih =>
    unfold stage
    split
    next hk =>
      let M := stage n m k
      let u : V n := ⟨k,hk⟩
      change (stepM M u).1 r i = 0
      by_cases H : ∃ p, First M u p
      · obtain ⟨p,hp⟩ := H
        rw [stepYes hp]
        change M.1 r i - M.1 r u / M.1 p u * M.1 p i = 0
        by_cases he : i = u
        · subst i
          field_simp [hp.1]; simp
        · have hi' : i.val < k := by have : i.val ≠ k := fun h => he (Fin.ext h); omega
          simp [show M.1 r i = 0 from ih _ hi',show M.1 p i = 0 from ih _ hi']
      · simp only [stepM,dite_eq_right H]
        by_cases he : i = u
        · subst i
          by_contra hh
          exact H (hasFirst M u ⟨r,hh⟩)
        · apply ih
          have : i.val ≠ k := fun h => he (Fin.ext h)
          omega
    next hk => exact ih _ (by omega)

private theorem finalSat {n m k} (hk : n ≤ k) :
    (∀ r, (stage n m k).2 r = 0) ↔ Good n m := by
  rw [← stageSat n m k]
  constructor
  · intro H
    exact ⟨0,fun r => by simp [H]⟩
  · rintro ⟨x,h⟩ r
    have hc (i : V n) := cleared (m:=m) r i (show i.val < k by omega)
    simpa [hc] using (h r).symm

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

private def Valid (j : Nat) (s : List Rule) := ∀ d, wfAux 7 d true j s = true

private theorem valid_cat {j : Nat} {s t : List Rule} (a : Valid j s)
    (b : Valid (j + s.length) t) : Valid j (s ++ t) := by
  induction s generalizing j with
  | nil => simpa using b
  | cons v s ih =>
    intro d
    have h := a d
    simp only [List.cons_append, wfAux, Bool.and_eq_true] at h ⊢
    refine ⟨h.1, ih (fun d => ?_) (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using b) d⟩
    exact (Bool.and_eq_true_iff.mp (a d)).2

private abbrev Pos := Fin 7
private abbrev Env (n : ℕ) := Pos → Fin n
private abbrev Sem := (n m t : ℕ) → Env n → Prop
private abbrev Holds (n m t : ℕ) (P : Sem) (v : ℕ) :=
  ∀ f : Env n, v.testBit (code f) = true ↔ P n m t f
private abbrev Agrees (n m t : ℕ) := List.Forall₂ (Holds n m t)
private abbrev run (n m : ℕ) (prv cur : List ℕ) (rs : List Rule) :=
  rs.foldl (fun c v => c ++ [evalRule n 7 m prv c v]) cur

private def Emit (A B : List Sem) := ∃ rs : List Rule, rs.length = B.length ∧
  Valid A.length rs ∧ ∀ n m t prv cur, Agrees n m t A cur →
    ∃ more, run n m prv cur rs = cur ++ more ∧ Agrees n m t B more
private def Form (I : List Sem) (P : Sem) := ∀ A : List Sem, (∀ q ∈ I, q ∈ A) →
  ∃ B : List Sem, Emit A (B ++ [P])

private theorem catH {n m t A B C D} (h : Agrees n m t A B) (g : Agrees n m t C D) :
    Agrees n m t (A++C) (B++D) := by
  induction h with
  | nil => exact g
  | cons h _ ih => exact .cons h ih

private theorem chain {A B C : List Sem} (h : Emit A B) (g : Emit (A++B) C) :
    Emit A (B++C) := by
  obtain ⟨r,hr,vr,h⟩ := h
  obtain ⟨s,hs,vs,g⟩ := g
  refine ⟨r++s,by simp [hr,hs],valid_cat vr (by simpa [hr] using vs),?_⟩
  intro n m t prv cur hc
  obtain ⟨b,hb,ab⟩ := h n m t prv cur hc
  obtain ⟨c,hc',ac⟩ := g n m t prv _ (catH hc ab)
  exact ⟨b++c,by simpa only [run,List.foldl_append,hb,List.append_assoc] using
    (show run n m prv (run n m prv cur r) s = (cur ++ b) ++ c by rw [hb,hc']),catH ab ac⟩

private theorem singletonE {A : List Sem} {P : Sem} {v : Rule} (h : Valid A.length [v])
    (g : ∀ n m t prv cur, Agrees n m t A cur → Holds n m t P (evalRule n 7 m prv cur v)) :
    Emit A [P] := ⟨[v],rfl,h,fun n m t prv cur hc => ⟨[_],rfl,.cons (g n m t prv cur hc) .nil⟩⟩

private theorem lookupH {A : List Sem} {P : Sem} (hp : P ∈ A) :
    ∃ j, (1 ≤ j ∧ j ≤ A.length) ∧ ∀ n m t cur, Agrees n m t A cur →
      Holds n m t P (getRel cur j) := by
  induction A with
  | nil => simp at hp
  | cons a A ih =>
    rcases List.mem_cons.mp hp with rfl|hm
    · exact ⟨1,by simp,fun _ _ _ _ hc => by cases hc with | cons h _ => exact h⟩
    · obtain ⟨j,hj,H⟩ := ih hm
      refine ⟨j+1,by simp; omega,fun n m t cur hc => ?_⟩
      cases hc with
      | cons _ ht =>
        obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
        exact H n m t _ ht

private theorem primitive {I : List Sem} {P : Sem} (v : Rule)
    (hv : ∀ j, Valid j [v]) (h : ∀ n m t prv cur, Holds n m t P (evalRule n 7 m prv cur v)) :
    Form I P := fun _ _ => ⟨[],singletonE (hv _) (fun n m t prv cur _ => h n m t prv cur)⟩

private theorem appendLast {A B C : List Sem} {P : Sem} (h : Emit A B)
    (g : Emit (A++B) (C++[P])) : ∃ D, Emit A (D++[P]) :=
  ⟨B++C,by simpa only [List.append_assoc] using chain h g⟩

private theorem unaryF {I : List Sem} {P Q : Sem} (a : Form I P)
    (op : ℕ → Rule) (hv : ∀ i j, 1 ≤ i → i ≤ j → Valid j [op i])
    (h : ∀ n m t prv cur i, Holds n m t P (getRel cur i) →
      Holds n m t Q (evalRule n 7 m prv cur (op i))) : Form I Q := by
  intro A ha
  obtain ⟨B,hb⟩ := a A ha
  let D := A ++ (B ++ [P])
  obtain ⟨i,hi,hh⟩ := lookupH (A:=D) (P:=P) (by simp [D])
  exact appendLast (C:=[]) hb (singletonE (hv i _ hi.1 hi.2)
    (fun n m t prv cur hc => h n m t prv cur i (hh _ _ _ _ hc)))

private theorem binaryF {I : List Sem} {P Q S : Sem} (a : Form I P) (b : Form I Q)
    (op : ℕ → ℕ → Rule) (hv : ∀ i j k, 1 ≤ i → i ≤ k → 1 ≤ j → j ≤ k → Valid k [op i j])
    (h : ∀ n m t prv cur i j, Holds n m t P (getRel cur i) → Holds n m t Q (getRel cur j) →
      Holds n m t S (evalRule n 7 m prv cur (op i j))) : Form I S := by
  intro A ha
  obtain ⟨B,hb⟩ := a A ha
  let D := A ++ (B ++ [P])
  obtain ⟨C,hc⟩ := b D fun q hq => List.mem_append_left _ (ha q hq)
  let F := D ++ (C ++ [Q])
  obtain ⟨i,hi,hh⟩ := lookupH (A:=F) (P:=P) (by simp [F,D])
  obtain ⟨j,hj,hh'⟩ := lookupH (A:=F) (P:=Q) (by simp [F])
  obtain ⟨G,hg⟩ := appendLast (C:=[]) hc (singletonE (hv i j _ hi.1 hi.2 hj.1 hj.2)
    (fun n m t prv cur H => h n m t prv cur i j (hh _ _ _ _ H) (hh' _ _ _ _ H)))
  exact appendLast hb hg

private theorem andF {I : List Sem} {P Q : Sem} (a : Form I P) (b : Form I Q) :
    Form I (fun n m t f => P n m t f ∧ Q n m t f) := by
  apply binaryF a b Rule.and
  · intro i j k h1 h2 h3 h4 d
    simp [wfAux,h1,h2,h3,h4]
  · intro n m t prv cur i j h g f
    simp only [evalRule,Nat.testBit_and,Bool.and_eq_true,h f,g f]

private theorem notF {I : List Sem} {P : Sem} (a : Form I P) :
    Form I (fun n m t f => ¬P n m t f) := by
  apply unaryF a Rule.not
  · intro i j h1 h2 d
    simp [wfAux,h1,h2]
  · intro n m t prv cur i h f
    dsimp only
    rw [evalRule,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,decide_eq_true (code f).isLt,← h f]
    cases (getRel cur i).testBit (code f) <;> decide

private theorem sameF {I : List Sem} {P Q : Sem} (a : Form I P)
    (h : ∀ n m t f, P n m t f ↔ Q n m t f) : Form I Q := by
  have e : P = Q := funext fun n => funext fun m => funext fun t => funext fun f => propext (h n m t f)
  exact e ▸ a

private theorem orF {I : List Sem} {P Q : Sem} (a : Form I P) (b : Form I Q) :
    Form I (fun n m t f => P n m t f ∨ Q n m t f) :=
  sameF (notF (andF (notF a) (notF b))) (by intros; tauto)

private theorem exF {I : List Sem} {P : Sem} (a : Form I P) (i : Pos) :
    Form I (fun n m t f => ∃ v, P n m t (Function.update f i v)) := by
  apply unaryF a (Rule.ex (i.val+1))
  · intro j k hj hk d
    simp [wfAux,hj,hk,show i.val+1 ≤ 7 by omega]
  · intro n m t prv cur j h f
    simp only [evalRule,bitMask,(code f).isLt,decide_true,Bool.true_and,List.any_eq_true,List.mem_range]
    constructor
    · rintro ⟨v,hv,hb⟩
      rw [writeCode f i ⟨v,hv⟩] at hb
      exact ⟨_,(h _).mp hb⟩
    · rintro ⟨v,hv⟩
      exact ⟨v,v.isLt,by rw [writeCode]; exact (h _).mpr hv⟩

private theorem eqF {I : List Sem} (i j : Pos) :
    Form I (fun _ _ _ f => f i = f j) := by
  apply primitive (.eq (i.val+1) (j.val+1))
  · intro k d
    simp [wfAux,show i.val+1 ≤ 7 by omega,show j.val+1 ≤ 7 by omega]
  · intro n m t prv cur f
    simp only [evalRule,bitMask,(code f).isLt,decide_true,Bool.true_and,readCode]
    simp [Fin.ext_iff]

private theorem ltF {I : List Sem} (i j : Pos) :
    Form I (fun _ _ _ f => f i < f j) := by
  apply primitive (.lt (i.val+1) (j.val+1))
  · intro k d
    simp [wfAux,show i.val+1 ≤ 7 by omega,show j.val+1 ≤ 7 by omega]
  · intro n m t prv cur f
    simp only [evalRule,bitMask,(code f).isLt,decide_true,Bool.true_and,readCode, decide_eq_true_eq]
    rfl

private theorem edgeF {I : List Sem} (i j : Pos) :
    Form I (fun _ m _ f => adj m (f i) (f j) = true) := by
  apply primitive (.E (i.val+1) (j.val+1))
  · intro k d
    simp [wfAux,show i.val+1 ≤ 7 by omega,show j.val+1 ≤ 7 by omega]
  · intro n m t prv cur f
    simp only [evalRule,bitMask,(code f).isLt,decide_true,Bool.true_and,readCode]

private theorem copyE {A : List Sem} {P : Sem} (hm : P ∈ A) : Emit A [P] := by
  obtain ⟨i,hi,h⟩ := lookupH hm
  apply singletonE (v := .and i i)
  · intro d
    simp [wfAux,hi]
  · intro n m t prv cur hc f
    simpa only [evalRule,Nat.and_self] using h n m t cur hc f

private theorem inputF {I : List Sem} {P : Sem} (hm : P ∈ I) : Form I P :=
  fun _ ha => ⟨[],copyE (ha _ hm)⟩

private theorem noE (A : List Sem) : Emit A [] := ⟨[],rfl,fun _ => rfl,
  fun _ _ _ _ _ _ => ⟨[],by simp [run],.nil⟩⟩

private theorem collectE {I A : List Sem} (ha : ∀ P ∈ I, P ∈ A) (xs : List Sem)
    (h : ∀ P ∈ xs, Form I P) :
    ∃ B, Emit A B ∧ ∀ P ∈ xs, P ∈ A++B := by
  induction xs generalizing A with
  | nil => exact ⟨[],noE _,by simp⟩
  | cons p ps ih =>
    obtain ⟨B,hb⟩ := h p (by simp) A ha
    let D := A++(B++[p])
    obtain ⟨C,hc,H⟩ := ih (A:=D) (fun q hq => List.mem_append_left _ (ha q hq))
      (fun q hq => h q (by simp [hq]))
    refine ⟨_,chain hb hc,?_⟩
    intro q hq
    rw [← List.append_assoc]
    rcases List.mem_cons.mp hq with rfl | hq
    · simp
    · exact H _ hq

private theorem gatherE {A : List Sem} (xs : List Sem) (h : ∀ P ∈ xs, P ∈ A) : Emit A xs := by
  induction xs generalizing A with
  | nil => exact noE _
  | cons p ps ih =>
    exact chain (copyE (h p (by simp))) (ih fun q hq => List.mem_append_left _ (h q (by simp [hq])))

private abbrev advance (P : Sem) : Sem := fun n m t f => P n m (t+1) f

private theorem prevs (n m off : ℕ) (xs : List ℕ) (prv cur : List ℕ) :
    run n m prv cur (xs.map (fun i => Rule.prev (off+i+1))) =
      cur ++ xs.map (fun i => getRel prv (off+i+1)) := by
  induction xs generalizing cur with
  | nil => simp [run]
  | cons a xs ih => simpa only [List.map_cons,run,List.foldl_cons,evalRule,List.append_assoc,
      List.singleton_append] using ih (cur++[getRel prv (off+a+1)])

private theorem validPrevs (off l d j : ℕ) (h : off + l ≤ d) :
    wfAux 7 d true j ((List.range l).map (fun i => Rule.prev (off+i+1))) = true := by
  suffices ∀ xs : List ℕ, (∀ i ∈ xs, i < l) → ∀ j,
    wfAux 7 d true j (xs.map (fun i => Rule.prev (off+i+1))) = true from
    this _ (fun _ hi => List.mem_range.mp hi) j
  intro xs
  induction xs with
  | nil => simp [wfAux]
  | cons a xs ih =>
    intro H j
    have ha := H a (by simp)
    simp [wfAux,show off+a+1 ≤ d by omega,ih (fun i hi => H i (by simp [hi]))]

private theorem lookupList {p xs s : List ℕ} :
    (List.range xs.length).map (fun i => getRel (p++xs++s) (p.length+i+1)) = xs := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_map,List.getElem_range,getRel,Nat.add_sub_cancel,
      List.getD_eq_getElem?_getD,List.append_assoc,List.getElem?_append_right (by omega : p.length ≤ p.length+i),
      Nat.add_sub_cancel_left,List.getElem?_append_left hj,List.getElem?_eq_getElem hj,Option.getD_some]

private theorem shiftH {n m t xs vs} (h : Agrees n m t (xs.map advance) vs) :
    Agrees n m (t+1) xs vs := by
  induction xs generalizing vs with
  | nil => cases h; exact .nil
  | cons p ps ih => cases h with | cons h g => exact .cons h (ih g)

private theorem zerosH (n m : ℕ) (I : List Sem) (h : ∀ P ∈ I, ∀ f, ¬P n m 0 f) :
    Agrees n m 0 I (I.map fun _ => 0) := by
  induction I with
  | nil => exact .nil
  | cons p ps ih =>
    apply List.Forall₂.cons _ (ih fun q hq => h q (by simp [hq]))
    intro f
    simp [h p (by simp) f]

private theorem zeroLookup (rules : List Rule) (i : ℕ) : getRel (rules.map fun _ => 0) i = 0 := by
  simp [getRel,List.getD_eq_getElem?_getD]

private theorem splitH {n m t A B vs} (h : Agrees n m t (A++B) vs) :
    ∃ xs ys, vs = xs++ys ∧ Agrees n m t A xs ∧ Agrees n m t B ys := by
  induction A generalizing vs with
  | nil => exact ⟨[],vs,rfl,.nil,h⟩
  | cons a as ih =>
    cases h with
    | cons h g =>
      obtain ⟨xs,ys,rfl,h1,h2⟩ := ih g
      exact ⟨_::xs,ys,rfl,.cons h h1,h2⟩

private theorem machine (I : List Sem) (ans : ℕ → ℕ → ℕ → Prop)
    (zeroI : ∀ P ∈ I, ∀ n m f, ¬ P n m 0 f)
    (transI : ∀ P ∈ I, Form I (advance P))
    (outF : Form I (fun n m t _ => ans n m (t+1))) :
    ∃ rs : List Rule, WellFormed 7 true rs = true ∧ ∀ n m, 0 < n →
      (answer n 7 m rs = true ↔ ans n m (rs.length * n^7)) := by
  classical
  let out : Sem := fun n m t _ => ans n m (t+1)
  let B := I.map advance ++ [out]
  obtain ⟨D,ed,hd⟩ := collectE (A:=I) (I:=I) (fun _ h => h) B (by
    intro P hp
    rcases List.mem_append.mp hp with h | h
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
      exact transI q hq
    · simpa only [List.mem_singleton.mp h] using outF)
  obtain ⟨tail,hlen,hv,sem⟩ := chain ed (gatherE B hd)
  let off := I.length+D.length
  let hdR := (List.range I.length).map fun i => Rule.prev (off+i+1)
  let J := I.length + tail.length
  let rs := hdR ++ tail ++ [Rule.ex 1 J]
  have hJ : J = off + I.length + 1 := by simp [J,off,hlen,B,Nat.add_assoc]
  have len : rs.length = J+1 := by simp [rs,hdR,J,Nat.add_assoc]
  refine ⟨rs,?_,?_⟩
  · simp only [WellFormed,Bool.and_eq_true,Bool.not_eq_true']
    refine ⟨by simp [rs],?_⟩
    have cat (a b : List Rule) (d j) (h1 : wfAux 7 d true j a = true)
        (h2 : wfAux 7 d true (j+a.length) b = true) : wfAux 7 d true j (a++b) = true := by
      induction a generalizing j with
      | nil => simpa using h2
      | cons v a ih =>
        simp only [List.cons_append,wfAux,Bool.and_eq_true] at h1 ⊢
        exact ⟨h1.1,ih _ h1.2 (by simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h2)⟩
    rw [len]
    apply cat
    · apply cat
      · exact validPrevs _ _ _ _ (by omega)
      · simpa [hdR] using hv (J+1)
    · simp [hdR,wfAux,J,show 1 ≤ J by omega]
  · intro n m hn
    let readI (s : List ℕ) := (List.range I.length).map fun i => getRel s (off+i+1)
    have step (t : ℕ) (s : List ℕ) (H : Agrees n m t I (readI s)) :
        Agrees n m (t+1) I (readI (round n 7 m rs s)) ∧
          (getRel (round n 7 m rs s) rs.length = 2^(n^7)-1 ↔ ans n m (t+1)) := by
      obtain ⟨more,hm,HH⟩ := sem n m t s _ H
      obtain ⟨junk,res,hres,hjunk,hres'⟩ := splitH HH
      obtain ⟨ys,zs,hys,hy,hz⟩ := splitH hres'
      cases hz with
      | cons hw he =>
        cases he
        subst res more
        rename_i w
        let p := readI s ++ junk
        have pl : p.length = off := by simp [p,readI,off,hjunk.length_eq.symm]
        have yl := hy.length_eq.symm
        simp only [List.length_map] at yl
        let vals := p ++ ys ++ [w]
        have vl : vals.length = J := by simp [vals,pl,yl,hJ,Nat.add_assoc]
        have mid : run n m s [] (hdR++tail) = vals := by
          simp only [run,List.foldl_append]
          change run n m s (run n m s [] hdR) tail = _
          rw [show run n m s [] hdR = readI s by simpa [hdR,readI] using prevs n m off (List.range I.length) s []]
          simpa only [vals,p,List.append_assoc] using hm
        have gr : getRel vals J = w := by
          rw [← vl]
          simp [vals,getRel,List.getD_eq_getElem?_getD]
        let v := evalRule n 7 m s vals (.ex 1 J)
        have hr : round n 7 m rs s = vals ++ [v] := by
          change run n m s [] ((hdR++tail)++[.ex 1 J]) = _
          unfold run
          rw [List.foldl_append]
          simp only [List.foldl_cons,List.foldl_nil]
          rw [show (hdR++tail).foldl _ [] = vals from mid]
        rw [hr]
        constructor
        · change Agrees _ _ _ _ ((List.range I.length).map _)
          rw [← yl,← pl]
          simpa only [vals,List.append_assoc,lookupList] using
            (show Agrees n m (t+1) I ((List.range ys.length).map
              (fun i => getRel (p++ys++([w]++[v])) (p.length+i+1))) by rw [lookupList]; exact shiftH hy)
        · rw [len,← vl]
          simp only [getRel,Nat.add_sub_cancel,List.getD_eq_getElem?_getD,
            List.getElem?_append_right (le_refl _),Nat.sub_self,List.getElem?_cons_zero,Option.getD_some]
          have hb (f : Env n) : v.testBit (code f) = true ↔ ans n m (t+1) := by
            simp only [v,evalRule,gr,bitMask,(code f).isLt,decide_true,Bool.true_and,List.any_eq_true,
              List.mem_range]
            constructor
            · rintro ⟨i,hi,hh⟩
              rw [show (1:ℕ) = (0:Pos).val+1 by rfl,writeCode f 0 ⟨i,hi⟩] at hh
              exact (hw _).mp hh
            · intro hh
              refine ⟨0,hn,?_⟩
              rw [show (1:ℕ) = (0:Pos).val+1 by rfl,writeCode f 0 ⟨0,hn⟩]
              exact (hw _).mpr hh
          change v = _ ↔ _
          constructor
          · intro e
            exact (hb (fun _ => ⟨0,hn⟩)).mp (by rw [e,Nat.testBit_two_pow_sub_one]; exact decide_eq_true (code _).isLt)
          · intro hh
            apply Nat.eq_of_testBit_eq
            intro i
            rw [Nat.testBit_two_pow_sub_one]
            by_cases hi : i < n^7
            · let f := finFunctionFinEquiv.symm (⟨i,hi⟩ : Fin (n^7))
              have e : (code f).val = i := congrArg Fin.val (finFunctionFinEquiv.apply_symm_apply _)
              rw [decide_eq_true hi,← e]
              exact (hb f).mpr hh
            · simp only [v,evalRule,bitMask,decide_eq_false hi,Bool.false_and]
    have drive (k t : ℕ) (s : List ℕ) (h : Agrees n m t I (readI s)) (hk : 0 < k) :
        (getRel (iter n 7 m rs k s) rs.length = 2^(n^7)-1 ↔ ans n m (t+k)) := by
      induction k generalizing t s with
      | zero => omega
      | succ k ih =>
        obtain ⟨h1,h2⟩ := step t s h
        cases k with
        | zero => exact h2
        | succ k => simpa only [iter,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ih (t+1) _ h1 (by omega)
    have hz : readI (rs.map fun _ => 0) = I.map fun _ => 0 := by
      apply List.ext_getElem
      · simp [readI]
      · intros
        simp only [readI,List.getElem_map,zeroLookup]
    simpa only [answer,beq_iff_eq,Nat.zero_add] using drive (rs.length*n^7) 0 _
      (hz ▸ zerosH n m I (fun P hp => zeroI P hp n m)) (Nat.mul_pos (by omega) (pow_pos hn _))

private abbrev Val := (n m t : ℕ) → Env n → K
private abbrev ValF (I : List Sem) (v : Val) := ∀ k : K, Form I (fun n m t f => v n m t f = k)

private theorem trueF {I} : Form I (fun _ _ _ _ => True) := sameF (eqF 0 0) (by simp)
private theorem propF {I} (p : Prop) : Form I (fun _ _ _ _ => p) := by
  by_cases h : p
  · exact sameF trueF (by simp [h])
  · exact sameF (notF trueF) (by simp [h])
private theorem someKF {I} {P : K → Sem} (h : ∀ k, Form I (P k)) :
    Form I (fun n m t f => ∃ k, P k n m t f) := by
  apply sameF (orF (h 0) (orF (h 1) (h 2)))
  intro n m t f
  constructor
  · rintro (H|H|H)
    exacts [⟨0,H⟩,⟨1,H⟩,⟨2,H⟩]
  · rintro ⟨k,hk⟩
    have h3 : ∀ k : K, k = 0 ∨ k = 1 ∨ k = 2 := by change ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2; decide
    rcases h3 k with rfl|rfl|rfl <;> tauto

private theorem opF {I} {v w : Val} (a : ValF I v) (b : ValF I w) (op : K → K → K) :
    ValF I (fun n m t f => op (v n m t f) (w n m t f)) := by
  intro k
  apply sameF (someKF fun i => someKF fun j => andF (a i) (andF (b j) (propF (op i j = k))))
  intro n m t f
  simp

private theorem constF {I} (k : K) : ValF I (fun _ _ _ _ => k) := fun v => propF (k=v)

private theorem branchF {I} {P : Sem} [∀ n m t f, Decidable (P n m t f)] {v w : Val}
    (h : Form I P) (a : ValF I v) (b : ValF I w) :
    ValF I (fun n m t f => if P n m t f then v n m t f else w n m t f) := by
  intro k
  apply sameF (orF (andF h (a k)) (andF (notF h) (b k)))
  intro n m t f
  by_cases hp : P n m t f <;> simp [hp]

private def X (b : Bool) : Pos := if b then 3 else 0
private def Y (b : Bool) : Pos := if b then 4 else 1
private def Z (b : Bool) : Pos := if b then 5 else 2
private def row {n} (b : Bool) (f : Env n) : R n := (f (X b),f (Y b),f (Z b))

private theorem someRow {I} (b : Bool)
    (P : (n m t : ℕ) → R n → R n → V n → Prop)
    (h : Form I (fun n m t f => P n m t (row b f) (row (!b) f) (f 6))) :
    Form I (fun n m t f => ∃ r, P n m t r (row (!b) f) (f 6)) := by
  apply sameF (exF (exF (exF h (Z b)) (Y b)) (X b))
  intro n m t f
  cases b <;> simp [row,X,Y,Z,Function.update,Prod.exists]

private theorem someCol {I} (b : Bool)
    (P : (n m t : ℕ) → R n → R n → V n → Prop)
    (h : Form I (fun n m t f => P n m t (row b f) (row (!b) f) (f 6))) :
    Form I (fun n m t f => ∃ i, P n m t (row b f) (row (!b) f) i) := by
  apply sameF (exF h 6)
  intro n m t f
  cases b <;> simp [row,X,Y,Z,Function.update]

private theorem atLeastF {I} (k : ℕ) (i j : Pos) (hne : i ≠ j) :
    Form I (fun _ _ _ f => k ≤ (f i).val) := by
  induction k generalizing i j with
  | zero => exact sameF trueF (by simp)
  | succ k ih =>
    apply sameF (exF (andF (ih j i hne.symm) (ltF j i)) j)
    intro n m t f
    simp only [Function.update_self,Function.update_of_ne hne,Fin.lt_def]
    constructor
    · rintro ⟨v,h1,h2⟩
      omega
    · intro h
      exact ⟨⟨k,by have := (f i).isLt; omega⟩,by simp,by simpa using h⟩

private theorem smallF {I} (k : ℕ) (i j : Pos) (hne : i ≠ j) :
    Form I (fun _ _ _ f => (f i).val = k) := by
  apply sameF (andF (atLeastF k i j hne) (notF (atLeastF (k+1) i j hne)))
  intros; omega

private theorem occF {I} (b : Bool) : Form I (fun n m _ f =>
    Occ n m (row b f).1 (row b f).2.1 (row b f).2.2) := by
  let x := X b
  let y := Y b
  let z := Z b
  let a := X (!b)
  let u := Y (!b)
  let d := Z (!b)
  let g : Pos := 6
  have h : Form I (fun _ m _ f => Pat (fun i j => adj m (f i) (f j) = true) x y z a u d g) :=
    andF (edgeF y a) (andF (edgeF z a) (andF (edgeF x u) (andF (edgeF z u)
      (andF (edgeF x d) (andF (edgeF y d) (andF (edgeF x g) (andF (edgeF y g)
        (andF (edgeF a u) (andF (edgeF a g) (edgeF u d))))))))))
  apply sameF (exF (exF (exF (exF h g) d) u) a)
  intro n m t f
  cases b <;> simp [Occ,Pat,x,y,z,a,u,d,g,row,X,Y,Z,Function.update]

private theorem pinF {I} (b : Bool) : Form I (fun _ _ _ f => pin (row b f)) :=
  andF (eqF (X b) (Y b)) (andF (eqF (X b) (Z b))
    (sameF (notF (atLeastF 3 (X b) 6 (by cases b <;> decide))) (by intros; exact not_le)))

private theorem singleF {I} (i j : Pos) : ValF I (fun _ _ _ f => if f i = f j then 1 else 0) :=
  branchF (eqF i j) (constF 1) (constF 0)

private theorem startAF {I} (b : Bool) :
    ValF I (fun n m _ f => (start n m).1 (row b f) (f 6)) := by
  classical
  exact branchF (pinF b) (singleF (X b) 6) (branchF (occF b)
    (opF (opF (singleF (X b) 6) (singleF (Y b) 6) (·+·)) (singleF (Z b) 6) (·+·)) (constF 0))

private theorem startBF {I} (b : Bool) : ValF I (fun n m _ f => (start n m).2 (row b f)) := by
  classical
  have ne : X b ≠ 6 := by cases b <;> decide
  let x := X b
  have h := branchF (I:=I) (pinF b)
    (branchF (smallF 0 x 6 ne) (constF 0) (branchF (smallF 1 x 6 ne) (constF 1) (constF 2))) (constF 0)
  intro k
  apply sameF (h k)
  intro n m t f
  by_cases hp : pin (row b f)
  · have lt := hp.2.2
    change (f x).val < 3 at lt
    have h3 : (f x).val = 0 ∨ (f x).val = 1 ∨ (f x).val = 2 := by omega
    rcases h3 with e|e|e <;> simp only [start,row,x] at * <;> simp [e]
  · simp [start,hp]

private abbrev seen : Sem := fun _ _ t _ => 0 < t
private abbrev doneCol (i : Pos) : Sem := fun _ _ t f => (f i).val+1 < t
private def entry {n} (M : Sys n) (rhs : Bool) (r : R n) (c : V n) : K :=
  if rhs then M.2 r else M.1 r c
private noncomputable abbrev old (n m t : ℕ) := stage n m (t-1)
private abbrev saved (b rhs : Bool) (k : K) : Sem := fun n m t f =>
  0 < t ∧ entry (old n m t) rhs (row b f) (f 6) = k
private abbrev labels : List K := [0,1,2]
private def bank := [seen] ++ (List.ofFn doneCol) ++
  [false,true].flatMap fun b => [false,true].flatMap fun rhs => labels.map (saved b rhs)

private theorem memSeen : seen ∈ bank := by simp [bank]
private theorem memCol (i : Pos) : doneCol i ∈ bank := by
  unfold bank
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
private theorem memSaved (b rhs : Bool) (k : K) : saved b rhs k ∈ bank := by
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨b,by cases b <;> simp, List.mem_flatMap.mpr ⟨rhs,by cases rhs <;> simp,?_⟩⟩
  apply List.mem_map.mpr
  refine ⟨k,?_,rfl⟩
  have H' : ∀ v : K, v = 0 ∨ v = 1 ∨ v = 2 := by
    change ∀ v : Fin 3, v = 0 ∨ v = 1 ∨ v = 2
    decide
  simpa [labels] using H' k

private theorem advanceCol (i : Pos) : Form bank (advance (doneCol i)) := by
  let j : Pos := if i=0 then 1 else 0
  have ne : i ≠ j := by by_cases h : i=0 <;> simp [j,h]
  apply sameF (andF (inputF memSeen) (notF (exF (andF (ltF j i) (notF (inputF (memCol j)))) j)))
  intro n m t f
  simp only [Function.update_of_ne ne,Function.update_self,advance,doneCol,seen,Fin.lt_def]
  constructor
  · rintro ⟨h,H⟩
    by_contra e
    have ht : t-1 < n := by have := (f i).isLt; omega
    exact H ⟨⟨t-1,ht⟩,by simp; omega,by simp; omega⟩
  · intro h
    exact ⟨by omega,fun ⟨v,h1,h2⟩ => by omega⟩

private theorem clockF : Form bank (fun _ _ t f => (f 6).val + 1 = t) := by
  apply sameF (andF (advanceCol 6) (notF (inputF (memCol 6))))
  intros
  dsimp [advance,doneCol]
  omega

private theorem oldF (b rhs : Bool) : ValF bank (fun n m t f => entry (old n m t) rhs (row b f) (f 6)) := by
  have init : ValF bank (fun n m _ f => entry (start n m) rhs (row b f) (f 6)) := by
    cases rhs
    · exact startAF b
    · exact startBF b
  intro k
  apply sameF (orF (inputF (memSaved b rhs k)) (andF (notF (inputF memSeen)) (init k)))
  intro n m t f
  cases t <;> simp [old,stage,saved,seen]

private noncomputable def factor (n m t : ℕ) (r : R n) : K := by
  classical
  exact if h : ∃ i : V n, i.val+1 = t then (old n m t).1 r h.choose else 0

private theorem factorAt {n m t} (i : V n) (hi : i.val+1 = t) (r : R n) :
    factor n m t r = (old n m t).1 r i := by
  have h : ∃ u : V n, u.val+1 = t := ⟨i,hi⟩
  simp only [factor,dite_eq_left h]
  have he : h.choose = i := Fin.ext (Nat.add_right_cancel (h.choose_spec.trans hi.symm))
  rw [he]

private theorem factorF (b : Bool) : ValF bank (fun n m t f => factor n m t (row b f)) := by
  intro k
  let P : (n m t : ℕ) → R n → R n → V n → Prop :=
    fun n m t r _ i => i.val+1=t ∧ (old n m t).1 r i = k
  have h := someCol b P (andF clockF (oldF b false k))
  have h0 := exF clockF 6
  apply sameF (orF h (andF (notF h0) (propF (0 = k))))
  intro n m t f
  simp only [P,Function.update_self]
  by_cases H : ∃ i : V n, i.val+1 = t
  · obtain ⟨i,hi⟩ := H
    rw [factorAt i hi]
    constructor
    · rintro (⟨v,hv,e⟩|⟨h,_⟩)
      · have ev : v = i := Fin.ext (by omega)
        exact ev ▸ e
      · exact False.elim (h ⟨i,hi⟩)
    · exact fun e => Or.inl ⟨i,hi,e⟩
  · simp [factor,H]
    intro i hi
    exact False.elim (H ⟨i,hi⟩)

private theorem beforeF (b : Bool) : Form bank (fun _ _ _ f => before (row b f) (row (!b) f)) :=
  orF (ltF (X b) (X (!b))) (andF (eqF (X b) (X (!b)))
    (orF (ltF (Y b) (Y (!b))) (andF (eqF (Y b) (Y (!b))) (ltF (Z b) (Z (!b))))))

private def Pivot (n m t : ℕ) (p : R n) :=
  factor n m t p ≠ 0 ∧ ∀ r, before r p → factor n m t r = 0

private theorem pivotF (b : Bool) : Form bank (fun n m t f => Pivot n m t (row b f)) := by
  let P : (n m t : ℕ) → R n → R n → V n → Prop := fun n m t r p _ =>
    before r p ∧ factor n m t r ≠ 0
  have h := someRow (!b) P (andF (beforeF (!b)) (notF (factorF (!b) 0)))
  apply sameF (andF (notF (factorF b 0)) (notF h))
  simp [P,Pivot]

private theorem calcF (b rhs : Bool) : ValF bank (fun n m t f =>
    entry (old n m t) rhs (row b f) (f 6) - factor n m t (row b f) /
      factor n m t (row (!b) f) * entry (old n m t) rhs (row (!b) f) (f 6)) :=
  opF (oldF b rhs) (opF (opF (factorF b) (factorF (!b)) (·/·)) (oldF (!b) rhs) (·*·)) (·-·)

private theorem nextEq (n m t : ℕ) (r : R n) (c : V n) (rhs : Bool) (k : K) :
    ((∃ p, Pivot n m t p ∧ entry (old n m t) rhs r c -
        factor n m t r / factor n m t p * entry (old n m t) rhs p c = k) ∨
      ((¬∃ p, Pivot n m t p) ∧ entry (old n m t) rhs r c = k)) ↔
    entry (stage n m t) rhs r c = k := by
  classical
  cases t with
  | zero =>
    simp [factor,Pivot,old]
  | succ t =>
    by_cases ht : t < n
    · let u : V n := ⟨t,ht⟩
      have hfac (r) : factor n m (t+1) r = (stage n m t).1 r u := factorAt u rfl r
      have hpiv (p) : Pivot n m (t+1) p ↔ First (stage n m t) u p := by
        simp only [Pivot,First,hfac]
      simp only [hpiv,hfac,old,Nat.add_sub_cancel,stage,dite_eq_left ht]
      by_cases hp : ∃ p, First (stage n m t) u p
      · obtain ⟨p,hp⟩ := hp
        rw [stepYes hp]
        constructor
        · rintro (⟨q,hq,e⟩ | ⟨h,_⟩)
          · obtain rfl := firstUnique hq hp
            cases rhs <;> exact e
          · exact False.elim (h ⟨p,hp⟩)
        · intro e
          refine Or.inl ⟨p,hp,?_⟩
          cases rhs <;> exact e
      · change _ ↔ entry (stepM (stage n m t) u) rhs r c = k
        simp only [stepM,dite_eq_right hp]
        grind
    · have h : ¬∃ i : V n, i.val+1=t+1 := by rintro ⟨i,e⟩; omega
      have H (r) : factor n m (t+1) r = 0 := by simp only [factor,dite_eq_right h]
      simp only [Pivot,H,ne_eq,not_true_eq_false,false_and,exists_false,not_false_eq_true,true_and,false_or,old,Nat.add_sub_cancel,stage,dite_eq_right ht]

private theorem nextF (b rhs : Bool) : ValF bank (fun n m t f => entry (stage n m t) rhs (row b f) (f 6)) := by
  let a := !b
  have ab : (!a) = b := by simp [a]
  intro k
  let P : (n m t : ℕ) → R n → R n → V n → Prop := fun n m t p r c =>
    Pivot n m t p ∧ entry (old n m t) rhs r c -
      factor n m t r / factor n m t p * entry (old n m t) rhs p c = k
  have h := someRow a P (by
    simp only [P,ab]
    exact andF (pivotF a) (calcF b rhs k))
  have g := someRow a (fun n m t p _ _ => Pivot n m t p) (pivotF a)
  apply sameF (orF h (andF (notF g) (oldF b rhs k)))
  intro n m t f
  simpa only [ab,P] using nextEq n m t (row b f) (f 6) rhs k

private theorem uniform : ∃ rs : List Rule, WellFormed 7 true rs = true ∧
    ∀ n m, 3 ≤ n → (answer n 7 m rs = true ↔ Good n m) := by
  let ans (n m t : ℕ) := ∀ r, (stage n m (t-1)).2 r = 0
  have out : Form bank (fun n m t _ => ans n m (t+1)) := by
    apply sameF (notF (someRow false (fun n m t r _ _ => (stage n m t).2 r ≠ 0)
      (notF (nextF false true 0))))
    simp [ans]
  have classify (P : Sem) (hp : P ∈ bank) :
      P = seen ∨ (∃ i, P = doneCol i) ∨ ∃ b rhs k, P = saved b rhs k := by
    rcases List.mem_append.mp hp with h|h
    · rcases List.mem_append.mp h with h|h
      · exact Or.inl (List.mem_singleton.mp h)
      · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
        exact Or.inr (Or.inl ⟨i,rfl⟩)
    · obtain ⟨b,_,h⟩ := List.mem_flatMap.mp h
      obtain ⟨rhs,_,h⟩ := List.mem_flatMap.mp h
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp h
      exact Or.inr (Or.inr ⟨b,rhs,k,rfl⟩)
  obtain ⟨rs,wf,h⟩ := machine bank ans (by
    intro P hp n m f
    rcases classify P hp with rfl|⟨i,rfl⟩|⟨b,rhs,k,rfl⟩ <;> simp [doneCol,seen,saved])
    (by
      intro P hp
      rcases classify P hp with rfl|⟨i,rfl⟩|⟨b,rhs,k,rfl⟩
      · exact sameF trueF (by simp [advance,seen])
      · exact advanceCol i
      · exact sameF (nextF b rhs k) (by simp [advance,saved,old])) out
  refine ⟨rs,wf,fun n m hn => (h n m (by omega)).trans (finalSat ?_)⟩
  have hl : 0 < rs.length := by
    cases rs <;> simp_all [WellFormed]
  have h1 : n ≤ n^6 := Nat.le_self_pow (by decide) n
  have h2 : n*n^6 = n^7 := by ring
  have h3 := Nat.mul_le_mul_right (n^7) hl
  rw [Nat.one_mul] at h3
  have h4 := Nat.mul_le_mul_right (n^6) hn
  omega

private theorem solve : ∃ rules : List Rule, WellFormed 7 true rules = true ∧
    ∀ nv cl m, TripOK nv cl → Matches nv cl m →
      answer (Size nv cl) 7 m rules = threeCol (Size nv cl) m := by
  obtain ⟨rs,wf,h⟩ := uniform
  refine ⟨rs,wf,fun nv cl m hok hm => ?_⟩
  rw [Bool.eq_iff_iff,h _ _ (by dsimp [Size]; omega)]
  refine ⟨realize hok hm,normalize (by dsimp [Size]; omega) ?_⟩
  intro i j hij hj
  exact (hm i j (by dsimp [Size]; omega) (by dsimp [Size]; omega)).2 (Or.inl (Or.inl ⟨hij,hj⟩))

end PEqualNP.Outside.L_lib_25559

theorem PEqualNP.Outside.L_lib_25559 : ∃ rules : List PEqualNP.UniformTemplate.Rule,
  PEqualNP.UniformTemplate.WellFormed 7 true rules = true ∧
  ∀ (nv : ℕ) (cl : List (ℕ × ℕ × ℕ)) (m : ℕ),
    (∀ t ∈ cl, t.1 < 3 + nv ∧ t.2.1 < 3 + nv ∧ t.2.2 < 3 + nv ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) →
    let n : ℕ := 3 + nv + 4 * cl.length;
    let e : ℕ → ℕ → Prop := fun u v =>
      (u < v ∧ v < 3) ∨
      (∃ j : ℕ, ∃ t : ℕ × ℕ × ℕ, cl[j]? = some t ∧
        ((u = t.2.1 ∧ v = 3 + nv + 4 * j) ∨ (u = t.2.2 ∧ v = 3 + nv + 4 * j) ∨ (u = t.1 ∧ v = 4 + nv + 4 * j) ∨ (u = t.2.2 ∧ v = 4 + nv + 4 * j) ∨ (u = t.1 ∧ v = 5 + nv + 4 * j) ∨ (u = t.2.1 ∧ v = 5 + nv + 4 * j) ∨ (u = t.1 ∧ v = 6 + nv + 4 * j) ∨ (u = t.2.1 ∧ v = 6 + nv + 4 * j) ∨ (u = 3 + nv + 4 * j ∧ v = 4 + nv + 4 * j) ∨ (u = 3 + nv + 4 * j ∧ v = 6 + nv + 4 * j) ∨ (u = 4 + nv + 4 * j ∧ v = 5 + nv + 4 * j)));
    (∀ u v : ℕ, u < n → v < n → (PEqualNP.UniformTemplate.adj m u v = true ↔ (e u v ∨ e v u))) →
    PEqualNP.UniformTemplate.answer n 7 m rules = PEqualNP.UniformTemplate.threeCol n m := by
  exact PEqualNP.Outside.L_lib_25559.solve
