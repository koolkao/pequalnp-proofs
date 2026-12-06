import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25675

variable {I H : Type} [DecidableEq I] [DecidableEq H] [Fintype H]

-- A local assignment agrees on the reserved pigeons and uses distinct holes on the query.
private def Fits (D : Finset I) (b : I → H) (S : Finset I) (f : I → H) : Prop :=
  (∀ i ∈ D, f i = b i) ∧ Set.InjOn f (↑(D ∪ S) : Set I)

private theorem enlarge (D S : Finset I) (b : I → H) (hb : Set.InjOn b (↑D : Set I))
    (hc : (D ∪ S).card ≤ Fintype.card H) : ∃ f, Fits D b S f := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨b, fun _ _ => rfl, by simpa using hb⟩
  | insert i S _ ih =>
    rw [Finset.union_insert] at hc
    obtain ⟨f, hf, hi⟩ := ih ((Finset.card_le_card (Finset.subset_insert i _)).trans hc)
    by_cases h : i ∈ D ∪ S
    · exact ⟨f, hf, by simpa [Finset.union_insert, Finset.insert_eq_of_mem h] using hi⟩
    have small : ((D ∪ S).image f).card < (Finset.univ : Finset H).card := by
      have := Finset.card_image_le (s := D ∪ S) (f := f)
      rw [Finset.card_insert_of_notMem h] at hc
      simpa using (show ((D ∪ S).image f).card < Fintype.card H by omega)
    obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card small
    have diff (j) (hj : j ∈ D ∪ S) : j ≠ i := fun e => h (e ▸ hj)
    have fresh (j) (hj : j ∈ D ∪ S) : f j ≠ z := fun e => hz (e ▸ Finset.mem_image_of_mem f hj)
    refine ⟨Function.update f i z, ?_, ?_⟩
    · intro j hj
      rw [Function.update_of_ne (diff j (Finset.mem_union_left _ hj)), hf j hj]
    · rw [Finset.union_insert, Finset.coe_insert]
      intro x hx y hy he
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · rfl
      · simp [Function.update_of_ne (diff _ hy)] at he
        exact False.elim (fresh _ hy he.symm)
      · simp [Function.update_of_ne (diff _ hx)] at he
        exact False.elim (fresh _ hx he)
      · rw [Function.update_of_ne (diff _ hx), Function.update_of_ne (diff _ hy)] at he
        exact hi hx hy he

private def Pins (N : ℕ) (S : ℕ → Finset I) (v : ℕ → (I → H) → ℤ)
    (D : Finset I) (b : I → H) (F : ℕ → ℤ) : Prop :=
  ∀ q, q < N → ∀ f, Fits D b (S q) f → (F q = 1 → v q f = 1) ∧ (F q = -1 → v q f = -1)

-- Pin every coordinate whose value is forced. A query then reserves at most three more pigeons.
private theorem rounds (N : ℕ) (S : ℕ → Finset I) (v : ℕ → (I → H) → ℤ)
    (size : ∀ q, q < N → (S q).card ≤ 3)
    (binary : ∀ q, q < N → ∀ f, Set.InjOn f (↑(S q) : Set I) → v q f = 1 ∨ v q f = -1)
    (loc : ∀ q, q < N → ∀ f g, (∀ i ∈ S q, f i = g i) → v q f = v q g)
    (P : ℕ → (ℕ → ℤ) → Prop)
    (base : ∀ (D : Finset I) b F, D.card + 3 ≤ Fintype.card H → Set.InjOn b (↑D : Set I) →
       Pins N S v D b F → P 0 F)
    (step : ∀ j F G, (∀ q, q < N → (F q = 1 → G q = 1) ∧ (F q = -1 → G q = -1)) →
      P j G → (∀ q, q < N → G q ≠ 1 → G q ≠ -1 →
      P j (fun r => if r = q then 1 else G r) ∧ P j (fun r => if r = q then -1 else G r)) →
      P (j+1) F)
    (j : ℕ) (D : Finset I) (b : I → H) (F : ℕ → ℤ)
    (hc : D.card + 3*j + 3 ≤ Fintype.card H) (hb : Set.InjOn b (↑D : Set I))
    (pins : Pins N S v D b F) : P j F := by
  classical
  induction j generalizing D b F with
  | zero => exact base D b F (by omega) hb pins
  | succ j ih =>
    let allv (q : ℕ) (z : ℤ) := ∀ f, Fits D b (S q) f → v q f = z
    let G (q : ℕ) : ℤ := if allv q 1 then 1 else if allv q (-1) then -1 else 0
    have exf (q) (hq : q < N) : ∃ f, Fits D b (S q) f := by
      apply enlarge _ _ _ hb
      have := Finset.card_union_le D (S q)
      have := size q hq
      omega
    have same : ∀ q, q < N → (F q = 1 → G q = 1) ∧ (F q = -1 → G q = -1) := by
      intro q hq
      constructor
      · intro eqn
        have h : allv q 1 := fun f hf => (pins q hq f hf).1 eqn
        simp [G, h]
      · intro eqn
        have hm : allv q (-1) := fun f hf => (pins q hq f hf).2 eqn
        obtain ⟨f,hf⟩ := exf q hq
        have hp : ¬ allv q 1 := by
          intro h
          have := h f hf
          have := hm f hf
          omega
        simp [G, hm, hp]
    have gp : Pins N S v D b G := by
      intro q _ f hf
      by_cases hp : allv q 1
      · simp [G, hp, hp f hf]
      by_cases hm : allv q (-1)
      · simp [G, hp, hm, hm f hf]
      simp [G, hp, hm]
    apply step j F G same (ih D b G (by omega) hb gp)
    intro q hq h1 h2
    have branch (z : ℤ) (f : I → H)
        (hf : Fits D b (S q) f) (hv : v q f = z) :
        P j (fun r => if r = q then z else G r) := by
      apply ih (D ∪ S q) f _ (by have := Finset.card_union_le D (S q); have := size q hq; omega) hf.2
      intro r hr g hg
      by_cases e : r = q
      · subst r
        have he := loc q hq g f (fun i hi => hg.1 i (Finset.mem_union_right _ hi))
        simp [he, hv]
      · have old : Fits D b (S r) g := by
          refine ⟨fun i hi => (hg.1 i (Finset.mem_union_left _ hi)).trans (hf.1 i hi), hg.2.mono ?_⟩
          intro i hi
          simp only [Finset.coe_union, Set.mem_union] at hi ⊢
          tauto
        simpa [e] using gp r hr g old
    have hn1 : ¬ allv q 1 := fun h => h1 (by simp [G,h])
    have hn2 : ¬ allv q (-1) := fun h => h2 (by simp [G,hn1,h])
    change ¬ ∀ f, Fits D b (S q) f → v q f = 1 at hn1
    change ¬ ∀ f, Fits D b (S q) f → v q f = -1 at hn2
    push Not at hn1 hn2
    obtain ⟨f,hf,hm⟩ := hn2
    obtain ⟨g,hg,hp⟩ := hn1
    exact ⟨branch 1 f hf ((binary q hq f (hf.2.mono (Finset.subset_union_right))).resolve_right hm),
      branch (-1) g hg ((binary q hq g (hg.2.mono (Finset.subset_union_right))).resolve_left hp)⟩

private def mean {A : Type} [Fintype A] (u : A → ℚ) : ℚ :=
  (∑ a, u a) / Fintype.card A

private theorem mean_const {A : Type} [Fintype A] [Nonempty A] (c : ℚ) :
    mean (fun _ : A => c) = c := by
  have h : (Fintype.card A : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [mean, h]

private theorem mean_mono {A : Type} [Fintype A] (u w : A → ℚ) (h : ∀ a, u a ≤ w a) :
    mean u ≤ mean w := by
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun a _ => h a)) (Nat.cast_nonneg _)

private def Fix (D : Finset I) (b : I → H) :=
  {e : Equiv.Perm H // ∀ i ∈ D, e (b i) = b i}


omit [DecidableEq I] [Fintype H] in
-- Swapping two unused holes preserves the uniform average over permutations fixing the reserved holes.
private theorem swapped (D : Finset I) (b : I → H) (u w : H)
    (h : ∀ i ∈ D, b i ≠ u ∧ b i ≠ w) (score : H → ℚ)
    [Fintype (Fix D b)] :
    mean (fun e : Fix D b => score (e.val u)) = mean (fun e : Fix D b => score (e.val w)) := by
  classical
  let t (e : Fix D b) : Fix D b :=
    ⟨(Equiv.swap u w).trans e.val, fun i hi => by
      simpa [Equiv.swap_apply_of_ne_of_ne (h i hi).1 (h i hi).2] using e.property i hi⟩
  have ht : Function.Involutive t := by
    intro a
    apply Subtype.ext
    ext x
    simp [t]
  unfold mean
  congr 1
  exact Fintype.sum_equiv (Function.Involutive.toPerm t ht) _ _ (fun a => by
    change score (a.val u) = score (a.val ((Equiv.swap u w) w))
    simp)

private def region (who : ℕ → I) (l : List ℕ) := (l.map who).toFinset

private def total {A : Type} [AddMonoid A] (w : ℕ → A) (l : List ℕ) := (l.map w).sum

private theorem mean_total {A : Type} [Fintype A] [Nonempty A] (l : List ℕ)
    (u : ℕ → A → ℚ) :
    total (fun t => mean (u t)) l = mean (fun e => total (fun t => u t e) l) := by
  induction l with
  | nil => simp [total,mean_const]
  | cons t l ih =>
    change mean (u t) + total _ l = mean (fun e => u t e + total _ l)
    rw [ih]
    simp [mean, Finset.sum_add_distrib, add_div]

private theorem total_congr {A : Type} [AddMonoid A] (l : List ℕ) (u w : ℕ → A)
    (h : ∀ t ∈ l, u t = w t) : total u l = total w l := by
  exact congrArg List.sum (List.map_congr_left h)

private theorem coe_total (l : List ℕ) (u : ℕ → ℤ) :
    total (fun t => (u t : ℚ)) l = ((total u l : ℤ) : ℚ) := by
  induction l with
  | nil => simp [total]
  | cons a l ih => simpa only [total, List.map_cons, List.sum_cons, Int.cast_add] using
                      congrArg (fun x : ℚ => (u a : ℚ) + x) ih

-- Average each unary variable over hole permutations. Its average also works in every clause containing it.
private theorem relax (N : ℕ) (rows : ℕ → List ℕ) (who : ℕ → I) (score : ℕ → H → ℤ)
    (D : Finset I) (b : I → H) (F : ℕ → ℤ) (hb : Set.InjOn b (↑D : Set I))
    (hc : D.card + 3 ≤ Fintype.card H)
    (hs : ∀ q, q < N → (region who (rows q)).card ≤ 3)
    (val : ℕ → (I → H) → ℤ)
    (hv : ∀ q f, val q f = total (fun t => score t (f (who t))) (rows q))
    (binary : ∀ q, q < N → ∀ f, Set.InjOn f (↑(region who (rows q)) : Set I) →
      val q f = 1 ∨ val q f = -1)
    (pins : Pins N (fun q => region who (rows q)) val D b F) :
    ∃ w : ℕ → ℚ, ∀ q, q < N →
      let x := total w (rows q)
      (-1 ≤ x ∧ x ≤ 1) ∧ (F q = 1 → x = 1) ∧ (F q = -1 → x = -1) := by
  classical
  let A := Fix D b
  let _ : Fintype A := Fintype.ofFinite {e : Equiv.Perm H // ∀ i ∈ D, e (b i) = b i}
  let _ : Nonempty A := ⟨⟨Equiv.refl H, fun _ _ => rfl⟩⟩
  have one (i : I) : ∃ f, Fits D b {i} f := by
    apply enlarge _ _ _ hb
    have h := Finset.card_union_le D {i}
    simp only [Finset.card_singleton] at h
    omega
  choose rep hrep using one
  let w (t : ℕ) := mean (fun e : A => (score t (e.val (rep (who t) (who t))) : ℚ))
  refine ⟨w, ?_⟩
  intro q hq
  let S := region who (rows q)
  obtain ⟨f,hf⟩ := enlarge D S b hb (by have := Finset.card_union_le D S; have : S.card ≤ 3 := hs q hq; omega)
  let g (e : A) (i : I) := e.val (f i)
  have hg (e : A) : Fits D b S (g e) :=
    ⟨fun i hi => by simp [g, hf.1 i hi, e.property i hi],
      fun _ hx _ hy he => hf.2 hx hy (e.val.injective he)⟩
  have marg (t) (ht : t ∈ rows q) :
      w t = mean (fun e : A => (score t (g e (who t)) : ℚ)) := by
    let i := who t
    have hi : i ∈ S := by simpa [S, region, i] using List.mem_map_of_mem (f := who) ht
    by_cases h : i ∈ D
    · have he : rep i i = f i := ((hrep i).1 i h).trans (hf.1 i h).symm
      change mean (fun e : A => (score t (e.val (rep i i)) : ℚ)) = mean (fun e : A => (score t (e.val (f i)) : ℚ))
      rw [he]
    · apply swapped D b (rep i i) (f i) _ (fun a => (score t a : ℚ))
      intro j hj
      constructor
      · intro he
        have eqn := (hrep i).2 (Finset.mem_union_left _ hj)
          (Finset.mem_union_right D (Finset.mem_singleton_self i)) (((hrep i).1 j hj).trans he)
        exact h (eqn ▸ hj)
      · intro he
        have eqn := hf.2 (Finset.mem_union_left _ hj) (Finset.mem_union_right D hi) ((hf.1 j hj).trans he)
        exact h (eqn ▸ hj)
  have tx : total w (rows q) = mean (fun e : A => (val q (g e) : ℚ)) := by
    rw [total_congr _ _ _ marg, mean_total]
    congr 1
    funext e
    rw [hv, coe_total]
  dsimp only
  rw [tx]
  have signs (e : A) := binary q hq (g e) ((hg e).2.mono Finset.subset_union_right)
  constructor
  · constructor
    · rw [← mean_const (A := A) (-1)]
      apply mean_mono
      intro e
      rcases signs e with h | h <;> norm_num [h]
    · rw [← mean_const (A := A) 1]
      apply mean_mono
      intro e
      rcases signs e with h | h <;> norm_num [h]
  · constructor
    · intro he
      simpa only [fun e => (pins q hq (g e) (hg e)).1 he, Int.cast_one] using (mean_const (A := A) 1)
    · intro he
      simpa only [fun e => (pins q hq (g e) (hg e)).2 he, Int.cast_neg, Int.cast_one] using (mean_const (A := A) (-1))

-- A variable asks whether the hole chosen by a pigeon belongs to a specified set.
private abbrev V (I H : Type) := I × Finset H
private abbrev Tr (I H : Type) := V I H × V I H × V I H

private def diff (a b c : Bool) : Prop := ¬ (a = b ∧ b = c)

private def hit (x : V I H) (f : I → H) : Bool := decide (f x.1 ∈ x.2)

-- Include every triple that is nonmonochromatic for every local injection.
private def allowed (t : Tr I H) : Prop :=
  ∀ f : I → H, Set.InjOn f (↑({t.1.1, t.2.1.1, t.2.2.1} : Finset I) : Set I) →
    diff (hit t.1 f) (hit t.2.1 f) (hit t.2.2 f)

private theorem bool_same {a b c : Bool} (h : a ≠ c) (k : b ≠ c) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

-- Every coloring must select a singleton for each pigeon, and two pigeons cannot select the same singleton.
private theorem impossible [Fintype I] [Nonempty I] (big : Fintype.card H < Fintype.card I)
    (A : V I H → Bool) (good : ∀ x y z, allowed (x,y,z) → diff (A x) (A y) (A z)) : False := by
  classical
  let i₀ : I := Classical.choice inferInstance
  have ends (p r : I) : A (p,∅) ≠ A (r,Finset.univ) := by
    have h := good (p,∅) (p,∅) (r,Finset.univ) (by intro f _; simp [diff,hit])
    simpa [diff] using h
  have tops (p r : I) : A (p,Finset.univ) = A (r,Finset.univ) :=
    bool_same (ends i₀ p).symm (ends i₀ r).symm
  have comp (p : I) (s : Finset H) : A (p,s) ≠ A (p,sᶜ) := by
    have h := good (p,s) (p,s) (p,sᶜ) (by
      intro f _
      by_cases h : f p ∈ s <;> simp [diff,hit,h])
    simpa [diff] using h
  have picks (p : I) : ∃ a : H, A (p,{a}) = A (p,Finset.univ) := by
    by_contra! none
    have allE (s : Finset H) : A (p,s) = A (p,∅) := by
      induction s using Finset.induction_on with
      | empty => rfl
      | insert a s _ ih =>
        have ha := bool_same (none a) (ends p p)
        have h := good (p,{a}) (p,s) (p,(insert a s)ᶜ) (by
          intro f _
          by_cases e : f p = a <;> by_cases j : f p ∈ s <;> simp_all [diff,hit])
        rw [ha, ih] at h
        exact bool_same (comp p _) (by simpa [diff] using h)
    exact (ends p p) (allE _).symm
  choose f hf using picks
  obtain ⟨p,r,hpr,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f big
  have h := good (p,{f p}) (r,{f p}) (p,Finset.univ) (by
    intro g inj
    have ne : g p ≠ g r := fun e => hpr (inj (by simp) (by simp) e)
    by_cases hp : g p = f p <;> by_cases hr : g r = f p <;> simp_all [diff,hit])
  apply h
  rw [hf p, show A (r,{f p}) = A (r,Finset.univ) by rw [he,hf r], tops p r]
  exact ⟨rfl,rfl⟩

private def pts (b o : Bool) : ℤ := if b = o then 1 else -1

private theorem triple_sign (a b c o : Bool) (h : diff a b c) :
    pts a o + pts b o + pts c o = 1 ∨ pts a o + pts b o + pts c o = -1 := by
  cases a <;> cases b <;> cases c <;> cases o <;> simp_all [diff,pts]

private def component (t : Tr I H) : ℕ → V I H
  | 0 => t.1
  | 1 => t.2.1
  | _ => t.2.2

private def entries (n : ℕ) (v : ℕ → ℕ → ℕ) (q : ℕ) : List ℕ :=
  if q < n then [q] else [v (q-n) 0, v (q-n) 1, v (q-n) 2]

private theorem entries_var (n : ℕ) (v : ℕ → ℕ → ℕ) {q : ℕ} (h : q < n) :
    entries n v q = [q] := by simp [entries,h]

private theorem entries_clause (n : ℕ) (v : ℕ → ℕ → ℕ) (c : ℕ) :
    entries n v (n+c) = [v c 0,v c 1,v c 2] := by simp [entries]

private theorem witness (k : ℕ) :
  ∃ (n m : ℕ) (v : ℕ → ℕ → ℕ) (s : ℕ → ℕ → Bool),
    (∀ c p : ℕ, c < m → p < 3 → v c p < n) ∧
    (¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < m →
        ¬ ((A (v c 0) == s c 0) = (A (v c 1) == s c 1) ∧ (A (v c 1) == s c 1) = (A (v c 2) == s c 2))) ∧
    (let feas : (ℕ → ℤ) → Prop := fun F =>
       ∃ x : ℕ → ℚ,
         (∀ q : ℕ, q < n + m → -1 ≤ x q ∧ x q ≤ 1) ∧
         (∀ c : ℕ, c < m →
            (if s c 0 = true then x (v c 0) else - x (v c 0)) + (if s c 1 = true then x (v c 1) else - x (v c 1)) +
            (if s c 2 = true then x (v c 2) else - x (v c 2)) = x (n + c)) ∧
         (∀ q : ℕ, q < n + m → (F q = 1 → x q = 1) ∧ (F q = -1 → x q = -1))
     ∀ P : ℕ → (ℕ → ℤ) → Prop,
       (∀ F : ℕ → ℤ, ((P 0 F) ↔ (feas F))) →
       (∀ (j : ℕ) (F : ℕ → ℤ), ((P (j + 1) F) ↔
          (∃ F' : ℕ → ℤ,
             (∀ q : ℕ, q < n + m → (F q = 1 → F' q = 1) ∧ (F q = -1 → F' q = -1)) ∧
             P j F' ∧
             (∀ q : ℕ, q < n + m → F' q ≠ 1 → F' q ≠ -1 →
                P j (fun r => if r = q then 1 else F' r) ∧ P j (fun r => if r = q then -1 else F' r))))) →
       ∀ a : ℕ, a < n → P k (fun r => if r = a then 1 else 0)) := by
  classical
  let H := Fin (3*k+4)
  let I := Fin (3*k+5)
  let C := {t : Tr I H // allowed t}
  let _ : Fintype C := Fintype.ofFinite {t : Tr I H // allowed t}
  let n := Fintype.card (V I H)
  let m := Fintype.card C
  let ev := Fintype.equivFin (V I H)
  let ec := Fintype.equivFin C
  let d : V I H := (0,∅)
  let num (x : V I H) : ℕ := (ev x).val
  let readV (q : ℕ) : V I H := if h : q < n then ev.symm ⟨q,h⟩ else d
  let cl (c : ℕ) : Tr I H := if h : c < m then (ec.symm ⟨c,h⟩).val else (d,d,d)
  let v (c p : ℕ) := num (component (cl c) p)
  have valid (c) (hc : c < m) : allowed (cl c) := by
    simpa [cl,hc] using (ec.symm ⟨c,hc⟩).property
  have vn (c p) : v c p < n := (ev _).isLt
  have read_num (x : V I H) : readV (num x) = x := by
    have hx : num x < n := (ev x).isLt
    simp [readV,hx,num]
  have read_v (c p) : readV (v c p) = component (cl c) p := read_num _
  refine ⟨n,m,v,fun _ _ => true,fun c p _ _ => vn c p, ?_, ?_⟩
  · rintro ⟨A,hA⟩
    apply impossible (I := I) (H := H) (by simp [I,H]) (fun x => A (num x))
    intro x y z ht
    let t : C := ⟨(x,y,z),ht⟩
    let c := (ec t).val
    have hc : c < m := (ec t).isLt
    have ht' : cl c = (x,y,z) := by simp [cl,hc,c,t]
    simpa [diff,v,ht',component] using hA c hc
  · intro feas P zeroP stepP a ha
    let who (q : ℕ) := (readV q).1
    let b : I → H := fun _ => 0
    let o := hit (readV a) b
    let score (q : ℕ) (h : H) := pts (decide (h ∈ (readV q).2)) o
    let rows := entries n v
    let S (q : ℕ) := region who (rows q)
    let val (q : ℕ) (f : I → H) := total (fun t => score t (f (who t))) (rows q)
    have hs (q : ℕ) (_ : q < n+m) : (S q).card ≤ 3 := by
      apply le_trans (List.toFinset_card_le ((rows q).map who))
      rw [List.length_map]
      by_cases h : q < n <;> simp [rows,entries,h]
    have binary (q : ℕ) (hq : q < n+m) (f : I → H) (hi : Set.InjOn f (↑(S q) : Set I)) :
        val q f = 1 ∨ val q f = -1 := by
      by_cases h : q < n
      · simp [val,rows,entries_var _ _ h,total,score,pts]
        exact em _
      · let c := q-n
        have hc : c < m := by dsimp [c]; omega
        have hq' : q = n+c := by dsimp [c]; omega
        have hr : rows q = [v c 0,v c 1,v c 2] := hq' ▸ entries_clause n v c
        have inj : Set.InjOn f (↑({(cl c).1.1,(cl c).2.1.1,(cl c).2.2.1} : Finset I) : Set I) := by
          simpa [S,region,hr,who,read_v,component] using hi
        have hn := valid c hc f inj
        simpa [val,hr,total,score,who,hit,read_v,component,add_assoc] using
          triple_sign _ _ _ o hn
    have loc (q : ℕ) (_ : q < n+m) (f g : I → H) (he : ∀ i ∈ S q, f i = g i) :
        val q f = val q g := by
      apply total_congr
      intro t ht
      rw [he (who t) (by simpa [S,region] using List.mem_map_of_mem (f := who) ht)]
    let D : Finset I := {who a}
    apply rounds (n+m) S val hs binary loc P _ _ k D b _
    · simp [D,H]
      omega
    · simp [D]
    · intro q _ f hf
      by_cases e : q = a
      · subst q
        have eqn := hf.1 (who a) (by simp [D])
        simp [val,rows,entries_var _ _ ha,total,eqn,score,pts,o,hit,who]
      · simp [e]
    · intro D' b' F hc hb pins
      apply (zeroP F).2
      obtain ⟨w,hw⟩ := relax (n+m) rows who score D' b' F hb hc hs val (fun _ _ => rfl) binary pins
      refine ⟨fun q => total w (rows q), fun q hq => (hw q hq).1, ?_, fun q hq => (hw q hq).2⟩
      intro c _
      simp [rows,entries_var _ _ (vn c 0),entries_var _ _ (vn c 1),entries_var _ _ (vn c 2),entries_clause,total]
      ring
    · intro j F G h hg hq
      exact (stepP j F).2 ⟨G,h,hg,hq⟩

end PEqualNP.Outside.L_lib_25675

theorem PEqualNP.Outside.L_lib_25675 : ∀ k : ℕ, 1 ≤ k →
  ∃ (n m : ℕ) (v : ℕ → ℕ → ℕ) (s : ℕ → ℕ → Bool),
    (∀ c p : ℕ, c < m → p < 3 → v c p < n) ∧
    (¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < m →
        ¬ ((A (v c 0) == s c 0) = (A (v c 1) == s c 1) ∧ (A (v c 1) == s c 1) = (A (v c 2) == s c 2))) ∧
    (let feas : (ℕ → ℤ) → Prop := fun F =>
       ∃ x : ℕ → ℚ,
         (∀ q : ℕ, q < n + m → -1 ≤ x q ∧ x q ≤ 1) ∧
         (∀ c : ℕ, c < m →
            (if s c 0 = true then x (v c 0) else - x (v c 0)) + (if s c 1 = true then x (v c 1) else - x (v c 1)) +
            (if s c 2 = true then x (v c 2) else - x (v c 2)) = x (n + c)) ∧
         (∀ q : ℕ, q < n + m → (F q = 1 → x q = 1) ∧ (F q = -1 → x q = -1))
     ∀ P : ℕ → (ℕ → ℤ) → Prop,
       (∀ F : ℕ → ℤ, ((P 0 F) ↔ (feas F))) →
       (∀ (j : ℕ) (F : ℕ → ℤ), ((P (j + 1) F) ↔
          (∃ F' : ℕ → ℤ,
             (∀ q : ℕ, q < n + m → (F q = 1 → F' q = 1) ∧ (F q = -1 → F' q = -1)) ∧
             P j F' ∧
             (∀ q : ℕ, q < n + m → F' q ≠ 1 → F' q ≠ -1 →
                P j (fun r => if r = q then 1 else F' r) ∧ P j (fun r => if r = q then -1 else F' r))))) →
       ∀ a : ℕ, a < n → P k (fun r => if r = a then 1 else 0)) := by
  exact fun k _ => PEqualNP.Outside.L_lib_25675.witness k
