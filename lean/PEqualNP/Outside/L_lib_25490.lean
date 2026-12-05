import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25490

structure TraceLine (n : ℕ) where
  d : Fin n → Fin n → Bool
  p : Fin n → Fin n
  idem : ∀ u, p (p u) = p u

variable {n : ℕ}

def plainLine (A : Fin n → Fin n → Bool) : TraceLine n where
  d := A
  p := fun u => u
  idem := fun _ => rfl

def withEdge (z : TraceLine n) (a b : Fin n) : TraceLine n where
  d := fun u v =>
    if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then true else z.d u v
  p := z.p
  idem := z.idem

def withMerge (z : TraceLine n) (a b : Fin n) : TraceLine n where
  d := z.d
  p := fun u => if z.p u = z.p b then z.p a else z.p u
  idem := by
    intro u
    by_cases hu : z.p u = z.p b
    · simp [hu, z.idem]
    · simp [hu, z.idem]

theorem merge_pair (z : TraceLine n) (a b : Fin n) :
    (withMerge z a b).p b = (withMerge z a b).p a := by
  simp [withMerge]

theorem merge_keeps_eq (z : TraceLine n) (a b u v : Fin n)
    (h : z.p u = z.p v) :
    (withMerge z a b).p u = (withMerge z a b).p v := by
  simp only [withMerge, h]

def ExtendsEdges (A : Fin n → Fin n → Bool) (z : TraceLine n) : Prop :=
  ∀ u v, A u v = true → z.d u v = true

theorem edge_keeps (z : TraceLine n) (a b u v : Fin n)
    (h : z.d u v = true) : (withEdge z a b).d u v = true := by
  simp [withEdge, h]

theorem extends_withEdge {A : Fin n → Fin n → Bool} {z : TraceLine n}
    (hz : ExtendsEdges A z) (a b : Fin n) :
    ExtendsEdges A (withEdge z a b) := by
  intro u v huv
  exact edge_keeps z a b u v (hz u v huv)

def BothWays (z : TraceLine n) (x a : Fin n) : Prop :=
  z.d x a = true ∧ z.d a x = true

theorem both_added (z : TraceLine n) (a x : Fin n) :
    BothWays (withEdge z a x) x a := by
  simp [BothWays, withEdge]

theorem both_kept (z : TraceLine n) (a b x y : Fin n)
    (h : BothWays z x y) : BothWays (withEdge z a b) x y := by
  exact ⟨edge_keeps z a b x y h.1, edge_keeps z a b y x h.2⟩

def IsBase (z : TraceLine n) : Prop :=
  ∃ f : Fin 4 → Fin n, ∀ x y, x ≠ y →
    ∃ u v : Fin n, z.p u = f x ∧ z.p v = f y ∧ z.d u v = true

def LineMap (s z : TraceLine n) : Prop :=
  ∃ ψ : Fin n → Fin n,
    (∀ u v, s.p u = s.p v → z.p (ψ u) = z.p (ψ v)) ∧
    (∀ u v, s.d u v = true → ∃ u' v' : Fin n,
      z.p u' = z.p (ψ u) ∧ z.p v' = z.p (ψ v) ∧ z.d u' v' = true)

inductive ProofTree (s : TraceLine n) : TraceLine n → ℕ → Prop where
  | base (z : TraceLine n) (hb : IsBase z) : ProofTree s z 1
  | mapLine (z : TraceLine n) (hm : LineMap s z) : ProofTree s z 1
  | split (z : TraceLine n) (a b : Fin n) (k₁ k₂ : ℕ)
      (left : ProofTree s (withEdge z a b) k₁)
      (right : ProofTree s (withMerge z a b) k₂) :
      ProofTree s z (k₁ + k₂ + 1)

theorem tree_positive {s z : TraceLine n} {k : ℕ}
    (ht : ProofTree s z k) : 0 < k := by
  cases ht <;> omega

set_option maxHeartbeats 1000000 in
theorem four_base (z : TraceLine n) (x : Fin n) (t : Fin 3 → Fin n)
    (hx : ∀ i, BothWays z x (t i))
    (ht : ∀ i j, i ≠ j → z.d (t i) (t j) = true) : IsBase z := by
  let v : Fin 4 → Fin n := Fin.cases x t
  refine ⟨fun i => z.p (v i), ?_⟩
  intro i j hij
  refine ⟨v i, v j, rfl, rfl, ?_⟩
  fin_cases i <;> fin_cases j <;> first
    | exact (hij rfl).elim
    | exact (hx _).1
    | exact (hx _).2
    | exact ht _ _ (by decide)

def HasGroup (z : TraceLine n) (t : Fin 3 → Fin n) (u : Fin n) : Prop :=
  ∃ i : Fin 3, z.p u = z.p (t i)

theorem boundary_leaf
    (A G : Fin n → Fin n → Bool) (t : Fin 3 → Fin n) (W : Finset (Fin n))
    (htri : ∀ i j : Fin 3, i ≠ j → A (t i) (t j) = true)
    (hedges : ∀ u v : Fin n, G u v = true → (u ∈ W ∧ v ∈ W) ∨ A u v = true)
    (hext : ∀ c : Fin n → Fin 3, (∀ i : Fin 3, c (t i) = i) →
      (∀ u v : Fin n, (u ∈ W ∨ ∃ i : Fin 3, u = t i) →
        (v ∈ W ∨ ∃ i : Fin 3, v = t i) → A u v = true → c u ≠ c v) →
      ∃ g : Fin n → Fin 3,
        (∀ u v : Fin n, u ∈ W → v ∈ W → G u v = true → g u ≠ g v) ∧
        (∀ u v : Fin n, u ∈ W → v ∉ W →
          (G u v = true ∨ G v u = true) → g u = c u))
    (z : TraceLine n) (hz : ExtendsEdges A z)
    (hW : ∀ u, u ∈ W → HasGroup z t u) :
    ProofTree (plainLine G) z 1 := by
  classical
  by_cases hloop : ∃ u v : Fin n, z.p u = z.p v ∧ z.d u v = true
  · obtain ⟨u, v, heq, huv⟩ := hloop
    apply ProofTree.base
    refine ⟨fun _ => z.p u, ?_⟩
    intro i j hij
    exact ⟨u, v, rfl, heq.symm, huv⟩
  · have hinj : Function.Injective (fun i : Fin 3 => z.p (t i)) := by
      intro i j heq
      by_contra hij
      exact hloop ⟨t i, t j, heq, hz _ _ (htri i j hij)⟩
    let c : Fin n → Fin 3 := fun u =>
      if h : ∃ i : Fin 3, z.p u = z.p (t i) then Classical.choose h else 0
    have color_group (u : Fin n) (hu : HasGroup z t u) :
        z.p u = z.p (t (c u)) := by
      change ∃ i : Fin 3, z.p u = z.p (t i) at hu
      simpa only [c, dif_pos hu] using (Classical.choose_spec hu)
    have triangle_color (i : Fin 3) : c (t i) = i := by
      exact hinj (color_group (t i) ⟨i, rfl⟩).symm
    have has (u : Fin n) (hu : u ∈ W ∨ ∃ i : Fin 3, u = t i) :
        HasGroup z t u := by
      rcases hu with hw | ⟨i, he⟩
      · exact hW u hw
      · exact ⟨i, congrArg z.p he⟩
    have proper : ∀ u v : Fin n, (u ∈ W ∨ ∃ i : Fin 3, u = t i) →
        (v ∈ W ∨ ∃ i : Fin 3, v = t i) → A u v = true → c u ≠ c v := by
      intro u v hu hv huv he
      have hgroups : z.p (t (c u)) = z.p (t (c v)) :=
        congrArg (fun i => z.p (t i)) he
      exact hloop ⟨u, v, (color_group u (has u hu)).trans
        (hgroups.trans (color_group v (has v hv)).symm), hz u v huv⟩
    obtain ⟨g, hg, hb⟩ := hext c triangle_color proper
    let ψ : Fin n → Fin n := fun u => if u ∈ W then t (g u) else u
    have endpoint (u v : Fin n) (hout : ¬ (u ∈ W ∧ v ∈ W))
        (hadj : G u v = true ∨ G v u = true) : z.p (ψ u) = z.p u := by
      by_cases hu : u ∈ W
      · have hv : v ∉ W := fun hv => hout ⟨hu, hv⟩
        simpa only [ψ, if_pos hu, hb u v hu hv hadj] using
          (color_group u (hW u hu)).symm
      · simp only [ψ, if_neg hu]
    apply ProofTree.mapLine
    refine ⟨ψ, ?_, ?_⟩
    · intro u v he
      change u = v at he
      exact congrArg (fun x => z.p (ψ x)) he
    · intro u v huv
      change G u v = true at huv
      by_cases hinside : u ∈ W ∧ v ∈ W
      · have hne := hg u v hinside.1 hinside.2 huv
        refine ⟨t (g u), t (g v), ?_, ?_, hz _ _ (htri _ _ hne)⟩
        · simp only [ψ, if_pos hinside.1]
        · simp only [ψ, if_pos hinside.2]
      · have hrev : ¬ (v ∈ W ∧ u ∈ W) := fun h => hinside ⟨h.2, h.1⟩
        have ha : A u v = true := (hedges u v huv).resolve_left hinside
        exact ⟨u, v, (endpoint u v hinside (Or.inl huv)).symm,
          (endpoint v u hrev (Or.inr huv)).symm, hz u v ha⟩

set_option maxHeartbeats 1000000 in
theorem grow_tree (s : TraceLine n) (A : Fin n → Fin n → Bool)
    (t : Fin 3 → Fin n) (W : Finset (Fin n))
    (htri : ∀ i j : Fin 3, i ≠ j → A (t i) (t j) = true)
    (hleaf : ∀ z : TraceLine n, ExtendsEdges A z →
      (∀ u, u ∈ W → HasGroup z t u) → ProofTree s z 1)
    (S : Finset (Fin n)) :
    ∀ z : TraceLine n, ExtendsEdges A z →
      (∀ u, u ∈ W → u ∉ S → HasGroup z t u) →
      ∃ k : ℕ, ProofTree s z k ∧ k + 2 ≤ 3 ^ (S.card + 1) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro z hz hassigned
    refine ⟨1, hleaf z hz ?_, ?_⟩
    · intro u hu
      exact hassigned u hu (by simp)
    · norm_num
  | @insert x S hx ih =>
    intro z hz hassigned
    have branch (q : TraceLine n) (hq : ExtendsEdges A q)
        (heq : q.p = z.p) (i : Fin 3) :
        ∃ k : ℕ, ProofTree s (withMerge q (t i) x) k ∧
          k + 2 ≤ 3 ^ (S.card + 1) := by
      apply ih (withMerge q (t i) x)
      · exact hq
      · intro u hu hrem
        by_cases hux : u = x
        · subst u
          exact ⟨i, merge_pair q (t i) x⟩
        · have hn : u ∉ insert x S := by simp [hux, hrem]
          obtain ⟨j, hj⟩ := hassigned u hu hn
          have hqj : q.p u = q.p (t j) := by simpa only [heq] using hj
          exact ⟨j, merge_keeps_eq q (t i) x u (t j) hqj⟩
    let q₁ := withEdge z (t 0) x
    let q₂ := withEdge q₁ (t 1) x
    let q₃ := withEdge q₂ (t 2) x
    have h₁ : ExtendsEdges A q₁ := extends_withEdge hz (t 0) x
    have h₂ : ExtendsEdges A q₂ := extends_withEdge h₁ (t 1) x
    have h₃ : ExtendsEdges A q₃ := extends_withEdge h₂ (t 2) x
    obtain ⟨k₀, tr₀, bound₀⟩ := branch z hz rfl 0
    obtain ⟨k₁, tr₁, bound₁⟩ := branch q₁ h₁ rfl 1
    obtain ⟨k₂, tr₂, bound₂⟩ := branch q₂ h₂ rfl 2
    have hall : ∀ i : Fin 3, BothWays q₃ x (t i) := by
      intro i
      fin_cases i
      · exact both_kept q₂ (t 2) x x (t 0)
          (both_kept q₁ (t 1) x x (t 0) (both_added z (t 0) x))
      · exact both_kept q₂ (t 2) x x (t 1) (both_added q₁ (t 1) x)
      · exact both_added q₂ (t 2) x
    have base₃ : ProofTree s q₃ 1 := ProofTree.base q₃
      (four_base q₃ x t hall (fun i j hij => h₃ _ _ (htri i j hij)))
    have tree₂ := ProofTree.split q₂ (t 2) x 1 k₂ base₃ tr₂
    have tree₁ := ProofTree.split q₁ (t 1) x _ k₁ tree₂ tr₁
    refine ⟨_, ProofTree.split z (t 0) x _ k₀ tree₁ tr₀, ?_⟩
    have hcard : (insert x S).card = S.card + 1 := by simp [hx]
    rw [hcard, pow_succ (3 : ℕ) (S.card + 1)]
    omega

def LineReason (F : ℕ → TraceLine n) (i : ℕ) (z : TraceLine n) : Prop :=
  IsBase z ∨
    (∃ j k : ℕ, j < i ∧ k < i ∧ ∃ a b : Fin n,
      F j = withEdge z a b ∧ F k = withMerge z a b) ∨
    (∃ j : ℕ, j < i ∧ LineMap (F j) z)

theorem transfer_reason {F K : ℕ → TraceLine n} {i : ℕ} {z : TraceLine n}
    (hsame : ∀ j, j < i → K j = F j) (hr : LineReason F i z) :
    LineReason K i z := by
  rcases hr with hb | hs | hm
  · exact Or.inl hb
  · obtain ⟨j, k, hj, hk, a, b, he, hmrg⟩ := hs
    exact Or.inr (Or.inl ⟨j, k, hj, hk, a, b,
      (hsame j hj).trans he, (hsame k hk).trans hmrg⟩)
  · obtain ⟨j, hj, hmap⟩ := hm
    refine Or.inr (Or.inr ⟨j, hj, ?_⟩)
    rw [hsame j hj]
    exact hmap

structure TracePrefix (n : ℕ) where
  len : ℕ
  line : ℕ → TraceLine n
  valid : ∀ i, 0 < i → i < len → LineReason line i (line i)

theorem single_step (h : TracePrefix n) (z : TraceLine n)
    (ok : LineReason h.line h.len z) :
    ∃ r : TracePrefix n, r.len = h.len + 1 ∧
      (∀ j, j < h.len → r.line j = h.line j) ∧
      0 < r.len ∧ r.line (r.len - 1) = z := by
  let F : ℕ → TraceLine n := fun j => if j < h.len then h.line j else z
  have old (j : ℕ) (hj : j < h.len) : F j = h.line j := by
    simp only [F, if_pos hj]
  have atEnd : F h.len = z := by simp [F]
  have hv : ∀ j, 0 < j → j < h.len + 1 → LineReason F j (F j) := by
    intro j hj hj'
    by_cases hlt : j < h.len
    · rw [old j hlt]
      exact transfer_reason (fun k hk => old k (lt_trans hk hlt)) (h.valid j hj hlt)
    · have he : j = h.len := by omega
      subst j
      rw [atEnd]
      exact transfer_reason old ok
  let r : TracePrefix n := ⟨h.len + 1, F, hv⟩
  refine ⟨r, rfl, old, Nat.zero_lt_succ _, ?_⟩
  change F (h.len + 1 - 1) = z
  simpa using atEnd

theorem emit_tree {s z : TraceLine n} {k : ℕ} (tr : ProofTree s z k) :
    ∀ h : TracePrefix n, (∃ j, j < h.len ∧ h.line j = s) →
      ∃ r : TracePrefix n, r.len = h.len + k ∧
        (∀ j, j < h.len → r.line j = h.line j) ∧
        0 < r.len ∧ r.line (r.len - 1) = z := by
  induction tr with
  | base z hb =>
    intro h hs
    exact single_step h z (Or.inl hb)
  | mapLine z hm =>
    intro h hs
    obtain ⟨j, hj, he⟩ := hs
    apply single_step
    refine Or.inr (Or.inr ⟨j, hj, ?_⟩)
    rw [he]
    exact hm
  | split z a b k₁ k₂ left right ih₁ ih₂ =>
    intro h hs
    obtain ⟨j, hj, hjs⟩ := hs
    obtain ⟨r₁, hlen₁, keep₁, pos₁, end₁⟩ := ih₁ h ⟨j, hj, hjs⟩
    have hj₁ : j < r₁.len := by omega
    obtain ⟨r₂, hlen₂, keep₂, pos₂, end₂⟩ :=
      ih₂ r₁ ⟨j, hj₁, (keep₁ j hj).trans hjs⟩
    have idx₁ : r₁.len - 1 < r₁.len := by omega
    have idx₁₂ : r₁.len - 1 < r₂.len := by omega
    have idx₂ : r₂.len - 1 < r₂.len := by omega
    have ok : LineReason r₂.line r₂.len z := Or.inr (Or.inl
      ⟨r₁.len - 1, r₂.len - 1, idx₁₂, idx₂, a, b,
        (keep₂ _ idx₁).trans end₁, end₂⟩)
    obtain ⟨r, hlen, keep, pos, hend⟩ := single_step r₂ z ok
    refine ⟨r, by omega, ?_, pos, hend⟩
    intro i hi
    have hi₁ : i < r₁.len := by omega
    have hi₂ : i < r₂.len := by omega
    exact (keep i hi₂).trans ((keep₂ i hi₁).trans (keep₁ i hi))

end PEqualNP.Outside.L_lib_25490

open PEqualNP.Outside.L_lib_25490

theorem PEqualNP.Outside.L_lib_25490 :
∀ (n w : ℕ) (G' G : Fin n → Fin n → Bool) (t : Fin 3 → Fin n) (W : Finset (Fin n)),
  W.card ≤ w →
  (∀ i j : Fin 3, i ≠ j → G' (t i) (t j) = true) →
  (∀ u v : Fin n, G u v = true → (u ∈ W ∧ v ∈ W) ∨ G' u v = true) →
  (∀ c : Fin n → Fin 3, (∀ i : Fin 3, c (t i) = i) →
    (∀ u v : Fin n, (u ∈ W ∨ ∃ i : Fin 3, u = t i) → (v ∈ W ∨ ∃ i : Fin 3, v = t i) → G' u v = true → c u ≠ c v) →
    ∃ g : Fin n → Fin 3,
      (∀ u v : Fin n, u ∈ W → v ∈ W → G u v = true → g u ≠ g v) ∧
      (∀ u v : Fin n, u ∈ W → v ∉ W → (G u v = true ∨ G v u = true) → g u = c u)) →
  ∃ (len : ℕ) (D : ℕ → Fin n → Fin n → Bool) (p : ℕ → Fin n → Fin n),
    1 < len ∧ len ≤ 3 ^ (w + 1) - 1 ∧ (∀ (i : ℕ) (u : Fin n), p i (p i u) = p i u) ∧
    D 0 = G ∧ p 0 = (fun u => u) ∧
    D (len - 1) = G' ∧ p (len - 1) = (fun u => u) ∧
    (∀ i, 0 < i → i < len →
      ((∃ f : Fin 4 → Fin n, ∀ x y, x ≠ y → ∃ u v : Fin n, p i u = f x ∧ p i v = f y ∧ D i u v = true) ∨
        (∃ i1 i2 : ℕ, i1 < i ∧ i2 < i ∧ ∃ a b : Fin n,
          p i1 = p i ∧
          D i1 = (fun u v => if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then true else D i u v) ∧
          D i2 = D i ∧
          p i2 = (fun u => if p i u = p i b then p i a else p i u)) ∨
        (∃ i1 : ℕ, i1 < i ∧ ∃ ψ : Fin n → Fin n,
          (∀ u v : Fin n, p i1 u = p i1 v → p i (ψ u) = p i (ψ v)) ∧
          (∀ u v : Fin n, D i1 u v = true → ∃ u' v' : Fin n, p i u' = p i (ψ u) ∧ p i v' = p i (ψ v) ∧ D i u' v' = true)))) := by
  classical
  intro n w G' G t W hw htri hedges hext
  have rootEdges : ExtendsEdges G' (plainLine G') := fun _ _ h => h
  have initialGroups : ∀ u, u ∈ W → u ∉ W → HasGroup (plainLine G') t u := by
    intro u hu hnu
    exact (hnu hu).elim
  obtain ⟨k, tr, bound⟩ :=
    grow_tree (plainLine G) G' t W htri (boundary_leaf G' G t W htri hedges hext)
      W (plainLine G') rootEdges initialGroups
  have hk : 0 < k := tree_positive tr
  let h : TracePrefix n :=
    { len := 1
      line := fun _ => plainLine G
      valid := by
        intro i hi hlt
        omega }
  have hinit : ∃ j, j < h.len ∧ h.line j = plainLine G :=
    ⟨0, Nat.zero_lt_one, rfl⟩
  obtain ⟨r, hlen, keep, hpos, hend⟩ := emit_tree tr h hinit
  change r.len = 1 + k at hlen
  have hfirst : r.line 0 = plainLine G := keep 0 Nat.zero_lt_one
  have hpow : (3 : ℕ) ^ (W.card + 1) ≤ 3 ^ (w + 1) :=
    Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)
  refine ⟨r.len, (fun i => (r.line i).d), (fun i => (r.line i).p),
    by omega, by omega, (fun i u => (r.line i).idem u),
    congrArg TraceLine.d hfirst, congrArg TraceLine.p hfirst,
    congrArg TraceLine.d hend, congrArg TraceLine.p hend, ?_⟩
  intro i hi hlt
  rcases r.valid i hi hlt with hb | hs | hm
  · exact Or.inl hb
  · obtain ⟨j, k', hj, hk', a, b, he, hmerge⟩ := hs
    have hedgeP := congrArg (fun z : TraceLine n => z.p) he
    have hmergeD := congrArg (fun z : TraceLine n => z.d) hmerge
    exact Or.inr (Or.inl ⟨j, k', hj, hk', a, b,
      hedgeP, congrArg TraceLine.d he,
      hmergeD, congrArg TraceLine.p hmerge⟩)
  · exact Or.inr (Or.inr hm)
