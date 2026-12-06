import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25810

private abbrev K := ZMod 2

private def boundary {D V : Type} [DecidableEq V] (s t : D → V) : Matrix D V K :=
  fun i j => (if s i = j then 1 else 0) + (if t i = j then 1 else 0)

private theorem b_apply {D V : Type} [Fintype V] [DecidableEq V] (s t : D → V)
    (x : V → K) (i : D) : (boundary s t).mulVec x i = x (s i) + x (t i) := by
  classical
  simp [Matrix.mulVec, dotProduct, boundary, add_mul, Finset.sum_add_distrib, ite_mul]

private theorem b_rank {D V : Type} [Fintype D] [Fintype V] [DecidableEq V]
    (s t : D → V) (v : V)
    (h : ∀ x : V → K, (∀ i, x (s i) = x (t i)) → ∀ w, x w = x v) :
    Fintype.card V ≤ (boundary s t).rank + 1 := by
  classical
  let L := (boundary s t).mulVecLin
  have hk (x : LinearMap.ker L) (w : V) : x.val w = x.val v := by
    apply h
    intro i
    have hx := congrFun x.property i
    change (boundary s t).mulVec x.val i = 0 at hx
    rw [b_apply] at hx
    exact add_right_cancel (hx.trans (CharTwo.add_self_eq_zero _).symm)
  let f : LinearMap.ker L →ₗ[K] K := (LinearMap.proj v).comp (LinearMap.ker L).subtype
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    funext w
    exact (hk x w).trans (hxy.trans (hk y w).symm)
  have hd := LinearMap.finrank_le_finrank_of_injective hf
  have hr := L.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at hr
  rw [Module.finrank_self] at hd
  change Fintype.card V ≤ Module.finrank K (LinearMap.range L) + 1
  omega

private theorem exact_of_counts {D V B : Type} [Fintype D] [Fintype V] [Fintype B]
    [DecidableEq V] [DecidableEq B] (s t : D → V) (a b : D → B) (v : V) (z : B)
    (hv : ∀ x : V → K, (∀ i, x (s i) = x (t i)) → ∀ w, x w = x v)
    (hb : ∀ x : B → K, (∀ i, x (a i) = x (b i)) → ∀ w, x w = x z)
    (he : Fintype.card V + Fintype.card B = Fintype.card D + 2)
    (hc : ∀ x : V → K, (boundary a b).transpose.mulVec ((boundary s t).mulVec x) = 0)
    (y : D → K) (hy : (boundary a b).transpose.mulVec y = 0) :
    ∃ x, (boundary s t).mulVec x = y := by
  classical
  let L := (boundary s t).mulVecLin
  let M := (boundary a b).transpose.mulVecLin
  have hle : L.range ≤ M.ker := by rintro _ ⟨x,rfl⟩; exact hc x
  have h₁ := b_rank s t v hv
  have h₂ := b_rank a b z hb
  rw [← Matrix.rank_transpose (boundary a b)] at h₂
  change Fintype.card V ≤ Module.finrank K L.range + 1 at h₁
  change Fintype.card B ≤ Module.finrank K M.range + 1 at h₂
  have h₃ := M.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at h₃
  have eqn := Submodule.eq_of_le_of_finrank_le hle (by omega)
  exact (show y ∈ L.range from eqn.symm ▸ (show y ∈ M.ker from hy))



private abbrev remG {V : Type} (G : SimpleGraph V) (S : Set V) :=
  ((⊤ : G.Subgraph).deleteVerts S).coe

private def outV {V : Type} {G : SimpleGraph V} {S : Set V} (x : V) (hx : x ∉ S) :
    ((⊤ : G.Subgraph).deleteVerts S).verts := ⟨x, ⟨Set.mem_univ _, hx⟩⟩

private theorem adj_component {V : Type} {G : SimpleGraph V} {S : Set V}
    {x y : V} (hx : x ∉ S) (hy : y ∉ S) (h : G.Adj x y) :
    (remG G S).connectedComponentMk (outV x hx) = (remG G S).connectedComponentMk (outV y hy) :=
  SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable
    (show (remG G S).Adj (outV x hx) (outV y hy) from ⟨(outV x hx).property, (outV y hy).property, h⟩))

private theorem match_even {V : Type} [Fintype V] (p : V → V) (hp : Function.Involutive p)
    (hn : ∀ x, p x ≠ x) : Even (Fintype.card V) := by
  classical
  let G := SimpleGraph.completeGraph V
  let M : G.Subgraph :=
    { verts := Set.univ
      Adj := fun x y => p x = y
      adj_sub := by rintro x _ rfl; exact (hn x).symm
      edge_vert := by simp
      symm := ⟨by rintro x _ rfl; exact hp x⟩ }
  apply SimpleGraph.Subgraph.IsPerfectMatching.even_card (M := M)
  exact ⟨fun x _ => ⟨p x, rfl, fun _ h => Eq.symm h⟩, fun _ => Set.mem_univ _⟩

private theorem barrier_count {V : Type} [Fintype V] {G : SimpleGraph V} (S : Set V)
    (p : V → V) (hp : Function.Involutive p) (hn : ∀ x, p x ≠ x)
    (hc : ∀ x (hx : x ∉ S) (hy : p x ∉ S),
      (remG G S).connectedComponentMk (outV x hx) = (remG G S).connectedComponentMk (outV (p x) hy)) :
    ¬ G.IsTutteViolator S := by
  classical
  let H := remG G S
  have cross (k : H.oddComponents) :
      ∃ x : ((⊤ : G.Subgraph).deleteVerts S).verts,
        H.connectedComponentMk x = k.val ∧ p x.val ∈ S := by
    by_contra! h
    let W := k.val.supp
    have closed (x : W) : p x.val.val ∉ S :=
      h x.val ((k.val.mem_supp_iff _).mp x.property)
    let q (x : W) : W :=
      ⟨outV (p x.val.val) (closed x), (k.val.mem_supp_iff _).mpr
        ((hc x.val.val x.val.property.2 (closed x)).symm.trans ((k.val.mem_supp_iff _).mp x.property))⟩
    have he := match_even q (fun x => Subtype.ext (Subtype.ext (hp x.val.val)))
      (fun x e => hn x.val.val (congrArg (fun y : W => y.val.val) e))
    have ho := k.property
    change Odd k.val.supp.ncard at ho
    have eqn : Fintype.card W = k.val.supp.ncard := (Nat.card_eq_fintype_card.symm.trans (Nat.card_coe_set_eq _))
    rw [eqn] at he
    exact (Nat.not_even_iff_odd.mpr ho) he
  choose w hw hs using cross
  let f (k : H.oddComponents) : S := ⟨p (w k).val, hs k⟩
  have hf : Function.Injective f := by
    intro a b hab
    have e : w a = w b := Subtype.ext (hp.injective (congrArg Subtype.val hab))
    exact Subtype.ext ((hw a).symm.trans ((congrArg _ e).trans (hw b)))
  have hle := Nat.card_le_card_of_injective f hf
  change ¬ S.ncard < H.oddComponents.ncard
  exact Nat.not_lt_of_ge hle



private abbrev Node (D C F : Type) (odd : F → Prop) := D ⊕ ((C × Bool) ⊕ {a : F // odd a})

private def group {D C F : Type} {odd : F → Prop} (c : D → C) (a : D → F)
    (sel : D → Bool) : Node D C F odd → C ⊕ F
  | .inl d => if sel d then .inl (c d) else .inr (a d)
  | .inr (.inl t) => .inl t.1
  | .inr (.inr u) => .inr u.val

private def twin {D C F : Type} {odd : F → Prop} (c : C) (b : Bool) : Node D C F odd :=
  .inr (.inl (c,b))

private def relation {D C F : Type} {odd : F → Prop} (c : D → C) (a : D → F) :
    Node D C F odd → Node D C F odd → Prop
  | .inl d, .inl e => a d = a e
  | .inl d, .inr (.inl t) => c d = t.1
  | .inr (.inl t), .inl d => t.1 = c d
  | .inl d, .inr (.inr u) => a d = u.val
  | .inr (.inr u), .inl d => u.val = a d
  | _, _ => False

private def graph {D C F : Type} (odd : F → Prop) (c : D → C) (a : D → F) :
    SimpleGraph (Node D C F odd) where
  Adj x y := x ≠ y ∧ relation c a x y
  symm := by
    constructor
    rintro x y ⟨h,k⟩
    refine ⟨h.symm, ?_⟩
    rcases x with x | (x | x) <;> rcases y with y | (y | y) <;> simp_all [relation,eq_comm]
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem buddy {X : Type} [Fintype X] (h : Even (Fintype.card X)) :
    ∃ p : X → X, Function.Involutive p ∧ ∀ x, p x ≠ x := by
  classical
  obtain ⟨k,hk⟩ := h
  let e := Fintype.equivOfCardEq (α := X) (β := Fin k × Bool) (by simp; omega)
  let p (x : X) := e.symm ((e x).1, !(e x).2)
  refine ⟨p, ?_, ?_⟩
  · intro x
    simp [p]
  · intro x hh
    have := congrArg (fun z => (e z).2) hh
    simp [p] at this

private theorem fiberPair {X Y : Type} (g : X → Y) (R : X → X → Prop)
    (h : ∀ j, ∃ p : {x // g x = j} → {x // g x = j},
      Function.Involutive p ∧ ∀ x, R x.val (p x).val) :
    ∃ p : X → X, Function.Involutive p ∧ ∀ x, R x (p x) := by
  classical
  choose f hf hr using h
  let e := (Equiv.sigmaFiberEquiv g).symm
  let q (u : (j : Y) × {x // g x = j}) : (j : Y) × {x // g x = j} := Sigma.mk u.1 (f u.1 u.2)
  have hq : Function.Involutive q := fun ⟨j,x⟩ => congrArg (Sigma.mk j) (hf j x)
  refine ⟨fun x => e.symm (q (e x)), fun x => ?_, fun x => hr _ ⟨x,rfl⟩⟩
  simp [hq (e x)]



private abbrev Ch {D C : Type} (c : D → C) (s : D → Bool) (k : C) :=
  {d : D // c d = k ∧ s d = true}

private abbrev Rest {D F : Type} (a : D → F) (s : D → Bool) (j : F) :=
  {d : D // a d = j ∧ s d = false}

private def clFiber {D C F : Type} (odd : F → Prop) (c : D → C) (a : D → F)
    (s : D → Bool) (k : C) :
    (Ch c s k ⊕ Bool) ≃ {x : Node D C F odd // group c a s x = .inl k} where
  toFun
    | .inl d => ⟨.inl d.val, by simp [group,d.property.1,d.property.2]⟩
    | .inr b => ⟨twin k b, rfl⟩
  invFun x := by
    rcases x with ⟨d | (⟨v,b⟩ | j),h⟩
    · exact .inl ⟨d, by cases e : s d <;> simp_all [group], by cases e : s d <;> simp_all [group]⟩
    · exact .inr b
    · cases h
  left_inv := by
    rintro (⟨d,h,e⟩ | b)
    · rfl
    · rfl
  right_inv := by
    rintro ⟨d | (⟨v,b⟩ | j),h⟩
    · rfl
    · cases h; rfl
    · cases h

private def faFiber {D C F : Type} (odd : F → Prop) (c : D → C) (a : D → F)
    (s : D → Bool) (j : F) :
    (Rest a s j ⊕ PLift (odd j)) ≃ {x : Node D C F odd // group c a s x = .inr j} where
  toFun
    | .inl d => ⟨.inl d.val, by simp [group,d.property.1,d.property.2]⟩
    | .inr b => ⟨.inr (.inr ⟨j,b.down⟩), rfl⟩
  invFun x := by
    rcases x with ⟨d | (⟨v,b⟩ | ⟨u,hu⟩),h⟩
    · exact .inl ⟨d, by cases e : s d <;> simp_all [group], by cases e : s d <;> simp_all [group]⟩
    · cases h
    · cases h; exact .inr ⟨hu⟩
  left_inv := by
    rintro (⟨d,h,e⟩ | ⟨b⟩)
    · rfl
    · rfl
  right_inv := by
    rintro ⟨d | (⟨v,b⟩ | ⟨u,hu⟩),h⟩
    · rfl
    · cases h
    · cases h; rfl

private abbrev isTwin {D C F : Type} {odd : F → Prop} (k : C) (x : Node D C F odd) :=
  ∃ b, x = twin k b

private theorem byEquiv {X Y : Type} (e : X ≃ Y) (p : X → X) (hp : Function.Involutive p)
    (R : Y → Y → Prop) (h : ∀ x, R (e x) (e (p x))) :
    ∃ q : Y → Y, Function.Involutive q ∧ ∀ y, R y (q y) := by
  refine ⟨fun y => e (p (e.symm y)), fun y => ?_, fun y => ?_⟩
  · simp [hp (e.symm y)]
  · simpa using h (e.symm y)

private theorem nearPair {D C F : Type} [Fintype D] [Fintype C] [Fintype F]
    (odd : F → Prop) (c : D → C) (a : D → F) (s : D → Bool) (k : C) [DecidableEq C]
    (hk : ∀ l, Nat.card (Ch c s l) = if l = k then 0 else 2)
    (hf : ∀ j, Odd (Nat.card (Rest a s j)) ↔ odd j) :
    ∃ p : Node D C F odd → Node D C F odd, Function.Involutive p ∧
    ∀ x, x ≠ p x ∧ (relation c a x (p x) ∨ (isTwin k x ∧ isTwin k (p x))) := by
  classical
  apply fiberPair (group (odd := odd) c a s) (fun x y => x ≠ y ∧ (relation c a x y ∨ isTwin k x ∧ isTwin k y))
  rintro (l | j)
  · let e := clFiber odd c a s l
    by_cases hl : l = k
    · subst l
      have he : IsEmpty (Ch c s k) := by
        constructor
        intro x
        have : Nonempty (Ch c s k) := ⟨x⟩
        have hpos : 0 < Nat.card (Ch c s k) := Nat.card_pos
        rw [hk] at hpos
        simp at hpos
      let p : Ch c s k ⊕ Bool → Ch c s k ⊕ Bool := Sum.map id (!·)
      apply byEquiv e p (fun x => by rcases x with x | b; exact he.false x |>.elim; cases b <;> rfl) (fun x y => x.val ≠ y.val ∧ (relation c a x.val y.val ∨ isTwin k x.val ∧ isTwin k y.val))
      rintro (x | b)
      · exact (he.false x).elim
      · exact ⟨(by cases b <;> intro h <;> cases h), Or.inr ⟨⟨b,rfl⟩,⟨!b,rfl⟩⟩⟩
    · let u : Ch c s l ≃ Bool := Fintype.equivOfCardEq (by simpa [hl,Nat.card_eq_fintype_card] using hk l)
      let p : Ch c s l ⊕ Bool → Ch c s l ⊕ Bool := Sum.elim (Sum.inr ∘ u) (Sum.inl ∘ u.symm)
      apply byEquiv e p (by rintro (x | b) <;> simp [p]) (fun x y => x.val ≠ y.val ∧ (relation c a x.val y.val ∨ isTwin k x.val ∧ isTwin k y.val))
      rintro (x | b)
      · exact ⟨(by intro h; cases h), Or.inl x.property.1⟩
      · exact ⟨(by intro h; cases h), Or.inl (u.symm b).property.1.symm⟩
  · let e := faFiber odd c a s j
    have hc := hf j
    have he : Even (Fintype.card (Rest a s j ⊕ PLift (odd j))) := by
      rw [Fintype.card_sum]
      rw [Nat.card_eq_fintype_card] at hc
      by_cases h : odd j
      · let _ : Unique (PLift (odd j)) := ⟨⟨⟨h⟩⟩, fun _ => rfl⟩
        simp [hc.mpr h]
      · let _ : IsEmpty (PLift (odd j)) := ⟨fun x => h x.down⟩
        simpa using Nat.not_odd_iff_even.mp (fun t => h (hc.mp t))
    obtain ⟨p,hp,hn⟩ := buddy he
    apply byEquiv e p hp (fun x y => x.val ≠ y.val ∧ (relation c a x.val y.val ∨ isTwin k x.val ∧ isTwin k y.val))
    intro x
    have ne : (e x).val ≠ (e (p x)).val := fun h => hn x (e.injective (Subtype.ext h)).symm
    refine ⟨ne,Or.inl ?_⟩
    generalize hh : p x = y at *
    rcases x with x | x <;> rcases y with y | y
    · exact x.property.1.trans y.property.1.symm
    · exact x.property.1
    · exact y.property.1.symm
    · exact (ne rfl).elim



private theorem fromMatch {D C F : Type} [Fintype D] [Fintype C] [Fintype F]
    (odd : F → Prop) (c : D → C) (a : D → F)
    (hm : ∃ M : (graph odd c a).Subgraph, M.IsPerfectMatching) :
    ∃ s : D → Bool, (∀ k, Nat.card (Ch c s k) = 2) ∧
      ∀ j, Odd (Nat.card (Rest a s j)) ↔ odd j := by
  classical
  obtain ⟨M,hM⟩ := hm
  let p (x) := Classical.choose ((hM.1 (hM.2 x)).exists)
  have hp (x) : M.Adj x (p x) := Classical.choose_spec ((hM.1 (hM.2 x)).exists)
  have hi (x) : p (p x) = x := hM.1.eq_of_adj_left (hp _) (hp x).symm
  have hr (x) := (M.adj_sub (hp x)).2
  let s (d : D) := decide (isTwin (c d) (p (.inl d)))
  refine ⟨s, ?_, ?_⟩
  · intro k
    have tgt (b : Bool) : ∃ d, p (twin k b) = .inl d ∧ c d = k := by
      have h := hr (twin k b)
      rcases e : p (twin k b) with d | (u | j) <;> rw [e] at h
      · exact ⟨d,rfl,h.symm⟩
      · cases h
      · cases h
    choose d hd hc using tgt
    let f (b : Bool) : Ch c s k :=
      ⟨d b,hc b, by simp only [s,decide_eq_true_eq]; exact ⟨b, by rw [← hd,hi,hc]⟩⟩
    have hf : Function.Bijective f := by
      constructor
      · intro b b' hh
        have h := congrArg (fun x : Ch c s k => Sum.inl x.val : Ch c s k → Node D C F odd) hh
        change Sum.inl (d b) = Sum.inl (d b') at h
        rw [← hd, ← hd] at h
        have e := congrArg p h
        simp only [hi] at e
        simpa [twin] using e
      · rintro ⟨z,hz,hs⟩
        obtain ⟨b,hb⟩ : isTwin (c z) (p (.inl z)) := by simpa [s] using hs
        refine ⟨b,Subtype.ext ?_⟩
        have hh := congrArg p hb
        rw [hi,hz,hd] at hh
        exact (Sum.inl.inj hh).symm
    exact (Nat.card_congr (Equiv.ofBijective f hf)).symm.trans (by simp)
  · intro j
    let W := {x : Node D C F odd // group c a s x = .inr j}
    have closed (x : W) : group c a s (p x.val) = .inr j := by
      obtain ⟨x | (⟨k,b⟩ | ⟨l,hl⟩),hx⟩ := x
      · have h := hr (.inl x)
        cases hsel : s x <;> simp [group,hsel] at hx
        rcases e : p (.inl x) with y | (⟨k,b⟩ | ⟨l,hl⟩) <;> rw [e] at h
        · have eqn : p (.inl y) = .inl x := e ▸ hi (.inl x)
          simp [group,s,eqn,isTwin,twin,← hx,show a x = a y from h]
        · have hy : s x = true := by simpa only [s,decide_eq_true_eq] using
                                        (show isTwin (c x) (p (.inl x)) from ⟨b,by rw [e,h]; rfl⟩)
          simp_all
        · exact congrArg Sum.inr ((show a x = l from h).symm.trans hx)
      · cases hx
      · cases hx
        have h := hr (.inr (.inr ⟨l,hl⟩))
        rcases e : p (.inr (.inr ⟨l,hl⟩)) with y | (k | u) <;> rw [e] at h
        · have eqn : p (.inl y) = .inr (.inr ⟨l,hl⟩) := e ▸ hi _
          simp [group,s,eqn,isTwin,twin,show a y = l from h.symm]
        · cases h
        · cases h
    let q (x : W) : W := ⟨p x.val,closed x⟩
    have he := match_even q (fun x => Subtype.ext (hi x.val)) (fun x h =>
      (M.adj_sub (hp x.val)).1 (congrArg Subtype.val h).symm)
    rw [← Fintype.card_congr (faFiber odd c a s j), Fintype.card_sum] at he
    rw [Nat.card_eq_fintype_card]
    by_cases h : odd j
    · let _ : Unique (PLift (odd j)) := ⟨⟨⟨h⟩⟩, fun _ => rfl⟩
      simp only [Fintype.card_unique] at he
      exact iff_of_true (by rw [Nat.odd_iff]; rw [Nat.even_iff] at he; omega) h
    · let _ : IsEmpty (PLift (odd j)) := ⟨fun x => h x.down⟩
      simp only [Fintype.card_of_isEmpty,Nat.add_zero] at he
      exact iff_of_false (Nat.not_odd_iff_even.mpr he) h



private theorem deficient {D C F : Type} [Fintype D] [Fintype C] [Fintype F]
    (odd : F → Prop) (c : D → C) (a : D → F)
    (bad : ¬ ∃ M : (graph odd c a).Subgraph, M.IsPerfectMatching)
    (near : ∀ k, ∃ p : Node D C F odd → Node D C F odd, Function.Involutive p ∧
      ∀ x, x ≠ p x ∧ (relation c a x (p x) ∨ (isTwin k x ∧ isTwin k (p x)))) :
    Fintype.card D < 2 * Fintype.card C + Nat.card {j : F // odd j} := by
  classical
  let G := graph odd c a
  obtain ⟨S,hS⟩ : ∃ S, G.IsTutteViolator S := by
    by_contra! h
    exact bad (SimpleGraph.tutte.mpr h)
  have incl (d : D) : Sum.inl d ∈ S := by
    by_contra hd
    obtain ⟨p,hi,hp⟩ := near (c d)
    apply barrier_count S p hi (fun x => (hp x).1.symm) _ hS
    intro x hx hy
    rcases (hp x).2 with h | ⟨⟨b,hb⟩,⟨b',hb'⟩⟩
    · exact adj_component hx hy ⟨(hp x).1,h⟩
    · have h₁ : G.Adj x (.inl d) := by rw [hb]; exact ⟨by simp [twin],rfl⟩
      have h₂ : G.Adj (p x) (.inl d) := by rw [hb']; exact ⟨by simp [twin],rfl⟩
      exact (adj_component hx hd h₁).trans (adj_component hy hd h₂).symm
  let H := remG G S
  have rep (z : H.oddComponents) :
      ∃ r : (C × Bool) ⊕ {j : F // odd j}, ∃ h : Sum.inr r ∉ S,
        H.connectedComponentMk (outV (Sum.inr r) h) = z.val := by
    induction z.val using SimpleGraph.ConnectedComponent.ind with
    | h x =>
      obtain ⟨d | r,hx⟩ := x
      · exact (hx.2 (incl d)).elim
      · exact ⟨r,hx.2,rfl⟩
  choose r hr he using rep
  have inj : Function.Injective r := by
    intro x y hxy
    apply Subtype.ext
    rw [← he x,← he y]
    congr 1
    exact Subtype.ext (congrArg Sum.inr hxy)
  have ub := Nat.card_le_card_of_injective r inj
  have lb := Nat.card_le_card_of_injective (fun d : D => (⟨.inl d,incl d⟩ : S))
    (fun _ _ h => Sum.inl.inj (congrArg Subtype.val h))
  change Nat.card S < Nat.card H.oddComponents at hS
  have lt := lt_of_le_of_lt lb (lt_of_lt_of_le hS ub)
  simpa [Nat.card_eq_fintype_card,mul_comm] using lt

private theorem tally {D C F : Type} [Fintype D] [Fintype C] [Fintype F]
    (c : D → C) (a : D → F) (s : D → Bool) :
    Nat.card D = (∑ k, Nat.card (Ch c s k)) + ∑ j, Nat.card (Rest a s j) := by
  classical
  let g (d : D) : C ⊕ F := if s d then .inl (c d) else .inr (a d)
  have ec (k : C) : {d // g d = .inl k} ≃ Ch c s k :=
    Equiv.subtypeEquivRight (fun d => by cases h : s d <;> simp [g,h])
  have ef (j : F) : {d // g d = .inr j} ≃ Rest a s j :=
    Equiv.subtypeEquivRight (fun d => by cases h : s d <;> simp [g,h])
  have h := Nat.card_congr (Equiv.sigmaFiberEquiv g)
  rw [Nat.card_sigma] at h
  rw [← h,Fintype.sum_sum_type]
  simp_rw [Nat.card_congr (ec _),Nat.card_congr (ef _)]

private theorem criteria {D C F : Type} [Fintype D] [Fintype C] [Fintype F] [DecidableEq C]
    (odd : F → Prop) (c : D → C) (a : D → F) (onto : Function.Surjective a)
    (bad : ¬ ∃ s : D → Bool, (∀ k, Nat.card (Ch c s k) = 2) ∧
      ∀ j, Odd (Nat.card (Rest a s j)) ↔ odd j)
    (near : ∀ k : C, ∃ s : D → Bool,
      (∀ l, Nat.card (Ch c s l) = if l = k then 0 else 2) ∧
      (∀ j, Odd (Nat.card (Rest a s j)) ↔ odd j)) (k₀ : C) :
    (∀ j, odd j) ∧ Fintype.card D + 2 = 2 * Fintype.card C + Fintype.card F := by
  classical
  have hlt := deficient odd c a (fun h => bad (fromMatch odd c a h)) (fun k => by
    obtain ⟨s,hs,hf⟩ := near k
    exact nearPair odd c a s k hs hf)
  let w (j : F) : ℕ := if odd j then 1 else 0
  have hw : (∑ j, w j) = Nat.card {j // odd j} := by simp [w,Finset.sum_boole,Nat.card_eq_fintype_card,Fintype.card_subtype]
  have tight (k : C) (s : D → Bool)
      (hc : ∀ l, Nat.card (Ch c s l) = if l = k then 0 else 2)
      (hf : ∀ j, Odd (Nat.card (Rest a s j)) ↔ odd j) :
      ∀ j, Nat.card (Rest a s j) = w j := by
    have ht := tally c a s
    have cs : (∑ l, Nat.card (Ch c s l)) + 2 = 2 * Fintype.card C := by
      have h (l) : Nat.card (Ch c s l) + (if l = k then 2 else 0) = 2 := by rw [hc]; split <;> omega
      have eqn := Finset.sum_congr (s₁ := Finset.univ) rfl (fun l _ => h l)
      simpa [Finset.sum_add_distrib,mul_comm] using eqn
    have lo (j) : w j ≤ Nat.card (Rest a s j) := by
      by_cases h : odd j
      · have := Nat.odd_iff.mp ((hf j).mpr h)
        unfold w
        simp only [h,ite_true]
        omega
      · simp [w,h]
    intro j
    by_contra hn
    have gap : w j + 2 ≤ Nat.card (Rest a s j) := by
      have hh := hf j
      rw [Nat.odd_iff] at hh
      by_cases h : odd j
      · have hmod := hh.mpr h
        simp only [w,h,ite_true] at hn ⊢
        omega
      · have hmod := mt hh.mp h
        simp only [w,h,ite_false] at hn ⊢
        omega
    have hh := Finset.sum_le_sum (s := Finset.univ) (f := fun u => w u + if u = j then 2 else 0)
      (g := fun u => Nat.card (Rest a s u)) (by intro u _; by_cases h : u = j <;> simp_all)
    rw [Finset.sum_add_distrib,hw] at hh
    simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true] at hh
    rw [Nat.card_eq_fintype_card] at ht
    omega
  have allOdd (j) : odd j := by
    obtain ⟨d,rfl⟩ := onto j
    obtain ⟨s,hs,hf⟩ := near (c d)
    have hz := hs (c d)
    simp only [ite_true,eq_self] at hz
    have hsd : s d = false := by
      cases h : s d
      · rfl
      · have : Nonempty (Ch c s (c d)) := ⟨⟨d,rfl,h⟩⟩
        exact (Nat.ne_of_gt Nat.card_pos hz).elim
    have : Nonempty (Rest a s (a d)) := ⟨⟨d,rfl,hsd⟩⟩
    have pos : 0 < Nat.card (Rest a s (a d)) := Nat.card_pos
    rw [tight _ _ hs hf] at pos
    by_contra h
    simp [w,h] at pos
  refine ⟨allOdd,?_⟩
  obtain ⟨s,hs,hf⟩ := near k₀
  have ht := tally c a s
  have w1 (j) : w j = 1 := by simp [w,allOdd j]
  simp_rw [tight _ _ hs hf,w1] at ht
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,Nat.card_eq_fintype_card] at ht
  have hs' (l) : Nat.card (Ch c s l) + (if l = k₀ then 2 else 0) = 2 := by rw [hs]; split <;> omega
  have eqn := Finset.sum_congr (s₁ := Finset.univ) rfl (fun l _ => hs' l)
  simp [Finset.sum_add_distrib,Nat.card_eq_fintype_card] at eqn
  omega



private def bit (s : Bool) : K := if s then 1 else 0

private theorem at_cl {D C F : Type} [Fintype D] [DecidableEq C] [DecidableEq F]
    (c : D → C) (a : D → F) (x : D → K) (k : C) :
    (boundary (Sum.inl ∘ c) (Sum.inr ∘ a)).transpose.mulVec x (.inl k) =
      ∑ d, if c d = k then x d else 0 := by
  simp [Matrix.mulVec, dotProduct, Matrix.transpose, boundary,ite_mul]

private theorem at_fa {D C F : Type} [Fintype D] [DecidableEq C] [DecidableEq F]
    (c : D → C) (a : D → F) (x : D → K) (j : F) :
    (boundary (Sum.inl ∘ c) (Sum.inr ∘ a)).transpose.mulVec x (.inr j) =
      ∑ d, if a d = j then x d else 0 := by
  simp [Matrix.mulVec, dotProduct, Matrix.transpose, boundary,ite_mul]

private theorem ch_sum {D C : Type} [Fintype D] [DecidableEq C]
    (c : D → C) (s : D → Bool) (k : C) :
    (Nat.card (Ch c s k) : K) = ∑ d, if c d = k then bit (s d) else 0 := by
  classical
  simp only [Nat.card_eq_fintype_card,Fintype.card_subtype,bit,← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro d _
  by_cases h : c d = k <;> simp [h]

private theorem rest_sum {D F : Type} [Fintype D] [DecidableEq F]
    (a : D → F) (s : D → Bool) (j : F) :
    (Nat.card (Rest a s j) : K) = ∑ d, if a d = j then bit (!(s d)) else 0 := by
  classical
  simp only [Nat.card_eq_fintype_card,Fintype.card_subtype,bit,← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro d _
  by_cases h : a d = j <;> simp [h]

private def mask {D V : Type} (v : D → V) (r : D → D) (sign : D → K) (x : V → K) (d : D) :
    Bool := decide (x (v d) + sign d ≠ x (v (r d)) + sign (r d))

private theorem mask_bit {D V : Type} (v : D → V) (r : D → D) (sign : D → K) (x : V → K) (d : D) :
    bit (mask v r sign x d) = x (v d) + x (v (r d)) + (sign d + sign (r d)) := by
  have h (u w b e : K) : bit (decide (u + b ≠ w + e)) = u + w + (b + e) := by
    revert u w b e
    decide
  exact h _ _ _ _

private theorem bit_inj : Function.Injective bit := by decide

private theorem parity_same (m n : ℕ) : ((m : K) = n) ↔ (Odd m ↔ Odd n) := by
  rw [ZMod.natCast_eq_natCast_iff]
  change (m % 2 = n % 2) ↔ _
  simp only [Nat.odd_iff]
  omega

private theorem fiber_cycle {C : Type} [Fintype C] [DecidableEq C] (l : C → ℕ)
    (x : ((k : C) × Fin (l k)) → K) (k : C) :
    (∑ d, if d.1 = k then x d + x ⟨d.1,finRotate _ d.2⟩ else 0) = 0 := by
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [Finset.sum_add_distrib,Equiv.sum_comp (finRotate _) (fun p => x ⟨k,p⟩)]
  exact CharTwo.add_self_eq_zero _

private theorem cyclic_const {n : ℕ} (h : 0 < n) (f : Fin n → K)
    (hf : ∀ p, f p = f (finRotate n p)) (p : Fin n) : f p = f ⟨0,h⟩ := by
  obtain ⟨p,hp⟩ := p
  induction p with
  | zero => rfl
  | succ p ih =>
    have hp' : p < n := by omega
    have he : finRotate n ⟨p,hp'⟩ = ⟨p+1,hp⟩ := by
      apply Fin.ext
      cases n with
      | zero => omega
      | succ n => simp [finRotate_apply,Fin.val_add,Nat.mod_eq_of_lt hp]
    rw [← he,← hf]
    exact ih hp'

private theorem ch_rot {n : ℕ} (hn : n = 2 ∨ n = 3) (f : Fin n → K) :
    Nat.card {p : Fin n // f p ≠ f (finRotate n p)} =
      if (∃ p q, f p ≠ f q) then 2 else 0 := by
  rcases hn with rfl | rfl
  all_goals
    rw [Nat.card_eq_fintype_card]
    revert f
    decide



private abbrev Darts {T : Type} (l : T → ℕ) := (k : T) × Fin (l k)

private def rot {T : Type} {l : T → ℕ} (d : Darts l) : Darts l := ⟨d.1,finRotate _ d.2⟩

private theorem along_faces {C F V : Type} [Fintype C] [Fintype F] [DecidableEq F]
    {l : C → ℕ} {h : F → ℕ} (e : Darts h ≃ Darts l) (v : Darts l → V)
    (follow : ∀ t, v (rot (e t)) = v (e (rot t))) (x : V → K) (j : F) :
    (∑ d, if (e.symm d).1 = j then x (v d) + x (v (rot d)) else 0) = 0 := by
  rw [← e.sum_comp]
  simp only [Equiv.symm_apply_apply,follow]
  exact fiber_cycle h (fun t => x (v (e t))) j

private theorem perClause {C V : Type} [Fintype C] {l : C → ℕ} (hl : ∀ k, l k = 2 ∨ l k = 3)
    (v : Darts l → V) (sign : Darts l → K) (x : V → K) (k : C) :
    Nat.card (Ch Sigma.fst (mask v rot sign x) k) =
      if (∃ p q : Fin (l k), x (v ⟨k,p⟩) + sign ⟨k,p⟩ ≠ x (v ⟨k,q⟩) + sign ⟨k,q⟩) then 2 else 0 := by
  classical
  let f (p : Fin (l k)) := x (v ⟨k,p⟩) + sign ⟨k,p⟩
  let u : {p // f p ≠ f (finRotate _ p)} ≃ Ch Sigma.fst (mask v rot sign x) k :=
    { toFun := fun p => ⟨⟨k,p.val⟩,rfl,decide_eq_true p.property⟩
      invFun := fun ⟨⟨k',p⟩,he,hp⟩ => by subst k; exact ⟨p,of_decide_eq_true hp⟩
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨k',p⟩,he,hp⟩ => by cases he; rfl }
  rw [← Nat.card_congr u]
  exact ch_rot (hl k) f

private theorem sum_mix {D T : Type} [Fintype D] [DecidableEq T] (a : D → T) (j : T)
    (x y : D → K) :
    (∑ d, if a d = j then x d + y d else 0) =
    (∑ d, if a d = j then x d else 0) + ∑ d, if a d = j then y d else 0 := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  split <;> simp

private theorem neg_mix (u v : Bool) : bit (!u) + bit (!v) = bit u + bit v := by
  cases u <;> cases v <;> decide

private theorem xor_zero (u v : K) : u + v = 0 ↔ u = v := by revert u v; decide

private theorem plane {C F V : Type} [Fintype C] [Fintype F] [Fintype V]
    [DecidableEq C] [DecidableEq F] [DecidableEq V]
    {l : C → ℕ} {h : F → ℕ} (hl : ∀ k, l k = 2 ∨ l k = 3)
    (hh : ∀ j, 0 < h j) (e : Darts h ≃ Darts l) (v : Darts l → V)
    (sg : Darts l → K) (follow : ∀ t, v (rot (e t)) = v (e (rot t)))
    (root : V) (k₀ : C)
    (hv : ∀ x : V → K, (∀ d, x (v d) = x (v (rot d))) → ∀ w, x w = x root)
    (hb : ∀ x : C ⊕ F → K, (∀ d : Darts l, x (.inl d.1) = x (.inr (e.symm d).1)) →
      ∀ w, x w = x (.inl k₀))
    (he : Fintype.card V + Fintype.card (C ⊕ F) = Fintype.card (Darts l) + 2)
    (bad : ¬ ∃ x : V → K, ∀ k, ∃ p q : Fin (l k),
      x (v ⟨k,p⟩) + sg ⟨k,p⟩ ≠ x (v ⟨k,q⟩) + sg ⟨k,q⟩)
    (near : ∀ k : C, ∃ x : V → K, ∀ j, j ≠ k → ∃ p q : Fin (l j),
      x (v ⟨j,p⟩) + sg ⟨j,p⟩ ≠ x (v ⟨j,q⟩) + sg ⟨j,q⟩) :
    Fintype.card V = Fintype.card C ∧
    ∀ j, Odd (Nat.card (Rest (fun d => (e.symm d).1) (mask v rot sg 0) j)) := by
  classical
  let a (d : Darts l) := (e.symm d).1
  let c : Darts l → C := Sigma.fst
  let s₀ := mask v rot sg 0
  let odd (j : F) := Odd (Nat.card (Rest a s₀ j))
  let B := boundary (Sum.inl ∘ c) (Sum.inr ∘ a)
  have base (d) : bit (s₀ d) = sg d + sg (rot d) := by simp [s₀,mask_bit]
  have fc (x : V → K) (j : F) := along_faces e v follow x j
  have part (s : Darts l → Bool) (j : F) :
      (Odd (Nat.card (Rest a s j)) ↔ odd j) ↔
      (∑ d, if a d = j then bit (s d) + bit (s₀ d) else 0) = 0 := by
    rw [← parity_same,← xor_zero,rest_sum,rest_sum,← sum_mix]
    simp only [neg_mix]
  have every (x : V → K) (j : F) : Odd (Nat.card (Rest a (mask v rot sg x) j)) ↔ odd j := by
    rw [part]
    simp only [mask_bit,base,add_assoc,CharTwo.add_self_eq_zero,add_zero]
    exact fc x j
  have hc (x : V → K) : B.transpose.mulVec ((boundary v (v ∘ rot)).mulVec x) = 0 := by
    funext u
    rcases u with k | j
    · simpa only [B,at_cl,b_apply,Function.comp_apply,c,rot,Pi.zero_apply] using fiber_cycle l (x ∘ v) k
    · simpa only [B,at_fa,b_apply,Function.comp_apply,a,Pi.zero_apply] using fc x j
  have no : ¬ ∃ s : Darts l → Bool, (∀ k, Nat.card (Ch c s k) = 2) ∧
      ∀ j, Odd (Nat.card (Rest a s j)) ↔ odd j := by
    rintro ⟨s,hs,hf⟩
    let y d := bit (s d) + bit (s₀ d)
    have hy : B.transpose.mulVec y = 0 := by
      funext u
      rcases u with k | j
      · change B.transpose.mulVec y (.inl k) = 0
        rw [at_cl,sum_mix,← ch_sum,hs]
        simp only [base]
        simp only [c,rot]
        rw [fiber_cycle l sg k]
        decide
      · exact (at_fa c a y j).trans ((part s j).mp (hf j))
    obtain ⟨x,hx⟩ := exact_of_counts v (v ∘ rot) (Sum.inl ∘ c) (Sum.inr ∘ a) root
      (.inl k₀) hv hb he hc y hy
    have eqs : mask v rot sg x = s := by
      funext d
      apply bit_inj
      have hd := congrFun hx d
      rw [b_apply] at hd
      rw [mask_bit]
      change x (v d) + x (v (rot d)) = bit (s d) + bit (s₀ d) at hd
      rw [hd,base,add_assoc,CharTwo.add_self_eq_zero,add_zero]
    apply bad
    refine ⟨x,fun k => ?_⟩
    have ht := perClause hl v sg x k
    rw [eqs,hs] at ht
    split at ht <;> simp_all
  have nrel (k : C) : ∃ s : Darts l → Bool,
      (∀ j, Nat.card (Ch c s j) = if j = k then 0 else 2) ∧
      ∀ j, Odd (Nat.card (Rest a s j)) ↔ odd j := by
    obtain ⟨x,hx⟩ := near k
    refine ⟨mask v rot sg x,fun j => ?_,every x⟩
    rw [perClause hl]
    by_cases h : j = k
    · subst j
      have hn : ¬ ∃ p q : Fin (l k), x (v ⟨k,p⟩) + sg ⟨k,p⟩ ≠ x (v ⟨k,q⟩) + sg ⟨k,q⟩ := by
        intro yes
        exact bad ⟨x,fun j => by by_cases h : j = k; subst j; exact yes; exact hx j h⟩
      simp [hn]
    · simp [h,hx j h]
  have onto : Function.Surjective a := fun j => ⟨e ⟨j,⟨0,hh j⟩⟩,by simp [a]⟩
  obtain ⟨ho,hn⟩ := criteria odd c a onto no nrel k₀
  rw [Fintype.card_sum] at he
  exact ⟨by omega,ho⟩



private theorem dual_conn {C F V : Type} {l : C → ℕ} {h : F → ℕ} (e : Darts h ≃ Darts l)
    (v : Darts l → V) (onto : Function.Surjective v) (lc : ∀ k, 0 < l k) (lf : ∀ j, 0 < h j)
    (root : V) (k₀ : C)
    (hv : ∀ x : V → K, (∀ d, x (v d) = x (v (rot d))) → ∀ w, x w = x root)
    (occ : ∀ g : Darts l → K, (∀ t, g (rot (e t)) = g (e (rot t))) →
      ∀ d d', v d = v d' → g d = g d')
    (x : C ⊕ F → K) (hx : ∀ d : Darts l, x (.inl d.1) = x (.inr (e.symm d).1))
    (w : C ⊕ F) : x w = x (.inl k₀) := by
  classical
  let g (d : Darts l) := x (.inl d.1)
  have faceLabel (t : Darts h) : g (e t) = x (.inr t.1) := by simpa [g] using hx (e t)
  have step (t : Darts h) : g (rot (e t)) = g (e (rot t)) := by
    change g (e t) = g (e (rot t))
    exact (faceLabel t).trans (faceLabel (rot t)).symm
  let f (u : V) := g (Classical.choose (onto u))
  have fv (d : Darts l) : f (v d) = g d := occ g step _ _ (Classical.choose_spec (onto _))
  have hc := hv f (fun d => (fv d).trans (fv (rot d)).symm)
  have one (k : C) : x (.inl k) = f root :=
    (fv ⟨k,⟨0,lc k⟩⟩).symm.trans (hc _)
  apply Eq.trans _ (one k₀).symm
  rcases w with k | j
  · exact one k
  · exact (faceLabel ⟨j,⟨0,lf j⟩⟩).symm.trans (one _)

private def truth (x : K) : Bool := decide (x ≠ 0)

private theorem bit_truth (x : K) : bit (truth x) = x := by revert x; decide

private theorem bit_xor (u v : Bool) : bit (u != v) = bit u + bit v := by cases u <;> cases v <;> decide

private theorem rot_val {n : ℕ} (p : Fin n) : (finRotate n p).val = (p.val + 1) % n := by
  cases n with
  | zero => exact p.elim0
  | succ n => simp [finRotate_apply,Fin.val_add]

private theorem sameCount {C F V : Type} [Fintype C] [Fintype F] {l : C → ℕ} {h : F → ℕ}
    (e : Darts h ≃ Darts l) (v : Darts l → V) (sg : Darts l → K) (j : F) :
    Nat.card (Rest (fun d => (e.symm d).1) (mask v rot sg 0) j) =
      ∑ t : Fin (h j), if sg (e ⟨j,t⟩) = sg (rot (e ⟨j,t⟩)) then 1 else 0 := by
  classical
  have count : Nat.card (Rest (fun d => (e.symm d).1) (mask v rot sg 0) j) =
      ∑ d, if (e.symm d).1 = j ∧ mask v rot sg 0 d = false then 1 else 0 := by
    simp [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.sum_boole]
  rw [count,← e.sum_comp]
  simp only [Equiv.symm_apply_apply,mask,Pi.zero_apply,zero_add,decide_eq_false_iff_not,not_not]
  rw [Fintype.sum_sigma]
  have piece (k : F) (t : Fin (h k)) :
      (if k = j ∧ sg (e ⟨k,t⟩) = sg (rot (e ⟨k,t⟩)) then (1 : ℕ) else 0) =
      if k = j then (if sg (e ⟨k,t⟩) = sg (rot (e ⟨k,t⟩)) then 1 else 0) else 0 := by
    by_cases hh : k = j <;> simp [hh]
  simp only [piece,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

private def liftFin {n : ℕ} {X : Type} (f : Fin n → X) (z : X) (i : ℕ) :=
  if h : i < n then f ⟨i,h⟩ else z

private theorem lift_at {n : ℕ} {X : Type} (f : Fin n → X) (z : X) {i : ℕ} (h : i < n) :
    liftFin f z i = f ⟨i,h⟩ := by simp [liftFin,h]

private theorem test_sign (i j : ℕ) : bit (i % 2 == 1) = bit (j % 2 == 1) ↔ i % 2 = j % 2 := by
  rw [bit_inj.eq_iff]
  have hi := Nat.mod_lt i (by decide : 0 < 2)
  have hj := Nat.mod_lt j (by decide : 0 < 2)
  by_cases h : i % 2 = 1 <;> by_cases h' : j % 2 = 1 <;> simp_all


end PEqualNP.Outside.L_lib_25810

theorem PEqualNP.Outside.L_lib_25810 : ∀ (Cl : List (List ℕ)) (n : ℕ) (Fa : List (List (List ℕ))),
  let m : ℕ := Cl.length
  let len : ℕ → ℕ := fun c => (Cl.getD c []).length
  let lit : ℕ → ℕ → ℕ := fun c p => (Cl.getD c []).getD p 0
  let nae : (ℕ → Bool) → ℕ → Prop := fun A c =>
    ∃ p : ℕ, p < len c ∧ ∃ q : ℕ, q < len c ∧
      (A (lit c p / 2) != (lit c p % 2 == 1)) ≠ (A (lit c q / 2) != (lit c q % 2 == 1))
  let fl : ℕ → ℕ := fun a => (Fa.getD a []).length
  let fk : ℕ → ℕ → ℕ := fun a t => ((Fa.getD a []).getD t []).getD 0 0
  let fi : ℕ → ℕ → ℕ := fun a t => ((Fa.getD a []).getD t []).getD 1 0
  let fj : ℕ → ℕ → ℕ := fun a t => ((Fa.getD a []).getD t []).getD 2 0
  let nx : ℕ → ℕ → ℕ := fun a t => (t + 1) % fl a
  let same : ℕ → ℕ := fun a =>
    ∑ t ∈ Finset.range (fl a), (if lit (fk a t) (fi a t) % 2 = lit (fk a t) (fj a t) % 2 then (1 : ℕ) else 0)
  (∀ c : ℕ, c < m → ((len c = 2 ∨ len c = 3) ∧
     (∀ p : ℕ, p < len c → (lit c p / 2 < n ∧ (∀ q : ℕ, q < p → lit c q / 2 ≠ lit c p / 2))))) →
  (∀ v : ℕ, v < n → ∃ c : ℕ, c < m ∧ ∃ p : ℕ, p < len c ∧ lit c p / 2 = v) →
  (∀ a : ℕ, a < Fa.length → (0 < fl a ∧ (∀ t : ℕ, t < fl a →
     (fk a t < m ∧ fi a t < len (fk a t) ∧ fj a t = (fi a t + 1) % len (fk a t) ∧
      lit (fk a t) (fj a t) / 2 = lit (fk a (nx a t)) (fi a (nx a t)) / 2)))) →
  (∀ c : ℕ, c < m → ∀ p : ℕ, p < len c → ∃ a : ℕ, a < Fa.length ∧ ∃ t : ℕ, t < fl a ∧ fk a t = c ∧ fi a t = p) →
  (∀ a : ℕ, a < Fa.length → ∀ t : ℕ, t < fl a → ∀ b : ℕ, b < Fa.length → ∀ s : ℕ, s < fl b →
     fk a t = fk b s → fi a t = fi b s → (a = b ∧ t = s)) →
  (∀ g : ℕ → ℕ → Bool,
     (∀ a : ℕ, a < Fa.length → ∀ t : ℕ, t < fl a → g (fk a t) (fj a t) = g (fk a (nx a t)) (fi a (nx a t))) →
     ∀ c : ℕ, c < m → ∀ p : ℕ, p < len c → ∀ d : ℕ, d < m → ∀ q : ℕ, q < len d →
       lit c p / 2 = lit d q / 2 → g c p = g d q) →
  (∀ f : ℕ → Bool,
     (∀ c : ℕ, c < m → ∀ p : ℕ, p < len c → f (lit c p / 2) = f (lit c 0 / 2)) →
     ∀ v : ℕ, v < n → f v = f 0) →
  (m + n + Fa.length = (∑ c ∈ Finset.range m, len c) + 2) →
  (¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < m → nae A c) →
  (∀ c : ℕ, c < m → ∃ A : ℕ → Bool, ∀ d : ℕ, d < m → d ≠ c → nae A d) →
  (∑ c ∈ Finset.range m, (if len c = 3 then (1 : ℕ) else 0)) <
    (∑ a ∈ Finset.range Fa.length, (if same a % 2 = 1 then (1 : ℕ) else 0)) := by
  exact open PEqualNP.Outside.L_lib_25810 in by
    classical
    intro Cl n Fa m len lit nae fl fk fi fj nx same hl hv hf cover uniq occ conn euler bad near
    have hm : 0 < m := by
      by_contra! h
      exact bad ⟨fun _ => false,fun _ hc => by omega⟩
    let C := Fin m
    let F := Fin Fa.length
    let V := Fin n
    let l (k : C) := len k.val
    let h (j : F) := fl j.val
    have deg (k : C) : l k = 2 ∨ l k = 3 := (hl k k.isLt).1
    have lc (k : C) : 0 < l k := by rcases deg k with hh | hh <;> omega
    have lf (j : F) : 0 < h j := (hf j j.isLt).1
    let k₀ : C := ⟨0,hm⟩
    have valid (k : C) (p : Fin (l k)) : lit k.val p.val / 2 < n := ((hl k k.isLt).2 p p.isLt).1
    let v (d : Darts l) : V := ⟨lit d.1.val d.2.val / 2,valid _ _⟩
    have hn : 0 < n := Nat.zero_lt_of_lt (valid k₀ ⟨0,lc k₀⟩)
    let root : V := ⟨0,hn⟩
    let sg (d : Darts l) := bit (lit d.1.val d.2.val % 2 == 1)
    have onto : Function.Surjective v := by
      intro u
      obtain ⟨k,hk,p,hp,he⟩ := hv u.val u.isLt
      exact ⟨⟨⟨k,hk⟩,⟨p,hp⟩⟩,Fin.ext he⟩
    let dst (t : Darts h) : Darts l :=
      ⟨⟨fk t.1.val t.2.val,((hf _ t.1.isLt).2 _ t.2.isLt).1⟩,
       ⟨fi t.1.val t.2.val,((hf _ t.1.isLt).2 _ t.2.isLt).2.1⟩⟩
    have bij : Function.Bijective dst := by
      constructor
      · rintro ⟨⟨a,ha⟩,⟨t,ht⟩⟩ ⟨⟨b,hb⟩,⟨s,hs⟩⟩ eqn
        have h₁ := congrArg (fun d : Darts l => d.1.val) eqn
        have h₂ := congrArg (fun d : Darts l => d.2.val) eqn
        obtain ⟨rfl,rfl⟩ := uniq a ha t ht b hb s hs h₁ h₂
        rfl
      · rintro ⟨⟨k,hk⟩,⟨p,hp⟩⟩
        obtain ⟨a,ha,t,ht,hk',hp'⟩ := cover k hk p hp
        subst k
        subst p
        exact ⟨⟨⟨a,ha⟩,⟨t,ht⟩⟩,rfl⟩
    let e := Equiv.ofBijective dst bij
    have endpos (t : Darts h) : (rot (e t)).2.val = fj t.1.val t.2.val :=
      (rot_val (dst t).2).trans ((hf _ t.1.isLt).2 _ t.2.isLt).2.2.1.symm
    have nextpos (t : Darts h) : (rot t).2.val = nx t.1.val t.2.val := rot_val _
    have follow (t : Darts h) : v (rot (e t)) = v (e (rot t)) := by
      apply Fin.ext
      change lit (fk t.1.val t.2.val) (rot (e t)).2.val / 2 =
        lit (fk t.1.val (rot t).2.val) (fi t.1.val (rot t).2.val) / 2
      rw [endpos,nextpos]
      exact ((hf _ t.1.isLt).2 _ t.2.isLt).2.2.2
    have vconn (x : V → K) (hx : ∀ d, x (v d) = x (v (rot d))) (w : V) : x w = x root := by
      let f (u : ℕ) := truth (liftFin x 0 u)
      have ht (k : ℕ) (hk : k < m) (p : ℕ) (hp : p < len k) :
          f (lit k p / 2) = f (lit k 0 / 2) := by
        let i : C := ⟨k,hk⟩
        have hh := cyclic_const (lc i) (fun p => x (v ⟨i,p⟩)) (fun p => hx ⟨i,p⟩) ⟨p,hp⟩
        dsimp only [f]
        rw [lift_at _ _ (valid i ⟨p,hp⟩),lift_at _ _ (valid i ⟨0,lc i⟩)]
        exact congrArg truth hh
      have hw := congrArg bit (conn f ht w w.isLt)
      simpa only [f,lift_at _ _ w.isLt,lift_at _ _ hn,bit_truth] using hw
    have consistent (g : Darts l → K) (hg : ∀ t, g (rot (e t)) = g (e (rot t)))
        (d d' : Darts l) (heq : v d = v d') : g d = g d' := by
      let u (k p : ℕ) := if hk : k < m then
        if hp : p < len k then truth (g ⟨⟨k,hk⟩,⟨p,hp⟩⟩) else false else false
      have hu (d : Darts l) : u d.1.val d.2.val = truth (g d) := by
        have hp : d.2.val < len d.1.val := d.2.isLt
        simp [u,d.1.isLt,hp]
      have step (a : ℕ) (ha : a < Fa.length) (s : ℕ) (hs : s < fl a) :
          u (fk a s) (fj a s) = u (fk a (nx a s)) (fi a (nx a s)) := by
        let t : Darts h := ⟨⟨a,ha⟩,⟨s,hs⟩⟩
        have h₁ := hu (rot (e t))
        have h₂ := hu (e (rot t))
        rw [endpos] at h₁
        change u (fk a (rot t).2.val) (fi a (rot t).2.val) = _ at h₂
        rw [nextpos] at h₂
        exact h₁.trans ((congrArg truth (hg t)).trans h₂.symm)
      have eqn := occ u step d.1.val d.1.isLt d.2.val d.2.isLt d'.1.val d'.1.isLt d'.2.val d'.2.isLt (congrArg Fin.val heq)
      rw [hu,hu] at eqn
      simpa only [bit_truth] using congrArg bit eqn
    have count : Fintype.card V + Fintype.card (C ⊕ F) = Fintype.card (Darts l) + 2 := by
      simp only [V,C,F,Darts,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin]
      rw [Fin.sum_univ_eq_sum_range len]
      omega
    let good (x : V → K) (k : C) := ∃ p q : Fin (l k),
      x (v ⟨k,p⟩) + sg ⟨k,p⟩ ≠ x (v ⟨k,q⟩) + sg ⟨k,q⟩
    have agree (A : ℕ → Bool) (x : V → K) (hx : ∀ w : V, bit (A w.val) = x w) (k : C) :
        nae A k.val ↔ good x k := by
      have castlit (p : Fin (l k)) : bit (A (lit k.val p.val / 2) != (lit k.val p.val % 2 == 1)) =
          x (v ⟨k,p⟩) + sg ⟨k,p⟩ := (bit_xor _ _).trans (congrArg (· + _) (hx (v ⟨k,p⟩)))
      constructor
      · rintro ⟨p,hp,q,hq,hnq⟩
        exact ⟨⟨p,hp⟩,⟨q,hq⟩,fun hh => hnq (bit_inj ((castlit ⟨p,hp⟩).trans (hh.trans (castlit ⟨q,hq⟩).symm)))⟩
      · rintro ⟨p,q,hnq⟩
        exact ⟨p.val,p.isLt,q.val,q.isLt,fun hh => hnq ((castlit p).symm.trans ((congrArg bit hh).trans (castlit q)))⟩
    have bad' : ¬ ∃ x, ∀ k, good x k := by
      rintro ⟨x,hx⟩
      let A (u : ℕ) := truth (liftFin x 0 u)
      exact bad ⟨A, fun k hk => (agree A x (fun w => by simp [A,lift_at _ _ w.isLt,bit_truth]) ⟨k,hk⟩).mpr (hx _)⟩
    have near' (k : C) : ∃ x, ∀ j, j ≠ k → good x j := by
      obtain ⟨A,hA⟩ := near k k.isLt
      exact ⟨fun w => bit (A w.val), fun j hj => (agree A _ (fun _ => rfl) j).mp (hA j j.isLt (fun eqn => hj (Fin.ext eqn)))⟩
    obtain ⟨hcount,hodd⟩ := plane deg lf e v sg follow root k₀ vconn
      (dual_conn e v onto lc lf root k₀ vconn consistent) count bad' near'
    have hnm : n = m := by simpa [C,V] using hcount
    have allOdd (j : ℕ) (hj : j < Fa.length) : same j % 2 = 1 := by
      let a : F := ⟨j,hj⟩
      have ho := Nat.odd_iff.mp (hodd a)
      rw [sameCount] at ho
      change (∑ t ∈ Finset.range (fl j), _) % 2 = 1
      rw [← Fin.sum_univ_eq_sum_range]
      convert ho using 2
      apply Finset.sum_congr rfl
      intro t _
      change (if _ then 1 else 0) = (if bit (_ % 2 == 1) = bit (_ % 2 == 1) then 1 else 0)
      simp only [test_sign]
      change _ = (if lit (fk j t.val) (fi j t.val) % 2 = lit (fk j t.val) (rot (e ⟨a,t⟩)).2.val % 2 then 1 else 0)
      rw [endpos]
    have faceCount : (∑ a ∈ Finset.range Fa.length, (if same a % 2 = 1 then (1 : ℕ) else 0)) = Fa.length := by
      calc
        _ = ∑ _a ∈ Finset.range Fa.length, (1 : ℕ) := Finset.sum_congr rfl fun a ha =>
          by simp [allOdd a (Finset.mem_range.mp ha)]
        _ = _ := by simp
    have clauseCount : (∑ c ∈ Finset.range m, len c) =
        m * 2 + ∑ c ∈ Finset.range m, (if len c = 3 then (1 : ℕ) else 0) := by
      calc
        _ = ∑ c ∈ Finset.range m, (2 + if len c = 3 then (1 : ℕ) else 0) := by
          apply Finset.sum_congr rfl
          intro c hc
          rcases (hl c (Finset.mem_range.mp hc)).1 with h₂ | h₃
          · simp [h₂]
          · simp [h₃]
        _ = _ := by simp [Finset.sum_add_distrib]
    rw [faceCount]
    omega
