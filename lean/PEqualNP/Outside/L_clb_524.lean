import Mathlib.Tactic
import Mathlib.Data.Rat.Floor
import Mathlib.Data.NNRat.Floor
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Combinatorics.SetFamily.Shadow
import Mathlib.Probability.ProbabilityMassFunction.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_524

private abbrev Edge (N : ℕ) := ↥((Finset.univ : Finset (Fin N)).powersetCard 2)
private abbrev Bits (N : ℕ) := Fin (N * (N-1) / 2)
private abbrev Graph (N : ℕ) := Bits N → Bool
private abbrev Vert (N : ℕ) := Finset (Fin N)

private def idx {N : ℕ} (i j : Fin N) := j.val.choose 2 + i.val

private def code {N : ℕ} (s : Vert N) :=
  if h : s.Nonempty then idx (s.min' h) (s.max' h) else 0

private theorem sorted {N : ℕ} (e : Edge N) : ∃ i j : Fin N, i < j ∧ e.val = {i,j} := by
  obtain ⟨i,j,hij,he⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp e.property).2
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨i,j,h,he⟩
  · exact ⟨j,i,h,he.trans (Finset.pair_comm ..)⟩

private theorem code_pair {N : ℕ} {i j : Fin N} (hij : i < j) : code {i,j} = idx i j := by
  simp [code, Finset.min'_insert i {j} (by simp), Finset.max'_insert i {j} (by simp),
    min_eq_left hij.le, max_eq_right hij.le]

private theorem idx_lt {N : ℕ} {i j : Fin N} (hij : i < j) : idx i j < (j.val+1).choose 2 := by
  have h := Nat.choose_succ_succ j.val 1
  simp [idx, Nat.choose_one_right] at *
  omega

private def encode {N : ℕ} (e : Edge N) : Bits N :=
  ⟨code e.val, by
    obtain ⟨i,j,h,he⟩ := sorted e
    rw [he,code_pair h,← Nat.choose_two_right]
    exact (idx_lt h).trans_le (Nat.choose_le_choose _ j.isLt)⟩

private noncomputable def numbering (N : ℕ) : Edge N ≃ Bits N :=
  Equiv.ofBijective encode ((Fintype.bijective_iff_injective_and_card _).2 ⟨by
    intro a b hab
    obtain ⟨i,j,hij,ha⟩ := sorted a
    obtain ⟨u,v,huv,hb⟩ := sorted b
    have he := congrArg Fin.val hab
    change code a.val = code b.val at he
    rw [ha,hb,code_pair hij,code_pair huv] at he
    have hjv : j = v := by
      rcases lt_trichotomy j v with h | h | h
      · have hl := (idx_lt hij).trans_le (Nat.choose_le_choose 2 (show j.val+1 ≤ v.val from h))
        unfold idx at *
        omega
      · exact h
      · have hl := (idx_lt huv).trans_le (Nat.choose_le_choose 2 (show v.val+1 ≤ j.val from h))
        unfold idx at *
        omega
    subst v
    have hiu : i = u := Fin.ext (Nat.add_left_cancel he)
    exact Subtype.ext (ha.trans (hiu ▸ hb.symm)), by simp [Nat.choose_two_right]⟩)

private noncomputable def planted {N : ℕ} (K : Vert N) : Graph N :=
  fun b => decide (((numbering N).symm b).val ⊆ K)

private abbrev Col (N m : ℕ) := Fin N → Fin m

private def rainbow {N m} (a : Vert N) (c : Col N m) := Set.InjOn c (a : Set (Fin N))

private theorem rainPair {N m} (i j : Fin N) (h : i ≠ j) (c : Col N m) :
    rainbow {i,j} c ↔ c i ≠ c j := by
  constructor
  · intro hr he
    exact h (hr (by simp) (by simp) he)
  · intro hn x hx y hy he
    simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> grind

private noncomputable def graphOf {N m} (c : Col N m) : Graph N := by
  classical
  exact fun b => decide (rainbow ((numbering N).symm b).val c)

private def transV {k M} (P : Fin k → Fin M) : Vert (k*M) :=
  Finset.univ.image (fun i : Fin k => finProdFinEquiv (i,P i))

private theorem transMem {k M} (P : Fin k → Fin M) (u : Fin (k*M)) :
    u ∈ transV P ↔ P (finProdFinEquiv.symm u).1 = (finProdFinEquiv.symm u).2 := by
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective u
  simp [transV]

private theorem product_span {A B D : Type*}
    [AddCommGroup A] [Module (ZMod 2) A] [AddCommGroup B] [Module (ZMod 2) B]
    [AddCommGroup D] [Module (ZMod 2) D] (L : A × B →ₗ[ZMod 2] D) (X : Set A) (Y : Set B) :
    Submodule.span (ZMod 2) ((fun a => L (a, 0)) '' X ∪ (fun b => L (0, b)) '' Y) =
      ((Submodule.span (ZMod 2) X).prod (Submodule.span (ZMod 2) Y)).map L := by
  let p := LinearMap.inl (ZMod 2) A B
  let q := LinearMap.inr (ZMod 2) A B
  change Submodule.span (ZMod 2) ((L.comp p) '' X ∪ (L.comp q) '' Y) = _
  rw [Submodule.span_union, ← Submodule.map_span, ← Submodule.map_span]
  apply le_antisymm
  · apply sup_le
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨(x, 0), ⟨hx, Submodule.zero_mem _⟩, rfl⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨(0, y), ⟨Submodule.zero_mem _, hy⟩, rfl⟩
  · rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    apply Submodule.mem_sup.mpr
    exact ⟨L (p x), ⟨x, hx, rfl⟩, L (q y), ⟨y, hy, rfl⟩, by rw [← L.map_add]; simp [p, q]⟩

private abbrev Vec (d : ℕ) := Fin d → ZMod 2
private abbrev Inp (n : ℕ) := Fin n → Bool
private abbrev Rows (n d : ℕ) := List (Fin n × Vec d)
private def active {n d} (ls : Rows n d) (x : Inp n) : Set (Vec d) :=
  {y | ∃ e, (e,y) ∈ ls ∧ x e = true}
private def Rep {n} (cost : ℕ) (f : Inp n → Prop) :=
  ∃ (d : ℕ) (ls : Rows n d) (t : Vec d), ls.length ≤ cost ∧
    ∀ x, t ∈ Submodule.span (ZMod 2) (active ls x) ↔ f x

private theorem plug {d₁ d₂} (v₀ t : Vec d₁) (s : Vec d₂) :
    ∃ (d : ℕ) (l : Vec d₁ →ₗ[ZMod 2] Vec d) (r : Vec d₂ →ₗ[ZMod 2] Vec d),
    ∀ X Y, l t ∈ Submodule.span (ZMod 2) (l '' X ∪ r '' Y) ↔
      t ∈ Submodule.span (ZMod 2) (X ∪ {y | y = v₀ ∧ s ∈ Submodule.span (ZMod 2) Y}) := by
  classical
  let A := Fin d₁ → ZMod 2
  let B := Fin d₂ → ZMod 2
  let K := Submodule.span (ZMod 2) ({(v₀, s)} : Set (A × B))
  let b := Module.finBasis (ZMod 2) ((A × B) ⧸ K)
  let L := b.equivFun.toLinearMap.comp K.mkQ
  refine ⟨_, L.comp (LinearMap.inl _ A B), L.comp (LinearMap.inr _ A B),fun X Y => ?_⟩
  let P := Submodule.span (ZMod 2) X
  let Q := Submodule.span (ZMod 2) Y
  let T := Submodule.span (ZMod 2) (X ∪ {y | y = v₀ ∧ s ∈ Q})
  have hspan := product_span L X Y
  change L (t,0) ∈ Submodule.span (ZMod 2) ((fun a => L (a,0)) '' X ∪ (fun b => L (0,b)) '' Y) ↔ _
  rw [hspan]
  change L (t, 0) ∈ (P.prod Q).map L ↔ t ∈ T
  constructor
  · rintro ⟨⟨p, q⟩, ⟨hp, hq⟩, he⟩
    have he' : K.mkQ (p, q) = K.mkQ (t, 0) := b.equivFun.injective he
    have hmem : (p, q) - (t, 0) ∈ K := (Submodule.Quotient.eq K).mp he'
    obtain ⟨e, heq⟩ := Submodule.mem_span_singleton.mp hmem
    have h₁ : e • v₀ = p - t := congrArg Prod.fst heq
    have h₂ : e • s = q := by simpa using congrArg Prod.snd heq
    have hP : P ≤ T := Submodule.span_mono Set.subset_union_left
    by_cases hz : e = 0
    · subst e
      rw [zero_smul] at h₁
      exact sub_eq_zero.mp h₁.symm ▸ hP hp
    · have hs : s ∈ Q := by
        have h := Q.smul_mem e⁻¹ (h₂ ▸ hq : e • s ∈ Q)
        simpa [smul_smul, hz] using h
      have hv : v₀ ∈ T := Submodule.subset_span (Or.inr ⟨rfl, hs⟩)
      have ht := T.sub_mem (hP hp) (T.smul_mem e hv)
      rwa [h₁, sub_sub_cancel] at ht
  · intro ht
    let N := (P.prod Q).map L
    let l := L.comp (LinearMap.inl (ZMod 2) A B)
    have hle : T ≤ N.comap l := by
      apply Submodule.span_le.mpr
      rintro y (hy | ⟨hy, hs⟩)
      · exact ⟨(y, 0), ⟨Submodule.subset_span hy, Q.zero_mem⟩, rfl⟩
      · subst y
        refine ⟨(0, -s), ⟨P.zero_mem, Q.neg_mem hs⟩, ?_⟩
        apply congrArg b.equivFun
        apply (Submodule.Quotient.eq K).mpr
        change ((0 : A), -s) - (v₀, 0) ∈ K
        have hg : (v₀, s) ∈ K := Submodule.subset_span (Set.mem_singleton _)
        simpa [Prod.mk_sub_mk] using K.neg_mem hg
    exact hle ht

private def carry {n d e} (f : Vec d →ₗ[ZMod 2] Vec e) (ls : Rows n d) : Rows n e :=
  ls.map (fun p => (p.1,f p.2))

private theorem activeCarry {n d e} (f : Vec d →ₗ[ZMod 2] Vec e) (ls : Rows n d) (x : Inp n) :
    active (carry f ls) x = f '' active ls x := by
  ext y
  simp only [active,carry,Set.mem_ofPred_eq,List.mem_map,Set.mem_image]
  constructor
  · rintro ⟨i,⟨⟨j,u⟩,hu,h⟩,hi⟩
    cases h
    exact ⟨u,⟨j,hu,hi⟩,rfl⟩
  · rintro ⟨u,⟨j,hu,hj⟩,rfl⟩
    exact ⟨j,⟨(j,u),hu,rfl⟩,hj⟩

private theorem activeAppend {n d} (a b : Rows n d) (x : Inp n) :
    active (a++b) x = active a x ∪ active b x := by
  ext y
  simp only [active,Set.mem_union,Set.mem_ofPred_eq,List.mem_append]
  aesop

private def held {n d} (ls : List (Vec d × (Inp n → Prop))) (x : Inp n) : Set (Vec d) :=
  {y | ∃ f, (y,f) ∈ ls ∧ f x}

private theorem replaceRows {n C} (m : ℕ) {d} (ls : Rows n d)
    (todo : List (Vec d × (Inp n → Prop))) (hm : todo.length = m)
    (hc : ∀ q ∈ todo, Rep C q.2) (t : Vec d) :
    Rep (ls.length+m*C) (fun x => t ∈ Submodule.span (ZMod 2) (active ls x ∪ held todo x)) := by
  classical
  induction m generalizing d with
  | zero =>
    have he : todo = [] := List.length_eq_zero_iff.mp hm
    exact ⟨d,ls,t,by simp,fun x => by simp [he,held]⟩
  | succ m ih =>
    cases todo with
    | nil => simp at hm
    | cons q qs =>
      obtain ⟨d',inner,s,hsize,hrep⟩ := hc q (by simp)
      obtain ⟨D,L,R,hLR⟩ := plug q.1 t s
      let rem := qs.map (fun a => (L a.1,a.2))
      let base := carry L ls ++ carry R inner
      obtain ⟨dd,out,u,hlen,hout⟩ := ih base rem (by simpa [rem] using hm)
        (fun a h => by
          obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
          exact hc z (List.mem_cons_of_mem _ hz)) (L t)
      refine ⟨dd,out,u,?_,fun x => ?_⟩
      · simp only [base,carry,List.length_append,List.length_map] at hlen
        rw [Nat.succ_mul]
        omega
      · have hrem : held rem x = L '' held qs x := by
          ext y
          simp only [held,rem,Set.mem_ofPred_eq,List.mem_map,Set.mem_image]
          constructor
          · rintro ⟨f,⟨⟨v,g⟩,hv,he⟩,hh⟩
            cases he
            exact ⟨v,⟨g,hv,hh⟩,rfl⟩
          · rintro ⟨v,⟨g,hv,hg⟩,rfl⟩
            exact ⟨g,⟨(v,g),hv,rfl⟩,hg⟩
        rw [hout]
        dsimp only [base]
        rw [activeAppend,activeCarry,activeCarry,hrem,
          Set.union_right_comm,← Set.image_union,hLR,hrep]
        apply Iff.of_eq
        congr 2
        ext y
        simp only [Set.mem_union,held,Set.mem_ofPred_eq,List.mem_cons]
        rcases q with ⟨v,f⟩
        dsimp
        grind

private theorem repCongr {n C C'} {f g : Inp n → Prop} (h : Rep C f) (hC : C ≤ C')
    (he : ∀ x, f x ↔ g x) : Rep C' g := by
  obtain ⟨d,ls,t,hl,ht⟩ := h
  exact ⟨d,ls,t,hl.trans hC,fun x => (ht x).trans (he x)⟩

private theorem repSpan {n C d I} [Fintype I] (v : I → Vec d) (t : Vec d) (f : I → Inp n → Prop)
    (h : ∀ i, Rep C (f i)) :
    Rep (Fintype.card I*C) (fun x => t ∈ Submodule.span (ZMod 2) (v '' {i | f i x})) := by
  classical
  let ls := Finset.univ.toList.map (fun i => (v i,f i))
  apply repCongr (replaceRows (Fintype.card I) ([] : Rows n d) ls (by simp [ls])
    (fun q hq => by obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq; exact h i) t) (by simp)
  intro x
  have he : held ls x = v '' {i | f i x} := by
    ext y
    simp only [held,ls,List.mem_map,Finset.mem_toList,Finset.mem_univ,true_and,
      Set.mem_ofPred_eq,Set.mem_image,Prod.mk.injEq]
    grind
  simp [active,he]

private theorem repAny {n C I} [Fintype I] (f : I → Inp n → Prop) (h : ∀ i, Rep C (f i)) :
    Rep (Fintype.card I*C) (fun x => ∃ i, f i x) := by
  classical
  let u : Vec 1 := fun _ => 1
  apply repCongr (repSpan (fun _ => u) u f h) le_rfl
  intro x
  constructor
  · intro ht
    by_contra! hn
    have he : {i | f i x} = ∅ := by ext i; simp [hn]
    simp [he] at ht
    exact one_ne_zero (congrFun ht 0)
  · rintro ⟨i,hi⟩
    exact Submodule.subset_span ⟨i,hi,rfl⟩

private theorem repAll {n C I} [Fintype I] (f : I → Inp n → Prop) (h : ∀ i, Rep C (f i)) :
    Rep (Fintype.card I*C) (fun x => ∀ i, f i x) := by
  classical
  let e := Fintype.equivFin I
  let v (i : I) : Vec (Fintype.card I) := Pi.single (e i) 1
  let t : Vec (Fintype.card I) := fun _ => 1
  apply repCongr (repSpan v t f h) le_rfl
  intro x
  let S := Submodule.span (ZMod 2) (v '' {i | f i x})
  constructor
  · intro ht i
    by_contra hi
    let L := LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin (Fintype.card I) => ZMod 2) (e i)
    have hs : S ≤ L.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      have hij : i ≠ j := fun he => hi (he ▸ hj)
      change Pi.single (M := fun _ => ZMod 2) (e j) 1 (e i) = 0
      simp [e.injective.ne hij]
    exact one_ne_zero (show t (e i) = 0 from hs ht)
  · intro hall
    have he : ∑ i, v i = t := by
      funext j
      rw [Finset.sum_apply]
      change ∑ i, Pi.single (M := fun _ => ZMod 2) (e i) 1 j = _
      rw [e.sum_comp (fun z => Pi.single (M := fun _ => ZMod 2) z 1 j)]
      simp [Pi.single_apply,t]
    rw [← he]
    exact S.sum_mem (fun i _ => Submodule.subset_span ⟨i,hall i,rfl⟩)

private theorem repAtom {n} (e : Fin n) : Rep 1 (fun x => x e = true) := by
  let t : Vec 1 := fun _ => 1
  refine ⟨1,[(e,t)],t,by simp,fun x => ⟨fun h => ?_,fun h => ?_⟩⟩
  · by_contra hn
    have he : active [(e,t)] x = ∅ := by ext y; simp [active,hn]
    simp [he] at h
    exact one_ne_zero (congrFun h 0)
  · exact Submodule.subset_span ⟨e,by simp,h⟩

private theorem repConst {n C} (b : Prop) : Rep C (fun _ : Inp n => b) := by
  classical
  by_cases hb : b
  · exact ⟨0,[],0,by simp,fun _ => ⟨fun _ => hb,fun _ => Submodule.zero_mem _⟩⟩
  · refine ⟨1,[],fun _ => 1,by simp,fun x => ?_⟩
    have hn : (fun _ : Fin 1 => (1 : ZMod 2)) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
    simp [active,hn,hb]

private def posSpec {k M} (P : Fin k → Fin M) (x : Graph (k*M)) :=
  ∀ e, x e = decide (∃ i j : Fin (k*M), i.val < j.val ∧ j.val*(j.val-1)/2+i.val = e.val ∧
    i ∈ transV P ∧ j ∈ transV P)
private def negSpec {N m} (c : Col N m) (x : Graph N) :=
  ∀ e, x e = decide (∃ i j : Fin N, i.val < j.val ∧ j.val*(j.val-1)/2+i.val = e.val ∧ c i ≠ c j)

private theorem edgeSpec {N} {i j : Fin N} (h : i.val < j.val) (b : Bits N) :
    j.val*(j.val-1)/2+i.val = b.val ↔ ((numbering N).symm b).val = {i,j} := by
  let e : Edge N := ⟨{i,j},Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
    Finset.card_pair (ne_of_lt (show i < j from h))⟩⟩
  have he : (numbering N e).val = j.val*(j.val-1)/2+i.val := by
    change code {i,j} = _
    rw [code_pair h,idx,Nat.choose_two_right]
  rw [← he]
  constructor
  · intro H
    have H' : numbering N e = b := Fin.ext H
    rw [← H',Equiv.symm_apply_apply]
  · intro H
    have H' : (numbering N).symm b = e := Subtype.ext H
    exact congrArg Fin.val (by rw [← H',Equiv.apply_symm_apply] : numbering N e = b)

private theorem plantedSpec {k M} (P : Fin k → Fin M) : posSpec P (planted (transV P)) := by
  intro b
  apply Bool.eq_iff_iff.mpr
  simp only [planted,decide_eq_true_eq]
  constructor
  · intro h
    obtain ⟨i,j,hij,he⟩ := sorted ((numbering _).symm b)
    rw [he] at h
    exact ⟨i,j,hij,(edgeSpec hij b).mpr he,h (by simp),h (by simp)⟩
  · rintro ⟨i,j,hij,he,hi,hj⟩
    rw [(edgeSpec hij b).mp he]
    exact Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj)

private theorem colorSpec {N m} (c : Col N m) : negSpec c (graphOf c) := by
  intro b
  apply Bool.eq_iff_iff.mpr
  simp only [graphOf,decide_eq_true_eq]
  constructor
  · intro h
    obtain ⟨i,j,hij,he⟩ := sorted ((numbering _).symm b)
    rw [he] at h
    exact ⟨i,j,hij,(edgeSpec hij b).mpr he,(rainPair i j hij.ne c).mp h⟩
  · rintro ⟨i,j,hij,he,hn⟩
    rw [(edgeSpec hij b).mp he]
    exact (rainPair i j (ne_of_lt (show i < j from hij)) c).mpr hn


private abbrev Pt (k N : ℕ) := Fin k × Fin N
private abbrev PairL (k N : ℕ) := {p : Pt k N × Pt k N // p.1.1 ≠ p.2.1}
private abbrev Small (k N : ℕ) := Inp (Fintype.card (PairL k N))
private abbrev Emb (k N M : ℕ) := Fin k → Fin N ↪ Fin M

private def liftPt {k N M} (f : Emb k N M) (u : Pt k N) : Pt k M := (u.1, f u.1 u.2)

private theorem liftInj {k N M} (f : Emb k N M) : Function.Injective (liftPt f) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ h
  obtain rfl : i = j := congrArg Prod.fst h
  exact Prod.ext rfl ((f i).injective (congrArg Prod.snd h))

private def pushPair {k N M} (f : Emb k N M) (p : PairL k N) : Pt k M × Pt k M :=
  (liftPt f p.val.1,liftPt f p.val.2)

private theorem pushInj {k N M} (f : Emb k N M) : Function.Injective (pushPair f) := by
  intro p q h
  exact Subtype.ext (Prod.ext (liftInj f (congrArg Prod.fst h)) (liftInj f (congrArg Prod.snd h)))

private noncomputable def coords (k N : ℕ) := Fintype.equivFin (PairL k N)

private def rowOn {k N M} (f : Emb k N M) (r : Pt k M × Pt k M) (x : Small k N) :=
  ∃ p : PairL k N, pushPair f p = r ∧ x (coords k N p) = true

private theorem repRow {k N M} (f : Emb k N M) (r : Pt k M × Pt k M) :
    Rep 1 (rowOn f r) := by
  classical
  by_cases he : ∃ p, pushPair f p = r
  · obtain ⟨p,rfl⟩ := he
    apply repCongr (repAtom (coords k N p)) le_rfl
    intro x
    simp [rowOn,(pushInj f).eq_iff]
  · apply repCongr (repConst (n := Fintype.card (PairL k N)) (C := 1) False) le_rfl
    simp [rowOn,not_exists.mp he]

private def gate {E d} (w : Fin E → Vec d) (t : Vec d) (p : Fin E → Prop) :=
  t ∈ Submodule.span (ZMod 2) (w '' {j | p j})

private def localPass {k N M E d} (w : Fin E → Vec d) (t : Vec d)
    (r : Fin E → Pt k M × Pt k M) (f : Emb k N M) (x : Small k N) :=
  gate w t (fun j => rowOn f (r j) x)

private theorem repLocal {k N M E d} (w : Fin E → Vec d) (t : Vec d)
    (r : Fin E → Pt k M × Pt k M) (f : Emb k N M) : Rep E (localPass w t r f) := by
  change Rep E (fun x => t ∈ Submodule.span (ZMod 2) (w '' {j | rowOn f (r j) x}))
  simpa only [Fintype.card_fin,Nat.mul_one] using
    repSpan w t (fun j => rowOn f (r j)) (fun j => repRow f (r j))

private def picked {k N} (c : Fin k → Fin N) (u : Pt k N) := c u.1 = u.2
private def markP {k N} (c : Fin k → Fin N) (r : Pt k N × Pt k N) :=
  picked c r.1 ∧ picked c r.2
private def markQ {k N q} (x : Fin k → Fin N → Fin q) (r : Pt k N × Pt k N) :=
  x r.1.1 r.1.2 ≠ x r.2.1 r.2.2

private noncomputable def testInput {k N} (m : Pt k N × Pt k N → Prop) : Small k N := by
  classical
  exact fun j => decide (m (((coords k N).symm j).val))

private theorem testRead {k N} (m : Pt k N × Pt k N → Prop) (p : PairL k N) :
    testInput m (coords k N p) = true ↔ m p.val := by simp [testInput]

private theorem posRow {k N M} (f : Emb k N M) (c : Fin k → Fin N) (r : Pt k M × Pt k M)
    (hr : r.1 ≠ r.2) :
    rowOn f r (testInput (markP c)) ↔ markP (fun i => f i (c i)) r := by
  constructor
  · rintro ⟨p,rfl,hp⟩
    obtain ⟨h₁,h₂⟩ := (testRead _ _).mp hp
    exact ⟨congrArg _ h₁,congrArg _ h₂⟩
  · rintro ⟨h₁,h₂⟩
    have hn : r.1.1 ≠ r.2.1 := by
      intro h
      apply hr
      exact Prod.ext h (h₁.symm.trans ((congrArg (fun i => f i (c i)) h).trans h₂))
    let p : PairL k N := ⟨((r.1.1,c r.1.1),(r.2.1,c r.2.1)),hn⟩
    exact ⟨p,Prod.ext (Prod.ext rfl h₁) (Prod.ext rfl h₂),(testRead _ _).mpr ⟨rfl,rfl⟩⟩

private theorem negRow {k N M q} (f : Emb k N M) (x : Fin k → Fin N → Fin q)
    (y : Fin k → Fin M → Fin q) (h : ∀ i u, y i (f i u) = x i u)
    (r : Pt k M × Pt k M) (hr : rowOn f r (testInput (markQ x))) : markQ y r := by
  obtain ⟨p,rfl,hp⟩ := hr
  have he := (testRead _ _).mp hp
  simpa [markQ,pushPair,liftPt,h] using he

private theorem repOutput {k N C} (F : Small k N → Prop) (hf : Rep C F) :
    ∃ (s d : ℕ) (w : Fin s → Vec d) (t : Vec d) (l : Fin s → PairL k N),
    s ≤ C ∧ ∀ m : Pt k N × Pt k N → Prop,
      gate w t (fun j => m (l j).val) ↔ F (testInput m) := by
  classical
  obtain ⟨d,ls,t,hl,hf⟩ := hf
  let l (j : Fin ls.length) := (coords k N).symm (ls.get j).1
  refine ⟨ls.length,d,fun j => (ls.get j).2,t,l,hl,fun m => ?_⟩
  rw [← hf]
  unfold gate
  suffices he : (fun j : Fin ls.length => (ls.get j).2) '' {j | m (l j).val} = active ls (testInput m) by rw [he]
  ext v
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact ⟨(ls.get j).1,by simp,by simpa [l,testInput] using hj⟩
  · rintro ⟨e,he,hm⟩
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp he
    refine ⟨j,?_,congrArg Prod.snd hj⟩
    change m ((coords k N).symm (ls.get j).1).val
    rw [hj]
    simpa only [testInput,decide_eq_true_eq] using hm

private noncomputable def avg {A : Type} [Fintype A] (f : A → ℝ) :=
  (∑ x, f x) / Fintype.card A

private noncomputable def ind (p : Prop) : ℝ := by classical exact if p then 1 else 0
private noncomputable def prob {A : Type} [Fintype A] (p : A → Prop) := avg (fun x => ind (p x))

variable {A B : Type} [Fintype A] [Fintype B]

private theorem avgConst [Nonempty A] (r : ℝ) : avg (fun _ : A => r) = r := by
  simp [avg, Fintype.card_ne_zero]

private theorem avgMono {f g : A → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

private theorem avgSum {f : B → A → ℝ} :
    avg (fun x => ∑ i, f i x) = ∑ i, avg (f i) := by
  simp only [avg, Finset.sum_div]
  exact Finset.sum_comm

private theorem avgSwap (f : A → B → ℝ) :
    avg (fun x => avg (f x)) = avg (fun y => avg (fun x => f x y)) := by
  simp only [avg, ← Finset.sum_div]
  rw [Finset.sum_comm, div_div, div_div, mul_comm]

private theorem avgEquiv (e : A ≃ B) (f : B → ℝ) : avg (fun x => f (e x)) = avg f := by
  rw [avg, avg, e.sum_comp, Fintype.card_congr e]

private theorem probNonneg (p : A → Prop) : 0 ≤ prob p := by
  classical
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Finset.sum_nonneg
  intro x _
  simp [ind, apply_ite]

private theorem probCount (p : A → Prop) : prob p = ({x | p x}.ncard : ℝ) / Fintype.card A := by
  classical
  simp [prob,avg,ind, Finset.sum_boole, Set.ncard_eq_toFinset_card']

private theorem probUnion (p : B → A → Prop) :
    prob (fun x => ∃ i, p i x) ≤ ∑ i, prob (p i) := by
  classical
  unfold prob
  rw [← avgSum]
  apply avgMono
  intro x
  by_cases h : ∃ i, p i x
  · obtain ⟨i,hi⟩ := h
    calc
      _ = ind (p i x) := by simp [ind,hi,show ∃ j, p j x from ⟨i,hi⟩]
      _ ≤ _ := Finset.single_le_sum (f := fun j => ind (p j x))
        (fun j _ => by simp [ind,apply_ite]) (Finset.mem_univ i)
  · simp [ind,show ∀ i, ¬ p i x from not_exists.mp h]

private theorem probNot [Nonempty A] (p : A → Prop) : prob (fun x => ¬ p x) = 1 - prob p := by
  classical
  have e (x : A) : ind (¬p x) = 1 - ind (p x) := by by_cases h : p x <;> simp [ind,h]
  simp only [prob, avg, e, Finset.sum_sub_distrib,sub_div]
  rw [show (∑ _x : A, (1:ℝ)) / Fintype.card A = 1 from avgConst 1]

private theorem avgProd {I : Type} [Fintype I] [DecidableEq I] (f : I → A → ℝ) :
    avg (fun x : I → A => ∏ i, f i (x i)) = ∏ i, avg (f i) := by
  classical
  simp only [avg, ← Fintype.prod_sum, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fun,Nat.cast_pow]

private theorem probAll {n : ℕ} (p : A → Prop) :
    prob (fun x : Fin n → A => ∀ i, p (x i)) = (prob p)^n := by
  classical
  have he (x : Fin n → A) : ind (∀ i, p (x i)) = ∏ i, ind (p (x i)) := by
    by_cases h : ∀ i, p (x i)
    · simp [ind,h]
    · obtain ⟨j,hj⟩ := not_forall.mp h
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [ind,hj])]
      simp [ind,h]
  simp only [prob,he,avgProd (fun _ : Fin n => fun x => ind (p x)),Finset.prod_const,Finset.card_univ,Fintype.card_fin]

private theorem transfer [Nonempty A] [Nonempty B] (small : A → Prop) (big good : B → Prop)
    (move : A → B ≃ B) (align : B → A ≃ A)
    (h : ∀ y, good y → ∀ g, small (align y g) → big (move g y)) :
    prob small * prob good ≤ prob big := by
  classical
  have h1 (y : B) : prob small * ind (good y) ≤ avg (fun g => ind (big (move g y))) := by
    by_cases hy : good y
    · simp only [ind,hy,ite_true,mul_one]
      change avg (fun g => ind (small g)) ≤ _
      rw [← avgEquiv (align y) (fun g => ind (small g))]
      apply avgMono
      intro g
      by_cases hs : small (align y g) <;> simp [ind,hs,h y hy g,apply_ite]
    · simp only [ind,hy,ite_false,mul_zero]
      exact probNonneg _
  have hm := avgMono h1
  rw [avgSwap] at hm
  have hh (g : A) : avg (fun y => ind (big (move g y))) = prob big :=
    avgEquiv (move g) (fun y => ind (big y))
  change avg (fun y => prob small * ind (good y)) ≤ avg (fun g => avg (fun y => ind (big (move g y)))) at hm
  simp only [hh,avgConst] at hm
  simpa only [prob,avg,← Finset.mul_sum,mul_div_assoc] using hm

private theorem avgEval {I : Type} [Fintype I] [DecidableEq I] [Nonempty A]
    (i : I) (f : A → ℝ) : avg (fun x : I → A => f (x i)) = avg f := by
  classical
  let F (j : I) (z : A) := if j = i then f z else 1
  have e (x : I → A) : ∏ j, F j (x j) = f (x i) := by simp [F]
  rw [← show (fun x : I → A => ∏ j, F j (x j)) = (fun x => f (x i)) from funext e, avgProd]
  rw [Finset.prod_eq_single i]
  · simp [F]
  · intro j _ hj
    simp [F,hj,avgConst]
  · simp

private abbrev Clr (k M q : ℕ) := Fin k → Fin M → Fin q
private def occ {M q} (x : Fin M → Fin q) (z : Fin q) := (Finset.univ.filter (fun u => x u = z)).card
private def ample {k M q} (b : ℕ) (x : Clr k M q) := ∀ i z, b ≤ occ (x i) z
private def bal {k N q} (b : ℕ) (x : Clr k N q) := ∀ i z, occ (x i) z = b

private theorem tailBound {M q : ℕ} (hq : 0 < q) (z : Fin q) :
    prob (fun x : Fin M → Fin q => occ x z < M / (2*q)) ≤ Real.exp (-(M:ℝ)/(8*q)) := by
  classical
  let F (u : Fin q) : ℝ := if u = z then 1/2 else 1
  let D := Real.exp (((M:ℝ)/(2*q))*Real.log 2)
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hu : ∀ x : Fin M → Fin q, ind (occ x z < M / (2*q)) ≤ D * ∏ j, F (x j) := by
    intro x
    by_cases h : occ x z < M / (2*q)
    · simp only [ind,h,ite_true]
      have hp : ∏ j, F (x j) = (1/2:ℝ)^(occ x z) := by simp [F,Finset.prod_ite,occ]
      have hd : (occ x z : ℝ) ≤ (M:ℝ)/(2*q) := by
        apply (le_div_iff₀ (by positivity)).mpr
        exact_mod_cast (Nat.mul_le_mul_right (2*q) h.le).trans (Nat.div_mul_le_self ..)
      rw [hp,one_div,inv_pow,← div_eq_mul_inv]
      apply (one_le_div (by positivity)).mpr
      rw [← Real.exp_log (show 0 < (2:ℝ)^occ x z by positivity), Real.log_pow]
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right hd (Real.log_nonneg (by norm_num))
    · simp only [ind,h,ite_false]
      apply mul_nonneg (Real.exp_nonneg _)
      apply Finset.prod_nonneg
      intro i _
      dsimp [F]
      split <;> norm_num
  have hf : avg F = 1 - 1/(2*(q:ℝ)) := by
    have e (u : Fin q) : F u = 1 - (if u = z then 1/2 else 0) := by dsimp [F]; split <;> norm_num
    simp [avg,e,Finset.sum_sub_distrib]
    field_simp
  have hm := avgMono hu
  change prob _ ≤ avg (fun x : Fin M → Fin q => D * ∏ j, F (x j)) at hm
  have hd (f : (Fin M → Fin q) → ℝ) : avg (fun x => D*f x) = D*avg f := by
    simp only [avg,← Finset.mul_sum,mul_div_assoc]
  rw [hd,avgProd (fun _ : Fin M => F)] at hm
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,hf] at hm
  apply hm.trans
  have hbase : 0 ≤ 1 - 1/(2*(q:ℝ)) := by
    have : (1:ℝ) ≤ q := by exact_mod_cast hq
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hle : 1-1/(2*(q:ℝ)) ≤ Real.exp (-(1/(2*(q:ℝ)))) := by
    linarith [Real.add_one_le_exp (-(1/(2*(q:ℝ))))]
  calc
    _ ≤ D*(Real.exp (-(1/(2*(q:ℝ)))))^M :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbase hle _) (Real.exp_nonneg _)
    _ = Real.exp (((M:ℝ)/(2*q))*Real.log 2 + (M:ℝ)*(-(1/(2*(q:ℝ))))) := by
      rw [Real.exp_add, Real.exp_nat_mul]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      field_simp
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) M) (show 0 ≤ 3/4-Real.log 2 by linarith [Real.log_two_lt_d9])]

private theorem ampleBound {k M q : ℕ} (hk : 0 < k) (hq : 0 < q)
    (hM : 8*(q:ℝ)*Real.log (3*k*q) ≤ M) :
    2/3 ≤ prob (ample (k := k) (M := M) (q := q) (M/(2*q))) := by
  classical
  let _ : Nonempty (Fin q) := ⟨⟨0,hq⟩⟩
  let b := M/(2*q)
  let P (a : Fin k × Fin q) (x : Clr k M q) := occ (x a.1) a.2 < b
  have e (x : Clr k M q) : (¬ ample b x) ↔ ∃ a, P a x := by
    simp [ample,P,Prod.exists]
  have h := probUnion P
  have htail (a : Fin k × Fin q) : prob (P a) ≤ Real.exp (-(M:ℝ)/(8*q)) := by
    change avg (fun x : Clr k M q => ind (occ (x a.1) a.2 < b)) ≤ _
    rw [avgEval a.1 (fun y => ind (occ y a.2 < b))]
    exact tailBound hq _
  have hb := h.trans (Finset.sum_le_sum (fun a _ => htail a))
  rw [← show (fun x => ¬ ample b x) = (fun x => ∃ a, P a x) from funext (fun x => propext (e x)),probNot] at hb
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul] at hb
  have hh : Real.exp (-(M:ℝ)/(8*q)) ≤ (3*(k:ℝ)*q)⁻¹ := by
    rw [← Real.exp_log (show (0:ℝ) < 3*k*q by positivity),← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hu := mul_le_mul_of_nonneg_left hh (show (0:ℝ) ≤ k*q by positivity)
  have he : (k:ℝ)*q*(3*(k:ℝ)*q)⁻¹ = 1/3 := by field_simp
  rw [he] at hu
  linarith

private theorem probEval {I : Type} [Fintype I] [DecidableEq I] [Nonempty A] (i : I) (p : A → Prop) :
    prob (fun x : I → A => p (x i)) = prob p := avgEval i (fun z => ind (p z))

private theorem probMany (p : B → A → Prop) (r : ℝ) (h : ∀ i, prob (p i) ≤ r) :
    prob (fun x => ∃ i, p i x) ≤ Fintype.card B * r := by
  have := (probUnion p).trans (Finset.sum_le_sum (fun i _ => h i))
  simpa using this

private theorem amplify {P Q G : Type} [Fintype P] [Fintype Q] [Fintype G] [Nonempty G]
    (T a : ℕ) (pos : P → G → Prop) (neg : Q → G → Prop)
    (hp : ∀ p, (a:ℝ) * prob (fun g => ¬ pos p g) ≤ 1/2)
    (hn : ∀ q, prob (neg q) ≤ 3/4)
    (budget : (Fintype.card P : ℝ)*(1/2:ℝ)^T +
      Fintype.card Q * (T*(3/4:ℝ)^a) < 1) :
    ∃ g : Fin T → Fin a → G, (∀ p, ∃ t, ∀ j, pos p (g t j)) ∧
      (∀ q t, ¬ ∀ j, neg q (g t j)) := by
  classical
  let fail (p : P) (g : Fin a → G) := ∃ j, ¬ pos p (g j)
  have block (p : P) : prob (fail p) ≤ 1/2 := by
    apply le_trans (probMany (fun j (g : Fin a → G) => ¬ pos p (g j)) _
      (fun j => (probEval j (fun u => ¬pos p u)).le))
    simpa using hp p
  let badP (g : Fin T → Fin a → G) := ∃ p, ∀ t, fail p (g t)
  let badQ (g : Fin T → Fin a → G) := ∃ q, ∃ t, ∀ j, neg q (g t j)
  have hP : prob badP ≤ Fintype.card P * (1/2:ℝ)^T := by
    apply probMany
    intro p
    rw [probAll]
    exact pow_le_pow_left₀ (probNonneg _) (block p) _
  have hQ : prob badQ ≤ Fintype.card Q * (T*(3/4:ℝ)^a) := by
    apply probMany
    intro q
    apply le_trans (probMany (fun t (g : Fin T → Fin a → G) => ∀ j, neg q (g t j)) _
      (fun t => (probEval t (fun u : Fin a → G => ∀ j, neg q (u j))).le))
    rw [probAll,Fintype.card_fin]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (probNonneg _) (hn q) _) (Nat.cast_nonneg _)
  by_contra! h
  have hc (g : Fin T → Fin a → G) : 1 ≤ ind (badP g) + ind (badQ g) := by
    have he : badP g ∨ badQ g := by
      by_contra! hh
      have hh' := hh.1
      simp only [badP,fail,not_exists,not_forall,not_not] at hh'
      exact hh.2 (h g hh')
    rcases he with he | he <;> simp [ind,he,apply_ite]
  have hh := avgMono hc
  rw [avgConst] at hh
  change 1 ≤ (∑ g, (ind (badP g) + ind (badQ g))) / _ at hh
  rw [Finset.sum_add_distrib,add_div] at hh
  change 1 ≤ prob badP + prob badQ at hh
  linarith

private noncomputable def repeatT (k M : ℕ) := Nat.ceil ((k : ℝ)*Real.logb 2 M)+2
private noncomputable def repeatA (n q T : ℕ) :=
  Nat.ceil ((241/100:ℝ)*((n:ℝ)*Real.logb 2 q + Real.logb 2 T + 1))

private theorem posBudget {k M : ℕ} (hM : 0 < M) :
    (M:ℝ)^k * (1/2:ℝ)^(repeatT k M) ≤ 1/4 := by
  let n := Nat.ceil ((k:ℝ)*Real.logb 2 M)
  have hn : Real.logb 2 ((M:ℝ)^k) ≤ (n:ℝ) := by
    rw [Real.logb_pow]
    exact Nat.le_ceil _
  have hh := (Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).mp hn
  rw [Real.rpow_natCast] at hh
  change _ * (1/2:ℝ)^(n+2) ≤ _
  rw [pow_add,one_div,inv_pow,← mul_assoc,← div_eq_mul_inv]
  nlinarith [(div_le_one (by positivity : 0 < (2:ℝ)^n)).mpr hh]

set_option maxRecDepth 6000 in
private theorem negBudget {n q T : ℕ} (hq : 0 < q) (hT : 0 < T) :
    (q:ℝ)^n * (T*(3/4:ℝ)^repeatA n q T) ≤ 1/2 := by
  let a := repeatA n q T
  let u := (n:ℝ)*Real.logb 2 q + Real.logb 2 T + 1
  have hu : 0 ≤ u := by
    dsimp [u]
    have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
    have hT' : (1:ℝ) ≤ T := by exact_mod_cast hT
    have := Real.logb_nonneg (by norm_num : (1:ℝ) < 2) hq'
    have := Real.logb_nonneg (by norm_num : (1:ℝ) < 2) hT'
    positivity
  have ha : (241/100:ℝ)*u ≤ (a:ℝ) := Nat.le_ceil _
  have he : Real.log 2 ≤ (241/100:ℝ)*Real.log (4/3) := by
    have hh := Real.log_le_log (show 0 < (2:ℝ)^100 by positivity)
      (show (2:ℝ)^100 ≤ (4/3:ℝ)^241 by norm_num)
    rw [Real.log_pow,Real.log_pow] at hh
    linarith
  have hh := (mul_le_mul_of_nonneg_left he hu).trans
    (show u*((241/100:ℝ)*Real.log (4/3)) ≤ a*Real.log (4/3) by
      rw [← mul_assoc,mul_comm u]
      exact mul_le_mul_of_nonneg_right ha (Real.log_nonneg (by norm_num)))
  have heq : u * Real.log 2 = n*Real.log q + Real.log T + Real.log 2 := by
    dsimp [u,Real.logb]
    field_simp
  rw [heq] at hh
  have hx : 0 < (q:ℝ)^n * (T*(3/4:ℝ)^a) := by positivity
  apply (Real.log_le_log_iff hx (by norm_num : 0 < (1/2:ℝ))).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,show (3/4:ℝ) = (4/3:ℝ)⁻¹ by norm_num,Real.log_inv,
    one_div,Real.log_inv]
  linarith

private abbrev Perms (k M : ℕ) := Fin k → Equiv.Perm (Fin M)
private noncomputable def shift {k M} (p : Perms k M) : Perms k M ≃ Perms k M :=
  Equiv.piCongrRight (fun i => Equiv.mulRight (p i))

private theorem chooseAlign {N M q b : ℕ} (e : Fin N ↪ Fin M) (y : Fin M → Fin q) (x : Fin N → Fin q)
    (hx : ∀ z, occ x z = b) (hy : ∀ z, b ≤ occ y z) :
    ∃ p : Equiv.Perm (Fin M), ∀ u, y (p (e u)) = x u := by
  classical
  have hc (z : Fin q) : Fintype.card {u // x u = z} ≤ Fintype.card {u // y u = z} := by
    simp only [Fintype.card_subtype]
    exact (hx z).le.trans (hy z)
  let f (z : Fin q) : {u // x u = z} ↪ {u // y u = z} :=
    Classical.choice (Function.Embedding.nonempty_iff_card_le.mpr (hc z))
  let g (u : Fin N) := (f (x u) ⟨u,rfl⟩).val
  have hg (u) : y (g u) = x u := (f (x u) ⟨u,rfl⟩).property
  have hi : Function.Injective g := by
    intro u v huv
    have hcol : x u = x v := (hg u).symm.trans ((congrArg y huv).trans (hg v))
    have key (z : Fin q) (u v : Fin N) (hu : x u = z) (hv : x v = z)
        (he : (f z ⟨u,hu⟩).val = (f z ⟨v,hv⟩).val) : u = v :=
      congrArg Subtype.val ((f z).injective (Subtype.ext he))
    apply key (x v) u v hcol rfl
    have eqg (z) (u) (h : x u = z) : (f z ⟨u,h⟩).val = g u := by subst z; rfl
    exact (eqg _ _ hcol).trans huv
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair e g e.injective hi
  exact ⟨p,fun u => (congrArg y (hp u)).trans (hg u)⟩

private def injG {k M N} (e : Fin N ↪ Fin M) (g : Perms k M) : Emb k N M :=
  fun i => e.trans (g i).toEmbedding

private theorem cliqueTransfer {k N M E d} [Nonempty (Fin M)] (w : Fin E → Vec d) (t : Vec d)
    (r : Fin E → Pt k M × Pt k M) (hr : ∀ j, (r j).1 ≠ (r j).2)
    (e : Fin N ↪ Fin M) (c : Fin k → Fin N) :
    prob (fun g => ¬ localPass w t r (injG e g) (testInput (markP c))) ≤
      prob (fun P : Fin k → Fin M => ¬ gate w t (fun j => markP P (r j))) := by
  classical
  let al (P : Fin k → Fin M) : Perms k M := fun i => Equiv.swap (e (c i)) (P i)
  let move (g : Perms k M) := Equiv.piCongrRight g
  have h := transfer (fun g => ¬ localPass w t r (injG e g) (testInput (markP c)))
    (fun P : Fin k → Fin M => ¬ gate w t (fun j => markP P (r j))) (fun _ => True)
    move (fun P => shift (al P)) (by
      intro P _ g hn hp
      apply hn
      have he (j : Fin E) := posRow (injG e ((shift (al P)) g)) c (r j) (hr j)
      have hp' : (fun i => injG e ((shift (al P)) g) i (c i)) = move g P := by
        funext i
        change g i (Equiv.swap (e (c i)) (P i) (e (c i))) = g i (P i)
        rw [Equiv.swap_apply_left]
      rw [hp'] at he
      change gate w t (fun j => rowOn _ _ _) 
      simpa only [he] using hp)
  simpa only [prob,ind,ite_true,avgConst,mul_one] using h

private theorem colourTransfer {k N M E d q b} [Nonempty (Fin q)] (w : Fin E → Vec d) (t : Vec d)
    (r : Fin E → Pt k M × Pt k M) (e : Fin N ↪ Fin M) (x : Clr k N q) (hx : bal b x) :
    prob (fun g => localPass w t r (injG e g) (testInput (markQ x))) * prob (ample (k := k) (M := M) (q := q) b) ≤
      prob (fun y : Clr k M q => gate w t (fun j => markQ y (r j))) := by
  classical
  let al (y : Clr k M q) (i : Fin k) := if h : ample b y then
    (chooseAlign e (y i) (x i) (hx i) (h i)).choose else 1
  let move (g : Perms k M) : Clr k M q ≃ Clr k M q :=
    Equiv.piCongrRight (fun i => (g i).arrowCongr (Equiv.refl _))
  apply transfer _ _ _ move (fun y => shift (al y))
  intro y hy g hp
  have hmatch (i u) : move g y i (injG e (shift (al y) g) i u) = x i u := by
    change y i ((g i).symm (g i (al y i (e u)))) = x i u
    simp only [Equiv.symm_apply_apply,al,hy,dite_true]
    exact (chooseAlign e (y i) (x i) (hx i) (hy i)).choose_spec u
  apply Submodule.span_mono (Set.image_mono (fun j hj => negRow _ _ _ hmatch (r j) hj)) hp

private theorem assemble {k N M E d q : ℕ} (hk : 0 < k) (hM : 0 < M) (hq : 0 < q)
    (hNM : N ≤ M) (hsize : 8*(q:ℝ)*Real.log (3*k*q) ≤ M)
    (w : Fin E → Vec d) (t : Vec d) (r : Fin E → Pt k M × Pt k M)
    (hr : ∀ j, (r j).1 ≠ (r j).2)
    (hp : (repeatA (k*M) q (repeatT k M) : ℝ) *
        prob (fun P : Fin k → Fin M => ¬ gate w t (fun j => markP P (r j))) ≤ 1/2)
    (hn : prob (fun y : Clr k M q => gate w t (fun j => markQ y (r j))) ≤ 1/2) :
    ∃ (s D : ℕ) (v : Fin s → Vec D) (τ : Vec D) (l : Fin s → PairL k N),
      s ≤ repeatT k M * repeatA (k*M) q (repeatT k M) * E ∧
      (∀ c, gate v τ (fun j => markP c (l j).val)) ∧
      (∀ x : Clr k N q, bal (M/(2*q)) x → ¬ gate v τ (fun j => markQ x (l j).val)) := by
  classical
  let _ : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
  let _ : Nonempty (Fin q) := ⟨⟨0,hq⟩⟩
  let T := repeatT k M
  let a := repeatA (k*M) q T
  let e := Fin.castLEEmb hNM
  let Q := {x : Clr k N q // bal (M/(2*q)) x}
  let pass (g : Perms k M) := localPass w t r (injG e g)
  let pos (c : Fin k → Fin N) (g : Perms k M) := pass g (testInput (markP c))
  let neg (x : Q) (g : Perms k M) := pass g (testInput (markQ x.val))
  have hpos (c) : (a:ℝ)*prob (fun g => ¬pos c g) ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left (cliqueTransfer w t r hr e c) (Nat.cast_nonneg a)).trans hp
  have hneg (x : Q) : prob (neg x) ≤ 3/4 := by
    have h := (colourTransfer w t r e x.val x.property).trans hn
    have hb := ampleBound hk hq hsize
    have hh := mul_le_mul_of_nonneg_left hb (probNonneg (neg x))
    change prob (neg x) * _ ≤ 1/2 at h
    linarith
  have hT : 0 < T := by dsimp [T,repeatT]; omega
  have countQ : Fintype.card Q ≤ q^(k*M) := calc
    _ ≤ Fintype.card (Clr k N q) := Fintype.card_subtype_le _
    _ = q^(N*k) := by simp [pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right hq (by rw [Nat.mul_comm N]; exact Nat.mul_le_mul_left k hNM)
  have countP : Fintype.card (Fin k → Fin N) ≤ M^k := by
    simpa only [Fintype.card_fun,Fintype.card_fin] using Nat.pow_le_pow_left hNM k
  have bud : (Fintype.card (Fin k → Fin N) : ℝ)*(1/2:ℝ)^T +
      Fintype.card Q * (T*(3/4:ℝ)^a) < 1 := by
    have hc : (Fintype.card (Fin k → Fin N) : ℝ) ≤ (M:ℝ)^k := by exact_mod_cast countP
    have hd : (Fintype.card Q : ℝ) ≤ (q:ℝ)^(k*M) := by exact_mod_cast countQ
    have hp' := (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (1/2:ℝ)^T)).trans (posBudget hM)
    have hn' := (mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ (T:ℝ)*(3/4:ℝ)^a)).trans (negBudget hq hT)
    linarith
  obtain ⟨g,hP,hQ⟩ := amplify T a pos neg hpos hneg bud
  have hrep := repAny (fun i : Fin T => fun z : Small k N => ∀ j : Fin a, pass (g i j) z)
    (fun i => repAll (fun j : Fin a => pass (g i j)) (fun j => repLocal w t r (injG e (g i j))))
  obtain ⟨s,D,v,τ,l,hl,hh⟩ := repOutput _ hrep
  refine ⟨s,D,v,τ,l,?_,fun c => (hh _).mpr (hP c),?_⟩
  · simpa only [Fintype.card_fin,Nat.mul_assoc] using hl
  · intro x hx hmem
    obtain ⟨i,hi⟩ := (hh _).mp hmem
    exact hQ ⟨x,hx⟩ i hi

private noncomputable def flatten (k M q : ℕ) : Clr k M q ≃ Col (k*M) q :=
  (Equiv.curry _ _ _).symm.trans (finProdFinEquiv.arrowCongr (Equiv.refl _))

private def badPos {k M E d} (w : Fin E → Vec d) (t : Vec d) (lab : Fin E → Bits (k*M))
    (c : Fin k → Fin M) := ∀ x, posSpec c x → ¬ gate w t (fun j => x (lab j) = true)
private def badNeg {k M E d q} (w : Fin E → Vec d) (t : Vec d) (lab : Fin E → Bits (k*M))
    (y : Col (k*M) q) := ∀ x, negSpec y x → gate w t (fun j => x (lab j) = true)

private theorem extractRows {k M E d q a : ℕ} [Nonempty (Fin k → Fin M)] [Nonempty (Col (k*M) q)]
    (w : Fin E → Vec d) (t : Vec d) (lab : Fin E → Bits (k*M))
    (hP : 2*a*{c | badPos w t lab c}.ncard ≤ M^k)
    (hQ : 2*{y : Col (k*M) q | badNeg (k := k) (M := M) w t lab y}.ncard ≤ q^(k*M)) :
    ∃ r : Fin E → Pt k M × Pt k M, (∀ j, (r j).1 ≠ (r j).2) ∧
      (a:ℝ)*prob (fun P : Fin k → Fin M => ¬ gate w t (fun j => markP P (r j))) ≤ 1/2 ∧
      prob (fun y : Clr k M q => gate w t (fun j => markQ y (r j))) ≤ 1/2 := by
  classical
  choose u v ho hv using (fun j => sorted ((numbering (k*M)).symm (lab j)))
  let r (j : Fin E) := (finProdFinEquiv.symm (u j),finProdFinEquiv.symm (v j))
  have uniqP {c : Fin k → Fin M} {x} (hx : posSpec c x) : x = planted (transV c) :=
    funext fun j => (hx j).trans ((plantedSpec c j).symm)
  have uniqQ {y : Col (k*M) q} {x} (hx : negSpec y x) : x = graphOf y :=
    funext fun j => (hx j).trans ((colorSpec y j).symm)
  have sp (P : Fin k → Fin M) (j : Fin E) :
      planted (transV P) (lab j) = true ↔ markP P (r j) := by
    simp only [planted,decide_eq_true_eq,hv,Finset.insert_subset_iff,Finset.singleton_subset_iff,transMem]
    rfl
  have sq (y : Clr k M q) (j : Fin E) :
      graphOf (flatten k M q y) (lab j) = true ↔ markQ y (r j) := by
    simp only [graphOf,decide_eq_true_eq,hv,rainPair _ _ (ho j).ne]
    rfl
  have ep : (fun P : Fin k → Fin M => ¬ gate w t (fun j => markP P (r j))) = badPos w t lab := by
    funext P
    apply propext
    constructor
    · intro h x hx
      rw [uniqP hx]
      simpa only [sp] using h
    · intro h
      simpa only [sp] using h _ (plantedSpec P)
  have eqn (y : Clr k M q) :
      gate w t (fun j => markQ y (r j)) ↔ badNeg (k := k) (M := M) w t lab (flatten k M q y) := by
    constructor
    · intro h x hx
      rw [uniqQ hx]
      simpa only [sq] using h
    · intro h
      simpa only [sq] using h _ (colorSpec _)
  refine ⟨r,fun j h => (ho j).ne (finProdFinEquiv.symm.injective h),?_,?_⟩
  · rw [ep,probCount,← mul_div_assoc,div_le_div_iff₀ (by exact_mod_cast Fintype.card_pos) (by norm_num)]
    have h : (2:ℝ)*a*({c | badPos w t lab c}.ncard : ℝ) ≤ (M:ℝ)^k := by exact_mod_cast hP
    simpa only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,one_mul] using (by linarith : (a:ℝ)*({c | badPos w t lab c}.ncard : ℝ)*2 ≤ (M:ℝ)^k)
  · have he : (fun y : Clr k M q => gate w t (fun j => markQ y (r j))) =
        (fun y => badNeg (k := k) (M := M) w t lab (flatten k M q y)) := funext fun y => propext (eqn y)
    rw [he]
    change avg (fun y => ind (badNeg (k := k) (M := M) w t lab (flatten k M q y))) ≤ _
    rw [avgEquiv (flatten k M q) (fun y => ind (badNeg (k := k) (M := M) w t lab y))]
    change prob (badNeg (k := k) (M := M) (q := q) w t lab) ≤ _
    rw [probCount,div_le_div_iff₀ (by exact_mod_cast Fintype.card_pos) (by norm_num)]
    simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,one_mul]
    rw [mul_comm]
    exact_mod_cast hQ

end PEqualNP.Outside.L_clb_524

theorem PEqualNP.Outside.L_clb_524 : ∀ (k M E d : ℕ) (w : Fin E → (Fin d → ZMod 2)) (σ : Fin d → ZMod 2)
  (lab : Fin E → Fin (k * M * (k * M - 1) / 2)),
  2 * Nat.ceil ((241 / 100 : ℝ) * (((k * M : ℕ) : ℝ) * Real.logb 2 ((k - 1 : ℕ) : ℝ) +
        Real.logb 2 ((Nat.ceil ((k : ℝ) * Real.logb 2 (M : ℝ)) + 2 : ℕ) : ℝ) + 1)) *
      {P : Fin k → Fin M | ∀ x : Fin (k * M * (k * M - 1) / 2) → Bool,
        (∀ e : Fin (k * M * (k * M - 1) / 2), x e = decide (∃ u₁ u₂ : Fin (k * M),
          (u₁ : ℕ) < (u₂ : ℕ) ∧ (u₂ : ℕ) * ((u₂ : ℕ) - 1) / 2 + (u₁ : ℕ) = (e : ℕ) ∧
          u₁ ∈ Finset.univ.image (fun i : Fin k => finProdFinEquiv (i, P i)) ∧
          u₂ ∈ Finset.univ.image (fun i : Fin k => finProdFinEquiv (i, P i)))) →
        σ ∉ Submodule.span (ZMod 2) (Set.image w {j : Fin E | x (lab j) = true})}.ncard ≤ M ^ k →
  2 * {χ : Fin (k * M) → Fin (k - 1) | ∀ x : Fin (k * M * (k * M - 1) / 2) → Bool,
        (∀ e : Fin (k * M * (k * M - 1) / 2), x e = decide (∃ u₁ u₂ : Fin (k * M),
          (u₁ : ℕ) < (u₂ : ℕ) ∧ (u₂ : ℕ) * ((u₂ : ℕ) - 1) / 2 + (u₁ : ℕ) = (e : ℕ) ∧ χ u₁ ≠ χ u₂)) →
        σ ∈ Submodule.span (ZMod 2) (Set.image w {j : Fin E | x (lab j) = true})}.ncard ≤
    (k - 1) ^ (k * M) →
  8 * ((k - 1 : ℕ) : ℝ) * Real.log (3 * (k : ℝ) * ((k - 1 : ℕ) : ℝ)) ≤ (M : ℝ) →
  ∃ (s d' : ℕ) (v : Fin s → (Fin d' → ZMod 2)) (τ : Fin d' → ZMod 2)
    (ℓ : Fin s → (Fin k × Fin (M / (2 * (k - 1)) * (k - 1))) × (Fin k × Fin (M / (2 * (k - 1)) * (k - 1)))),
    s ≤ (Nat.ceil ((k : ℝ) * Real.logb 2 (M : ℝ)) + 2) *
        Nat.ceil ((241 / 100 : ℝ) * (((k * M : ℕ) : ℝ) * Real.logb 2 ((k - 1 : ℕ) : ℝ) +
          Real.logb 2 ((Nat.ceil ((k : ℝ) * Real.logb 2 (M : ℝ)) + 2 : ℕ) : ℝ) + 1)) * E ∧
    (∀ j : Fin s, (ℓ j).1.1 ≠ (ℓ j).2.1) ∧
    (∀ c : Fin k → Fin (M / (2 * (k - 1)) * (k - 1)),
      τ ∈ Submodule.span (ZMod 2) (Set.image v {j : Fin s |
        c (ℓ j).1.1 = (ℓ j).1.2 ∧ c (ℓ j).2.1 = (ℓ j).2.2})) ∧
    (∀ χ : Fin k × Fin (M / (2 * (k - 1)) * (k - 1)) → Fin (k - 1),
      (∀ (i : Fin k) (col : Fin (k - 1)),
        (Finset.univ.filter (fun u : Fin (M / (2 * (k - 1)) * (k - 1)) => χ (i, u) = col)).card =
          M / (2 * (k - 1))) →
      τ ∉ Submodule.span (ZMod 2) (Set.image v {j : Fin s | χ (ℓ j).1 ≠ χ (ℓ j).2})) := by
  open PEqualNP.Outside.L_clb_524 in
  classical
  intro k M E d w σ lab hP hQ hsize
  by_cases hk : k = 0
  · subst k
    have he : E = 0 := by
      by_contra h
      have j := (lab ⟨0,Nat.pos_of_ne_zero h⟩).isLt
      simp at j
    subst E
    by_cases hσ : σ = 0
    · simp [hσ] at hQ
    · have he (x : Bits (0*M) → Bool) : w '' {j | x (lab j) = true} = ∅ :=
        Set.image_eq_empty.mpr (Set.eq_empty_of_isEmpty _)
      simp only [he,Submodule.span_empty,Submodule.mem_bot,hσ,not_false_eq_true,implies_true] at hP
      norm_num at hP
  let q := k-1
  let b := M/(2*q)
  let N := b*q
  by_cases hN : N = 0
  · refine ⟨0,1,Fin.elim0,fun _ => 1,Fin.elim0,Nat.zero_le _,(fun j => j.elim0),?_,?_⟩
    · intro c
      have hc := (c ⟨0,Nat.pos_of_ne_zero hk⟩).isLt
      change _ < N at hc
      omega
    · intro χ _
      simp only [Set.image_eq_empty.mpr (Set.eq_empty_of_isEmpty _),Submodule.span_empty,Submodule.mem_bot]
      exact fun h => one_ne_zero (congrFun h 0)
  have hq : 0 < q := by by_contra! h; simp [N,show q = 0 by omega] at hN
  have hM : 0 < M := by by_contra! h; simp [N,b,show M = 0 by omega] at hN
  have hNM : N ≤ M := (Nat.mul_le_mul_left b (show q ≤ 2*q by omega)).trans (Nat.div_mul_le_self ..)
  let _ : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
  let _ : Nonempty (Fin q) := ⟨⟨0,hq⟩⟩
  obtain ⟨r,hr,hp,hn⟩ := extractRows (k := k) (q := q) (a := repeatA (k*M) q (repeatT k M)) w σ lab hP hQ
  obtain ⟨s,D,v,τ,l,hs,hc,hcol⟩ := assemble (Nat.pos_of_ne_zero hk) hM hq hNM hsize w σ r hr hp hn
  exact ⟨s,D,v,τ,fun j => (l j).val,hs,fun j => (l j).property,hc,fun χ hh => hcol (fun i u => χ (i,u)) hh⟩
