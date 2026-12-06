import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2204_aux

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity.NestedCover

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

abbrev Mask (n : Nat) := Finset (Fin n)

def Valid (n : Nat) (gs : List Gate) :=
  (∀ g ∈ gs, g.op = GateOp.or ∧ g.inputs.length = 2) ∧ ReadsBack n ⟨gs,0⟩

def Has {n : Nat} (gs : List Gate) (S : Mask n) :=
  ∃ i < n+gs.length, ∀ x : Fin n → Bool,
    (W gs (List.ofFn x)).getD i false = decide (∃ j ∈ S, x j = true)

theorem preserve {n : Nat} {gs : List Gate} {S : Mask n} (h : Has gs S) (tail : List Gate) :
    Has (gs++tail) S := by
  obtain ⟨i,hi,he⟩ := h
  refine ⟨i,by simp; omega, fun x => ?_⟩
  rw [W_getD_prefix _ _ _ _ (by simpa using hi),he]

theorem join {n : Nat} {gs : List Gate} {A B : Mask n}
    (vg : Valid n gs) (ha : Has gs A) (hb : Has gs B) :
    ∃ g : Gate, Valid n (gs++[g]) ∧ Has (gs++[g]) (A ∪ B) := by
  obtain ⟨a,ha,ea⟩ := ha
  obtain ⟨b,hb,eb⟩ := hb
  let g := Gate.mk .or [a,b]
  refine ⟨g,⟨?_,?_⟩,n+gs.length,by simp,?_⟩
  · intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact vg.1 v hv
    · simp [g,List.mem_singleton.mp hv]
  · intro j hj i hi
    change j < (gs++[g]).length at hj
    change i ∈ ((gs++[g]).getD j _).inputs at hi
    by_cases h : j < gs.length
    · simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left h] at hi
      exact vg.2 j h i hi
    · have he : j = gs.length := by simp at hj; omega
      subst j
      simp [g,List.getD_eq_getElem?_getD] at hi
      rcases hi with rfl | rfl <;> assumption
  · intro x
    have h := W_last gs g (List.ofFn x)
    simp only [List.length_ofFn] at h
    rw [h]
    simp [g,GateOp.eval,Finset.mem_union]
    grind

theorem combineErase {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (u v : α) (huv : u ≠ v) (f : α → Finset β) (h : u ∈ S ↔ v ∈ S) :
    (S.erase v).biUnion (fun x => if x = u then f u ∪ f v else f x) = S.biUnion f := by
  ext z
  simp only [Finset.mem_biUnion,Finset.mem_erase]
  constructor
  · rintro ⟨x,⟨_,hx⟩,hz⟩
    split at hz
    · subst x
      rcases Finset.mem_union.mp hz with hz | hz
      · exact ⟨u,hx,hz⟩
      · exact ⟨v,h.mp hx,hz⟩
    · exact ⟨x,hx,hz⟩
  · rintro ⟨x,hx,hz⟩
    by_cases he : x = v
    · subst x
      exact ⟨u,⟨huv,h.mpr hx⟩,by simp [hz]⟩
    · refine ⟨x,⟨he,hx⟩,?_⟩
      split
      · subst x; exact Finset.mem_union_left _ hz
      · exact hz


theorem cherry {α : Type*} [DecidableEq α] (U : Finset α) (F : Finset (Finset α))
    (hu : 2 ≤ U.card) (hsub : ∀ S ∈ F, S ⊆ U)
    (hc : ∀ S ∈ F, ∀ T ∈ F, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S ∨ S ∪ T = U) :
    ∃ i ∈ U, ∃ j ∈ U, i ≠ j ∧
      ∀ S ∈ F, 2 ≤ S.card → 2 ≤ (U \ S).card → (i ∈ S ↔ j ∈ S) := by
  classical
  obtain ⟨r,hr⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
  let side := fun (S : Finset α) => if r ∈ S then U \ S else S
  let D := (F.image side).filter fun S => 2 ≤ S.card
  have hs (S) (h : S ∈ F) : side S ⊆ U ∧ r ∉ side S := by
    dsimp [side]
    split
    · exact ⟨Finset.sdiff_subset, by simp_all⟩
    · exact ⟨hsub S h, by assumption⟩
  have hl (S) (hS : S ∈ F) (T) (hT : T ∈ F) :
      Disjoint (side S) (side T) ∨ side S ⊆ side T ∨ side T ⊆ side S := by
    have h := hc S hS T hT
    have h1 := hsub S hS
    have h2 := hsub T hT
    by_contra! hf
    obtain ⟨x,hx,hx'⟩ := Finset.not_disjoint_iff.mp hf.1
    obtain ⟨y,hy,hy'⟩ := Finset.not_subset.mp hf.2.1
    obtain ⟨z,hz,hz'⟩ := Finset.not_subset.mp hf.2.2
    have hxu := (hs S hS).1 hx
    have hyu := (hs S hS).1 hy
    have hzu := (hs T hT).1 hz
    dsimp [side] at hx hx' hy hy' hz hz'
    by_cases hrs : r ∈ S <;> by_cases hrt : r ∈ T <;>
      simp only [hrs, hrt, ite_true, ite_false, Finset.mem_sdiff, hyu, hzu, true_and,
        not_not] at hx hx' hy hy' hz hz' <;>
      rcases h with h | h | h | h
    all_goals
      simp only [Finset.disjoint_left, Finset.subset_iff, Finset.ext_iff, Finset.mem_union] at h
      have hR := @h r
      have hX := @h x
      have hY := @h y
      have hZ := @h z
      clear * - hR hX hY hZ hrs hrt hx hx' hy hy' hz hz' hr hxu hyu hzu
      grind only
  by_cases hD : D.Nonempty
  · obtain ⟨M,hM,hm⟩ := Finset.exists_min_image D Finset.card hD
    obtain ⟨hM,h2⟩ := Finset.mem_filter.mp hM
    obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp hM
    obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp (by omega : 1 < (side S).card)
    refine ⟨i,(hs S hS).1 hi,j,(hs S hS).1 hj,hij,?_⟩
    intro T hT ht ht'
    have ht2 : 2 ≤ (side T).card := by dsimp [side]; split <;> assumption
    have hmin := hm (side T) (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hT, ht2⟩)
    have hiff : i ∈ side T ↔ j ∈ side T := by
      rcases hl S hS T hT with h | h | h
      · exact ⟨fun z => False.elim (Finset.disjoint_left.mp h hi z),
               fun z => False.elim (Finset.disjoint_left.mp h hj z)⟩
      · exact ⟨fun _ => h hj, fun _ => h hi⟩
      · have he := Finset.eq_of_subset_of_card_le h hmin
        rw [he]
        exact iff_of_true hi hj
    have hiu := (hs S hS).1 hi
    have hju := (hs S hS).1 hj
    dsimp [side] at hiff
    split at hiff <;> simp_all
    exact not_iff_not.mp hiff
  · obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp (by omega : 1 < U.card)
    refine ⟨i,hi,j,hj,hij,?_⟩
    intro T hT ht ht'
    exfalso
    apply hD
    refine ⟨side T, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hT, ?_⟩⟩
    dsimp [side]
    split <;> assumption

theorem singled {α : Type*} [DecidableEq α] {U S : Finset α} (_hS : S ⊆ U)
    {u v : α} (hu : u ∈ U) (hv : v ∈ U) (h : ¬ (u ∈ S ↔ v ∈ S))
    (hc : S.card = 1 ∨ (U \ S).card = 1) :
    S = {u} ∨ S = {v} ∨ U \ S = {u} ∨ U \ S = {v} := by
  have pick (R : Finset α) (hr : R.card = 1) (he : ¬ (u ∈ R ↔ v ∈ R)) :
      R = {u} ∨ R = {v} := by
    obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp hr
    simp_all
    tauto
  rcases hc with hc | hc
  · exact (pick S hc h).imp_right Or.inl
  · exact Or.inr (Or.inr (pick _ hc (by simp [hu,hv]; tauto)))

theorem build {α : Type*} [DecidableEq α] {n : Nat} (U : Finset α) (F : Finset (Finset α))
    (f : α → Mask n) (gs : List Gate) (vg : Valid n gs)
    (hf : ∀ x ∈ U, Has gs (f x)) (hu : 2 ≤ U.card) (hsub : ∀ S ∈ F, S ⊆ U)
    (hc : ∀ S ∈ F, ∀ T ∈ F, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S ∨ S ∪ T = U) :
    ∃ tail : List Gate, Valid n (gs++tail) ∧ tail.length ≤ 3*U.card-6 ∧
      ∀ S ⊆ U, S.Nonempty → (U \ S).Nonempty → S ∈ F ∨ S.card = 1 →
        Has (gs++tail) (S.biUnion f) ∧ Has (gs++tail) ((U \ S).biUnion f) := by
  classical
  by_cases h2 : U.card = 2
  · refine ⟨[],by simpa,by simp,?_⟩
    intro S hs hn hm _
    have hcard := Finset.card_sdiff_of_subset hs
    have := Finset.card_pos.mpr hn
    have := Finset.card_pos.mpr hm
    obtain ⟨u,he⟩ := Finset.card_eq_one.mp (show S.card = 1 by omega)
    obtain ⟨v,he'⟩ := Finset.card_eq_one.mp (show (U \ S).card = 1 by omega)
    have hu : u ∈ U := hs (by simp [he])
    have hv : v ∈ U := (Finset.mem_sdiff.mp (show v ∈ U \ S by simp [he'])).1
    rw [he',he]
    simpa using And.intro (hf u hu) (hf v hv)
  obtain ⟨u,hu',v,hv,huv,hsplit⟩ := cherry U F hu hsub hc
  let U' := U.erase v
  let F' := F.image (fun S => S.erase v)
  let f' := fun x => if x = u then f u ∪ f v else f x
  obtain ⟨g1,vg1,h1⟩ := join vg (hf u hu') (hf v hv)
  have cu : U'.card = U.card-1 := Finset.card_erase_of_mem hv
  have sub' (S) (hS : S ∈ F') : S ⊆ U' := by
    obtain ⟨B,hB,he⟩ := Finset.mem_image.mp hS
    rw [← he]
    exact Finset.erase_subset_erase _ (hsub _ hB)
  have comp' (S) (hS : S ∈ F') (T) (hT : T ∈ F') :
      Disjoint S T ∨ S ⊆ T ∨ T ⊆ S ∨ S ∪ T = U' := by
    obtain ⟨S,hs,rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨T,ht,rfl⟩ := Finset.mem_image.mp hT
    rcases hc S hs T ht with H | H | H | H
    · exact Or.inl (H.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _))
    · exact Or.inr (Or.inl (Finset.erase_subset_erase _ H))
    · exact Or.inr (Or.inr (Or.inl (Finset.erase_subset_erase _ H)))
    · right; right; right
      ext x
      simp [U',← H,Finset.mem_erase]
      tauto
  have hfu (x) (hx : x ∈ U') : Has (gs++[g1]) (f' x) := by
    by_cases he : x = u
    · simpa [f',he] using h1
    · simpa [f',he] using preserve (hf x (Finset.mem_erase.mp hx).2) [g1]
  obtain ⟨tail,vg2,hlen,good⟩ := build U' F' f' (gs++[g1]) vg1 hfu (by omega) sub' comp'
  let R := U'.erase u
  have hum : u ∈ U' := Finset.mem_erase.mpr ⟨huv,hu'⟩
  have hrc : R.card = U'.card-1 := Finset.card_erase_of_mem hum
  have hRs : U' \ {u} = R := by ext x; simp [R]; tauto
  have hcov := (good {u} (by simpa using hum) (by simp) (by
    rw [hRs]; exact Finset.card_pos.mp (by omega)) (Or.inr (by simp))).2
  rw [hRs] at hcov
  let outside := R.biUnion f
  have hor : R.biUnion f' = outside := by
    apply Finset.biUnion_congr rfl
    intro x hx
    simp [f',(Finset.mem_erase.mp hx).1]
  rw [hor] at hcov
  let G := (gs++[g1])++tail
  have hau : Has G (f u) := preserve (preserve (hf _ hu') _) _
  have hav : Has G (f v) := preserve (preserve (hf _ hv) _) _
  obtain ⟨g2,vg3,hnu⟩ := join vg2 hcov hav
  obtain ⟨g3,vg4,hnv⟩ := join vg3 (preserve hcov [g2]) (preserve hau [g2])
  let tail' := [g1] ++ tail ++ [g2] ++ [g3]
  have same : gs++tail' = ((G++[g2])++[g3]) := by simp [G,tail',List.append_assoc]
  refine ⟨tail',same ▸ vg4,by simp [tail']; omega,?_⟩
  intro S hs hnon hrest hreq
  rw [same]
  have keep {A : Mask n} (h : Has G A) := preserve (preserve h [g2]) [g3]
  by_cases he : u ∈ S ↔ v ∈ S
  · have hr : u ∈ U \ S ↔ v ∈ U \ S := by simp [hu',hv,he]
    have non (X : Finset α) (hx : X.Nonempty) (he : u ∈ X ↔ v ∈ X) : (X.erase v).Nonempty := by
      obtain ⟨x,hx⟩ := hx
      by_cases h : x = v
      · exact ⟨u,Finset.mem_erase.mpr ⟨huv,he.mpr (h ▸ hx)⟩⟩
      · exact ⟨x,Finset.mem_erase.mpr ⟨h,hx⟩⟩
    have hd : U' \ S.erase v = (U \ S).erase v := by
      ext x; simp [U',Finset.mem_erase]; tauto
    have req : S.erase v ∈ F' ∨ (S.erase v).card = 1 := by
      rcases hreq with h | h
      · exact Or.inl (Finset.mem_image_of_mem _ h)
      · right
        obtain ⟨x,hx⟩ := Finset.card_eq_one.mp h
        subst S
        simp at he
        have hx : v ≠ x := by grind
        simp [hx]
    obtain ⟨ha,hb⟩ := good (S.erase v) (Finset.erase_subset_erase _ hs) (non S hnon he)
      (hd ▸ non _ hrest hr) req
    rw [hd] at hb
    rw [combineErase S u v huv f he] at ha
    rw [combineErase (U \ S) u v huv f hr] at hb
    exact ⟨keep ha,keep hb⟩
  · have hc' : S.card = 1 ∨ (U \ S).card = 1 := by
      rcases hreq with hm | hm
      · have hpos := Finset.card_pos.mpr hnon
        have hpos' := Finset.card_pos.mpr hrest
        by_contra! H
        exact he (hsplit S hm (by omega) (by omega))
      · exact Or.inl hm
    have hxu : U \ {u} = insert v R := by ext x; simp [R,U',Finset.mem_erase]; grind
    have hxv : U \ {v} = insert u R := by ext x; simp [R,U',Finset.mem_erase]; grind
    have posu := keep hau
    have posv := keep hav
    have negu := preserve hnu [g3]
    change Has _ (outside ∪ f u) at hnv
    have H1 : Has ((G++[g2])++[g3]) (({u} : Finset α).biUnion f) ∧
        Has ((G++[g2])++[g3]) ((U \ {u}).biUnion f) := by
      simpa [G,hxu,Finset.union_comm,outside] using And.intro posu negu
    have H2 : Has ((G++[g2])++[g3]) (({v} : Finset α).biUnion f) ∧
        Has ((G++[g2])++[g3]) ((U \ {v}).biUnion f) := by
      simpa [G,hxv,Finset.union_comm,outside] using And.intro posv hnv
    have hd : U \ (U \ S) = S := by ext x; simp; grind
    rcases singled hs hu' hv he hc' with H | H | H | H
    · exact H ▸ H1
    · exact H ▸ H2
    · simpa only [← H,hd] using H1.symm
    · simpa only [← H,hd] using H2.symm
termination_by U.card
decreasing_by
  rw [Finset.card_erase_of_mem hv]
  omega


end PEqualNP.Outside.L_lib_2204_aux

theorem PEqualNP.Outside.L_lib_2204 :
∀ (n : Nat) (F : Finset (Finset (Fin n))), 2 ≤ n →
  (∀ S ∈ F, S.Nonempty ∧ S ≠ Finset.univ) →
  (∀ S ∈ F, ∀ T ∈ F, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S ∨ S ∪ T = Finset.univ) →
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ g.inputs.length = 2) ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack n C ∧ C.size ≤ 3*n-6 ∧
    ∀ S : Finset (Fin n), S ∈ F ∨ S.card = 1 → ∃ pos neg : Nat,
      pos < n+C.size ∧ neg < n+C.size ∧ ∀ x : Fin n → Bool,
        (C.wires (List.ofFn x)).getD pos false = decide (∃ i : Fin n, i ∈ S ∧ x i = true) ∧
        (C.wires (List.ofFn x)).getD neg false = decide (∃ i : Fin n, i ∉ S ∧ x i = true) := by
  classical
  intro n F hn hF hc
  let f := fun i : Fin n => ({i} : Finset (Fin n))
  have vh : PEqualNP.Outside.L_lib_2204_aux.Valid n [] := ⟨by simp,by
    intro j hj
    exact False.elim (Nat.not_lt_zero j hj)⟩
  have hf (i : Fin n) (_ : i ∈ (Finset.univ : Finset (Fin n))) :
      PEqualNP.Outside.L_lib_2204_aux.Has [] (f i) := by
    refine ⟨i.val,by simp,?_⟩
    intro x
    simp [PEqualNP.Outside.L_lib_2204_aux.W,f,List.getD_eq_getElem?_getD,i.isLt]
  obtain ⟨gs,vg,hlen,out⟩ := PEqualNP.Outside.L_lib_2204_aux.build Finset.univ F f [] vh hf
    (by simpa using hn) (fun _ _ => Finset.subset_univ _) hc
  simp only [List.nil_append,Finset.card_univ,Fintype.card_fin] at vg hlen out
  refine ⟨⟨gs,0⟩,vg.1,vg.2,hlen,?_⟩
  intro S hS
  have hp : S.Nonempty ∧ S ≠ Finset.univ := by
    rcases hS with hm | hm
    · exact hF _ hm
    · exact ⟨Finset.card_pos.mp (by omega), fun he => by simp [he] at hm; omega⟩
  have hne : (Finset.univ \ S).Nonempty := by
    apply Finset.sdiff_nonempty.mpr
    exact fun he => hp.2 (Finset.Subset.antisymm (Finset.subset_univ _) he)
  obtain ⟨⟨i,hi,hei⟩,⟨j,hj,hej⟩⟩ := out S (Finset.subset_univ _) hp.1 hne hS
  refine ⟨i,j,hi,hj,fun x => ⟨?_,?_⟩⟩
  · simpa [f,PEqualNP.Outside.L_lib_2204_aux.W,PEqualNP.CircuitLowerBounds.Circuit.wires]
      using hei x
  · simpa [f,PEqualNP.Outside.L_lib_2204_aux.W,PEqualNP.CircuitLowerBounds.Circuit.wires]
      using hej x
