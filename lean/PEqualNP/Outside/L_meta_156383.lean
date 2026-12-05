import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156383

open ReadOnceFormula
open Classical

abbrev Forest {n : ℕ} (G : SimpleGraph (Fin n)) :=
  ∀ S : Finset (Fin n), S.Nonempty →
    ∃ v ∈ S, ∀ a ∈ S, ∀ b ∈ S, G.Adj v a → G.Adj v b → a = b

theorem edge_exists {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (h : 0 < G.edgeFinset.card) : ∃ a b, G.Adj a b := by
  obtain ⟨e,he⟩ := Finset.card_pos.1 h
  induction e using Sym2.inductionOn with
  | _ a b => exact ⟨a,b,G.mem_edgeSet.1 (SimpleGraph.mem_edgeFinset.1 he)⟩

def activeVerts {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Finset (Fin n) :=
  Finset.univ.filter fun a => ∃ b, G.Adj a b

theorem mem_active {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {a : Fin n} :
    a ∈ activeVerts G ↔ ∃ b, G.Adj a b := by simp [activeVerts]

theorem incident_image {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    (G.edgeFinset.filter fun e => v ∈ e) ⊆ (G.neighborFinset v).image (fun w => s(v,w)) := by
  intro e he
  obtain ⟨hg,hv⟩ := Finset.mem_filter.1 he
  obtain ⟨w,rfl⟩ := Sym2.mem_iff_exists.1 hv
  exact Finset.mem_image.2 ⟨w,(G.mem_neighborFinset v w).2 ((G.mem_edgeSet).1
    (SimpleGraph.mem_edgeFinset.1 hg)),rfl⟩

def cutVertex {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : SimpleGraph (Fin n) where
  Adj a b := G.Adj a b ∧ a ≠ v ∧ b ≠ v
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

theorem cut_edges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n)
    [DecidableRel (cutVertex G v).Adj] :
    G.edgeFinset.card ≤ (cutVertex G v).edgeFinset.card + (G.neighborFinset v).card := by
  classical
  let I := G.edgeFinset.filter fun e => v ∈ e
  have sub : G.edgeFinset ⊆ (cutVertex G v).edgeFinset ∪ I := by
    intro e
    induction e using Sym2.inductionOn with
    | _ a b =>
      intro he
      by_cases hv : v ∈ s(a,b)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨he,hv⟩)
      · have h := G.mem_edgeSet.1 (SimpleGraph.mem_edgeFinset.1 he)
        apply Finset.mem_union_left
        apply SimpleGraph.mem_edgeFinset.2
        apply (cutVertex G v).mem_edgeSet.2
        exact ⟨h,fun e => hv (Sym2.mem_iff.2 (Or.inl e.symm)),
          fun e => hv (Sym2.mem_iff.2 (Or.inr e.symm))⟩
  have hi : I.card ≤ (G.neighborFinset v).card :=
    (Finset.card_le_card (incident_image G v)).trans Finset.card_image_le
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (by omega))

theorem cut_active_subset {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n)
    [DecidableRel (cutVertex G v).Adj] : activeVerts (cutVertex G v) ⊆ activeVerts G := by
  intro a ha
  obtain ⟨b,hab⟩ := mem_active.1 ha
  exact mem_active.2 ⟨b,hab.1⟩

theorem cut_center_inactive {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    [DecidableRel (cutVertex G v).Adj] : v ∉ activeVerts (cutVertex G v) := by
  intro h
  obtain ⟨_,h⟩ := mem_active.1 h
  exact h.2.1 rfl

theorem cut_decreases {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u v : Fin n)
    (huv : G.Adj u v) [DecidableRel (cutVertex G v).Adj] :
    (activeVerts (cutVertex G v)).card < (activeVerts G).card :=
  Finset.card_lt_card ((Finset.ssubset_iff_of_subset (cut_active_subset G v)).2
    ⟨v,mem_active.2 ⟨u,huv.symm⟩,cut_center_inactive G v⟩)


abbrev Cover {n} (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) :=
  ∀ a b, G.Adj a b → a ∈ T ∨ b ∈ T

theorem subforest {n} {G H : SimpleGraph (Fin n)} (hf : Forest G)
    (sub : ∀ a b, H.Adj a b → G.Adj a b) : Forest H := by
  intro S hS
  obtain ⟨v,hv,h⟩ := hf S hS
  exact ⟨v,hv,fun a ha b hb x y => h a ha b hb (sub _ _ x) (sub _ _ y)⟩

theorem forest_count {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hf : Forest G)
    (he : ∃ a b, G.Adj a b) : G.edgeFinset.card + 1 ≤ (activeVerts G).card := by
  classical
  obtain ⟨a,b,hab⟩ := he
  have ha : a ∈ activeVerts G := mem_active.2 ⟨b,hab⟩
  have hb : b ∈ activeVerts G := mem_active.2 ⟨a,hab.symm⟩
  by_cases small : G.edgeFinset.card ≤ 1
  · have h : 1 < (activeVerts G).card := Finset.one_lt_card.mpr ⟨a,ha,b,hb,hab.ne⟩
    omega
  obtain ⟨v,hv,leaf⟩ := hf (activeVerts G) ⟨a,ha⟩
  obtain ⟨p,hp⟩ := mem_active.1 hv
  have deg : (G.neighborFinset v).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro u hu w hw
    obtain hu := (G.mem_neighborFinset v u).1 hu
    obtain hw := (G.mem_neighborFinset v w).1 hw
    exact leaf u (mem_active.2 ⟨v,hu.symm⟩) w (mem_active.2 ⟨v,hw.symm⟩) hu hw
  let H := cutVertex G v
  have edges : G.edgeFinset.card ≤ H.edgeFinset.card + 1 :=
    (cut_edges G v).trans (Nat.add_le_add_left deg _)
  have d : (activeVerts H).card < (activeVerts G).card := cut_decreases G p v hp.symm
  have rest := forest_count H (subforest hf (fun _ _ h => h.1))
    (edge_exists (G := H) (by omega))
  omega
termination_by (activeVerts G).card

def single {n} (a i : Fin n) := decide (i = a)
def pair {n} (a b i : Fin n) := decide (i = a ∨ i = b)

theorem pair_comm {n} (a b : Fin n) : pair a b = pair b a := by
  funext i
  simp [pair,or_comm]

abbrev Singles {n} (f : Formula n) := ∀ a, f.eval (single a) = false

abbrev Pairs {n} (G : SimpleGraph (Fin n)) (f : Formula n) :=
  ∀ a b, a ≠ b → (f.eval (pair a b) = true ↔ G.Adj a b)

theorem eval_congr {n} (f : Formula n) (x y : Fin n → Bool)
    (h : ∀ i ∈ f.leaves, x i = y i) : f.eval x = f.eval y := by
  induction f with
  | leaf i => exact h i (by simp [Formula.leaves])
  | node op l r il ir =>
    have hl := il (fun i hi => h i (List.mem_append_left _ hi))
    have hr := ir (fun i hi => h i (List.mem_append_right _ hi))
    cases op <;> simp [Formula.eval,hl,hr]

theorem eval_zero {n} (f : Formula n) : f.eval (fun _ => false) = false := by
  induction f with
  | leaf _ => rfl
  | node op _ _ il ir => cases op <;> simp [Formula.eval,il,ir]

theorem pair_drop {n} (f : Formula n) (a b : Fin n) (h : b ∉ f.leaves) :
    f.eval (pair a b) = f.eval (single a) := by
  apply eval_congr
  intro i hi
  have ne : i ≠ b := fun e => h (e ▸ hi)
  simp [pair,single,ne]

theorem single_mem {n} {f : Formula n} {a : Fin n} (h : f.eval (single a) = true) :
    a ∈ f.leaves := by
  by_contra hn
  have eq := eval_congr f (single a) (fun _ => false) (by
    intro i hi
    simp [single,show i ≠ a from fun e => hn (e ▸ hi)])
  rw [eq,eval_zero] at h
  contradiction

theorem pair_mem {n} {f : Formula n} {a b : Fin n} (h : f.eval (pair a b) = true) :
    a ∈ f.leaves ∨ b ∈ f.leaves := by
  by_cases hb : b ∈ f.leaves
  · exact Or.inr hb
  · rw [pair_drop f a b hb] at h
    exact Or.inl (single_mem h)

theorem active_subset {n} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {f : Formula n}
    (hs : Singles f) (hp : Pairs G f) : activeVerts G ⊆ f.leaves.toFinset := by
  intro a ha
  obtain ⟨b,hab⟩ := mem_active.1 ha
  apply List.mem_toFinset.mpr
  by_contra hn
  have h := (hp a b hab.ne).2 hab
  rw [pair_comm,pair_drop f b a hn,hs] at h
  contradiction

theorem eval_mono {n} (f : Formula n) {x y : Fin n → Bool}
    (sub : ∀ i, x i = true → y i = true) : f.eval x = true → f.eval y = true := by
  induction f with
  | leaf i => exact sub i
  | node op _ _ il ir =>
    cases op <;> simp only [Formula.eval,Bool.and_eq_true,Bool.or_eq_true]
    · exact fun h => ⟨il h.1,ir h.2⟩
    · exact Or.imp il ir

theorem single_pair {n} (f : Formula n) (a b : Fin n) :
    f.eval (single a) = true → f.eval (pair a b) = true := by
  apply eval_mono
  intro i h
  simpa only [pair,decide_eq_true_eq] using Or.inl (of_decide_eq_true h)

theorem no_square {n} {G : SimpleGraph (Fin n)} (hf : Forest G) {a b u v : Fin n}
    (ha : a ≠ b) (hu : u ≠ v) (h₁ : G.Adj a u) (h₂ : G.Adj a v)
    (h₃ : G.Adj b u) (h₄ : G.Adj b v) : False := by
  let S : Finset (Fin n) := {a,b,u,v}
  have ma : a ∈ S := by simp [S]
  have mb : b ∈ S := by simp [S]
  have mu : u ∈ S := by simp [S]
  have mv : v ∈ S := by simp [S]
  obtain ⟨w,hw,h⟩ := hf S ⟨a,ma⟩
  simp only [S,Finset.mem_insert,Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact hu (h u mu v mv h₁ h₂)
  · exact hu (h u mu v mv h₃ h₄)
  · exact ha (h a ma b mb h₁.symm h₃.symm)
  · exact ha (h a ma b mb h₂.symm h₄.symm)

theorem and_free {n} {l r : Formula n} {a b : Fin n}
    (ha : ¬ (a ∈ l.leaves ∧ a ∈ r.leaves)) (hb : ¬ (b ∈ l.leaves ∧ b ∈ r.leaves))
    (hl : l.eval (pair a b) = true) (hr : r.eval (pair a b) = true) :
    (l.eval (single a) = true ∧ r.eval (single b) = true) ∨
    (l.eval (single b) = true ∧ r.eval (single a) = true) := by
  rcases pair_mem hl with al | bl <;> rcases pair_mem hr with ar | br
  · exact (ha ⟨al,ar⟩).elim
  · rw [pair_drop l a b (fun h => hb ⟨h,br⟩)] at hl
    rw [pair_comm,pair_drop r b a (fun h => ha ⟨al,h⟩)] at hr
    exact Or.inl ⟨hl,hr⟩
  · rw [pair_comm,pair_drop l b a (fun h => ha ⟨h,ar⟩)] at hl
    rw [pair_drop r a b (fun h => hb ⟨bl,h⟩)] at hr
    exact Or.inr ⟨hl,hr⟩
  · exact (hb ⟨bl,br⟩).elim

theorem and_lower {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hf : Forest G)
    (l r : Formula n) (hs : Singles (.node .and l r)) (hp : Pairs G (.node .and l r)) :
    ∃ T, Cover G T ∧ G.edgeFinset.card + T.card ≤ (Formula.node .and l r).leaves.length := by
  classical
  by_cases he : ∃ a b, G.Adj a b
  swap
  · have z : G.edgeFinset.card = 0 := by
      by_contra! hz
      exact he (edge_exists (G := G) (by omega))
    exact ⟨∅,fun a b h => (he ⟨a,b,h⟩).elim,by simp [z]⟩
  let A := Finset.univ.filter fun a => l.eval (single a) = true
  let B := Finset.univ.filter fun a => r.eval (single a) = true
  let L := l.leaves.toFinset
  let R := r.leaves.toFinset
  let D := L ∩ R
  have cross (a) (ha : a ∈ A) (b) (hb : b ∈ B) : G.Adj a b := by
    have h₁ := (Finset.mem_filter.mp ha).2
    have h₂ := (Finset.mem_filter.mp hb).2
    have ne : a ≠ b := by
      rintro rfl
      have h := hs a
      simp [Formula.eval,h₁,h₂] at h
    apply (hp a b ne).1
    have hr := single_pair r b a h₂
    rw [pair_comm b a] at hr
    simp [Formula.eval,single_pair l a b h₁,hr]
  have small : A.card ≤ 1 ∨ B.card ≤ 1 := by
    by_contra! h
    obtain ⟨a,ha,b,hb,hn⟩ := Finset.one_lt_card.mp h.1
    obtain ⟨u,hu,v,hv,hm⟩ := Finset.one_lt_card.mp h.2
    exact no_square hf hn hm (cross a ha u hu) (cross a ha v hv)
      (cross b hb u hu) (cross b hb v hv)
  have free (a b) (h : G.Adj a b) (ha : a ∉ D) (hb : b ∉ D) :
      (a ∈ A ∧ b ∈ B) ∨ (b ∈ A ∧ a ∈ B) := by
    simp only [D,L,R,Finset.mem_inter,List.mem_toFinset] at ha hb
    have on := (hp a b h.ne).2 h
    simp only [Formula.eval,Bool.and_eq_true] at on
    simpa only [A,B,Finset.mem_filter,Finset.mem_univ,true_and] using
      and_free ha hb on.1 on.2
  obtain ⟨U,cu,hit⟩ : ∃ U : Finset (Fin n), U.card ≤ 1 ∧
      ∀ a b, G.Adj a b → a ∉ D → b ∉ D → a ∈ U ∨ b ∈ U := by
    rcases small with h | h
    · exact ⟨A,h,fun a b e ha hb => (free a b e ha hb).elim
        (fun p => Or.inl p.1) (fun p => Or.inr p.1)⟩
    · exact ⟨B,h,fun a b e ha hb => (free a b e ha hb).elim
        (fun p => Or.inr p.2) (fun p => Or.inl p.2)⟩
  refine ⟨D ∪ U,?_,?_⟩
  · intro a b h
    by_cases ha : a ∈ D
    · exact Or.inl (Finset.mem_union_left _ ha)
    by_cases hb : b ∈ D
    · exact Or.inr (Finset.mem_union_left _ hb)
    exact (hit a b h ha hb).imp (Finset.mem_union_right _) (Finset.mem_union_right _)
  · have count := forest_count G hf he
    have sub : activeVerts G ⊆ L ∪ R := by
      simpa only [Formula.leaves,List.toFinset_append,L,R] using active_subset hs hp
    have both : (L ∪ R).card + D.card = L.card + R.card :=
      Finset.card_union_add_card_inter L R
    have hl : L.card ≤ l.leaves.length := List.toFinset_card_le _
    have hr : R.card ≤ r.leaves.length := List.toFinset_card_le _
    have union := Finset.card_union_le D U
    have ac := Finset.card_le_card sub
    simp only [Formula.leaves,List.length_append]
    omega

def pairGraph {n} (f : Formula n) : SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧ f.eval (pair a b) = true
  symm := ⟨fun a b h => ⟨h.1.symm,by rw [pair_comm b a]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem pairGraph_pairs {n} (f : Formula n) : Pairs (pairGraph f) f :=
  fun _ _ h => ⟨fun t => ⟨h,t⟩,fun t => t.2⟩

theorem split_edges {n} (G H K : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [DecidableRel H.Adj] [DecidableRel K.Adj]
    (split : ∀ a b, G.Adj a b → H.Adj a b ∨ K.Adj a b) :
    G.edgeFinset.card ≤ H.edgeFinset.card + K.edgeFinset.card := by
  have sub : G.edgeFinset ⊆ H.edgeFinset ∪ K.edgeFinset := by
    intro e
    induction e using Sym2.inductionOn with
    | _ a b =>
      simpa only [Finset.mem_union,SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet]
        using split a b
  exact (Finset.card_le_card sub).trans (Finset.card_union_le _ _)

theorem lower_aux {n} (f : Formula n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hf : Forest G) (hs : Singles f) (hp : Pairs G f) :
    ∃ T, Cover G T ∧ G.edgeFinset.card + T.card ≤ f.leaves.length := by
  classical
  induction f generalizing G with
  | leaf i =>
    have h := hs i
    simp [Formula.eval,single] at h
  | node op l r il ir =>
    cases op with
    | and => exact and_lower G hf l r hs hp
    | or =>
      have split (a b) : G.Adj a b ↔ (pairGraph l).Adj a b ∨ (pairGraph r).Adj a b := by
        by_cases h : a = b
        · subst b
          simp
        · rw [← hp a b h]
          simp [Formula.eval,pairGraph,h]
      have sl (a) := hs a
      have hl : Singles l := by
        intro a
        exact (Bool.or_eq_false_iff.mp (sl a)).1
      have hr : Singles r := by
        intro a
        exact (Bool.or_eq_false_iff.mp (sl a)).2
      obtain ⟨U,hU,cu⟩ := il (pairGraph l)
        (subforest hf (fun a b e => (split a b).2 (Or.inl e))) hl (pairGraph_pairs l)
      obtain ⟨V,hV,cv⟩ := ir (pairGraph r)
        (subforest hf (fun a b e => (split a b).2 (Or.inr e))) hr (pairGraph_pairs r)
      refine ⟨U ∪ V,?_,?_⟩
      · intro a b hab
        rcases (split a b).1 hab with e | e
        · exact (hU _ _ e).imp (Finset.mem_union_left _) (Finset.mem_union_left _)
        · exact (hV _ _ e).imp (Finset.mem_union_right _) (Finset.mem_union_right _)
      · have edges := split_edges G (pairGraph l) (pairGraph r) (fun a b => (split a b).1)
        have cap := Finset.card_union_le U V
        simp only [Formula.leaves,List.length_append]
        omega

theorem formula_lower {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hf : Forest G)
    (f : Formula n) (hs : ∀ a, f.eval (single a) = false)
    (hp : ∀ a b, a ≠ b → f.eval (pair a b) = decide (G.Adj a b)) :
    ∃ T : Finset (Fin n), Cover G T ∧ G.edgeFinset.card + T.card ≤ f.leaves.length := by
  exact lower_aux f G hf hs (by intro a b h; rw [hp a b h,decide_eq_true_eq])

def N {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Finset (Fin n)) (c : Fin n) :
    Finset (Fin n) :=
  Finset.univ.filter (fun w => G.Adj c w ∧ ¬ (w ∈ C ∧ w < c))

theorem edge_N {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {C : Finset (Fin n)}
    (hC : ∀ u v, G.Adj u v → u ∈ C ∨ v ∈ C) {u v : Fin n} (h : G.Adj u v) :
    ∃ c ∈ C, ∃ w ∈ N G C c, (c = u ∧ w = v) ∨ (c = v ∧ w = u) := by
  simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases hC u v h with hu | hv
  · by_cases hv' : v ∈ C ∧ v < u
    · refine ⟨v, hv'.1, u, ⟨h.symm, fun hh => lt_asymm hh.2 hv'.2⟩, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨u, hu, v, ⟨h, hv'⟩, Or.inl ⟨rfl, rfl⟩⟩
  · by_cases hu' : u ∈ C ∧ u < v
    · exact ⟨u, hu'.1, v, ⟨h, fun hh => lt_asymm hh.2 hu'.2⟩, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨v, hv, u, ⟨h.symm, hu'⟩, Or.inr ⟨rfl, rfl⟩⟩

theorem sumN_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Finset (Fin n)) :
    ∑ c ∈ C, (N G C c).card ≤ G.edgeSet.ncard := by
  rw [← Finset.card_sigma]
  have : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  rw [this]
  apply Finset.card_le_card_of_injOn (fun p => s(p.1, p.2))
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_sigma, N, Finset.mem_filter, Finset.mem_univ,
      true_and] at hp
    simp only [Finset.mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact hp.2.1
  · rintro ⟨c, w⟩ hp ⟨c', w'⟩ hq hpq
    simp only [Finset.mem_coe, Finset.mem_sigma, N, Finset.mem_filter, Finset.mem_univ,
      true_and] at hp hq
    rcases Sym2.eq_iff.1 hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h1; subst h2; rfl
    · exfalso
      subst h1; subst h2
      have e1 : ¬ w < c := fun hl => hp.2.2 ⟨hq.1, hl⟩
      have e2 : ¬ c < w := fun hl => hq.2.2 ⟨hp.1, hl⟩
      have : c = w := le_antisymm (not_lt.1 e1) (not_lt.1 e2)
      subst this
      exact G.irrefl hp.2.1

def Realizes {n} (P : (Fin n → Bool) → Prop) (k : ℕ) : Prop :=
  (∀ x, ¬ P x) ∨ ∃ f : Formula n, f.leaves.length ≤ k ∧
    ∀ x, f.eval x = true ↔ P x

theorem realizes_union {n k m} {P Q R : (Fin n → Bool) → Prop}
    (p : Realizes P k) (q : Realizes Q m) (eqv : ∀ x, R x ↔ P x ∨ Q x) :
    Realizes R (k + m) := by
  rcases p with hp | ⟨f,hf,ef⟩ <;> rcases q with hq | ⟨g,hg,eg⟩
  · exact Or.inl (fun x h => ((eqv x).1 h).elim (hp x) (hq x))
  · exact Or.inr ⟨g,by omega,fun x => by simp [eqv x,hp x,eg x]⟩
  · exact Or.inr ⟨f,by omega,fun x => by simp [eqv x,hq x,ef x]⟩
  · exact Or.inr ⟨.node .or f g,by simp [Formula.leaves]; omega,fun x => by
      simp [Formula.eval,eqv x,ef x,eg x]⟩

theorem realizes_any {n} (S : Finset (Fin n)) (P : Fin n → (Fin n → Bool) → Prop)
    (cost : Fin n → ℕ) (each : ∀ a, Realizes (P a) (cost a)) :
    Realizes (fun x => ∃ a ∈ S, P a x) (∑ a ∈ S, cost a) := by
  induction S using Finset.induction_on with
  | empty => exact Or.inl (by simp)
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha]
    apply realizes_union (each a) ih
    intro x
    simp

theorem realize_star {n} (v : Fin n) (S : Finset (Fin n)) :
    Realizes (fun x => x v = true ∧ ∃ w ∈ S, x w = true) (S.card + 1) := by
  have each (w : Fin n) : Realizes (fun x => x w = true) 1 :=
    Or.inr ⟨.leaf w,le_rfl,fun _ => Iff.rfl⟩
  rcases realizes_any S _ _ each with h | ⟨f,hf,ef⟩
  · exact Or.inl (fun x p => h x p.2)
  · simp only [Finset.sum_const,smul_eq_mul,mul_one] at hf
    exact Or.inr ⟨.node .and (.leaf v) f,by simp [Formula.leaves]; omega,fun x => by
      simp [Formula.eval,ef x]⟩

theorem formula_upper {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (he : ∃ a b, G.Adj a b) (T : Finset (Fin n)) (hc : Cover G T) :
    ∃ f : Formula n, f.leaves.length ≤ G.edgeFinset.card + T.card ∧
      (∀ a, f.eval (single a) = false) ∧
      (∀ a b, a ≠ b → f.eval (pair a b) = decide (G.Adj a b)) := by
  classical
  let P (v : Fin n) (x : Fin n → Bool) := x v = true ∧ ∃ w ∈ N G T v, x w = true
  have each (v : Fin n) : Realizes (P v) ((N G T v).card + 1) := realize_star v _
  have graph (x : Fin n → Bool) : (∃ v ∈ T, P v x) ↔
      ∃ a b, G.Adj a b ∧ x a = true ∧ x b = true := by
    constructor
    · rintro ⟨v,_,hv,w,hw,hx⟩
      exact ⟨v,w,(Finset.mem_filter.mp hw).2.1,hv,hx⟩
    · rintro ⟨a,b,hab,ha,hb⟩
      obtain ⟨v,hv,w,hw,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := edge_N hc hab
      · exact ⟨v,hv,ha,w,hw,hb⟩
      · exact ⟨v,hv,hb,w,hw,ha⟩
  rcases realizes_any T _ _ each with h | ⟨f,hf,ef⟩
  · obtain ⟨a,b,hab⟩ := he
    exact (h _ ((graph (fun _ => true)).2 ⟨a,b,hab,rfl,rfl⟩)).elim
  refine ⟨f,?_,?_,?_⟩
  · have bound := sumN_le G T
    rw [← SimpleGraph.coe_edgeFinset,Set.ncard_coe_finset] at bound
    simpa [Finset.sum_add_distrib] using hf.trans (by
      simpa [Finset.sum_add_distrib] using Nat.add_le_add_right bound T.card)
  · intro a
    cases h : f.eval (single a)
    · rfl
    · obtain ⟨u,v,huv,hu,hv⟩ := (graph _).1 ((ef _).1 h)
      simp only [single,decide_eq_true_eq] at hu hv
      exact (huv.ne (hu.trans hv.symm)).elim
  · intro a b _
    rw [Bool.eq_iff_iff,ef,decide_eq_true_eq]
    change (∃ v ∈ T, P v (pair a b)) ↔ G.Adj a b
    rw [graph]
    simp only [pair,decide_eq_true_eq]
    constructor
    · rintro ⟨u,v,h,hu,hv⟩
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact (G.irrefl h).elim
      · exact h
      · exact h.symm
      · exact (G.irrefl h).elim
    · intro h
      exact ⟨a,b,h,Or.inl rfl,Or.inr rfl⟩

theorem formula_exact (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hf : Forest G)
    (he : ∃ a b, G.Adj a b) (c : ℕ) :
    (∃ f : Formula n, f.leaves.length ≤ c ∧ Singles f ∧
      ∀ a b, a ≠ b → f.eval (pair a b) = decide (G.Adj a b)) ↔
      ∃ T, Cover G T ∧ G.edgeFinset.card + T.card ≤ c := by
  constructor
  · rintro ⟨f,len,hs,hp⟩
    obtain ⟨T,ht,cost⟩ := formula_lower G hf f hs hp
    exact ⟨T,ht,cost.trans len⟩
  · rintro ⟨T,ht,cost⟩
    obtain ⟨f,len,hs,hp⟩ := formula_upper G he T ht
    exact ⟨f,len.trans cost,hs,hp⟩

def rwGraph {n : ℕ} (adj : Fin n → Fin n → Bool) (hs : ∀ a b, adj a b = adj b a)
    (hl : ∀ a, adj a a = false) : SimpleGraph (Fin n) where
  Adj := fun a b => adj a b = true
  symm := ⟨fun a b h => by rw [hs b a]; exact h⟩
  loopless := ⟨fun a h => by rw [hl a] at h; exact Bool.false_ne_true h⟩

theorem rwDecide {n : ℕ} (adj : Fin n → Fin n → Bool) (hs : ∀ a b, adj a b = adj b a)
    (hl : ∀ a, adj a a = false) (a b : Fin n) [d : Decidable ((rwGraph adj hs hl).Adj a b)] :
    decide ((rwGraph adj hs hl).Adj a b) = adj a b := by
  have h : decide ((rwGraph adj hs hl).Adj a b) = decide (adj a b = true) :=
    decide_eq_decide.2 Iff.rfl
  rw [h, Bool.decide_eq_true]

theorem rwCard {n : ℕ} (adj : Fin n → Fin n → Bool) (hs : ∀ a b, adj a b = adj b a)
    (hl : ∀ a, adj a a = false) [d : DecidableRel (rwGraph adj hs hl).Adj]
    [q : DecidablePred (fun e : Fin n × Fin n => e.1 < e.2 ∧ adj e.1 e.2 = true)] :
    (rwGraph adj hs hl).edgeFinset.card =
      (Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2 ∧ adj e.1 e.2 = true)).card := by
  symm
  refine Finset.card_bij (fun e _ => Sym2.mk e.1 e.2) ?_ ?_ ?_
  · rintro ⟨a, b⟩ h
    rw [Finset.mem_filter] at h
    rw [SimpleGraph.mem_edgeFinset]
    exact h.2.2
  · rintro ⟨a, b⟩ h ⟨a', b'⟩ h' e
    rw [Finset.mem_filter] at h h'
    rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd h.2.1 (not_lt_of_gt h'.2.1)
  · intro s
    refine Sym2.inductionOn s ?_
    intro a b h
    rw [SimpleGraph.mem_edgeFinset] at h
    have hab : adj a b = true := h
    rcases lt_trichotomy a b with l | rfl | l
    · exact ⟨(a, b), Finset.mem_filter.2 ⟨Finset.mem_univ _, l, hab⟩, rfl⟩
    · rw [hl] at hab
      exact absurd hab Bool.false_ne_true
    · exact ⟨(b, a), Finset.mem_filter.2 ⟨Finset.mem_univ _, l, by rw [hs]; exact hab⟩, Sym2.eq_swap⟩

theorem core :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (∀ S : Finset (Fin n), S.Nonempty →
        ∃ v ∈ S, ∀ a ∈ S, ∀ b ∈ S, G.Adj v a → G.Adj v b → a = b) →
      (∃ a b : Fin n, G.Adj a b) →
      ∀ c : ℕ, (∃ φ : PEqualNP.ReadOnceFormula.Formula n, φ.leaves.length ≤ c ∧
          (∀ a : Fin n, φ.eval (fun i : Fin n => decide (i = a)) = false) ∧
          (∀ a b : Fin n, a ≠ b → φ.eval (fun i : Fin n => decide (i = a ∨ i = b)) =
            decide (G.Adj a b))) ↔
        ∃ T : Finset (Fin n), (∀ a b, G.Adj a b → a ∈ T ∨ b ∈ T) ∧
          G.edgeFinset.card + T.card ≤ c :=
  fun n G _ hf he c => formula_exact n G hf he c

end PEqualNP.Outside.L_meta_156383

theorem PEqualNP.Outside.L_meta_156383 :
    ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
  (∀ a b, adj a b = adj b a) → (∀ a, adj a a = false) →
  (∀ S : Finset (Fin n), S.Nonempty → ∃ v ∈ S, ∀ a ∈ S, ∀ b ∈ S, adj v a = true → adj v b = true → a = b) →
  (∃ a b : Fin n, adj a b = true) →
  ∀ c : ℕ,
    (∃ φ : PEqualNP.ReadOnceFormula.Formula n, φ.leaves.length ≤ c ∧
      (∀ a : Fin n, φ.eval (fun i : Fin n => decide (i = a)) = false) ∧
      (∀ a b : Fin n, a ≠ b → φ.eval (fun i : Fin n => decide (i = a ∨ i = b)) = adj a b)) ↔
    ∃ T : Finset (Fin n), (∀ a b, adj a b = true → a ∈ T ∨ b ∈ T) ∧ (Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2 ∧ adj e.1 e.2 = true)).card + T.card ≤ c := by
  intro n adj hs hl hf he c
  have key := @PEqualNP.Outside.L_meta_156383.core n (PEqualNP.Outside.L_meta_156383.rwGraph adj hs hl)
    (fun a b => inferInstanceAs (Decidable (adj a b = true))) hf he c
  simp only [PEqualNP.Outside.L_meta_156383.rwDecide] at key
  refine key.trans (exists_congr fun T => and_congr Iff.rfl ?_)
  exact (congrArg (fun m : ℕ => m + T.card ≤ c) (PEqualNP.Outside.L_meta_156383.rwCard adj hs hl
    (d := fun a b => inferInstanceAs (Decidable (adj a b = true))))).to_iff
