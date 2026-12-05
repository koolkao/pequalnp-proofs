import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156382

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Classical

abbrev Fn := (ℕ → Bool) → Bool

abbrev Ent := Fn × Fn × Fn × Bool

def bop (a p q : Bool) : Bool := if a then p && q else p || q

def Triv (f : Fn) : Prop := (∃ c : Bool, f = fun _ => c) ∨ ∃ i : ℕ, f = fun y => y i

def Src (L : List Ent) (u : Fn) : Prop := Triv u ∨ ∃ d ∈ L, d.1 = u

def Valid : List Ent → Prop
  | [] => True
  | e :: L => Valid L ∧ e.1 = (fun y => bop e.2.2.2 (e.2.1 y) (e.2.2.1 y)) ∧
      Src L e.2.1 ∧ Src L e.2.2.1

def Red (L : List Ent) : Prop :=
  Valid L ∧ (∀ e ∈ L, ¬ Triv e.1) ∧ (L.map Prod.fst).Nodup

theorem valid_append : ∀ (A B : List Ent), Valid (A ++ B) → Valid B := by
  intro A
  induction A with
  | nil => intro B h; exact h
  | cons e A ih => intro B h; exact ih B h.1

theorem valid_mid (A : List Ent) (e : Ent) (B : List Ent) (h : Valid (A ++ e :: B)) :
    e.1 = (fun y => bop e.2.2.2 (e.2.1 y) (e.2.2.1 y)) ∧ Src B e.2.1 ∧ Src B e.2.2.1 :=
  (valid_append A (e :: B) h).2

theorem mem_split {α : Type} {e : α} : ∀ {L : List α}, e ∈ L → ∃ A B, L = A ++ e :: B := by
  intro L h
  exact List.append_of_mem h

theorem chain (Pr : Fn → Prop)
    (hb : ∀ (a : Bool) (u v : Fn), Pr u → Pr v → Pr (fun y => bop a (u y) (v y))) :
    ∀ L : List Ent, Valid L →
      (∀ e ∈ L, Pr e.1 ∨ ((Triv e.2.1 → Pr e.2.1) ∧ (Triv e.2.2.1 → Pr e.2.2.1))) →
      ∀ e ∈ L, Pr e.1 := by
  intro L
  induction L with
  | nil => intro _ _ e he; simp at he
  | cons e0 L ih =>
    intro hV hyp e he
    have ihL := ih hV.1 (fun e he => hyp e (List.mem_cons_of_mem _ he))
    rcases List.mem_cons.mp he with rfl | he
    · rcases hyp e (List.mem_cons_self) with h | ⟨h1, h2⟩
      · exact h
      · obtain ⟨-, hf, hu, hv⟩ := hV
        have pu : Pr e.2.1 := by
          rcases hu with ht | ⟨d, hd, hdu⟩
          · exact h1 ht
          · rw [← hdu]; exact ihL d hd
        have pv : Pr e.2.2.1 := by
          rcases hv with ht | ⟨d, hd, hdv⟩
          · exact h2 ht
          · rw [← hdv]; exact ihL d hd
        rw [hf]; exact hb _ _ _ pu pv
    · exact ihL e he

theorem pruneE : ∀ M : List Ent, Valid M → ∃ L' : List Ent, Red L' ∧ L'.length ≤ M.length ∧
    (∀ e ∈ M, Triv e.1 ∨ ∃ d ∈ L', d.1 = e.1) ∧ (∀ d ∈ L', d ∈ M) := by
  intro M
  induction M with
  | nil => intro _; exact ⟨[], ⟨trivial, by simp, by simp⟩, le_refl _, by simp, by simp⟩
  | cons e M ih =>
    intro hV
    obtain ⟨L', hR, hlen, hcov, hsub⟩ := ih hV.1
    by_cases hx : Triv e.1 ∨ ∃ d ∈ L', d.1 = e.1
    · refine ⟨L', hR, by simp; omega, ?_, fun d hd => List.mem_cons_of_mem _ (hsub d hd)⟩
      intro e' he'
      rcases List.mem_cons.mp he' with rfl | he'
      · exact hx
      · exact hcov e' he'
    · have hsrc : ∀ u : Fn, Src M u → Src L' u := by
        intro u hu
        rcases hu with ht | ⟨d, hd, hdu⟩
        · exact Or.inl ht
        · rcases hcov d hd with ht | ⟨d', hd', hdd⟩
          · exact Or.inl (hdu ▸ ht)
          · exact Or.inr ⟨d', hd', hdd.trans hdu⟩
      refine ⟨e :: L', ⟨⟨hR.1, hV.2.1, hsrc _ hV.2.2.1, hsrc _ hV.2.2.2⟩, ?_, ?_⟩,
        by simp; omega, ?_, ?_⟩
      · intro e' he'
        rcases List.mem_cons.mp he' with rfl | he'
        · exact fun ht => hx (Or.inl ht)
        · exact hR.2.1 e' he'
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, hR.2.2⟩
        intro hmem
        obtain ⟨d, hd, hde⟩ := List.mem_map.mp hmem
        exact hx (Or.inr ⟨d, hd, hde⟩)
      · intro e' he'
        rcases List.mem_cons.mp he' with rfl | he'
        · exact Or.inr ⟨e', List.mem_cons_self, rfl⟩
        · rcases hcov e' he' with ht | ⟨d, hd, hdd⟩
          · exact Or.inl ht
          · exact Or.inr ⟨d, List.mem_cons_of_mem _ hd, hdd⟩
      · intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hsub d hd)

abbrev Proj (x : ℕ) : Fn := fun y => y x

def Mono (f : Fn) : Prop :=
  ∀ y y' : ℕ → Bool, (∀ k, y k = true → y' k = true) → f y = true → f y' = true

theorem bop_mono : ∀ a p q p' q' : Bool, (p = true → p' = true) → (q = true → q' = true) →
    bop a p q = true → bop a p' q' = true := by decide

theorem triv_mono {f : Fn} (h : Triv f) : Mono f := by
  rcases h with ⟨c, rfl⟩ | ⟨k, rfl⟩
  · intro y y' _ h; exact h
  · intro y y' hy h; exact hy k h

def Reads (e : Ent) (f : Fn) : Prop := e.2.1 = f ∨ e.2.2.1 = f

theorem mono_ent {L : List Ent} (hv : Valid L) {e : Ent} (he : e ∈ L) : Mono e.1 :=
  chain Mono (fun a _ _ hu hw y z h => bop_mono a _ _ _ _ (hu y z h) (hw y z h))
    L hv (fun _ _ => Or.inr ⟨triv_mono, triv_mono⟩) e he

def pt (a i : ℕ) := decide (i = a)
def pr (a b i : ℕ) := decide (i = a ∨ i = b)

def Away (x : ℕ) (y z : ℕ → Bool) : Prop := ∀ i, i ≠ x → y i = z i

theorem pair_away (x p : ℕ) : Away x (pt p) (pr x p) := by
  intro i hi
  simp [pt, pr, hi]

theorem agree_triv {x : ℕ} {y z : ℕ → Bool} (ha : Away x y z) {f : Fn}
    (ht : Triv f) (hne : f ≠ Proj x) : f y = f z := by
  rcases ht with ⟨b, rfl⟩ | ⟨i, rfl⟩
  · rfl
  · exact ha i (by rintro rfl; exact hne rfl)

theorem oldest {α : Type} (P : α → Prop) : ∀ L : List α, (∃ e ∈ L, P e) →
    ∃ A w B, L = A ++ w :: B ∧ P w ∧ ∀ d ∈ B, ¬ P d := by
  intro L
  induction L with
  | nil => simp
  | cons e L ih =>
    intro h
    by_cases hL : ∃ d ∈ L, P d
    · obtain ⟨A,w,B,he,hw,hB⟩ := ih hL
      exact ⟨e :: A,w,B,by rw [he]; rfl,hw,hB⟩
    · obtain ⟨w,hw,hp⟩ := h
      rcases List.mem_cons.mp hw with rfl | hm
      · exact ⟨[],w,L,rfl,hp,fun d hd hh => hL ⟨d,hd,hh⟩⟩
      · exact False.elim (hL ⟨w,hm,hp⟩)

theorem bop_comm : ∀ a p q : Bool, bop a p q = bop a q p := by decide

theorem proj_inj : Function.Injective Proj := by
  intro a b h
  have eq := congrFun h (pt a)
  simpa [pt,eq_comm] using eq

def PT {n : ℕ} (E : Fin n → Fin n → Prop) (f : Fn) : Prop :=
  Mono f ∧ (∀ a : Fin n, f (pt a) = false) ∧
    ∀ a b : Fin n, a ≠ b → (f (pr a b) = true ↔ E a b)

theorem agree_outside {D : Finset Fn} {y z : ℕ → Bool}
    (ht : ∀ f, Triv f → f ∉ D → f y = f z) :
    ∀ L : List Ent, Valid L →
    (∀ e ∈ L, e.1 ∉ D → e.1 y = e.1 z ∨
      ((e.2.1 ∈ D → e.2.1 y = e.2.1 z) ∧
       (e.2.2.1 ∈ D → e.2.2.1 y = e.2.2.1 z))) →
    ∀ f, Src L f → f ∉ D → f y = f z := by
  intro L
  induction L with
  | nil =>
    intro _ _ f hs h
    rcases hs with htr | ⟨d,hd,-⟩
    · exact ht f htr h
    · simp at hd
  | cons w B ih =>
    intro hv he f hs hf
    have tail := ih hv.1 (fun d hd => he d (List.mem_cons_of_mem _ hd))
    rcases hs with htr | ⟨d,hd,rfl⟩
    · exact ht f htr hf
    rcases List.mem_cons.mp hd with rfl | hd
    · rcases he d List.mem_cons_self hf with h | ⟨hu,hv'⟩
      · exact h
      have operand (v : Fn) (hs : Src B v) (h : v ∈ D → v y = v z) : v y = v z := by
        by_cases hm : v ∈ D
        · exact h hm
        · exact tail v hs hm
      have eq := congrArg₂ (bop d.2.2.2) (operand _ hv.2.2.1 hu) (operand _ hv.2.2.2 hv')
      simpa only [hv.2.1] using eq
    · exact tail _ (Or.inr ⟨d,hd,rfl⟩) hf

theorem cut_agree {D : Finset Fn} {x : ℕ} {y z : ℕ → Bool} {L : List Ent}
    (hv : Valid L) (hx : Proj x ∈ D) (ha : Away x y z)
    (h : ∀ e ∈ L, e.1 ∉ D → ∀ d ∈ D, Reads e d → e.1 y = e.1 z) :
    ∀ f, Src L f → f ∉ D → f y = f z := by
  apply agree_outside (fun f ht hn => agree_triv ha ht (by rintro rfl; exact hn hx)) L hv
  intro e he hn
  by_cases hu : e.2.1 ∈ D
  · exact Or.inl (h e he hn _ hu (Or.inl rfl))
  by_cases hw : e.2.2.1 ∈ D
  · exact Or.inl (h e he hn _ hw (Or.inr rfl))
  exact Or.inr ⟨fun hm => (hu hm).elim, fun hm => (hw hm).elim⟩

def Sol (f : Fn) (L : List Ent) : Prop := Valid L ∧ Src L f

def activeVerts {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Finset (Fin n) :=
  Finset.univ.filter fun a => ∃ b, G.Adj a b

theorem mem_active {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {a : Fin n} :
    a ∈ activeVerts G ↔ ∃ b, G.Adj a b := by simp [activeVerts]

abbrev Forest {n : ℕ} (G : SimpleGraph (Fin n)) :=
  ∀ S : Finset (Fin n), S.Nonempty →
    ∃ v ∈ S, ∀ a ∈ S, ∀ b ∈ S, G.Adj v a → G.Adj v b → a = b

theorem edge_exists {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (h : 0 < G.edgeFinset.card) : ∃ a b, G.Adj a b := by
  obtain ⟨e,he⟩ := Finset.card_pos.1 h
  induction e using Sym2.inductionOn with
  | _ a b => exact ⟨a,b,G.mem_edgeSet.1 (SimpleGraph.mem_edgeFinset.1 he)⟩

theorem noRing4 {n} {G : SimpleGraph (Fin n)} (hf : Forest G)
    {a b c d : Fin n}
    (ha : G.Adj a b) (da : d ≠ b)
    (hb : G.Adj b c) (db : a ≠ c)
    (hc : G.Adj c d) (dc : b ≠ d)
    (hd : G.Adj d a) (dd : c ≠ a) : False := by
  let S : Finset (Fin n) := {a, b, c, d}
  obtain ⟨v,hv,h⟩ := hf S ⟨a,by simp [S]⟩
  simp only [S,Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact da (h d (by simp [S]) b (by simp [S]) hd.symm ha)
  · exact db (h a (by simp [S]) c (by simp [S]) ha.symm hb)
  · exact dc (h b (by simp [S]) d (by simp [S]) hb.symm hc)
  · exact dd (h c (by simp [S]) a (by simp [S]) hc.symm hd)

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

def FreshPairs {α : Type} : List (α × α) → Prop
  | [] => True
  | (a,b) :: F => a ≠ b ∧ (∀ p ∈ F, p.1 ≠ a ∧ p.2 ≠ a) ∧ FreshPairs F

theorem cut_forest {n} {G : SimpleGraph (Fin n)} (hf : Forest G) (v : Fin n) :
    Forest (cutVertex G v) := by
  intro S hS
  obtain ⟨w,hw,h⟩ := hf S hS
  exact ⟨w,hw,fun a ha b hb h₁ h₂ => h a ha b hb h₁.1 h₂.1⟩

theorem forest_pairs {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hf : Forest G) :
    ∃ F : List (Fin n × Fin n), G.edgeFinset.card ≤ F.length ∧ FreshPairs F ∧
      ∀ p ∈ F, G.Adj p.1 p.2 := by
  classical
  by_cases h : G.edgeFinset.card = 0
  · exact ⟨[],by simp [h],trivial,by simp⟩
  obtain ⟨a,b,hab⟩ := edge_exists (G := G) (by omega)
  obtain ⟨v,hv,leaf⟩ := hf (activeVerts G) ⟨a,mem_active.2 ⟨b,hab⟩⟩
  obtain ⟨p,hp⟩ := mem_active.1 hv
  have deg : (G.neighborFinset v).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro u hu w hw
    obtain hu := (G.mem_neighborFinset v u).1 hu
    obtain hw := (G.mem_neighborFinset v w).1 hw
    exact leaf u (mem_active.2 ⟨v,hu.symm⟩) w (mem_active.2 ⟨v,hw.symm⟩) hu hw
  obtain ⟨F,hlen,fresh,edges⟩ := forest_pairs (cutVertex G v) (cut_forest hf v)
  have bd := cut_edges G v
  refine ⟨(v,p) :: F,by simp; omega,⟨hp.ne,?_,fresh⟩,?_⟩
  · exact fun q hq => (edges q hq).2
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hp
    · exact (edges q hq).1
termination_by (activeVerts G).card
decreasing_by
  classical
  exact cut_decreases G p v hp.symm

def Apart {α : Type} (p q : α × α) := p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2

theorem matched_cover {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hf : Forest G) :
    ∃ (M : Finset (Fin n × Fin n)) (T : Finset (Fin n)),
      (∀ p ∈ M, G.Adj p.1 p.2) ∧ (∀ p ∈ M, ∀ q ∈ M, p ≠ q → Apart p q) ∧
      (∀ a b, G.Adj a b → a ∈ T ∨ b ∈ T) ∧ T.card ≤ M.card := by
  classical
  by_cases h : ∃ a b, G.Adj a b
  swap
  · exact ⟨∅,∅,by simp,by simp,fun a b hh => (h ⟨a,b,hh⟩).elim,by simp⟩
  obtain ⟨a,b,hab⟩ := h
  obtain ⟨v,hv,leaf⟩ := hf (activeVerts G) ⟨a,mem_active.2 ⟨b,hab⟩⟩
  obtain ⟨p,hp⟩ := mem_active.1 hv
  have only (w) (hw : G.Adj v w) : w = p :=
    leaf w (mem_active.2 ⟨v,hw.symm⟩) p (mem_active.2 ⟨v,hp.symm⟩) hw hp
  obtain ⟨M,T,edges,sep,cov,bd⟩ := matched_cover (cutVertex G p) (cut_forest hf p)
  have dis (q) (hq : q ∈ M) : Apart (v,p) q := by
    obtain ⟨he,h₁,h₂⟩ := edges q hq
    change v ≠ q.1 ∧ v ≠ q.2 ∧ p ≠ q.1 ∧ p ≠ q.2
    exact ⟨fun h => h₂ (only _ (by rwa [h])),fun h => h₁ (only _ (by rw [h]; exact he.symm)),
      h₁.symm,h₂.symm⟩
  refine ⟨insert (v,p) M,insert p T,?_,?_,?_,?_⟩
  · intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact hp
    · exact (edges q hq).1
  · intro q hq r hr ne
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact dis r ((Finset.mem_insert.mp hr).resolve_left ne.symm)
    rcases Finset.mem_insert.mp hr with rfl | hr
    · have := dis q hq
      unfold Apart at *
      grind
    · exact sep q hq r hr ne
  · intro x y h
    by_cases hx : x = p
    · simp [hx]
    by_cases hy : y = p
    · simp [hy]
    simpa [hx,hy] using cov x y ⟨h,hx,hy⟩
  · have hn : (v,p) ∉ M := fun h => (edges _ h).2.2 rfl
    rw [Finset.card_insert_of_notMem hn]
    exact (Finset.card_insert_le _ _).trans (by omega)
termination_by (activeVerts G).card
decreasing_by
  classical
  exact cut_decreases G v p hp

def Bundle (f : Fn) (L : List Ent) (T : List Fn) : Prop :=
  Valid L ∧ (∀ t ∈ T, Src L t) ∧ ∀ y, f y = true ↔ ∃ t ∈ T, t y = true

def Best (f : Fn) (s : ℕ) (L : List Ent) : Prop :=
  ∀ M T, Bundle f M T → M.length + T.length ≤ s → L.length ≤ M.length

theorem best_bundle {f : Fn} {B : List Ent} (sol : Sol f B) :
    ∃ L T, Red L ∧ Bundle f L T ∧ L.length + T.length ≤ B.length + 1 ∧
      Best f (B.length + 1) L := by
  classical
  let P (k : ℕ) := ∃ L T, Bundle f L T ∧ L.length + T.length ≤ B.length + 1 ∧ L.length = k
  have ex : ∃ k, P k := ⟨_,B,[f],⟨sol.1,by simpa using sol.2,by simp⟩,by simp,rfl⟩
  obtain ⟨M,T,hb,hlen,he⟩ := Nat.find_spec ex
  obtain ⟨L,hr,hl,cov,-⟩ := pruneE M hb.1
  refine ⟨L,T,hr,⟨hr.1,?_,hb.2.2⟩,by omega,?_⟩
  · intro t ht
    rcases hb.2.1 t ht with h | ⟨d,hd,rfl⟩
    · exact Or.inl h
    · exact cov _ hd
  · intro N U hN hU
    have := Nat.find_min' ex (show P N.length from ⟨N,U,hN,hU,rfl⟩)
    omega

abbrev Zero : Fn := fun _ => false

def Below (g f : Fn) := ∀ y, g y = true → f y = true

def Masked (w f g : Fn) :=
  Below g f ∧ (∀ y, w y = false → g y = f y) ∧ (f = w → g = Zero)

theorem masked_zero (w : Fn) : Masked w w Zero :=
  ⟨fun _ h => (Bool.false_ne_true h).elim,fun _ h => h.symm,fun _ => rfl⟩

theorem src_cons {L : List Ent} (e : Ent) {u : Fn} (hu : Src L u) : Src (e :: L) u := by
  rcases hu with ht | ⟨d,hd,eq⟩
  · exact Or.inl ht
  · exact Or.inr ⟨d,List.mem_cons_of_mem _ hd,eq⟩

theorem put_masked {w : Fn} {e : Ent} {u v : Fn} {M : List Ent} (hm : Valid M)
    (he : e.1 = fun y => bop e.2.2.2 (e.2.1 y) (e.2.2.1 y))
    (su : Src M u) (sv : Src M v) (hu : Masked w e.2.1 u) (hv : Masked w e.2.2.1 v) :
    ∃ N, Valid N ∧ (∀ f, Src M f → Src N f) ∧ N.length ≤ M.length + 1 ∧
      (Reads e w → N.length ≤ M.length) ∧ ∃ g, Src N g ∧ Masked w e.1 g := by
  classical
  by_cases h : e.1 = w
  · exact ⟨M,hm,fun _ => id,by omega,fun _ => le_rfl,Zero,Or.inl (Or.inl ⟨false,rfl⟩),
      h ▸ masked_zero w⟩
  let g : Fn := fun y => bop e.2.2.2 (u y) (v y)
  have hg : Masked w e.1 g := by
    refine ⟨fun y hy => ?_,fun y hy => ?_,fun eq => (h eq).elim⟩
    · rw [he]
      exact bop_mono _ _ _ _ _ (hu.1 y) (hv.1 y) hy
    · rw [he]; exact congrArg₂ (bop e.2.2.2) (hu.2.1 y hy) (hv.2.1 y hy)
  by_cases read : Reads e w
  · have sg : Src M g := by
      rcases read with h₁ | h₂
      · have eq := hu.2.2 h₁
        cases op : e.2.2.2
        · simpa [g,op,bop,eq,Zero] using sv
        · exact Or.inl (Or.inl ⟨false,by simp [g,op,bop,eq,Zero]⟩)
      · have eq := hv.2.2 h₂
        cases op : e.2.2.2
        · simpa [g,op,bop,eq,Zero] using su
        · exact Or.inl (Or.inl ⟨false,by simp [g,op,bop,eq,Zero]⟩)
    exact ⟨M,hm,fun _ => id,by omega,fun _ => le_rfl,g,sg,hg⟩
  let d : Ent := (g,u,v,e.2.2.2)
  exact ⟨d :: M,⟨hm,rfl,su,sv⟩,fun _ => src_cons _,by simp,fun h => (read h).elim,
    g,Or.inr ⟨d,List.mem_cons_self,rfl⟩,hg⟩

theorem mask_down (w : Fn) (B : List Ent) (sw : Src B w) (A : List Ent)
    (valid : Valid (A ++ B)) :
    ∃ M, Valid M ∧ Src M w ∧ M.length ≤ (A ++ B).length ∧
      ((∃ e ∈ A, Reads e w) → M.length < (A ++ B).length) ∧
      ∀ f, Src (A ++ B) f → ∃ g, Src M g ∧ Masked w f g := by
  induction A with
  | nil =>
    refine ⟨B,valid,sw,le_rfl,by simp,?_⟩
    intro f sf
    by_cases h : f = w
    · subst f
      exact ⟨Zero,Or.inl (Or.inl ⟨false,rfl⟩),masked_zero w⟩
    · exact ⟨f,sf,fun _ => id,fun _ _ => rfl,fun eq => (h eq).elim⟩
  | cons e A ih =>
    obtain ⟨M,hm,hw,bound,strict,src⟩ := ih valid.1
    obtain ⟨u,su,hu⟩ := src _ valid.2.2.1
    obtain ⟨v,sv,hv⟩ := src _ valid.2.2.2
    obtain ⟨N,hn,sub,hl,drop,g,sg,hg⟩ := put_masked hm valid.2.1 su sv hu hv
    refine ⟨N,hn,sub _ hw,?_,?_,?_⟩
    · simp only [List.cons_append,List.length_cons]; omega
    · rintro ⟨d,hd,hh⟩
      simp only [List.cons_append,List.length_cons]
      rcases List.mem_cons.mp hd with rfl | hd
      · have := drop hh; omega
      · have := strict ⟨d,hd,hh⟩; omega
    · intro f sf
      have lift (hs : Src (A ++ B) f) : ∃ g, Src N g ∧ Masked w f g := by
        obtain ⟨v,sv,hv⟩ := src _ hs
        exact ⟨v,sub _ sv,hv⟩
      rcases sf with ht | ⟨d,hd,rfl⟩
      · exact lift (Or.inl ht)
      rcases List.mem_cons.mp hd with rfl | hd
      · exact ⟨g,sg,hg⟩
      · exact lift (Or.inr ⟨d,hd,rfl⟩)

theorem safe_unread {f : Fn} {s : ℕ} {L : List Ent} {T : List Fn}
    (hb : Bundle f L T) (bd : L.length + T.length ≤ s) (best : Best f s L)
    {A B : List Ent} (eq : L = A ++ B) {w : Fn} (sw : Src B w) (safe : Below w f) :
    ∀ e ∈ A, ¬ Reads e w := by
  classical
  intro e he read
  subst L
  obtain ⟨M,vm,sm,_,lt,src⟩ := mask_down w B sw A hb.1
  have hl := lt ⟨e,he,read⟩
  let g (t : Fn) := if h : Src (A ++ B) t then (src t h).choose else Zero
  have spec (t) (ht : t ∈ T) : Src M (g t) ∧ Masked w t (g t) := by
    simpa [g,hb.2.1 t ht] using (src t (hb.2.1 t ht)).choose_spec
  let U := w :: T.map g
  have hU : Bundle f M U := by
    refine ⟨vm,?_,?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact sm
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp ht
      exact (spec d hd).1
    · intro y
      constructor
      · intro on
        cases hw : w y
        · obtain ⟨t,ht,on⟩ := (hb.2.2 y).1 on
          exact ⟨g t,List.mem_cons_of_mem _ (List.mem_map_of_mem ht),
            ((spec t ht).2.2.1 y hw).trans on⟩
        · exact ⟨w,List.mem_cons_self,hw⟩
      · rintro ⟨t,ht,on⟩
        rcases List.mem_cons.mp ht with rfl | ht
        · exact safe y on
        obtain ⟨d,hd,rfl⟩ := List.mem_map.mp ht
        exact (hb.2.2 y).2 ⟨d,hd,(spec d hd).2.1 y on⟩
  have := best M U hU (by simp only [U,List.length_cons,List.length_map]; omega)
  omega

def Link (L : List Ent) (u v : Fn) := ∃ e ∈ L, Reads e u ∧ e.1 = v

abbrev Reaches (L : List Ent) := Relation.ReflTransGen (Link L)

def rank [DecidableEq Fn] : List Ent → Fn → ℕ
  | [],_ => 0
  | e :: B,f => if e.1 = f then B.length + 1 else rank B f

theorem red_tail {e : Ent} {L : List Ent} (hr : Red (e :: L)) : Red L :=
  ⟨hr.1.1,fun d hd => hr.2.1 d (List.mem_cons_of_mem _ hd),(List.nodup_cons.mp hr.2.2).2⟩

theorem red_new {e : Ent} {L : List Ent} (hr : Red (e :: L)) : ¬ Src L e.1 := by
  rintro (ht | ⟨d,hd,eq⟩)
  · exact hr.2.1 _ List.mem_cons_self ht
  · exact (List.nodup_cons.mp hr.2.2).1 (List.mem_map.mpr ⟨d,hd,eq⟩)

theorem source_operand {L : List Ent} (hv : Valid L) {e : Ent} (he : e ∈ L)
    {u : Fn} (hu : Reads e u) : Src L u := by
  obtain ⟨A,B,rfl⟩ := mem_split he
  have hh := (valid_mid A e B hv).2
  have src : Src B u := hu.elim (fun h => h ▸ hh.1) (fun h => h ▸ hh.2)
  rcases src with h | ⟨d,hd,eq⟩
  · exact Or.inl h
  · exact Or.inr ⟨d,List.mem_append_right _ (List.mem_cons_of_mem _ hd),eq⟩

theorem ent_eq {L : List Ent} (hv : Valid L) {e : Ent} (he : e ∈ L) :
    e.1 = fun y => bop e.2.2.2 (e.2.1 y) (e.2.2.1 y) := by
  obtain ⟨A,B,rfl⟩ := mem_split he
  exact (valid_mid A e B hv).1

theorem src_mono {L : List Ent} (hv : Valid L) {u : Fn} (hu : Src L u) : Mono u := by
  rcases hu with h | ⟨d,hd,rfl⟩
  · exact triv_mono h
  · exact mono_ent hv hd

theorem safe_sink {f : Fn} {s} {L : List Ent} {T} (hb : Bundle f L T)
    (bd : L.length + T.length ≤ s) (best : Best f s L) {u v : Fn}
    (safe : Below u f) : ¬ Link L u v := by
  rintro ⟨e,he,hu,-⟩
  obtain ⟨A,B,eq⟩ := mem_split he
  have hh := (valid_mid A e B (eq ▸ hb.1)).2
  have sw : Src B u := hu.elim (fun h => h ▸ hh.1) (fun h => h ▸ hh.2)
  exact safe_unread hb bd best (A := A ++ [e]) (B := B) (by simpa using eq) sw safe
    e (by simp) hu

theorem sink_reach {L : List Ent} {u t : Fn} (sink : ∀ v, ¬ Link L u v)
    (h : Reaches L u t) : u = t := by
  induction h with
  | refl => rfl
  | tail _ step ih => exact (sink _ (ih ▸ step)).elim

def cone (L : List Ent) (t : Fn) [DecidableRel (Reaches L)] : List Ent :=
  L.filter fun e => Reaches L e.1 t

theorem cone_mem {L : List Ent} {t : Fn} {e : Ent} :
    e ∈ cone L t ↔ e ∈ L ∧ Reaches L e.1 t := by classical simp [cone]

theorem valid_filter {K : List Ent} (hv : Valid K) (P : Ent → Prop) [DecidablePred P]
    (h : ∀ e ∈ K, P e → ∀ d ∈ K, Reads e d.1 → P d) : Valid (K.filter P) := by
  induction K with
  | nil => trivial
  | cons e K ih =>
    have tail := ih hv.1 (fun d hd hp w hw => h d (List.mem_cons_of_mem _ hd) hp w
      (List.mem_cons_of_mem _ hw))
    by_cases hp : P e
    · rw [List.filter_cons_of_pos (by simpa using hp)]
      have op (u) (su : Src K u) (rd : Reads e u) : Src (K.filter P) u := by
        rcases su with ht | ⟨d,hd,rfl⟩
        · exact Or.inl ht
        · have hh := h e List.mem_cons_self hp d (List.mem_cons_of_mem _ hd) rd
          exact Or.inr ⟨d,List.mem_filter.mpr ⟨hd,decide_eq_true hh⟩,rfl⟩
      exact ⟨tail,hv.2.1,op _ hv.2.2.1 (Or.inl rfl),op _ hv.2.2.2 (Or.inr rfl)⟩
    · simpa [List.filter_cons,hp] using tail

theorem cone_valid {L : List Ent} (hv : Valid L) (t : Fn) : Valid (cone L t) := by
  classical
  apply valid_filter hv
  intro e he h d _ rd
  exact (Relation.ReflTransGen.single (show Link L d.1 e.1 from ⟨e,he,rd,rfl⟩)).trans h

theorem rank_bound (K : List Ent) (f : Fn) : rank K f ≤ K.length := by
  classical
  induction K with
  | nil => simp [rank]
  | cons e K ih => simp only [rank,List.length_cons]; split <;> omega

theorem rank_src {e : Ent} {K : List Ent} (hr : Red (e :: K)) {u : Fn} (su : Src K u) :
    rank (e :: K) u = rank K u := by
  classical
  have ne : e.1 ≠ u := fun h => red_new hr (h ▸ su)
  simp [rank,ne]

theorem link_rank {K : List Ent} (hr : Red K) {u v : Fn} (h : Link K u v) :
    rank K u < rank K v := by
  classical
  obtain ⟨d,hd,rd,rfl⟩ := h
  induction K with
  | nil => simp at hd
  | cons e K ih =>
    rcases List.mem_cons.mp hd with rfl | hd
    · have su : Src K u := rd.elim (fun h => h ▸ hr.1.2.2.1) (fun h => h ▸ hr.1.2.2.2)
      rw [rank_src hr su]
      simpa [rank] using Nat.lt_succ_of_le (rank_bound K u)
    · rw [rank_src hr (source_operand hr.1.1 hd rd),rank_src hr (Or.inr ⟨d,hd,rfl⟩)]
      exact ih (red_tail hr) hd

theorem reach_rank {L : List Ent} (hr : Red L) {u v : Fn} (h : Reaches L u v) :
    rank L u ≤ rank L v := by
  induction h with
  | refl => rfl
  | tail _ s ih => exact ih.trans (link_rank hr s).le

theorem reaches_input {L : List Ent} (hv : Valid L) {t : Fn} (st : Src L t)
    {a : ℕ} {y z : ℕ → Bool} (away : Away a y z) (diff : t y ≠ t z) :
    Reaches L (Proj a) t := by
  have prop (f : Fn) (h : Triv f) : f y = f z ∨ Reaches L (Proj a) f := by
    by_cases eq : f = Proj a
    · exact Or.inr (eq ▸ Relation.ReflTransGen.refl)
    · exact Or.inl (agree_triv away h eq)
  suffices H : ∀ K : List Ent, (∀ e ∈ K, e ∈ L) → Valid K →
      ∀ f, Src K f → f y = f z ∨ Reaches L (Proj a) f from
    (H L (fun _ => id) hv t st).resolve_left diff
  intro K
  induction K with
  | nil => intro _ _ f sf; exact prop f (sf.elim id (by simp))
  | cons e K ih =>
    intro sub vk f sf
    have tail := ih (fun d hd => sub d (List.mem_cons_of_mem _ hd)) vk.1
    rcases sf with ht | ⟨d,hd,rfl⟩
    · exact prop _ ht
    rcases List.mem_cons.mp hd with rfl | hd
    · have step {u : Fn} (rd : Reads d u) (h : Reaches L (Proj a) u) :
          Reaches L (Proj a) d.1 := h.tail ⟨d,sub d List.mem_cons_self,rd,rfl⟩
      rcases tail _ vk.2.2.1 with hl | hl
      swap
      · exact Or.inr (step (Or.inl rfl) hl)
      rcases tail _ vk.2.2.2 with hr | hr
      · exact Or.inl (by rw [vk.2.1]; exact congrArg₂ (bop _) hl hr)
      · exact Or.inr (step (Or.inr rfl) hr)
    · exact tail _ (Or.inr ⟨d,hd,rfl⟩)

theorem compare_outside {D : Finset Fn} {y z : ℕ → Bool}
    (base : ∀ f, Triv f → f ∉ D → f y = true → f z = true)
    (K : List Ent) (hv : Valid K)
    (gate : ∀ e ∈ K, e.1 ∉ D → (e.1 y = true → e.1 z = true) ∨
      (∀ u ∈ D, Reads e u → u y = true → u z = true)) :
    ∀ f, Src K f → f ∉ D → f y = true → f z = true := by
  induction K with
  | nil => intro f sf; exact base f (sf.elim id (by simp))
  | cons e K ih =>
    have tail := ih hv.1 (fun d hd => gate d (List.mem_cons_of_mem _ hd))
    intro f sf out
    rcases sf with ht | ⟨d,hd,rfl⟩
    · exact base _ ht out
    rcases List.mem_cons.mp hd with rfl | hd
    · rcases gate d List.mem_cons_self out with h | h
      · exact h
      · have op (u) (su : Src K u) (rd : Reads d u) : u y = true → u z = true := by
          by_cases hm : u ∈ D
          · exact h u hm rd
          · exact tail u su hm
        rw [hv.2.1]
        exact bop_mono _ _ _ _ _ (op _ hv.2.2.1 (Or.inl rfl)) (op _ hv.2.2.2 (Or.inr rfl))
    · exact tail _ (Or.inr ⟨d,hd,rfl⟩) out

def Frontier (K : List Ent) (D : Finset Fn) (u : Fn) :=
  ∀ e ∈ K, e.1 ∉ D → ∀ d ∈ D, Reads e d → d = u

def Barrier (K : List Ent) (D : Finset Fn) (w : Ent) :=
  ∀ e ∈ K, e.1 ∉ D → ∀ d ∈ D, Reads e d → e = w

def Side (a : ℕ) (D : Finset Fn) := Proj a ∈ D ∧ ∀ f ∈ D, f (pt a) = true

def Fork (K : List Ent) (a : ℕ) (u : Fn) :=
  ∃ D, Side a D ∧ u ∈ D ∧ Frontier K D u ∧
    ∃ d ∈ K, ∃ e ∈ K, d ≠ e ∧ Reads d u ∧ Reads e u

def Stop (K : List Ent) (a b : ℕ) (w : Ent) :=
  ∃ D, Side a D ∧ w.1 ∉ D ∧ Barrier K D w ∧ w ∈ K ∧ w.2.2.2 = true ∧
    w.1 (pt a) = false ∧ w.1 (pt b) = false ∧
    ∃ u v : Fn, Reads w u ∧ Reads w v ∧ u (pt a) = true ∧ v (pt b) = true ∧ u ≠ v

theorem pair_mono_left {g : Fn} (mg : Mono g) (a b : ℕ) :
    g (pt a) = true → g (pr a b) = true :=
  mg _ _ (fun _ h => decide_eq_true (Or.inl (of_decide_eq_true h)))

theorem pair_mono_right {g : Fn} (mg : Mono g) (a b : ℕ) :
    g (pt b) = true → g (pr a b) = true :=
  mg _ _ (fun _ h => decide_eq_true (Or.inr (of_decide_eq_true h)))

theorem pair_comm (a b : ℕ) : pr a b = pr b a := by funext i; simp [pr,or_comm]

theorem cone_walk {K : List Ent} {t : Fn} {a b : ℕ} (hv : Valid K) (st : Src K t)
    (offA : t (pt a) = false) (offB : t (pt b) = false) (on : t (pr a b) = true) :
    (∃ u, Fork K a u) ∨ ∃ w, Stop K a b w := by
  classical
  let rest (D : Finset Fn) := K.toFinset.filter fun e => e.1 ∉ D
  have go (k : ℕ) (D : Finset Fn) (u : Fn) (hk : (rest D).card = k)
      (sd : Side a D) (hu : u ∈ D) (front : Frontier K D u) :
      (∃ v, Fork K a v) ∨ ∃ w, Stop K a b w := by
    induction k using Nat.strong_induction_on generalizing D u with
    | ind k ih =>
      by_cases multi : ∃ d ∈ K, ∃ e ∈ K, d ≠ e ∧ Reads d u ∧ Reads e u
      · exact Or.inl ⟨u,D,sd,hu,front,multi⟩
      have out : t ∉ D := fun h => Bool.false_ne_true (offA.symm.trans (sd.2 _ h))
      let Next (e : Ent) := e.1 ∉ D ∧ Reads e u
      have ex : ∃ e ∈ K, Next e := by
        by_contra hn
        have hh := cut_agree hv sd.1 (pair_away a b) (by
          intro e he ho v hd rd
          exact (hn ⟨e,he,ho,front e he ho v hd rd ▸ rd⟩).elim) t st out
        rw [offB,on] at hh
        contradiction
      obtain ⟨A,w,B,eq,⟨outside,rd⟩,old⟩ := oldest Next K ex
      have hw : w ∈ K := by rw [eq]; simp
      have sub (d : Ent) (hd : d ∈ B) : d ∈ K := by
        rw [eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hd)
      have unique (e : Ent) (he : e ∈ K) (hr : Reads e u) : e = w := by
        by_contra ne
        exact multi ⟨e,he,w,hw,ne,hr,rd⟩
      have bar : Barrier K D w := fun e he ho v hd hr =>
        unique e he (front e he ho v hd hr ▸ hr)
      have different : w.1 (pt b) ≠ w.1 (pr a b) := by
        intro hs
        have hh := cut_agree hv sd.1 (pair_away a b)
          (fun e he ho v hd hr => bar e he ho v hd hr ▸ hs) t st out
        rw [offB,on] at hh
        contradiction
      cases warm : w.1 (pt a)
      case true =>
        let D' := insert w.1 D
        have lt : (rest D').card < k := by
          rw [← hk]
          apply Finset.card_lt_card
          apply (Finset.ssubset_iff_of_subset ?_).2
          · exact ⟨w,by simp [rest,hw,outside],by simp [rest,D']⟩
          · intro e he
            obtain ⟨hm,ho⟩ := Finset.mem_filter.mp he
            exact Finset.mem_filter.mpr ⟨hm,fun h => ho (Finset.mem_insert_of_mem h)⟩
        refine ih _ lt D' w.1 rfl ⟨Finset.mem_insert_of_mem sd.1,?_⟩
          (Finset.mem_insert_self _ _) ?_
        · intro v h
          rcases Finset.mem_insert.mp h with rfl | h
          · exact warm
          · exact sd.2 v h
        · intro e he ho v hd hr
          rcases Finset.mem_insert.mp hd with h | h
          · exact h
          · have eq := bar e he (fun hm => ho (Finset.mem_insert_of_mem hm)) v h hr
            exact (ho (eq ▸ Finset.mem_insert_self _ _)).elim
      case false =>
        have valid : Valid (A ++ w :: B) := eq ▸ hv
        obtain ⟨val,left,right⟩ := valid_mid A w B valid
        obtain ⟨g,sg,rg,op⟩ : ∃ g, Src B g ∧ Reads w g ∧
            w.1 = fun y => bop w.2.2.2 (u y) (g y) := by
          rcases rd with h | h
          · exact ⟨_,right,Or.inr rfl,by rw [val,h]⟩
          · exact ⟨_,left,Or.inl rfl,by rw [val,h]; funext y; exact bop_comm _ _ _⟩
        have hAnd : w.2.2.2 = true := by
          cases h : w.2.2.2
          · simp [op,h,bop,sd.2 u hu] at warm
          · rfl
        have ne : u ≠ g := by
          intro h
          simp [op,hAnd,bop,← h,sd.2 u hu] at warm
        have extg : g ∉ D := fun hm => ne (front w hw outside g hm rg).symm
        have same := cut_agree (valid_append A (w :: B) valid).1 sd.1 (pair_away a b)
          (fun e he ho v hd hh => (old e he ⟨ho,front e (sub e he) ho v hd hh ▸ hh⟩).elim)
          g sg extg
        have gb : g (pt b) = true := by
          cases h : g (pt b)
          · have h' := same.symm.trans h
            simp [op,hAnd,h,h',bop] at different
          · rfl
        have wb : w.1 (pt b) = false := by
          cases h : w.1 (pt b)
          · rfl
          · have on' := pair_mono_right (mono_ent hv hw) a b h
            exact (different (h.trans on'.symm)).elim
        exact Or.inr ⟨w,D,sd,outside,bar,hw,hAnd,warm,wb,u,g,rd,rg,sd.2 u hu,gb,ne⟩
  refine go _ {Proj a} (Proj a) rfl ⟨by simp,?_⟩ (by simp) ?_
  · intro f hf
    obtain rfl := Finset.mem_singleton.mp hf
    simp [pt]
  · intro _ _ _ _ hd _
    exact Finset.mem_singleton.mp hd

theorem fork_transfer {K : List Ent} {t u : Fn} {a b d : ℕ} (hv : Valid K) (st : Src K t)
    (off : t (pt a) = false) (on : t (pr a b) = true) (fork : Fork K a u)
    (hot : u (pt d) = true) : t (pr d b) = true := by
  obtain ⟨D,sd,_,front,w,hw,_,_,_,rd,_⟩ := fork
  have mu := src_mono hv (source_operand hv hw rd)
  have ext : t ∉ D := fun h => Bool.false_ne_true (off.symm.trans (sd.2 _ h))
  apply compare_outside (D := D) (y := pr a b) _ K hv _ t st ext on
  · intro f ht ho h
    rcases ht with ⟨c,rfl⟩ | ⟨i,rfl⟩
    · exact h
    · rcases of_decide_eq_true h with ha | hb
      · exact (ho (ha ▸ sd.1)).elim
      · exact decide_eq_true (Or.inr hb)
  · intro e he ho
    right
    intro v hd rd _
    rw [front e he ho v hd rd]
    exact pair_mono_left mu d b hot

theorem and_operands {K : List Ent} {e : Ent} (hv : Valid K) (he : e ∈ K)
    (op : e.2.2.2 = true) {u v : Fn} (ru : Reads e u) (rv : Reads e v) (ne : u ≠ v) :
    e.1 = fun y => u y && v y := by
  rw [ent_eq hv he,op]
  rcases ru with h | h <;> rcases rv with h' | h'
  · exact (ne (h.symm.trans h')).elim
  · rw [h,h']; rfl
  · rw [h,h']; funext y; exact Bool.and_comm _ _
  · exact (ne (h.symm.trans h')).elim

theorem stops_meet {K : List Ent} {a b : ℕ} {w z : Ent} (hv : Valid K)
    (sa : Stop K a b w) (sb : Stop K b a z) : w = z := by
  obtain ⟨_,_,_,_,hw,op,offA,offB,u,v,ru,rv,hotA,hotB,ne⟩ := sa
  obtain ⟨D,sd,_,bar,hz,_,offZ,_⟩ := sb
  have eq := and_operands hv hw op ru rv ne
  have cold : v (pt a) = false := by simpa [eq,hotA] using offA
  have vz : v (fun _ => false) = false := by
    cases hh : v (fun _ => false)
    · rfl
    · have := src_mono hv (source_operand hv hw rv) _ (pt a) (by simp) hh
      simp [cold] at this
  have zz : z.1 (fun _ => false) = false := by
    cases hh : z.1 (fun _ => false)
    · rfl
    · have := mono_ent hv hz _ (pt b) (by simp) hh
      simp [offZ] at this
  have inside : v ∈ D := by
    by_contra ho
    have away : Away b (fun _ => false) (pt b) := fun i h => by simp [pt,h]
    have hh := cut_agree hv sd.1 away
      (fun e he out f hd rd => bar e he out f hd rd ▸ zz.trans offZ.symm)
      v (source_operand hv hw rv) ho
    rw [vz,hotB] at hh
    contradiction
  exact bar w hw (fun h => Bool.false_ne_true (offB.symm.trans (sd.2 _ h))) v inside rv

theorem stops_safe {K : List Ent} {a b : ℕ} {w : Ent} {t : Fn} (hv : Valid K)
    (st : Src K t) (offA : t (pt a) = false) (offB : t (pt b) = false)
    (on : t (pr a b) = true) (sa : Stop K a b w) (sb : Stop K b a w) : Below w.1 t := by
  classical
  obtain ⟨A,sA,_,barA,_⟩ := sa
  obtain ⟨B,sB,_,barB,_⟩ := sb
  intro y hw
  have out : t ∉ A ∪ B := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact Bool.false_ne_true (offA.symm.trans (sA.2 _ h))
    · exact Bool.false_ne_true (offB.symm.trans (sB.2 _ h))
  apply compare_outside (D := A ∪ B) (y := pr a b) _ K hv _ t st out on
  · intro f ht ho h
    rcases ht with ⟨c,rfl⟩ | ⟨i,rfl⟩
    · exact h
    · rcases of_decide_eq_true h with h | h
      · exact (ho (Finset.mem_union_left _ (h ▸ sA.1))).elim
      · exact (ho (Finset.mem_union_right _ (h ▸ sB.1))).elim
  · intro e he ho
    by_cases eq : e = w
    · exact Or.inl (fun _ => eq ▸ hw)
    right
    intro v hd rd _
    rcases Finset.mem_union.mp hd with h | h
    · exact (eq (barA e he (fun hm => ho (Finset.mem_union_left _ hm)) v h rd)).elim
    · exact (eq (barB e he (fun hm => ho (Finset.mem_union_right _ hm)) v h rd)).elim

def SplitPair (t : Fn) (a b : ℕ) (K : List Ent) :=
  ∃ w ∈ K, w.1 = t ∧ w.2.2.2 = true ∧
    ((w.2.1 (pt a) = true ∧ w.2.2.1 (pt b) = true) ∨
     (w.2.1 (pt b) = true ∧ w.2.2.1 (pt a) = true))

theorem term_cases {f : Fn} {s} {L : List Ent} {T} (hb : Bundle f L T)
    (bd : L.length + T.length ≤ s) (best : Best f s L) {t : Fn} (ht : t ∈ T)
    {a b : ℕ} (offA : t (pt a) = false) (offB : t (pt b) = false)
    (on : t (pr a b) = true) :
    (∃ u, Fork (cone L t) a u ∨ Fork (cone L t) b u) ∨ SplitPair t a b L := by
  let K := cone L t
  have hv : Valid K := cone_valid hb.1 t
  have st : Src K t := by
    rcases hb.2.1 _ ht with h | ⟨e,he,rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨e,cone_mem.mpr ⟨he,Relation.ReflTransGen.refl⟩,rfl⟩
  rcases cone_walk hv st offA offB on with ⟨u,h⟩ | ⟨w,sw⟩
  · exact Or.inl ⟨u,Or.inl h⟩
  rcases cone_walk hv st offB offA (pair_comm a b ▸ on) with ⟨u,h⟩ | ⟨z,sz⟩
  · exact Or.inl ⟨u,Or.inr h⟩
  obtain rfl := stops_meet hv sw sz
  have safe := stops_safe hv st offA offB on sw sz
  obtain ⟨_,_,_,_,hw,op,_,_,u,v,ru,rv,hu,hv',ne⟩ := sw
  obtain ⟨hL,reach⟩ := cone_mem.mp hw
  have eq := sink_reach (fun _ => safe_sink hb bd best
    (fun y h => (hb.2.2 y).2 ⟨t,ht,safe y h⟩)) reach
  refine Or.inr ⟨_,hL,eq,op,?_⟩
  rcases ru with h | h <;> rcases rv with h' | h'
  · exact (ne (h.symm.trans h')).elim
  · exact Or.inl ⟨h ▸ hu,h' ▸ hv'⟩
  · exact Or.inr ⟨h' ▸ hv',h ▸ hu⟩
  · exact (ne (h.symm.trans h')).elim

theorem output_unique {L : List Ent} (hr : Red L) {e d : Ent}
    (he : e ∈ L) (hd : d ∈ L) (eq : e.1 = d.1) : e = d := by
  induction L with
  | nil => simp at he
  | cons w L ih =>
    rcases List.mem_cons.mp he with rfl | he'
    · rcases List.mem_cons.mp hd with rfl | hd'
      · rfl
      · exact (red_new hr (Or.inr ⟨d,hd',eq.symm⟩)).elim
    · rcases List.mem_cons.mp hd with rfl | hd'
      · exact (red_new hr (Or.inr ⟨e,he',eq⟩)).elim
      · exact ih (red_tail hr) he' hd'

def Credit (L : List Ent) (u : Fn) :=
  ∃ d ∈ L, ∃ e ∈ L, d ≠ e ∧ Reads d u ∧ Reads e u ∧
    ∃ t, Reaches L d.1 t ∧ Reaches L e.1 t

theorem fork_credit {L : List Ent} {t u : Fn} {a : ℕ}
    (h : Fork (cone L t) a u) : Credit L u := by
  obtain ⟨_,_,_,_,d,hd,e,he,ne,rd,re⟩ := h
  exact ⟨d,(cone_mem.mp hd).1,e,(cone_mem.mp he).1,ne,rd,re,t,
    (cone_mem.mp hd).2,(cone_mem.mp he).2⟩

def wires (L : List Ent) : List (Fn × Fn) :=
  L.flatMap fun e => [(e.2.1,e.1),(e.2.2.1,e.1)]

theorem wires_length (L : List Ent) : (wires L).length = 2 * L.length := by
  induction L with
  | nil => rfl
  | cons w L ih => simp [wires,List.flatMap_cons] at *; omega

theorem wire_mem {L : List Ent} {u v : Fn} : (u,v) ∈ wires L ↔ Link L u v := by
  simp only [wires,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  unfold Link Reads
  constructor
  · rintro ⟨e,he,h | h⟩
    · exact ⟨e,he,Or.inl h.1.symm,h.2.symm⟩
    · exact ⟨e,he,Or.inr h.1.symm,h.2.symm⟩
  · rintro ⟨e,he,h | h,eq⟩
    · exact ⟨e,he,Or.inl ⟨h.symm,eq.symm⟩⟩
    · exact ⟨e,he,Or.inr ⟨h.symm,eq.symm⟩⟩

theorem credit_finite (L : List Ent) :
    ∃ Q : Finset Fn, ∀ u, u ∈ Q ↔ Credit L u := by
  classical
  refine ⟨((wires L).map Prod.fst).toFinset.filter (Credit L),fun u => ?_⟩
  rw [Finset.mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨d,hd,e,he,_,rd,_⟩ := h
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(u,d.1),wire_mem.mpr ⟨d,hd,rd,rfl⟩,rfl⟩)

theorem reach_color {α : Type} {L : List Ent} (col : Fn → α) {a b : Fn}
    (path : Reaches L a b)
    (step : ∀ u v, Reaches L a u → Link L u v → col u = col v) : col a = col b := by
  induction path with
  | refl => rfl
  | tail path edge ih => exact ih.trans (step _ _ path edge)

theorem drop_forks {L : List Ent} (hr : Red L) (Q : Finset Fn) (hq : ∀ u ∈ Q, Credit L u) :
    ∃ E : Finset (Fn × Fn), E.card + Q.card ≤ 2 * L.length ∧
      ∀ col : Fn → Fn, (∀ p ∈ E, col p.1 = col p.2) →
        ∀ u v, Link L u v → col u = col v := by
  classical
  let choose (u : Fn) := if h : Credit L u then h.choose.1 else u
  have spec (u : Fn) (hu : u ∈ Q) : Link L u (choose u) ∧
      ∃ v, v ≠ choose u ∧ Link L u v ∧ ∃ t, Reaches L (choose u) t ∧ Reaches L v t := by
    have h := hq u hu
    obtain ⟨hd,e,he,ne,rd,re,t,pd,pe⟩ := h.choose_spec
    simp only [choose,dite_eq_left h]
    exact ⟨⟨_,hd,rd,rfl⟩,e.1,fun eq => ne (output_unique hr he hd eq).symm,
      ⟨e,he,re,rfl⟩,t,pd,pe⟩
  let A := (wires L).toFinset
  let D := Q.image fun u => (u,choose u)
  let E := A \ D
  have sub : D ⊆ A := by
    intro p hp
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hp
    exact List.mem_toFinset.mpr (wire_mem.mpr (spec u hu).1)
  have cardD : D.card = Q.card :=
    Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)
  refine ⟨E,?_,?_⟩
  · have he := Finset.card_sdiff_add_card_eq_card sub
    have bd := List.toFinset_card_le (wires L)
    rw [wires_length] at bd
    change A.card ≤ 2 * L.length at bd
    change (A \ D).card + Q.card ≤ _
    omega
  · intro col same u v edge
    have go (k : ℕ) (u v : Fn) (hk : k = L.length - rank L u) (edge : Link L u v) :
        col u = col v := by
      induction k using Nat.strong_induction_on generalizing u v with
      | ind k ih =>
        have base {x} (hx : Link L u x) (keep : (u,x) ∉ D) : col u = col x :=
          same _ (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (wire_mem.mpr hx),keep⟩)
        by_cases hd : (u,v) ∈ D
        swap
        · exact base edge hd
        obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp hd
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        obtain ⟨_,w,ne,ew,t,pv,pw⟩ := spec j hj
        have keep : (j,w) ∉ D := by
          rintro hm
          obtain ⟨i,_,eq⟩ := Finset.mem_image.mp hm
          obtain ⟨rfl,eq'⟩ := Prod.mk.inj eq
          exact ne eq'.symm
        have later (x : Fn) (ex : Link L j x) (px : Reaches L x t) : col x = col t := by
          apply reach_color col px
          intro a b path ab
          have lt := (link_rank hr ex).trans_le (reach_rank hr path)
          have lb := rank_bound L a
          exact ih _ (by omega) a b rfl ab
        exact (base ew keep).trans ((later w ew pw).trans (later _ edge pv).symm)
    exact go _ u v rfl edge

theorem label_edges {α : Type} [DecidableEq α] (E : Finset (α × α)) (V : Finset α) :
    ∃ col : α → α, (∀ p ∈ E, col p.1 = col p.2) ∧ V.card ≤ (V.image col).card + E.card := by
  classical
  induction E using Finset.induction_on with
  | empty => exact ⟨id,by simp,by simp⟩
  | @insert p E hp ih =>
    obtain ⟨col,same,bd⟩ := ih
    let merge (x : α) := if x = col p.1 then col p.2 else x
    let new (x : α) := merge (col x)
    have sub : V.image col ⊆ insert (col p.1) (V.image new) := by
      intro v hv
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
      by_cases h : col x = col p.1
      · simp [h]
      · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨x,hx,by simp [new,merge,h]⟩)
    have hle := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
    refine ⟨new,?_,?_⟩
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · simp [new,merge]
      · exact congrArg merge (same q hq)
    · rw [Finset.card_insert_of_notMem hp]; omega

theorem fresh_bound {α : Type} [DecidableEq α] (F : List (α × α)) (fresh : FreshPairs F)
    (col : α → α) (same : ∀ p ∈ F, col p.1 = col p.2) (V : Finset α)
    (inside : ∀ p ∈ F, p.1 ∈ V ∧ p.2 ∈ V) :
    F.length + (V.image col).card ≤ V.card := by
  induction F generalizing V with
  | nil => simpa using (Finset.card_image_le (s := V) (f := col))
  | cons p F ih =>
    obtain ⟨ne,avoid,fresh⟩ := fresh
    have hp := inside p List.mem_cons_self
    have step := ih fresh (fun q hq => same q (List.mem_cons_of_mem _ hq)) (V.erase p.1) (by
      intro q hq
      obtain ⟨h₁,h₂⟩ := inside q (List.mem_cons_of_mem _ hq)
      exact ⟨Finset.mem_erase.mpr ⟨(avoid q hq).1,h₁⟩,Finset.mem_erase.mpr ⟨(avoid q hq).2,h₂⟩⟩)
    have sub : V.image col ⊆ (V.erase p.1).image col := by
      intro u hu
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
      by_cases h : x = p.1
      · exact Finset.mem_image.mpr ⟨p.2,Finset.mem_erase.mpr ⟨ne.symm,hp.2⟩,
          (same p List.mem_cons_self).symm.trans (congrArg col h.symm)⟩
      · exact Finset.mem_image.mpr ⟨x,Finset.mem_erase.mpr ⟨h,hx⟩,rfl⟩
    have := Finset.card_le_card sub
    have := Finset.card_erase_add_one hp.1
    simp only [List.length_cons]
    omega

theorem compare_edges {α : Type} [DecidableEq α] (F : List (α × α)) (E : Finset (α × α))
    (fresh : FreshPairs F) (h : ∀ col : α → α, (∀ p ∈ E, col p.1 = col p.2) →
      ∀ p ∈ F, col p.1 = col p.2) : F.length ≤ E.card := by
  let V := (F.map Prod.fst).toFinset ∪ (F.map Prod.snd).toFinset
  obtain ⟨col,same,bd⟩ := label_edges E V
  have := fresh_bound F fresh col (h col same) V (fun p hp =>
    ⟨Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem hp)),
     Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem hp))⟩)
  omega

theorem fresh_map {α β : Type} (f : α → β) (inj : Function.Injective f)
    (F : List (α × α)) (hf : FreshPairs F) : FreshPairs (F.map fun p => (f p.1,f p.2)) := by
  induction F with
  | nil => trivial
  | cons p F ih =>
    refine ⟨fun h => hf.1 (inj h),?_,ih hf.2.2⟩
    intro q hq
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hq
    exact ⟨fun h => (hf.2.1 w hw).1 (inj h),fun h => (hf.2.1 w hw).2 (inj h)⟩

theorem gate_fresh (F : List (Fn × Fn)) (hf : FreshPairs F)
    (base : ∀ p ∈ F, Triv p.1 ∧ Triv p.2) (L : List Ent) (hr : Red L) :
    FreshPairs (L.map (fun e => (e.1,e.2.1)) ++ F) := by
  induction L with
  | nil => exact hf
  | cons e L ih =>
    have new := red_new hr
    refine ⟨fun h => new (h ▸ hr.1.2.2.1),?_,ih (red_tail hr)⟩
    intro q hq
    rcases List.mem_append.mp hq with h | h
    · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp h
      exact ⟨fun eq => new (Or.inr ⟨d,hd,eq⟩),fun eq => new
        (eq ▸ source_operand hr.1.1 hd (Or.inl rfl : Reads d d.2.1))⟩
    · exact ⟨fun eq => new (Or.inl (eq ▸ (base q h).1)),
        fun eq => new (Or.inl (eq ▸ (base q h).2))⟩

theorem bundle_term {n} {G : SimpleGraph (Fin n)} {f : Fn} {L : List Ent} {T}
    (hb : Bundle f L T) (ptf : PT G.Adj f) {a b : Fin n} (edge : G.Adj a b) :
    ∃ t ∈ T, t (pr a b) = true := (hb.2.2 _).1 ((ptf.2.2 a b edge.ne).2 edge)

theorem term_off {n} {G : SimpleGraph (Fin n)} {f : Fn} {L : List Ent} {T}
    (hb : Bundle f L T) (ptf : PT G.Adj f) {t} (ht : t ∈ T) (a : Fin n) : t (pt a) = false := by
  cases h : t (pt a)
  · rfl
  · have := (hb.2.2 _).2 ⟨t,ht,h⟩
    simp [ptf.2.1 a] at this

theorem edge_rank_bound {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hf : Forest G)
    {f : Fn} {L : List Ent} {T} (hr : Red L) (hb : Bundle f L T) (ptf : PT G.Adj f)
    (Q : Finset Fn) (hq : ∀ u ∈ Q, Credit L u) : G.edgeFinset.card + Q.card ≤ L.length := by
  classical
  obtain ⟨E,size,restore⟩ := drop_forks hr Q hq
  obtain ⟨F,ef,fresh,edges⟩ := forest_pairs G hf
  let var (a : Fin n) := Proj a.val
  let B := F.map fun p => (var p.1,var p.2)
  let A := L.map (fun e => (e.1,e.2.1)) ++ B
  have hB : FreshPairs B := fresh_map var (fun _ _ h => Fin.ext (proj_inj h)) F fresh
  have hA : FreshPairs A := gate_fresh B hB (by
    intro p hp
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
    exact ⟨Or.inr ⟨_,rfl⟩,Or.inr ⟨_,rfl⟩⟩) L hr
  have bd := compare_edges A E hA (by
    intro col same p hp
    have wire := restore col same
    rcases List.mem_append.mp hp with h | h
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
      exact (wire _ _ ⟨e,he,Or.inl rfl,rfl⟩).symm
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    obtain ⟨t,ht,on⟩ := bundle_term hb ptf (edges q hq)
    have connect (a b : Fin n) (on : t (pr a b) = true) : col (var a) = col t := by
      have diff : t (pt b) ≠ t (pr a b) := by rw [term_off hb ptf ht b,on]; decide
      have path := reaches_input hb.1 (hb.2.1 t ht) (pair_away a b) diff
      exact reach_color col path (fun u v _ => wire u v)
    exact (connect q.1 q.2 on).trans (connect q.2 q.1 (pair_comm _ _ ▸ on)).symm)
  simp only [A,B,List.length_append,List.length_map] at bd
  omega

def Orient {α : Type} (p : α × α) (a b : α) := p = (a,b) ∨ p = (b,a)

theorem orient_edge {n} {G : SimpleGraph (Fin n)} {p : Fin n × Fin n} {a b}
    (adj : G.Adj p.1 p.2) (h : Orient p a b) : G.Adj a b := by
  rcases h with rfl | rfl
  · exact adj
  · exact adj.symm

theorem orient_apart {α : Type} {p q : α × α} {a b x y}
    (hp : Orient p a b) (hq : Orient q x y) (dis : Apart p q) : Apart (a,b) (x,y) := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> unfold Apart at * <;> grind

def Charge {n} (L : List Ent) (T : List Fn) (p : Fin n × Fin n) : Sum Fn Fn → Prop
  | .inl u => ∃ t ∈ T, ∃ a b, Orient p a b ∧ t (pr a b) = true ∧ Fork (cone L t) a u
  | .inr t => t ∈ T ∧ ∃ a b, Orient p a b ∧ ∃ w ∈ L, w.1 = t ∧ w.2.2.2 = true ∧
      w.2.1 (pt a) = true ∧ w.2.2.1 (pt b) = true

theorem get_charge {n} {G : SimpleGraph (Fin n)} {f : Fn} {L : List Ent} {T s}
    (hb : Bundle f L T) (bd : L.length + T.length ≤ s) (best : Best f s L) (ptf : PT G.Adj f)
    (p : Fin n × Fin n) (adj : G.Adj p.1 p.2) : ∃ i, Charge L T p i := by
  obtain ⟨t,ht,on⟩ := bundle_term hb ptf adj
  have walk := term_cases hb bd best ht (term_off hb ptf ht p.1) (term_off hb ptf ht p.2) on
  rcases walk with ⟨u,h | h⟩ | ⟨w,hw,eq,op,h | h⟩
  · exact ⟨.inl u,t,ht,p.1,p.2,Or.inl rfl,on,h⟩
  · exact ⟨.inl u,t,ht,p.2,p.1,Or.inr rfl,pair_comm _ _ ▸ on,h⟩
  · exact ⟨.inr t,ht,p.1,p.2,Or.inl rfl,w,hw,eq,op,h⟩
  · exact ⟨.inr t,ht,p.2,p.1,Or.inr rfl,w,hw,eq,op,h⟩

theorem term_edge {n} {G : SimpleGraph (Fin n)} {f : Fn} {L : List Ent} {T}
    (hb : Bundle f L T) (ptf : PT G.Adj f) {t} (ht : t ∈ T) {a b : Fin n} (hne : a ≠ b)
    (on : t (pr a b) = true) : G.Adj a b := (ptf.2.2 a b hne).1 ((hb.2.2 _).2 ⟨t,ht,on⟩)

theorem term_source {L : List Ent} {t : Fn} (h : Src L t) : Src (cone L t) t := by
  rcases h with h | ⟨e,he,rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨e,cone_mem.mpr ⟨he,Relation.ReflTransGen.refl⟩,rfl⟩

theorem fork_hot {L : List Ent} {a : ℕ} {u : Fn} (h : Fork L a u) : u (pt a) = true := by
  obtain ⟨_,sd,hu,_⟩ := h
  exact sd.2 _ hu

theorem cross_cycle {n} {G : SimpleGraph (Fin n)} (hf : Forest G) {a b x y : Fin n}
    (dis : Apart (a,b) (x,y)) (ab : G.Adj a b) (xy : G.Adj x y)
    (xb : G.Adj x b) (ay : G.Adj a y) : False :=
  noRing4 hf ab dis.2.2.2.symm xb.symm dis.1 xy dis.2.2.2 ay.symm dis.1.symm

theorem different_charges {n} {G : SimpleGraph (Fin n)} (hf : Forest G)
    {f : Fn} {L : List Ent} {T} (hr : Red L) (hb : Bundle f L T) (ptf : PT G.Adj f)
    {p q : Fin n × Fin n} (ep : G.Adj p.1 p.2) (eq : G.Adj q.1 q.2) (dis : Apart p q)
    (i : Sum Fn Fn) (hp : Charge L T p i) (hq : Charge L T q i) : False := by
  cases i with
  | inl u =>
    obtain ⟨t,ht,a,b,orientP,onP,forkP⟩ := hp
    obtain ⟨r,hr',x,y,orientQ,onQ,forkQ⟩ := hq
    have apart := orient_apart orientP orientQ dis
    apply cross_cycle hf apart (orient_edge ep orientP) (orient_edge eq orientQ)
    · apply term_edge hb ptf ht apart.2.2.1.symm
      exact fork_transfer (cone_valid hb.1 t) (term_source (hb.2.1 _ ht))
        (term_off hb ptf ht a) onP forkP (fork_hot forkQ)
    · apply term_edge hb ptf hr' apart.2.1
      exact fork_transfer (cone_valid hb.1 r) (term_source (hb.2.1 _ hr'))
        (term_off hb ptf hr' x) onQ forkQ (fork_hot forkP)
  | inr t =>
    obtain ⟨ht,a,b,orientP,w,hw,ew,op,ha,hb'⟩ := hp
    obtain ⟨_,x,y,orientQ,z,hz,ez,_,hx,hy⟩ := hq
    obtain rfl := output_unique hr hw hz (ew.trans ez.symm)
    have apart := orient_apart orientP orientQ dis
    have left := src_mono hb.1 (source_operand hb.1 hw (Or.inl rfl : Reads w w.2.1))
    have right := src_mono hb.1 (source_operand hb.1 hw (Or.inr rfl : Reads w w.2.2.1))
    have cross (i j : Fin n) (ne : i ≠ j) (hi : w.2.1 (pt i) = true)
        (hj : w.2.2.1 (pt j) = true) : G.Adj i j := by
      apply term_edge hb ptf ht ne
      rw [← ew,ent_eq hb.1 hw]
      simp [bop,op,pair_mono_left left i j hi,pair_mono_right right i j hj]
    exact cross_cycle hf apart (orient_edge ep orientP) (orient_edge eq orientQ)
      (cross x b apart.2.2.1.symm hx hb') (cross a y apart.2.1 ha hy)

theorem matching_bound {n} {G : SimpleGraph (Fin n)} (hf : Forest G)
    {f : Fn} {L : List Ent} {T s} (hr : Red L) (hb : Bundle f L T)
    (bd : L.length + T.length ≤ s) (best : Best f s L) (ptf : PT G.Adj f)
    (M : Finset (Fin n × Fin n)) (adj : ∀ p ∈ M, G.Adj p.1 p.2)
    (sep : ∀ p ∈ M, ∀ q ∈ M, p ≠ q → Apart p q)
    (Q : Finset Fn) (hq : ∀ u, u ∈ Q ↔ Credit L u) : M.card ≤ Q.card + T.length := by
  classical
  let pick (p : Fin n × Fin n) :=
    if h : G.Adj p.1 p.2 then (get_charge hb bd best ptf p h).choose else Sum.inl Zero
  have claim (p) (hp : p ∈ M) : Charge L T p (pick p) := by
    simpa [pick,adj p hp] using (get_charge hb bd best ptf p (adj p hp)).choose_spec
  have into (p) (hp : p ∈ M) : pick p ∈ Q.disjSum T.toFinset := by
    have c := claim p hp
    cases hh : pick p with
    | inl u =>
      rw [hh] at c
      obtain ⟨_,_,_,_,_,_,fork⟩ := c
      simpa using (hq _).2 (fork_credit fork)
    | inr t =>
      rw [hh] at c
      simpa using c.1
  have size := Finset.card_le_card_of_injOn pick into (by
    intro a ha b hb' eq
    by_contra ne
    have h₂ := claim b hb'
    rw [← eq] at h₂
    exact different_charges hf hr hb ptf (adj a ha) (adj b hb') (sep a ha b hb' ne) _
      (claim a ha) h₂)
  rw [Finset.card_disjSum] at size
  have := List.toFinset_card_le T
  omega

theorem forest_program {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hf : Forest G)
    {f : Fn} {B : List Ent} (sol : Sol f B) (ptf : PT G.Adj f) :
    ∃ T : Finset (Fin n), (∀ a b, G.Adj a b → a ∈ T ∨ b ∈ T) ∧
      G.edgeFinset.card + T.card ≤ B.length + 1 := by
  obtain ⟨L,U,hr,hb,bd,best⟩ := best_bundle sol
  obtain ⟨M,T,adj,sep,cov,sz⟩ := matched_cover G hf
  obtain ⟨Q,hq⟩ := credit_finite L
  have matchSize := matching_bound hf hr hb bd best ptf M adj sep Q hq
  have rankSize := edge_rank_bound G hf hr hb ptf Q (fun u hu => (hq u).1 hu)
  exact ⟨T,cov,by omega⟩

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w =
      wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

theorem split_at {α : Type} : ∀ (l : List α) (p : ℕ) (g : α), l[p]? = some g →
    ∃ pre post, l = pre ++ g :: post ∧ pre.length = p := by
  intro l
  induction l with
  | nil => intro p g h; simp at h
  | cons x l ih =>
    intro p g h
    cases p with
    | zero =>
      simp at h
      subst h
      exact ⟨[], l, rfl, rfl⟩
    | succ p =>
      simp at h
      obtain ⟨pre, post, rfl, rfl⟩ := ih p g h
      exact ⟨x :: pre, post, rfl, rfl⟩

theorem gate_value {d : ℕ} (C : Circuit) (x : Fin d → Bool) (p : Nat) (g : Gate)
    (hp : C.gates[p]? = some g) :
    (C.wires (List.ofFn x)).getD (d + p) false =
      g.op.eval (g.inputs.map fun a =>
        if a < d + p then (C.wires (List.ofFn x)).getD a false else false) := by
  obtain ⟨pre, post, hgs, plen⟩ := split_at C.gates p g hp
  let w := wiresFrom pre (List.ofFn x)
  have wl : w.length = d + p := by simp [w, length_wiresFrom, plen]
  simp only [Circuit.wires, hgs, List.foldl_append, List.foldl_cons]
  change (wiresFrom post (w ++ [g.op.eval (g.inputs.map (fun i => w.getD i false))])).getD
        (d + p) false = _
  rw [getD_wiresFrom _ _ _ (by simp [wl])]
  have headValue : (w ++ [g.op.eval (g.inputs.map (fun i => w.getD i false))]).getD (d + p) false =
      g.op.eval (g.inputs.map (fun i => w.getD i false)) := by rw [← wl]; simp
  rw [headValue]
  congr 1
  apply List.map_congr_left
  intro a ha
  by_cases h : a < d + p
  · simp only [h, ↓reduceIte]
    change w.getD a false = (wiresFrom post
           (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])).getD a false
    rw [getD_wiresFrom post (w ++ [_]) a (by simp [wl]; omega)]
    rw [List.getD_append _ _ _ _ (by simpa [wl] using h)]
  · simp only [h, ↓reduceIte]
    rw [List.getD_eq_default _ _ (by omega)]

def W (C : Circuit) (d : ℕ) (p : ℕ) : Fn :=
  fun y => (C.wires (List.ofFn (fun i : Fin d => y i))).getD p false

theorem W_input (C : Circuit) (d p : ℕ) (hp : p < d) : W C d p = fun y => y p := by
  funext y
  show (wiresFrom C.gates (List.ofFn (fun i : Fin d => y i))).getD p false = y p
  rw [getD_wiresFrom _ _ _ (by simpa using hp)]
  simp [hp]

theorem W_big (C : Circuit) (d p : ℕ) (hp : d + C.gates.length ≤ p) : W C d p = fun _ => false := by
  funext y
  show (wiresFrom C.gates (List.ofFn (fun i : Fin d => y i))).getD p false = false
  rw [List.getD_eq_default]
  rw [length_wiresFrom]; simpa using hp

theorem gate_ent (C : Circuit) (hm : Monotone2 C) (d p : ℕ) (g : Gate)
    (hp : C.gates[p]? = some g) :
    ∃ (u v : Fn) (a : Bool), W C d (d + p) = (fun y => bop a (u y) (v y)) ∧
      (Triv u ∨ ∃ q < p, u = W C d (d + q)) ∧ (Triv v ∨ ∃ q < p, v = W C d (d + q)) := by
  have gv : ∀ y : ℕ → Bool, W C d (d + p) y =
      g.op.eval (g.inputs.map fun a => if a < d + p then W C d a y else false) :=
    fun y => gate_value C (fun i : Fin d => y i) p g hp
  have src : ∀ a : ℕ, Triv (fun y => if a < d + p then W C d a y else false) ∨
      ∃ q < p, (fun y => if a < d + p then W C d a y else false) = W C d (d + q) := by
    intro a
    by_cases h1 : a < d
    · left; right
      refine ⟨a, ?_⟩
      funext y
      have h2 : a < d + p := by omega
      simp only [h2, ↓reduceIte]
      rw [W_input C d a h1]
    · by_cases h2 : a < d + p
      · right
        refine ⟨a - d, by omega, ?_⟩
        funext y
        have e : d + (a - d) = a := by omega
        simp only [h2, ↓reduceIte, e]
      · left; left
        exact ⟨false, by funext y; simp only [h2, ↓reduceIte]⟩
  obtain ⟨hop, hlen⟩ := hm g (List.mem_of_getElem? hp)
  have hop' : g.op = GateOp.and ∨ g.op = GateOp.or := by simpa using hop
  rcases hi : g.inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · rcases hop' with ho | ho
    · exact ⟨fun _ => true, fun _ => true, true, by funext y; rw [gv y, hi, ho]; rfl,
        Or.inl (Or.inl ⟨true, rfl⟩), Or.inl (Or.inl ⟨true, rfl⟩)⟩
    · exact ⟨fun _ => false, fun _ => false, false, by funext y; rw [gv y, hi, ho]; rfl,
        Or.inl (Or.inl ⟨false, rfl⟩), Or.inl (Or.inl ⟨false, rfl⟩)⟩
  · refine ⟨_, _, true, ?_, src a, src a⟩
    funext y
    rw [gv y, hi]
    rcases hop' with ho | ho <;> rw [ho] <;> simp [GateOp.eval, bop]
  · rcases hop' with ho | ho
    · refine ⟨_, _, true, ?_, src a, src b⟩
      funext y
      rw [gv y, hi, ho]; simp [GateOp.eval, bop]
    · refine ⟨_, _, false, ?_, src a, src b⟩
      funext y
      rw [gv y, hi, ho]; simp [GateOp.eval, bop]
  · rw [hi] at hlen; simp at hlen

theorem prog (C : Circuit) (hm : Monotone2 C) (d : ℕ) : ∀ m : ℕ, m ≤ C.gates.length →
    ∃ L : List Ent, Valid L ∧ L.length = m ∧ ∀ q < m, ∃ e ∈ L, e.1 = W C d (d + q) := by
  intro m
  induction m with
  | zero => intro _; exact ⟨[], trivial, rfl, by intro q hq; omega⟩
  | succ m ih =>
    intro hle
    obtain ⟨L, hV, hlen, hall⟩ := ih (by omega)
    have hlt : m < C.gates.length := by omega
    obtain ⟨u, v, a, hf, hu, hv⟩ := gate_ent C hm d m (C.gates[m]) (List.getElem?_eq_getElem hlt)
    have hsrc : ∀ w : Fn, (Triv w ∨ ∃ q < m, w = W C d (d + q)) → Src L w := by
      intro w hw
      rcases hw with ht | ⟨q, hq, rfl⟩
      · exact Or.inl ht
      · exact Or.inr (hall q hq)
    refine ⟨(W C d (d + m), u, v, a) :: L, ⟨hV, hf, hsrc u hu, hsrc v hv⟩, by simp [hlen], ?_⟩
    intro q hq
    by_cases hqm : q = m
    · subst hqm; exact ⟨_, List.mem_cons_self, rfl⟩
    · obtain ⟨e, he, hee⟩ := hall q (by omega)
      exact ⟨e, List.mem_cons_of_mem _ he, hee⟩

theorem wire_mono (C : Circuit) (hm : Monotone2 C) (d p : ℕ) : Mono (W C d p) := by
  by_cases h1 : p < d
  · rw [W_input C d p h1]; exact triv_mono (Or.inr ⟨p, rfl⟩)
  by_cases h2 : d + C.gates.length ≤ p
  · rw [W_big C d p h2]; exact triv_mono (Or.inl ⟨false, rfl⟩)
  obtain ⟨L, hV, -, hall⟩ := prog C hm d C.gates.length (le_refl _)
  obtain ⟨e, he, hee⟩ := hall (p - d) (by omega)
  have e' : d + (p - d) = p := by omega
  rw [e'] at hee
  rw [← hee]
  exact chain Mono (fun a u v hu hv y y' hy h => bop_mono a _ _ _ _ (hu y y' hy) (hv y y' hy) h)
    L hV (fun e _ => Or.inr ⟨triv_mono, triv_mono⟩) e he

def wf (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wf_snoc (gs : List Gate) (g : Gate) (w : List Bool) :
    wf (gs ++ [g]) w = wf gs w ++ [g.op.eval (g.inputs.map fun i => (wf gs w).getD i false)] := by
  simp [wf, List.foldl_append]

def V {n : ℕ} (fs : List ((Fin n → Bool) → Bool)) (x : Fin n → Bool) : List Bool :=
  List.ofFn x ++ fs.map (fun f => f x)

def Sem {n : ℕ} (gs : List Gate) (fs : List ((Fin n → Bool) → Bool)) : Prop :=
  ∀ x : Fin n → Bool, wf gs (List.ofFn x) = V fs x

def Val {n : ℕ} (fs : List ((Fin n → Bool) → Bool)) (i : ℕ) (F : (Fin n → Bool) → Bool) : Prop :=
  i < n + fs.length ∧ ∀ x, (V fs x).getD i false = F x

theorem V_append {n : ℕ} (fs fs' : List ((Fin n → Bool) → Bool)) (x : Fin n → Bool) :
    V (fs ++ fs') x = V fs x ++ fs'.map (fun f => f x) := by
  simp [V]

theorem V_length {n : ℕ} (fs : List ((Fin n → Bool) → Bool)) (x : Fin n → Bool) :
    (V fs x).length = n + fs.length := by simp [V]

theorem V_read {n : ℕ} (fs : List ((Fin n → Bool) → Bool)) (x : Fin n → Bool) (j : ℕ)
    (hj : j < fs.length) : (V fs x).getD (n + j) false = fs.getD j (fun _ => false) x := by
  simp only [V]
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp [List.getD_eq_getElem?_getD, hj]

theorem val_ext {n : ℕ} {fs : List ((Fin n → Bool) → Bool)} {i : ℕ} {F : (Fin n → Bool) → Bool}
    (h : Val fs i F) (fs' : List ((Fin n → Bool) → Bool)) : Val (fs ++ fs') i F := by
  refine ⟨by have := h.1; simp; omega, fun x => ?_⟩
  rw [V_append, List.getD_append _ _ _ _ (by rw [V_length]; exact h.1)]
  exact h.2 x

theorem val_congr {n : ℕ} {fs : List ((Fin n → Bool) → Bool)} {i : ℕ}
    {F F' : (Fin n → Bool) → Bool} (h : Val fs i F) (e : ∀ x, F x = F' x) : Val fs i F' :=
  ⟨h.1, fun x => by rw [h.2 x, e x]⟩

theorem val_in {n : ℕ} (fs : List ((Fin n → Bool) → Bool)) (a : Fin n) :
    Val fs a.val (fun x => x a) := by
  refine ⟨by omega, fun x => ?_⟩
  simp only [V]
  rw [List.getD_append _ _ _ _ (by simp)]
  simp

theorem val_new {n : ℕ} (fs : List ((Fin n → Bool) → Bool)) (f : (Fin n → Bool) → Bool) :
    Val (fs ++ [f]) (n + fs.length) f := by
  refine ⟨by simp, fun x => ?_⟩
  rw [V_read _ _ _ (by simp)]
  rw [List.getD_append_right _ _ _ _ le_rfl]
  simp

theorem sem_snoc {n : ℕ} {gs : List Gate} {fs : List ((Fin n → Bool) → Bool)} (h : Sem gs fs)
    (op : GateOp) (a b : ℕ) (A B : (Fin n → Bool) → Bool) (ha : Val fs a A) (hb : Val fs b B) :
    Sem (gs ++ [⟨op, [a, b]⟩]) (fs ++ [fun x => op.eval [A x, B x]]) := by
  intro x
  rw [wf_snoc, h x, V_append]
  simp only [List.map_cons, List.map_nil, ha.2 x, hb.2 x]

def StarMono (gs : List Gate) : Prop :=
  ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

def St {n : ℕ} (G : SimpleGraph (Fin n)) (P : Fin n → Prop) (gs : List Gate)
    (fs : List ((Fin n → Bool) → Bool)) : Prop :=
  Sem gs fs ∧ fs.length = gs.length ∧ StarMono gs ∧
  (∀ j < gs.length, (gs.getD j ⟨GateOp.or, []⟩).op = GateOp.and →
    ∃ l, P l ∧ ∀ x, fs.getD j (fun _ => false) x = true → x l = true) ∧
  (∀ j < gs.length, (gs.getD j ⟨GateOp.or, []⟩).op = GateOp.and →
    ∃ c v : Fin n, G.Adj c v ∧
      fs.getD j (fun _ => false) (PEqualNP.EdgeOwnership.pairInput c v) = true ∧
      ∀ i < j, (gs.getD i ⟨GateOp.or, []⟩).op = GateOp.and →
        fs.getD i (fun _ => false) (PEqualNP.EdgeOwnership.pairInput c v) = false)

theorem st_nil {n : ℕ} (G : SimpleGraph (Fin n)) (P : Fin n → Prop) : St G P [] [] := by
  refine ⟨fun x => by simp [wf, V], rfl, by simp [StarMono], ?_, ?_⟩ <;> simp

theorem st_weak {n : ℕ} {G : SimpleGraph (Fin n)} {P Q : Fin n → Prop} {gs fs}
    (h : St G P gs fs) (hPQ : ∀ l, P l → Q l) : St G Q gs fs := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, h3, fun j hj hand => ?_, h5⟩
  obtain ⟨l, hl, hl2⟩ := h4 j hj hand
  exact ⟨l, hPQ l hl, hl2⟩

theorem push {n : ℕ} {G : SimpleGraph (Fin n)} {P : Fin n → Prop} {gs : List Gate}
    {fs : List ((Fin n → Bool) → Bool)} (h : St G P gs fs) (op : GateOp)
    (hop : op = GateOp.and ∨ op = GateOp.or) (a b : ℕ) (A B : (Fin n → Bool) → Bool)
    (ha : Val fs a A) (hb : Val fs b B)
    (nA : op = GateOp.and → ∃ l, P l ∧ ∀ x, op.eval [A x, B x] = true → x l = true)
    (nB : op = GateOp.and → ∃ c v : Fin n, G.Adj c v ∧
      op.eval [A (PEqualNP.EdgeOwnership.pairInput c v), B (PEqualNP.EdgeOwnership.pairInput c v)]
        = true ∧
      ∀ i < gs.length, (gs.getD i ⟨GateOp.or, []⟩).op = GateOp.and →
        fs.getD i (fun _ => false) (PEqualNP.EdgeOwnership.pairInput c v) = false) :
    St G P (gs ++ [⟨op, [a, b]⟩]) (fs ++ [fun x => op.eval [A x, B x]]) ∧
      Val (fs ++ [fun x => op.eval [A x, B x]]) (n + fs.length) (fun x => op.eval [A x, B x]) := by
  obtain ⟨hs, hl, hm, hA, hB⟩ := h
  refine ⟨⟨sem_snoc hs op a b A B ha hb, by simp [hl], ?_, ?_, ?_⟩, val_new _ _⟩
  · intro g hg
    rcases List.mem_append.1 hg with hg | hg
    · exact hm g hg
    · simp only [List.mem_singleton] at hg
      subst hg
      rcases hop with e | e <;> simp [e]
  · intro j hj hand
    rw [List.length_append, List.length_singleton] at hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
    · rw [List.getD_append _ _ _ _ hj] at hand
      obtain ⟨l, hl1, hl2⟩ := hA j hj hand
      refine ⟨l, hl1, fun x hx => hl2 x ?_⟩
      rwa [List.getD_append _ _ _ _ (by omega)] at hx
    · subst hj
      rw [List.getD_append_right _ _ _ _ le_rfl] at hand
      simp only [Nat.sub_self, List.getD_cons_zero] at hand
      obtain ⟨l, hl1, hl2⟩ := nA hand
      refine ⟨l, hl1, fun x hx => hl2 x ?_⟩
      rw [← hl, List.getD_append_right _ _ _ _ le_rfl] at hx
      simpa using hx
  · intro j hj hand
    rw [List.length_append, List.length_singleton] at hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
    · rw [List.getD_append _ _ _ _ hj] at hand
      obtain ⟨c, v, hadj, h1, h2⟩ := hB j hj hand
      refine ⟨c, v, hadj, ?_, fun i hi hand' => ?_⟩
      · rw [List.getD_append _ _ _ _ (by omega)]; exact h1
      · rw [List.getD_append _ _ _ _ (by omega)] at hand'
        rw [List.getD_append _ _ _ _ (by omega)]
        exact h2 i hi hand'
    · subst hj
      rw [List.getD_append_right _ _ _ _ le_rfl] at hand
      simp only [Nat.sub_self, List.getD_cons_zero] at hand
      obtain ⟨c, v, hadj, h1, h2⟩ := nB hand
      refine ⟨c, v, hadj, ?_, fun i hi hand' => ?_⟩
      · rw [← hl, List.getD_append_right _ _ _ _ le_rfl]
        simpa using h1
      · rw [List.getD_append _ _ _ _ hi] at hand'
        rw [List.getD_append _ _ _ _ (by omega)]
        exact h2 i hi hand'

theorem star_chain {n : ℕ} {G : SimpleGraph (Fin n)} {P : Fin n → Prop} :
    ∀ (rest : List (Fin n)) (gs : List Gate) (fs : List ((Fin n → Bool) → Bool)) (a : ℕ)
      (A : (Fin n → Bool) → Bool), St G P gs fs → Val fs a A →
      ∃ gs' fs' o, St G P gs' fs' ∧ (∃ fsn, fs' = fs ++ fsn) ∧
        gs'.length = gs.length + rest.length ∧
        Val fs' o (fun x => A x || rest.any (fun w => x w))
  | [], gs, fs, a, A, h, ha => ⟨gs, fs, a, h, ⟨[], by simp⟩, by simp, by simpa using ha⟩
  | w :: rest, gs, fs, a, A, h, ha => by
    obtain ⟨h1, h2⟩ := push h GateOp.or (Or.inr rfl) a w.val A (fun x => x w) ha (val_in fs w)
      (fun e => by simp at e) (fun e => by simp at e)
    obtain ⟨gs', fs', o, h3, ⟨fsn, hfs⟩, hlen, hv⟩ := star_chain rest _ _ _ _ h1 h2
    refine ⟨gs', fs', o, h3,
      ⟨(fun x => GateOp.or.eval [A x, x w]) :: fsn, by rw [hfs]; simp⟩,
    ?_, ?_⟩
    · rw [hlen]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
    refine ⟨hv.1, fun x => ?_⟩
    rw [hv.2 x]
    simp [GateOp.eval, Bool.or_assoc]

def N {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Finset (Fin n)) (c : Fin n) :
    Finset (Fin n) :=
  Finset.univ.filter (fun w => G.Adj c w ∧ ¬ (w ∈ C ∧ w < c))

def gad {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Finset (Fin n)) (c : Fin n)
    (x : Fin n → Bool) : Bool :=
  x c && decide (∃ w ∈ N G C c, x w = true)

theorem gad_empty {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {C : Finset (Fin n)}
    {c : Fin n} (h : N G C c = ∅) (x : Fin n → Bool) : gad G C c x = false := by
  simp [gad, h]

theorem gadget {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {C : Finset (Fin n)}
    {P : Fin n → Prop} (c : Fin n) (hP : ∀ l, P l → l ∈ C ∧ l < c) (hne : (N G C c).Nonempty)
    (gs : List Gate) (fs : List ((Fin n → Bool) → Bool)) (h : St G P gs fs) :
    ∃ gs' fs' o, St G (fun l => P l ∨ l = c) gs' fs' ∧ (∃ fsn, fs' = fs ++ fsn) ∧
      gs'.length = gs.length + (N G C c).card ∧ Val fs' o (gad G C c) := by
  have hL : (N G C c).toList ≠ [] := by
    rw [Ne, Finset.toList_eq_nil]; exact hne.ne_empty
  obtain ⟨w0, rest, hL⟩ := List.exists_cons_of_ne_nil hL
  have hw0 : w0 ∈ N G C c := by
    rw [← Finset.mem_toList, hL]; exact List.mem_cons_self
  have hcard : (N G C c).card = rest.length + 1 := by
    rw [← Finset.length_toList, hL]; simp
  have key : ∀ x : Fin n → Bool,
      (x w0 || rest.any (fun w => x w)) = decide (∃ w ∈ N G C c, x w = true) := by
    intro x
    have : (x w0 || rest.any (fun w => x w)) = (N G C c).toList.any (fun w => x w) := by
      rw [hL]; simp
    rw [this, Bool.eq_iff_iff]
    simp [List.any_eq_true, Finset.mem_toList]
  obtain ⟨gs1, fs1, o1, h1, ⟨fsn, hfs⟩, hlen1, hv1⟩ :=
    star_chain rest gs fs w0.val (fun x => x w0) h (val_in fs w0)
  have hlab := h1.2.2.2.1
  have hl1 := h1.2.1
  obtain ⟨h2, hv2⟩ := push (st_weak (Q := fun l => P l ∨ l = c) h1 (fun l hl => Or.inl hl))
    GateOp.and (Or.inl rfl) c.val o1
    (fun x => x c) _ (val_in fs1 c) hv1
    (fun _ => ⟨c, Or.inr rfl, fun x hx => by simp [GateOp.eval] at hx; exact hx.1⟩)
    (fun _ => ⟨c, w0, by
        simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at hw0; exact hw0.1, by
        simp [GateOp.eval, PEqualNP.EdgeOwnership.pairInput], by
        intro i hi hand
        obtain ⟨l, hl, hl2⟩ := hlab i hi hand
        obtain ⟨hlC, hlc⟩ := hP l hl
        cases hval : fs1.getD i (fun _ => false) (PEqualNP.EdgeOwnership.pairInput c w0) with
        | false => rfl
        | true =>
          exfalso
          have := hl2 _ hval
          simp only [PEqualNP.EdgeOwnership.pairInput, decide_eq_true_eq] at this
          rcases this with rfl | rfl
          · exact lt_irrefl _ hlc
          · simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at hw0
            exact hw0.2 ⟨hlC, hlc⟩⟩)
  refine ⟨_, _, n + fs1.length, h2,
    ⟨fsn ++ [fun x => GateOp.and.eval [x c, x w0 || rest.any fun w => x w]], by rw [hfs]; simp⟩,
    ?_, ?_⟩
  · simp only [List.length_append, List.length_singleton, hlen1, hcard]; omega
  refine val_congr hv2 (fun x => ?_)
  simp only [GateOp.eval, gad, ← key x]
  simp

theorem build {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Finset (Fin n))
    (S : Finset (Fin n)) : S ⊆ C →
    ∃ gs fs, St G (fun l => l ∈ S) gs fs ∧
      ((gs = [] ∧ ∀ c ∈ S, N G C c = ∅) ∨
       ∃ o, Val fs o (fun x => decide (∃ c ∈ S, gad G C c x = true)) ∧
         gs.length + 1 ≤ (∑ c ∈ S, (N G C c).card) + S.card) := by
  induction S using Finset.induction_on_max with
  | empty => intro _; exact ⟨[], [], st_nil G _, Or.inl ⟨rfl, by simp⟩⟩
  | insert c S hlt ih =>
    intro hsub
    have hcS : c ∉ S := fun hc => lt_irrefl _ (hlt c hc)
    obtain ⟨gs, fs, h, hcase⟩ := ih (fun x hx => hsub (Finset.mem_insert_of_mem hx))
    have hP : ∀ l, l ∈ S → l ∈ C ∧ l < c :=
      fun l hl => ⟨hsub (Finset.mem_insert_of_mem hl), hlt l hl⟩
    by_cases hN : N G C c = ∅
    · refine ⟨gs, fs, st_weak h (fun l hl => Finset.mem_insert_of_mem hl), ?_⟩
      rcases hcase with ⟨hg, hall⟩ | ⟨o, hv, hlen⟩
      · left
        refine ⟨hg, ?_⟩
        intro c' hc'
        rcases Finset.mem_insert.1 hc' with rfl | hc'
        · exact hN
        · exact hall c' hc'
      · right
        refine ⟨o, val_congr hv ?_, ?_⟩
        · intro x
          simp [Finset.mem_insert, gad_empty hN]
        · rw [Finset.sum_insert hcS, Finset.card_insert_of_notMem hcS]; omega
    · have hne : (N G C c).Nonempty := Finset.nonempty_iff_ne_empty.2 hN
      obtain ⟨gs1, fs1, o1, h1, ⟨fsn, hfs⟩, hlen1, hv1⟩ := gadget c hP hne gs fs h
      have h1' : St G (fun l => l ∈ insert c S) gs1 fs1 := by
        refine st_weak h1 ?_
        intro l hl
        rcases hl with hl | rfl
        · exact Finset.mem_insert_of_mem hl
        · exact Finset.mem_insert_self _ _
      rcases hcase with ⟨hg, hall⟩ | ⟨o, hv, hlen⟩
      · refine ⟨gs1, fs1, h1', Or.inr ⟨o1, val_congr hv1 ?_, ?_⟩⟩
        · intro x
          have : ¬ ∃ c' ∈ S, gad G C c' x = true := by
            rintro ⟨c', hc', hg'⟩
            rw [gad_empty (hall c' hc')] at hg'
            exact Bool.false_ne_true hg'
          rw [Bool.eq_iff_iff]
          simp only [decide_eq_true_eq, Finset.mem_insert]
          constructor
          · intro hx; exact ⟨c, Or.inl rfl, hx⟩
          · rintro ⟨c', hc' | hc', hx⟩
            · subst hc'; exact hx
            · exact absurd ⟨c', hc', hx⟩ this
        · subst hg
          rw [Finset.sum_insert hcS, Finset.card_insert_of_notMem hcS]
          simp at hlen1
          omega
      · obtain ⟨h2, hv2⟩ := push h1' GateOp.or (Or.inr rfl) o o1 _ _
          (by rw [hfs]; exact val_ext hv fsn) hv1 (fun e => by simp at e) (fun e => by simp at e)
        refine ⟨_, _, h2, Or.inr ⟨_, val_congr hv2 ?_, ?_⟩⟩
        · intro x
          rw [Bool.eq_iff_iff]
          simp only [GateOp.eval, List.any_cons, List.any_nil, Bool.or_false, id,
            Bool.or_eq_true, decide_eq_true_eq, Finset.mem_insert]
          constructor
          · rintro (⟨c', hc', hx⟩ | hx)
            · exact ⟨c', Or.inr hc', hx⟩
            · exact ⟨c, Or.inl rfl, hx⟩
          · rintro ⟨c', hc' | hc', hx⟩
            · subst hc'; exact Or.inr hx
            · exact Or.inl ⟨c', hc', hx⟩
        · rw [Finset.sum_insert hcS, Finset.card_insert_of_notMem hcS]
          simp only [List.length_append, List.length_singleton]
          omega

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

theorem any_gad {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {C : Finset (Fin n)}
    (hC : ∀ u v, G.Adj u v → u ∈ C ∨ v ∈ C) (x : Fin n → Bool) :
    decide (∃ c ∈ C, gad G C c x = true) = PEqualNP.MetaComplexity.NestedCover.graphFun G ∅ x := by
  rw [Bool.eq_iff_iff]
  simp only [PEqualNP.MetaComplexity.NestedCover.graphFun, gad, decide_eq_true_eq,
    Bool.and_eq_true, Bool.or_eq_true, Finset.notMem_empty, false_and, exists_false,
    false_or]
  constructor
  · rintro ⟨c, -, hc, w, hw, hxw⟩
    simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact ⟨c, w, hw.1, hc, hxw⟩
  · rintro ⟨u, v, h, hu, hv⟩
    obtain ⟨c, hc, w, hw, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := edge_N hC h
    · exact ⟨c, hc, hu, w, hw, hv⟩
    · exact ⟨c, hc, hv, w, hw, hu⟩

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

abbrev Signal (n : ℕ) := (Fin n → Bool) → Bool

def Budget {n : ℕ} (F : Signal n) (k : ℕ) : Prop :=
  (∀ x, F x = false) ∨ ∃ gs fs o, Sem gs fs ∧ StarMono gs ∧ Val fs o F ∧ gs.length + 1 ≤ k

abbrev graphValue {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Signal n :=
  NestedCover.graphFun G ∅

theorem graph_on {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Fin n → Bool) :
    graphValue G x = true ↔ ∃ u v, G.Adj u v ∧ x u = true ∧ x v = true := by
  simp [graphValue,NestedCover.graphFun]

theorem covered_budget {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T : Finset (Fin n))
    (hc : ∀ u v, G.Adj u v → u ∈ T ∨ v ∈ T) :
    Budget (graphValue G) (G.edgeFinset.card + T.card) := by
  obtain ⟨gs,fs,st,h⟩ := build G T T (subset_refl _)
  rcases h with ⟨_,he⟩ | ⟨o,hv,hl⟩
  · left
    intro x
    rw [show graphValue G x = _ from (any_gad hc x).symm]
    simp only [decide_eq_false_iff_not]
    rintro ⟨c,hc',hg⟩
    rw [gad_empty (he c hc')] at hg
    exact Bool.false_ne_true hg
  · right
    have bound := sumN_le G T
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset] at bound
    exact ⟨gs,fs,o,st.1,st.2.2.1,val_congr hv (any_gad hc),by omega⟩

theorem cover_upper {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : Finset (Fin n)) (hT : ∀ a b, G.Adj a b → a ∈ T ∨ b ∈ T) :
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ G.edgeFinset.card + T.card - 1 ∧
      (∀ a : Fin n, C.eval (List.ofFn fun i : Fin n => decide (i = a)) = false) ∧
      (∀ a b : Fin n, a ≠ b → C.eval (List.ofFn fun i : Fin n => decide (i = a ∨ i = b)) =
        decide (G.Adj a b)) := by
  obtain ⟨C,hm,hs,he⟩ : ∃ C : Circuit, Monotone2 C ∧ C.size ≤ G.edgeFinset.card + T.card - 1 ∧
      ∀ x, C.eval (List.ofFn x) = graphValue G x := by
    rcases covered_budget G T hT with hz | ⟨gs,fs,o,hsem,hm,hv,hl⟩
    · refine ⟨⟨[],n⟩,by simp [Monotone2],by simp [Circuit.size],fun x => ?_⟩
      rw [hz]
      show (List.ofFn x).getD n false = false
      exact List.getD_eq_default _ _ (by simp)
    · refine ⟨⟨gs,o⟩,hm,?_,fun x => ?_⟩
      · change gs.length ≤ _
        omega
      · show (wf gs (List.ofFn x)).getD o false = _
        rw [hsem,hv.2]
  refine ⟨C,hm,hs,?_,?_⟩
  · intro a
    rw [he]
    simp [graphValue,NestedCover.graphFun]
  · intro a b _
    rw [he,Bool.eq_iff_iff,graph_on]
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨u,v,h,hu,hv⟩
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact (G.irrefl h).elim
      · exact h
      · exact h.symm
      · exact (G.irrefl h).elim
    · intro h
      exact ⟨a,b,h,Or.inl rfl,Or.inr rfl⟩

theorem forest_lower (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : Forest G) (C : Circuit) (hm : Monotone2 C)
    (h1 : ∀ a : Fin n, C.eval (List.ofFn fun i : Fin n => decide (i = a)) = false)
    (hp : ∀ a b : Fin n, a ≠ b →
      C.eval (List.ofFn fun i : Fin n => decide (i = a ∨ i = b)) = decide (G.Adj a b)) :
    ∃ T : Finset (Fin n), (∀ a b, G.Adj a b → a ∈ T ∨ b ∈ T) ∧
      G.edgeFinset.card + T.card ≤ C.size + 1 := by
  classical
  let f := W C n C.output
  have test : PT G.Adj f := by
    refine ⟨wire_mono C hm _ _,?_,?_⟩
    · intro a
      simpa [f,W,pt,Circuit.eval,Fin.ext_iff] using h1 a
    · intro a b h
      simpa [f,W,pr,Circuit.eval,Fin.ext_iff] using (show C.eval (List.ofFn fun i : Fin n =>
          decide (i = a ∨ i = b)) = true ↔ G.Adj a b by rw [hp a b h,decide_eq_true_eq])
  obtain ⟨B,hV,hlen,hAll⟩ := prog C hm n C.gates.length le_rfl
  have src : Src B f := by
    change Src B (W C n C.output)
    by_cases h : C.output < n
    · exact Or.inl (Or.inr ⟨_,W_input _ _ _ h⟩)
    by_cases h' : n + C.gates.length ≤ C.output
    · exact Or.inl (Or.inl ⟨_,W_big _ _ _ h'⟩)
    have eq : n + (C.output - n) = C.output := by omega
    exact Or.inr (eq ▸ hAll (C.output - n) (by omega))
  obtain ⟨T,cover,bd⟩ := forest_program G hG (B := B) ⟨hV,src⟩ test
  exact ⟨T,cover,by change G.edgeFinset.card + T.card ≤ C.gates.length + 1; omega⟩

theorem forest_exact (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : Forest G) (c : ℕ) :
    (∃ C : Circuit, Monotone2 C ∧ C.size ≤ c ∧
      (∀ a : Fin n, C.eval (List.ofFn fun i : Fin n => decide (i = a)) = false) ∧
      (∀ a b : Fin n, a ≠ b → C.eval (List.ofFn fun i : Fin n => decide (i = a ∨ i = b)) =
        decide (G.Adj a b))) ↔
      ∃ T : Finset (Fin n), (∀ a b, G.Adj a b → a ∈ T ∨ b ∈ T) ∧
        G.edgeFinset.card + T.card ≤ c + 1 := by
  constructor
  · rintro ⟨C,hm,hsize,h1,hp⟩
    obtain ⟨T,hT,bound⟩ := forest_lower n G hG C hm h1 hp
    exact ⟨T,hT,by omega⟩
  · rintro ⟨T,hT,bound⟩
    obtain ⟨C,hm,hs,h1,hp⟩ := cover_upper G T hT
    exact ⟨C,hm,by omega,h1,hp⟩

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
      ∀ c : ℕ, (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧
          C.size ≤ c ∧
          (∀ a : Fin n, C.eval (List.ofFn fun i : Fin n => decide (i = a)) = false) ∧
          (∀ a b : Fin n, a ≠ b → C.eval (List.ofFn fun i : Fin n => decide (i = a ∨ i = b)) =
            decide (G.Adj a b))) ↔
        ∃ T : Finset (Fin n), (∀ a b, G.Adj a b → a ∈ T ∨ b ∈ T) ∧
          G.edgeFinset.card + T.card ≤ c + 1 :=
  fun n G _ hf c => forest_exact n G hf c

end PEqualNP.Outside.L_meta_156382

theorem PEqualNP.Outside.L_meta_156382 :
    ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
  (∀ a b, adj a b = adj b a) → (∀ a, adj a a = false) →
  (∀ S : Finset (Fin n), S.Nonempty → ∃ v ∈ S, ∀ a ∈ S, ∀ b ∈ S, adj v a = true → adj v b = true → a = b) →
  ∀ c : ℕ,
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ c ∧
      (∀ a : Fin n, C.eval (List.ofFn fun i : Fin n => decide (i = a)) = false) ∧
      (∀ a b : Fin n, a ≠ b → C.eval (List.ofFn fun i : Fin n => decide (i = a ∨ i = b)) = adj a b)) ↔
    ∃ T : Finset (Fin n), (∀ a b, adj a b = true → a ∈ T ∨ b ∈ T) ∧ (Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2 ∧ adj e.1 e.2 = true)).card + T.card ≤ c + 1 := by
  intro n adj hs hl hf c
  have key := @PEqualNP.Outside.L_meta_156382.core n (PEqualNP.Outside.L_meta_156382.rwGraph adj hs hl)
    (fun a b => inferInstanceAs (Decidable (adj a b = true))) hf c
  simp only [PEqualNP.Outside.L_meta_156382.rwDecide] at key
  refine key.trans (exists_congr fun T => and_congr Iff.rfl ?_)
  exact (congrArg (fun m : ℕ => m + T.card ≤ c + 1) (PEqualNP.Outside.L_meta_156382.rwCard adj hs hl
    (d := fun a b => inferInstanceAs (Decidable (adj a b = true))))).to_iff
