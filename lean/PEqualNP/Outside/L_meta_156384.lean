import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156384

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

abbrev Proj (x : ℕ) : Fn := fun y => y x

def Mono (f : Fn) : Prop :=
  ∀ y y' : ℕ → Bool, (∀ k, y k = true → y' k = true) → f y = true → f y' = true

theorem bop_mono : ∀ a p q p' q' : Bool, (p = true → p' = true) → (q = true → q' = true) →
    bop a p q = true → bop a p' q' = true := by decide

theorem triv_mono {f : Fn} (h : Triv f) : Mono f := by
  rcases h with ⟨c, rfl⟩ | ⟨k, rfl⟩
  · intro y y' _ h; exact h
  · intro y y' hy h; exact hy k h


theorem mono_ent {L : List Ent} (hv : Valid L) {e : Ent} (he : e ∈ L) : Mono e.1 :=
  chain Mono (fun a _ _ hu hw y z h => bop_mono a _ _ _ _ (hu y z h) (hw y z h))
    L hv (fun _ _ => Or.inr ⟨triv_mono, triv_mono⟩) e he

def pt (a i : ℕ) := decide (i = a)
def pr (a b i : ℕ) := decide (i = a ∨ i = b)

def PT {n : ℕ} (E : Fin n → Fin n → Prop) (f : Fn) : Prop :=
  Mono f ∧ (∀ a : Fin n, f (pt a) = false) ∧
    ∀ a b : Fin n, a ≠ b → (f (pr a b) = true ↔ E a b)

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


def oc (L : List Ent) := (L.filter fun e => !e.2.2.2).length

def ac (L : List Ent) := (L.filter fun e => e.2.2.2).length

def mask (x : ℕ) (y : ℕ → Bool) (i : ℕ) := if i = x then false else y i

def trim (x : ℕ) (f : Fn) : Fn := fun y => f (mask x y)

abbrev zeroFn : Fn := fun _ => false

theorem trim_triv (x : ℕ) {f : Fn} (h : Triv f) :
    Triv (trim x f) ∧ (trim x f = zeroFn ∨ trim x f = f) := by
  rcases h with ⟨b,rfl⟩ | ⟨i,rfl⟩
  · exact ⟨Or.inl ⟨b,rfl⟩,Or.inr rfl⟩
  · by_cases hi : i = x
    · have eq : trim x (Proj i) = zeroFn := by funext y; simp [trim,mask,Proj,hi]
      exact ⟨Or.inl ⟨false,eq⟩,Or.inl eq⟩
    · have eq : trim x (Proj i) = Proj i := by funext y; simp [trim,mask,Proj,hi]
      exact ⟨Or.inr ⟨i,eq⟩,Or.inr eq⟩

theorem trim_program (x : ℕ) (L : List Ent) (hL : Valid L) :
    ∃ M, Valid M ∧ ac M ≤ ac L ∧ oc M ≤ oc L ∧
      ∀ f, Src L f → Src M (trim x f) ∧
        (oc M = oc L → trim x f = zeroFn ∨ trim x f = f) := by
  induction L with
  | nil =>
    refine ⟨[],trivial,le_rfl,le_rfl,?_⟩
    intro f h
    have ht : Triv f := h.elim id (by simp)
    exact ⟨Or.inl (trim_triv x ht).1,fun _ => (trim_triv x ht).2⟩
  | cons e L ih =>
    obtain ⟨M,hM,ha,ho,hsrc⟩ := ih hL.1
    obtain ⟨su,iu⟩ := hsrc _ hL.2.2.1
    obtain ⟨sv,iv⟩ := hsrc _ hL.2.2.2
    have eq : trim x e.1 = fun y => bop e.2.2.2 (trim x e.2.1 y) (trim x e.2.2.1 y) := by
      rw [hL.2.1]; rfl
    by_cases kill : e.2.2.2 = false ∧ (trim x e.2.1 = zeroFn ∨ trim x e.2.2.1 = zeroFn)
    · have se : Src M (trim x e.1) := by
        rw [eq,kill.1]
        rcases kill.2 with h | h
        · simpa [h,bop,zeroFn] using sv
        · simpa [h,bop,zeroFn] using su
      have old := kill.1
      have drop : oc M < oc (e :: L) := by simpa [oc,List.filter_cons,old] using Nat.lt_succ_of_le ho
      refine ⟨M,hM,by simpa [ac,List.filter_cons,old] using ha,drop.le,?_⟩
      intro f hf
      refine ⟨?_,fun h => (drop.ne h).elim⟩
      rcases hf with ht | ⟨d,hd,rfl⟩
      · exact Or.inl (trim_triv x ht).1
      · rcases List.mem_cons.mp hd with rfl | hd
        · exact se
        · exact (hsrc _ (Or.inr ⟨d,hd,rfl⟩)).1
    · let d : Ent := (trim x e.1,trim x e.2.1,trim x e.2.2.1,e.2.2.2)
      have oEq : oc (d :: M) = oc (e :: L) → oc M = oc L := by
        cases h : e.2.2.2 <;> simp [d,oc,h]
      have keep (heq : oc M = oc L) : trim x e.1 = zeroFn ∨ trim x e.1 = e.1 := by
        rcases iu heq with hu | hu
        · have op : e.2.2.2 = true := by cases h : e.2.2.2 <;> simp_all
          left; rw [eq,op,hu]; rfl
        · rcases iv heq with hv | hv
          · have op : e.2.2.2 = true := by cases h : e.2.2.2 <;> simp_all
            left; rw [eq,op,hv]; funext y; simp [bop,zeroFn]
          · exact Or.inr (by rw [eq,hu,hv,← hL.2.1])
      refine ⟨d :: M,⟨hM,eq,su,sv⟩,?_,?_,?_⟩
      · cases h : e.2.2.2 <;> simpa [ac,d,List.filter_cons,h] using ha
      · cases h : e.2.2.2 <;> simpa [oc,d,List.filter_cons,h] using ho
      · intro f hf
        rcases hf with ht | ⟨w,hw,rfl⟩
        · exact ⟨Or.inl (trim_triv x ht).1,fun _ => (trim_triv x ht).2⟩
        rcases List.mem_cons.mp hw with rfl | hw
        · exact ⟨Or.inr ⟨d,List.mem_cons_self,rfl⟩,fun h => keep (oEq h)⟩
        obtain ⟨sw,iw⟩ := hsrc _ (Or.inr ⟨w,hw,rfl⟩)
        refine ⟨?_,fun h => iw (oEq h)⟩
        rcases sw with ht | ⟨t,ht,eqt⟩
        · exact Or.inl ht
        · exact Or.inr ⟨t,List.mem_cons_of_mem _ ht,eqt⟩

theorem mask_pair {n} (v a b : Fin n) (ha : a ≠ v) (hb : b ≠ v) :
    mask v (pr a b) = pr a b := by
  funext i
  by_cases h : i = v.val
  · subst i
    simp [mask,pr,show v.val ≠ a.val from fun h => ha (Fin.ext h.symm),
      show v.val ≠ b.val from fun h => hb (Fin.ext h.symm)]
  · simp [mask,h]

theorem mask_endpoint {n} (v b : Fin n) (h : v ≠ b) : mask v (pr v b) = pt b := by
  funext i
  by_cases hi : i = v.val
  · subst i
    simp [mask,pt,show v.val ≠ b.val from fun h' => h (Fin.ext h')]
  · simp [mask,pt,pr,hi]

theorem trim_test {n} {G : SimpleGraph (Fin n)} {f : Fn} (hf : PT G.Adj f) (v : Fin n) :
    PT (cutVertex G v).Adj (trim v f) := by
  have sub (y : ℕ → Bool) (i : ℕ) (h : mask v y i = true) : y i = true := by
    by_cases hi : i = v.val <;> simp_all [mask]
  have mono : Mono (trim v f) := by
    intro y z hy
    apply hf.1
    intro i hi
    by_cases h : i = v.val <;> simp_all [mask]
  refine ⟨mono,?_,?_⟩
  · intro a
    cases h : trim v f (pt a)
    · rfl
    · have on := hf.1 _ _ (sub (pt a)) h
      rw [hf.2.1] at on
      contradiction
  · intro a b hab
    change f (mask v (pr a b)) = true ↔ G.Adj a b ∧ a ≠ v ∧ b ≠ v
    by_cases ha : a = v
    · subst a
      simp [mask_endpoint v b hab,hf.2.1]
    by_cases hb : b = v
    · subst b
      have comm : pr (a : ℕ) v = pr v a := by funext i; simp [pr,or_comm]
      simp [comm,mask_endpoint v a hab.symm,hf.2.1]
    rw [mask_pair v a b ha hb]
    simp [hf.2.2 a b hab,ha,hb]

abbrev Forest {n : ℕ} (G : SimpleGraph (Fin n)) :=
  ∀ S : Finset (Fin n), S.Nonempty →
    ∃ v ∈ S, ∀ a ∈ S, ∀ b ∈ S, G.Adj v a → G.Adj v b → a = b

theorem edge_exists {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (h : 0 < G.edgeFinset.card) : ∃ a b, G.Adj a b := by
  obtain ⟨e,he⟩ := Finset.card_pos.1 h
  induction e using Sym2.inductionOn with
  | _ a b => exact ⟨a,b,G.mem_edgeSet.1 (SimpleGraph.mem_edgeFinset.1 he)⟩

theorem program_or_count {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : Forest G) (L : List Ent) (hL : Valid L) (f : Fn) (hs : Src L f) (hf : PT G.Adj f) :
    G.edgeFinset.card ≤ oc L + 1 := by
  classical
  by_cases small : G.edgeFinset.card ≤ 1
  · omega
  obtain ⟨a,b,hab⟩ := edge_exists (G := G) (by omega)
  obtain ⟨v,hv,leaf⟩ := hG (activeVerts G) ⟨a,mem_active.2 ⟨b,hab⟩⟩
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
  obtain ⟨s,t,hst⟩ := edge_exists (G := H) (by omega)
  obtain ⟨M,hm,_,ho,tr⟩ := trim_program v L hL
  obtain ⟨src,eq⟩ := tr f hs
  have test : PT H.Adj (trim v f) := trim_test hf v
  have strict : oc M < oc L := by
    by_contra! h
    rcases eq (le_antisymm ho h) with hz | hi
    · have on := (test.2.2 s t hst.ne).2 hst
      rw [hz] at on
      contradiction
    · have same := congrFun hi (pr v p)
      change f (mask v (pr v p)) = f (pr v p) at same
      rw [mask_endpoint v p hp.ne,hf.2.1,(hf.2.2 v p hp.ne).2 hp] at same
      contradiction
  have fr : Forest H := by
    intro S hS
    obtain ⟨u,hu,h⟩ := hG S hS
    exact ⟨u,hu,fun a ha b hb h₁ h₂ => h a ha b hb h₁.1 h₂.1⟩
  have rest := program_or_count H fr M hm _ src test
  omega
termination_by (activeVerts G).card
decreasing_by
  classical
  exact cut_decreases G p v hp.symm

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
    ∃ (u v : Fn), W C d (d + p) = (fun y => bop (decide (g.op = GateOp.and)) (u y) (v y)) ∧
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
    · exact ⟨fun _ => true, fun _ => true, by funext y; rw [gv y, hi, ho]; simp [GateOp.eval,bop],
        Or.inl (Or.inl ⟨true, rfl⟩), Or.inl (Or.inl ⟨true, rfl⟩)⟩
    · exact ⟨fun _ => false, fun _ => false, by funext y; rw [gv y, hi, ho]; simp [GateOp.eval,bop],
        Or.inl (Or.inl ⟨false, rfl⟩), Or.inl (Or.inl ⟨false, rfl⟩)⟩
  · refine ⟨_, _, ?_, src a, src a⟩
    funext y
    rw [gv y, hi]
    rcases hop' with ho | ho <;> rw [ho] <;> simp [GateOp.eval, bop]
  · rcases hop' with ho | ho
    · refine ⟨_, _, ?_, src a, src b⟩
      funext y
      rw [gv y, hi, ho]; simp [GateOp.eval, bop]
    · refine ⟨_, _, ?_, src a, src b⟩
      funext y
      rw [gv y, hi, ho]; simp [GateOp.eval, bop]
  · rw [hi] at hlen; simp at hlen

theorem prog (C : Circuit) (hm : Monotone2 C) (d : ℕ) : ∀ m : ℕ, m ≤ C.gates.length →
    ∃ L : List Ent, Valid L ∧ oc L = ((C.gates.take m).filter fun g => decide (g.op = GateOp.or)).length ∧ ∀ q < m, ∃ e ∈ L, e.1 = W C d (d + q) := by
  intro m
  induction m with
  | zero => intro _; exact ⟨[], trivial, rfl, by intro q hq; omega⟩
  | succ m ih =>
    intro hle
    obtain ⟨L, hV, hlen, hall⟩ := ih (by omega)
    have hlt : m < C.gates.length := by omega
    obtain ⟨u, v, hf, hu, hv⟩ := gate_ent C hm d m (C.gates[m]) (List.getElem?_eq_getElem hlt)
    have hsrc : ∀ w : Fn, (Triv w ∨ ∃ q < m, w = W C d (d + q)) → Src L w := by
      intro w hw
      rcases hw with ht | ⟨q, hq, rfl⟩
      · exact Or.inl ht
      · exact Or.inr (hall q hq)
    let g := C.gates[m]
    have op := (hm g (List.getElem_mem hlt)).1
    obtain ⟨pre,post,hgs,plen⟩ := split_at C.gates m g (List.getElem?_eq_getElem hlt)
    have grow : C.gates.take (m + 1) = C.gates.take m ++ [g] := by
      rw [hgs,← plen,List.take_append_of_le_length (by omega : pre.length ≤ pre.length)]
      simp [List.take_append]
    refine ⟨(W C d (d + m), u, v, decide (g.op = GateOp.and)) :: L, ⟨hV, hf, hsrc u hu, hsrc v hv⟩, ?_, ?_⟩
    · rw [grow,List.filter_append,List.length_append,← hlen]
      have hop : g.op = GateOp.and ∨ g.op = GateOp.or := by simpa using op
      rcases hop with h | h <;> simp [oc,h]
    · intro q hq
      by_cases hqm : q = m
      · subst hqm; exact ⟨_, List.mem_cons_self, rfl⟩
      · obtain ⟨e, he, hee⟩ := hall q (by omega)
        exact ⟨e, List.mem_cons_of_mem _ he, hee⟩

theorem or_count (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : ∀ S : Finset (Fin n), S.Nonempty →
      ∃ v ∈ S, ∀ a ∈ S, ∀ b ∈ S, G.Adj v a → G.Adj v b → a = b)
    (C : Circuit) (hm : Monotone2 C)
    (h1 : ∀ a : Fin n, C.eval (List.ofFn fun i : Fin n => decide (i = a)) = false)
    (hp : ∀ a b : Fin n, a ≠ b → C.eval (List.ofFn fun i : Fin n => decide (i = a ∨ i = b)) =
      decide (G.Adj a b)) :
    G.edgeFinset.card ≤ (C.gates.filter fun g => decide (g.op = GateOp.or)).length + 1 := by
  let f := W C n C.output
  obtain ⟨B,hV,hcount,hAll⟩ := prog C hm n C.gates.length le_rfl
  have src : Src B f := by
    change Src B (W C n C.output)
    by_cases h : C.output < n
    · exact Or.inl (Or.inr ⟨_,W_input _ _ _ h⟩)
    by_cases h' : n + C.gates.length ≤ C.output
    · exact Or.inl (Or.inl ⟨_,W_big _ _ _ h'⟩)
    have eq : n + (C.output - n) = C.output := by omega
    exact Or.inr (eq ▸ hAll (C.output - n) (by omega))
  have mono : Mono f := src.elim triv_mono (fun ⟨e,he,eq⟩ => eq ▸ mono_ent hV he)
  have test : PT G.Adj f := by
    refine ⟨mono,?_,?_⟩
    · intro a
      simpa [f,W,pt,Circuit.eval,Fin.ext_iff] using h1 a
    · intro a b h
      have e : C.eval (List.ofFn fun i : Fin n => decide (i = a ∨ i = b)) = true ↔ G.Adj a b := by
        rw [hp a b h,decide_eq_true_eq]
      change W C n C.output (pr a b) = true ↔ _
      simpa [W,pr,Circuit.eval,Fin.ext_iff] using e
  have lower := program_or_count G hG B hV f src test
  simpa [hcount] using lower

theorem or_gates (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : ∀ S : Finset (Fin n), S.Nonempty →
      ∃ v ∈ S, ∀ a ∈ S, ∀ b ∈ S, G.Adj v a → G.Adj v b → a = b)
    (C : Circuit) (hm : Monotone2 C)
    (h1 : ∀ a : Fin n, C.eval (List.ofFn fun i : Fin n => decide (i = a)) = false)
    (hp : ∀ a b : Fin n, a ≠ b → C.eval (List.ofFn fun i : Fin n => decide (i = a ∨ i = b)) =
      decide (G.Adj a b)) :
    G.edgeFinset.card ≤ (C.gates.filter fun g : Gate =>
      match g.op with | GateOp.or => true | _ => false).length + 1 := by
  have h := or_count n G hG C hm h1 hp
  have e : (C.gates.filter fun g : Gate => match g.op with | GateOp.or => true | _ => false) =
      C.gates.filter fun g => decide (g.op = GateOp.or) := by
    apply List.filter_congr
    intro g _
    cases hop : g.op <;> simp
  rw [e]
  exact h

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

theorem rwOrFilter (p : ∀ P : Prop, Decidable P) (l : List PEqualNP.CircuitLowerBounds.Gate) :
    l.filter (fun g => @decide (g.op = PEqualNP.CircuitLowerBounds.GateOp.or) (p _)) =
      l.filter (fun g : PEqualNP.CircuitLowerBounds.Gate =>
        match g.op with | PEqualNP.CircuitLowerBounds.GateOp.or => true | _ => false) := by
  refine List.filter_congr (fun g _ => ?_)
  cases g.op <;> simp

theorem core :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (∀ S : Finset (Fin n), S.Nonempty →
        ∃ v ∈ S, ∀ a ∈ S, ∀ b ∈ S, G.Adj v a → G.Adj v b → a = b) →
      ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C →
        (∀ a : Fin n, C.eval (List.ofFn fun i : Fin n => decide (i = a)) = false) →
        (∀ a b : Fin n, a ≠ b → C.eval (List.ofFn fun i : Fin n => decide (i = a ∨ i = b)) =
          decide (G.Adj a b)) →
        G.edgeFinset.card ≤ (C.gates.filter fun g : PEqualNP.CircuitLowerBounds.Gate =>
          match g.op with | PEqualNP.CircuitLowerBounds.GateOp.or => true | _ => false).length + 1 :=
  fun n G _ hG C hm h1 hp => or_gates n G hG C hm h1 hp

end PEqualNP.Outside.L_meta_156384

theorem PEqualNP.Outside.L_meta_156384 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
  (∀ a b, adj a b = adj b a) → (∀ a, adj a a = false) →
  (∀ S : Finset (Fin n), S.Nonempty → ∃ v ∈ S, ∀ a ∈ S, ∀ b ∈ S, adj v a = true → adj v b = true → a = b) →
  ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C →
    (∀ a : Fin n, C.eval (List.ofFn fun i : Fin n => decide (i = a)) = false) →
    (∀ a b : Fin n, a ≠ b → C.eval (List.ofFn fun i : Fin n => decide (i = a ∨ i = b)) = adj a b) →
    (Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2 ∧ adj e.1 e.2 = true)).card ≤ (C.gates.filter (fun g => decide (g.op = PEqualNP.CircuitLowerBounds.GateOp.or))).length + 1 := by
  intro n adj hs hl hf C hm h1 hp
  have key := @PEqualNP.Outside.L_meta_156384.core n (PEqualNP.Outside.L_meta_156384.rwGraph adj hs hl)
    (fun a b => inferInstanceAs (Decidable (adj a b = true))) hf C hm (fun a => by convert h1 a)
    (fun a b hab => by rw [PEqualNP.Outside.L_meta_156384.rwDecide]; convert hp a b hab)
  rw [PEqualNP.Outside.L_meta_156384.rwOrFilter (fun P => Classical.propDecidable P)]
  exact le_of_eq_of_le
    (PEqualNP.Outside.L_meta_156384.rwCard adj hs hl (d := fun a b => inferInstanceAs (Decidable (adj a b = true)))
      (q := fun e => Classical.propDecidable _)).symm key
