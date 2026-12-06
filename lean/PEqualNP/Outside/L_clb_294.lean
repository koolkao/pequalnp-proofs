import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_294
open scoped BigOperators

private def cyc (a b : Fin 5) := (a+1=b ∨ b+1=a)
private theorem pent : ∀ a b : Fin 5, a ≠ b → cyc a b ∨ cyc (2*a) (2*b) := by unfold cyc; decide
private theorem triangle : ∀ a b c : Fin 5, cyc a b → cyc b c → ¬cyc a c := by unfold cyc; decide

private def dot {D : Type} [Fintype D] (x y : D → ℝ) := ∑ z, x z * y z

private theorem squareBound {D I : Type} [Fintype D] [Fintype I] (c : D)
    (x : I → D → ℝ) (B : ℝ) (h : ∀ i, x i c = 1)
    (ho : ∀ i j, i ≠ j → dot (x i) (x j) = 0)
    (hb : ∀ i, dot (x i) (x i) ≤ B) (hi : 0 < Fintype.card I) :
    (Fintype.card I : ℝ) ≤ B := by
  classical
  let s (z : D) := ∑ i, x i z
  have hc : s c = Fintype.card I := by simp [s,h]
  have tot : dot s s = ∑ i, dot (x i) (x i) := by
    unfold dot
    calc
      _ = ∑ z, ∑ i, ∑ j, x i z * x j z := by
        apply Finset.sum_congr rfl
        intro z _
        unfold s
        rw [Finset.sum_mul]
        simp only [Finset.mul_sum]
      _ = ∑ i, ∑ j, ∑ z, x i z * x j z := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_eq_single i (fun j _ hj => ho i j hj.symm) (by simp)
  have lo := Finset.single_le_sum (s := Finset.univ) (f := fun z => s z * s z)
    (fun z _ => mul_self_nonneg (s z)) (Finset.mem_univ c)
  change s c * s c ≤ dot s s at lo
  rw [hc,tot] at lo
  have up := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)
  simp at up
  have hpos : (0 : ℝ) < Fintype.card I := by exact_mod_cast hi
  nlinarith

private def tensor {D : Type} (x y : D → ℝ) (z : D × D) := x z.1 * y z.2
private theorem tensorDot {D : Type} [Fintype D] (x y X Y : D → ℝ) :
    dot (tensor x y) (tensor X Y) = dot x X * dot y Y := by
  simp only [dot, Fintype.sum_prod_type, tensor]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private abbrev Block (r : ℕ) := Fin r × Fin 5
private def adj {r : ℕ} (a b : Block r) := a.1 ≠ b.1 ∨ cyc a.2 b.2
private theorem noLow {r d k : ℕ} (hr : 0 < r) (hk : k*k ≤ r*r*5) (t : ℝ)
    (c : Fin d) (x : Block r → Fin d → ℝ) (hc : ∀ i, x i c = 1)
    (ho : ∀ i j, adj i j → dot (x i) (x j) = 0)
    (hb : ∀ i, dot (x i) (x i) ≤ t) : (k : ℝ) ≤ t := by
  let y (i : Fin r × Fin r × Fin 5) :=
    tensor (x (i.1,i.2.2)) (x (i.2.1,2*i.2.2))
  have ht : 0 ≤ t := le_trans (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (hb (⟨0,hr⟩,0))
  have h := squareBound (c,c) y (t*t) (fun i => by simp [y,tensor,hc])
    (fun ⟨a,b,p⟩ ⟨a',b',p'⟩ hn => by
      simp only [y,tensorDot]
      by_cases ha : a = a'
      · by_cases hB : b = b'
        · subst a'
          subst b'
          have hp : p ≠ p' := by rintro rfl; exact hn rfl
          rcases pent p p' hp with h | h
          · rw [ho _ _ (Or.inr h),zero_mul]
          · rw [ho (b,2*p) (b,2*p') (Or.inr h),mul_zero]
        · rw [ho (b,2*p) (b',2*p') (Or.inl hB),mul_zero]
      · rw [ho _ _ (Or.inl ha),zero_mul])
    (fun i => by
      rw [show dot (y i) (y i) = _ from tensorDot _ _ _ _]
      exact mul_le_mul (hb _) (hb _) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) ht)
    (by simp; omega)
  simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat] at h
  have h' : (k:ℝ)*k ≤ (r:ℝ)*r*5 := by exact_mod_cast hk
  nlinarith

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

private theorem adjSym {r : ℕ} (a b : Block r) : adj a b → adj b a := by
  rintro (h | h)
  · exact Or.inl (Ne.symm h)
  · exact Or.inr (Or.symm h)

private theorem blockSmall {r k : ℕ} (hk : 2*r < k) : ¬Clq k (edges (@adj r)) := by
  rintro ⟨s,hs,hp⟩
  have bound := s.card_le_mul_card_image_of_maps_to (f := Prod.fst) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _) 2 (by
      intro u _
      apply le_of_not_gt
      intro h
      obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := Finset.two_lt_card.mp h
      obtain ⟨ha,e1⟩ := Finset.mem_filter.mp ha
      obtain ⟨hb,e2⟩ := Finset.mem_filter.mp hb
      obtain ⟨hc,e3⟩ := Finset.mem_filter.mp hc
      have get (i j : Block r) (hi : i ∈ s) (hj : j ∈ s) (hn : i ≠ j) (eqn : i.1 = j.1) :=
        ((pairEdges adjSym hn).mp (hp i hi j hj hn)).resolve_left (not_not_intro eqn)
      exact triangle _ _ _ (get _ _ ha hb hab (e1.trans e2.symm))
        (get _ _ hb hc hbc (e2.trans e3.symm)) (get _ _ ha hc hac (e1.trans e3.symm)))
  simp [hs] at bound
  omega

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
open PEqualNP.CircuitLowerBounds

private def ev (op : GateOp) (l : List Bool) := op.eval l
private def dep (_ : GateOp) (l : List ℕ) := l.foldr max 0 + 1
private def step {T : Type} (d : T) (f : GateOp → List T → T) (l : List T) (g : Gate) :=
  l ++ [f g.op (g.inputs.map fun i => l.getD i d)]
private def rem (r : ℕ → ℕ) (g : Gate) : Gate := ⟨g.op,g.inputs.map r⟩
private def negs (n : ℕ) : List Gate := (List.range n).map fun i => ⟨.not,[i]⟩
private def pre (n : ℕ) : List Gate := negs n ++ [⟨.and,[]⟩]
private theorem startFold {T : Type} (d : T) (f : GateOp → List T → T) (x : List T)
    (n : ℕ) (hn : n ≤ x.length) :
    (negs n).foldl (step d f) x = x ++ (List.range n).map (fun i => f .not [x.getD i d]) := by
  induction n with
  | zero => simp [negs]
  | succ n ih =>
    simp only [negs,List.range_succ,List.map_append,List.map_cons,List.map_nil,List.foldl_append,
      List.foldl_cons,List.foldl_nil]
    change step d f ((negs n).foldl (step d f) x) _ = _
    rw [ih (by omega)]
    simp [step,List.getElem?_append_left (show n < x.length by omega)]

private theorem startEval (x : List Bool) : (pre x.length).foldl (step false ev) x =
    x ++ x.map (!·) ++ [true] := by
  rw [pre,List.foldl_append,startFold _ _ _ _ le_rfl]
  simp only [List.foldl_cons,List.foldl_nil,step,List.map_nil]
  congr 2
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hh : i < x.length := by simpa using hj
    simp [ev,GateOp.eval,List.getElem?_eq_getElem hh]
private theorem startDep (n : ℕ) : (pre n).foldl (step 0 dep) (List.replicate n 0) =
    List.replicate n 0 ++ List.replicate n 1 ++ [1] := by
  rw [pre,List.foldl_append,startFold _ _ _ _ (by simp)]
  simp [step,dep,List.getD_eq_getElem?_getD]

private theorem snocRead {T : Type} (l : List T) (x d : T) (i : ℕ) :
    (l ++ [x]).getD i d = if i = l.length then x else l.getD i d := by
  split_ifs with h
  · subst i
    simp
  · by_cases hl : i < l.length
    · exact List.getD_append _ _ _ _ hl
    · rw [List.getD_eq_default _ _ (by simp; omega),List.getD_eq_default _ _ (by omega)]

private theorem simulate {T : Type} (d : T) (f : GateOp → List T → T) (R : T → T → Prop)
    (hf : ∀ op (l : List ℕ) (a b : ℕ → T), (∀ i, R (a i) (b i)) →
      R (f op (l.map a)) (f op (l.map b)))
    (r : ℕ → ℕ) (gs : List Gate) (a b : List T)
    (hr : ∀ j < gs.length, ∀ i, r i = a.length + j ↔ i = b.length + j)
    (h : ∀ i, R (a.getD (r i) d) (b.getD i d)) (i : ℕ) :
    R (((gs.map (rem r)).foldl (step d f) a).getD (r i) d)
      ((gs.foldl (step d f) b).getD i d) := by
  induction gs generalizing a b with
  | nil => exact h i
  | cons g gs ih =>
    apply ih
    · intro j hj i
      simpa [step,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hr (j+1) (by simp; omega) i
    · intro i
      simp only [step,rem,List.map_map,snocRead]
      have hh := hr 0 (by simp) i
      simp only [Nat.add_zero] at hh
      by_cases eqn : i = b.length
      · rw [ite_eq_left (hh.mpr eqn),ite_eq_left eqn]
        exact
          hf g.op g.inputs (fun j => a.getD (r j) d) (fun j => b.getD j d) h
      · rw [ite_eq_right (mt hh.mp eqn),ite_eq_right eqn]
        exact h i

private theorem maxBd (l : List ℕ) (a b : ℕ → ℕ) (h : ∀ i, a i ≤ b i+1) :
    (l.map a).foldr max 0 ≤ (l.map b).foldr max 0 + 1 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons,List.foldr_cons]
    have := h i
    omega

private abbrev Lit {A B : Type} (p : Finset A → B → Prop) :=
  ∀ e, (∀ X, p X e) ∨ (∀ X, ¬p X e) ∨ (∃ a, ∀ X, p X e ↔ a ∈ X) ∨
    (∃ a, ∀ X, p X e ↔ a ∉ X)

private theorem transfer {A B : Type} [DecidableEq A] {n : ℕ} (name : A ≃ Fin n)
    (l : List B) (p : Finset A → B → Prop) [∀ X, DecidablePred (p X)] (hl : Lit p)
    (C : Circuit) : ∃ P : Circuit,
    P.size = C.size+n+1 ∧ P.depth n ≤ C.depth l.length + 1 ∧
    P.gates.map (fun g => (g.op,g.inputs.length)) =
      List.replicate n (GateOp.not,1) ++ [(GateOp.and,0)] ++ C.gates.map (fun g => (g.op,g.inputs.length)) ∧
    ∀ X, P.eval (List.ofFn fun i => decide (name.symm i ∈ X)) = C.eval (l.map fun e => decide (p X e)) := by
  classical
  let inp (X : Finset A) := List.ofFn fun i => decide (name.symm i ∈ X)
  let s := 2*n+1
  let cap := s+C.gates.length
  let base (X : Finset A) := inp X ++ (inp X).map (!·) ++ [true]
  have bl X : (base X).length = s := by simp [base,inp,s]; omega
  have read (a : A) (X : Finset A) : (inp X).getD (name a).val false = decide (a ∈ X) := by
    simp [inp,List.getD_eq_getElem?_getD]
  have wiring (e : B) : ∃ z, (z < s ∨ z = cap) ∧ ∀ X, (base X).getD z false = decide (p X e) := by
    rcases hl e with on | off | ⟨a,ha⟩ | ⟨a,ha⟩
    · refine ⟨2*n,Or.inl (by dsimp [s]; omega),fun X => ?_⟩
      simp [base,inp,on,show 2*n=n+n by omega]
    · refine ⟨cap,Or.inr rfl,fun X => ?_⟩
      rw [List.getD_eq_default _ _ (by rw [bl]; dsimp [cap]; omega)]
      simp [off]
    · refine ⟨(name a).val,Or.inl (by dsimp [s]; omega),fun X => ?_⟩
      unfold base
      rw [List.getD_append _ _ _ _ (by simp [inp]; omega),List.getD_append _ _ _ _ (by simp [inp])]
      rw [read]
      simp [ha]
    · refine ⟨n+(name a).val,Or.inl (by dsimp [s]; omega),fun X => ?_⟩
      unfold base
      rw [List.getD_append _ _ _ _ (by simp [inp]),List.getD_append_right _ _ _ _ (by simp [inp])]
      simp [inp,List.getD_eq_getElem?_getD,ha]
  choose w hw hval using wiring
  let r (i : ℕ) := if hi : i < l.length then w l[i] else s + (i-l.length)
  have matchLen (j : ℕ) (hj : j < C.gates.length) (i : ℕ) :
      r i = s+j ↔ i = l.length+j := by
    dsimp [r]
    split <;> rename_i hi
    · rcases hw l[i] with h | h <;> dsimp [cap] at * <;> omega
    · omega
  let P : Circuit := ⟨pre n ++ C.gates.map (rem r),r C.output⟩
  refine ⟨P,by simp [P,pre,negs,Circuit.size]; omega,?_,?_,?_⟩
  · let a := List.replicate n 0 ++ List.replicate n 1 ++ [1]
    have al : a.length = s := by simp [a,s]; omega
    change (((pre n ++ _).foldl (step 0 dep) (List.replicate n 0)).getD (r C.output) 0) ≤ _
    rw [List.foldl_append,startDep]
    apply simulate (R := fun x y => x ≤ y+1)
    · intro op ls a b h
      exact Nat.succ_le_succ (maxBd ls a b h)
    · change ∀ j < _, ∀ i, r i = a.length + j ↔ _
      simpa only [al,List.length_replicate] using matchLen
    · intro i
      have small : ∀ z ∈ a, z ≤ 1 := by simp [a]; omega
      have : a.getD (r i) 0 ≤ 1 := by
        by_cases hh : r i < a.length
        · rw [List.getD_eq_getElem _ _ hh]
          exact small _ (List.getElem_mem ..)
        · rw [List.getD_eq_default _ _ (by omega)]; decide
      exact this.trans (by omega)
  · simp [P,pre,negs,rem,List.map_map,Function.comp_def,List.append_assoc]
  · intro X
    change (((pre n ++ _).foldl (step false ev) (inp X)).getD (r C.output) false) = _
    rw [List.foldl_append,show n = (inp X).length by simp [inp],startEval]
    apply simulate (R := Eq)
    · intro op ls a b h
      rw [funext h]
    · change ∀ j < _, ∀ i, r i = (base X).length + j ↔ _
      simpa only [bl,List.length_map] using matchLen
    · intro i
      change (base X).getD (r i) false = _
      by_cases hi : i < l.length
      · simpa [r,hi,List.getD_eq_getElem _ _ (show i < (l.map fun e => decide (p X e)).length by simpa)] using hval l[i] X
      · rw [List.getD_eq_default _ _ (by rw [bl]; simp [r,hi]),List.getD_eq_default _ _ (by simp; omega)]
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
end PEqualNP.Outside.L_clb_294

open PEqualNP.Outside.L_clb_294 in
theorem PEqualNP.Outside.L_clb_294 : ∀ u : ℕ,
let k := 2^(u+8)
let v := 4*k^2
let n := (2*k).choose 2
∃ (W V : Type) (fw : Fintype W) (fv : Fintype V) (eqw : DecidableEq W) (eqv : DecidableEq V),
letI : Fintype W := fw
letI : Fintype V := fv
letI : DecidableEq W := eqw
letI : DecidableEq V := eqv
let A := (Finset.univ : Finset W).powersetCard 2
let U := (Finset.univ : Finset V).powersetCard 2
let cliqueW := fun g : Finset (Finset W) =>
  ∃ S ∈ (Finset.univ : Finset W).powersetCard k, S.powersetCard 2 ⊆ g
let cliqueV := fun g : Finset (Finset V) =>
  ∃ S ∈ (Finset.univ : Finset V).powersetCard k, S.powersetCard 2 ⊆ g
let low := fun g : Finset (Finset V) =>
  ∃ t : ℝ, t < (k : ℝ) ∧ ∃ d : ℕ, ∃ c : Fin d, ∃ x : V → Fin d → ℝ,
    (∀ i, x i c = 1) ∧
    (∀ i j, i ≠ j → ({i,j} : Finset V) ∈ g →
      (Finset.univ.sum fun z => x i z * x j z) = 0) ∧
    (∀ i, (Finset.univ.sum fun z => x i z * x i z) ≤ t)
Fintype.card W = 2*k ∧ Fintype.card V = v ∧
∃ (name : ↥A ≃ Fin n) (F : Finset (↥A) → Finset (Finset V)),
  (∀ e, (∀ X, e∈F X) ∨ (∀ X, e∉F X) ∨
    (∃ a, ∀ X, e∈F X ↔ a∈X) ∨ (∃ a, ∀ X, e∈F X ↔ a∉X)) ∧
  (∀ X, F X∈U.powersetCard (v.choose 2/2) ∧ ¬low (F X) ∧
    (cliqueV (F X) ↔ cliqueW (X.image Subtype.val))) ∧
  ∀ C : PEqualNP.CircuitLowerBounds.Circuit, ∃ P : PEqualNP.CircuitLowerBounds.Circuit,
    P.size=C.size+n+1 ∧ P.depth n ≤ C.depth (v.choose 2)+1 ∧
    P.gates.map (fun g => (g.op,g.inputs.length)) =
      List.replicate n (PEqualNP.CircuitLowerBounds.GateOp.not,1) ++
      [(PEqualNP.CircuitLowerBounds.GateOp.and,0)] ++ C.gates.map (fun g => (g.op,g.inputs.length)) ∧
    ∀ X, P.eval (List.ofFn (fun i => decide (name.symm i∈X))) =
      C.eval (U.toList.map (fun e => decide (e∈F X))) := by
  classical
  intro u
  dsimp only
  let s := 2^u
  let k := 2^(u+8)
  let r := 124*s
  let m := k^2-283*s
  let v := 4*k^2
  let W := Fin (2*k)
  let V := W ⊕ (Block r ⊕ Pads m)
  have hs : 0 < s := by dsimp [s]; positivity
  have ks : k = 256*s := by simp [k,s,pow_add,Nat.mul_comm]
  have big : 256 ≤ k := by omega
  have hk2 : 256*k ≤ k^2 := by nlinarith [Nat.mul_le_mul_right k big]
  have eqm : m+283*s=k^2 := by dsimp [m]; omega
  have hr : 0 < r := by dsimp [r]; omega
  have gap : 2*r < k := by dsimp [r]; omega
  have sq : k*k ≤ r*r*5 := by rw [ks]; dsimp [r]; nlinarith
  have hw : Fintype.card W = 2*k := Fintype.card_fin _
  have hv : Fintype.card V = v := by
    simp [V,W,Block,Pads,v,r]
    omega
  refine ⟨W,V,inferInstance,inferInstance,inferInstance,inferInstance,hw,hv,?_⟩
  let A := allE W
  let U := allE V
  let n := (2*k).choose 2
  let H := edges (@adj r)
  let pool := edges (@diff m)
  let target := v.choose 2 / 2
  have ac : Fintype.card ↥A = n := by simp [A,hw,n]
  let name := Fintype.equivFinOfCardEq ac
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
  refine ⟨name,F,lit,?_,?_⟩
  · intro X
    refine ⟨Finset.mem_powersetCard.mpr ⟨?_,?_⟩,?_,?_⟩
    · intro e he
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,mixValid (vs X) (mixValid vh (vp X)) e he⟩
    · change (mix (src X) (mix H (pad X))).card = target
      have sub : X.map put ⊆ p := by
        intro e he
        obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp he
        exact (emb a).property
      have xc := Finset.card_le_card sub
      simp only [Finset.card_map] at xc
      rw [mixCard _ _ (vs X),mixCard _ _ vh]
      simp only [src,pad,Finset.card_map,Finset.card_sdiff_of_subset sub,pc]
      omega
    · rintro ⟨t,ht,d,c,x,hc,ho,hb⟩
      let inc (a : Block r) : V := Sum.inr (Sum.inl a)
      have h := noLow hr sq t c (fun a => x (inc a)) (fun a => hc _) (fun a b hab => by
        have hn : a ≠ b := by
          rintro rfl
          have hf : ∀ i : Fin 5, ¬cyc i i := by unfold cyc; decide
          exact hab.elim (fun h => h rfl) (hf _)
        apply ho
        · exact fun eqn => hn (Sum.inl.inj (Sum.inr.inj eqn))
        · exact (mixRight ..).mpr ((mixLeft ..).mpr ((pairEdges adjSym hn).mpr hab)))
        (fun a => hb _)
      exact (not_lt_of_ge h) ht
    · rw [clqIff,clqIff,mixClq,mixClq]
      have hh := blockSmall gap
      have hp := padSmall (show 4 < k by omega) (sp X)
      change (Clq k (src X) ∨ Clq k H ∨ Clq k (pad X)) ↔ Clq k (X.image Subtype.val)
      rw [or_iff_left (show ¬(Clq k H ∨ Clq k (pad X)) from fun h => h.elim hh hp)]
      exact
        (show Clq k (src X) ↔ Clq k (X.image Subtype.val) by unfold src; rw [Finset.map_eq_image]; rfl)
  · intro C
    have h := @transfer ↥A _ _ _ name U.toList (fun X e => e ∈ F X) (fun X e => Finset.decidableMem e (F X)) lit C
    rwa [uc] at h
