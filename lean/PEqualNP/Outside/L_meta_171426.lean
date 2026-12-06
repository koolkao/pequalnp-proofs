import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171426
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def nb {α : Type} (G : α → α → Bool) (S : Finset α) (v : α) :=
  S.filter fun u => G v u = true
private def core {α : Type} (G : α → α → Bool) (d : ℕ) :=
  ∃ S : Finset α, S.Nonempty ∧ ∀ v ∈ S, d ≤ (nb G S v).card
private noncomputable def deg {α : Type} (G : α → α → Bool) := sSup {d | core G d}
private lemma bounded {α : Type} [Fintype α] (G : α → α → Bool) : BddAbove {d | core G d} := by
  refine ⟨Fintype.card α, ?_⟩
  rintro d ⟨S,⟨v,hv⟩,h⟩
  exact (h v hv).trans (Finset.card_le_univ _)
private lemma below {α : Type} [Fintype α] {G : α → α → Bool} {d} (h : core G d) : d ≤ deg G :=
  le_csSup (bounded G) h
private lemma attains {α : Type} [Fintype α] (G : α → α → Bool) (u : α) : core G (deg G) := by
  apply Nat.sSup_mem _ (bounded G)
  exact ⟨0,{u},by simp,by simp⟩
private lemma upper {α : Type} {G : α → α → Bool} {d} (h : ∀ k, core G k → k ≤ d) : deg G ≤ d :=
  csSup_le' h

private lemma nb_map {α β : Type} {A : α → α → Bool} {B : β → β → Bool} (f : α ↪ β)
    (h : ∀ i j, B (f i) (f j) = A i j) (S : Finset α) (i : α) :
    nb B (S.map f) (f i) = (nb A S i).map f := by
  simp [nb, Finset.filter_map,h]

private lemma embeds {α β : Type} [Fintype β] {A : α → α → Bool} {B : β → β → Bool} (f : α ↪ β)
    (h : ∀ i j, B (f i) (f j) = A i j) : deg A ≤ deg B := by
  apply upper
  rintro k ⟨S,hs,hd⟩
  apply below
  refine ⟨S.map f, hs.map, ?_⟩
  intro v hv
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hv
  simpa [nb_map f h] using hd i hi

private def pull {α β : Type} [Fintype α] [DecidableEq β] (f : α ↪ β) (S : Finset β) :=
  Finset.univ.filter fun i => f i ∈ S

private lemma part {α β : Type} [Fintype α] [DecidableEq β] {A : α → α → Bool} {B : β → β → Bool}
    (f : α ↪ β) (h : ∀ i j, B (f i) (f j) = A i j)
    (bound : ∀ i j, B (f i) j = true → ∃ u, f u = j)
    {S : Finset β} {d} (hd : ∀ v ∈ S, d ≤ (nb B S v).card) {i : α} (hi : f i ∈ S) : d ≤ deg A := by
  apply below
  refine ⟨pull f S,⟨i,by simpa [pull] using hi⟩,?_⟩
  intro v hv
  have eqn : nb B S (f v) = (nb A (pull f S) v).map f := by
    ext j
    constructor
    · intro hj
      obtain ⟨hj,hb⟩ := Finset.mem_filter.mp hj
      obtain ⟨u,rfl⟩ := bound v j hb
      exact Finset.mem_map.mpr ⟨u,by simpa [nb,pull, hj,← h] using hb,rfl⟩
    · intro hj
      obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hj
      simpa [nb,pull,h] using hu
  have hh := hd (f v) (by simpa [pull] using hv)
  rwa [eqn,Finset.card_map] at hh

private def added {N : ℕ} (A : Fin N → Fin N → Bool) (t : Bool) (i j : Fin (N+1)) :=
  if h : i.val < N ∧ j.val < N then A ⟨i,h.1⟩ ⟨j,h.2⟩ else t && decide (i ≠ j)

private def inc (N : ℕ) : Fin N ↪ Fin (N+1) := Fin.castLEEmb (by omega)

private lemma old {N} (A : Fin N → Fin N → Bool) (t : Bool) (i j) :
    added A t (inc N i) (inc N j) = A i j := by simp [added,inc,i.isLt,j.isLt]

private lemma splitV {N} (v : Fin (N+1)) : v = Fin.last N ∨ ∃ i, inc N i = v := by
  by_cases h : v.val < N
  · exact Or.inr ⟨⟨v,h⟩,rfl⟩
  · exact Or.inl (Fin.ext (by have := v.isLt; simp; omega))

private lemma fresh {N} (S : Finset (Fin N)) : Fin.last N ∉ S.map (inc N) := by
  rintro h
  obtain ⟨i,_,hi⟩ := Finset.mem_map.mp h
  have hh := congrArg Fin.val hi
  change i.val = N at hh
  omega

private lemma lastOld {N} (A : Fin N → Fin N → Bool) (t : Bool) (i : Fin N) :
    added A t (Fin.last N) (inc N i) = t ∧ added A t (inc N i) (Fin.last N) = t := by
  have h : inc N i ≠ Fin.last N := by
    intro he
    have hh := congrArg Fin.val he
    change i.val = N at hh
    omega
  simp [added,h,Ne.symm h]

private lemma addUpper {N} (A : Fin N → Fin N → Bool) (t : Bool) :
    deg (added A t) ≤ deg A + (if t then 1 else 0) := by
  apply upper
  rintro d ⟨S,⟨v,hv⟩,hd⟩
  let T := pull (inc N) S
  by_cases hT : T.Nonempty
  · have hb : core A (d - (if t then 1 else 0)) := by
      refine ⟨T,hT,?_⟩
      intro i hi
      let R := (nb A T i).map (inc N)
      have hsub : nb (added A t) S (inc N i) ⊆ if t then insert (Fin.last N) R else R := by
        intro u hu
        obtain ⟨hu,ha⟩ := Finset.mem_filter.mp hu
        rcases splitV u with rfl | ⟨j,rfl⟩
        · rw [(lastOld A t i).2] at ha
          simp [ha]
        · have hj : inc N j ∈ R := Finset.mem_map.mpr ⟨j, by
                  simpa [nb,T,pull,hu,old] using ha,rfl⟩
          cases t <;> simp [hj]
      have hdeg := hd (inc N i) (by simpa [T,pull] using hi)
      have hcard := Finset.card_le_card hsub
      have hR : R.card = (nb A T i).card := Finset.card_map _
      cases t <;> simp_all <;>
        first | omega | have := Finset.card_insert_le (Fin.last N) R; omega
    have := below hb
    cases t <;> simp_all
  · have hlast (u) (hu : u ∈ S) : u = Fin.last N := by
      rcases splitV u with h|⟨i,rfl⟩
      · exact h
      · exact False.elim (hT ⟨i,by simpa [T,pull] using hu⟩)
    have hz : nb (added A t) S v = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro u hu
      obtain ⟨hu,hh⟩ := Finset.mem_filter.mp hu
      rw [hlast v hv, hlast u hu] at hh
      simp [added] at hh
    have := hd v hv
    simp_all

private lemma coneLow {N} (A : Fin N → Fin N → Bool) (hN : 1 ≤ N)
    (diag : ∀ v, A v v = false) : deg A + 1 ≤ deg (added A true) := by
  obtain ⟨S,hs,hd⟩ := attains A ⟨0,hN⟩
  let T := S.map (inc N)
  apply below
  refine ⟨insert (Fin.last N) T,by simp,?_⟩
  intro v hv
  rcases Finset.mem_insert.mp hv with rfl | hv
  · obtain ⟨i,hi⟩ := hs
    have hsub : nb A S i ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,by
      intro he
      have : i ∈ nb A S i := by rw [he]; exact hi
      simp [nb,diag] at this⟩
    have hh := Finset.card_lt_card hsub
    have hT : T ⊆ nb (added A true) (insert (Fin.last N) T) (Fin.last N) := by
      intro u hu
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (by assumption), (lastOld A true i).1⟩
    have hc := Finset.card_le_card hT
    rw [show T.card = S.card from Finset.card_map _] at hc
    have := hd i hi
    omega
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hv
    have hh := hd i hi
    have hn : nb (added A true) (insert (Fin.last N) T) (inc N i) =
        insert (Fin.last N) ((nb A S i).map (inc N)) := by
      rw [nb,Finset.filter_insert]
      simp only [(lastOld A true i).2,↓reduceIte]
      congr 1
      exact nb_map (inc N) (old A true) S i
    rw [hn,Finset.card_insert_of_notMem (fresh _),Finset.card_map]
    omega

private def joined {N M} (A : Fin N → Fin N → Bool) (B : Fin M → Fin M → Bool)
    (i j : Fin (N+M)) :=
  if h : i.val < N ∧ j.val < N then A ⟨i,h.1⟩ ⟨j,h.2⟩
  else if h' : N ≤ i.val ∧ N ≤ j.val ∧ i.val-N < M ∧ j.val-N < M then
    B ⟨i.val-N,h'.2.2.1⟩ ⟨j.val-N,h'.2.2.2⟩ else false

private lemma joinDeg {N M} (A : Fin N → Fin N → Bool) (B : Fin M → Fin M → Bool) :
    deg (joined A B) = max (deg A) (deg B) := by
  let f : Fin N ↪ Fin (N+M) := Fin.castLEEmb (by omega)
  let g : Fin M ↪ Fin (N+M) := Fin.natAddEmb N
  have ha (i j) : joined A B (f i) (f j) = A i j := by simp [joined,f,i.isLt,j.isLt]
  have hb (i j) : joined A B (g i) (g j) = B i j := by simp [joined,g,i.isLt,j.isLt]
  have hab (i j) : joined A B (f i) (g j) = false := by simp [joined,f,g,Nat.not_le_of_lt i.isLt]
  have hba (i j) : joined A B (g j) (f i) = false := by simp [joined,f,g,Nat.not_le_of_lt i.isLt]
  have split (v : Fin (N+M)) : (∃ i, f i = v) ∨ ∃ i, g i = v := by
    by_cases h : v.val < N
    · exact Or.inl ⟨⟨v,h⟩,rfl⟩
    · exact Or.inr ⟨⟨v.val-N,by have := v.isLt; omega⟩,Fin.ext (by change N+(_-N)=_; omega)⟩
  apply le_antisymm _ (max_le (embeds f ha) (embeds g hb))
  apply upper
  rintro d ⟨S,⟨v,hv⟩,hd⟩
  rcases split v with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · apply le_max_of_le_left (part f ha _ hd hv)
    intro j u hu
    rcases split u with h|⟨l,rfl⟩
    · exact h
    · simp [hab] at hu
  · apply le_max_of_le_right (part g hb _ hd hv)
    intro j u hu
    rcases split u with ⟨l,rfl⟩|h
    · simp [hba] at hu
    · exact h

private def peel {N} (G : Fin N → Fin N → Bool) (d : ℕ) (S : Finset (Fin N)) :=
  Finset.univ.filter fun v => d ≤ (nb G S v).card
private def stage {N} (G : Fin N → Fin N → Bool) (d : ℕ) : ℕ → Finset (Fin N)
  | 0 => Finset.univ
  | r+1 => peel G d (stage G d r)
private lemma peelMono {N} (G : Fin N → Fin N → Bool) (d : ℕ) {S T} (h : S ⊆ T) :
    peel G d S ⊆ peel G d T := by
  intro v hv
  simp only [peel, Finset.mem_filter,Finset.mem_univ,true_and] at *
  exact hv.trans (Finset.card_le_card (Finset.filter_subset_filter _ h))

private lemma atLast {N} (G : Fin N → Fin N → Bool) (d : ℕ) :
    (stage G d N).Nonempty ↔ core G d := by
  have sub (r) : stage G d (r+1) ⊆ stage G d r := by
    induction r with
    | zero => exact Finset.subset_univ _
    | succ r ih => exact peelMono G d ih
  have size (r) (ne : stage G d (r+1) ≠ stage G d r) : (stage G d r).card + r ≤ N := by
    induction r with
    | zero => simp [stage]
    | succ r ih =>
      have hne : stage G d (r+1) ≠ stage G d r := fun h => ne (congrArg (peel G d) h)
      have hh := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub r,hne⟩)
      have := ih hne
      omega
  constructor
  · intro h
    have eqn : stage G d (N+1) = stage G d N := by
      by_contra ne
      have := size N ne
      have := Finset.card_pos.mpr h
      omega
    refine ⟨_,h,?_⟩
    intro v hv
    rw [← eqn] at hv
    exact (Finset.mem_filter.mp hv).2
  · rintro ⟨S,hs,hd⟩
    have incS (r) : S ⊆ stage G d r := by
      induction r with
      | zero => exact Finset.subset_univ _
      | succ r ih =>
        intro v hv
        exact peelMono G d ih (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd v hv⟩)
    exact hs.mono (incS N)

private lemma core_iff {N} (G : Fin N → Fin N → Bool) (hN : 1 ≤ N) (d : ℕ) :
    core G d ↔ d ≤ deg G := by
  refine ⟨below,?_⟩
  intro h
  obtain ⟨S,hs,hd⟩ := attains G ⟨0,hN⟩
  exact ⟨S,hs,fun v hv => h.trans (hd v hv)⟩

private def step (w : List Bool) (g : Gate) :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

variable {X : Type} {n : ℕ} (v : X → Fin n → Bool)
private def vals (gs : List Gate) (x : X) := gs.foldl step (List.ofFn (v x))
private lemma val_len (gs : List Gate) (x : X) : (vals v gs x).length = n + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [vals]
  | append_singleton gs g ih => simpa [vals, List.foldl_append, step, ← Nat.add_assoc] using (congrArg (fun k : ℕ => k + 1) ih)

private def Has (gs : List Gate) (f : X → Bool) :=
  ∃ i < n + gs.length, ∀ x, (vals v gs x).getD i false = f x

private lemma keep {gs : List Gate} {f} (hf : Has v gs f) (more : List Gate) :
    Has v (gs ++ more) f := by
  obtain ⟨i, hi, he⟩ := hf
  refine ⟨i, by simp; omega, fun x => ?_⟩
  induction more using List.reverseRecOn with
  | nil => simpa using he x
  | append_singleton more g ih =>
    have hh : i < (vals v (gs ++ more) x).length := by rw [val_len]; simp; omega
    rw [← List.append_assoc]
    simp only [vals, List.foldl_append, List.foldl_cons, List.foldl_nil, step] at ⊢
    simp only [vals, List.foldl_append] at hh ih
    simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left hh] using ih

private def invs (gs : List Gate) := (gs.filter fun g => g.op.eval [true] = false).length
private def good (gs : List Gate) := Monotone2 ⟨gs, 0⟩
private def Build (gs : List Gate) (a b : ℕ) (P : List Gate → Prop) :=
  ∃ ds : List Gate, ds.length ≤ a ∧ invs ds ≤ b ∧ good ds ∧ P (gs ++ ds)

private lemma pureB {gs : List Gate} {P : List Gate → Prop} {a b} (hp : P gs) : Build gs a b P :=
  ⟨[], by simp, by simp [invs], by simp [good, Monotone2], by simpa using hp⟩

private lemma bindB {gs a b c d A B} {P Q : List Gate → Prop} (h : Build gs a b P)
    (k : ∀ ds, P (gs ++ ds) → Build (gs ++ ds) c d Q)
    (ha : a + c ≤ A) (hb : b + d ≤ B) : Build gs A B Q := by
  obtain ⟨ds, h1,h2,h3,h4⟩ := h
  obtain ⟨es, j1,j2,j3,j4⟩ := k ds h4
  refine ⟨ds ++ es, by simp; omega, ?_, ?_, by simpa [List.append_assoc] using j4⟩
  · simp only [invs, List.filter_append, List.length_append] at *
    omega
  · intro g hg
    rcases List.mem_append.mp hg with h | h
    · exact h3 g h
    · exact j3 g h

private lemma one {gs : List Gate} (op : GateOp) (l : List ℕ)
    (hop : op ∈ ({GateOp.and, GateOp.or} : Set GateOp)) (hl : l.length ≤ 2)
    (b : ℕ) (hb : invs [⟨op,l⟩] ≤ b) :
    Build gs 1 b (fun ts => Has v ts (fun x => op.eval (l.map fun i => (vals v gs x).getD i false))) := by
  refine ⟨[⟨op,l⟩], by simp, hb, ?_, n + gs.length, by simp, fun x => ?_⟩
  · intro g hg
    have : g = ⟨op,l⟩ := by simpa using hg
    subst g
    exact ⟨hop, hl⟩
  · rw [← val_len v gs x]
    simp [vals, List.foldl_append, step, List.getD_eq_getElem?_getD]

private lemma adjust {gs a b c d} {P Q : List Gate → Prop} (h : Build gs a b P)
    (k : ∀ ds, P (gs ++ ds) → Q (gs ++ ds)) (ha : a ≤ c := by omega)
    (hb : b ≤ d := by omega) : Build gs c d Q := by
  obtain ⟨ds,h1,h2,h3,h4⟩ := h
  exact ⟨ds, by omega, by omega, h3, k ds h4⟩

private lemma binary {gs f g} (hf : Has v gs f) (hg : Has v gs g) (o : Bool) :
    Build gs 1 0 (fun ts => Has v ts (fun x => if o then f x || g x else f x && g x)) := by
  obtain ⟨i,_,hi⟩ := hf
  obtain ⟨j,_,hj⟩ := hg
  cases o
  · apply adjust (one v (gs := gs) .and [i,j] (by simp) (by simp) 0 (by rfl))
    intro ds h
    simp only [List.map_cons, List.map_nil, hi, hj] at h
    simpa [GateOp.eval] using h
  · apply adjust (one v (gs := gs) .or [i,j] (by simp) (by simp) 0 (by rfl))
    intro ds h
    simp only [List.map_cons, List.map_nil, hi, hj] at h
    simpa [GateOp.eval] using h

private lemma consts (gs : List Gate) :
    Build gs 2 0 (fun ts => ∀ b : Bool, Has v ts (fun _ => b)) := by
  apply bindB (c := 1) (d := 0) (one v (gs := gs) .and [] (by simp) (by simp) 0 (by rfl)) _ (by decide) (by decide)
  intro ds h
  apply adjust (one v (gs := gs ++ ds) .or [] (by simp) (by simp) 0 (by rfl))
  intro es j b
  cases b
  · exact j
  · exact keep v h es

private lemma batch {gs : List Gate} (l : List Y) (F : Y → X → Bool) {a b}
    (make : ∀ ds i, i ∈ l → Build (gs ++ ds) a b (fun ts => Has v ts (F i))) :
    Build gs (l.length * a) (l.length * b) (fun ts => ∀ i ∈ l, Has v ts (F i)) := by
  induction l with
  | nil => exact pureB (by simp)
  | cons i l ih =>
    apply bindB (c := a) (d := b) (ih (fun ds j hj => make ds j (by simp [hj]))) _ (by simp [Nat.succ_mul]) (by simp [Nat.succ_mul])
    intro ds h
    apply adjust (make ds i (by simp))
    intro es j k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact j
    · exact keep v (h k hk) es

private lemma allFin {gs : List Gate} (m : ℕ) (F : Fin m → X → Bool) {a b}
    (make : ∀ ds i, Build (gs ++ ds) a b (fun ts => Has v ts (F i))) :
    Build gs (m*a) (m*b) (fun ts => ∀ i, Has v ts (F i)) := by
  simpa using batch v (List.finRange m) F (fun ds i _ => make ds i)

private lemma twoStep {gs f g h} (hf : Has v gs f) (hg : Has v gs g) (hh : Has v gs h) :
    Build gs 2 0 (fun ts => Has v ts (fun x => (f x && g x) || h x)) := by
  apply bindB (c := 1) (d := 0) (binary v hf hg false) _ (by decide) (by decide)
  intro ds hfg
  exact binary v hfg (keep v hh ds) true

private lemma inputH (gs : List Gate) (i : Fin n) : Has v gs (fun x => v x i) := by
  have h : Has v [] (fun x => v x i) := by
    refine ⟨i, by simp, fun x => ?_⟩
    simp [vals, List.getD_eq_getElem?_getD, i.isLt]
  simpa using keep v h gs

private lemma thresh {gs : List Gate} (l : List (X → Bool)) (d : ℕ)
    (hc : ∀ b : Bool, Has v gs (fun _ => b)) (hl : ∀ f ∈ l, Has v gs f) :
    Build gs (l.length * (d*2)) 0 (fun ts => ∀ j ≤ d,
      Has v ts (fun x => decide (j ≤ (l.map (fun f => f x)).count true))) := by
  induction l with
  | nil =>
    apply pureB
    intro j _
    simpa using hc (decide (j ≤ 0))
  | cons f l ih =>
    apply bindB (c := d*2) (d := 0) (ih (fun g hg => hl g (by simp [hg]))) _
      (by simp [Nat.succ_mul]) (by decide)
    intro ds h
    let F := fun (j : Fin d) x => decide (j.val+1 ≤ ((f::l).map (fun g => g x)).count true)
    apply adjust (allFin v d F (a := 2) (b := 0) ?_)
    · intro es hh j hj
      cases j with
      | zero => simpa using keep v (keep v (hc true) ds) es
      | succ j => exact hh ⟨j, by omega⟩
    intro es j
    have h₁ := keep v (keep v (hl f (by simp)) ds) es
    have h₂ := keep v (h j (by omega)) es
    have h₃ := keep v (h (j.val+1) (by omega)) es
    apply adjust (twoStep v h₁ h₂ h₃)
    intro rs h'
    convert h' using 2 with x
    cases hx : f x <;> simp [F,hx]; omega

private def edges (N : ℕ) := N*(N-1)/2
private def graphAt {N} (x : Fin (edges N) → Bool) (i j : Fin N) :=
  if i.val < j.val then (List.ofFn x).getD (j.val*(j.val-1)/2+i.val) false
  else if j.val < i.val then (List.ofFn x).getD (i.val*(i.val-1)/2+j.val) false else false

private lemma edgeWire {N : ℕ} (gs : List Gate)
    (hc : ∀ b : Bool, Has id gs (fun _ : Fin (edges N) → Bool => b)) (i j : Fin N) :
    Has id gs (fun x => graphAt x i j) := by
  have hr (k : ℕ) : Has id gs (fun x : Fin (edges N) → Bool => (List.ofFn x).getD k false) := by
    by_cases h : k < edges N
    · simpa [List.getD_eq_getElem?_getD,h] using inputH (id : (Fin (edges N) → Bool) → _) gs ⟨k,h⟩
    · have hh (x : Fin (edges N) → Bool) : (List.ofFn x)[k]? = none := List.getElem?_eq_none (by simp; omega)
      simpa [List.getD_eq_getElem?_getD,hh] using hc false
  unfold graphAt
  split
  · exact hr _
  · split
    · exact hr _
    · exact hc false

private noncomputable def vertices {N} (i : Fin N) := (Finset.univ.erase i).toList
private def active {N} (d r : ℕ) (i : Fin N) (x : Fin (edges N) → Bool) :=
  decide (i ∈ stage (graphAt x) d r)
private def neighbor {N} (d r : ℕ) (i j : Fin N) (x : Fin (edges N) → Bool) :=
  graphAt x i j && active d r j x

private lemma counted {N} (d r : ℕ) (i : Fin N) (x : Fin (edges N) → Bool) :
    (((vertices i).map (fun j => neighbor d r i j x)).count true) =
      (nb (graphAt x) (stage (graphAt x) d r) i).card := by
  classical
  let S := (Finset.univ.erase i).filter fun j => neighbor d r i j x = true
  have hh : S = nb (graphAt x) (stage (graphAt x) d r) i := by
    ext j
    by_cases he : j = i
    · subst j
      simp [S,nb,graphAt]
    · simp [S,nb,neighbor,active,he,and_comm]
  rw [← hh]
  simp [S,vertices,List.count_eq_length_filter,List.filter_map]
  rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ (Finset.nodup_toList _)),List.toFinset_filter,Finset.toList_toFinset]
  rfl

private lemma roundV {N} (d r E : ℕ) (gs : List Gate) (i : Fin N)
    (hc : ∀ b : Bool, Has id gs (fun _ : Fin (edges N) → Bool => b))
    (hn : ∀ ds j, Build (gs ++ ds) E 0 (fun ts => Has id ts (neighbor d r i j))) :
    Build gs ((N-1)*(E+d*2)) 0 (fun ts => Has id ts (active d (r+1) i)) := by
  have hl : (vertices i).length = N-1 := by simp [vertices]
  apply bindB (c := (N-1)*(d*2)) (d := 0) (batch id (vertices i) _ (fun ds j _ => hn ds j)) _
    (by rw [hl,Nat.mul_add]) (by simp)
  intro ds h
  let l := (vertices i).map (neighbor d r i)
  have hmem f (hf : f ∈ l) : Has id (gs ++ ds) f := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hf
    exact h j hj
  apply adjust (thresh id l d (fun b => keep id (hc b) ds) hmem) _ (by simp [l,hl])
  intro es ht
  have hh := ht d le_rfl
  change Has id _ (fun x => active d (r+1) i x)
  simpa [l,List.map_map,Function.comp_def,counted,active,stage,peel] using hh

private lemma roundAll {N} (d r E : ℕ) (gs : List Gate)
    (hc : ∀ b : Bool, Has id gs (fun _ : Fin (edges N) → Bool => b))
    (hn : ∀ ds (i j : Fin N), Build (gs ++ ds) E 0 (fun ts => Has id ts (neighbor d r i j))) :
    Build gs (N*((N-1)*(E+d*2))) 0 (fun ts => ∀ i : Fin N, Has id ts (active d (r+1) i)) := by
  apply adjust (allFin id N _ (a := (N-1)*(E+d*2)) (b := 0) ?_)
  · intro _ h
    exact h
  intro ds i
  exact roundV d r E _ i (fun b => keep id (hc b) ds) (fun es j => by simpa using hn (ds++es) i j)

private lemma rounds {N} (d r : ℕ) (gs : List Gate)
    (hc : ∀ b : Bool, Has id gs (fun _ : Fin (edges N) → Bool => b)) :
    Build gs (N*((N-1)*(d*2)) + r*(N*((N-1)*(1+d*2)))) 0
      (fun ts => ∀ i : Fin N, Has id ts (active d (r+1) i)) := by
  induction r with
  | zero =>
    simpa using roundAll d 0 0 gs hc (fun ds i j => pureB (by
      change Has id _ (fun x => neighbor d 0 i j x)
      simpa [neighbor,active,stage] using edgeWire _ (fun b => keep id (hc b) ds) i j))
  | succ r ih =>
    apply bindB (c := N*((N-1)*(1+d*2))) (d := 0) ih _ (by rw [Nat.succ_mul]; omega) (by decide)
    intro ds h
    apply roundAll _ _ _ _ (fun b => keep id (hc b) ds)
    intro es i j
    exact binary id (edgeWire _ (fun b => keep id (keep id (hc b) ds) es) i j) (keep id (h j) es) false

private lemma orList {gs : List Gate} (l : List Y) (F : Y → X → Bool)
    (hc : Has v gs (fun _ => false)) (hF : ∀ i ∈ l, Has v gs (F i)) :
    Build gs l.length 0 (fun ts => Has v ts (fun x => l.any fun i => F i x)) := by
  induction l with
  | nil => exact pureB hc
  | cons i l ih =>
    apply bindB (c := 1) (d := 0) (ih (fun j hj => hF j (by simp [hj]))) _ (by simp) (by decide)
    intro ds h
    exact binary v (keep v (hF i (by simp)) ds) h true

private lemma circuit (N k : ℕ) (hN : 1 ≤ N) (hk : 1 ≤ k) :
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ N^2*(N-1)*(2*k-1)+N ∧
      ∀ x : Fin (edges N) → Bool, C.eval (List.ofFn x) = decide (k ≤ 1 + deg (graphAt x)) := by
  by_cases hk' : k = 1
  · subst k
    refine ⟨⟨[⟨.and,[]⟩],N*(N-1)/2⟩,by simp [Monotone2],?_,?_⟩
    · change 1 ≤ _
      omega
    · intro x
      have hl : (List.ofFn x).length = N*(N-1)/2 := List.length_ofFn
      change (List.ofFn x ++ [true]).getD (N*(N-1)/2) false = _
      rw [← hl]
      simp [List.getD_eq_getElem?_getD]
  by_cases hN' : N = 1
  · subst N
    refine ⟨⟨[],0⟩,by simp [Monotone2],by simp [Circuit.size],?_⟩
    intro x
    have hzero : deg (graphAt x) = 0 := by
      apply Nat.eq_zero_of_le_zero
      apply upper
      rintro d ⟨S,⟨i,hi⟩,hd⟩
      have he : nb (graphAt x) S i = ∅ := by
        ext j
        have hj := Subsingleton.elim j i
        simp [nb,graphAt,hj]
      simpa [he] using hd i hi
    have hl : (List.ofFn x).length = 0 := List.length_ofFn
    have he := List.eq_nil_of_length_eq_zero hl
    simp [hzero,show ¬ k ≤ 1 by omega,Circuit.eval,Circuit.wires,he]
  let d := k-1
  let r := N-1
  have hr : r+1=N := by dsimp [r]; omega
  let A := N*((N-1)*(d*2)) + r*(N*((N-1)*(1+d*2)))
  have hb : Build [] (2+A+N) 0 (fun ts => Has id ts
      (fun x : Fin (edges N) → Bool => decide (k ≤ 1 + deg (graphAt x)))) := by
    apply bindB (c := A+N) (d := 0) (consts (id : (Fin (edges N) → Bool) → _) []) _ (by omega) (by decide)
    intro ds hc
    apply bindB (c := N) (d := 0) (rounds d r _ hc) _ (by rfl) (by decide)
    intro es h
    apply adjust (orList id (List.finRange N) (active d (r+1)) (keep id (hc false) es) (fun i _ => h i)) _
      (by simp)
    intro rs h'
    convert h' using 2 with x
    apply Bool.eq_iff_iff.mpr
    rw [List.any_eq_true]
    simp only [List.mem_finRange,true_and,active,hr,decide_eq_true_eq]
    change _ ↔ (stage (graphAt x) d N).Nonempty
    rw [atLast,core_iff _ hN]
    dsimp [d]
    omega
  obtain ⟨gs,hs,_,hg,i,_,hi⟩ := hb
  refine ⟨⟨gs,i⟩,hg,?_,hi⟩
  change gs.length ≤ _
  apply hs.trans
  obtain ⟨u,hu⟩ : ∃ u, N=u+2 := ⟨N-2,by omega⟩
  obtain ⟨q,hq⟩ : ∃ q, k=q+2 := ⟨k-2,by omega⟩
  simp [A,r,d,hu,hq,Nat.mul_add,Nat.add_mul,pow_two]
  nlinarith

end PEqualNP.Outside.L_meta_171426

theorem PEqualNP.Outside.L_meta_171426 : ∀ (N N₂ k : ℕ) (A : Fin N → Fin N → Bool) (B : Fin N₂ → Fin N₂ → Bool),
  let col : (n : ℕ) → (Fin n → Fin n → Bool) → ℕ := fun n G =>
    1 + sSup {d : ℕ | ∃ S : Finset (Fin n), S.Nonempty ∧
      ∀ v ∈ S, d ≤ (S.filter (fun u => G v u = true)).card}
  let graph : (n : ℕ) → (Fin n → Fin n → Bool) → Prop := fun n G =>
    ∀ i j : Fin n, G i j = G j i ∧ (i = j → G i j = false)
  let addV : Bool → Fin (N + 1) → Fin (N + 1) → Bool := fun t i j =>
    if h : (i : ℕ) < N ∧ (j : ℕ) < N then A ⟨i, h.1⟩ ⟨j, h.2⟩ else (t && decide (i ≠ j))
  let union : Fin (N + N₂) → Fin (N + N₂) → Bool := fun i j =>
    if h : (i : ℕ) < N ∧ (j : ℕ) < N then A ⟨i, h.1⟩ ⟨j, h.2⟩
    else if h' : N ≤ (i : ℕ) ∧ N ≤ (j : ℕ) ∧ (i : ℕ) - N < N₂ ∧ (j : ℕ) - N < N₂ then
      B ⟨(i : ℕ) - N, h'.2.2.1⟩ ⟨(j : ℕ) - N, h'.2.2.2⟩
    else false
  let edgeG : (Fin (N * (N - 1) / 2) → Bool) → Fin N → Fin N → Bool := fun x i j =>
    if (i : ℕ) < (j : ℕ) then (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false
    else if (j : ℕ) < (i : ℕ) then (List.ofFn x).getD ((i : ℕ) * ((i : ℕ) - 1) / 2 + (j : ℕ)) false
    else false
  graph N A → graph N₂ B →
  (1 ≤ N → col (N + 1) (addV true) = col N A + 1) ∧
  col (N + 1) (addV false) = col N A ∧
  col (N + N₂) union = max (col N A) (col N₂ B) ∧
  (1 ≤ N → 1 ≤ k → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧
    C.size ≤ N ^ 2 * (N - 1) * (2 * k - 1) + N ∧
    ∀ x : Fin (N * (N - 1) / 2) → Bool, C.eval (List.ofFn x) = decide (k ≤ col N (edgeG x))) := by
  intro N M k A B
  dsimp only
  intro hA _
  change (1 ≤ N → 1+PEqualNP.Outside.L_meta_171426.deg (PEqualNP.Outside.L_meta_171426.added A true) = 1+PEqualNP.Outside.L_meta_171426.deg A+1) ∧
      1+PEqualNP.Outside.L_meta_171426.deg (PEqualNP.Outside.L_meta_171426.added A false) = 1+PEqualNP.Outside.L_meta_171426.deg A ∧
      1+PEqualNP.Outside.L_meta_171426.deg (PEqualNP.Outside.L_meta_171426.joined A B) = max (1+PEqualNP.Outside.L_meta_171426.deg A) (1+PEqualNP.Outside.L_meta_171426.deg B) ∧ _
  refine ⟨?_,?_,?_,PEqualNP.Outside.L_meta_171426.circuit N k⟩
  · intro hN
    have hl := PEqualNP.Outside.L_meta_171426.coneLow A hN (fun i => (hA i i).2 rfl)
    have hu := PEqualNP.Outside.L_meta_171426.addUpper A true
    simp only [↓reduceIte] at hu
    omega
  · have hl := PEqualNP.Outside.L_meta_171426.embeds (PEqualNP.Outside.L_meta_171426.inc N) (PEqualNP.Outside.L_meta_171426.old A false)
    have hu := PEqualNP.Outside.L_meta_171426.addUpper A false
    simp only [Bool.false_eq_true,↓reduceIte,Nat.add_zero] at hu
    omega
  · rw [PEqualNP.Outside.L_meta_171426.joinDeg]
    omega
