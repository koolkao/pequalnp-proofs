import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_537
open CircuitLowerBounds

private def run (gs : List Gate) (w : List Bool) :=
  gs.foldl (fun s g => s ++ [g.op.eval (g.inputs.map (fun j => s.getD j false))]) w

private def ok (gs : List Gate) :=
  ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set _) ∧ g.inputs.length ≤ 2

private theorem okAppend {gs hs : List Gate} (hg : ok gs) (hh : ok hs) : ok (gs ++ hs) := by
  intro g h
  rcases List.mem_append.mp h with h | h
  · exact hg g h
  · exact hh g h

private theorem runAppend (gs hs : List Gate) (w : List Bool) :
    run (gs ++ hs) w = run hs (run gs w) := by simp [run]

private theorem runLength (gs : List Gate) (w : List Bool) :
    (run gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [run]
  | cons g gs ih =>
    change (run gs (w ++ [_])).length = _
    rw [ih]
    simp
    omega

private theorem runOld (gs : List Gate) (w : List Bool) {j : ℕ} (hj : j < w.length) :
    (run gs w).getD j false = w.getD j false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (run gs (w ++ [_])).getD j false = _
    rw [ih (w ++ [_]) (by simp; omega)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

private abbrev F (n : ℕ) := (Fin n → Bool) → Bool
private def Wire (c : List Gate) {n} (f : F n) :=
  ∃ j < n + c.length, ∀ x, (run c (List.ofFn x)).getD j false = f x
private def Av (c : List Gate) {n} (f : F n) := f = ⊥ ∨ f = ⊤ ∨ Wire c f
private def Grows (c d : List Gate) (k : ℕ) :=
  ∃ t, d = c ++ t ∧ ok t ∧ t.length ≤ k
private lemma idle (c : List Gate) (k : ℕ) : Grows c c k :=
  ⟨[], by simp, by simp [ok], by simp⟩
private lemma compose {c d e k l m} (h : Grows c d k) (h' : Grows d e l)
    (hle : k+l ≤ m) : Grows c e m := by
  obtain ⟨t,rfl,ht,hk⟩ := h
  obtain ⟨s,rfl,hs,hl⟩ := h'
  exact ⟨t++s, by simp, okAppend ht hs, by simp; omega⟩
private lemma Wire.lift {c d k n} {f : F n} (h : Wire c f) (hg : Grows c d k) : Wire d f := by
  obtain ⟨t,rfl,_,_⟩ := hg
  obtain ⟨j,hj,h⟩ := h
  exact ⟨j,by simp; omega,fun x => by rw [runAppend, runOld _ _ (by simpa [runLength] using hj), h]⟩
private lemma Av.lift {c d k n} {f : F n} (h : Av c f) (hg : Grows c d k) : Av d f :=
  h.imp_right (Or.imp_right (fun w => w.lift hg))
private lemma oneGate {n} (c : List Gate) (g : Gate) (hg : ok [g]) (f : F n)
    (hf : ∀ x, g.op.eval (g.inputs.map fun j => (run c (List.ofFn x)).getD j false) = f x) :
    ∃ d, Grows c d 1 ∧ Wire d f := by
  refine ⟨c++[g], ⟨[g],rfl,hg,by simp⟩,n+c.length,by simp,fun x => ?_⟩
  rw [runAppend]
  change ((run c (List.ofFn x)) ++ [_]).getD _ false = _
  have hl : (run c (List.ofFn x)).length = n+c.length := by simp [runLength]
  simpa [List.getD_eq_getElem?_getD,List.getElem?_append_right (le_of_eq hl),hl] using hf x
private lemma constGate {n} (c : List Gate) (b : Bool) :
    ∃ d, Grows c d 1 ∧ Wire d (fun _ : Fin n → Bool => b) := by
  cases b
  · exact oneGate c ⟨.or,[]⟩ (by simp [ok]) _ (fun _ => rfl)
  · exact oneGate c ⟨.and,[]⟩ (by simp [ok]) _ (fun _ => rfl)
private lemma material {n c} {f : F n} (h : Av c f) : ∃ d, Grows c d 1 ∧ Wire d f := by
  rcases h with rfl|rfl|w
  · exact constGate c false
  · exact constGate c true
  · exact ⟨_,idle c 1,w⟩
private lemma joinWire {n c} {f g : F n} (h : Av c f) (h' : Av c g) :
    ∃ d, Grows c d 1 ∧ Wire d (f ⊔ g) := by
  rcases h with rfl|rfl|⟨j,hj,h⟩
  · simpa using material h'
  · simp only [top_sup_eq]; exact constGate c true
  rcases h' with rfl|rfl|⟨k,hk,h'⟩
  · simpa using material (Or.inr (Or.inr ⟨j,hj,h⟩) : Av c f)
  · simp only [sup_top_eq]; exact constGate c true
  apply oneGate c ⟨.or,[j,k]⟩ (by simp [ok])
  intro x
  simp only [List.map_cons,List.map_nil,GateOp.eval,List.any_cons,List.any_nil,id_eq,h,h',Bool.or_false]; rfl
private lemma joinAv {n c} {f g : F n} (h : Av c f) (h' : Av c g) :
    ∃ d, Grows c d 1 ∧ Av d (f ⊔ g) := by
  obtain ⟨d,hd,w⟩ := joinWire h h'
  exact ⟨d,hd,Or.inr (Or.inr w)⟩
private lemma meetAv {n c} {f g : F n} (h : Av c f) (h' : Av c g) :
    ∃ d, Grows c d 1 ∧ Av d (f ⊓ g) := by
  rcases h with rfl|rfl|⟨j,hj,h⟩
  · exact ⟨_,idle c 1,Or.inl (by simp)⟩
  · exact ⟨_,idle c 1,by simpa using h'⟩
  rcases h' with rfl|rfl|⟨k,hk,h'⟩
  · exact ⟨_,idle c 1,Or.inl (by simp)⟩
  · exact ⟨_,idle c 1,by rw [inf_top_eq]; exact Or.inr (Or.inr ⟨j,hj,h⟩)⟩
  obtain ⟨d,hd,w⟩ := oneGate c ⟨.and,[j,k]⟩ (by simp [ok]) (f ⊓ g) (fun x => by
    simp only [List.map_cons,List.map_nil,GateOp.eval,List.all_cons,List.all_nil,id_eq,h,h',Bool.and_true]; rfl)
  exact ⟨d,hd,Or.inr (Or.inr w)⟩
private lemma batch {α : Type} [DecidableEq α] (s : Finset α) (c : List Gate) (k : ℕ)
    (P : List Gate → α → Prop)
    (liftP : ∀ {a b l i}, P a i → Grows a b l → P b i)
    (one : ∀ i ∈ s, ∀ d l, Grows c d l → ∃ e, Grows d e k ∧ P e i) :
    ∃ e, Grows c e (s.card*k) ∧ ∀ i ∈ s, P e i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨c,idle c _,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨d,hd,hp⟩ := ih (fun i hi => one i (Finset.mem_insert_of_mem hi))
    obtain ⟨e,he,hq⟩ := one a (Finset.mem_insert_self ..) d _ hd
    refine ⟨e,compose hd he (by simp [ha,Nat.add_mul]),?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact hq
    · exact liftP (hp i hi) he
private def spike {α : Type} [Bot α] (j : ℕ) (a : α) (k : ℕ) : α := if k=j then a else ⊥
private noncomputable def dot {n} (W : ℕ → F n) (D : ℕ → Fin n → F n) (i : Fin n) : F n :=
  ⨆ j, W j ⊓ D j i
private lemma collapse {n} (j : ℕ) (f : ℕ → F n) :
    (⨆ k, if k=j then f k else ⊥) = f j := by
  apply le_antisymm
  · apply iSup_le
    intro k
    split <;> simp_all
  · exact le_iSup_of_le j (by simp)
private lemma dotBump {n} (W : ℕ → F n) (D : ℕ → Fin n → F n) (i j) (a : F n) :
    dot (fun k => W k ⊔ spike j a k) D i = dot W D i ⊔ a ⊓ D j i := by
  simp only [dot,inf_sup_right,iSup_sup_eq]
  congr 1
  rw [← collapse j (fun k => a ⊓ D k i)]
  exact congrArg iSup (funext fun k => by by_cases h : k=j <;> simp [spike,h])
private lemma dotGrow {n} (W : ℕ → F n) (D : ℕ → Fin n → F n) (i j) (a : Fin n → F n) :
    dot W (fun k p => D k p ⊔ spike j (a p) k) i = dot W D i ⊔ W j ⊓ a i := by
  simp only [dot,inf_sup_left,iSup_sup_eq]
  congr 1
  rw [← collapse j (fun k => W k ⊓ a i)]
  exact congrArg iSup (funext fun k => by by_cases h : k=j <;> simp [spike,h])
private def Reverse {n} (c : List Gate) (D : ℕ → Fin n → F n) (k : ℕ) :=
  ∀ d l, Grows c d l → ∀ (W : ℕ → F n), (∀ j, Av d (W j)) →
    ∀ A : Fin n → F n, (∀ i, Av d (A i)) →
      ∃ e, Grows d e k ∧ ∀ i, Wire e (A i ⊔ dot W D i)
private lemma bump {n c} (W : ℕ → F n) (hw : ∀ j, Av c (W j)) (j : ℕ)
    {u v : F n} (hu : Av c u) (hv : Av c v) :
    ∃ d, Grows c d 2 ∧ ∀ k, Av d (W k ⊔ spike j (u ⊓ v) k) := by
  obtain ⟨d,hd,hp⟩ := meetAv hu hv
  obtain ⟨e,he,hq⟩ := joinAv ((hw j).lift hd) hp
  refine ⟨e, compose hd he (by decide),fun k => ?_⟩
  by_cases h : k=j
  · simpa [spike,h] using hq
  · simpa [spike,h] using ((hw k).lift hd).lift he
private lemma reverseStep {n c d D cost l} (hr : @Reverse n c D cost) (hd : Grows c d l)
    (j a b : ℕ) (u v : F n) (s : Finset (Fin n)) (E : Fin n → F n)
    (hu : Av d u) (hv : Av d v) (he : ∀ i ∈ s, Av d (E i)) (hz : ∀ i ∉ s, E i = ⊥) :
    Reverse d (fun k i => D k i ⊔ spike j ((u ⊓ D a i ⊔ v ⊓ D b i) ⊔ E i) k)
      (cost + 4 + 2*s.card) := by
  intro t lt ht W hw A ha
  obtain ⟨t₁,h₁,w₁⟩ := bump W hw a (hw j) (hu.lift ht)
  let W₁ := fun k => W k ⊔ spike a (W j ⊓ u) k
  obtain ⟨t₂,h₂,w₂⟩ := bump W₁ w₁ b ((hw j).lift h₁) ((hv.lift ht).lift h₁)
  let A' := fun i => A i ⊔ W j ⊓ E i
  obtain ⟨t₃,h₃,ha'⟩ := batch s t₂ 2 (fun e i => Av e (A' i)) (fun h hl => h.lift hl)
    (fun i hi q _ hq => by
      have h₀ := compose h₁ (compose h₂ hq (le_refl _)) (le_refl _)
      obtain ⟨r,h₄,hv'⟩ := meetAv ((hw j).lift h₀) (((he i hi).lift ht).lift h₀)
      obtain ⟨z,h₅,hw'⟩ := joinAv (((ha i).lift h₀).lift h₄) hv'
      exact ⟨z,compose h₄ h₅ (by decide),hw'⟩)
  have ht' := compose h₁ (compose h₂ h₃ (le_refl _)) (le_refl _)
  obtain ⟨e,h₆,hout⟩ := hr t₃ _ (compose hd (compose ht ht' (le_refl _)) (le_refl _))
    _ (fun k => (w₂ k).lift h₃) A' (fun i => by
      by_cases hi : i ∈ s
      · exact ha' i hi
      · simpa only [A',hz i hi,inf_bot_eq,sup_bot_eq] using (ha i).lift ht')
  refine ⟨e,compose ht' h₆ (by omega), fun i => ?_⟩
  convert hout i using 1
  rw [dotGrow,dotBump]
  simp only [W₁,dotBump,A',inf_sup_left,inf_assoc]
  ac_rfl
private def val (n : ℕ) (gs : List Gate) (j : ℕ) : F n :=
  fun x => (run gs (List.ofFn x)).getD j false
private def ds {n} (d : List (Finset (Fin n))) (g : Gate) :=
  d ++ [(g.inputs.map (fun j => d.getD j ∅)).foldr (fun A B => A ∪ B) ∅]
private def dl (n : ℕ) (gs : List Gate) :=
  gs.foldl ds (List.ofFn (fun p : Fin n => ({p} : Finset (Fin n))))
private def dep (n : ℕ) (gs : List Gate) (j : ℕ) := (dl n gs).getD j ∅
private def act {n} (g : Gate) (v : ℕ → F n) : F n :=
  fun x => g.op.eval (g.inputs.map fun j => v j x)
private def depsOf {n} (g : Gate) (d : ℕ → Finset (Fin n)) :=
  (g.inputs.map d).foldr (fun A B => A ∪ B) ∅
private lemma dlLenAux {n} (gs : List Gate) (l : List (Finset (Fin n))) :
    (gs.foldl ds l).length = l.length + gs.length := by
  induction gs generalizing l with
  | nil => simp
  | cons g gs ih => simp [ih,ds]; omega
private lemma dlLen (n) (gs : List Gate) : (dl n gs).length = n+gs.length := by simp [dl,dlLenAux]
private lemma appRead {α} (s : List α) (d b : α) (j : ℕ) :
    (s++[b]).getD j d = if j=s.length then b else s.getD j d := by
  by_cases hj : j < s.length
  · rw [List.getD_append _ _ _ _ hj]; simp [Nat.ne_of_lt hj]
  · have h := Nat.le_of_not_gt hj
    by_cases h' : j = s.length
    · simp [h',List.getD_eq_getElem?_getD]
    · have hl : (s++[b]).length ≤ j := by simp; omega
      simp [h',List.getD_eq_getElem?_getD,List.getElem?_eq_none h,List.getElem?_eq_none hl]
private lemma valAdd (n) (gs : List Gate) (g : Gate) (j) :
    val n (gs++[g]) j = if j=n+gs.length then act g (val n gs) else val n gs j := by
  funext x
  rw [apply_ite (fun f : F n => f x)]
  simp only [val,runAppend]
  change ((_ ++ [_]) : List Bool).getD j false = _
  rw [appRead]
  simp [runLength,act,val]
private lemma depAdd (n) (gs : List Gate) (g : Gate) (j) :
    dep n (gs++[g]) j = if j=n+gs.length then depsOf g (dep n gs) else dep n gs j := by
  unfold dep
  rw [show dl n (gs++[g]) = ds (dl n gs) g by simp [dl]]
  rw [ds,appRead,dlLen]
  rfl
private lemma depFuture (n) (gs : List Gate) {j} (hj : n+gs.length ≤ j) : dep n gs j = ∅ := by
  simp [dep,List.getD_eq_getElem?_getD,List.getElem?_eq_none (dlLen n gs ▸ hj : (dl n gs).length ≤ j)]
private lemma depExtend (n) (gs tail : List Gate) (j) : dep n gs j ⊆ dep n (gs++tail) j := by
  induction tail using List.reverseRecOn with
  | nil => simp
  | append_singleton tail g ih =>
    rw [← List.append_assoc,depAdd]
    split
    · rename_i h
      rw [depFuture n gs (by simp at h; omega)]
      exact Finset.empty_subset _
    · exact ih
private def raised {n} (f : F n) (i : Fin n) : F n := fun x => f (Function.update x i true)
private def count {n} (Z : Fin n → Finset ℕ) (gs : List Gate) :=
  ∑ i, ((Z i).filter (fun j => n ≤ j ∧ j < n+gs.length)).card
private def zone {n} (Z : Fin n → Finset ℕ) (j : ℕ) := Finset.univ.filter (fun i => j ∈ Z i)
private lemma countAdd {n} (Z : Fin n → Finset ℕ) (gs : List Gate) (g : Gate) :
    count Z (gs++[g]) = count Z gs + (zone Z (n+gs.length)).card := by
  rw [count,count,zone,Finset.card_filter,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : n+gs.length ∈ Z i
  · have he : (Z i).filter (fun j => n ≤ j ∧ j < n+(gs++[g]).length) =
        insert (n+gs.length) ((Z i).filter (fun j => n ≤ j ∧ j < n+gs.length)) := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_insert,List.length_append,List.length_singleton]
      by_cases hj : j=n+gs.length <;> simp_all; omega
    rw [he,Finset.card_insert_of_notMem (by simp)]
    simp [h]
  · have he : (Z i).filter (fun j => n ≤ j ∧ j < n+(gs++[g]).length) =
        (Z i).filter (fun j => n ≤ j ∧ j < n+gs.length) := by
      ext j
      simp only [Finset.mem_filter,List.length_append,List.length_singleton]
      constructor <;> rintro ⟨hj,hn,hl⟩ <;> refine ⟨hj,hn,?_⟩
      · have : j ≠ n+gs.length := by rintro rfl; contradiction
        omega
      · omega
    rw [he]; simp [h]
private def Good {n} (Z : Fin n → Finset ℕ) (gs : List Gate) :=
  ∃ (c : List Gate) (D : ℕ → Fin n → F n),
    Grows [] c (gs.length + count Z gs) ∧ Reverse c D (n + 4*gs.length + 2*count Z gs) ∧
    (∀ j, Av c (val n gs j)) ∧
    (∀ j i, val n gs j ⊔ D j i = raised (val n gs j) i) ∧
    (∀ j i, i ∉ dep n gs j → D j i = ⊥) ∧
    (∀ j i, j < n ∨ j ∈ Z i → Av c (raised (val n gs j) i))
private lemma goodNil {n} (Z : Fin n → Finset ℕ) : Good Z [] := by
  let D := fun j (i : Fin n) => spike i.val (⊤ : F n) j
  have hc : count Z [] = 0 := by simp [count]
  have vv (j : ℕ) : val n [] j = if h : j<n then (fun x => x ⟨j,h⟩) else ⊥ := by
    funext x
    by_cases hj : j<n <;> simp [val,run,List.getD_eq_getElem?_getD,hj]
  have hv (j : ℕ) : Av [] (val n [] j) := by
    by_cases hj : j<n
    · exact Or.inr (Or.inr ⟨j,by simpa using hj,fun _ => rfl⟩)
    · exact Or.inl (by simp [vv,hj])
  have hr (j : ℕ) (i : Fin n) : raised (val n [] j) i =
      if j=i.val then ⊤ else val n [] j := by
    funext x
    by_cases hj : j<n
    · by_cases hi : j=i.val
      · subst j
        simp [raised,vv,i.isLt]
      · have hn : (⟨j,hj⟩ : Fin n) ≠ i := fun h => hi (congrArg Fin.val h)
        simp [raised,vv,hj,hi,Function.update_of_ne hn]
    · have hi : j≠i.val := by intro h; subst j; exact hj i.isLt
      simp [raised,vv,hj,hi]
  refine ⟨[],D,idle [] _,?_,hv,?_,?_,?_⟩
  · simp only [List.length_nil,hc,Nat.mul_zero,Nat.add_zero]
    intro d l _ W hw A ha
    have eqn (i : Fin n) : dot W D i = W i := by
      unfold dot
      rw [← collapse i.val W]
      exact congrArg iSup (funext fun k => by by_cases h : k=i.val <;> simp [D,spike,h])
    obtain ⟨e,he,hh⟩ := batch (Finset.univ : Finset (Fin n)) d 1
      (fun e i => Wire e (A i ⊔ W i)) (fun h hg => h.lift hg)
      (fun i _ t _ ht => joinWire ((ha i).lift ht) ((hw i).lift ht))
    exact ⟨e,by simpa using he,fun i => eqn i ▸ hh i (Finset.mem_univ _)⟩
  · intro j i
    by_cases h : j=i.val <;> simp [hr,D,spike,h]
  · intro j i hi
    by_cases h : j=i.val
    · subst j
      simp [dep,dl,List.getD_eq_getElem?_getD,i.isLt] at hi
    · simp [D,spike,h]
  · intro j i _
    rw [hr]
    split
    · exact Or.inr (Or.inl rfl)
    · exact hv j
private def combine {n} (t : Bool) (f g : F n) := if t then f ⊓ g else f ⊔ g
private def unitFn {n} (t : Bool) : F n := if t then ⊤ else ⊥
private def coeff {n} (t : Bool) (f : F n) := if t then f else ⊤
private lemma unitAv {n} (t : Bool) (c : List Gate) : Av c (unitFn (n := n) t) := by
  cases t
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
private lemma coeffAv {n c} (t : Bool) {f : F n} (h : Av c f) : Av c (coeff t f) := by
  cases t
  · exact Or.inr (Or.inl rfl)
  · exact h
private lemma combineAv {n c} (t : Bool) {f g : F n} (hf : Av c f) (hg : Av c g) :
    ∃ d, Grows c d 1 ∧ Av d (combine t f g) := by
  cases t
  · exact joinAv hf hg
  · exact meetAv hf hg
private lemma expansion {n} (t : Bool) (f g p q e : F n)
    (he : e ≤ combine t (f ⊔ p) (g ⊔ q))
    (hc : t = true → p ≠ ⊥ → q ≠ ⊥ → e = combine t (f ⊔ p) (g ⊔ q)) :
    combine t f g ⊔ ((coeff t g ⊓ p ⊔ coeff t f ⊓ q) ⊔ e) =
      combine t (f ⊔ p) (g ⊔ q) := by
  cases t
  · simp only [combine,coeff,Bool.false_eq_true,ite_false,top_inf_eq] at *
    rw [← sup_assoc,sup_assoc f g,← sup_assoc g,sup_comm g p,sup_assoc p g,← sup_assoc f p,sup_eq_left.mpr he]
  · simp only [combine,coeff,ite_true] at *
    apply le_antisymm
    · rw [sup_le_iff,sup_le_iff,sup_le_iff]
      refine ⟨inf_le_inf le_sup_left le_sup_left,⟨⟨?_,?_⟩,he⟩⟩
      · rw [inf_comm]
        exact inf_le_inf le_sup_right le_sup_left
      · exact inf_le_inf le_sup_left le_sup_right
    · by_cases hp : p = ⊥
      · subst p
        simp only [sup_bot_eq,inf_bot_eq,bot_sup_eq,inf_sup_left]
        exact sup_le_sup_left le_sup_left _
      by_cases hq : q = ⊥
      · subst q
        simp only [sup_bot_eq,inf_bot_eq,inf_sup_right]
        rw [inf_comm p g]
        exact sup_le_sup_left le_sup_left _
      rw [← hc trivial hp hq]
      exact le_sup_of_le_right le_sup_right
private def slotVal {n} (t : Bool) (f : ℕ → F n) (a : Option ℕ) : F n :=
  (a.map f).getD (unitFn t)
private def isAnd : GateOp → Bool
  | .and => true
  | _ => false
private lemma gateShape {n} (g : Gate) (hg : ok [g]) (f : ℕ → F n) :
    let t := isAnd g.op
    act g f = combine t (slotVal t f g.inputs[0]?) (slotVal t f g.inputs[1]?) := by
  obtain ⟨op,ins⟩ := g
  obtain ⟨ho,hl⟩ := hg ⟨op,ins⟩ (by simp)
  change op = .and ∨ op = .or at ho
  change ins.length ≤ 2 at hl
  rcases ho with rfl|rfl <;> cases ins with
  | nil => rfl
  | cons a ins =>
    cases ins with
    | nil => funext x; simp [act,GateOp.eval,slotVal,isAnd,combine,unitFn]
    | cons b ins =>
      cases ins with
      | nil => funext x; simp [act,GateOp.eval,slotVal,isAnd,combine]
      | cons k ks => simp at hl
private lemma depShape {n} (g : Gate) (hg : ok [g]) (f : ℕ → Finset (Fin n)) (m)
    (hm : f m = ∅) :
    depsOf g f = f (g.inputs[0]?.getD m) ∪ f (g.inputs[1]?.getD m) := by
  obtain ⟨op,ins⟩ := g
  have hl := (hg ⟨op,ins⟩ (by simp)).2
  change ins.length ≤ 2 at hl
  cases ins with
  | nil => simp [depsOf,hm]
  | cons a ins =>
    cases ins with
    | nil => simp [depsOf,hm]
    | cons b ins =>
      cases ins with
      | nil => simp [depsOf]
      | cons k ks => simp at hl
set_option maxHeartbeats 1500000 in
private lemma goodStep {n} {Z : Fin n → Finset ℕ} {gs : List Gate} (g : Gate)
    (hg : ok [g]) (prev : Good Z gs)
    (cross : g.op = .and → g.inputs.length = 2 → ∀ i,
      i ∈ dep n gs (g.inputs.getD 0 0) → i ∈ dep n gs (g.inputs.getD 1 0) →
      n+gs.length ∈ Z i)
    (closed : ∀ i, n+gs.length ∈ Z i → ∀ v ∈ g.inputs, n ≤ v → i ∈ dep n gs v → v ∈ Z i) :
    Good Z (gs++[g]) := by
  classical
  obtain ⟨c,D,hlen,hrev,hval,heq,hzero,hmarked⟩ := prev
  let m := n+gs.length
  let t := isAnd g.op
  let V := val n gs
  let a := g.inputs[0]?.getD m
  let b := g.inputs[1]?.getD m
  let f := slotVal t V g.inputs[0]?
  let q := slotVal t V g.inputs[1]?
  let s := zone Z m
  let y := combine t f q
  let E := fun i => if i ∈ s ∧ i ∈ depsOf g (dep n gs) then raised y i else ⊥
  let dnew := fun i => (coeff t q ⊓ D a i ⊔ coeff t f ⊓ D b i) ⊔ E i
  let D' := fun k i => D k i ⊔ spike m (dnew i) k
  have hm : dep n gs m = ∅ := depFuture n gs (le_refl _)
  have hdm (i) : D m i = ⊥ := hzero _ _ (by simp [hm])
  have hslot (o : Option ℕ) : Av c (slotVal t V o) := by
    cases o with
    | none => exact unitAv t c
    | some j => exact hval j
  have hslotEq (o : Option ℕ) (i) :
      slotVal t V o ⊔ D (o.getD m) i = raised (slotVal t V o) i := by
    cases o with
    | some j => exact heq j i
    | none => simp [slotVal,hdm]; cases t <;> rfl
  have hs (i) : i ∈ s ↔ m ∈ Z i := by simp [s,zone]
  have hslotMarked (k : ℕ) (i) (hi : i ∈ s) :
      Av c (raised (slotVal t V g.inputs[k]?) i) := by
    cases h : g.inputs[k]? with
    | none => cases t
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
    | some j =>
      change Av c (raised (V j) i)
      by_cases hj : i ∈ dep n gs j
      · apply hmarked
        by_cases hlt : j<n
        · exact Or.inl hlt
        · exact Or.inr (closed i ((hs i).mp hi) j (List.mem_of_getElem? h) (by omega) hj)
      · have h' := heq j i
        rw [hzero j i hj,sup_bot_eq] at h'
        change Av c (raised (val n gs j) i)
        rw [← h']
        exact hval j
  have hrY (i) : raised y i = combine t (raised f i) (raised q i) := by dsimp only [y]; cases t <;> rfl
  have hy : act g V = y := gateShape g hg V
  have hdshape : depsOf g (dep n gs) = dep n gs a ∪ dep n gs b := depShape g hg _ m hm
  obtain ⟨c₁,h₁,hy₁⟩ := combineAv t (hslot g.inputs[0]?) (hslot g.inputs[1]?)
  obtain ⟨c₂,h₂,hy₂⟩ := batch s c₁ 1 (fun d i => Av d (raised y i)) (fun h hl => h.lift hl)
    (fun i hi d _ hd => by
      rw [hrY]
      exact combineAv t (((hslotMarked 0 i hi).lift h₁).lift hd)
        (((hslotMarked 1 i hi).lift h₁).lift hd))
  have h₁₂ := compose h₁ h₂ (le_refl _)
  have hE (i) (hi : i ∈ s) : Av c₂ (E i) := by
    dsimp only [E]
    split
    · exact hy₂ i hi
    · exact Or.inl rfl
  have hrev' := reverseStep hrev h₁₂ m a b (coeff t q) (coeff t f) s E
    ((coeffAv t (hslot g.inputs[1]?)).lift h₁₂) ((coeffAv t (hslot g.inputs[0]?)).lift h₁₂)
    hE (fun i hi => by simp [E,hi])
  have hcross (i) (ht : t = true) (ha : D a i ≠ ⊥) (hb : D b i ≠ ⊥) :
      i ∈ s ∧ i ∈ depsOf g (dep n gs) := by
    have hda : i ∈ dep n gs a := by by_contra h; exact ha (hzero _ _ h)
    have hdb : i ∈ dep n gs b := by by_contra h; exact hb (hzero _ _ h)
    have ho : g.op = .and := by cases h : g.op <;> simp [t,h,isAnd] at ht ⊢
    have hget (k : ℕ) (hd : i ∈ dep n gs (g.inputs[k]?.getD m)) : k < g.inputs.length := by
      by_contra! hn
      simp [List.getElem?_eq_none hn,hm] at hd
    have h0 := hget 0 hda
    have h1 := hget 1 hdb
    have hl := (hg g (by simp)).2
    refine ⟨(hs i).mpr (cross ho (by omega) i ?_ ?_),?_⟩
    · simpa [a,List.getD_eq_getElem?_getD,h0] using hda
    · simpa [b,List.getD_eq_getElem?_getD,h1] using hdb
    · rw [hdshape]; exact Finset.mem_union_left _ hda
  have hdy (i) : y ⊔ dnew i = raised y i := by
    have eqy : combine t (f ⊔ D a i) (q ⊔ D b i) = raised y i := by
      rw [hrY,hslotEq g.inputs[0]? i,hslotEq g.inputs[1]? i]
    rw [← eqy]
    apply expansion
    · rw [eqy]
      dsimp only [E]
      split <;> simp
    · intro ht ha hb
      rw [eqy]
      simp [E,hcross i ht ha hb]
  have hdz (i) (hi : i ∉ depsOf g (dep n gs)) : dnew i = ⊥ := by
    rw [hdshape,Finset.mem_union,not_or] at hi
    simp [dnew,hzero a i hi.1,hzero b i hi.2,E,hdshape,hi.1,hi.2]
  have hvalAdd (j) : val n (gs++[g]) j = if j=m then y else V j := by rw [valAdd]; exact congrArg (fun z => if j=m then z else V j) hy
  refine ⟨c₂,D',compose hlen h₁₂ ?_,?_,?_,?_,?_,?_⟩
  · simp [countAdd,s,m]
    omega
  · convert hrev' using 1
    simp [countAdd,s,m]
    omega
  · intro j
    rw [hvalAdd]
    split
    · exact hy₁.lift h₂
    · exact (hval j).lift h₁₂
  · intro j i
    rw [hvalAdd]
    by_cases h : j=m
    · simpa [D',spike,h,hdm] using hdy i
    · simpa [D',spike,h] using heq j i
  · intro j i hi
    rw [depAdd] at hi
    by_cases h : j=m
    · subst j
      simpa [D',spike,hdm] using hdz i (by simpa [m] using hi)
    · simpa [D',spike,h] using hzero j i (by simpa [show j≠n+gs.length from h] using hi)
  · intro j i hj
    rw [hvalAdd]
    split
    · rename_i h
      subst j
      exact hy₂ i ((hs i).mpr (hj.resolve_left (by dsimp [m]; omega)))
    · exact (hmarked j i hj).lift h₁₂
private lemma finish (n : ℕ) (N : Circuit) (Z : Fin n → Finset ℕ)
    (hn : MetaComplexity.Monotone2 N)
    (hc : ∀ i (h : Fin N.gates.length), (N.gates.get h).op = .and →
      (N.gates.get h).inputs.length = 2 → i ∈ dep n N.gates ((N.gates.get h).inputs.getD 0 0) →
      i ∈ dep n N.gates ((N.gates.get h).inputs.getD 1 0) → n+h.val ∈ Z i)
    (hz : ∀ i (h : Fin N.gates.length), n+h.val ∈ Z i → ∀ v ∈ (N.gates.get h).inputs,
      n ≤ v → i ∈ dep n N.gates v → v ∈ Z i) :
    ∃ (R : Circuit) (o : Fin n → ℕ), MetaComplexity.Monotone2 R ∧
      R.size ≤ 5*N.size + n + 3*∑ i, (Z i).card ∧ ∀ i x,
      (R.wires (List.ofFn x)).getD (o i) false = N.eval (List.ofFn (Function.update x i true)) := by
  classical
  have build (gs tail : List Gate) (he : N.gates = gs++tail) : Good Z gs := by
    induction gs using List.reverseRecOn generalizing tail with
    | nil => exact goodNil Z
    | append_singleton gs g ih =>
      have hN : N.gates = gs++g::tail := by simpa [List.append_assoc] using he
      let h : Fin N.gates.length := ⟨gs.length,by simp [hN]⟩
      have hget : N.gates.get h = g := by simp [h,List.get_eq_getElem,List.getElem_append_right,hN]
      have hd (j) : dep n gs j ⊆ dep n N.gates j := hN ▸ depExtend n gs (g::tail) j
      apply goodStep g _ (ih (g::tail) hN)
      · intro ho hl i ha hb
        apply hc i h
        · rwa [hget]
        · rwa [hget]
        · rw [hget]; exact hd _ ha
        · rw [hget]; exact hd _ hb
      · intro i hi v hv hnv hiv
        apply hz i h hi v _ hnv (hd _ hiv)
        rwa [hget]
      · intro g' hg'
        have : g'=g := by simpa using hg'
        subst g'
        exact hn g (by simp [hN])
  obtain ⟨c,D,hlen,hrev,hval,heq,_,_⟩ := build N.gates [] (by simp)
  let W := spike N.output (⊤ : F n)
  have hw (j) : Av c (W j) := by
    dsimp [W,spike]
    split
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
  obtain ⟨e,hd,hh⟩ := hrev c 0 (idle c 0) W hw (fun _ => val n N.gates N.output)
    (fun _ => hval _)
  have hd' := compose hlen hd (le_refl _)
  obtain ⟨r,her,hok,hr⟩ := hd'
  simp only [List.nil_append] at her
  subst r
  have hf (i) : dot W D i = D N.output i := by
    unfold dot
    rw [← collapse N.output (fun j => D j i)]
    exact congrArg iSup (funext fun k => by by_cases h : k=N.output <;> simp [W,spike,h])
  have hw' (i) : Wire e (raised (val n N.gates N.output) i) := by
    rw [← heq,← hf]
    exact hh i
  choose o _ ho using hw'
  refine ⟨⟨e,0⟩,o,hok,?_,ho⟩
  have hc' : count Z N.gates ≤ ∑ i, (Z i).card :=
    Finset.sum_le_sum (fun i _ => Finset.card_filter_le ..)
  change e.length ≤ 5*N.gates.length + n + 3*_
  omega

end PEqualNP.Outside.L_clb_537

theorem PEqualNP.Outside.L_clb_537 : ∀ (n : ℕ) (N : PEqualNP.CircuitLowerBounds.Circuit) (Z : Fin n → Finset ℕ),
  PEqualNP.MetaComplexity.Monotone2 N →
  (∀ (i : Fin n) (h : Fin N.gates.length),
    (N.gates.get h).op = PEqualNP.CircuitLowerBounds.GateOp.and →
    (N.gates.get h).inputs.length = 2 →
    i ∈ (N.gates.foldl (fun (dl : List (Finset (Fin n))) (g : PEqualNP.CircuitLowerBounds.Gate) =>
        dl ++ [(g.inputs.map (fun j => dl.getD j ∅)).foldr (fun A B => A ∪ B) ∅])
        (List.ofFn (fun p : Fin n => ({p} : Finset (Fin n))))).getD
      ((N.gates.get h).inputs.getD 0 0) ∅ →
    i ∈ (N.gates.foldl (fun (dl : List (Finset (Fin n))) (g : PEqualNP.CircuitLowerBounds.Gate) =>
        dl ++ [(g.inputs.map (fun j => dl.getD j ∅)).foldr (fun A B => A ∪ B) ∅])
        (List.ofFn (fun p : Fin n => ({p} : Finset (Fin n))))).getD
      ((N.gates.get h).inputs.getD 1 0) ∅ →
    n + (h : ℕ) ∈ Z i) →
  (∀ (i : Fin n) (h : Fin N.gates.length), n + (h : ℕ) ∈ Z i →
    ∀ v ∈ (N.gates.get h).inputs, n ≤ v →
      i ∈ (N.gates.foldl (fun (dl : List (Finset (Fin n))) (g : PEqualNP.CircuitLowerBounds.Gate) =>
          dl ++ [(g.inputs.map (fun j => dl.getD j ∅)).foldr (fun A B => A ∪ B) ∅])
          (List.ofFn (fun p : Fin n => ({p} : Finset (Fin n))))).getD v ∅ →
      v ∈ Z i) →
  ∃ (R : PEqualNP.CircuitLowerBounds.Circuit) (o : Fin n → ℕ),
    PEqualNP.MetaComplexity.Monotone2 R ∧
    R.size ≤ 5 * N.size + n + 3 * ∑ i : Fin n, (Z i).card ∧
    ∀ (i : Fin n) (x : Fin n → Bool),
      (R.wires (List.ofFn x)).getD (o i) false = N.eval (List.ofFn (Function.update x i true)) := by
  exact PEqualNP.Outside.L_clb_537.finish
