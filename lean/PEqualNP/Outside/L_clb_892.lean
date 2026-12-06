import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_892

open Finset CircuitLowerBounds MetaComplexity

private def run (gs : List Gate) (w : List Bool) :=
  gs.foldl (fun s g => s ++ [g.op.eval (g.inputs.map (fun j => s.getD j false))]) w


private def legal (t : Bool) (op : GateOp) :=
  op = .and ∨ op = .or ∨ t = true ∧ op = .not
private def ok (t : Bool) (gs : List Gate) :=
  ∀ g ∈ gs, legal t g.op ∧ g.inputs.length ≤ 2
private lemma okAppend {t gs hs} (h : ok t gs) (h' : ok t hs) : ok t (gs++hs) := by
  intro g hg
  rcases List.mem_append.mp hg with hg|hg
  · exact h g hg
  · exact h' g hg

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

private def Grows (t : Bool) (c d : List Gate) (k : ℕ) :=
  ∃ r, d = c ++ r ∧ ok t r ∧ r.length ≤ k
private lemma idle {t : Bool} (c : List Gate) (k : ℕ) : Grows t c c k :=
  ⟨[], by simp, by simp [ok], by simp⟩
private lemma compose {t c d e k l m} (h : Grows t c d k) (h' : Grows t d e l)
    (hle : k+l ≤ m) : Grows t c e m := by
  obtain ⟨t,rfl,ht,hk⟩ := h
  obtain ⟨s,rfl,hs,hl⟩ := h'
  exact ⟨t++s, by simp, okAppend ht hs, by simp; omega⟩
private lemma batch {t : Bool} {α : Type} [DecidableEq α] (s : Finset α) (c : List Gate) (k : ℕ)
    (P : List Gate → α → Prop)
    (liftP : ∀ {a b l i}, P a i → Grows t a b l → P b i)
    (one : ∀ i ∈ s, ∀ d l, Grows t c d l → ∃ e, Grows t d e k ∧ P e i) :
    ∃ e, Grows t c e (s.card*k) ∧ ∀ i ∈ s, P e i := by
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
private lemma appRead {α} (s : List α) (d b : α) (j : ℕ) :
    (s++[b]).getD j d = if j=s.length then b else s.getD j d := by
  by_cases hj : j < s.length
  · rw [List.getD_append _ _ _ _ hj]; simp [Nat.ne_of_lt hj]
  · have h := Nat.le_of_not_gt hj
    by_cases h' : j = s.length
    · simp [h',List.getD_eq_getElem?_getD]
    · have hl : (s++[b]).length ≤ j := by simp; omega
      simp [h',List.getD_eq_getElem?_getD,List.getElem?_eq_none h,List.getElem?_eq_none hl]
private def Read {α : Type} {m : ℕ} (I : α → Fin m → Bool) (c : List Gate) (f : α → Bool) :=
  ∃ j, ∀ x, (run c (List.ofFn (I x))).getD j false = f x
private lemma Read.lift {α m t c d k} {I : α → Fin m → Bool} {f} (h : Read I c f)
    (hd : Grows t c d k) : Read I d f := by
  obtain ⟨j,hj⟩ := h
  obtain ⟨r,rfl,_,_⟩ := hd
  by_cases hlt : j < m+c.length
  · exact ⟨j,fun x => by rw [runAppend,runOld _ _ (by simpa [runLength] using hlt),hj]⟩
  · refine ⟨m+(c++r).length,fun x => ?_⟩
    rw [← hj,List.getD_eq_default _ _ (by simp [runLength]),
      List.getD_eq_default _ _ (by simp [runLength]; omega)]
private lemma zeroRead {α m} (I : α → Fin m → Bool) (c : List Gate) : Read I c (fun _ => false) :=
  ⟨m+c.length,fun x => List.getD_eq_default _ _ (by simp [runLength])⟩
private lemma emit {α m t} (I : α → Fin m → Bool) (c : List Gate) (g : Gate)
    (hg : legal t g.op ∧ g.inputs.length ≤ 2) (f : α → Bool)
    (hf : ∀ x, g.op.eval (g.inputs.map fun j => (run c (List.ofFn (I x))).getD j false) = f x) :
    ∃ d, Grows t c d 1 ∧ Read I d f := by
  refine ⟨c++[g],⟨[g],rfl,by simpa [ok] using hg,by simp⟩,m+c.length,fun x => ?_⟩
  rw [runAppend]
  change ((_ ++ [_]) : List Bool).getD _ false = _
  rw [appRead]
  simpa [runLength] using hf x
private abbrev X (N : ℕ) := Fin N → Bool
private abbrev R {N : ℕ} (c : List Gate) (f : X N → Bool) := Read id c f
private def tick (w : List Bool) (g : Gate) :=
  w ++ [g.op.eval (g.inputs.map (fun i => w.getD i false))]

private lemma copyGates {N} (gs : List Gate) (okg : ok false gs) (c : List Gate)
    (w : X N → List Bool) (n : ℕ) (len : ∀ x, (w x).length = n)
    (reads : ∀ i : ℕ, R c (fun x => (w x).getD i false)) :
    ∃ d, Grows false c d gs.length ∧
      ∀ i : ℕ, R d (fun x => (run gs (w x)).getD i false) := by
  induction gs generalizing c w n with
  | nil => exact ⟨c,idle c _,reads⟩
  | cons g gs ih =>
    choose wire hw using reads
    let gate : Gate := ⟨g.op,g.inputs.map wire⟩
    obtain ⟨d,hd,hr⟩ := emit (t := false) (@id (X N)) c gate
      (by simpa [gate] using okg g (by simp))
      (fun x => g.op.eval (g.inputs.map (fun i => (w x).getD i false))) (fun x => by
        congr 1
        simp only [gate,List.map_map]
        exact List.map_congr_left fun i _ => hw i x)
    obtain ⟨e,he,hout⟩ := ih (fun a ha => okg a (List.mem_cons_of_mem _ ha))
      d (fun x => tick (w x) g) (n+1) (fun x => by simp [tick,len])
      (fun i => by
        by_cases hi : i = n
        · simpa [tick,appRead,len,hi] using hr
        · simp only [tick,appRead,len]
          simpa [hi] using (show R d _ from (show R c _ from ⟨wire i,hw i⟩).lift hd))
    exact ⟨e,compose hd he (by simp; omega),hout⟩

private lemma opMono (g : Gate) (hg : legal false g.op) (a b : ℕ → Bool)
    (h : ∀ i, a i = true → b i = true) :
    g.op.eval (g.inputs.map a) = true → g.op.eval (g.inputs.map b) = true := by
  rcases hg with ha | ha | ha
  · simp [ha,GateOp.eval] 
    intro hh i hi
    exact h i (hh i hi)
  · simp [ha,GateOp.eval]
    intro i hi hh
    exact ⟨i,hi,h i hh⟩
  · simp at ha

private lemma runMono (gs : List Gate) (hg : ok false gs) (a b : List Bool)
    (len : a.length = b.length) (h : ∀ i : ℕ, a.getD i false = true → b.getD i false = true)
    (o : ℕ) : (run gs a).getD o false = true → (run gs b).getD o false = true := by
  induction gs generalizing a b with
  | nil => exact h o
  | cons g gs ih =>
    apply ih (fun k hk => hg k (List.mem_cons_of_mem _ hk)) (tick a g) (tick b g)
      (by simp [tick,len])
    intro i
    simp only [tick,appRead,len]
    split
    · exact opMono g (hg g (by simp)).1 _ _ h
    · exact h i

private def rails {N} (p q : X N) := List.ofFn p ++ List.ofFn q

private lemma railsGet {N} (p q : X N) (i : ℕ) :
    (rails p q).getD i false =
      if h : i < N then p ⟨i,h⟩ else if h : i-N < N then q ⟨i-N,h⟩ else false := by
  simp [rails,List.getD_eq_getElem?_getD,List.getElem?_append,List.getElem?_ofFn]
  split_ifs <;> simp_all

private def leBits {N} (p q : X N) := ∀ i, p i = true → q i = true

private lemma railsMono {N} (D : Circuit) (hd : ok false D.gates) (p q r : X N)
    (h : leBits q r) : D.eval (rails p q) = true → D.eval (rails p r) = true := by
  apply runMono D.gates hd _ _ (by simp [rails])
  intro i
  simp only [railsGet]
  split
  · exact id
  · split
    · apply h
    · exact id

private lemma input {N} (c : List Gate) (i : Fin N) : R c (fun x => x i) := by
  refine ⟨i.val,fun x => ?_⟩
  rw [runOld _ _ (by simp)]
  simp [List.getD_eq_getElem?_getD,i.isLt]

private lemma monoOk {N : Circuit} : ok false N.gates ↔ MetaComplexity.Monotone2 N := by
  simp [ok,legal,MetaComplexity.Monotone2]
private lemma ofFnReads {α m n c} {I : α → Fin m → Bool} (f : α → Fin n → Bool)
    (h : ∀ j, Read I c (fun x => f x j)) (k : ℕ) :
    Read I c (fun x => (List.ofFn (f x)).getD k false) := by
  by_cases hk : k<n
  · simpa [List.getD_eq_getElem?_getD,hk] using h ⟨k,hk⟩
  · simpa [List.getD_eq_getElem?_getD,hk] using zeroRead I c

private lemma construct {n t : ℕ} (D : Circuit) (H : Fin n → Circuit)
    (hd : Monotone2 D) (hh : ∀ i, Monotone2 (H i) ∧ (H i).size ≤ t) :
    ∃ M : Circuit, Monotone2 M ∧ M.size ≤ D.size + n*t ∧
      ∀ x : X n, M.eval (List.ofFn x) = D.eval (rails x (fun i => (H i).eval (List.ofFn x))) := by
  let v (x : X n) (i : Fin n) := (H i).eval (List.ofFn x)
  obtain ⟨c,hc,hv⟩ := batch (t := false) (univ : Finset (Fin n)) [] t
    (fun d i => R d (fun x => v x i)) (fun hr he => hr.lift he) (by
      intro i _ a _ _
      obtain ⟨b,hb,hr⟩ := copyGates (H i).gates (monoOk.mpr (hh i).1) a
        (fun x : X n => List.ofFn x) n (by simp)
        (ofFnReads (@id (X n)) (input a))
      obtain ⟨r,he,hl,hs⟩ := hb
      exact ⟨b,⟨r,he,hl,hs.trans (hh i).2⟩,hr (H i).output⟩)
  obtain ⟨d,hd',hr⟩ := copyGates D.gates (monoOk.mpr hd) c
    (fun x : X n => rails x (v x)) (n+n) (by simp [rails]) (by
      intro j
      simp only [railsGet]
      by_cases hj : j < n
      · simpa only [dite_eq_left hj] using input c ⟨j,hj⟩
      · simp only [dite_eq_right hj]
        by_cases hk : j-n < n
        · simpa only [dite_eq_left hk] using hv ⟨j-n,hk⟩ (mem_univ _)
        · simpa only [dite_eq_right hk] using zeroRead (@id (X n)) c)
  obtain ⟨o,ho⟩ := hr D.output
  obtain ⟨r,he,hl,hs⟩ := compose hc hd' (le_refl _)
  simp only [List.nil_append] at he
  subst r
  refine ⟨⟨d,o⟩,monoOk.mp hl,?_,ho⟩
  change d.length ≤ _
  simpa [Circuit.size,Nat.add_comm] using hs

end PEqualNP.Outside.L_clb_892

theorem PEqualNP.Outside.L_clb_892 : ∀ (n t : ℕ) (F : (Fin n → Bool) → Bool) (K : (Fin n → Bool) → Prop)
  (D : PEqualNP.CircuitLowerBounds.Circuit) (H : Fin n → PEqualNP.CircuitLowerBounds.Circuit),
  PEqualNP.MetaComplexity.Monotone2 D →
  (∀ y : Fin n → Bool, D.eval (List.ofFn y ++ List.ofFn (fun i : Fin n => !y i)) = F y) →
  (∀ i : Fin n, PEqualNP.MetaComplexity.Monotone2 (H i) ∧ (H i).size ≤ t) →
  (∀ x : Fin n → Bool, K x → ∀ i : Fin n,
    (F (Function.update x i false) = true → (H i).eval (List.ofFn x) = true) ∧
    ((H i).eval (List.ofFn x) = true → F (Function.update x i true) = true)) →
  ∃ M : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 M ∧ M.size ≤ D.size + n * t ∧
    ∀ x : Fin n → Bool, K x → M.eval (List.ofFn x) = F x := by
  open PEqualNP.Outside.L_clb_892 in
    intro n t F K D H hd hD hh bounds
    obtain ⟨M,hm,hs,he⟩ := construct D H hd hh
    refine ⟨M,hm,hs,fun x hx => ?_⟩
    rw [he]
    let v (i : Fin n) := (H i).eval (List.ofFn x)
    let q (i : Fin n) := !x i
    have eqn : D.eval (rails x q) = F x := hD x
    change D.eval (rails x v) = F x
    cases hF : F x with
    | true =>
      apply railsMono D (monoOk.mpr hd) x q v _ (eqn.trans hF)
      intro i hi
      have hxi : x i = false := by simpa [q] using hi
      apply (bounds x hx i).1
      rwa [← hxi,Function.update_eq_self]
    | false =>
      apply Bool.eq_false_iff.mpr
      intro h
      have hvq : leBits v q := by
        intro i hi
        cases hxi : x i with
        | false => simp [q,hxi]
        | true =>
          have ht := (bounds x hx i).2 hi
          have hu : Function.update x i true = x := by rw [← hxi,Function.update_eq_self]
          rw [hu,hF] at ht
          contradiction
      have ht := railsMono D (monoOk.mpr hd) x v q hvq h
      rw [eqn,hF] at ht
      contradiction
