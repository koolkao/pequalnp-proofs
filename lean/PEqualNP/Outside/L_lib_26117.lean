import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26117

abbrev V (d k : ℕ) := Option (Fin d × Fin (k+1))
abbrev R (d k : ℕ) := (Fin d × Fin (k+1)) ⊕ Bool

variable {d k : ℕ}

def blk (f : V d k → ℕ) (i : Fin (d+1)) : List ℕ :=
  if h : i.val = 0 then [f none]
  else List.ofFn fun j : Fin (k+1) => f (some (⟨i.val-1, by omega⟩, j))

theorem blk_zero (f : V d k → ℕ) : blk f 0 = [f none] := by simp [blk]

theorem blk_succ (f : V d k → ℕ) (i : Fin d) :
    blk f i.succ = List.ofFn fun j => f (some (i,j)) := by simp [blk]

def row (f : V d k → ℕ) : R d k → List ℕ
  | .inl (i,j) => ((blk f i.castSucc).map (2 * ·)) ++
      [2 * f (some (i,j+1)), 2 * f (some (i,j)) + 1]
  | .inr b => ((blk f (Fin.last d)).map (2 * ·)) ++ [2 * f none + b.toNat]

noncomputable def idx (a : Type) [Fintype a] (x : a) := ((Fintype.equivFin a) x).val

noncomputable def form (f : V d k → ℕ) :=
  List.ofFn fun t => row f ((Fintype.equivFin (R d k)).symm t)

def value (a : ℕ → Bool) (l : ℕ) := a (l / 2) != (l % 2 == 1)

def mixed (a : ℕ → Bool) (L : List ℕ) := ∃ x ∈ L, ∃ y ∈ L, a x ≠ a y

def good (a : ℕ → Bool) (L : List ℕ) := mixed (value a) L

theorem mixed_map {a : ℕ → Bool} {P L : List ℕ} (h : mixed a P) :
    good a (P.map (2 * ·) ++ L) := by
  obtain ⟨x,hx,y,hy,h⟩ := h
  refine ⟨2*x, by simp [hx], 2*y, by simp [hy], ?_⟩
  simpa [value] using h

theorem posval (a : ℕ → Bool) (x : ℕ) : value a (2*x) = a x := by simp [value]

theorem negval (a : ℕ → Bool) (x : ℕ) : value a (2*x+1) = !(a x) := by
  simp [value, show (2*x+1)/2=x by omega, show (2*x+1) % 2 = 1 by omega]

theorem edge_ok (a : ℕ → Bool) (P : List ℕ) (s t : ℕ) (h : a s = a t) :
    good a (P.map (2 * ·) ++ [2*s,2*t+1]) := by
  exact ⟨2*s, List.mem_append_right _ (List.mem_cons_self ..), 2*t+1,
    List.mem_append_right _ (by simp), by rw [posval, negval, h]; cases a t <;> decide⟩

theorem edge_fail {a : ℕ → Bool} {P : List ℕ} {s t x : ℕ} (hx : x ∈ P)
    (h : ¬ good a (P.map (2 * ·) ++ [2*s,2*t+1])) : a t = !(a x) := by
  by_contra hn
  apply h
  refine ⟨2*x, by simp [hx], 2*t+1, by simp, ?_⟩
  rw [posval, negval]
  cases ht : a t <;> cases hx' : a x <;> simp_all

theorem blk_mem {f : V d k → ℕ} {i : Fin (d+1)} {x} (hx : x ∈ blk f i) :
    (i.val = 0 ∧ x = f none) ∨
    ∃ (p : Fin d) (j : Fin (k+1)), i.val = p.val+1 ∧ x = f (some (p,j)) := by
  unfold blk at hx
  split at hx
  · exact Or.inl ⟨by assumption, by simpa using hx⟩
  · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
    exact Or.inr ⟨_,j,by dsimp; omega,rfl⟩

theorem blk_nonempty (f : V d k → ℕ) (i : Fin (d+1)) : ∃ x, x ∈ blk f i := by
  unfold blk
  split
  · exact ⟨f none,by simp⟩
  · exact ⟨_,List.mem_ofFn.mpr ⟨0,rfl⟩⟩

theorem blk_eq_succ {f : V d k → ℕ} {i : Fin (d+1)} {p : Fin d} (hp : i.val = p.val+1) :
    blk f i = List.ofFn fun j => f (some (p,j)) := by
  have : i = p.succ := Fin.ext hp
  rw [this, blk_succ]

def Private (f : V d k → ℕ) (x : V d k) := ∀ y, f y = f x → y = x

def Fresh (f : V d k → ℕ) := ∀ i : Fin d,
  ∃ u v : Fin (k+1), u ≠ v ∧ Private f (some (i,u)) ∧ Private f (some (i,v))

def Cut (f : V d k → ℕ) := ∃ i : Fin d, ∀ j, Private f (some (i,j))

def FirstAt (f : V d k → ℕ) (y : ℕ) (r : R d k) : Prop :=
  ∃ i j, r = Sum.inl (i,j) ∧ y = f (some (i,j)) ∧
    ∀ (p : Fin d) (q : Fin (k+1)), p.val < i.val → f (some (p,q)) ≠ y

theorem first_row {f : V d k → ℕ} (hf : Fresh f) (X : Finset (R d k))
    (hu : ¬ ∃ a, ∀ r ∈ X, good a (row f r)) {y : ℕ} (hy : y ∈ Finset.univ.image f)
    (hr : y ≠ f none) : ∃ r ∈ X, FirstAt f y r := by
  classical
  obtain ⟨z,_,hz⟩ := Finset.mem_image.mp hy
  cases z with
  | none => exact (hr hz.symm).elim
  | some z =>
    let hit (n : ℕ) := ∃ (i : Fin d) (j : Fin (k+1)), i.val = n ∧ f (some (i,j)) = y
    have hex : ∃ n, hit n := ⟨_,z.1,z.2,rfl,hz⟩
    obtain ⟨i,j,hi,hj⟩ := Nat.find_spec hex
    have early (p : Fin d) (q : Fin (k+1)) (hp : p.val < i.val) : f (some (p,q)) ≠ y :=
      fun e => Nat.find_min hex (hi ▸ hp) ⟨p,q,rfl,e⟩
    choose u v huv hupr hvpr using hf
    let a (x : ℕ) := decide (x = y ∨ ∃ p : Fin d, i.val < p.val ∧ x = f (some (p,u p)))
    have bit (p : Fin d) (q : Fin (k+1)) :
        a (f (some (p,q))) = true ↔ f (some (p,q)) = y ∨ i.val < p.val ∧ q = u p := by
      simp only [a, decide_eq_true_eq]
      constructor
      · rintro (h | ⟨b,hb,e⟩)
        · exact Or.inl h
        · have he := hupr b _ e
          simp only [Option.some.injEq, Prod.mk.injEq] at he
          exact Or.inr ⟨he.1 ▸ hb,he.1 ▸ he.2⟩
      · rintro (h | ⟨h,rfl⟩)
        · exact Or.inl h
        · exact Or.inr ⟨p,h,rfl⟩
    have root : a (f none) = false := by
      simp only [a, decide_eq_false_iff_not, not_or]
      exact ⟨Ne.symm hr, fun ⟨p,_,e⟩ => by simpa using hupr p none e⟩
    have off (p : Fin d) (q : Fin (k+1)) (hp : p.val < i.val) : a (f (some (p,q))) = false := by
      apply Bool.eq_false_iff.mpr
      intro ht
      exact ((bit p q).1 ht).elim (early p q hp) (fun h => by omega)
    have mix (p : Fin d) (hp : i.val ≤ p.val) :
        mixed a (List.ofFn fun q => f (some (p,q))) := by
      have mem (q : Fin (k+1)) : f (some (p,q)) ∈ List.ofFn (fun q => f (some (p,q))) :=
        List.mem_ofFn.mpr ⟨q,rfl⟩
      by_cases eqp : p = i
      · subst p
        have on := (bit i j).2 (Or.inl hj)
        obtain ⟨z,hz'⟩ : ∃ z, f (some (i,z)) ≠ y := by
          by_cases e : f (some (i,u i)) = y
          · refine ⟨v i, fun e' => ?_⟩
            exact huv i (by simpa using (hupr i _ (e'.trans e.symm)).symm)
          · exact ⟨_,e⟩
        refine ⟨_,mem j,_,mem z,?_⟩
        rw [on, ne_comm]
        exact fun e => ((bit i z).1 e).elim hz' (by omega)
      · have hlt : i.val < p.val := by have := Fin.ext_iff.not.mp eqp; omega
        refine ⟨_,mem (u p),_,mem (v p),?_⟩
        rw [(bit p _).2 (Or.inr ⟨hlt,rfl⟩), ne_comm]
        intro e
        rcases (bit p _).1 e with h | h
        · have he := hvpr p _ (hj.trans h.symm)
          simp only [Option.some.injEq, Prod.mk.injEq] at he
          exact eqp he.1.symm
        · exact huv p h.2.symm
    have fail : ∃ r ∈ X, ¬ good a (row f r) := by
      by_contra! h
      exact hu ⟨a,h⟩
    obtain ⟨r,hX,hn⟩ := fail
    refine ⟨r,hX,?_⟩
    cases r with
    | inr b =>
      have e : (Fin.last d).val = (⟨d-1, by omega⟩ : Fin d).val+1 := by simp; omega
      exact (hn (mixed_map (by rw [blk_eq_succ e]; apply mix; simp; omega))).elim
    | inl z =>
      obtain ⟨p,q⟩ := z
      by_cases hp : p.val < i.val
      · exact (hn (edge_ok _ _ _ _ ((off _ _ hp).trans (off _ _ hp).symm))).elim
      by_cases he : i.val < p.val
      · have e : p.castSucc.val = (⟨p.val-1, by omega⟩ : Fin d).val+1 := by simp; omega
        exact (hn (mixed_map (by rw [blk_eq_succ e]; apply mix; simp; omega))).elim
      have e : p = i := Fin.ext (by omega)
      subst p
      obtain ⟨x,hx⟩ := blk_nonempty f i.castSucc
      have h0 : a x = false := by
        rcases blk_mem hx with ⟨_,rfl⟩ | ⟨b,t,hb,rfl⟩
        · exact root
        · exact off b t (by simpa using (show b.val < i.castSucc.val by omega))
      have ht := edge_fail hx hn
      rw [h0] at ht
      exact ⟨i,q,rfl,((bit i q).1 ht).elim Eq.symm (by omega),early⟩

theorem last_ok {a : ℕ → Bool} {P : List ℕ} {x r : ℕ} {b : Bool}
    (hx : x ∈ P) (he : a x ≠ (a r != b)) : good a (P.map (2 * ·) ++ [2*r+b.toNat]) := by
  refine ⟨2*x, by simp [hx], 2*r+b.toNat, by simp, ?_⟩
  rw [posval]
  cases b <;> simpa [posval, negval] using he

theorem count_rows {f : V d k → ℕ} (hf : Fresh f) (hc : Cut f) (X : Finset (R d k))
    (hu : ¬ ∃ a, ∀ r ∈ X, good a (row f r)) : (Finset.univ.image f).card < X.card := by
  classical
  have fails (a : ℕ → Bool) : ∃ r ∈ X, ¬ good a (row f r) := by
    by_contra! h
    exact hu ⟨a,h⟩
  have pos : Sum.inr false ∈ X := by
    obtain ⟨r,hX,hn⟩ := fails (fun _ => false)
    rcases r with ⟨i,j⟩ | b
    · exact (hn (edge_ok _ _ _ _ rfl)).elim
    · cases b
      · exact hX
      · obtain ⟨x,hx⟩ := blk_nonempty f (Fin.last d)
        exact (hn (last_ok hx (by decide : false ≠ (false != true)))).elim
  obtain ⟨m,hm⟩ := hc
  let a (x : ℕ) := decide (x = f none ∨ ∃ (p : Fin d) (q : Fin (k+1)), p.val < m.val ∧ x = f (some (p,q)))
  have root : a (f none) = true := by simp [a]
  have left (p : Fin d) (q : Fin (k+1)) (hp : p.val < m.val) : a (f (some (p,q))) = true :=
    decide_eq_true (Or.inr ⟨p,q,hp,rfl⟩)
  have priv (p : Fin d) (q : Fin (k+1)) (hp : m.val ≤ p.val) (hh : Private f (some (p,q))) :
      a (f (some (p,q))) = false := by
    apply decide_eq_false
    rintro (e | ⟨t,j,ht,e⟩)
    · simpa using hh none e.symm
    · have he := hh _ e.symm
      simp only [Option.some.injEq, Prod.mk.injEq] at he
      exact (by omega : False)
  have hasOff (i : Fin (d+1)) (hi : m.val < i.val) : ∃ x ∈ blk f i, a x = false := by
    let p : Fin d := ⟨i.val-1, by omega⟩
    obtain ⟨u,_,_,hu',_⟩ := hf p
    rw [blk_eq_succ (p := p) (by dsimp [p]; omega)]
    exact ⟨_,List.mem_ofFn.mpr ⟨u,rfl⟩,priv _ _ (by dsimp [p]; omega) hu'⟩
  obtain ⟨extra,hex,hn⟩ := fails a
  have avoid : extra ≠ Sum.inr false ∧ ∀ y, y ≠ f none → ¬ FirstAt f y extra := by
    cases extra with
    | inr b =>
      cases b
      · obtain ⟨x,hx,h0⟩ := hasOff (Fin.last d) m.isLt
        exact (hn (last_ok hx (by simp [h0,root]))).elim
      · exact ⟨by simp, fun _ _ ⟨_,_,h,_⟩ => by cases h⟩
    | inl z =>
      obtain ⟨i,j⟩ := z
      refine ⟨by simp,?_⟩
      intro y hy ⟨p,q,e,ey,early⟩
      cases e
      by_cases hlt : i.val < m.val
      · exact hn (edge_ok _ _ _ _ ((left _ _ hlt).trans (left _ _ hlt).symm))
      by_cases heq : i = m
      · subst i
        exact hn (edge_ok _ _ _ _ ((priv _ _ le_rfl (hm _)).trans (priv _ _ le_rfl (hm _)).symm))
      have hgt : m.val < i.val := by have := Fin.ext_iff.not.mp heq; omega
      obtain ⟨x,hx,h0⟩ := hasOff i.castSucc hgt
      have ht := edge_fail hx hn
      rw [h0] at ht
      rcases of_decide_eq_true ht with eqr | ⟨p,q,hp,eqp⟩
      · exact hy (ey.trans eqr)
      · exact early p q (by omega) (ey.trans eqp).symm
  let D := Finset.univ.image f
  have rep (y : ℕ) (hy : y ∈ D) : ∃ r ∈ X.erase extra,
      (y = f none ∧ r = Sum.inr false) ∨ (y ≠ f none ∧ FirstAt f y r) := by
    by_cases he : y = f none
    · exact ⟨_,Finset.mem_erase.mpr ⟨Ne.symm avoid.1,pos⟩,Or.inl ⟨he,rfl⟩⟩
    · obtain ⟨r,hr,ha⟩ := first_row hf X hu hy he
      exact ⟨r,Finset.mem_erase.mpr ⟨fun e => avoid.2 y he (e ▸ ha),hr⟩,Or.inr ⟨he,ha⟩⟩
  let target : R d k → ℕ := fun r => match r with
    | Sum.inl (p,q) => f (some (p,q))
    | Sum.inr _ => f none
  have hs : D ⊆ (X.erase extra).image target := by
    intro y hy
    obtain ⟨r,hr,h⟩ := rep y hy
    refine Finset.mem_image.mpr ⟨r,hr,?_⟩
    rcases h with ⟨h,rfl⟩ | ⟨_,p,q,rfl,h,_⟩ <;> exact h.symm
  have hh := (Finset.card_le_card hs).trans Finset.card_image_le
  change D.card < X.card
  exact hh.trans_lt (Finset.card_erase_lt_of_mem hex)
def naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
def bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
def minl : List (List ℕ) → Prop := fun F =>
    ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
def varsL : List (List ℕ) → Finset ℕ → Finset ℕ := fun F S =>
    S.biUnion (fun c => (Finset.range ((F.getD c []).length)).image (fun p => (F.getD c []).getD p 0 / 2))
def z0 : List (List ℕ) → Prop := fun F =>
    ∃ X : Finset ℕ, X ⊆ Finset.range F.length ∧ (¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c ∈ X → naeL F A c) ∧
      ∀ Y : Finset ℕ, Y ⊆ X → Y.card ≤ (varsL F Y).card
def mg : ℕ → ℕ → ℕ → List (List ℕ) → List (List ℕ) := fun u v s F =>
    F.map (fun C => C.map (fun l => if l / 2 = v then 2 * u + (l % 2 + s) % 2 else l))
def gt : ℕ → List (List ℕ) → Prop := fun T =>
    Nat.rec (motive := fun _ => List (List ℕ) → Prop) (fun F => z0 F)
      (fun _ ih F => z0 F ∨ ∃ u v : ℕ, u ≠ v ∧ ih (mg u v 0 F) ∧ ih (mg u v 1 F)) T

theorem idx_inj {α : Type} [Fintype α] : Function.Injective (idx α) :=
  fun _ _ e => (Fintype.equivFin α).injective (Fin.ext e)

theorem idx_lt {α : Type} [Fintype α] (x : α) : idx α x < Fintype.card α :=
  ((Fintype.equivFin α) x).isLt

theorem idx_surj {α : Type} [Fintype α] {n : ℕ} (hn : n < Fintype.card α) :
    ∃ x, idx α x = n := ⟨(Fintype.equivFin α).symm ⟨n,hn⟩, by simp [idx]⟩

theorem form_len (f : V d k → ℕ) : (form f).length = Fintype.card (R d k) := by simp [form]

theorem get_row (f : V d k → ℕ) (r : R d k) : (form f).getD (idx _ r) [] = row f r := by
  rw [List.getD_eq_getElem _ _ (by rw [form_len]; apply idx_lt)]
  simp only [form,List.getElem_ofFn,idx]
  exact congrArg (row f) ((Fintype.equivFin (R d k)).symm_apply_apply r)

theorem good_iff (F : List (List ℕ)) (a : ℕ → Bool) (c : ℕ) :
    naeL F a c ↔ good a (F.getD c []) := by
  constructor
  · rintro ⟨p,hp,q,hq,h⟩
    rw [List.getD_eq_getElem _ _ hp,List.getD_eq_getElem _ _ hq] at h
    exact ⟨_,List.getElem_mem hp,_,List.getElem_mem hq,h⟩
  · rintro ⟨x,hx,y,hy,h⟩
    obtain ⟨p,hp,rfl⟩ := List.mem_iff_getElem.mp hx
    obtain ⟨q,hq,rfl⟩ := List.mem_iff_getElem.mp hy
    exact ⟨p,hp,q,hq,by rwa [List.getD_eq_getElem _ _ hp,List.getD_eq_getElem _ _ hq]⟩

theorem in_row {f : V d k → ℕ} {r : R d k} {l : ℕ} (hl : l ∈ row f r) :
    ∃ x, f x = l / 2 := by
  have hblk (i : Fin (d+1)) (x : ℕ) (hx : x ∈ blk f i) : ∃ v, f v = x := by
    rcases blk_mem hx with ⟨_,rfl⟩ | ⟨p,q,_,rfl⟩ <;> exact ⟨_,rfl⟩
  rcases r with ⟨i,j⟩ | b
  · simp only [row,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with ⟨x,hx,rfl⟩ | rfl | rfl
    · simpa using hblk _ _ hx
    · exact ⟨some (i,j+1),by omega⟩
    · exact ⟨some (i,j),by omega⟩
  · simp only [row,List.mem_append,List.mem_map,List.mem_singleton] at hl
    rcases hl with ⟨x,hx,rfl⟩ | rfl
    · simpa using hblk _ _ hx
    · exact ⟨none,by cases b <;> dsimp <;> omega⟩

theorem no_zero {f : V d k → ℕ} (hf : Fresh f) (hc : Cut f) : ¬ z0 (form f) := by
  classical
  rintro ⟨S,hs,hu,hall⟩
  let X := Finset.univ.filter fun r : R d k => idx _ r ∈ S
  have cover (c) (hm : c ∈ S) : ∃ r ∈ X, idx _ r = c := by
    have ht := Finset.mem_range.mp (hs hm)
    rw [form_len] at ht
    obtain ⟨r,hr⟩ := idx_surj ht
    exact ⟨r,by simpa [X,hr] using hm,hr⟩
  have uns : ¬ ∃ a, ∀ r ∈ X, good a (row f r) := by
    rintro ⟨a,ha⟩
    apply hu
    refine ⟨a,fun c hm => ?_⟩
    obtain ⟨r,hr,rfl⟩ := cover c hm
    rw [good_iff,get_row]
    exact ha _ hr
  have hh := count_rows hf hc X uns
  have hcard : X.card ≤ S.card := Finset.card_le_card_of_injOn (idx (R d k))
    (fun _ h => (Finset.mem_filter.mp h).2) idx_inj.injOn
  have sub : varsL (form f) S ⊆ Finset.univ.image f := by
    intro v hv
    obtain ⟨c,hm,hv⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨r,_,rfl⟩ := cover c hm
    rw [get_row] at hv
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hv
    have hl := Finset.mem_range.mp hp
    rw [List.getD_eq_getElem _ _ hl]
    obtain ⟨x,hx⟩ := in_row (List.getElem_mem hl)
    exact Finset.mem_image.mpr ⟨x,Finset.mem_univ _,hx⟩
  exact (Nat.not_le_of_lt hh) (hcard.trans ((hall S Finset.Subset.rfl).trans (Finset.card_le_card sub)))

theorem blk_comp (f : V d k → ℕ) (g : ℕ → ℕ) (i : Fin (d+1)) :
    blk (g ∘ f) i = (blk f i).map g := by
  unfold blk
  split <;> simp [List.map_ofFn,Function.comp_def]

def joinName (u v x : ℕ) := if x = v then u else x

theorem mg_form (f : V d k → ℕ) (u v : ℕ) :
    mg u v 0 (form f) = form (joinName u v ∘ f) := by
  let L (l : ℕ) := if l / 2 = v then 2*u+(l % 2+0) % 2 else l
  have code (x b : ℕ) (hb : b < 2) : L (2*x+b) = 2*joinName u v x+b := by
    simp only [L, joinName, show (2*x+b)/2 = x by omega]
    split <;> omega
  have cp (x : ℕ) : L (2*x) = 2*joinName u v x := by simpa using code x 0 (by decide)
  have cr (r : R d k) : (row f r).map L = row (joinName u v ∘ f) r := by
    rcases r with ⟨i,j⟩ | b
    · simp only [row,blk_comp]
      simp [List.map_map,Function.comp_def,cp,code]
    · simp only [row,blk_comp]
      simp [List.map_map,Function.comp_def,cp,code _ _ (by cases b <;> decide : b.toNat < 2)]
  change (form f).map (List.map L) = _
  simp [form,List.map_ofFn,Function.comp_def,cr]

theorem miss {α : Type} [Fintype α] (S : Finset α) (h : S.card < Fintype.card α) : ∃ x, x ∉ S := by
  classical
  by_contra! ha
  have he : S = Finset.univ := Finset.eq_univ_of_forall ha
  simp [he] at h

theorem fresh_cut {f : V d k → ℕ} (S : Finset (V d k)) (hS : ∀ x ∉ S, Private f x)
    (hd : S.card < d) (hk : S.card < k) : Fresh f ∧ Cut f := by
  classical
  let col : V d k → Fin (k+1) := fun x => x.elim 0 Prod.snd
  let lev : V d k → Fin d := fun x => x.elim ⟨0,by omega⟩ Prod.fst
  have hcol : (S.image col).card ≤ S.card := Finset.card_image_le
  obtain ⟨u,hu⟩ := miss (S.image col) (by simp; omega)
  obtain ⟨v,hv⟩ := miss (insert u (S.image col)) (by simp [Finset.card_insert_of_notMem hu]; omega)
  have hp (i : Fin d) (j : Fin (k+1)) (hj : j ∉ S.image col) : Private f (some (i,j)) :=
    hS _ fun h => hj (Finset.mem_image_of_mem col h)
  obtain ⟨i,hi⟩ := miss (S.image lev) (by simpa using (Finset.card_image_le.trans_lt hd))
  exact ⟨fun i => ⟨u,v,fun e => hv (by simp [e]),hp i u hu,hp i v
    (fun h => hv (Finset.mem_insert_of_mem h))⟩,
    ⟨i,fun j => hS _ fun h => hi (Finset.mem_image_of_mem lev h)⟩⟩

theorem hard (t : ℕ) (f : V d k → ℕ) (S : Finset (V d k)) (hS : ∀ x ∉ S, Private f x)
    (hd : S.card+2*t < d) (hk : S.card+2*t < k) : ¬ gt t (form f) := by
  classical
  obtain ⟨hf,hc⟩ := fresh_cut S hS (by omega) (by omega)
  have hn := no_zero hf hc
  induction t generalizing f S with
  | zero => exact hn
  | succ t ih =>
    rintro (h | ⟨u,v,_,h,_⟩)
    · exact hn h
    rw [mg_form] at h
    let S' := insert (Function.invFun f u) (insert (Function.invFun f v) S)
    have hs' : S'.card ≤ S.card + 2 := by
      dsimp [S']
      have h₁ := Finset.card_insert_le (Function.invFun f u) (insert (Function.invFun f v) S)
      have h₂ := Finset.card_insert_le (Function.invFun f v) S
      omega
    have hh : ∀ x ∉ S', Private (joinName u v ∘ f) x := by
      intro x hx
      simp only [S',Finset.mem_insert,not_or] at hx
      have priv := hS _ hx.2.2
      have neq (w : ℕ) (hw : x ≠ Function.invFun f w) : f x ≠ w := by
        rintro rfl
        exact hw (priv _ Function.apply_invFun_apply).symm
      have h1 := neq u hx.1
      have h2 := neq v hx.2.1
      intro y he
      simp only [Function.comp_apply,joinName,h2, ↓reduceIte] at he
      split at he
      · exact (h1 he.symm).elim
      · exact priv _ he
    have hd' : S'.card + 2*t < d := by omega
    have hk' : S'.card + 2*t < k := by omega
    obtain ⟨hf',hc'⟩ := fresh_cut S' hh (by omega) (by omega)
    exact ih _ _ hh hd' hk' hf' hc' (no_zero hf' hc') h

theorem cycle_prop {P : Fin (k+1) → Prop} (h : ∀ j, P j → P (j+1)) {s} (hs : P s) :
    ∀ j, P j := by
  have go (j : Fin (k+1)) : P (s + j) := by
    induction j using Fin.induction with
    | zero => simpa using hs
    | succ i ih =>
      have e : i.succ = i.castSucc + 1 := by simp
      simpa only [e,← add_assoc] using h _ ih
  intro j
  simpa using go (j-s)

def Mono (a : ℕ → Bool) (P : List ℕ) := ∃ b, ∀ x ∈ P, a x = b

theorem mono_step {f : V d k → ℕ} {a : ℕ → Bool} (i : Fin d)
    (ha : ∀ j, good a (row f (Sum.inl (i,j)))) (hp : Mono a (blk f i.castSucc)) :
    Mono a (blk f i.succ) := by
  classical
  obtain ⟨b,hb⟩ := hp
  let g (j : Fin (k+1)) := a (f (some (i,j)))
  have step (j : Fin (k+1)) (ht : g j ≠ b) : g (j+1) ≠ b := by
    intro hs
    obtain ⟨x,hx,y,hy,hne⟩ := ha j
    have const (l : ℕ) (hl : l ∈ row f (Sum.inl (i,j))) : value a l = b := by
      simp only [row,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at hl
      rcases hl with ⟨z,hz,rfl⟩ | rfl | rfl
      · exact (posval _ _).trans (hb _ hz)
      · exact (posval _ _).trans hs
      · rw [negval]
        change (!(g j)) = b
        cases h : g j <;> cases b <;> simp_all
    exact hne ((const x hx).trans (const y hy).symm)
  rw [blk_succ]
  by_cases hall : ∀ j, g j = b
  · exact ⟨b,fun x hx => by obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx; exact hall j⟩
  · push Not at hall
    obtain ⟨s,hs⟩ := hall
    refine ⟨!b,fun x hx => ?_⟩
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
    have hn := cycle_prop step hs j
    change g j = !b
    cases hh : g j <;> cases b <;> simp_all

theorem family_bad (f : V d k → ℕ) : bad (form f) := by
  rintro ⟨a,ha⟩
  have allgood (r : R d k) : good a (row f r) := by
    have hh := (good_iff _ _ _).mp (ha (idx _ r) (by rw [form_len]; apply idx_lt))
    simpa only [get_row] using hh
  have mono (i : Fin (d+1)) : Mono a (blk f i) := by
    induction i using Fin.induction with
    | zero => exact ⟨a (f none),by simp [blk_zero]⟩
    | succ i ih => exact mono_step i (fun j => allgood _) ih
  obtain ⟨b,hb⟩ := mono (Fin.last d)
  let s := a (f none) != b
  obtain ⟨x,hx,y,hy,hne⟩ := allgood (Sum.inr s)
  have const (l : ℕ) (hl : l ∈ row f (Sum.inr s)) : value a l = b := by
    simp only [row,List.mem_append,List.mem_map,List.mem_singleton] at hl
    rcases hl with ⟨z,hz,rfl⟩ | rfl
    · exact (posval _ _).trans (hb _ hz)
    · dsimp [s]
      cases h : a (f none) <;> cases b <;> simp [posval,negval,h]
  exact hne ((const x hx).trans (const y hy).symm)

theorem card_vars (d k : ℕ) : Fintype.card (V d k) = d*(k+1)+1 := by simp [V]

theorem card_rows (d k : ℕ) : Fintype.card (R d k) = d*(k+1)+2 := by simp [R]

theorem family_min {f : V d k → ℕ} (hinj : Function.Injective f) (hf : Fresh f) (hc : Cut f) :
    minl (form f) := by
  classical
  intro c hlt
  rw [form_len] at hlt
  obtain ⟨r,rfl⟩ := idx_surj hlt
  let X := (Finset.univ : Finset (R d k)).erase r
  have sat : ∃ a, ∀ t ∈ X, good a (row f t) := by
    by_contra hn
    have hh := count_rows hf hc X hn
    simp [X,Finset.card_image_of_injective _ hinj,Finset.card_erase_of_mem] at hh
  obtain ⟨a,ha⟩ := sat
  refine ⟨a,fun j hj hjne => ?_⟩
  rw [form_len] at hj
  obtain ⟨t,rfl⟩ := idx_surj hj
  rw [good_iff,get_row]
  exact ha _ (Finset.mem_erase.mpr ⟨fun e => hjne (by rw [e]),Finset.mem_univ _⟩)

theorem blk_nodup {f : V d k → ℕ} (hf : Function.Injective f) (i : Fin (d+1)) : (blk f i).Nodup := by
  unfold blk
  split
  · simp
  · apply List.nodup_ofFn.mpr
    intro a b e
    simpa using hf e

theorem edge_dist {f : V d k → ℕ} (hf : Function.Injective f) (i : Fin d) (j : Fin (k+1))
    {x : ℕ} (hx : x ∈ blk f i.castSucc) : x ≠ f (some (i,j)) := by
  intro he
  rcases blk_mem hx with ⟨_,rfl⟩ | ⟨p,q,hp,rfl⟩
  · simpa using hf he
  · have heq := hf he
    simp only [Option.some.injEq,Prod.mk.injEq] at heq
    have ht := congrArg Fin.val heq.1
    simp only [Fin.val_castSucc] at hp
    omega

theorem nodup_vars {f : V d k → ℕ} (hf : Function.Injective f) (hd : 0 < d) (hk : 0 < k)
    (r : R d k) : ((row f r).map (· / 2)).Nodup := by
  have map_pos (L : List ℕ) : (L.map (2 * ·)).map (· / 2) = L := by simp [List.map_map,Function.comp_def]
  rcases r with ⟨i,j⟩ | b
  · have hj : j+1 ≠ j := by
      intro heq
      have e : (1 : Fin (k+1)) = 0 := add_left_cancel (a := j) (by simpa using heq)
      cases k with
      | zero => omega
      | succ k => have h := congrArg Fin.val e; simp at h
    simp only [row,List.map_append,map_pos,List.map_cons,List.map_nil,
      show 2*f (some (i,j+1))/2 = f (some (i,j+1)) by omega,
      show (2*f (some (i,j))+1)/2 = f (some (i,j)) by omega]
    apply List.nodup_append.mpr
    refine ⟨blk_nodup hf _,?_,?_⟩
    · simp
      intro e
      exact hj (Prod.mk.inj (Option.some.inj (hf e))).2
    · intro x hx y hy
      rcases List.mem_cons.mp hy with rfl | h
      · exact edge_dist hf i _ hx
      · obtain rfl := List.mem_singleton.mp h
        exact edge_dist hf i _ hx
  · have hb : (2*f none + b.toNat)/2 = f none := by cases b <;> dsimp <;> omega
    simp only [row,List.map_append,map_pos,List.map_cons,List.map_nil,hb]
    refine List.nodup_append.mpr ⟨blk_nodup hf _,by simp,?_⟩
    intro x hx y hy
    obtain rfl := List.mem_singleton.mp hy
    rcases blk_mem hx with ⟨h,_⟩ | ⟨p,q,_,rfl⟩
    · simp at h; omega
    · exact fun e => by simpa using hf e

theorem shape {d k : ℕ} (hd : 0 < d) (hk : 0 < k) (c : ℕ)
    (hc : c < (form (idx (V d k))).length) :
    2 ≤ ((form (idx (V d k))).getD c []).length ∧
    ∀ p, p < ((form (idx (V d k))).getD c []).length →
    ((form (idx (V d k))).getD c []).getD p 0 / 2 < Fintype.card (V d k) ∧
    ∀ q, q < p → ((form (idx (V d k))).getD c []).getD q 0 / 2 ≠
      ((form (idx (V d k))).getD c []).getD p 0 / 2 := by
  rw [form_len] at hc
  obtain ⟨r,rfl⟩ := idx_surj hc
  rw [get_row]
  let f := idx (V d k)
  constructor
  · rcases r with ⟨i,j⟩ | b
    · simp [row]
    · obtain ⟨x,hx⟩ := blk_nonempty f (Fin.last d)
      have hl := List.length_pos_of_mem hx
      change 2 ≤ (row f (Sum.inr b)).length
      simp only [row,List.length_append,List.length_map,List.length_singleton]
      omega
  · intro p hp
    rw [List.getD_eq_getElem _ _ hp]
    obtain ⟨x,hx⟩ := in_row (List.getElem_mem hp)
    refine ⟨hx ▸ idx_lt x,?_⟩
    intro q hq heq
    rw [List.getD_eq_getElem _ _ (by omega)] at heq
    have nod := nodup_vars (f := f) idx_inj hd hk r
    have hlp : p < ((row f r).map (· / 2)).length := by simpa using hp
    have hlq : q < ((row f r).map (· / 2)).length := by omega
    have eqn := (nod.getElem_inj_iff (hi := hlq) (hj := hlp)).mp (by simpa only [List.getElem_map] using heq)
    omega

theorem occurs (d k : ℕ) (v : ℕ) (hv : v < Fintype.card (V d k)) :
    ∃ c < (form (idx (V d k))).length, ∃ p < ((form (idx (V d k))).getD c []).length,
      ((form (idx (V d k))).getD c []).getD p 0 / 2 = v := by
  let f := idx (V d k)
  obtain ⟨x,rfl⟩ := idx_surj hv
  obtain ⟨r,l,hl,he⟩ : ∃ (r : R d k) (l : ℕ), l ∈ row f r ∧ l / 2 = f x := by
    cases x with
    | none => exact ⟨Sum.inr false,2*f none,by simp [row],by omega⟩
    | some z => exact ⟨Sum.inl z,2*f (some z)+1,by simp [row],by omega⟩
  obtain ⟨p,hp,hpl⟩ := List.mem_iff_getElem.mp hl
  refine ⟨idx _ r,by rw [form_len]; apply idx_lt,p,by rwa [get_row],?_⟩
  rw [get_row,List.getD_eq_getElem _ _ hp,hpl]
  exact he

end PEqualNP.Outside.L_lib_26117

theorem PEqualNP.Outside.L_lib_26117 : ∀ T : ℕ, ∃ (Cl : List (List ℕ)) (n : ℕ),
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  let minl : List (List ℕ) → Prop := fun F =>
    ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
  let varsL : List (List ℕ) → Finset ℕ → Finset ℕ := fun F S =>
    S.biUnion (fun c => (Finset.range ((F.getD c []).length)).image (fun p => (F.getD c []).getD p 0 / 2))
  let z0 : List (List ℕ) → Prop := fun F =>
    ∃ X : Finset ℕ, X ⊆ Finset.range F.length ∧ (¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c ∈ X → naeL F A c) ∧
      ∀ Y : Finset ℕ, Y ⊆ X → Y.card ≤ (varsL F Y).card
  let mg : ℕ → ℕ → ℕ → List (List ℕ) → List (List ℕ) := fun u v s F =>
    F.map (fun C => C.map (fun l => if l / 2 = v then 2 * u + (l % 2 + s) % 2 else l))
  let gt : ℕ → List (List ℕ) → Prop := fun T =>
    Nat.rec (motive := fun _ => List (List ℕ) → Prop) (fun F => z0 F)
      (fun _ ih F => z0 F ∨ ∃ u v : ℕ, u ≠ v ∧ ih (mg u v 0 F) ∧ ih (mg u v 1 F)) T
  (∀ c : ℕ, c < Cl.length → (2 ≤ (Cl.getD c []).length ∧
     (∀ p : ℕ, p < (Cl.getD c []).length → ((Cl.getD c []).getD p 0 / 2 < n ∧
        (∀ q : ℕ, q < p → (Cl.getD c []).getD q 0 / 2 ≠ (Cl.getD c []).getD p 0 / 2))))) ∧
  (∀ v : ℕ, v < n → ∃ c : ℕ, c < Cl.length ∧ ∃ p : ℕ, p < (Cl.getD c []).length ∧ (Cl.getD c []).getD p 0 / 2 = v) ∧
  bad Cl ∧ minl Cl ∧ Cl.length = n + 1 ∧
  ¬ gt T Cl := by
  intro T
  let d := 2*T+1
  let k := 2*T+1
  let f := L_lib_26117.idx (L_lib_26117.V d k)
  have h0 : 0 < d := by dsimp [d]; omega
  have h1 : 0 < k := by dsimp [k]; omega
  have priv : ∀ x ∉ (∅ : Finset (L_lib_26117.V d k)), L_lib_26117.Private f x :=
    fun _ _ _ h => L_lib_26117.idx_inj h
  obtain ⟨hf,hc⟩ := L_lib_26117.fresh_cut ∅ priv (by simpa using h0) (by simpa using h1)
  refine ⟨L_lib_26117.form f,Fintype.card (L_lib_26117.V d k),L_lib_26117.shape h0 h1,
    L_lib_26117.occurs d k,L_lib_26117.family_bad f,L_lib_26117.family_min L_lib_26117.idx_inj hf hc,
    ?_,L_lib_26117.hard T f ∅ priv (by simp [d]) (by simp [k])⟩
  rw [L_lib_26117.form_len,L_lib_26117.card_vars,L_lib_26117.card_rows]
