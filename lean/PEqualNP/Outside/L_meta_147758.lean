import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147758

section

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

theorem bop_idem : ∀ a q : Bool, bop a q q = q := by decide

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
      refine ⟨e :: L', ⟨⟨hR.1, hV.2.1, hsrc _ hV.2.2.1, hsrc _ hV.2.2.2⟩, ?_, ?_⟩, by simp; omega, ?_, ?_⟩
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

theorem valid_erase (B : List Ent) (w : Ent) : ∀ A : List Ent, Valid (A ++ w :: B) →
    (∀ e ∈ A, ¬ Reads e w.1) → Valid (A ++ B) := by
  intro A
  induction A with
  | nil => intro h _; exact h.1
  | cons e A ih =>
    intro h hn
    have src (u : Fn) (hu : Src (A ++ w :: B) u) (hne : u ≠ w.1) : Src (A ++ B) u := by
      rcases hu with ht | ⟨d, hd, eq⟩
      · exact Or.inl ht
      · simp only [List.mem_append, List.mem_cons] at hd
        rcases hd with hd | rfl | hd
        · exact Or.inr ⟨d, List.mem_append_left _ hd, eq⟩
        · exact False.elim (hne eq.symm)
        · exact Or.inr ⟨d, List.mem_append_right _ hd, eq⟩
    exact ⟨ih h.1 (fun d hd => hn d (List.mem_cons_of_mem _ hd)), h.2.1,
      src _ h.2.2.1 (fun he => hn e List.mem_cons_self (Or.inl he)),
      src _ h.2.2.2 (fun he => hn e List.mem_cons_self (Or.inr he))⟩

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

theorem agree_chain {L : List Ent} (hv : Valid L) {x : ℕ} {y z : ℕ → Bool}
    (ha : Away x y z) (h : ∀ e ∈ L, Reads e (Proj x) → e.1 y = e.1 z) :
    ∀ e ∈ L, e.1 y = e.1 z := by
  apply chain (fun f => f y = f z) (fun a u v hu hv => congrArg₂ (bop a) hu hv) L hv
  intro e he
  by_cases hr : Reads e (Proj x)
  · exact Or.inl (h e he hr)
  · exact Or.inr ⟨fun ht => agree_triv ha ht (fun h => hr (Or.inl h)),
      fun ht => agree_triv ha ht (fun h => hr (Or.inr h))⟩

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

theorem essential {n} {E : Fin n → Fin n → Prop} {f : Fn} (hf : PT E f)
    (hi : ∀ a, ¬ E a a)
    {a : Fin n} (h4 : ∀ r, a ≠ r → ¬ E a r → ∃ p, E a p ∧ p ≠ r ∧ ¬ E r p)
    {r : Fin n} (hne : a ≠ r) :
    ∃ y z, Away a y z ∧ y r = true ∧ z r = true ∧ f y = false ∧ f z = true := by
  by_cases h : E a r
  · exact ⟨pt r, pr a r, pair_away _ _, by simp [pt], by simp [pr], hf.2.1 r,
      (hf.2.2 a r hne).2 h⟩
  · obtain ⟨p,hp,hpr,hrp⟩ := h4 r hne h
    have hap : a ≠ p := by
      rintro rfl
      exact hi a hp
    let z (i : ℕ) := decide (i = a.val ∨ i = r.val ∨ i = p.val)
    refine ⟨pr r p,z,?_,by simp [pr],by simp [z],?_,hf.1 (pr a p) z ?_ ((hf.2.2 a p hap).2 hp)⟩
    · intro i hi
      simp [pr,z,hi]
    · cases hval : f (pr r p)
      · rfl
      · exact False.elim (hrp ((hf.2.2 r p hpr.symm).1 hval))
    · intro i hi
      rcases of_decide_eq_true hi with h | h <;> simp [z,h]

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

def Tight (f : Fn) (L : List Ent) : Prop := ∀ M, Sol f M → L.length ≤ M.length

theorem used {L : List Ent} {c d : Ent} (ht : Tight c.1 L)
    (hv : Valid L) (hc : c ∈ L) (hd : d ∈ L) (hn : d ≠ c) :
    ∃ e ∈ L, Reads e d.1 := by
  obtain ⟨A,B,rfl⟩ := mem_split hd
  by_contra h
  have hV := valid_erase B d A hv (fun e he hr => h ⟨e,List.mem_append_left _ he,hr⟩)
  have hm : c ∈ A ++ B := by
    simpa only [List.mem_append,List.mem_cons,hn.symm, false_or] using hc
  have := ht (A ++ B) ⟨hV,Or.inr ⟨c,hm,rfl⟩⟩
  simp at this

theorem minimum_red {f : Fn} (hnt : ¬ Triv f) {M : List Ent} (hM : Sol f M) :
    ∃ L : List Ent, Red L ∧ L.length ≤ M.length ∧ Tight f L ∧ ∃ c ∈ L, c.1 = f := by
  classical
  let P (n : ℕ) := ∃ L : List Ent, Sol f L ∧ L.length = n
  have hex : ∃ n, P n := ⟨M.length,M,hM,rfl⟩
  obtain ⟨A,hA,hlen⟩ := Nat.find_spec hex
  have least : Tight f A := fun B hB => hlen ▸ Nat.find_min' hex ⟨B,hB,rfl⟩
  obtain ⟨L,hR,hl,hcov,_⟩ := pruneE A hA.1
  rcases hA.2 with hx | ⟨e,he,rfl⟩
  · exact False.elim (hnt hx)
  rcases hcov e he with hx | ⟨d,hd,eq⟩
  · exact False.elim (hnt hx)
  exact ⟨L,hR,hl.trans (least M hM),fun B hB => hl.trans (least B hB),d,hd,eq⟩

def Single {n : ℕ} (a : Fin n) (u : Fn) : Prop :=
  u (pt a) = true ∧ ∀ r : Fin n, r ≠ a → u (pt r) = false

def Multi (L : List Ent) (u : Fn) : Prop :=
  ∃ d ∈ L, ∃ e ∈ L, d ≠ e ∧ Reads d u ∧ Reads e u

def Marked {n} (L : List Ent) (a : Fin n) : Prop :=
  ∃ u, (u = Proj a ∨ ∃ e ∈ L, e.1 = u) ∧ Single a u ∧ Multi L u

def Stopped {n} (E : Fin n → Fin n → Prop) (L : List Ent) (a : Fin n) : Prop :=
  (∃ g, Src L g ∧ g (fun _ => false) = false ∧ ∀ p, E a p → g (pt p) = true) ∧
  ∀ v, Src L v → v (fun _ => false) = false → v (pt a) = true → Single a v

theorem walk {n} {E : Fin n → Fin n → Prop} {L : List Ent} {c : Ent} {a : Fin n}
    (hr : Red L) (hc : c ∈ L) (hf : PT E c.1)
    (hi : ∀ b, ¬ E b b) (hn : ∃ p, E a p)
    (h4 : ∀ r, a ≠ r → ¬ E a r → ∃ p, E a p ∧ p ≠ r ∧ ¬ E r p) :
    Marked L a ∨ Stopped E L a := by
  classical
  let leftOver (D : Finset Fn) := L.toFinset.filter fun e => e.1 ∉ D
  have go (k : ℕ) (D : Finset Fn) (u : Fn) (hk : (leftOver D).card = k)
      (ha : Proj a ∈ D) (hu : u ∈ D) (hs : ∀ f ∈ D, Single a f)
      (hw : u = Proj a ∨ ∃ e ∈ L, e.1 = u)
      (hfront : ∀ e ∈ L, e.1 ∉ D → ∀ v ∈ D, Reads e v → v = u) :
      Marked L a ∨ Stopped E L a := by
    induction k using Nat.strong_induction_on generalizing D u with
    | ind k ih =>
      by_cases hm : Multi L u
      · exact Or.inl ⟨u,hw,hs u hu,hm⟩
      have hcout : c.1 ∉ D := by
        intro h
        have hh := (hs _ h).1
        rw [hf.2.1] at hh
        contradiction
      let P (e : Ent) := e.1 ∉ D ∧ Reads e u
      have hex : ∃ e ∈ L, P e := by
        by_contra hh
        obtain ⟨p,hp⟩ := hn
        have hap : a ≠ p := by rintro rfl; exact hi a hp
        have he := cut_agree hr.1 ha (pair_away a p) (by
          intro e he ho v hv hv'
          exact False.elim (hh ⟨e,he,ho,hfront e he ho v hv hv' ▸ hv'⟩))
          c.1 (Or.inr ⟨c,hc,rfl⟩) hcout
        rw [hf.2.1, (hf.2.2 a p hap).2 hp] at he
        contradiction
      obtain ⟨A,w,B,hL,⟨hout,hread⟩,hold⟩ := oldest P L hex
      have hwL : w ∈ L := by rw [hL]; simp
      have sub (d : Ent) (hd : d ∈ B) : d ∈ L := by
        rw [hL]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hd)
      have unique (e : Ent) (he : e ∈ L) (h : Reads e u) : e = w := by
        by_contra hd
        exact hm ⟨e,he,w,hwL,hd,h,hread⟩
      have onlyW (e : Ent) (he : e ∈ L) (ho : e.1 ∉ D) (v : Fn) (hv : v ∈ D)
          (h : Reads e v) : e = w := unique e he (hfront e he ho v hv h ▸ h)
      have blocked {y z} (haway : Away a y z) (heq : w.1 y = w.1 z) :
          ∀ v, Src L v → v ∉ D → v y = v z :=
        cut_agree hr.1 ha haway (fun e he ho v hv h => onlyW e he ho v hv h ▸ heq)
      have valid : Valid (A ++ w :: B) := hL ▸ hr.1
      obtain ⟨hval,hleft,hright⟩ := valid_mid A w B valid
      obtain ⟨g,hg,hrg,eq⟩ : ∃ g, Src B g ∧ Reads w g ∧
          w.1 = fun y => bop w.2.2.2 (u y) (g y) := by
        rcases hread with h | h
        · exact ⟨_,hright,Or.inr rfl,by rw [hval,h]⟩
        · exact ⟨_,hleft,Or.inl rfl,by rw [hval,h]; funext y; exact bop_comm _ _ _⟩
      have hgOut : g ∉ D := by
        intro h
        have hgu := hfront w hwL hout g h hrg
        have he : w.1 = u := by rw [eq,hgu]; funext y; exact bop_idem _ _
        exact hout (he ▸ hu)
      have independent {y z} (haway : Away a y z) : g y = g z := by
        apply cut_agree (valid_append A (w :: B) valid).1 ha haway _ g hg hgOut
        intro e he ho v hv h
        exact False.elim (hold e he ⟨ho,hfront e (sub e he) ho v hv h ▸ h⟩)
      have hgL : Src L g := by
        rcases hg with ht | ⟨e,he,rfl⟩
        · exact Or.inl ht
        · exact Or.inr ⟨e,sub e he,rfl⟩
      have mg : Mono g := by
        rcases hgL with ht | ⟨e,he,rfl⟩
        · exact triv_mono ht
        · exact mono_ent hr.1 he
      cases hop : w.2.2.2
      · have eqOr : w.1 = fun y => u y || g y := by rw [eq,hop]; rfl
        have sw : Single a w.1 := by
          refine ⟨by simp [eqOr,(hs u hu).1],?_⟩
          intro r hra
          cases hgpt : g (pt r)
          · simp [eqOr,hgpt,(hs u hu).2 r hra]
          · obtain ⟨y,z,haway,hy,hz,hfy,hfz⟩ := essential hf hi h4 hra.symm
            have on (t : ℕ → Bool) (ht : t r = true) : g t = true :=
              mg (pt r) t (fun i hi => of_decide_eq_true hi ▸ ht) hgpt
            have hh := blocked haway (by simp [eqOr,on y hy,on z hz]) c.1
              (Or.inr ⟨c,hc,rfl⟩) hcout
            rw [hfy,hfz] at hh
            contradiction
        let D' := insert w.1 D
        have hlt : (leftOver D').card < k := by
          rw [← hk]
          apply Finset.card_lt_card
          refine (Finset.ssubset_iff_of_subset ?_).2 ?_
          · intro e he
            obtain ⟨hm,ho⟩ := Finset.mem_filter.mp he
            exact Finset.mem_filter.mpr ⟨hm,fun h => ho (Finset.mem_insert_of_mem h)⟩
          · exact ⟨w,by simp [leftOver,hwL,hout],by simp [leftOver,D']⟩
        apply ih _ hlt D' w.1 rfl (Finset.mem_insert_of_mem ha) (Finset.mem_insert_self _ _)
        · intro f h
          rcases Finset.mem_insert.mp h with rfl | h
          · exact sw
          · exact hs _ h
        · exact Or.inr ⟨w,hwL,rfl⟩
        · intro e he ho v hv h
          rcases Finset.mem_insert.mp hv with h' | h'
          · exact h'
          · have hh := onlyW e he (fun hm => ho (Finset.mem_insert_of_mem hm)) v h' h
            exact False.elim (ho (hh ▸ Finset.mem_insert_self _ _))
      · have eqAnd : w.1 = fun y => u y && g y := by rw [eq,hop]; rfl
        have gz : g (fun _ => false) = false := by
          cases h : g (fun _ => false)
          · rfl
          · have on (y : ℕ → Bool) : g y = true := mg _ y (by simp) h
            have hh : w.1 = u := by funext y; simp [eqAnd,on]
            exact False.elim (hout (hh ▸ hu))
        have away0 : Away a (pt a) (fun _ => false) := by intro i hi; simp [pt,hi]
        have ga := (independent away0).trans gz
        refine Or.inr ⟨⟨g,hgL,gz,?_⟩,?_⟩
        · intro p hp
          have hap : a ≠ p := by rintro rfl; exact hi a hp
          cases h : g (pt p)
          · have hpair := (independent (pair_away a p)).symm.trans h
            have hh := blocked (pair_away a p) (by simp [eqAnd,h,hpair]) c.1
              (Or.inr ⟨c,hc,rfl⟩) hcout
            rw [hf.2.1,(hf.2.2 a p hap).2 hp] at hh
            contradiction
          · rfl
        · intro v hv hz hvpt
          by_cases h : v ∈ D
          · exact hs v h
          · have hh := blocked away0 (by simp [eqAnd,ga,gz]) v hv h
            rw [hvpt,hz] at hh
            contradiction
  apply go _ {Proj a} (Proj a) rfl (by simp) (by simp)
  · intro f h
    obtain rfl := Finset.mem_singleton.mp h
    exact ⟨by simp [pt],fun r h => by simp [pt,show a.val ≠ r.val from fun e => h (Fin.ext e.symm)]⟩
  · exact Or.inl rfl
  · intro e he ho v hv _
    exact Finset.mem_singleton.mp hv

theorem marked_cover {n} {E : Fin n → Fin n → Prop} {S : Fin n → Prop} {L : List Ent} {c : Ent}
    (hr : Red L) (hc : c ∈ L) (hf : PT E c.1)
    (hi : ∀ a, ¬ E a a) (h2 : ∀ a, S a → ∃ p q, p ≠ q ∧ E a p ∧ E a q)
    (h4 : ∀ a, S a → ∀ r, a ≠ r → ¬ E a r → ∃ p, E a p ∧ p ≠ r ∧ ¬ E r p) :
    ∀ a b, S a → S b → E a b → Marked L a ∨ Marked L b := by
  have dichotomy (a : Fin n) (ha : S a) : Marked L a ∨ Stopped E L a := by
    obtain ⟨p,q,_,hp,_⟩ := h2 a ha
    exact walk hr hc hf hi ⟨p,hp⟩ (h4 a ha)
  intro a b ha hb hab
  rcases dichotomy a ha with h | ⟨⟨g,hg,hz,hon⟩,_⟩
  · exact Or.inl h
  rcases dichotomy b hb with h | ⟨_,hs⟩
  · exact Or.inr h
  have single := hs g hg hz (hon b hab)
  obtain ⟨p,q,hpq,hp,hq⟩ := h2 a ha
  have eqb (r : Fin n) (h : E a r) : r = b := by
    by_contra hn
    exact Bool.false_ne_true ((single.2 r hn).symm.trans (hon r h))
  exact False.elim (hpq ((eqb p hp).trans (eqb q hq).symm))

theorem slot_bound {n} {E : Fin n → Fin n → Prop} {L : List Ent} {c : Ent}
    (hr : Red L) (hc : c ∈ L) (hf : PT E c.1) (ht : Tight c.1 L)
    (hi : ∀ a, ¬ E a a) (hn : ∀ a, ∃ p, E a p) (M : Finset (Fin n))
    (hM : ∀ a ∈ M, Marked L a) : n + M.card ≤ L.length + 1 := by
  classical
  let D := L.toFinset
  let I := (Finset.univ : Finset (Fin n)).image fun a => Proj a.val
  let F := (L.map Prod.fst).toFinset.erase c.1
  let R := I ∪ F
  let count (f : Fn) := (D.filter fun e => Reads e f).card
  have memF {f : Fn} (h : f ∈ F) : ∃ e ∈ L, e.1 = f :=
    List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_erase.mp h).2)
  have disj : Disjoint I F := by
    apply Finset.disjoint_left.mpr
    intro f hI hF
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hI
    obtain ⟨e,he,eq⟩ := memF hF
    exact hr.2.1 e he (Or.inr ⟨a.val,eq⟩)
  have ci : I.card = n := by
    rw [Finset.card_image_of_injective _ (fun a b h => Fin.ext (proj_inj h))]
    simp
  have cf : F.card + 1 = L.length := by
    have hmem := List.mem_toFinset.mpr (List.mem_map_of_mem (f := Prod.fst) hc)
    change ((L.map Prod.fst).toFinset.erase c.1).card + 1 = _
    rw [Finset.card_erase_add_one hmem,List.toFinset_card_of_nodup hr.2.2,List.length_map]
  have cr : R.card = I.card + F.card := Finset.card_union_of_disjoint disj
  have reader (f : Fn) (h : f ∈ R) : ∃ e ∈ L, Reads e f := by
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨p,hp⟩ := hn a
      have hap : a ≠ p := by rintro rfl; exact hi a hp
      by_contra hno
      have eq := agree_chain hr.1 (pair_away a p) (fun e he h => (hno ⟨e,he,h⟩).elim) c hc
      rw [hf.2.1,(hf.2.2 a p hap).2 hp] at eq
      contradiction
    · obtain ⟨e,he,rfl⟩ := memF h
      exact used ht hr.1 hc he (fun eq => (Finset.mem_erase.mp h).1 (congrArg Prod.fst eq))
  let U := R.filter (Multi L)
  let charge (a : Fin n) : Fn := if h : Marked L a then Classical.choose h else Proj a
  have spec (a : Fin n) (ha : a ∈ M) :
      (charge a = Proj a ∨ ∃ e ∈ L, e.1 = charge a) ∧ Single a (charge a) ∧ Multi L (charge a) := by
    simpa [charge,hM a ha] using Classical.choose_spec (hM a ha)
  have cm : M.card ≤ U.card := by
    apply Finset.card_le_card_of_injOn charge
    · intro a ha
      obtain ⟨hw,hs,hm⟩ := spec a ha
      refine Finset.mem_filter.mpr ⟨?_,hm⟩
      rcases hw with h | ⟨e,he,eq⟩
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,h.symm⟩)
      · apply Finset.mem_union_right
        apply Finset.mem_erase.mpr
        refine ⟨?_,List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,he,eq⟩)⟩
        intro h
        exact Bool.false_ne_true ((hf.2.1 a).symm.trans (h ▸ hs.1))
    · intro a ha b hb eq
      by_contra h
      have hb' := (spec b hb).2.1.2 a h
      rw [← eq,(spec a ha).2.1.1] at hb'
      contradiction
  have lower : R.card + U.card ≤ ∑ f ∈ R, count f := by
    calc
      R.card + U.card = ∑ f ∈ R, (1 + if Multi L f then 1 else 0) := by
        rw [Finset.sum_add_distrib]
        simp only [U,Finset.card_filter,Finset.sum_const,smul_eq_mul,mul_one]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro f h
        by_cases hm : Multi L f
        · obtain ⟨d,hd,e,he,hne,h1,h2⟩ := hm
          have htwo : 2 ≤ count f := Finset.one_lt_card.mpr
            ⟨d,by simp [D,hd,h1],e,by simp [D,he,h2],hne⟩
          split_ifs <;> omega
        · obtain ⟨e,he,hh⟩ := reader f h
          have hpos : 0 < count f := Finset.card_pos.mpr ⟨e,by simp [D,he,hh]⟩
          simp [hm]; omega
  have swap : (∑ f ∈ R, count f) = ∑ e ∈ D, (R.filter (Reads e)).card := by
    simp only [count,Finset.card_filter]
    exact Finset.sum_comm
  have upper : (∑ e ∈ D, (R.filter (Reads e)).card) ≤ ∑ _e ∈ D, 2 := by
    apply Finset.sum_le_sum
    intro e _
    have sub : R.filter (Reads e) ⊆ {e.2.1,e.2.2.1} := by
      intro f h
      simpa [Reads,eq_comm] using (Finset.mem_filter.mp h).2
    exact (Finset.card_le_card sub).trans Finset.card_le_two
  have hD : D.card ≤ L.length := List.toFinset_card_le L
  rw [swap] at lower
  simp only [Finset.sum_const,smul_eq_mul] at upper
  omega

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

theorem graph_lower_local (n : ℕ) (E : Fin n → Fin n → Prop) (L : Fin n → Prop)
    (hs : ∀ a b, E a b → E b a) (hi : ∀ a, ¬ E a a)
    (h0 : ∀ a, ∃ p, E a p)
    (h2 : ∀ a, L a → ∃ p q, p ≠ q ∧ E a p ∧ E a q)
    (h4 : ∀ a, L a → ∀ r, a ≠ r → ¬ E a r → ∃ p, E a p ∧ p ≠ r ∧ ¬ E r p)
    (hL : ∀ a b, L a → E a b → L b)
    (C : Circuit) (hm : Monotone2 C)
    (h1 : ∀ a : Fin n, C.eval (List.ofFn fun i : Fin n => decide (i = a)) = false)
    (hp : ∀ a b : Fin n, a ≠ b → (C.eval (List.ofFn fun i : Fin n => decide (i = a ∨ i = b)) = true ↔ E a b)) :
    ∃ T : Finset (Fin n), (∀ a b, L a → E a b → a ∈ T ∨ b ∈ T) ∧ n + T.card ≤ C.size + 1 := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact ⟨∅,fun a => Fin.elim0 a,by simp⟩
  let f := W C n C.output
  have test : PT E f := by
    refine ⟨wire_mono C hm _ _,?_,?_⟩
    · intro a
      simpa [f,W,pt,Circuit.eval,Fin.ext_iff] using h1 a
    · intro a b h
      simpa [f,W,pr,Circuit.eval,Fin.ext_iff] using hp a b h
  have hnt : ¬ Triv f := by
    let a : Fin n := ⟨0,hpos⟩
    obtain ⟨p,hp⟩ := h0 a
    have hap : a ≠ p := by rintro rfl; exact hi a hp
    have on := (test.2.2 a p hap).2 hp
    rintro (⟨b,hb⟩ | ⟨i,he⟩)
    · have off := test.2.1 a
      rw [hb] at on off
      exact Bool.false_ne_true (off.symm.trans on)
    · rw [he] at on
      rcases of_decide_eq_true on with h | h
      · have off := test.2.1 a
        simp [he,pt,h] at off
      · have off := test.2.1 p
        simp [he,pt,h] at off
  obtain ⟨B,hV,hlen,hAll⟩ := prog C hm n C.gates.length le_rfl
  have src : Src B f := by
    change Src B (W C n C.output)
    by_cases h : C.output < n
    · exact Or.inl (Or.inr ⟨_,W_input _ _ _ h⟩)
    by_cases h' : n + C.gates.length ≤ C.output
    · exact Or.inl (Or.inl ⟨_,W_big _ _ _ h'⟩)
    have eq : n + (C.output - n) = C.output := by omega
    exact Or.inr (eq ▸ hAll (C.output - n) (by omega))
  obtain ⟨D,hr,hsize,ht,c,hc,he⟩ := minimum_red hnt (M := B) ⟨hV,src⟩
  let T := Finset.univ.filter fun a => L a ∧ Marked D a
  have mem (a : Fin n) : a ∈ T ↔ L a ∧ Marked D a := by simp [T]
  have hf : PT E c.1 := he ▸ test
  refine ⟨T,?_,?_⟩
  · intro a b ha hab
    have hb := hL a b ha hab
    have cover := marked_cover hr hc hf hi h2 h4 b a hb ha (hs a b hab)
    exact cover.symm.imp (fun h => (mem a).2 ⟨ha,h⟩) (fun h => (mem b).2 ⟨hb,h⟩)
  · have lb := slot_bound hr hc hf (he ▸ ht) hi h0 T (fun a ha => ((mem a).1 ha).2)
    change n + T.card ≤ C.gates.length + 1
    omega

theorem graph_lower (n : ℕ) (E : Fin n → Fin n → Prop)
    (hs : ∀ a b, E a b → E b a) (hi : ∀ a, ¬ E a a)
    (h2 : ∀ a, ∃ p q, p ≠ q ∧ E a p ∧ E a q)
    (h4 : ∀ a r, a ≠ r → ¬ E a r → ∃ p, E a p ∧ p ≠ r ∧ ¬ E r p)
    (C : Circuit) (hm : Monotone2 C)
    (h1 : ∀ a : Fin n, C.eval (List.ofFn fun i : Fin n => decide (i = a)) = false)
    (hp : ∀ a b : Fin n, a ≠ b → (C.eval (List.ofFn fun i : Fin n => decide (i = a ∨ i = b)) = true ↔ E a b)) :
    ∃ T : Finset (Fin n), (∀ a b, E a b → a ∈ T ∨ b ∈ T) ∧ n + T.card ≤ C.size + 1 := by
  have h0 (a : Fin n) : ∃ p, E a p := by
    obtain ⟨p,_,_,hp,_⟩ := h2 a
    exact ⟨p,hp⟩
  obtain ⟨T,hcov,hsize⟩ := graph_lower_local n E (fun _ => True) hs hi h0
    (fun a _ => h2 a) (fun a _ => h4 a) (fun _ _ _ _ => trivial) C hm h1 hp
  exact ⟨T,fun a b => hcov a b trivial,hsize⟩

end


open PEqualNP.CircuitLowerBounds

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
    refine ⟨gs', fs', o, h3, ⟨(fun x => GateOp.or.eval [A x, x w]) :: fsn, by rw [hfs]; simp⟩, ?_, ?_⟩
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
  obtain ⟨h2, hv2⟩ := push (st_weak (Q := fun l => P l ∨ l = c) h1 (fun l hl => Or.inl hl)) GateOp.and (Or.inl rfl) c.val o1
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
  refine ⟨_, _, n + fs1.length, h2, ⟨fsn ++ [fun x => GateOp.and.eval [x c, x w0 || rest.any fun w => x w]], by rw [hfs]; simp⟩, ?_, ?_⟩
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

theorem star_main (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Finset (Fin n))
    (hC : PEqualNP.MetaComplexity.CoverPromise.IsVertexCover G C) :
    ∃ D : Circuit, PEqualNP.MetaComplexity.Monotone2 D ∧
      PEqualNP.MetaComplexity.circuitFun n D = PEqualNP.MetaComplexity.NestedCover.graphFun G ∅ ∧
      D.size ≤ G.edgeSet.ncard + C.card - 1 ∧
      ∀ j < D.size, (PEqualNP.MetaComplexity.NestedCover.gateAt D j).op = GateOp.and →
        ∃ u v : Fin n, G.Adj u v ∧ PEqualNP.EdgeOwnership.Owns n D j u v := by
  have hC' : ∀ u v, G.Adj u v → u ∈ C ∨ v ∈ C := hC
  obtain ⟨gs, fs, ⟨hs, hl, hm, -, hB⟩, hcase⟩ := build G C C (subset_refl _)
  rcases hcase with ⟨hg, hall⟩ | ⟨o, hv, hlen⟩
  · subst hg
    refine ⟨⟨[], n⟩, by simp [PEqualNP.MetaComplexity.Monotone2], ?_, by simp [Circuit.size], ?_⟩
    · funext x
      rw [← any_gad hC' x]
      have : ¬ ∃ c ∈ C, gad G C c x = true := by
        rintro ⟨c', hc', hg'⟩
        rw [gad_empty (hall c' hc')] at hg'
        exact Bool.false_ne_true hg'
      simp only [this, decide_false]
      show (wf [] (List.ofFn x)).getD n false = false
      simp only [wf, List.foldl_nil]
      exact List.getD_eq_default _ _ (by simp)
    · intro j hj
      simp [Circuit.size] at hj
  · refine ⟨⟨gs, o⟩, hm, ?_, ?_, ?_⟩
    · funext x
      show (wf gs (List.ofFn x)).getD o false = _
      rw [hs x, hv.2 x]
      exact any_gad hC' x
    · have h1 := sumN_le G C
      show gs.length ≤ _
      omega
    · intro j hj hand
      have hj' : j < gs.length := hj
      obtain ⟨c, v, hadj, h1, h2⟩ := hB j hj' hand
      have gv : ∀ i, i < gs.length → ∀ y : Fin n → Bool,
          PEqualNP.EdgeOwnership.gateVal n ⟨gs, o⟩ i y = fs.getD i (fun _ => false) y := by
        intro i hi y
        show (wf gs (List.ofFn y)).getD (n + i) false = _
        rw [hs y, V_read _ _ _ (by omega)]
      refine ⟨c, v, hadj, hj', hand, by rw [gv j hj']; exact h1, ?_⟩
      intro i hi _ hand'
      rw [gv i (by omega)]
      exact h2 i hi hand'


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem perm_weight_two_upper (n : ℕ) (σ : Equiv.Perm (Fin n)) (T : Finset (Fin n))
    (h1 : ∀ a, σ a ≠ a) (hT : ∀ a, a ∈ T ∨ σ a ∈ T) :
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ n + T.card - 1 ∧
      (∀ a : Fin n, C.eval (List.ofFn fun i : Fin n => decide (i = a)) = false) ∧
      (∀ a b : Fin n, a ≠ b → C.eval (List.ofFn fun i : Fin n => decide (i = a ∨ i = b)) =
        decide (σ a = b ∨ σ b = a)) := by
  classical
  let G : SimpleGraph (Fin n) := {
    Adj := fun u v => σ u = v ∨ σ v = u
    symm := ⟨by intro u v h; exact h.symm⟩
    loopless := ⟨by intro u h; exact h1 u (h.elim id id)⟩ }
  have cover : PEqualNP.MetaComplexity.CoverPromise.IsVertexCover G T := by
    intro u v h
    change σ u = v ∨ σ v = u at h
    rcases h with rfl | rfl
    · exact hT u
    · exact (hT v).symm
  have costE : G.edgeSet.ncard ≤ n := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    let E := (Finset.univ : Finset (Fin n)).image fun u => s(u, σ u)
    have hs : G.edgeFinset ⊆ E := by
      intro e; induction e using Sym2.inductionOn with
      | _ u v =>
        intro he
        have adj : σ u = v ∨ σ v = u := by
          have ha : G.Adj u v := by
            simpa only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using he
          exact ha
        rcases adj with rfl | rfl
        · exact Finset.mem_image.mpr ⟨u, by simp, rfl⟩
        · exact Finset.mem_image.mpr ⟨v, by simp, Sym2.eq_swap⟩
    exact (Finset.card_le_card hs).trans ((Finset.card_image_le).trans (by simp))
  obtain ⟨C, hM, hsem, hsize, -⟩ := star_main n G T cover
  refine ⟨C, hM, by omega, ?_, ?_⟩
  · intro a
    have he := congrFun hsem (fun i : Fin n => decide (i = a))
    simpa [PEqualNP.MetaComplexity.circuitFun, PEqualNP.MetaComplexity.NestedCover.graphFun] using he
  · intro a b hab
    have he := congrFun hsem (fun i : Fin n => decide (i = a ∨ i = b))
    rw [show C.eval (List.ofFn (fun i : Fin n => decide (i = a ∨ i = b))) = _ from he]
    apply Bool.eq_iff_iff.mpr
    simp only [PEqualNP.MetaComplexity.NestedCover.graphFun, Finset.notMem_empty, false_and,
      exists_false, decide_false, Bool.false_or, decide_eq_true_eq]
    have adj : G.Adj a b ↔ (σ a = b ∨ σ b = a) := Iff.rfl
    constructor
    · rintro ⟨u, v, h, hu, hv⟩
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact (G.irrefl h).elim
      · exact adj.mp h
      · exact adj.mp h.symm
      · exact (G.irrefl h).elim
    · intro h; exact ⟨a, b, adj.mpr h, Or.inl rfl, Or.inr rfl⟩

abbrev Signal (n : ℕ) := (Fin n → Bool) → Bool

def Budget {n : ℕ} (F : Signal n) (k : ℕ) : Prop :=
  (∀ x, F x = false) ∨ ∃ gs fs o, Sem gs fs ∧ StarMono gs ∧ Val fs o F ∧ gs.length + 1 ≤ k

def Extension {n : ℕ} (F : Signal n) (k : ℕ) : Prop :=
  ∀ (gs : List Gate) (fs : List (Signal n)), Sem gs fs → StarMono gs →
    ∃ ds ts o, Sem (gs ++ ds) (fs ++ ts) ∧ StarMono (gs ++ ds) ∧
      Val (fs ++ ts) o F ∧ ds.length + 1 ≤ k

theorem upper_gate {n : ℕ} {gs : List Gate} {fs : List (Signal n)}
    (hs : Sem gs fs) (hm : StarMono gs) (op : GateOp) (hop : op = .and ∨ op = .or)
    {a b : ℕ} {A B : Signal n} (ha : Val fs a A) (hb : Val fs b B) :
    Sem (gs ++ [⟨op, [a, b]⟩]) (fs ++ [fun x => op.eval [A x, B x]]) ∧
    StarMono (gs ++ [⟨op, [a, b]⟩]) ∧
    Val (fs ++ [fun x => op.eval [A x, B x]]) (n + fs.length) (fun x => op.eval [A x, B x]) := by
  refine ⟨sem_snoc hs op a b A B ha hb, ?_, val_new _ _⟩
  intro g hg
  rcases List.mem_append.1 hg with h | h
  · exact hm g h
  · obtain rfl := List.mem_singleton.1 h
    rcases hop with rfl | rfl <;> simp

theorem budget_extend {n k m : ℕ} {F G H : Signal n}
    (h : Budget F k) (g : Extension G m) (e : ∀ x, (F x || G x) = H x) :
    Budget H (k + m) := by
  right
  rcases h with h | ⟨gs, fs, o, hs, hm, hv, hl⟩
  · obtain ⟨ds, ts, p, hs, hm, hv, hl⟩ := g [] [] (fun x => by simp [wf, V]) (by simp [StarMono])
    simp only [List.nil_append] at hs hm hv
    exact ⟨ds, ts, p, hs, hm, val_congr hv (fun x => by simpa [h x] using e x), by omega⟩
  · obtain ⟨ds, ts, p, hs', hm', hv', hl'⟩ := g gs fs hs hm
    obtain ⟨hs'', hm'', hv''⟩ := upper_gate hs' hm' .or (Or.inr rfl) (val_ext hv ts) hv'
    refine ⟨_, _, _, hs'', hm'', val_congr hv'' (fun x => by simpa [GateOp.eval] using e x), ?_⟩
    simp only [List.length_append, List.length_singleton]
    omega

theorem extension_pair {n : ℕ} (a b : Fin n) {F : Signal n}
    (e : ∀ x, (x a && x b) = F x) : Extension F 2 := by
  intro gs fs hs hm
  obtain ⟨hs', hm', hv⟩ := upper_gate hs hm .and (Or.inl rfl) (val_in fs a) (val_in fs b)
  exact ⟨_, _, _, hs', hm', val_congr hv (fun x => by simpa [GateOp.eval] using e x), by simp⟩

theorem extension_square {n : ℕ} (a b c d : Fin n) {F : Signal n}
    (e : ∀ x, ((x a || x c) && (x b || x d)) = F x) : Extension F 4 := by
  intro gs fs hs hm
  obtain ⟨h₁, m₁, v₁⟩ := upper_gate hs hm .or (Or.inr rfl) (val_in fs a) (val_in fs c)
  obtain ⟨h₂, m₂, v₂⟩ := upper_gate h₁ m₁ .or (Or.inr rfl) (val_in _ b) (val_in _ d)
  obtain ⟨h₃, m₃, v₃⟩ := upper_gate h₂ m₂ .and (Or.inl rfl) (val_ext v₁ _) v₂
  have v := val_congr v₃ (fun x => by simpa [GateOp.eval] using e x)
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h₃ m₃ v
  exact ⟨_, _, _, h₃, m₃, v, by simp⟩

def directedValue {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) (x : Fin n → Bool) : Bool :=
  decide (∃ u ∈ S, x u = true ∧ x (σ u) = true)

theorem covered_budget {n : ℕ} (σ : Equiv.Perm (Fin n)) (S T : Finset (Fin n))
    (h1 : ∀ a, σ a ≠ a) (hc : ∀ a ∈ S, a ∈ T ∨ σ a ∈ T) :
    Budget (directedValue σ S) (S.card + T.card) := by
  classical
  let G : SimpleGraph (Fin n) := {
    Adj := fun u v => (u ∈ S ∧ σ u = v) ∨ (v ∈ S ∧ σ v = u)
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun u h => h.elim (fun p => h1 u p.2) (fun p => h1 u p.2)⟩ }
  have cover : ∀ u v, G.Adj u v → u ∈ T ∨ v ∈ T := by
    intro u v h
    rcases h with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
    · exact hc u hu
    · exact (hc v hv).symm
  have cost : G.edgeSet.ncard ≤ S.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    suffices G.edgeFinset ⊆ S.image (fun u => s(u, σ u)) from
      (Finset.card_le_card this).trans Finset.card_image_le
    intro z
    induction z using Sym2.inductionOn with
    | _ u v =>
      intro hz
      have h : G.Adj u v := by
        simpa only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using hz
      rcases h with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
      · exact Finset.mem_image.mpr ⟨u, hu, rfl⟩
      · exact Finset.mem_image.mpr ⟨v, hv, Sym2.eq_swap⟩
  have eqv (x : Fin n → Bool) : decide (∃ c ∈ T, gad G T c x = true) = directedValue σ S x := by
    rw [any_gad cover x, Bool.eq_iff_iff]
    simp only [NestedCover.graphFun, Finset.notMem_empty, false_and, exists_false,
      decide_false, Bool.false_or, directedValue, decide_eq_true_eq]
    constructor
    · rintro ⟨u, v, h, hu, hv⟩
      rcases h with ⟨hs, rfl⟩ | ⟨hs, rfl⟩
      · exact ⟨u, hs, hu, hv⟩
      · exact ⟨v, hs, hv, hu⟩
    · rintro ⟨u, hs, hu, hv⟩
      exact ⟨u, σ u, Or.inl ⟨hs, rfl⟩, hu, hv⟩
  obtain ⟨gs, fs, st, h⟩ := build G T T (subset_refl _)
  rcases h with ⟨_, he⟩ | ⟨o, hv, hl⟩
  · left
    intro x
    rw [← eqv]
    simp only [decide_eq_false_iff_not]
    rintro ⟨c, hc', hg⟩
    rw [gad_empty (he c hc')] at hg
    exact Bool.false_ne_true hg
  · right
    have bound := (sumN_le G T).trans cost
    exact ⟨gs, fs, o, st.1, st.2.2.1, val_congr hv eqv, by omega⟩

theorem cycle_budget {n : ℕ} (σ : Equiv.Perm (Fin n)) (T : Finset (Fin n))
    (h1 : ∀ a, σ a ≠ a)
    (hT : ∀ a, σ (σ a) ≠ a → σ (σ (σ (σ a))) ≠ a → a ∈ T ∨ σ a ∈ T)
    (S : Finset (Fin n)) (closed : ∀ a ∈ S, σ a ∈ S) :
    Budget (directedValue σ S) (S.card + T.card) := by
  classical
  induction S using Finset.strongInductionOn
  rename_i S ih
  by_cases hc : ∀ a ∈ S, a ∈ T ∨ σ a ∈ T
  · exact covered_budget σ S T h1 hc
  have peel (B : Finset (Fin n)) (sub : B ⊆ S) (hne : B.Nonempty)
      (back : ∀ u, σ u ∈ B → u ∈ B) (g : Extension (directedValue σ B) B.card) :
      Budget (directedValue σ S) (S.card + T.card) := by
    have hcB := Finset.card_sdiff_add_card_eq_card sub
    have hpos := Finset.card_pos.mpr hne
    have hlt : S \ B ⊂ S := ssubset_of_subset_of_ne Finset.sdiff_subset (by
      intro eq
      rw [eq] at hcB
      omega)
    have smaller := ih (S \ B) hlt (fun u hu => Finset.mem_sdiff.mpr
      ⟨closed u (Finset.mem_sdiff.mp hu).1, fun h => (Finset.mem_sdiff.mp hu).2 (back u h)⟩)
    have eqv (x : Fin n → Bool) :
        (directedValue σ (S \ B) x || directedValue σ B x) = directedValue σ S x := by
      rw [Bool.eq_iff_iff]
      simp only [directedValue, Bool.or_eq_true, decide_eq_true_eq, Finset.mem_sdiff]
      constructor
      · rintro (⟨u, hu, hv⟩ | ⟨u, hu, hv⟩)
        · exact ⟨u, hu.1, hv⟩
        · exact ⟨u, sub hu, hv⟩
      · rintro ⟨u, hu, hv⟩
        by_cases hb : u ∈ B
        · exact Or.inr ⟨u, hb, hv⟩
        · exact Or.inl ⟨u, ⟨hu, hb⟩, hv⟩
    have result := budget_extend smaller g eqv
    rwa [show (S \ B).card + T.card + B.card = S.card + T.card by omega] at result
  push Not at hc
  obtain ⟨a, ha, haT, hbT⟩ := hc
  have hb := closed a ha
  by_cases h2 : σ (σ a) = a
  · let B : Finset (Fin n) := {a, σ a}
    have mem (u : Fin n) : u ∈ B ↔ u = a ∨ u = σ a := by simp [B]
    have size : B.card = 2 := by simp [B, (h1 a).symm]
    apply peel B
    · intro u hu
      rcases (mem u).mp hu with rfl | rfl
      · exact ha
      · exact hb
    · exact ⟨a, (mem a).mpr (Or.inl rfl)⟩
    · intro u hu
      apply (mem u).mpr
      rcases (mem _).mp hu with e | e
      · exact Or.inr (σ.injective (e.trans h2.symm))
      · exact Or.inl (σ.injective e)
    · rw [size]
      apply extension_pair a (σ a)
      intro x
      apply Bool.eq_iff_iff.mpr
      simp [directedValue, B, h2, Bool.and_eq_true]
      tauto
  · have h4 : σ (σ (σ (σ a))) = a := by
      by_contra hn
      exact (hT a h2 hn).elim haT hbT
    let b := σ a
    let c := σ b
    let d := σ c
    have hd : σ d = a := h4
    have hba : b ≠ a := h1 a
    have hca : c ≠ a := h2
    have hcb : c ≠ b := h1 b
    have hdc : d ≠ c := h1 c
    have hdb : d ≠ b := fun e => hca (σ.injective e)
    have hda : d ≠ a := fun e => hba ((congrArg σ e).symm.trans hd)
    have hcS := closed b hb
    have hdS := closed c hcS
    let B : Finset (Fin n) := {a, b, c, d}
    have mem (u : Fin n) : u ∈ B ↔ u = a ∨ u = b ∨ u = c ∨ u = d := by simp [B]
    have size : B.card = 4 := by
      simp [B, hba.symm, hca.symm, hcb.symm, hdc.symm, hdb.symm, hda.symm]
    apply peel B
    · intro u hu
      rcases (mem u).mp hu with e | e | e | e
      · exact e ▸ ha
      · exact e ▸ hb
      · exact e ▸ hcS
      · exact e ▸ hdS
    · exact ⟨a, (mem a).mpr (Or.inl rfl)⟩
    · intro u hu
      apply (mem u).mpr
      rcases (mem _).mp hu with e | e | e | e
      · exact Or.inr (Or.inr (Or.inr (σ.injective (e.trans hd.symm))))
      · exact Or.inl (σ.injective e)
      · exact Or.inr (Or.inl (σ.injective e))
      · exact Or.inr (Or.inr (Or.inl (σ.injective e)))
    · rw [size]
      apply extension_square a b c d
      intro x
      apply Bool.eq_iff_iff.mpr
      simp only [directedValue, B, Finset.exists_mem_insert, Finset.mem_singleton, exists_eq_left,
        decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true, hd]
      change (_ ∨ _) ∧ (_ ∨ _) ↔
        (x a = true ∧ x b = true) ∨ (x b = true ∧ x c = true) ∨
        (x c = true ∧ x d = true) ∨ (x d = true ∧ x a = true)
      tauto

theorem test_upper_all (n : ℕ) (σ : Equiv.Perm (Fin n)) (T : Finset (Fin n))
    (h1 : ∀ a, σ a ≠ a)
    (hT : ∀ a, σ (σ a) ≠ a → σ (σ (σ (σ a))) ≠ a → a ∈ T ∨ σ a ∈ T) :
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ n + T.card - 1 ∧
      (∀ a : Fin n, C.eval (List.ofFn fun i : Fin n => decide (i = a)) = false) ∧
      (∀ a b : Fin n, a ≠ b → C.eval (List.ofFn fun i : Fin n => decide (i = a ∨ i = b)) =
        decide (σ a = b ∨ σ b = a)) := by
  classical
  have h := cycle_budget σ T h1 hT Finset.univ (fun _ _ => Finset.mem_univ _)
  simp only [Finset.card_univ, Fintype.card_fin] at h
  obtain ⟨C, hm, hs, he⟩ : ∃ C : Circuit, Monotone2 C ∧ C.size ≤ n + T.card - 1 ∧
      ∀ x, C.eval (List.ofFn x) = directedValue σ Finset.univ x := by
    rcases h with hz | ⟨gs, fs, o, hsem, hm, hv, hl⟩
    · refine ⟨⟨[], n⟩, by simp [Monotone2], by simp [Circuit.size], fun x => ?_⟩
      rw [hz]
      show (List.ofFn x).getD n false = false
      exact List.getD_eq_default _ _ (by simp)
    · refine ⟨⟨gs, o⟩, hm, ?_, fun x => ?_⟩
      · change gs.length ≤ _
        omega
      · show (wf gs (List.ofFn x)).getD o false = _
        rw [hsem, hv.2]
  refine ⟨C, hm, hs, ?_, ?_⟩
  · intro a
    rw [he]
    simp [directedValue, h1]
  · intro a b _
    rw [he, Bool.eq_iff_iff]
    simp only [directedValue, decide_eq_true_eq, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨u, rfl | rfl, e | e⟩
      · exact (h1 u e).elim
      · exact Or.inl e
      · exact Or.inr e
      · exact (h1 u e).elim
    · rintro (e | e)
      · exact ⟨a, Or.inl rfl, Or.inr e⟩
      · exact ⟨b, Or.inr rfl, Or.inl e⟩

theorem test_all (n : ℕ) (σ : Equiv.Perm (Fin n)) (h1 : ∀ a, σ a ≠ a) (c : ℕ) :
    (∃ C : Circuit, Monotone2 C ∧ C.size ≤ c ∧
      (∀ a : Fin n, C.eval (List.ofFn fun i : Fin n => decide (i = a)) = false) ∧
      (∀ a b : Fin n, a ≠ b → C.eval (List.ofFn fun i : Fin n => decide (i = a ∨ i = b)) =
        decide (σ a = b ∨ σ b = a))) ↔
      ∃ T : Finset (Fin n), (∀ a, σ (σ (σ (σ a))) ≠ a → a ∈ T ∨ σ a ∈ T) ∧ n + T.card ≤ c + 1 := by
  constructor
  · rintro ⟨C,hm,hsize,hsg,hpair⟩
    let E (a b : Fin n) := σ a = b ∨ σ b = a
    let L (a : Fin n) := σ (σ (σ (σ a))) ≠ a
    have hi (a : Fin n) : ¬ E a a := fun h => h1 a (h.elim id id)
    have h0 (a : Fin n) : ∃ p, E a p := ⟨σ a,Or.inl rfl⟩
    have neighbors (a : Fin n) (ha : L a) : ∃ p q, p ≠ q ∧ E a p ∧ E a q := by
      refine ⟨σ a,σ.symm a,?_,Or.inl rfl,Or.inr (σ.apply_symm_apply a)⟩
      intro h
      have h2 : σ (σ a) = a := (congrArg σ h).trans (σ.apply_symm_apply a)
      exact ha (by rw [h2,h2])
    have separate (a : Fin n) (ha : L a) (r : Fin n) (har : a ≠ r) (hn : ¬ E a r) :
        ∃ p, E a p ∧ p ≠ r ∧ ¬ E r p := by
      by_cases hf : E r (σ a)
      · refine ⟨σ.symm a,Or.inr (σ.apply_symm_apply a),?_,?_⟩
        · intro h
          exact hn (Or.inr (h ▸ σ.apply_symm_apply a))
        · have hrr : σ (σ a) = r := hf.resolve_left (fun h => har (σ.injective h).symm)
          intro hb
          rcases hb with h | h
          · apply ha
            rw [hrr,h,σ.apply_symm_apply]
          · exact har ((σ.apply_symm_apply a).symm.trans h)
      · exact ⟨σ a,Or.inl rfl,fun h => hn (Or.inl h),hf⟩
    have closed (a b : Fin n) (ha : L a) (hab : E a b) : L b := by
      intro hb
      rcases hab with h | h
      · subst h
        exact ha (σ.injective hb)
      · subst h
        exact ha (congrArg σ hb)
    obtain ⟨T,hcov,hb⟩ := graph_lower_local n E L
      (fun _ _ h => h.symm) hi h0 neighbors separate closed C hm hsg (by
        intro a b h
        rw [hpair a b h,decide_eq_true_eq])
    exact ⟨T,fun a ha => hcov a (σ a) ha (Or.inl rfl),by omega⟩
  · rintro ⟨T,hcov,hb⟩
    obtain ⟨C,hm,hsize,hsg,hpair⟩ := test_upper_all n σ T h1 (fun a _ h => hcov a h)
    exact ⟨C,hm,by omega,hsg,hpair⟩

theorem core :
    ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)), (∀ a, σ a ≠ a) →
      ∀ c : ℕ, (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧
        C.size ≤ c ∧
        (∀ a : Fin n, C.eval (List.ofFn fun i : Fin n => decide (i = a)) = false) ∧
        (∀ a b : Fin n, a ≠ b → C.eval (List.ofFn fun i : Fin n => decide (i = a ∨ i = b)) =
          decide (σ a = b ∨ σ b = a))) ↔
        ∃ T : Finset (Fin n), (∀ a, σ (σ (σ (σ a))) ≠ a → a ∈ T ∨ σ a ∈ T) ∧ n + T.card ≤ c + 1 :=
  fun n σ h1 c => PEqualNP.Outside.L_meta_147758.test_all n σ h1 c

end PEqualNP.Outside.L_meta_147758

theorem PEqualNP.Outside.L_meta_147758 :
    ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)), 0 < n → (∀ a, σ a ≠ a) →
  (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C →
    (∀ a : Fin n, C.eval (List.ofFn fun i : Fin n => decide (i = a)) = false) →
    (∀ a b : Fin n, a ≠ b →
      C.eval (List.ofFn fun i : Fin n => decide (i = a ∨ i = b)) = decide (σ a = b ∨ σ b = a)) →
    ∃ T : Finset (Fin n), (∀ a, σ (σ (σ (σ a))) ≠ a → a ∈ T ∨ σ a ∈ T) ∧ n + T.card ≤ C.size + 1) ∧
  (∀ T : Finset (Fin n), (∀ a, σ (σ (σ (σ a))) ≠ a → a ∈ T ∨ σ a ∈ T) →
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧
      C.size + 1 ≤ n + T.card ∧
      (∀ a : Fin n, C.eval (List.ofFn fun i : Fin n => decide (i = a)) = false) ∧
      (∀ a b : Fin n, a ≠ b →
        C.eval (List.ofFn fun i : Fin n => decide (i = a ∨ i = b)) = decide (σ a = b ∨ σ b = a))) := by
  intro n σ hn h1
  refine ⟨fun C hM hs hp =>
    (PEqualNP.Outside.L_meta_147758.core n σ h1 C.size).mp ⟨C, hM, Nat.le_refl _, hs, hp⟩, fun T hT => ?_⟩
  obtain ⟨C, hM, hsz, hs, hp⟩ :=
    (PEqualNP.Outside.L_meta_147758.core n σ h1 (n + T.card - 1)).mpr ⟨T, hT, by omega⟩
  exact ⟨C, hM, by omega, hs, hp⟩
