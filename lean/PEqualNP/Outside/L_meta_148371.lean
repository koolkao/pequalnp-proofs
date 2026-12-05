import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148371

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

def activeVerts {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Finset (Fin n) :=
  Finset.univ.filter fun a => ∃ b, G.Adj a b

theorem mem_active {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {a : Fin n} :
    a ∈ activeVerts G ↔ ∃ b, G.Adj a b := by simp [activeVerts]

theorem slot_bound {n} {E : Fin n → Fin n → Prop} {L : List Ent} {c : Ent}
    (hr : Red L) (hc : c ∈ L) (hf : PT E c.1) (ht : Tight c.1 L)
    (hi : ∀ a, ¬ E a a) (A M : Finset (Fin n)) (hn : ∀ a ∈ A, ∃ p, E a p) (hsub : M ⊆ A)
    (hM : ∀ a ∈ M, Marked L a) : A.card + M.card ≤ L.length + 1 := by
  classical
  let D := L.toFinset
  let I := A.image fun a => Proj a.val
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
  have ci : I.card = A.card := by
    exact Finset.card_image_of_injective _ (fun a b h => Fin.ext (proj_inj h))
  have cf : F.card + 1 = L.length := by
    have hmem := List.mem_toFinset.mpr (List.mem_map_of_mem (f := Prod.fst) hc)
    change ((L.map Prod.fst).toFinset.erase c.1).card + 1 = _
    rw [Finset.card_erase_add_one hmem,List.toFinset_card_of_nodup hr.2.2,List.length_map]
  have cr : R.card = I.card + F.card := Finset.card_union_of_disjoint disj
  have reader (f : Fn) (h : f ∈ R) : ∃ e ∈ L, Reads e f := by
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨p,hp⟩ := hn a ha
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
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a,hsub ha,h.symm⟩)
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

theorem graph_lower_part (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Fin n → Prop)
    (h2 : ∀ a, S a → ∃ p q, p ≠ q ∧ G.Adj a p ∧ G.Adj a q)
    (h4 : ∀ a, S a → ∀ r, a ≠ r → ¬ G.Adj a r → ∃ p, G.Adj a p ∧ p ≠ r ∧ ¬ G.Adj r p)
    (C : Circuit) (hm : Monotone2 C)
    (h1 : ∀ a : Fin n, C.eval (List.ofFn fun i : Fin n => decide (i = a)) = false)
    (hp : ∀ a b : Fin n, a ≠ b → (C.eval (List.ofFn fun i : Fin n => decide (i = a ∨ i = b)) = true ↔ G.Adj a b)) :
    ∃ T : Finset (Fin n), (∀ a b, S a → S b → G.Adj a b → a ∈ T ∨ b ∈ T) ∧ (activeVerts G).card + T.card ≤ C.size + 1 := by
  classical
  by_cases hedge : ∃ a p, G.Adj a p
  swap
  · have hempty : activeVerts G = ∅ := Finset.eq_empty_iff_forall_notMem.2
      (fun a ha => hedge ⟨a,mem_active.1 ha⟩)
    exact ⟨∅,fun a b _ _ hab => (hedge ⟨a,b,hab⟩).elim,by simp [hempty]⟩
  let f := W C n C.output
  have test : PT G.Adj f := by
    refine ⟨wire_mono C hm _ _,?_,?_⟩
    · intro a
      simpa [f,W,pt,Circuit.eval,Fin.ext_iff] using h1 a
    · intro a b h
      simpa [f,W,pr,Circuit.eval,Fin.ext_iff] using hp a b h
  have hnt : ¬ Triv f := by
    obtain ⟨a,p,hp⟩ := hedge
    have hap : a ≠ p := hp.ne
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
  let T := Finset.univ.filter fun a => S a ∧ Marked D a
  have mem (a : Fin n) : a ∈ T ↔ S a ∧ Marked D a := by simp [T]
  have hf : PT G.Adj c.1 := he ▸ test
  refine ⟨T,?_,?_⟩
  · intro a b ha hb hab
    have cover := marked_cover hr hc hf (fun _ => G.irrefl) h2 h4 b a hb ha hab.symm
    exact cover.symm.imp (fun h => (mem a).2 ⟨ha,h⟩) (fun h => (mem b).2 ⟨hb,h⟩)
  · have sub : T ⊆ activeVerts G := by
      intro a ha
      obtain ⟨p,_,_,hp,_⟩ := h2 a ((mem a).1 ha).1
      exact mem_active.2 ⟨p,hp⟩
    have lb := slot_bound hr hc hf (he ▸ ht) (fun _ => G.irrefl) (activeVerts G) T
      (fun _ ha => mem_active.1 ha) sub (fun a ha => ((mem a).1 ha).2)
    change (activeVerts G).card + T.card ≤ C.gates.length + 1
    omega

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

abbrev TwoNeighbors {n : ℕ} (G : SimpleGraph (Fin n)) (a : Fin n) : Prop :=
  ∃ p q, p ≠ q ∧ G.Adj a p ∧ G.Adj a q

abbrev AtMostTwo {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ a p q r, G.Adj a p → G.Adj a q → G.Adj a r → p = q ∨ p = r ∨ q = r

abbrev Free {n : ℕ} (G : SimpleGraph (Fin n)) (a : Fin n) : Prop :=
  ∀ r p q, r ≠ a → p ≠ q → G.Adj a p → G.Adj a q → G.Adj r p → G.Adj r q → False

abbrev InnerCover {n : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) : Prop :=
  ∀ a b, (TwoNeighbors G a ∧ Free G a) → (TwoNeighbors G b ∧ Free G b) →
    G.Adj a b → a ∈ U ∨ b ∈ U

abbrev FreeCover {n : ℕ} (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) : Prop :=
  ∀ a b, G.Adj a b → Free G a → a ∈ T ∨ b ∈ T

theorem free_neighbor {n : ℕ} {G : SimpleGraph (Fin n)} (h2 : AtMostTwo G)
    {a b : Fin n} (hab : G.Adj a b) (ha : Free G a) : Free G b := by
  intro r p q hr hpq hbp hbq hrp hrq
  rcases (h2 b p q a hbp hbq hab.symm).resolve_left hpq with h | h
  · subst p
    exact ha q b r hpq.symm hr.symm hbp.symm hrp.symm hbq.symm hrq.symm
  · subst q
    exact ha p b r hpq hr.symm hbq.symm hrq.symm hbp.symm hrp.symm

theorem free_of_leaf {n : ℕ} {G : SimpleGraph (Fin n)} {a : Fin n}
    (h : ¬ TwoNeighbors G a) : Free G a :=
  fun _ p q _ hpq hp hq _ _ => h ⟨p,q,hpq,hp,hq⟩

theorem neighbor_count {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h2 : AtMostTwo G) (a : Fin n) : (G.neighborFinset a).card ≤ 2 := by
  by_cases h : TwoNeighbors G a
  · obtain ⟨p,q,hpq,hp,hq⟩ := h
    apply le_trans (Finset.card_le_card (t := {p,q}) ?_) Finset.card_le_two
    intro r hr
    have d := (h2 a p q r hp hq ((G.mem_neighborFinset a r).1 hr)).resolve_left hpq
    rcases d with rfl | rfl <;> simp
  · suffices (G.neighborFinset a).card ≤ 1 by omega
    apply Finset.card_le_one.mpr
    intro p hp q hq
    by_contra hpq
    exact h ⟨p,q,hpq,(G.mem_neighborFinset a p).1 hp,(G.mem_neighborFinset a q).1 hq⟩

theorem incident_image {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    (G.edgeFinset.filter fun e => v ∈ e) ⊆ (G.neighborFinset v).image (fun w => s(v,w)) := by
  intro e he
  obtain ⟨hg,hv⟩ := Finset.mem_filter.1 he
  obtain ⟨w,rfl⟩ := Sym2.mem_iff_exists.1 hv
  exact Finset.mem_image.2 ⟨w,(G.mem_neighborFinset v w).2 ((G.mem_edgeSet).1
    (SimpleGraph.mem_edgeFinset.1 hg)),rfl⟩

theorem edges_le_active {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h2 : AtMostTwo G) : G.edgeFinset.card ≤ (activeVerts G).card := by
  classical
  have two (e : Sym2 (Fin n)) (he : e ∈ G.edgeFinset) :
      ((activeVerts G).filter fun a => a ∈ e).card = 2 := by
    induction e using Sym2.inductionOn with
    | _ a b =>
      have hab : G.Adj a b := G.mem_edgeSet.1 (SimpleGraph.mem_edgeFinset.1 he)
      have ha : a ∈ activeVerts G := mem_active.2 ⟨b,hab⟩
      have hb : b ∈ activeVerts G := mem_active.2 ⟨a,hab.symm⟩
      have h : ((activeVerts G).filter fun x => x ∈ s(a,b)) = {a,b} := by
        ext x
        simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨And.right,fun hx => ⟨hx.elim (fun h => h ▸ ha) (fun h => h ▸ hb),hx⟩⟩
      rw [h, Finset.card_pair hab.ne]
  have bound : G.edgeFinset.card * 2 ≤ (activeVerts G).card * 2 := calc
    _ = ∑ e ∈ G.edgeFinset, ∑ a ∈ activeVerts G, (if a ∈ e then 1 else 0 : ℕ) := by
      simp only [Finset.sum_boole, Nat.cast_id]
      rw [Finset.sum_congr rfl two]
      simp
    _ = _ := Finset.sum_comm
    _ ≤ ∑ _a ∈ activeVerts G, 2 := by
      apply Finset.sum_le_sum
      intro a _
      rw [Finset.sum_boole, Nat.cast_id]
      exact (Finset.card_le_card (incident_image G a)).trans
        (Finset.card_image_le.trans (neighbor_count G h2 a))
    _ = _ := by simp
  omega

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

def remainingCover {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset (Fin n)) : Finset (Fin n) := U.filter (TwoNeighbors G)

theorem two_before_cut {n : ℕ} {G : SimpleGraph (Fin n)} {v a : Fin n}
    (h : TwoNeighbors (cutVertex G v) a) : TwoNeighbors G a := by
  obtain ⟨p,q,hd,hp,hq⟩ := h
  exact ⟨p,q,hd,hp.1,hq.1⟩

theorem free_before_cut {n : ℕ} {G : SimpleGraph (Fin n)} {v a : Fin n}
    (hv : Free G v) (ha : Free (cutVertex G v) a) : Free G a := by
  intro r p q hr hpq hap haq hrp hrq
  have av : a ≠ v := by
    rintro rfl
    exact hv r p q hr hpq hap haq hrp hrq
  have rv : r ≠ v := by
    rintro rfl
    exact hv a p q hr.symm hpq hrp hrq hap haq
  have pv : p ≠ v := by
    rintro rfl
    exact hv q a r hpq.symm hr.symm hap.symm hrp.symm haq.symm hrq.symm
  have qv : q ≠ v := by
    rintro rfl
    exact hv p a r hpq hr.symm haq.symm hrq.symm hap.symm hrp.symm
  exact ha r p q hr hpq ⟨hap,av,pv⟩ ⟨haq,av,qv⟩ ⟨hrp,rv,pv⟩ ⟨hrq,rv,qv⟩

theorem cut_inner_cover {n : ℕ} {G : SimpleGraph (Fin n)} {U : Finset (Fin n)}
    (hU : InnerCover G U) (v : Fin n) (hv : Free G v) [DecidableRel (cutVertex G v).Adj] :
    InnerCover (cutVertex G v) (remainingCover (cutVertex G v) U) := by
  intro a b ha hb hab
  exact (hU a b ⟨two_before_cut ha.1,free_before_cut hv ha.2⟩
    ⟨two_before_cut hb.1,free_before_cut hv hb.2⟩ hab.1).imp
    (fun h => Finset.mem_filter.2 ⟨h,ha.1⟩) (fun h => Finset.mem_filter.2 ⟨h,hb.1⟩)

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

theorem cut_budget {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h2 : AtMostTwo G) (U : Finset (Fin n)) (hU : InnerCover G U) (u v : Fin n)
    (huv : G.Adj u v) (hu : ¬ TwoNeighbors G u) (hv : v ∉ U)
    [DecidableRel (cutVertex G v).Adj] :
    (activeVerts (cutVertex G v)).card + (remainingCover (cutVertex G v) U).card +
      (G.neighborFinset v).card + 1 ≤ (activeVerts G).card + U.card := by
  classical
  let H := cutVertex G v
  let B := activeVerts H
  let A := activeVerts G
  let W := remainingCover H U
  have subA : B ⊆ A := cut_active_subset G v
  have subU : W ⊆ U := Finset.filter_subset _ _
  have charge : insert v (G.neighborFinset v) ⊆ (A \ B) ∪ (U \ W) := by
    intro w hw
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.2
        ⟨mem_active.2 ⟨u,huv.symm⟩,cut_center_inactive G _⟩)
    have hvw := (G.mem_neighborFinset v w).1 hw
    by_cases hb : w ∈ B
    · obtain ⟨p,hp⟩ := mem_active.1 hb
      have hp' : (cutVertex G v).Adj w p := hp
      have tw : TwoNeighbors G w := ⟨p,v,hp'.2.2,hp'.1,hvw.symm⟩
      have huw : u ≠ w := fun e => hu (e ▸ tw)
      have tv : TwoNeighbors G v := ⟨u,w,huw,huv.symm,hvw⟩
      have fv := free_neighbor h2 huv (free_of_leaf hu)
      have hwU := (hU v w ⟨tv,fv⟩ ⟨tw,free_neighbor h2 hvw fv⟩ hvw).resolve_left hv
      apply Finset.mem_union_right
      apply Finset.mem_sdiff.2
      refine ⟨hwU,?_⟩
      intro hwW
      obtain ⟨p,q,hpq,hp,hq⟩ := (Finset.mem_filter.1 hwW).2
      exact (h2 w p q v hp.1 hq.1 hvw.symm).elim hpq
        (fun h => h.elim hp.2.2 hq.2.2)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨mem_active.2 ⟨v,hvw.symm⟩,hb⟩)
  have hc := (Finset.card_le_card charge).trans (Finset.card_union_le _ _)
  rw [Finset.card_insert_of_notMem (by simp)] at hc
  have ca := Finset.card_sdiff_add_card_inter A B
  have cu := Finset.card_sdiff_add_card_inter U W
  rw [Finset.inter_eq_right.mpr subA] at ca
  rw [Finset.inter_eq_right.mpr subU] at cu
  change B.card + W.card + (G.neighborFinset v).card + 1 ≤ A.card + U.card
  omega

theorem lift_cut_cover {n : ℕ} {G : SimpleGraph (Fin n)} {v : Fin n} {T : Finset (Fin n)}
    (hT : FreeCover (cutVertex G v) T) :
    FreeCover G (insert v T) := by
  intro a b hab fa
  by_cases ha : a = v
  · exact Or.inl (Finset.mem_insert.2 (Or.inl ha))
  by_cases hb : b = v
  · exact Or.inr (Finset.mem_insert.2 (Or.inl hb))
  exact (hT a b ⟨hab,ha,hb⟩ (fun r p q hr hd h₁ h₂ h₃ h₄ =>
    fa r p q hr hd h₁.1 h₂.1 h₃.1 h₄.1)).imp (Finset.mem_insert_of_mem) (Finset.mem_insert_of_mem)

theorem transfer_active {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h2 : AtMostTwo G) (U : Finset (Fin n)) (hU : InnerCover G U) :
    ∃ T : Finset (Fin n), FreeCover G T ∧
      G.edgeFinset.card + T.card ≤ (activeVerts G).card + U.card := by
  classical
  by_cases hx : ∃ u v, G.Adj u v ∧ ¬ TwoNeighbors G u ∧ v ∉ U
  · obtain ⟨u,v,huv,hu,hv⟩ := hx
    let H := cutVertex G v
    have hH : AtMostTwo H := fun a p q r hp hq hr => h2 a p q r hp.1 hq.1 hr.1
    obtain ⟨T,hT,hcost⟩ := transfer_active H hH (remainingCover H U) (cut_inner_cover hU v (free_neighbor h2 huv (free_of_leaf hu)))
    refine ⟨insert v T,lift_cut_cover hT,?_⟩
    have he := cut_edges G v
    have hb := cut_budget G h2 U hU u v huv hu hv
    have ht := Finset.card_insert_le v T
    change H.edgeFinset.card + T.card ≤ (activeVerts H).card + (remainingCover H U).card at hcost
    change G.edgeFinset.card ≤ H.edgeFinset.card + (G.neighborFinset v).card at he
    change (activeVerts H).card + (remainingCover H U).card + (G.neighborFinset v).card + 1 ≤ _ at hb
    omega
  · refine ⟨U,?_,Nat.add_le_add_right (edges_le_active G h2) _⟩
    intro a b hab fa
    by_contra! h
    have ha : TwoNeighbors G a := by
      by_contra hn
      exact hx ⟨a,b,hab,hn,h.2⟩
    have hb : TwoNeighbors G b := by
      by_contra hn
      exact hx ⟨b,a,hab.symm,hn,h.1⟩
    exact (hU a b ⟨ha,fa⟩ ⟨hb,free_neighbor h2 hab fa⟩ hab).elim h.1 h.2
termination_by (activeVerts G).card
decreasing_by
  classical
  exact cut_decreases G u v huv

theorem separate_neighbors {n : ℕ} (G : SimpleGraph (Fin n))
    (a : Fin n) (ha : TwoNeighbors G a ∧ Free G a) (r : Fin n) (har : a ≠ r) (hn : ¬ G.Adj a r) :
    ∃ p, G.Adj a p ∧ p ≠ r ∧ ¬ G.Adj r p := by
  obtain ⟨p,q,hpq,hp,hq⟩ := ha.1
  by_cases hrp : G.Adj r p
  · exact ⟨q,hq,fun e => hn (e ▸ hq),fun hrq => ha.2 r p q har.symm hpq hp hq hrp hrq⟩
  · exact ⟨p,hp,fun e => hn (e ▸ hp),hrp⟩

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

theorem extension_square {n : ℕ} (a b c d : Fin n) {F : Signal n}
    (e : ∀ x, ((x a || x c) && (x b || x d)) = F x) : Extension F 4 := by
  intro gs fs hs hm
  obtain ⟨h₁, m₁, v₁⟩ := upper_gate hs hm .or (Or.inr rfl) (val_in fs a) (val_in fs c)
  obtain ⟨h₂, m₂, v₂⟩ := upper_gate h₁ m₁ .or (Or.inr rfl) (val_in _ b) (val_in _ d)
  obtain ⟨h₃, m₃, v₃⟩ := upper_gate h₂ m₂ .and (Or.inl rfl) (val_ext v₁ _) v₂
  have v := val_congr v₃ (fun x => by simpa [GateOp.eval] using e x)
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h₃ m₃ v
  exact ⟨_, _, _, h₃, m₃, v, by simp⟩

abbrev graphValue {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Signal n :=
  NestedCover.graphFun G ∅

theorem graph_on {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Fin n → Bool) :
    graphValue G x = true ↔ ∃ u v, G.Adj u v ∧ x u = true ∧ x v = true := by
  simp [graphValue,NestedCover.graphFun]

theorem covered_budget {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T : Finset (Fin n))
    (hc : ∀ u v, G.Adj u v → u ∈ T ∨ v ∈ T) : Budget (graphValue G) (G.edgeFinset.card + T.card) := by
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

def outsideGraph {n : ℕ} (G : SimpleGraph (Fin n)) (D : Fin n → Prop) : SimpleGraph (Fin n) where
  Adj u v := G.Adj u v ∧ ¬ D u ∧ ¬ D v
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

theorem outside_cover {n : ℕ} {G : SimpleGraph (Fin n)} {D : Fin n → Prop} {T : Finset (Fin n)}
    (hc : FreeCover G T) (closed : ∀ u v, G.Adj u v → D u → D v) :
    FreeCover (outsideGraph G D) T := by
  intro u v huv hf
  apply hc u v huv.1
  intro r p q hr hpq hup huq hrp hrq
  have np : ¬ D p := fun h => huv.2.1 (closed p u hup.symm h)
  have nq : ¬ D q := fun h => huv.2.1 (closed q u huq.symm h)
  have nr : ¬ D r := fun h => np (closed r p hrp h)
  exact hf r p q hr hpq ⟨hup,huv.2.1,np⟩ ⟨huq,huv.2.1,nq⟩ ⟨hrp,nr,np⟩ ⟨hrq,nr,nq⟩

abbrev Side {n : ℕ} (a r u : Fin n) : Prop := u = a ∨ u = r

theorem side_edges {n : ℕ} {G : SimpleGraph (Fin n)} (h2 : AtMostTwo G) {a r p q : Fin n}
    (hpq : p ≠ q) (hap : G.Adj a p) (haq : G.Adj a q) (hrp : G.Adj r p) (hrq : G.Adj r q) :
    ∀ u v, Side a r u → G.Adj u v → Side p q v := by
  rintro u v (rfl | rfl) h
  · exact ((h2 _ p q v hap haq h).resolve_left hpq).imp Eq.symm Eq.symm
  · exact ((h2 _ p q v hrp hrq h).resolve_left hpq).imp Eq.symm Eq.symm

theorem square_edge_count {n : ℕ} (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel H.Adj]
    {a r p q : Fin n} (har : a ≠ r) (hpq : p ≠ q) (hap : G.Adj a p) (haq : G.Adj a q)
    (hrp : G.Adj r p) (hrq : G.Adj r q) (sub : ∀ u v, H.Adj u v → G.Adj u v)
    (outside : ∀ u v, H.Adj u v → ¬ Side a r u) :
    H.edgeFinset.card + 4 ≤ G.edgeFinset.card := by
  classical
  let I : Finset (Sym2 (Fin n)) := {s(a,p),s(a,q),s(r,p),s(r,q)}
  have ci : I.card = 4 := by
    simp [I,Finset.card_insert_of_notMem,har,hpq,hap.ne,haq.ne,hrq.ne,
      hrp.ne.symm,hrq.ne.symm,hap.ne.symm]
  have insert_edges : I ⊆ G.edgeFinset := by
    intro e he
    simp only [I,Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;>
      simp only [SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet] <;> assumption
  have inside : H.edgeFinset ⊆ G.edgeFinset := by
    intro e
    induction e using Sym2.inductionOn with
    | _ u v =>
      simpa only [SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet] using sub u v
  have disj : Disjoint H.edgeFinset I := by
    apply Finset.disjoint_left.2
    intro e hH hI
    simp only [I,Finset.mem_insert,Finset.mem_singleton] at hI
    rcases hI with rfl | rfl | rfl | rfl <;>
      simp only [SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet] at hH
    · exact outside _ _ hH (Or.inl rfl)
    · exact outside _ _ hH (Or.inl rfl)
    · exact outside _ _ hH (Or.inr rfl)
    · exact outside _ _ hH (Or.inr rfl)
  have bound := Finset.card_le_card (Finset.union_subset inside insert_edges)
  rwa [Finset.card_union_of_disjoint disj,ci] at bound

theorem square_value {n : ℕ} (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (a r p q : Fin n)
    (splitEdge : ∀ u v, G.Adj u v ↔ H.Adj u v ∨ (Side a r u ∧ Side p q v) ∨
      (Side a r v ∧ Side p q u)) (x : Fin n → Bool) :
    (graphValue H x || ((x a || x r) && (x p || x q))) = graphValue G x := by
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true,Bool.and_eq_true,graph_on]
  have lit {i j : Fin n} : (x i = true ∨ x j = true) ↔ ∃ u, Side i j u ∧ x u = true := by
    constructor
    · rintro (hi | hj)
      · exact ⟨i,Or.inl rfl,hi⟩
      · exact ⟨j,Or.inr rfl,hj⟩
    · rintro ⟨u,rfl | rfl,h⟩
      · exact Or.inl h
      · exact Or.inr h
  rw [lit,lit (i := p) (j := q)]
  constructor
  · rintro (⟨u,v,h,hu,hv⟩ | ⟨⟨u,hs,hu⟩,v,ht,hv⟩)
    · exact ⟨u,v,(splitEdge u v).2 (Or.inl h),hu,hv⟩
    · exact ⟨u,v,(splitEdge u v).2 (Or.inr (Or.inl ⟨hs,ht⟩)),hu,hv⟩
  · rintro ⟨u,v,h,hu,hv⟩
    rcases (splitEdge u v).1 h with hh | ⟨hs,ht⟩ | ⟨hs,ht⟩
    · exact Or.inl ⟨u,v,hh,hu,hv⟩
    · exact Or.inr ⟨⟨u,hs,hu⟩,v,ht,hv⟩
    · exact Or.inr ⟨⟨v,hs,hv⟩,u,ht,hu⟩

theorem budget_mono {n k m : ℕ} {F : Signal n} (h : Budget F k) (le : k ≤ m) :
    Budget F m := by
  rcases h with hz | ⟨gs,fs,o,hs,hm,hv,hk⟩
  · exact Or.inl hz
  · exact Or.inr ⟨gs,fs,o,hs,hm,hv,hk.trans le⟩

theorem graph_budget {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h2 : AtMostTwo G) (T : Finset (Fin n)) (hT : FreeCover G T) :
    Budget (graphValue G) (G.edgeFinset.card + T.card) := by
  classical
  by_cases square : ∃ a r p q, r ≠ a ∧ p ≠ q ∧ G.Adj a p ∧ G.Adj a q ∧ G.Adj r p ∧ G.Adj r q
  swap
  · apply covered_budget
    exact fun u v h => hT u v h (fun r p q hr hpq h₁ h₂ h₃ h₄ =>
      square ⟨u,r,p,q,hr,hpq,h₁,h₂,h₃,h₄⟩)
  obtain ⟨a,r,p,q,hra,hpq,hap,haq,hrp,hrq⟩ := square
  let D u := Side a r u ∨ Side p q u
  let H := outsideGraph G D
  have leftSide := side_edges h2 hpq hap haq hrp hrq
  have rightSide := side_edges h2 hra.symm hap.symm hrp.symm haq.symm hrq.symm
  have closed (u v : Fin n) (h : G.Adj u v) (hu : D u) : D v :=
    hu.elim (fun hs => Or.inr (leftSide u v hs h)) (fun hs => Or.inl (rightSide u v hs h))
  have hH : AtMostTwo H := fun u i j k hi hj hk => h2 u i j k hi.1 hj.1 hk.1
  have hc : FreeCover H T := outside_cover hT closed
  have cost := square_edge_count G H hra.symm hpq hap haq hrp hrq
    (fun _ _ h => h.1) (fun _ _ h hs => h.2.1 (Or.inl hs))
  have rest := graph_budget H hH T hc
  have cross (u v : Fin n) (hu : Side a r u) (hv : Side p q v) : G.Adj u v := by
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> assumption
  have splitEdge (u v : Fin n) : G.Adj u v ↔ H.Adj u v ∨ (Side a r u ∧ Side p q v) ∨
      (Side a r v ∧ Side p q u) := by
    constructor
    · intro h
      by_cases hu : D u
      · rcases hu with hl | hr
        · exact Or.inr (Or.inl ⟨hl,leftSide u v hl h⟩)
        · exact Or.inr (Or.inr ⟨rightSide u v hr h,hr⟩)
      · exact Or.inl ⟨h,hu,fun hv => hu (closed v u h.symm hv)⟩
    · rintro (hh | ⟨hu,hv⟩ | ⟨hv,hu⟩)
      · exact hh.1
      · exact cross u v hu hv
      · exact (cross v u hv hu).symm
  exact budget_mono (budget_extend rest (extension_square a p r q (fun _ => rfl))
    (square_value G H a r p q splitEdge)) (by omega)
termination_by G.edgeFinset.card
decreasing_by
  classical
  change H.edgeFinset.card < G.edgeFinset.card
  omega

theorem graph_test_upper {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h2 : AtMostTwo G) (T : Finset (Fin n)) (hT : FreeCover G T) :
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ G.edgeFinset.card + T.card - 1 ∧
      (∀ a : Fin n, C.eval (List.ofFn fun i : Fin n => decide (i = a)) = false) ∧
      (∀ a b : Fin n, a ≠ b → C.eval (List.ofFn fun i : Fin n => decide (i = a ∨ i = b)) =
        decide (G.Adj a b)) := by
  obtain ⟨C,hm,hs,he⟩ : ∃ C : Circuit, Monotone2 C ∧ C.size ≤ G.edgeFinset.card + T.card - 1 ∧
      ∀ x, C.eval (List.ofFn x) = graphValue G x := by
    rcases graph_budget G h2 T hT with hz | ⟨gs,fs,o,hsem,hm,hv,hl⟩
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

theorem degree_two_all (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h2 : AtMostTwo G) (c : ℕ) :
    (∃ C : Circuit, Monotone2 C ∧ C.size ≤ c ∧
      (∀ a : Fin n, C.eval (List.ofFn fun i : Fin n => decide (i = a)) = false) ∧
      (∀ a b : Fin n, a ≠ b → C.eval (List.ofFn fun i : Fin n => decide (i = a ∨ i = b)) =
        decide (G.Adj a b))) ↔
      ∃ T : Finset (Fin n), FreeCover G T ∧ G.edgeFinset.card + T.card ≤ c + 1 := by
  constructor
  · rintro ⟨C,hm,hc,h1,hp⟩
    obtain ⟨U,hU,hcost⟩ := graph_lower_part n G (fun a => TwoNeighbors G a ∧ Free G a)
      (fun _ h => h.1) (separate_neighbors G) C hm h1
      (by intro a b hab; rw [hp a b hab,decide_eq_true_eq])
    obtain ⟨T,hT,hb⟩ := transfer_active G h2 U hU
    exact ⟨T,hT,by omega⟩
  · rintro ⟨T,hT,hb⟩
    obtain ⟨C,hm,hc,h1,hp⟩ := graph_test_upper G h2 T hT
    exact ⟨C,hm,by omega,h1,hp⟩

theorem wf_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wf gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wf], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wf (g :: gs) w =
      wf gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wf_list (gs : List Gate) (w : List Bool) :
    (wf gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wf_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wf (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wf gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wf_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

def Constant {α : Type} (p : α → Bool) : Prop := ∃ b, p = fun _ => b

def Killed (ρ : (ℕ → Bool) → (ℕ → Bool)) (e : Ent) : Prop :=
  Constant (e.2.1 ∘ ρ) ∨ Constant (e.2.2.1 ∘ ρ)

theorem src_cons {L : List Ent} {u : Fn} (e : Ent) (h : Src L u) : Src (e :: L) u := by
  rcases h with h | ⟨d, hd, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨d, List.mem_cons_of_mem _ hd, rfl⟩

theorem src_head (L : List Ent) (e : Ent) : Src (e :: L) e.1 :=
  Or.inr ⟨e, List.mem_cons_self, rfl⟩

theorem const_bop {α : Type} (a : Bool) (p q : α → Bool) (h : Constant p ∨ Constant q) :
    Constant (fun x => bop a (p x) (q x)) ∨
      (fun x => bop a (p x) (q x)) = p ∨ (fun x => bop a (p x) (q x)) = q := by
  rcases h with ⟨b,rfl⟩ | ⟨b,rfl⟩ <;> cases a <;> cases b <;> simp [bop, Constant]

theorem fold_program (ρ : (ℕ → Bool) → (ℕ → Bool))
    (hρ : ∀ i, Triv (Proj i ∘ ρ)) (L : List Ent) (hv : Valid L) :
    ∃ K : List Ent, Valid K ∧ K.length + (L.filter (fun e => decide (Killed ρ e))).length ≤ L.length ∧
      ∀ f, Src L f → Src K (f ∘ ρ) := by
  classical
  have ht {u : Fn} (h : Triv u) : Triv (u ∘ ρ) := by
    rcases h with ⟨b,rfl⟩ | ⟨i,rfl⟩
    · exact Or.inl ⟨b,rfl⟩
    · exact hρ i
  induction L with
  | nil =>
    refine ⟨[], trivial, by simp, ?_⟩
    rintro f (h | ⟨d,hd,-⟩)
    · exact Or.inl (ht h)
    · simp at hd
  | cons e L ih =>
    obtain ⟨K,hK,hl,hs⟩ := ih hv.1
    let p := e.2.1 ∘ ρ
    let q := e.2.2.1 ∘ ρ
    have hp : Src K p := hs _ hv.2.2.1
    have hq : Src K q := hs _ hv.2.2.2
    have he : e.1 ∘ ρ = fun x => bop e.2.2.2 (p x) (q x) := by rw [hv.2.1]; rfl
    have cover {J : List Ent} (hf : Src J (e.1 ∘ ρ))
        (hj : ∀ u, Src K u → Src J u) : ∀ f, Src (e :: L) f → Src J (f ∘ ρ) := by
      rintro f (h | ⟨d,hd,rfl⟩)
      · exact Or.inl (ht h)
      · rcases List.mem_cons.mp hd with rfl | hd
        · exact hf
        · exact hj _ (hs _ (Or.inr ⟨d,hd,rfl⟩))
    by_cases h : Killed ρ e
    · refine ⟨K,hK,by simp [h]; omega, cover ?_ (fun _ t => t)⟩
      rw [he]
      rcases const_bop e.2.2.2 p q h with t | eq | eq
      · exact Or.inl (Or.inl t)
      · rwa [eq]
      · rwa [eq]
    · let d : Ent := (e.1 ∘ ρ,p,q,e.2.2.2)
      refine ⟨d :: K,⟨hK,he,hp,hq⟩,?_,cover (src_head K d) (fun _ => src_cons d)⟩
      simp [h]
      omega

def lift {n : ℕ} (N : Finset (Fin n)) (x : Fin n → Bool) (k : ℕ) : Bool :=
  if h : k < n then x ⟨k,h⟩ else
  if h : k - n < n then decide (⟨k-n,h⟩ ∈ N) && !x ⟨k-n,h⟩ else false

@[simp] theorem lift_pos {n} (N : Finset (Fin n)) (x : Fin n → Bool) (i : Fin n) :
    lift N x i = x i := by simp [lift,i.isLt]

@[simp] theorem lift_neg {n} (N : Finset (Fin n)) (x : Fin n → Bool) (i : Fin n) :
    lift N x (n + i) = (decide (i ∈ N) && !x i) := by
  simp [lift,show ¬ n + i.val < n by omega,i.isLt]

theorem lift_big {n} (N : Finset (Fin n)) (x : Fin n → Bool) {k} (h : n+n ≤ k) :
    lift N x k = false := by simp [lift,show ¬ k < n by omega,show ¬ k-n < n by omega]

theorem coord_cases {n k : ℕ} : (∃ i : Fin n, k = i.val) ∨
    (∃ i : Fin n, k = n + i.val) ∨ n+n ≤ k := by
  by_cases h : k < n
  · exact Or.inl ⟨⟨k,h⟩,rfl⟩
  by_cases h' : k - n < n
  · exact Or.inr (Or.inl ⟨⟨k-n,h'⟩,by dsimp; omega⟩)
  · omega

def one {n} (a i : Fin n) := decide (i = a)

def two {n} (a b i : Fin n) := decide (i = a ∨ i = b)

def Pass {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (N A : Finset (Fin n)) (f : Fn) : Prop :=
  (∀ a ∈ A, f (lift N (one a)) = false) ∧
  ∀ a ∈ A, ∀ b ∈ A, a ≠ b → f (lift N (two a b)) = decide (G.Adj a b)

def freeze {n} (v : Fin n) (b : Bool) (y : ℕ → Bool) (k : ℕ) : Bool :=
  if k = v.val then false else if k = n + v.val then b else y k

theorem freeze_triv {n} (v : Fin n) (b : Bool) (i : ℕ) : Triv (Proj i ∘ freeze v b) := by
  by_cases h : i = v.val
  · exact Or.inl ⟨false,by funext y; simp [freeze,h]⟩
  by_cases h' : i = n + v.val
  · exact Or.inl ⟨b,by funext y; change freeze v b y i = _; rw [freeze]; rw [ite_eq_right h,ite_eq_left h']⟩
  · exact Or.inr ⟨i,by funext y; change freeze v b y i = _; rw [freeze]; rw [ite_eq_right h,ite_eq_right h']⟩

def clearAt {n} (v : Fin n) (x : Fin n → Bool) (i : Fin n) := if i = v then false else x i

theorem freeze_lift {n} (v : Fin n) (N : Finset (Fin n)) (x : Fin n → Bool) :
    freeze v (decide (v ∈ N)) (lift (N.erase v) x) = lift N (clearAt v x) := by
  funext k
  rcases coord_cases (n := n) (k := k) with ⟨i,rfl⟩ | ⟨i,rfl⟩ | hk
  · have ht : i.val ≠ n + v.val := by omega
    by_cases hi : i = v <;> simp [freeze,clearAt,ht,Fin.val_eq_val,hi]
  · have ht : n + i.val ≠ v.val := by omega
    by_cases hi : i = v <;> simp [freeze,clearAt,ht,Fin.val_eq_val,hi]; omega
  · have h1 : k ≠ v.val := by omega
    have h2 : k ≠ n + v.val := by omega
    simp [freeze,h1,h2,lift_big _ _ hk]

theorem clear_fixed {n} {v : Fin n} {x : Fin n → Bool} (hx : x v = false) : clearAt v x = x := by
  funext i; by_cases hi : i = v <;> simp [clearAt,hi,hx]

theorem pass_freeze {n} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {N A : Finset (Fin n)}
    {f : Fn} (h : Pass G N A f) (v : Fin n) :
    Pass G (N.erase v) (A.erase v) (f ∘ freeze v (decide (v ∈ N))) := by
  constructor
  · intro a ha
    obtain ⟨hne,ha⟩ := Finset.mem_erase.mp ha
    simpa [Function.comp_apply,freeze_lift,clear_fixed (show one a v = false by simp [one,Ne.symm hne])]
      using h.1 a ha
  · intro a ha b hb hab
    obtain ⟨hna,ha⟩ := Finset.mem_erase.mp ha
    obtain ⟨hnb,hb⟩ := Finset.mem_erase.mp hb
    simpa [Function.comp_apply,freeze_lift,clear_fixed (show two a b v = false by simp [two,Ne.symm hna,Ne.symm hnb])]
      using h.2 a ha b hb hab

theorem src_mono {L : List Ent} {f : Fn} (h : Valid L) (hs : Src L f) : Mono f := by
  rcases hs with ht | ⟨e,he,rfl⟩
  · exact triv_mono ht
  · exact mono_ent h he

theorem pass_nontriv {n} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {N A : Finset (Fin n)}
    {f : Fn} (h : Pass G N A f) {a b} (ha : a ∈ A) (hb : b ∈ A) (he : G.Adj a b) :
    ¬ Triv f := by
  have hp := h.2 a ha b hb he.ne
  have h1 := h.1 a ha
  have h2 := h.1 b hb
  simp only [he,decide_true] at hp
  rintro (⟨c,rfl⟩ | ⟨k,rfl⟩)
  · simp_all
  · rcases coord_cases (n := n) (k := k) with ⟨i,rfl⟩ | ⟨i,rfl⟩ | hk
    · simp_all [one,two]
    · simp_all [one,two]
    · simp [lift_big _ _ hk] at hp

theorem propagate {L : List Ent} {f : Fn} (hL : Valid L) (hf : Src L f) (hn : ¬ Triv f)
    (P : Fn → Prop) (k : ℕ) (ht : ∀ u, Triv u → u ≠ Proj k → P u)
    (hb : ∀ a u v, P u → P v → P (fun y => bop a (u y) (v y)))
    (hr : ∀ e ∈ L, Reads e (Proj k) → P e.1) : P f := by
  rcases hf with h | ⟨d,hd,rfl⟩
  · exact (hn h).elim
  apply chain P hb L hL _ d hd
  intro e he
  by_cases h : Reads e (Proj k)
  · exact Or.inl (hr e he h)
  · exact Or.inr ⟨fun t => ht _ t (fun eq => h (Or.inl eq)),
      fun t => ht _ t (fun eq => h (Or.inr eq))⟩

theorem ignore_negative {n} {N : Finset (Fin n)} {v : Fin n} {f : Fn} {L : List Ent}
    (hv : Valid L) (hs : Src L f) (hn : ¬ Triv f)
    (hr : ¬ ∃ e ∈ L, Reads e (Proj (n+v.val))) (x : Fin n → Bool) :
    f (lift (N.erase v) x) = f (lift N x) := by
  apply propagate hv hs hn (fun u => u (lift (N.erase v) x) = u (lift N x)) (n+v.val)
  · rintro u (⟨c,rfl⟩ | ⟨k,rfl⟩) h
    · rfl
    · rcases coord_cases (n := n) (k := k) with ⟨i,rfl⟩ | ⟨i,rfl⟩ | hk
      · simp
      · have hi : i ≠ v := by rintro rfl; exact h rfl
        simp [hi]
      · simp [lift_big _ _ hk]
  · exact fun a _ _ h1 h2 => congrArg₂ (bop a) h1 h2
  · exact fun e he h => (hr ⟨e,he,h⟩).elim

theorem valid_eq {L : List Ent} (hv : Valid L) {e : Ent} (he : e ∈ L) :
    e.1 = fun y => bop e.2.2.2 (e.2.1 y) (e.2.2.1 y) := by
  induction L with
  | nil => simp at he
  | cons d L ih =>
    rcases List.mem_cons.mp he with rfl | he
    · exact hv.2.1
    · exact ih hv.1 he

theorem complementary_entry {n} {N : Finset (Fin n)} {v : Fin n} (hv : v ∈ N)
    {L : List Ent} (hL : Valid L) {e : Ent} (he : e ∈ L)
    (hp : Reads e (Proj v.val)) (hm : Reads e (Proj (n+v.val))) :
    ∀ x : Fin n → Bool, e.1 (lift N x) = !e.2.2.2 := by
  have hne : Proj v.val ≠ Proj (n+v.val) := fun eq => by have := proj_inj eq; omega
  intro x
  rw [valid_eq hL he]
  rcases hp with h | h <;> rcases hm with h' | h'
  · exact (hne (h.symm.trans h')).elim
  · rw [h,h']; simp only [lift_pos,lift_neg,hv,decide_true,Bool.true_and]
    cases e.2.2.2 <;> cases x v <;> rfl
  · rw [h,h']; simp only [lift_pos,lift_neg,hv,decide_true,Bool.true_and]
    cases e.2.2.2 <;> cases x v <;> rfl
  · exact (hne (h.symm.trans h')).elim

theorem positive_reader {n} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {N A : Finset (Fin n)} {f : Fn} {L : List Ent} (hL : Valid L) (hs : Src L f)
    (h : Pass G N A f) {v j : Fin n} (hv : v ∈ N) (ha : v ∈ A) (hj : j ∈ A) (hadj : G.Adj v j) :
    ∃ e ∈ L, Reads e (Proj v.val) ∧ ¬ Reads e (Proj (n+v.val)) := by
  by_contra hr
  let P (u : Fn) := u (lift N (two v j)) = true → u (lift N (one j)) = true
  have pf : P f := by
    apply propagate hL hs (pass_nontriv h ha hj hadj) P v.val
    · rintro u (⟨c,rfl⟩ | ⟨k,rfl⟩) hne
      · exact id
      · dsimp [P]
        rcases coord_cases (n := n) (k := k) with ⟨i,rfl⟩ | ⟨i,rfl⟩ | hk
        · have hi : i ≠ v := by rintro rfl; exact hne rfl
          simp [two,one,hi]
        · simp [two,one]
          tauto
        · simp [lift_big _ _ hk]
    · exact fun a _ _ hp hq => bop_mono a _ _ _ _ hp hq
    · intro e he hp
      have hm : Reads e (Proj (n+v.val)) := by by_contra hm; exact hr ⟨e,he,hp,hm⟩
      simp [P,complementary_entry hv hL he hp hm]
  have hh := pf (by rw [h.2 v ha j hj hadj.ne]; exact decide_eq_true hadj)
  rw [h.1 j hj] at hh
  contradiction

theorem killed_read {n} {v : Fin n} {b : Bool} {e : Ent}
    (hr : Reads e (Proj v.val) ∨ Reads e (Proj (n+v.val))) : Killed (freeze v b) e := by
  have h1 : Constant (Proj v.val ∘ freeze v b) := ⟨false,by funext y; simp [freeze]⟩
  have h2 : Constant (Proj (n+v.val) ∘ freeze v b) := ⟨b,by
    funext y; change freeze v b y (n+v.val) = b
    rw [freeze,ite_eq_right (by omega),ite_eq_left rfl]⟩
  rcases hr with (h | h) | (h | h)
  · exact Or.inl (h ▸ h1)
  · exact Or.inr (h ▸ h1)
  · exact Or.inl (h ▸ h2)
  · exact Or.inr (h ▸ h2)

theorem length_of_two {α : Type} {x y : α} {l : List α} (hx : x ∈ l) (hy : y ∈ l) (hne : x ≠ y) :
    2 ≤ l.length := by
  cases l with
  | nil => simp at hx
  | cons a l =>
    cases l with
    | nil => simp_all
    | cons b l => simp

def Rest {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A : Finset (Fin n))
    (v : Fin n) (f : Fn) : Prop :=
  (∀ a ∈ A, f (lift ∅ (one a)) = false) ∧
  ∀ a ∈ A, ∀ b ∈ A, a ≠ b → f (lift ∅ (two a b)) = decide (a ≠ v ∧ b ≠ v ∧ G.Adj a b)

theorem empty_freeze {n} (v : Fin n) (x : Fin n → Bool) :
    freeze v false (lift ∅ x) = lift ∅ (clearAt v x) := by simpa using freeze_lift v ∅ x

theorem clear_pair {n} {a b : Fin n} (hab : a ≠ b) : clearAt a (two a b) = one b := by
  funext i
  by_cases hi : i = a <;> simp [clearAt,one,two,hi,hab]

theorem clear_single {n} (v : Fin n) : clearAt v (one v) = fun _ => false := by
  funext i
  by_cases hi : i = v <;> simp [clearAt,one,hi]

theorem clear_program {n} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {A : Finset (Fin n)}
    {v t : Fin n} (ht : t ∈ A.erase v) {L : List Ent} {f : Fn} (hv : Valid L) (hs : Src L f)
    (h : Pass G ∅ (A.erase v) f) :
    ∃ K g, Valid K ∧ Src K g ∧ K.length ≤ L.length ∧ Rest G A v g := by
  obtain ⟨K,hK,hl,hS⟩ := fold_program _ (freeze_triv v false) L hv
  refine ⟨K,_,hK,hS _ hs,by omega,?_,?_⟩
  · intro a ha
    simp only [Function.comp_apply,empty_freeze]
    by_cases hh : a = v
    · subst a
      rw [clear_single]
      cases hz : f (lift ∅ (fun _ : Fin n => false)) with
      | false => rfl
      | true =>
        have leq (k : ℕ) : lift (∅ : Finset (Fin n)) (fun _ => false) k = true →
            lift ∅ (one t) k = true := by simp [lift]
        have eq := src_mono hv hs _ _ leq hz
        rw [h.1 t ht] at eq
        contradiction
    · rw [clear_fixed (show one a v = false by simp [one,Ne.symm hh])]
      exact h.1 a (Finset.mem_erase.mpr ⟨hh,ha⟩)
  · intro a ha b hb hab
    simp only [Function.comp_apply,empty_freeze]
    by_cases ha' : a = v
    · subst a
      simp [clear_pair hab,h.1 b (Finset.mem_erase.mpr ⟨hab.symm,hb⟩)]
    by_cases hb' : b = v
    · subst b
      have eq : two a v = two v a := by funext i; simp [two,or_comm]
      simp [eq,clear_pair hab.symm,h.1 a (Finset.mem_erase.mpr ⟨hab,ha⟩)]
    · rw [clear_fixed (show two a b v = false by simp [two,Ne.symm ha',Ne.symm hb'])]
      simpa [ha',hb'] using h.2 a (Finset.mem_erase.mpr ⟨ha',ha⟩) b (Finset.mem_erase.mpr ⟨hb',hb⟩) hab

def DegreeTwo {n} (G : SimpleGraph (Fin n)) : Prop := AtMostTwo G

theorem neighbors_two {n} {G : SimpleGraph (Fin n)} (h : DegreeTwo G) {v j : Fin n} (hj : G.Adj v j) :
    ∃ k, G.Adj v k ∧ ∀ a, G.Adj v a ↔ a = j ∨ a = k := by
  by_cases he : ∃ k, G.Adj v k ∧ j ≠ k
  · obtain ⟨k,hk,hjk⟩ := he
    refine ⟨k,hk,fun a => ⟨fun ha => ?_,?_⟩⟩
    · rcases h v j k a hj hk ha with hh | hh | hh
      · contradiction
      · exact Or.inl hh.symm
      · exact Or.inr hh.symm
    · rintro (rfl | rfl) <;> assumption
  · refine ⟨j,hj,fun a => ⟨fun ha => ?_,?_⟩⟩
    · by_contra hn
      exact he ⟨a,ha,by rintro rfl; simp at hn⟩
    · rintro (rfl | rfl) <;> exact hj

theorem add_binary {L : List Ent} (hL : Valid L) {p q : Fn} (hp : Src L p) (hq : Src L q) (a : Bool) :
    ∃ K : List Ent, Valid K ∧ K.length = L.length + 1 ∧
      Src K (fun y => bop a (p y) (q y)) ∧ ∀ u, Src L u → Src K u := by
  let e : Ent := (fun y => bop a (p y) (q y),p,q,a)
  exact ⟨e :: L,⟨hL,rfl,hp,hq⟩,rfl,src_head L e,fun _ => src_cons e⟩

theorem join_star {n} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (h2 : DegreeTwo G)
    {A : Finset (Fin n)} {v j : Fin n} (hj : G.Adj v j) {L : List Ent} {f : Fn}
    (hv : Valid L) (hs : Src L f) (h : Rest G A v f) :
    ∃ K g, Valid K ∧ Src K g ∧ K.length ≤ L.length + 3 ∧ Pass G ∅ A g := by
  obtain ⟨k,hk,hjk⟩ := neighbors_two h2 hj
  have proj (M : List Ent) (i : Fin n) : Src M (Proj i.val) := Or.inl (Or.inr ⟨_,rfl⟩)
  obtain ⟨K,hK,lK,sK,cK⟩ := add_binary hv (proj L j) (proj L k) false
  obtain ⟨J,hJ,lJ,sJ,cJ⟩ := add_binary hK (proj K v) sK true
  obtain ⟨T,hT,lT,sT,-⟩ := add_binary hJ (cJ _ (cK _ hs)) sJ false
  refine ⟨T,_,hT,sT,by omega,?_,?_⟩
  · intro a ha
    simp only [bop,Bool.false_eq_true,ite_false,ite_true,h.1 a ha,lift_pos,Bool.false_or]
    by_cases he : v = a
    · subst a; simp [one,hj.ne.symm,hk.ne.symm]
    · simp [one,he]
  · intro a ha b hb hab
    simp only [bop,Bool.false_eq_true,ite_false,ite_true,h.2 a ha b hb hab,lift_pos]
    by_cases hav : a = v
    · subst a
      simp [two,hj.ne.symm,hk.ne.symm,hjk,eq_comm]
    by_cases hbv : b = v
    · subst b
      simp [two,hj.ne.symm,hk.ne.symm,G.adj_comm a v,hjk,eq_comm]
    · simp [two,hav,hbv,Ne.symm hav,Ne.symm hbv]

theorem rest_isolated {n} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {A : Finset (Fin n)}
    {v : Fin n} {f : Fn} (h : Rest G A v f) (hn : ¬ (v ∈ A ∧ ∃ j ∈ A, G.Adj v j)) :
    Pass G ∅ A f := by
  refine ⟨h.1,fun a ha b hb hab => ?_⟩
  rw [h.2 a ha b hb hab]
  congr 1
  apply propext
  refine ⟨fun t => t.2.2,fun he => ⟨?_,?_,he⟩⟩
  · rintro rfl; exact hn ⟨ha,b,hb,he⟩
  · rintro rfl; exact hn ⟨hb,a,ha,he.symm⟩

def ProgramBound {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A : Finset (Fin n))
    (k : ℕ) : Prop := ∃ (K : List Ent) (g : Fn), Valid K ∧ Src K g ∧ K.length ≤ k ∧ Pass G ∅ A g

theorem eliminate_step {n} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (h2 : DegreeTwo G)
    {N A : Finset (Fin n)} {v : Fin n} (hv : v ∈ N) {L : List Ent} {f : Fn}
    (hL : Valid L) (hs : Src L f) (h : Pass G N A f)
    (ih : ∀ B J u, Valid J → Src J u → Pass G (N.erase v) B u →
      ProgramBound G B (J.length + (N.erase v).card)) :
    ProgramBound G A (L.length + N.card) := by
  classical
  by_cases edge : ∃ a ∈ A, ∃ b ∈ A, G.Adj a b
  · obtain ⟨a,ha,b,hb,hab⟩ := edge
    have hn := pass_nontriv h ha hb hab
    have hc := Finset.card_erase_add_one hv
    by_cases hr : ∃ d ∈ L, Reads d (Proj (n+v.val))
    · obtain ⟨d,hd,hdr⟩ := hr
      let ρ := freeze v (decide (v ∈ N))
      obtain ⟨J,hJ,hl,hS⟩ := fold_program ρ (freeze_triv _ _) L hL
      obtain ⟨K,g,hK,hg,lk,hpass⟩ := ih _ _ _ hJ (hS _ hs) (pass_freeze h v)
      have ex : ∃ t, t ∈ A.erase v := by
        by_cases ht : a = v
        · exact ⟨b,Finset.mem_erase.mpr ⟨ht ▸ hab.ne.symm,hb⟩⟩
        · exact ⟨a,Finset.mem_erase.mpr ⟨ht,ha⟩⟩
      obtain ⟨t,ht⟩ := ex
      obtain ⟨M,u,hM,hu,lm,hm⟩ := clear_program ht hK hg hpass
      by_cases inc : v ∈ A ∧ ∃ j ∈ A, G.Adj v j
      · obtain ⟨hva,j,hja,hvj⟩ := inc
        obtain ⟨e,he,hep,hen⟩ := positive_reader hL hs h hv hva hja hvj
        have kill (w : Ent) (hw : w ∈ L) (hk : Killed ρ w) :
            w ∈ L.filter (fun z => decide (Killed ρ z)) := List.mem_filter.mpr ⟨hw,by simp [hk]⟩
        have twoKills := length_of_two (kill e he (killed_read (Or.inl hep)))
          (kill d hd (killed_read (Or.inr hdr))) (fun eq => hen (eq ▸ hdr))
        obtain ⟨T,z,hT,hz,lt,hp⟩ := join_star h2 hvj hM hu hm
        exact ⟨T,z,hT,hz,by omega,hp⟩
      · exact ⟨M,u,hM,hu,by omega,rest_isolated hm inc⟩
    · have hp : Pass G (N.erase v) A f := by
        refine ⟨fun i hi => (ignore_negative hL hs hn hr _).trans (h.1 i hi),?_⟩
        exact fun i hi j hj hij => (ignore_negative hL hs hn hr _).trans (h.2 i hi j hj hij)
      obtain ⟨K,u,hK,hu,lk,hp⟩ := ih _ _ _ hL hs hp
      exact ⟨K,u,hK,hu,by omega,hp⟩
  · refine ⟨[],fun _ => false,trivial,Or.inl (Or.inl ⟨false,rfl⟩),by simp,fun _ _ => rfl,?_⟩
    intro a ha b hb _
    have hn : ¬ G.Adj a b := fun he => edge ⟨a,ha,b,hb,he⟩
    simp [hn]

theorem eliminate_program {n} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (h2 : DegreeTwo G)
    (N A : Finset (Fin n)) (L : List Ent) (f : Fn) (hL : Valid L) (hs : Src L f)
    (h : Pass G N A f) : ProgramBound G A (L.length + N.card) := by
  classical
  induction N using Finset.induction_on generalizing A L f with
  | empty => exact ⟨L,f,hL,hs,by simp,h⟩
  | @insert v N hv ih =>
    apply eliminate_step h2 (v := v) (Finset.mem_insert_self _ _) hL hs h
    simpa [Finset.erase_insert hv] using ih

abbrev positive {n : ℕ} (f : Fn) : Signal n := fun x => f (lift ∅ x)

def Realizes {n} (fs : List (Signal n)) (F : Signal n) : Prop :=
  Constant F ∨ ∃ i, Val fs i F

theorem realize_triv {n} (fs : List (Signal n)) {f : Fn} (h : Triv f) :
    Realizes fs (positive f) := by
  rcases h with ⟨b,rfl⟩ | ⟨k,rfl⟩
  · exact Or.inl ⟨b,rfl⟩
  · by_cases hk : k < n
    · exact Or.inr ⟨k,val_congr (val_in fs ⟨k,hk⟩) (fun x => by exact (lift_pos ∅ x ⟨k,hk⟩).symm)⟩
    · exact Or.inl ⟨false,by funext x; simp [positive,lift,hk]⟩

theorem realize_ext {n} {fs : List (Signal n)} {F : Signal n}
    (h : Realizes fs F) (ts : List (Signal n)) : Realizes (fs ++ ts) F := by
  rcases h with h | ⟨i,hi⟩
  · exact Or.inl h
  · exact Or.inr ⟨i,val_ext hi ts⟩

theorem compile_binary {n} {gs : List Gate} {fs : List (Signal n)}
    (hs : Sem gs fs) (hm : StarMono gs) {p q : Signal n} (hp : Realizes fs p) (hq : Realizes fs q)
    (a : Bool) : ∃ gs' fs', Sem gs' fs' ∧ StarMono gs' ∧ gs'.length ≤ gs.length + 1 ∧
      Realizes fs' (fun x => bop a (p x) (q x)) ∧ ∀ F, Realizes fs F → Realizes fs' F := by
  by_cases h : Constant p ∨ Constant q
  · refine ⟨gs,fs,hs,hm,by omega,?_,fun _ => id⟩
    rcases const_bop a p q h with t | eq | eq
    · exact Or.inl t
    · rwa [eq]
    · rwa [eq]
  · obtain ⟨i,hi⟩ := hp.resolve_left (fun t => h (Or.inl t))
    obtain ⟨j,hj⟩ := hq.resolve_left (fun t => h (Or.inr t))
    let op : GateOp := if a then .and else .or
    have ho : op = .and ∨ op = .or := by cases a <;> simp [op]
    obtain ⟨hS,hM,hV⟩ := upper_gate hs hm op ho hi hj
    refine ⟨_,_,hS,hM,by simp,Or.inr ⟨_,val_congr hV ?_⟩,fun _ hf => realize_ext hf _⟩
    intro x; cases a <;> simp [op,GateOp.eval,bop]

theorem compile_positive (n : ℕ) (L : List Ent) (hv : Valid L) :
    ∃ (gs : List Gate) (fs : List (Signal n)), Sem gs fs ∧ StarMono gs ∧ gs.length ≤ L.length ∧
      ∀ f, Src L f → Realizes fs (positive f) := by
  induction L with
  | nil =>
    refine ⟨[],[],fun x => by simp [wf,V],by simp [StarMono],by simp,?_⟩
    rintro f (ht | ⟨e,he,-⟩)
    · exact realize_triv _ ht
    · simp at he
  | cons e L ih =>
    obtain ⟨gs,fs,hs,hm,hl,hR⟩ := ih hv.1
    obtain ⟨gs',fs',hs',hm',hl',hext,hkeep⟩ := compile_binary hs hm (hR _ hv.2.2.1)
      (hR _ hv.2.2.2) e.2.2.2
    refine ⟨gs',fs',hs',hm',by simp; omega,?_⟩
    rintro f (ht | ⟨d,hd,rfl⟩)
    · exact realize_triv _ ht
    · rcases List.mem_cons.mp hd with rfl | hd
      · rw [hv.2.1]; exact hext
      · exact hkeep _ (hR _ (Or.inr ⟨d,hd,rfl⟩))

def CircuitPass {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A : Finset (Fin n))
    (M : Circuit) : Prop :=
  (∀ a ∈ A, M.eval (List.ofFn (one a)) = false) ∧
  ∀ a ∈ A, ∀ b ∈ A, a ≠ b → M.eval (List.ofFn (two a b)) = decide (G.Adj a b)

theorem core {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (h2 : DegreeTwo G)
    (N A : Finset (Fin n)) (L : List Ent) (out : Fn) (hv : Valid L) (hs : Src L out)
    (h : Pass G N A out) :
    ∃ M : Circuit, Monotone2 M ∧ M.size ≤ L.length + N.card ∧ CircuitPass G A M := by
  obtain ⟨K,f,hK,hf,hl,hp⟩ := eliminate_program h2 N A L out hv hs h
  obtain ⟨gs,fs,hsem,hm,lg,hR⟩ := compile_positive n K hK
  rcases hR f hf with ⟨b,hb⟩ | ⟨i,hi⟩
  · let M : Circuit := ⟨[],n⟩
    have he (x : Fin n → Bool) : M.eval (List.ofFn x) = false :=
      List.getD_eq_default (List.ofFn x) _ (by simp [M])
    refine ⟨M,by simp [M,Monotone2],by simp [M,Circuit.size],fun a _ => he _,?_⟩
    intro a ha j hj haj
    rw [he,← hp.2 a ha j hj haj,← hp.1 a ha]
    exact (congrFun hb (one a)).trans (congrFun hb (two a j)).symm
  · let M : Circuit := ⟨gs,i⟩
    have he (x : Fin n → Bool) : M.eval (List.ofFn x) = f (lift ∅ x) := by
      show (wf gs (List.ofFn x)).getD i false = _
      rw [hsem,hi.2]
    exact ⟨M,hm,show gs.length ≤ _ by omega,
      fun a ha => (he _).trans (hp.1 a ha),fun a ha b hb hab => (he _).trans (hp.2 a ha b hb hab)⟩

def Allowed (n : ℕ) (g : Gate) : Prop :=
  ((g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) ∨
  (g.op = .not ∧ ∃ i : ℕ, i < n ∧ g.inputs = [i])

def wire {n} (gs : List Gate) (i : ℕ) : Signal n :=
  fun x => (wf gs (List.ofFn x)).getD i false

def newWire {n} (gs : List Gate) (g : Gate) : Signal n :=
  fun x => g.op.eval (g.inputs.map fun i => wire gs i x)

def Encodes {n} (L : List Ent) (N : Finset (Fin n)) (F : Signal n) : Prop :=
  ∃ f, Src L f ∧ ∀ S : Finset (Fin n), N ⊆ S → ∀ x, f (lift S x) = F x

def Tracks {n} (L : List Ent) (N : Finset (Fin n)) (gs : List Gate) : Prop :=
  ∀ i, Encodes L N (wire gs i)

theorem encodes_const {n} (L : List Ent) (N : Finset (Fin n)) (b : Bool) :
    Encodes L N (fun _ => b) :=
  ⟨fun _ => b,Or.inl (Or.inl ⟨b,rfl⟩),fun _ _ _ => rfl⟩

theorem encodes_weaken {n} {L K : List Ent} {N T : Finset (Fin n)} {F : Signal n}
    (h : Encodes L N F) (hl : ∀ f, Src L f → Src K f) (hn : N ⊆ T) : Encodes K T F := by
  obtain ⟨f,hs,he⟩ := h
  exact ⟨f,hl f hs,fun S hS => he S (hn.trans hS)⟩

theorem length_wf {n} (gs : List Gate) (x : Fin n → Bool) :
    (wf gs (List.ofFn x)).length = n + gs.length := by
  have := length_wf_list gs (List.ofFn x)
  simpa only [List.length_ofFn] using this

theorem input_wire {n} (gs : List Gate) (i : Fin n) (x : Fin n → Bool) : wire gs i x = x i := by
  change (wf gs (List.ofFn x)).getD i false = _
  rw [getD_wf _ _ _ (by simp)]
  simp

theorem snoc_track {n} {L : List Ent} {N : Finset (Fin n)} {gs : List Gate} {g : Gate}
    (h : Tracks L N gs) (hg : Encodes L N (newWire gs g)) : Tracks L N (gs ++ [g]) := by
  intro i
  by_cases hi : i = n + gs.length
  · subst i
    have eq : wire (gs ++ [g]) (n+gs.length) = (newWire gs g : Signal n) := by
      funext x
      simp only [wire,wf_snoc,newWire]
      rw [← length_wf gs x]
      simp
    rwa [eq]
  · have eq : (wire (gs ++ [g]) i : Signal n) = wire gs i := by
      funext x
      simp only [wire,wf_snoc]
      by_cases hlt : i < n + gs.length
      · exact List.getD_append _ _ _ _ (by rwa [length_wf])
      · rw [List.getD_eq_default _ _ (by simp [length_wf]; omega),
          List.getD_eq_default _ _ (by rw [length_wf]; omega)]
    rw [eq]; exact h i

theorem encode_binary_gate {n} {L : List Ent} {N : Finset (Fin n)} {gs : List Gate} {g : Gate}
    (hv : Valid L) (h : Tracks L N gs) (hop : g.op = .and ∨ g.op = .or) (hlen : g.inputs.length ≤ 2) :
    ∃ K : List Ent, Valid K ∧ K.length ≤ L.length + 1 ∧ Tracks K N (gs ++ [g]) := by
  rcases hi : g.inputs with _ | ⟨a,_ | ⟨b,_ | ⟨c,rest⟩⟩⟩
  · refine ⟨L,hv,by omega,snoc_track h ?_⟩
    have eq : (newWire gs g : Signal n) = fun _ => g.op.eval [] := by funext x; simp [newWire,hi]
    rw [eq]; exact encodes_const L N _
  · refine ⟨L,hv,by omega,snoc_track h ?_⟩
    have eq : (newWire gs g : Signal n) = wire gs a := by
      funext x; rcases hop with ho | ho <;> simp [newWire,hi,ho,GateOp.eval]
    rw [eq]; exact h a
  · obtain ⟨p,hp,ep⟩ := h a
    obtain ⟨q,hq,eq⟩ := h b
    let flag := decide (g.op = .and)
    obtain ⟨K,hK,hl,hf,hkeep⟩ := add_binary hv hp hq flag
    refine ⟨K,hK,by omega,snoc_track (fun i => encodes_weaken (h i) hkeep (subset_refl _)) ?_⟩
    refine ⟨_,hf,fun S hS x => ?_⟩
    rw [ep S hS x,eq S hS x]
    rcases hop with ho | ho <;> simp [newWire,hi,ho,flag,bop,GateOp.eval]
  · simp [hi] at hlen

theorem doubling_gates (n : ℕ) (gs : List Gate) (h : ∀ g ∈ gs, Allowed n g) :
    ∃ N : Finset (Fin n), ∃ L : List Ent, Valid L ∧ L.length + N.card ≤ gs.length ∧ Tracks L N gs := by
  induction gs using List.reverseRecOn with
  | nil =>
    refine ⟨∅,[],trivial,by simp,?_⟩
    intro i
    by_cases hi : i < n
    · exact ⟨Proj i,Or.inl (Or.inr ⟨i,rfl⟩),fun S _ x =>
        (lift_pos S x ⟨i,hi⟩).trans (input_wire [] ⟨i,hi⟩ x).symm⟩
    · refine ⟨fun _ => false,Or.inl (Or.inl ⟨false,rfl⟩),fun _ _ x => ?_⟩
      exact (List.getD_eq_default (List.ofFn x) _ (by simp; omega)).symm
  | append_singleton gs g ih =>
    obtain ⟨N,L,hL,hl,ht⟩ := ih (fun d hd => h d (List.mem_append_left _ hd))
    rcases h g (by simp) with ⟨ho,hlen⟩ | ⟨ho,i,hi,hin⟩
    · obtain ⟨K,hK,lk,hT⟩ := encode_binary_gate hL ht ho hlen
      exact ⟨N,K,hK,by simp; omega,hT⟩
    · let v : Fin n := ⟨i,hi⟩
      have hsub : N ⊆ insert v N := Finset.subset_insert _ _
      refine ⟨insert v N,L,hL,?_,snoc_track (fun k => encodes_weaken (ht k) (fun _ => id) hsub) ?_⟩
      · have hc := Finset.card_insert_le v N
        simp; omega
      · refine ⟨Proj (n+v.val),Or.inl (Or.inr ⟨_,rfl⟩),fun S hS x => ?_⟩
        have hv : v ∈ S := hS (Finset.mem_insert_self _ _)
        have eq := input_wire gs v x
        change wire gs i x = x v at eq
        simp [lift_neg,hv,newWire,hin,ho,GateOp.eval,eq]

theorem doubling {n} (C : Circuit) (h : ∀ g ∈ C.gates, Allowed n g) :
    ∃ (N : Finset (Fin n)) (L : List Ent) (out : Fn), Valid L ∧ Src L out ∧
      L.length + N.card ≤ C.size ∧ ∀ x, out (lift N x) = C.eval (List.ofFn x) := by
  obtain ⟨N,L,hL,hl,ht⟩ := doubling_gates n C.gates h
  obtain ⟨out,hs,he⟩ := ht C.output
  exact ⟨N,L,out,hL,hs,hl,he N (subset_refl _)⟩

theorem not_inputs (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (h2 : DegreeTwo G)
    (C : Circuit) (hC : ∀ g ∈ C.gates, Allowed n g)
    (h1 : ∀ a : Fin n, C.eval (List.ofFn (one a)) = false)
    (hp : ∀ a b : Fin n, a ≠ b → C.eval (List.ofFn (two a b)) = decide (G.Adj a b)) :
    ∃ M : Circuit, Monotone2 M ∧ M.size ≤ C.size ∧
      (∀ a : Fin n, M.eval (List.ofFn (one a)) = false) ∧
      (∀ a b : Fin n, a ≠ b → M.eval (List.ofFn (two a b)) = decide (G.Adj a b)) := by
  obtain ⟨N,L,out,hL,hs,hl,he⟩ := doubling C hC
  have hpass : Pass G N Finset.univ out :=
    ⟨fun a _ => (he _).trans (h1 a),fun a _ b _ hab => (he _).trans (hp a b hab)⟩
  obtain ⟨M,hm,hlen,ht⟩ := core G h2 N Finset.univ L out hL hs hpass
  exact ⟨M,hm,hlen.trans hl,fun a => ht.1 a (Finset.mem_univ _),
    fun a b => ht.2 a (Finset.mem_univ _) b (Finset.mem_univ _)⟩

theorem degree_two_not (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h2 : AtMostTwo G) (c : ℕ) :
    (∃ C : Circuit, (∀ g ∈ C.gates, Allowed n g) ∧ C.size ≤ c ∧
      (∀ a : Fin n, C.eval (List.ofFn (one a)) = false) ∧
      (∀ a b : Fin n, a ≠ b → C.eval (List.ofFn (two a b)) = decide (G.Adj a b))) ↔
      ∃ T : Finset (Fin n), FreeCover G T ∧ G.edgeFinset.card + T.card ≤ c + 1 := by
  constructor
  · rintro ⟨C, hC, hsize, h1, hp⟩
    obtain ⟨M, hm, hle, hm1, hmp⟩ := not_inputs n G h2 C hC h1 hp
    exact (degree_two_all n G h2 c).mp ⟨M, hm, hle.trans hsize, hm1, hmp⟩
  · intro h
    obtain ⟨M, hm, hsize, h1, hp⟩ := (degree_two_all n G h2 c).mpr h
    exact ⟨M, fun g hg => Or.inl (hm g hg), hsize, h1, hp⟩

theorem main :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (∀ a p q r, G.Adj a p → G.Adj a q → G.Adj a r → p = q ∨ p = r ∨ q = r) →
      ∀ c : ℕ, (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
          (∀ g ∈ C.gates,
            ((g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧
              g.inputs.length ≤ 2) ∨
            (g.op = PEqualNP.CircuitLowerBounds.GateOp.not ∧ ∃ i : ℕ, i < n ∧ g.inputs = [i])) ∧
          C.size ≤ c ∧
          (∀ a : Fin n, C.eval (List.ofFn fun i : Fin n => decide (i = a)) = false) ∧
          (∀ a b : Fin n, a ≠ b → C.eval (List.ofFn fun i : Fin n => decide (i = a ∨ i = b)) =
            decide (G.Adj a b))) ↔
        ∃ T : Finset (Fin n),
          (∀ a b, G.Adj a b →
            (∀ r p q, r ≠ a → p ≠ q → G.Adj a p → G.Adj a q → G.Adj r p → G.Adj r q → False) →
            a ∈ T ∨ b ∈ T) ∧
          G.edgeFinset.card + T.card ≤ c + 1 :=
  fun n G _ h2 c => degree_two_not n G h2 c

theorem edge_count {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    G.edgeFinset.card =
      (Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2 ∧ G.Adj e.1 e.2)).card := by
  symm
  apply Finset.card_bij (fun e _ => s(e.1, e.2))
  · intro e he
    rw [Finset.mem_filter] at he
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact he.2.2
  · rintro ⟨a, b⟩ ha ⟨c, d⟩ hc h
    rw [Finset.mem_filter] at ha hc
    have hab : a < b := ha.2.1
    have hcd : c < d := hc.2.1
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd hab (lt_asymm hcd)
  · intro e
    induction e using Sym2.ind with
    | _ a b =>
      intro he
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      rcases lt_trichotomy a b with h | h | h
      · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, he⟩, rfl⟩
      · exact absurd h he.ne
      · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, he.symm⟩, Sym2.eq_swap⟩

end PEqualNP.Outside.L_meta_148371

theorem PEqualNP.Outside.L_meta_148371 :
    ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
  (∀ a b, adj a b = adj b a) → (∀ a, adj a a = false) →
  (∀ a p q r : Fin n, adj a p = true → adj a q = true → adj a r = true → p = q ∨ p = r ∨ q = r) →
  ∀ c : ℕ,
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      (∀ g ∈ C.gates,
        ((g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧
          g.inputs.length ≤ 2) ∨
        (g.op = PEqualNP.CircuitLowerBounds.GateOp.not ∧ ∃ i, i < n ∧ g.inputs = [i])) ∧
      C.size ≤ c ∧
      (∀ a : Fin n, C.eval (List.ofFn fun i : Fin n => decide (i = a)) = false) ∧
      (∀ a b : Fin n, a ≠ b → C.eval (List.ofFn fun i : Fin n => decide (i = a ∨ i = b)) = adj a b)) ↔
    ∃ T : Finset (Fin n),
      (∀ a b : Fin n, adj a b = true →
        (∀ r p q : Fin n, r ≠ a → p ≠ q → adj a p = true → adj a q = true → adj r p = true → adj r q = true → False) →
        a ∈ T ∨ b ∈ T) ∧
      (Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2 ∧ adj e.1 e.2 = true)).card + T.card ≤ c + 1 := by
  intro n adj hsym hirr h2 c
  let G : SimpleGraph (Fin n) :=
    { Adj := fun a b => adj a b = true
      symm := ⟨fun a b h => by rw [hsym b a]; exact h⟩
      loopless := ⟨fun a h => by rw [hirr a] at h; exact Bool.false_ne_true h⟩ }
  let inst : DecidableRel G.Adj := fun a b => inferInstanceAs (Decidable (adj a b = true))
  have key := PEqualNP.Outside.L_meta_148371.main n G h2 c
  rw [PEqualNP.Outside.L_meta_148371.edge_count G] at key
  have hd : ∀ a b : Fin n, decide (G.Adj a b) = adj a b := fun a b => by
    cases h : adj a b <;> simp [G, h]
  constructor
  · rintro ⟨C, hg, hs, hz, hp⟩
    obtain ⟨T, hT, hc⟩ := key.mp ⟨C, hg, hs, hz, fun a b hab => by rw [hp a b hab, hd]⟩
    refine ⟨T, hT, ?_⟩
    convert hc using 3
  · rintro ⟨T, hT, hc⟩
    obtain ⟨C, hg, hs, hz, hp⟩ := key.mpr ⟨T, hT, by convert hc using 3⟩
    exact ⟨C, hg, hs, hz, fun a b hab => by rw [hp a b hab, hd]⟩
