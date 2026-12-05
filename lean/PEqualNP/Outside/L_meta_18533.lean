import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_18533

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Classical

abbrev Fn := (ℕ → Bool) → Bool

abbrev Ent := Fn × Fn × Fn × Bool

def bop (a p q : Bool) : Bool := if a then p && q else p || q

def Triv (f : Fn) : Prop := (∃ c : Bool, f = fun _ => c) ∨ ∃ i : ℕ, f = fun y => y i

def res (i : ℕ) (β : Bool) (f : Fn) : Fn := fun y => f (Function.update y i β)

def Ind (i : ℕ) (f : Fn) : Prop :=
  ∀ y, f (Function.update y i true) = f (Function.update y i false)

def Src (L : List Ent) (u : Fn) : Prop := Triv u ∨ ∃ d ∈ L, d.1 = u

def Valid : List Ent → Prop
  | [] => True
  | e :: L => Valid L ∧ e.1 = (fun y => bop e.2.2.2 (e.2.1 y) (e.2.2.1 y)) ∧
      Src L e.2.1 ∧ Src L e.2.2.1

def Red (L : List Ent) : Prop :=
  Valid L ∧ (∀ e ∈ L, ¬ Triv e.1) ∧ (L.map Prod.fst).Nodup

def LB (c : Fn) (n : ℕ) : Prop :=
  ∀ L : List Ent, Red L → (∃ e ∈ L, e.1 = c) → n ≤ L.length

theorem bop_kill : ∀ a κ : Bool, (∀ q, bop a κ q = q) ∨ ∃ c, ∀ q, bop a κ q = c := by decide

theorem bop_kill' : ∀ a κ : Bool, (∀ q, bop a q κ = q) ∨ ∃ c, ∀ q, bop a q κ = c := by decide

theorem bop_idem : ∀ a q : Bool, bop a q q = q := by decide

theorem bop_absorb : ∀ a' a : Bool, (∀ p q, bop a' p (bop a p q) = bop a p q) ∨
    (∀ p q, bop a' p (bop a p q) = p) := by decide

theorem bop_absorb' : ∀ a' a : Bool, (∀ p q, bop a' (bop a p q) p = bop a p q) ∨
    (∀ p q, bop a' (bop a p q) p = p) := by decide

theorem bop_first : ∀ a q : Bool, bop a (!a) q = !a := by decide

theorem bop_first' : ∀ a q : Bool, bop a q (!a) = !a := by decide

theorem res_proj_self (i : ℕ) (β : Bool) : res i β (fun y => y i) = fun _ => β := by
  funext y; simp [res]

theorem triv_res {i : ℕ} {β : Bool} {f : Fn} (h : Triv f) : Triv (res i β f) := by
  rcases h with ⟨c, rfl⟩ | ⟨k, rfl⟩
  · exact Or.inl ⟨c, rfl⟩
  · by_cases hk : k = i
    · subst hk; exact Or.inl ⟨β, res_proj_self k β⟩
    · exact Or.inr ⟨k, by funext y; simp [res, Function.update_of_ne hk]⟩

theorem ind_const (i : ℕ) (c : Bool) : Ind i (fun _ => c) := fun _ => rfl

theorem ind_proj {i k : ℕ} (h : k ≠ i) : Ind i (fun y => y k) := by
  intro y; simp [Function.update_of_ne h]

theorem ind_bop {i : ℕ} {a : Bool} {u v : Fn} (hu : Ind i u) (hv : Ind i v) :
    Ind i (fun y => bop a (u y) (v y)) := by
  intro y
  show bop a (u _) (v _) = bop a (u _) (v _)
  rw [hu y, hv y]

theorem ind_res {i j : ℕ} {γ : Bool} {f : Fn} (h : Ind i f) : Ind i (res j γ f) := by
  intro y
  show f (Function.update (Function.update y i true) j γ) =
    f (Function.update (Function.update y i false) j γ)
  by_cases hij : i = j
  · subst hij; rw [Function.update_idem, Function.update_idem]
  · rw [Function.update_comm hij, Function.update_comm hij]; exact h _

theorem res_of_ind {i : ℕ} {f : Fn} (h : Ind i f) (β : Bool) : res i β f = f := by
  funext y
  have e : f y = f (Function.update y i (y i)) := by rw [Function.update_eq_self]
  show f (Function.update y i β) = f y
  rw [e]
  have := h y
  cases β <;> cases y i <;> simp_all

theorem triv_ind {i : ℕ} {f : Fn} (h : Triv f) (hne : f ≠ fun y => y i) : Ind i f := by
  rcases h with ⟨c, rfl⟩ | ⟨k, rfl⟩
  · exact ind_const i c
  · apply ind_proj; rintro rfl; exact hne rfl

theorem not_triv_of_dep2 {i j : ℕ} {f : Fn} (hij : i ≠ j) (hi : ¬ Ind i f) (hj : ¬ Ind j f) :
    ¬ Triv f := by
  rintro (⟨c, rfl⟩ | ⟨k, rfl⟩)
  · exact hi (ind_const i c)
  · by_cases hk : k = i
    · subst hk; exact hj (ind_proj hij)
    · exact hi (ind_proj hk)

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

theorem valid_eq {L : List Ent} (h : Valid L) {e : Ent} (he : e ∈ L) :
    e.1 = (fun y => bop e.2.2.2 (e.2.1 y) (e.2.2.1 y)) := by
  obtain ⟨A, B, rfl⟩ := mem_split he
  exact (valid_mid A e B h).1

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

theorem lost_read (L A : List Ent) (e : Ent) (B : List Ent) (hV : Valid L)
    (hEq : L = A ++ e :: B) (i : ℕ) (β : Bool) (h : Fn) (κ : Bool)
    (hκ : res i β h = fun _ => κ) (hr : e.2.1 = h ∨ e.2.2.1 = h) :
    Triv (res i β e.1) ∨ ∃ d ∈ B, res i β d.1 = res i β e.1 := by
  subst hEq
  obtain ⟨hf, hu, hv⟩ := valid_mid A e B hV
  have key : ∀ w : Fn, Src B w → (res i β e.1 = res i β w ∨ ∃ c : Bool, res i β e.1 = fun _ => c) →
      Triv (res i β e.1) ∨ ∃ d ∈ B, res i β d.1 = res i β e.1 := by
    intro w hw hcase
    rcases hcase with h1 | ⟨c, h1⟩
    · rcases hw with ht | ⟨d, hd, hdw⟩
      · left; rw [h1]; exact triv_res ht
      · right; exact ⟨d, hd, by rw [hdw, h1]⟩
    · left; rw [h1]; exact Or.inl ⟨c, rfl⟩
  rcases hr with hr | hr
  · apply key e.2.2.1 hv
    have e1 : res i β e.1 = fun y => bop e.2.2.2 κ (res i β e.2.2.1 y) := by
      funext y
      have hk := congrFun hκ y
      rw [← hr] at hk
      show e.1 (Function.update y i β) = _
      rw [hf]
      show bop e.2.2.2 (e.2.1 (Function.update y i β)) (e.2.2.1 (Function.update y i β)) = _
      have hk' : e.2.1 (Function.update y i β) = κ := hk
      rw [hk']; rfl
    rcases bop_kill e.2.2.2 κ with hh | ⟨c, hh⟩
    · left; rw [e1]; funext y; exact hh _
    · right; exact ⟨c, by rw [e1]; funext y; exact hh _⟩
  · apply key e.2.1 hu
    have e1 : res i β e.1 = fun y => bop e.2.2.2 (res i β e.2.1 y) κ := by
      funext y
      have hk := congrFun hκ y
      rw [← hr] at hk
      show e.1 (Function.update y i β) = _
      rw [hf]
      show bop e.2.2.2 (e.2.1 (Function.update y i β)) (e.2.2.1 (Function.update y i β)) = _
      have hk' : e.2.2.1 (Function.update y i β) = κ := hk
      rw [hk']; rfl
    rcases bop_kill' e.2.2.2 κ with hh | ⟨c, hh⟩
    · left; rw [e1]; funext y; exact hh _
    · right; exact ⟨c, by rw [e1]; funext y; exact hh _⟩

theorem f_inj {L : List Ent} (hL : Red L) {e d : Ent} (he : e ∈ L) (hd : d ∈ L)
    (h : e.1 = d.1) : e = d :=
  List.inj_on_of_nodup_map hL.2.2 he hd h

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

def rm (i : ℕ) (β : Bool) (e : Ent) : Ent :=
  (res i β e.1, res i β e.2.1, res i β e.2.2.1, e.2.2.2)

theorem valid_map (i : ℕ) (β : Bool) : ∀ L : List Ent, Valid L → Valid (L.map (rm i β)) := by
  intro L
  induction L with
  | nil => intro _; trivial
  | cons e L ih =>
    intro hV
    have hsrc : ∀ u : Fn, Src L u → Src (L.map (rm i β)) (res i β u) := by
      intro u hu
      rcases hu with ht | ⟨d, hd, hdu⟩
      · exact Or.inl (triv_res ht)
      · exact Or.inr ⟨rm i β d, List.mem_map_of_mem hd, by rw [← hdu]; rfl⟩
    refine ⟨ih hV.1, ?_, hsrc _ hV.2.2.1, hsrc _ hV.2.2.2⟩
    show res i β e.1 = _
    rw [hV.2.1]; rfl

theorem cover (i : ℕ) (β : Bool) (K : Finset Fn) : ∀ L : List Ent,
    (∀ A e B, L = A ++ e :: B → e.1 ∈ K →
      Triv (res i β e.1) ∨ ∃ d ∈ B, res i β d.1 = res i β e.1) →
    ∀ e ∈ L, Triv (res i β e.1) ∨ ∃ d ∈ L, d.1 ∉ K ∧ res i β d.1 = res i β e.1 := by
  intro L
  induction L with
  | nil => intro _ e he; simp at he
  | cons e0 B0 ih =>
    intro hyp e he
    have ihB := ih (fun A e B hEq hK => hyp (e0 :: A) e B (by rw [hEq]; rfl) hK)
    have lift : ∀ d ∈ B0, Triv (res i β d.1) ∨ ∃ d' ∈ e0 :: B0, d'.1 ∉ K ∧
        res i β d'.1 = res i β d.1 := by
      intro d hd
      rcases ihB d hd with ht | ⟨d', hd', hk, hdd⟩
      · exact Or.inl ht
      · exact Or.inr ⟨d', List.mem_cons_of_mem _ hd', hk, hdd⟩
    rcases List.mem_cons.mp he with rfl | he
    · by_cases hK : e.1 ∈ K
      · rcases hyp [] e B0 rfl hK with ht | ⟨d, hd, hdd⟩
        · exact Or.inl ht
        · rcases lift d hd with ht | ⟨d', hd', hk, hdd'⟩
          · exact Or.inl (hdd ▸ ht)
          · exact Or.inr ⟨d', hd', hk, hdd'.trans hdd⟩
      · exact Or.inr ⟨e, List.mem_cons_self, hK, rfl⟩
    · exact lift e he

theorem cut (L : List Ent) (hL : Red L) (i : ℕ) (β : Bool) (K : Finset Fn)
    (hK : K ⊆ (L.map Prod.fst).toFinset)
    (hyp : ∀ A e B, L = A ++ e :: B → e.1 ∈ K →
      Triv (res i β e.1) ∨ ∃ d ∈ B, res i β d.1 = res i β e.1) :
    ∃ L' : List Ent, Red L' ∧ L'.length + K.card ≤ L.length ∧
      ∀ e ∈ L, Triv (res i β e.1) ∨ ∃ d ∈ L', d.1 = res i β e.1 := by
  have hcov := cover i β K L hyp
  obtain ⟨L', hR, -, hc, hsub⟩ := pruneE (L.map (rm i β)) (valid_map i β L hL.1)
  refine ⟨L', hR, ?_, ?_⟩
  · have hsubset : (L'.map Prod.fst).toFinset ⊆
        (((L.map Prod.fst).toFinset \ K).image (res i β)) := by
      intro f hf
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hf)
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp (hsub d hd)
      have hnt : ¬ Triv (res i β e.1) := hR.2.1 _ hd
      rcases hcov e he with ht | ⟨d0, hd0, hk, hdd⟩
      · exact absurd ht hnt
      · refine Finset.mem_image.mpr ⟨d0.1, ?_, hdd⟩
        exact Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (List.mem_map_of_mem hd0), hk⟩
    have c1 := Finset.card_le_card hsubset
    have c2 : (((L.map Prod.fst).toFinset \ K).image (res i β)).card ≤
        ((L.map Prod.fst).toFinset \ K).card := Finset.card_image_le
    have c3 := Finset.card_sdiff_add_card_eq_card hK
    have c4 : (L'.map Prod.fst).toFinset.card = L'.length := by
      rw [List.toFinset_card_of_nodup hR.2.2, List.length_map]
    have c5 : (L.map Prod.fst).toFinset.card = L.length := by
      rw [List.toFinset_card_of_nodup hL.2.2, List.length_map]
    omega
  · intro e he
    exact hc (rm i β e) (List.mem_map_of_mem he)

theorem step1 (c : Fn) (n i : ℕ) (β : Bool) (hd : ¬ Ind i c) (hnt : ¬ Triv (res i β c))
    (hlb : LB (res i β c) n) : LB c (n + 1) := by
  rintro L hL ⟨ec, hec, rfl⟩
  have hex : ∃ e ∈ L, e.2.1 = (fun y => y i) ∨ e.2.2.1 = (fun y => y i) := by
    by_contra hno
    exact hd (chain (Ind i) (fun a u v hu hv => ind_bop hu hv) L hL.1
      (fun e he => Or.inr ⟨fun ht => triv_ind ht (fun h => hno ⟨e, he, Or.inl h⟩),
        fun ht => triv_ind ht (fun h => hno ⟨e, he, Or.inr h⟩)⟩) ec hec)
  obtain ⟨e, he, hr⟩ := hex
  obtain ⟨L', hL', hcard, hcov⟩ := cut L hL i β {e.1}
    (by
      intro f hf
      rw [Finset.mem_singleton.mp hf]
      exact List.mem_toFinset.mpr (List.mem_map_of_mem he))
    (by
      intro A e' B hEq hK
      have hee : e' = e := f_inj hL (by rw [hEq]; simp) he (Finset.mem_singleton.mp hK)
      subst hee
      exact lost_read L A e' B hL.1 hEq i β (fun y => y i) β (res_proj_self i β) hr)
  rw [Finset.card_singleton] at hcard
  rcases hcov ec hec with ht | ⟨d, hd', hdc⟩
  · exact absurd ht hnt
  · have := hlb L' hL' ⟨d, hd', hdc⟩
    omega

theorem last_split {α : Type} : ∀ L : List α, L ≠ [] → ∃ A e, L = A ++ [e] := by
  intro L
  induction L with
  | nil => intro h; exact absurd rfl h
  | cons x t ih =>
    intro _
    by_cases ht : t = []
    · subst ht; exact ⟨[], x, rfl⟩
    · obtain ⟨A, e, rfl⟩ := ih ht
      exact ⟨x :: A, e, rfl⟩

theorem first_ent (f u v : Fn) (a : Bool) (hf : f = fun y => bop a (u y) (v y))
    (hu : Triv u) (hv : Triv v) (hnt : ¬ Triv f) :
    ∃ i j, i ≠ j ∧ u = (fun y => y i) ∧ v = (fun y => y j) := by
  rcases hu with ⟨cu, rfl⟩ | ⟨i, rfl⟩
  · exfalso; apply hnt
    rcases bop_kill a cu with hh | ⟨c, hh⟩
    · have : f = v := by rw [hf]; funext y; exact hh _
      rw [this]; exact hv
    · exact Or.inl ⟨c, by rw [hf]; funext y; exact hh _⟩
  · rcases hv with ⟨cv, rfl⟩ | ⟨j, rfl⟩
    · exfalso; apply hnt
      rcases bop_kill' a cv with hh | ⟨c, hh⟩
      · exact Or.inr ⟨i, by rw [hf]; funext y; exact hh _⟩
      · exact Or.inl ⟨c, by rw [hf]; funext y; exact hh _⟩
    · refine ⟨i, j, ?_, rfl, rfl⟩
      rintro rfl
      exact hnt (Or.inr ⟨i, by rw [hf]; funext y; exact bop_idem _ _⟩)

theorem no_both (a2 a1 : Bool) (i j : ℕ) (f2 f1 : Fn) (hf1 : f1 = fun y => bop a1 (y i) (y j))
    (h : f2 = (fun y => bop a2 (y i) (f1 y)) ∨ f2 = (fun y => bop a2 (f1 y) (y i))) :
    f2 = f1 ∨ f2 = fun y => y i := by
  subst hf1
  rcases h with h | h
  · rcases bop_absorb a2 a1 with hh | hh
    · left; rw [h]; funext y; exact hh _ _
    · right; rw [h]; funext y; exact hh _ _
  · rcases bop_absorb' a2 a1 with hh | hh
    · left; rw [h]; funext y; exact hh _ _
    · right; rw [h]; funext y; exact hh _ _

theorem valid_drop_last : ∀ (A : List Ent) (e1 : Ent), Valid (A ++ [e1]) →
    (∀ e ∈ A, e.2.1 ≠ e1.1 ∧ e.2.2.1 ≠ e1.1) → Valid A := by
  intro A
  induction A with
  | nil => intro _ _ _; trivial
  | cons e A ih =>
    intro e1 hV hno
    have hsrc : ∀ u : Fn, u ≠ e1.1 → Src (A ++ [e1]) u → Src A u := by
      intro u hne hu
      rcases hu with ht | ⟨d, hd, hdu⟩
      · exact Or.inl ht
      · rcases List.mem_append.mp hd with hdA | hd1
        · exact Or.inr ⟨d, hdA, hdu⟩
        · have : d = e1 := by simpa using hd1
          subst this; exact absurd hdu.symm hne
    exact ⟨ih e1 hV.1 (fun e' he' => hno e' (List.mem_cons_of_mem _ he')), hV.2.1,
      hsrc _ (hno e List.mem_cons_self).1 hV.2.2.1, hsrc _ (hno e List.mem_cons_self).2 hV.2.2.2⟩

theorem step3 (c : Fn) (n : ℕ)
    (h1 : ∀ i j, i ≠ j → ¬ Ind i c → ¬ Ind j c → ∀ γ, ¬ Ind i (res j γ c))
    (h2 : ∀ i β, ¬ Ind i c → ¬ Triv (res i β c) ∧ LB (res i β c) n) : LB c (n + 3) := by
  have main : ∀ m : ℕ, ∀ L : List Ent, L.length = m → Red L → (∃ e ∈ L, e.1 = c) →
      n + 3 ≤ m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro L hlen hL hc
      obtain ⟨ec, hec, hecc⟩ := hc
      have hcnt : ¬ Triv c := hecc ▸ hL.2.1 ec hec
      have hne : L ≠ [] := by rintro rfl; simp at hec
      obtain ⟨A, e1, rfl⟩ := last_split L hne
      have h1mem : e1 ∈ A ++ [e1] := by simp
      obtain ⟨hf1, hu1, hv1⟩ := valid_mid A e1 [] hL.1
      have tu1 : Triv e1.2.1 := by
        rcases hu1 with ht | ⟨d, hd, -⟩
        · exact ht
        · simp at hd
      have tv1 : Triv e1.2.2.1 := by
        rcases hv1 with ht | ⟨d, hd, -⟩
        · exact ht
        · simp at hd
      obtain ⟨i, j, hij, hu1e, hv1e⟩ :=
        first_ent e1.1 e1.2.1 e1.2.2.1 e1.2.2.2 hf1 tu1 tv1 (hL.2.1 e1 h1mem)
      have hf1' : e1.1 = fun y => bop e1.2.2.2 (y i) (y j) := by
        rw [hf1, hu1e, hv1e]
      have hk1i : res i (!e1.2.2.2) e1.1 = fun _ => !e1.2.2.2 := by
        funext y
        show e1.1 (Function.update y i (!e1.2.2.2)) = _
        rw [hf1']
        show bop e1.2.2.2 (Function.update y i (!e1.2.2.2) i) _ = _
        rw [Function.update_self]; exact bop_first _ _
      have hk1j : res j (!e1.2.2.2) e1.1 = fun _ => !e1.2.2.2 := by
        funext y
        show e1.1 (Function.update y j (!e1.2.2.2)) = _
        rw [hf1']
        show bop e1.2.2.2 _ (Function.update y j (!e1.2.2.2) j) = _
        rw [Function.update_self]; exact bop_first' _ _
      have hlenA : A.length + 1 = m := by rw [← hlen]; simp
      have shrink : ∀ (t : ℕ) (hI : Ind t c)
          (hr : e1.2.1 = (fun y => y t) ∨ e1.2.2.1 = (fun y => y t)), n + 3 ≤ m := by
        intro t hI hr
        obtain ⟨L', hL', hcard, hcov⟩ := cut (A ++ [e1]) hL t (!e1.2.2.2) {e1.1}
          (by
            intro f hf
            rw [Finset.mem_singleton.mp hf]
            exact List.mem_toFinset.mpr (List.mem_map_of_mem h1mem))
          (by
            intro A' e B hEq hK
            have hee : e = e1 := f_inj hL (by rw [hEq]; simp) h1mem (Finset.mem_singleton.mp hK)
            subst hee
            exact lost_read (A ++ [e]) A' e B hL.1 hEq t (!e.2.2.2) (fun y => y t) (!e.2.2.2)
              (res_proj_self t _) hr)
        rw [Finset.card_singleton, hlen] at hcard
        have hc' : ∃ e ∈ L', e.1 = c := by
          rcases hcov ec hec with ht | ⟨d, hd, hdc⟩
          · rw [hecc, res_of_ind hI] at ht; exact absurd ht hcnt
          · exact ⟨d, hd, by rw [hdc, hecc, res_of_ind hI]⟩
        have := ih L'.length (by omega) L' rfl hL' hc'
        omega
      by_cases hIi : Ind i c
      · exact shrink i hIi (Or.inl hu1e)
      by_cases hIj : Ind j c
      · exact shrink j hIj (Or.inr hv1e)
      have hdep := h1 i j hij hIi hIj (!e1.2.2.2)
      have hce1 : c ≠ e1.1 := by
        intro h; apply hdep; rw [h, hk1j]; exact ind_const i _
      have hneA : ∀ e ∈ A, e.1 ≠ e1.1 := by
        intro e he h
        have hnd := hL.2.2
        rw [List.map_append, List.nodup_append] at hnd
        exact hnd.2.2 e.1 (List.mem_map_of_mem he) e1.1 (by simp) h
      have hX : ∃ e2 ∈ A, e2.2.1 = (fun y => y i) ∨ e2.2.2.1 = (fun y => y i) := by
        by_contra hno
        apply hdep
        have hall := chain (fun u => Ind i (res j (!e1.2.2.2) u))
          (fun a u v hu hv => ind_bop hu hv) (A ++ [e1]) hL.1 (by
            intro e he
            rcases List.mem_append.mp he with heA | he1
            · exact Or.inr ⟨fun ht => ind_res (triv_ind ht (fun h => hno ⟨e, heA, Or.inl h⟩)),
                fun ht => ind_res (triv_ind ht (fun h => hno ⟨e, heA, Or.inr h⟩))⟩
            · have : e = e1 := by simpa using he1
              subst this
              left
              show Ind i (res j (!e.2.2.2) e.1)
              rw [hk1j]; exact ind_const i _) ec hec
        rw [hecc] at hall; exact hall
      by_cases hY : ∃ e3 ∈ A, e3.2.1 = e1.1 ∨ e3.2.2.1 = e1.1
      · obtain ⟨e3, he3, hr3⟩ := hY
        obtain ⟨e2, he2, hr2⟩ := hX
        have m2 : e2 ∈ A ++ [e1] := List.mem_append_left _ he2
        have m3 : e3 ∈ A ++ [e1] := List.mem_append_left _ he3
        have h23 : e2.1 ≠ e3.1 := by
          intro h
          have hee : e2 = e3 := f_inj hL m2 m3 h
          subst hee
          have hf2 := valid_eq hL.1 m2
          have hboth : e2.1 = (fun y => bop e2.2.2.2 (y i) (e1.1 y)) ∨
              e2.1 = (fun y => bop e2.2.2.2 (e1.1 y) (y i)) := by
            rcases hr2 with hu | hv <;> rcases hr3 with hu' | hv'
            · exfalso
              exact hL.2.1 e1 h1mem (Or.inr ⟨i, hu'.symm.trans hu⟩)
            · left; rw [hf2, hu, hv']
            · right; rw [hf2, hu', hv]
            · exfalso
              exact hL.2.1 e1 h1mem (Or.inr ⟨i, hv'.symm.trans hv⟩)
          rcases no_both e2.2.2.2 e1.2.2.2 i j e2.1 e1.1 hf1' hboth with h' | h'
          · exact hneA e2 he2 h'
          · exact hL.2.1 e2 m2 (Or.inr ⟨i, h'⟩)
        have hcard3 : ({e1.1, e2.1, e3.1} : Finset Fn).card = 3 :=
          Finset.card_eq_three.mpr ⟨e1.1, e2.1, e3.1, (hneA e2 he2).symm, (hneA e3 he3).symm,
            h23, rfl⟩
        obtain ⟨L', hL', hcard, hcov⟩ := cut (A ++ [e1]) hL i (!e1.2.2.2) {e1.1, e2.1, e3.1}
          (by
            intro f hf
            simp only [Finset.mem_insert, Finset.mem_singleton] at hf
            rcases hf with rfl | rfl | rfl
            · exact List.mem_toFinset.mpr (List.mem_map_of_mem h1mem)
            · exact List.mem_toFinset.mpr (List.mem_map_of_mem m2)
            · exact List.mem_toFinset.mpr (List.mem_map_of_mem m3))
          (by
            intro A' e B hEq hK
            have hmem : e ∈ A ++ [e1] := by rw [hEq]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hK
            rcases hK with hK | hK | hK
            · have hee : e = e1 := f_inj hL hmem h1mem hK
              rw [hee]; rw [hee] at hEq
              exact lost_read (A ++ [e1]) A' e1 B hL.1 hEq i (!e1.2.2.2) (fun y => y i)
                (!e1.2.2.2) (res_proj_self i _) (Or.inl hu1e)
            · have hee : e = e2 := f_inj hL hmem m2 hK
              rw [hee]; rw [hee] at hEq
              exact lost_read (A ++ [e1]) A' e2 B hL.1 hEq i (!e1.2.2.2) (fun y => y i)
                (!e1.2.2.2) (res_proj_self i _) hr2
            · have hee : e = e3 := f_inj hL hmem m3 hK
              rw [hee]; rw [hee] at hEq
              exact lost_read (A ++ [e1]) A' e3 B hL.1 hEq i (!e1.2.2.2) e1.1
                (!e1.2.2.2) hk1i hr3)
        rw [hcard3, hlen] at hcard
        rcases hcov ec hec with ht | ⟨d, hd, hdc⟩
        · rw [hecc] at ht; exact absurd ht (h2 i _ hIi).1
        · have := (h2 i (!e1.2.2.2) hIi).2 L' hL' ⟨d, hd, by rw [hdc, hecc]⟩
          omega
      · have hVA : Valid A := valid_drop_last A e1 hL.1
          (fun e he => ⟨fun h => hY ⟨e, he, Or.inl h⟩, fun h => hY ⟨e, he, Or.inr h⟩⟩)
        have hnd := hL.2.2
        rw [List.map_append, List.nodup_append] at hnd
        have hRA : Red A := ⟨hVA, fun e he => hL.2.1 e (List.mem_append_left _ he), hnd.1⟩
        have hecA : ec ∈ A := by
          rcases List.mem_append.mp hec with h | h
          · exact h
          · have : ec = e1 := by simpa using h
            subst this; exact absurd hecc.symm hce1
        have := ih A.length (by omega) A rfl hRA ⟨ec, hecA, hecc⟩
        omega
  intro L hL hc
  exact main L.length L rfl hL hc

theorem LB_one (c : Fn) : LB c 1 := by
  rintro L - ⟨e, he, -⟩
  exact List.length_pos_of_mem he

def lift {m : ℕ} (ι : Fin m → ℕ) (h : (Fin m → Bool) → Bool) : Fn := fun y => h (y ∘ ι)

theorem res_lift {m : ℕ} {ι : Fin m → ℕ} (hι : Function.Injective ι) (p : Fin m) (β : Bool)
    (h : (Fin m → Bool) → Bool) :
    res (ι p) β (lift ι h) = lift ι (fun b => h (Function.update b p β)) := by
  funext y
  show h (Function.update y (ι p) β ∘ ι) = h (Function.update (y ∘ ι) p β)
  rw [Function.update_comp_eq_of_injective _ hι]

theorem ind_lift {m : ℕ} {ι : Fin m → ℕ} {i : ℕ} (hi : ∀ p, ι p ≠ i)
    (h : (Fin m → Bool) → Bool) : Ind i (lift ι h) := by
  intro y
  have e : ∀ b, Function.update y i b ∘ ι = y ∘ ι := by
    intro b; funext p; simp [Function.update_of_ne (hi p)]
  show h (Function.update y i true ∘ ι) = h (Function.update y i false ∘ ι)
  rw [e, e]

theorem in_range {m : ℕ} {ι : Fin m → ℕ} {i : ℕ} {h : (Fin m → Bool) → Bool}
    (hd : ¬ Ind i (lift ι h)) : ∃ p, ι p = i := by
  by_contra hno
  exact hd (ind_lift (fun p hp => hno ⟨p, hp⟩) h)

theorem dep_lift {m : ℕ} {ι : Fin m → ℕ} (hι : Function.Injective ι) (p : Fin m)
    (h : (Fin m → Bool) → Bool)
    (hw : ∃ b, h (Function.update b p true) ≠ h (Function.update b p false)) :
    ¬ Ind (ι p) (lift ι h) := by
  intro hI
  obtain ⟨b, hb⟩ := hw
  have hy : Function.extend ι b (fun _ => false) ∘ ι = b := by
    funext q; exact hι.extend_apply b _ q
  have := hI (Function.extend ι b (fun _ => false))
  change h (Function.update _ (ι p) true ∘ ι) = h (Function.update _ (ι p) false ∘ ι) at this
  rw [Function.update_comp_eq_of_injective _ hι, Function.update_comp_eq_of_injective _ hι,
    hy] at this
  exact hb this

theorem dep_res_lift {m : ℕ} {ι : Fin m → ℕ} (hι : Function.Injective ι) (p q : Fin m)
    (γ : Bool) (h : (Fin m → Bool) → Bool)
    (hw : ∃ b, h (Function.update (Function.update b p true) q γ) ≠
      h (Function.update (Function.update b p false) q γ)) :
    ¬ Ind (ι p) (res (ι q) γ (lift ι h)) := by
  rw [res_lift hι]
  exact dep_lift hι p _ hw

theorem lift_comp {m k : ℕ} (ι : Fin m → ℕ) (τ : Fin k → Fin m) (h : (Fin m → Bool) → Bool)
    (h' : (Fin k → Bool) → Bool) (hh : ∀ b, h b = h' (b ∘ τ)) :
    lift ι h = lift (ι ∘ τ) h' := by
  funext y; exact hh (y ∘ ι)

def t3 (p q r : Bool) : Bool := (p && q) || (p && r) || (q && r)

def hT (b : Fin 3 → Bool) : Bool := t3 (b 0) (b 1) (b 2)

def hR (b : Fin 4 → Bool) : Bool := b 0 || t3 (b 1) (b 2) (b 3)

def hP (b : Fin 5 → Bool) : Bool := (b 0 && b 1) || t3 (b 2) (b 3) (b 4)

def hQ (b : Fin 5 → Bool) : Bool := (b 0 || b 1) || t3 (b 2) (b 3) (b 4)

def hG (b : Fin 6 → Bool) : Bool := t3 (b 0) (b 1) (b 2) || t3 (b 3) (b 4) (b 5)

theorem keyT : ∀ p q : Fin 3, p ≠ q → ∀ γ : Bool,
    hT (Function.update (Function.update (fun _ => !γ) p true) q γ) ≠
    hT (Function.update (Function.update (fun _ => !γ) p false) q γ) := by decide

theorem two_others3 : ∀ p : Fin 3, ∃ q q' : Fin 3, q ≠ p ∧ q' ≠ p ∧ q ≠ q' := by decide

theorem two_others6 : ∀ p : Fin 6, ∃ q q' : Fin 6, q ≠ p ∧ q' ≠ p ∧ q ≠ q' := by decide

theorem LB_T (κ : Fin 3 → ℕ) (hκ : Function.Injective κ) : LB (lift κ hT) 4 := by
  apply step3 (lift κ hT) 1
  · intro i j hij hi hj γ
    obtain ⟨p, rfl⟩ := in_range hi
    obtain ⟨q, rfl⟩ := in_range hj
    exact dep_res_lift hκ p q γ hT ⟨_, keyT p q (fun h => hij (h ▸ rfl)) γ⟩
  · intro i β hi
    obtain ⟨p, rfl⟩ := in_range hi
    obtain ⟨q, q', hq, hq', hqq⟩ := two_others3 p
    exact ⟨not_triv_of_dep2 (hκ.ne hqq) (dep_res_lift hκ q p β hT ⟨_, keyT q p hq β⟩)
      (dep_res_lift hκ q' p β hT ⟨_, keyT q' p hq' β⟩), LB_one _⟩

theorem vec3 (b : Fin 3 → Bool) : b = ![b 0, b 1, b 2] := by
  funext k; fin_cases k <;> rfl

theorem vec4 (b : Fin 4 → Bool) : b = ![b 0, b 1, b 2, b 3] := by
  funext k; fin_cases k <;> rfl

theorem vec5 (b : Fin 5 → Bool) : b = ![b 0, b 1, b 2, b 3, b 4] := by
  funext k; fin_cases k <;> rfl

theorem vec6 (b : Fin 6 → Bool) : b = ![b 0, b 1, b 2, b 3, b 4, b 5] := by
  funext k; fin_cases k <;> rfl

theorem keyR : ∀ x0 x1 x2 x3 : Bool,
    hR (Function.update ![x0, x1, x2, x3] 0 false) = hT (![x0, x1, x2, x3] ∘ ![1, 2, 3]) := by
  decide

theorem LB_R (κ : Fin 4 → ℕ) (hκ : Function.Injective κ) : LB (lift κ hR) 5 := by
  have hτ : Function.Injective (![1, 2, 3] : Fin 3 → Fin 4) := by decide
  have e : res (κ 0) false (lift κ hR) = lift (κ ∘ ![1, 2, 3]) hT :=
    (res_lift hκ 0 false hR).trans (lift_comp κ ![1, 2, 3] _ hT
      (fun b => by rw [vec4 b]; exact keyR _ _ _ _))
  apply step1 (lift κ hR) 4 (κ 0) false
  · exact dep_lift hκ 0 hR ⟨fun _ => false, by decide⟩
  · rw [e]
    exact not_triv_of_dep2 ((hκ.comp hτ).ne (by decide : (0 : Fin 3) ≠ 1))
      (dep_lift (hκ.comp hτ) 0 hT ⟨![false, false, true], by decide⟩)
      (dep_lift (hκ.comp hτ) 1 hT ⟨![false, false, true], by decide⟩)
  · rw [e]; exact LB_T _ (hκ.comp hτ)

theorem R_nt (κ : Fin 4 → ℕ) (hκ : Function.Injective κ) : ¬ Triv (lift κ hR) :=
  not_triv_of_dep2 (hκ.ne (by decide : (0 : Fin 4) ≠ 1))
    (dep_lift hκ 0 hR ⟨fun _ => false, by decide⟩)
    (dep_lift hκ 1 hR ⟨![false, false, true, false], by decide⟩)

theorem keyP : ∀ x0 x1 x2 x3 x4 : Bool,
    hP (Function.update ![x0, x1, x2, x3, x4] 0 true) =
      hR (![x0, x1, x2, x3, x4] ∘ ![1, 2, 3, 4]) := by
  decide

theorem keyQ : ∀ x0 x1 x2 x3 x4 : Bool,
    hQ (Function.update ![x0, x1, x2, x3, x4] 0 false) =
      hR (![x0, x1, x2, x3, x4] ∘ ![1, 2, 3, 4]) := by
  decide

theorem LB_P (κ : Fin 5 → ℕ) (hκ : Function.Injective κ) : LB (lift κ hP) 6 := by
  have hτ : Function.Injective (![1, 2, 3, 4] : Fin 4 → Fin 5) := by decide
  have e : res (κ 0) true (lift κ hP) = lift (κ ∘ ![1, 2, 3, 4]) hR :=
    (res_lift hκ 0 true hP).trans (lift_comp κ ![1, 2, 3, 4] _ hR
      (fun b => by rw [vec5 b]; exact keyP _ _ _ _ _))
  apply step1 (lift κ hP) 5 (κ 0) true
  · exact dep_lift hκ 0 hP ⟨![false, true, false, false, false], by decide⟩
  · rw [e]; exact R_nt _ (hκ.comp hτ)
  · rw [e]; exact LB_R _ (hκ.comp hτ)

theorem LB_Q (κ : Fin 5 → ℕ) (hκ : Function.Injective κ) : LB (lift κ hQ) 6 := by
  have hτ : Function.Injective (![1, 2, 3, 4] : Fin 4 → Fin 5) := by decide
  have e : res (κ 0) false (lift κ hQ) = lift (κ ∘ ![1, 2, 3, 4]) hR :=
    (res_lift hκ 0 false hQ).trans (lift_comp κ ![1, 2, 3, 4] _ hR
      (fun b => by rw [vec5 b]; exact keyQ _ _ _ _ _))
  apply step1 (lift κ hQ) 5 (κ 0) false
  · exact dep_lift hκ 0 hQ ⟨fun _ => false, by decide⟩
  · rw [e]; exact R_nt _ (hκ.comp hτ)
  · rw [e]; exact LB_R _ (hκ.comp hτ)

def tau (p : Fin 6) : Fin 5 → Fin 6 :=
  ![![1, 2, 3, 4, 5], ![0, 2, 3, 4, 5], ![0, 1, 3, 4, 5], ![4, 5, 0, 1, 2], ![3, 5, 0, 1, 2],
    ![3, 4, 0, 1, 2]] p

def wit (p q : Fin 6) (γ : Bool) : Fin 6 → Bool := fun r =>
  decide (r = (if tau p 0 = q then tau p 1 else tau p 0)) &&
    (!γ || (decide (tau p 0 ≠ q) && decide (tau p 1 ≠ q)))

theorem tau_inj : ∀ p : Fin 6, Function.Injective (tau p) := by decide

theorem keyG : ∀ p q : Fin 6, p ≠ q → ∀ γ : Bool,
    hG (Function.update (Function.update (wit p q γ) p true) q γ) ≠
    hG (Function.update (Function.update (wit p q γ) p false) q γ) := by decide

theorem keyGP : ∀ (p : Fin 6) (x0 x1 x2 x3 x4 x5 : Bool),
    hG (Function.update ![x0, x1, x2, x3, x4, x5] p false) =
      hP (![x0, x1, x2, x3, x4, x5] ∘ tau p) := by
  decide

theorem keyGQ : ∀ (p : Fin 6) (x0 x1 x2 x3 x4 x5 : Bool),
    hG (Function.update ![x0, x1, x2, x3, x4, x5] p true) =
      hQ (![x0, x1, x2, x3, x4, x5] ∘ tau p) := by
  decide

theorem LB_G (ι : Fin 6 → ℕ) (hι : Function.Injective ι) : LB (lift ι hG) 9 := by
  apply step3 (lift ι hG) 6
  · intro i j hij hi hj γ
    obtain ⟨p, rfl⟩ := in_range hi
    obtain ⟨q, rfl⟩ := in_range hj
    exact dep_res_lift hι p q γ hG ⟨_, keyG p q (fun h => hij (h ▸ rfl)) γ⟩
  · intro i β hi
    obtain ⟨p, rfl⟩ := in_range hi
    obtain ⟨q, q', hq, hq', hqq⟩ := two_others6 p
    refine ⟨not_triv_of_dep2 (hι.ne hqq) (dep_res_lift hι q p β hG ⟨_, keyG q p hq β⟩)
      (dep_res_lift hι q' p β hG ⟨_, keyG q' p hq' β⟩), ?_⟩
    cases β
    · have e : res (ι p) false (lift ι hG) = lift (ι ∘ tau p) hP :=
        (res_lift hι p false hG).trans (lift_comp ι (tau p) _ hP
          (fun b => by rw [vec6 b]; exact keyGP p _ _ _ _ _ _))
      rw [e]; exact LB_P _ (hι.comp (tau_inj p))
    · have e : res (ι p) true (lift ι hG) = lift (ι ∘ tau p) hQ :=
        (res_lift hι p true hG).trans (lift_comp ι (tau p) _ hQ
          (fun b => by rw [vec6 b]; exact keyGQ p _ _ _ _ _ _))
      rw [e]; exact LB_Q _ (hι.comp (tau_inj p))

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

def Mono (f : Fn) : Prop :=
  ∀ y y' : ℕ → Bool, (∀ k, y k = true → y' k = true) → f y = true → f y' = true

theorem bop_mono : ∀ a p q p' q' : Bool, (p = true → p' = true) → (q = true → q' = true) →
    bop a p q = true → bop a p' q' = true := by decide

theorem triv_mono {f : Fn} (h : Triv f) : Mono f := by
  rcases h with ⟨c, rfl⟩ | ⟨k, rfl⟩
  · intro y y' _ h; exact h
  · intro y y' hy h; exact hy k h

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

def Hg : Fin 6 → Fin 6 → Bool := fun a b => decide (a ≠ b ∧ a.val / 3 = b.val / 3)

theorem covT : ∀ x0 x1 x2 x3 x4 x5 : Bool, hG ![x0, x1, x2, x3, x4, x5] = true →
    ∃ a c : Fin 6, a ≠ c ∧ Hg a c = true ∧ ![x0, x1, x2, x3, x4, x5] a = true ∧
      ![x0, x1, x2, x3, x4, x5] c = true := by decide

theorem covF : ∀ x0 x1 x2 x3 x4 x5 : Bool, hG ![x0, x1, x2, x3, x4, x5] = false →
    ∃ a c : Fin 6, a ≠ c ∧ Hg a c = false ∧
      ∀ k : Fin 6, ![x0, x1, x2, x3, x4, x5] k = true → (k = a ∨ k = c) := by decide

theorem eval_mono (C : Circuit) (hm : Monotone2 C) (b b' : Fin 6 → Bool)
    (hb : ∀ k, b k = true → b' k = true) (h : C.eval (List.ofFn b) = true) :
    C.eval (List.ofFn b') = true := by
  have ext : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
      W C 6 C.output (fun k => if hk : k < 6 then x ⟨k, hk⟩ else false) := by
    intro x
    show _ = (C.wires (List.ofFn fun i : Fin 6 =>
      (fun k => if hk : k < 6 then x ⟨k, hk⟩ else false) i)).getD C.output false
    have : (fun i : Fin 6 => (fun k => if hk : k < 6 then x ⟨k, hk⟩ else false) i.val) = x := by
      funext i; simp
    rw [this]; rfl
  rw [ext] at h ⊢
  refine wire_mono C hm 6 C.output _ _ ?_ h
  intro k hk
  by_cases h6 : k < 6
  · simp only [h6, ↓reduceDIte] at hk ⊢; exact hb _ hk
  · simp [h6] at hk

theorem full (C : Circuit) (hm : Monotone2 C)
    (hw : ∀ a b : Fin 6, a ≠ b →
      C.eval (List.ofFn fun i : Fin 6 => decide (i = a ∨ i = b)) = Hg a b) :
    ∀ b : Fin 6 → Bool, C.eval (List.ofFn b) = hG b := by
  have key : ∀ x0 x1 x2 x3 x4 x5 : Bool, C.eval (List.ofFn ![x0, x1, x2, x3, x4, x5]) =
      hG ![x0, x1, x2, x3, x4, x5] := by
    intro x0 x1 x2 x3 x4 x5
    cases h : hG ![x0, x1, x2, x3, x4, x5]
    · obtain ⟨a, c, hac, hH, hk⟩ := covF x0 x1 x2 x3 x4 x5 h
      cases hv : C.eval (List.ofFn ![x0, x1, x2, x3, x4, x5])
      · rfl
      · have := eval_mono C hm _ (fun i : Fin 6 => decide (i = a ∨ i = c))
          (fun k hk' => by simpa using hk k hk') hv
        rw [hw a c hac, hH] at this
        exact absurd this (by decide)
    · obtain ⟨a, c, hac, hH, ha, hc⟩ := covT x0 x1 x2 x3 x4 x5 h
      have h1 := hw a c hac
      rw [hH] at h1
      refine eval_mono C hm _ _ ?_ h1
      intro k hk
      have : k = a ∨ k = c := by simpa using hk
      rcases this with rfl | rfl
      · exact ha
      · exact hc
  intro b
  rw [vec6 b]; exact key _ _ _ _ _ _

theorem circ_lb (C : Circuit) (hm : Monotone2 C)
    (hC : ∀ b : Fin 6 → Bool, C.eval (List.ofFn b) = hG b) : 9 ≤ C.size := by
  have hι : Function.Injective (fun p : Fin 6 => p.val) := Fin.val_injective
  have hW : W C 6 C.output = lift (fun p : Fin 6 => p.val) hG := by
    funext y; exact hC (fun i => y i.val)
  have hnt : ¬ Triv (lift (fun p : Fin 6 => p.val) hG) :=
    not_triv_of_dep2 (hι.ne (by decide : (0 : Fin 6) ≠ 1))
      (dep_lift hι 0 hG ⟨![false, true, false, false, false, false], by decide⟩)
      (dep_lift hι 1 hG ⟨![true, false, false, false, false, false], by decide⟩)
  have h1 : ¬ C.output < 6 := by
    intro h
    rw [W_input C 6 C.output h] at hW
    exact hnt (hW ▸ Or.inr ⟨C.output, rfl⟩)
  have h2 : ¬ 6 + C.gates.length ≤ C.output := by
    intro h
    rw [W_big C 6 C.output h] at hW
    exact hnt (hW ▸ Or.inl ⟨false, rfl⟩)
  obtain ⟨L, hV, hlen, hall⟩ := prog C hm 6 C.gates.length (le_refl _)
  obtain ⟨e, he, hee⟩ := hall (C.output - 6) (by omega)
  have e' : 6 + (C.output - 6) = C.output := by omega
  rw [e', hW] at hee
  obtain ⟨L', hR, hlen', hcov, -⟩ := pruneE L hV
  rcases hcov e he with ht | ⟨d, hd, hde⟩
  · rw [hee] at ht; exact absurd ht hnt
  · have := LB_G _ hι L' hR ⟨d, hd, hde.trans hee⟩
    show 9 ≤ C.gates.length
    omega

def tab : Circuit :=
  ⟨[⟨GateOp.or, [0, 10]⟩, ⟨GateOp.or, [7, 5]⟩, ⟨GateOp.or, [2, 9]⟩, ⟨GateOp.or, [6, 4]⟩,
    ⟨GateOp.or, [1, 11]⟩, ⟨GateOp.or, [8, 3]⟩, ⟨GateOp.or, [13, 17]⟩, ⟨GateOp.and, [12, 18]⟩,
    ⟨GateOp.or, [13, 15]⟩, ⟨GateOp.and, [14, 20]⟩, ⟨GateOp.or, [15, 17]⟩,
    ⟨GateOp.and, [16, 22]⟩, ⟨GateOp.or, [19, 21]⟩, ⟨GateOp.or, [24, 23]⟩], 25⟩

theorem tab_mono : Monotone2 tab := by
  intro g hg
  simp only [tab, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp

theorem tab_rep : PEqualNP.Represents.Represents
    (fun u v : Fin 6 => Hg u ((Equiv.refl (Fin 6)).symm v)) tab := by decide

theorem rep14 : PEqualNP.Represents.RepSizeAtMost
    (fun u v : Fin 6 => Hg u ((Equiv.refl (Fin 6)).symm v)) 14 :=
  ⟨tab, tab_mono, by decide, tab_rep⟩

end PEqualNP.Outside.L_meta_18533

theorem PEqualNP.Outside.L_meta_18533 :
¬ (∀ (n s : ℕ) (H : Fin n → Fin n → Bool) (π : Equiv.Perm (Fin n)), (∀ a b, H a b = H b a) → (∀ a, H a a = false) → (∀ a, ∃ b, H a b = true) → PEqualNP.Represents.RepSizeAtMost (fun u v : Fin n => H u (π.symm v)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size + n ≤ s ∧ (∀ a : Fin n, C.eval (List.ofFn fun i : Fin n => decide (i = a)) = false) ∧ (∀ a b : Fin n, a ≠ b → C.eval (List.ofFn fun i : Fin n => decide (i = a ∨ i = b)) = H a b)) := by
  intro h
  obtain ⟨C, hm, hs, -, h2⟩ := h 6 14 PEqualNP.Outside.L_meta_18533.Hg (Equiv.refl (Fin 6))
    (by decide) (by decide) (by decide) PEqualNP.Outside.L_meta_18533.rep14
  have h9 := PEqualNP.Outside.L_meta_18533.circ_lb C hm
    (PEqualNP.Outside.L_meta_18533.full C hm h2)
  omega
