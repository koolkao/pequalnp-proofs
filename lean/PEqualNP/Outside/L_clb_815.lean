import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_815

-- The initial lemmas reuse the project's switching proof. The balanced count keeps the threshold centered.

namespace Switching.Plan

open PEqualNP.CircuitLowerBounds

abbrev BF (V : Type) := (V → Bool) → Bool

def Cert1 {V : Type} (w : ℕ) (f : BF V) : Prop :=
  ∀ x, f x = true → ∃ S : Finset V, S.card ≤ w ∧ ∀ y : V → Bool, (∀ i ∈ S, y i = x i) → f y = true

def Cert0 {V : Type} (w : ℕ) (f : BF V) : Prop :=
  ∀ x, f x = false → ∃ S : Finset V, S.card ≤ w ∧ ∀ y : V → Bool, (∀ i ∈ S, y i = x i) → f y = false

def Low {V : Type} (w : ℕ) (f : BF V) : Prop := Cert1 w f ∧ Cert0 w f

abbrev Restr (V : Type) := V → Option Bool

abbrev Stars {V : Type} (ρ : Restr V) := {v : V // ρ v = none}

def fill {V : Type} (ρ : Restr V) (y : Stars ρ → Bool) : V → Bool :=
  fun v => if h : ρ v = none then y ⟨v, h⟩ else (ρ v).getD false

def restr {V : Type} (ρ : Restr V) (f : BF V) : BF (Stars ρ) := fun y => f (fill ρ y)

def IsCirc {V : Type} (w k : ℕ) (G : Finset (BF V)) (lev : BF V → ℕ) : Prop :=
  ∀ g ∈ G, 2 ≤ lev g ∧ lev g ≤ k ∧ ∃ I : Set (BF V),
    (∀ h ∈ I, (h ∈ G ∧ lev h < lev g) ∨ Low w h) ∧
    ((∀ x, g x = true ↔ ∃ h ∈ I, h x = true) ∨ (∀ x, g x = true ↔ ∀ h ∈ I, h x = true))

end Switching.Plan

namespace Switching.Core

variable {n : ℕ}

abbrev Lit (n : ℕ) := Fin n × Bool

abbrev Term (n : ℕ) := List (Lit n)

abbrev DNF (n : ℕ) := List (Term n)

abbrev Restr (n : ℕ) := Fin n → Option Bool

def stars (ρ : Restr n) : ℕ := (Finset.univ.filter fun v => ρ v = none).card

def R (n l : ℕ) : Finset (Restr n) := Finset.univ.filter fun ρ => stars ρ = l

def Term.eval (T : Term n) (x : Fin n → Bool) : Bool := T.all fun p => x p.1 == p.2

def DNF.eval (F : DNF n) (x : Fin n → Bool) : Bool := F.any fun T => T.eval x

def Compat (ρ : Restr n) (x : Fin n → Bool) : Prop := ∀ v b, ρ v = some b → x v = b

def Term.Dead (T : Term n) (ρ : Restr n) : Prop :=
  ∃ p ∈ T, ρ p.1 = some (!p.2) ∨ (p.1, !p.2) ∈ T

private def deadDecidable (T : Term n) (ρ : Restr n) : Decidable (T.Dead ρ) := by
  unfold Term.Dead; infer_instance

def Term.free (T : Term n) (ρ : Restr n) : List (Fin n) :=
  ((T.map Prod.fst).dedup).filter fun v => ρ v = none

def firstLive (F : DNF n) (ρ : Restr n) : Option (Term n) :=
  F.find? fun T =>
    let _ : Decidable (T.Dead ρ) := deadDecidable T ρ
    decide (¬ T.Dead ρ)

def ext (ρ : Restr n) (V : List (Fin n)) (f : Fin n → Bool) : Restr n :=
  fun v => if v ∈ V then some (f v) else ρ v

def cdtAux : ℕ → DNF n → Restr n → ℕ
  | 0, _, _ => 0
  | k + 1, F, ρ =>
    match firstLive F ρ with
    | none => 0
    | some T =>
      if T.free ρ = [] then 0
      else (T.free ρ).length +
        Finset.univ.sup fun π : Fin n → Bool => cdtAux k F (ext ρ (T.free ρ) π)

def cdt (F : DNF n) (ρ : Restr n) : ℕ := cdtAux n F ρ

def bad (F : DNF n) (l t : ℕ) : Finset (Restr n) := (R n l).filter fun ρ => t ≤ cdt F ρ

theorem cdtAux_zero (F : DNF n) (ρ : Restr n) : cdtAux 0 F ρ = 0 := rfl

theorem cdtAux_succ_none {k : ℕ} {F : DNF n} {ρ : Restr n} (h : firstLive F ρ = none) :
    cdtAux (k + 1) F ρ = 0 := by
  simp only [cdtAux, h]

theorem cdtAux_succ_some {k : ℕ} {F : DNF n} {ρ : Restr n} {T : Term n}
    (h : firstLive F ρ = some T) :
    cdtAux (k + 1) F ρ = if T.free ρ = [] then 0
      else (T.free ρ).length +
        Finset.univ.sup fun π : Fin n → Bool => cdtAux k F (ext ρ (T.free ρ) π) := by
  simp only [cdtAux, h]

theorem firstLive_mem {F : DNF n} {ρ : Restr n} {T : Term n} (h : firstLive F ρ = some T) :
    T ∈ F := List.mem_of_find?_eq_some h

theorem firstLive_not_dead {F : DNF n} {ρ : Restr n} {T : Term n}
    (h : firstLive F ρ = some T) : ¬ T.Dead ρ := by
  have := List.find?_some h
  simpa using this

theorem mem_free {T : Term n} {ρ : Restr n} {v : Fin n} :
    v ∈ T.free ρ ↔ (∃ b, (v, b) ∈ T) ∧ ρ v = none := by
  simp [Term.free, List.mem_filter]

theorem free_nodup (T : Term n) (ρ : Restr n) : (T.free ρ).Nodup :=
  (List.nodup_dedup _).filter _

theorem free_star {T : Term n} {ρ : Restr n} {v : Fin n} (h : v ∈ T.free ρ) : ρ v = none :=
  (mem_free.1 h).2

theorem ext_of_mem {ρ : Restr n} {V : List (Fin n)} {f : Fin n → Bool} {v : Fin n}
    (h : v ∈ V) : ext ρ V f v = some (f v) := by simp [ext, h]

theorem ext_of_not_mem {ρ : Restr n} {V : List (Fin n)} {f : Fin n → Bool} {v : Fin n}
    (h : v ∉ V) : ext ρ V f v = ρ v := by simp [ext, h]

theorem ext_nil (ρ : Restr n) (f : Fin n → Bool) : ext ρ [] f = ρ := by
  funext v; simp [ext]

theorem ext_congr {ρ : Restr n} {V : List (Fin n)} {f g : Fin n → Bool}
    (h : ∀ v ∈ V, f v = g v) : ext ρ V f = ext ρ V g := by
  funext v
  by_cases hv : v ∈ V
  · simp [ext, hv, h v hv]
  · simp [ext, hv]

theorem stars_ext {ρ : Restr n} {V : List (Fin n)} (f : Fin n → Bool) (hV : V.Nodup)
    (hs : ∀ v ∈ V, ρ v = none) : stars (ext ρ V f) + V.length = stars ρ := by
  classical
  unfold stars
  have h1 : (Finset.univ.filter fun v => ext ρ V f v = none)
      = (Finset.univ.filter fun v => ρ v = none) \ V.toFinset := by
    ext v
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter, List.mem_toFinset]
    by_cases hv : v ∈ V
    · simp [ext, hv]
    · simp [ext, hv]
  have h2 : V.toFinset ⊆ Finset.univ.filter fun v => ρ v = none := by
    intro v hv
    simp only [List.mem_toFinset] at hv
    simp [hs v hv]
  rw [h1, Finset.card_sdiff_of_subset h2, List.toFinset_card_of_nodup hV]
  have := Finset.card_le_card h2
  rw [List.toFinset_card_of_nodup hV] at this
  omega

theorem stars_ext_fixed {ρ : Restr n} {V : List (Fin n)} (f : Fin n → Bool)
    (hs : ∀ v ∈ V, ρ v ≠ none) : stars (ext ρ V f) = stars ρ := by
  unfold stars
  congr 1
  ext v
  rw [Finset.mem_filter, Finset.mem_filter]
  by_cases hv : v ∈ V
  · simp [ext, hv, hs v hv]
  · simp [ext, hv]

theorem stars_le (ρ : Restr n) : stars ρ ≤ n := by
  unfold stars
  calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := by simp

theorem dead_mono {T : Term n} {ρ θ : Restr n} (h : ∀ v b, ρ v = some b → θ v = some b)
    (hd : T.Dead ρ) : T.Dead θ := by
  obtain ⟨p, hp, h1 | h2⟩ := hd
  · exact ⟨p, hp, Or.inl (h _ _ h1)⟩
  · exact ⟨p, hp, Or.inr h2⟩

theorem firstLive_of_mono {F : DNF n} {ρ θ : Restr n} {T : Term n}
    (h : firstLive F ρ = some T) (hm : ∀ T' : Term n, T'.Dead ρ → T'.Dead θ)
    (hT : ¬ T.Dead θ) : firstLive F θ = some T := by
  unfold firstLive at h ⊢
  induction F with
  | nil => simp at h
  | cons A F ih =>
    rw [List.find?_cons] at h ⊢
    by_cases hA : A.Dead ρ
    · have hA' : A.Dead θ := hm A hA
      simp only [hA, not_true_eq_false, decide_false] at h
      simp only [hA', not_true_eq_false, decide_false]
      exact ih h
    · simp only [hA, not_false_eq_true, decide_true, Option.some.injEq] at h
      subst h
      simp [hT]

end Switching.Core

namespace Switching.Core

variable {n : ℕ}

def Term.sat (T : Term n) : Fin n → Bool := fun v =>
  match T.find? (fun p => decide (p.1 = v)) with
  | some p => p.2
  | none => false

theorem sat_of_mem {T : Term n} {ρ : Restr n} (hT : ¬ T.Dead ρ) {v : Fin n} {b : Bool}
    (h : (v, b) ∈ T) : T.sat v = b := by
  unfold Term.sat
  cases hf : T.find? (fun p => decide (p.1 = v)) with
  | none =>
    have := List.find?_eq_none.1 hf (v, b) h
    simp at this
  | some p =>
    have hp := List.find?_some hf
    have hm := List.mem_of_find?_eq_some hf
    simp only [decide_eq_true_eq] at hp
    show p.2 = b
    by_contra hne
    apply hT
    refine ⟨(v, b), h, Or.inr ?_⟩
    have : p = (v, !b) := by
      refine Prod.ext hp ?_
      show p.2 = !b
      cases hb : p.2 <;> cases b <;> simp_all
    rw [← this]; exact hm

def pos (T : Term n) (v : Fin n) : ℕ := T.findIdx (fun p => decide (p.1 = v))

theorem pos_lt {T : Term n} {v : Fin n} (h : ∃ b, (v, b) ∈ T) : pos T v < T.length := by
  obtain ⟨b, hb⟩ := h
  exact List.findIdx_lt_length_of_exists ⟨(v, b), hb, by simp⟩

theorem getElem?_pos {T : Term n} {v : Fin n} (h : ∃ b, (v, b) ∈ T) :
    (T[pos T v]?).map Prod.fst = some v := by
  have hlt := pos_lt h
  have := List.findIdx_getElem (w := hlt)
  simp only [decide_eq_true_eq] at this
  rw [List.getElem?_eq_getElem hlt]
  exact congrArg some this

def codeBlock (T : Term n) (π : Fin n → Bool) : List (Fin n) → List (ℕ × Bool × Bool)
  | [] => []
  | [v] => [(pos T v, π v, true)]
  | v :: v' :: V => (pos T v, π v, false) :: codeBlock T π (v' :: V)

theorem codeBlock_length (T : Term n) (π : Fin n → Bool) :
    ∀ V : List (Fin n), (codeBlock T π V).length = V.length
  | [] => rfl
  | [_] => rfl
  | _ :: v' :: V => by
    simp only [codeBlock, List.length_cons, codeBlock_length T π (v' :: V)]

theorem codeBlock_fst_lt (T : Term n) (π : Fin n → Bool) :
    ∀ V : List (Fin n), (∀ v ∈ V, ∃ b, (v, b) ∈ T) → ∀ e ∈ codeBlock T π V, e.1 < T.length
  | [], _, e, he => by simp [codeBlock] at he
  | [v], hV, e, he => by
    simp only [codeBlock, List.mem_singleton] at he
    subst he
    exact pos_lt (hV v (by simp))
  | v :: v' :: V, hV, e, he => by
    simp only [codeBlock, List.mem_cons] at he
    rcases he with rfl | he
    · exact pos_lt (hV v (by simp))
    · exact codeBlock_fst_lt T π (v' :: V) (fun u hu => hV u (by simp [List.mem_cons] at hu ⊢; tauto)) e
        (by simpa [List.mem_cons] using he)

theorem codeBlock_inj (T : Term n) (π π₂ : Fin n → Bool) :
    ∀ (V V₂ : List (Fin n)) (c c₂ : List (ℕ × Bool × Bool)), V ≠ [] → V₂ ≠ [] →
      codeBlock T π V ++ c = codeBlock T π₂ V₂ ++ c₂ →
      V.map (fun v => (pos T v, π v)) = V₂.map (fun v => (pos T v, π₂ v)) ∧ c = c₂
  | [], _, _, _, h, _, _ => absurd rfl h
  | _ :: _, [], _, _, _, h, _ => absurd rfl h
  | [v], [v₂], c, c₂, _, _, h => by
    simp only [codeBlock, List.cons_append, List.nil_append, List.cons.injEq, Prod.mk.injEq,
      and_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    simp [h1, h2, h3]
  | [v], v₂ :: v₂' :: W, c, c₂, _, _, h => by
    simp [codeBlock] at h
  | v :: v' :: V, [v₂], c, c₂, _, _, h => by
    simp [codeBlock] at h
  | v :: v' :: V, v₂ :: v₂' :: W, c, c₂, _, _, h => by
    simp only [codeBlock, List.cons_append, List.cons.injEq, Prod.mk.injEq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have ih := codeBlock_inj T π π₂ (v' :: V) (v₂' :: W) c c₂ (by simp) (by simp) h3
    refine ⟨?_, ih.2⟩
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq]
    exact ⟨⟨h1, h2⟩, by simpa using ih.1⟩

theorem eq_of_map_pos {T : Term n} {π π₂ : Fin n → Bool} :
    ∀ {V V₂ : List (Fin n)}, (∀ v ∈ V, ∃ b, (v, b) ∈ T) → (∀ v ∈ V₂, ∃ b, (v, b) ∈ T) →
      V.map (fun v => (pos T v, π v)) = V₂.map (fun v => (pos T v, π₂ v)) →
      V = V₂ ∧ ∀ v ∈ V, π v = π₂ v
  | [], [], _, _, _ => by simp
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | v :: V, v₂ :: V₂, hV, hV₂, h => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have hv : v = v₂ := by
      have a := getElem?_pos (hV v (by simp))
      have b := getElem?_pos (hV₂ v₂ (by simp))
      rw [h1] at a
      rw [a] at b
      exact Option.some.inj b
    subst hv
    have ih := eq_of_map_pos (fun u hu => hV u (by simp [hu])) (fun u hu => hV₂ u (by simp [hu])) h3
    refine ⟨by rw [ih.1], ?_⟩
    intro u hu
    rcases List.mem_cons.1 hu with rfl | hu
    · exact h2
    · exact ih.2 u hu

open Classical in

noncomputable def pick (k m : ℕ) (F : DNF n) (ρ : Restr n) (V : List (Fin n)) : Fin n → Bool :=
  if h : ∃ π : Fin n → Bool, m ≤ cdtAux k F (ext ρ V π) then h.choose else fun _ => false

theorem pick_spec {k m : ℕ} {F : DNF n} {ρ : Restr n} {V : List (Fin n)}
    (h : m ≤ Finset.univ.sup fun π : Fin n → Bool => cdtAux k F (ext ρ V π)) :
    m ≤ cdtAux k F (ext ρ V (pick k m F ρ V)) := by
  obtain ⟨π, -, hπ⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun π : Fin n → Bool => cdtAux k F (ext ρ V π))
  have hex : ∃ π : Fin n → Bool, m ≤ cdtAux k F (ext ρ V π) := ⟨π, hπ ▸ h⟩
  unfold pick
  rw [dite_eq_left hex]
  exact hex.choose_spec

noncomputable def enc : ℕ → ℕ → DNF n → Restr n → Restr n × List (ℕ × Bool × Bool)
  | 0, _, _, ρ => (ρ, [])
  | k + 1, s, F, ρ =>
    match firstLive F ρ with
    | none => (ρ, [])
    | some T =>
      if s ≤ (T.free ρ).length then
        (ext ρ ((T.free ρ).take s) T.sat, codeBlock T (fun _ => false) ((T.free ρ).take s))
      else
        (ext (enc k (s - (T.free ρ).length) F
            (ext ρ (T.free ρ) (pick k (s - (T.free ρ).length) F ρ (T.free ρ)))).1
          (T.free ρ) T.sat,
         codeBlock T (pick k (s - (T.free ρ).length) F ρ (T.free ρ)) (T.free ρ) ++
          (enc k (s - (T.free ρ).length) F
            (ext ρ (T.free ρ) (pick k (s - (T.free ρ).length) F ρ (T.free ρ)))).2)

theorem enc_zero (s : ℕ) (F : DNF n) (ρ : Restr n) : enc 0 s F ρ = (ρ, []) := rfl

theorem enc_succ_none {k s : ℕ} {F : DNF n} {ρ : Restr n} (h : firstLive F ρ = none) :
    enc (k + 1) s F ρ = (ρ, []) := by
  simp only [enc, h]

theorem enc_succ_some {k s : ℕ} {F : DNF n} {ρ : Restr n} {T : Term n}
    (h : firstLive F ρ = some T) :
    enc (k + 1) s F ρ =
      if s ≤ (T.free ρ).length then
        (ext ρ ((T.free ρ).take s) T.sat, codeBlock T (fun _ => false) ((T.free ρ).take s))
      else
        (ext (enc k (s - (T.free ρ).length) F
            (ext ρ (T.free ρ) (pick k (s - (T.free ρ).length) F ρ (T.free ρ)))).1
          (T.free ρ) T.sat,
         codeBlock T (pick k (s - (T.free ρ).length) F ρ (T.free ρ)) (T.free ρ) ++
          (enc k (s - (T.free ρ).length) F
            (ext ρ (T.free ρ) (pick k (s - (T.free ρ).length) F ρ (T.free ρ)))).2) := by
  simp only [enc, h]

theorem bad_unfold {k s : ℕ} {F : DNF n} {ρ : Restr n} (hs : 1 ≤ s)
    (hb : s ≤ cdtAux (k + 1) F ρ) :
    ∃ T, firstLive F ρ = some T ∧ T.free ρ ≠ [] ∧
      s ≤ (T.free ρ).length +
        Finset.univ.sup fun π : Fin n → Bool => cdtAux k F (ext ρ (T.free ρ) π) := by
  cases hf : firstLive F ρ with
  | none => rw [cdtAux_succ_none hf] at hb; omega
  | some T =>
    rw [cdtAux_succ_some hf] at hb
    by_cases hV : T.free ρ = []
    · rw [ite_eq_left hV] at hb; omega
    · rw [ite_eq_right hV] at hb; exact ⟨T, rfl, hV, hb⟩

theorem free_sub {T : Term n} {ρ : Restr n} : ∀ v ∈ T.free ρ, ∃ b, (v, b) ∈ T :=
  fun _ hv => (mem_free.1 hv).1

theorem enc_extends : ∀ (k s : ℕ) (F : DNF n) (ρ : Restr n) (v : Fin n) (b : Bool),
    ρ v = some b → (enc k s F ρ).1 v = some b
  | 0, _, _, _, _, _, h => h
  | k + 1, s, F, ρ, v, b, h => by
    cases hf : firstLive F ρ with
    | none => rw [enc_succ_none hf]; exact h
    | some T =>
      rw [enc_succ_some hf]
      have hv : v ∉ T.free ρ := fun hv => by rw [free_star hv] at h; cases h
      split_ifs with hle
      · show ext ρ ((T.free ρ).take s) T.sat v = some b
        rw [ext_of_not_mem (fun hv' => hv (List.mem_of_mem_take hv'))]; exact h
      · show ext _ (T.free ρ) T.sat v = some b
        rw [ext_of_not_mem hv]
        exact enc_extends k _ F _ v b (by rw [ext_of_not_mem hv]; exact h)

theorem enc_s_zero (k : ℕ) (F : DNF n) (ρ : Restr n) : enc k 0 F ρ = (ρ, []) := by
  cases k with
  | zero => rfl
  | succ k =>
    cases hf : firstLive F ρ with
    | none => exact enc_succ_none hf
    | some T => rw [enc_succ_some hf]; simp [ext_nil, codeBlock]

theorem enc_stars : ∀ (k s : ℕ) (F : DNF n) (ρ : Restr n), s ≤ cdtAux k F ρ →
    stars (enc k s F ρ).1 + s = stars ρ := by
  intro k
  induction k with
  | zero =>
    intro s F ρ hb
    rw [cdtAux_zero] at hb
    have : s = 0 := by omega
    subst this; rfl
  | succ k ih =>
    intro s F ρ hb
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · rw [enc_s_zero]; rfl
    · obtain ⟨T, hf, hV, hb'⟩ := bad_unfold hs hb
      rw [enc_succ_some hf]
      split_ifs with hle
      · have := stars_ext (ρ := ρ) T.sat ((free_nodup T ρ).sublist (List.take_sublist s _))
          (fun v hv => free_star (List.mem_of_mem_take hv))
        rw [List.length_take, Nat.min_eq_left hle] at this
        exact this
      · have hp := pick_spec (k := k) (m := s - (T.free ρ).length) (F := F) (ρ := ρ)
          (V := T.free ρ) (by omega)
        have h1 := ih _ F _ hp
        have h2 := stars_ext (ρ := ρ) (pick k (s - (T.free ρ).length) F ρ (T.free ρ))
          (free_nodup T ρ) (fun v hv => free_star hv)
        have h3 := stars_ext_fixed (ρ := (enc k (s - (T.free ρ).length) F
            (ext ρ (T.free ρ) (pick k (s - (T.free ρ).length) F ρ (T.free ρ)))).1)
          (V := T.free ρ) T.sat (fun v hv => by
            rw [enc_extends k _ F _ v _ (ext_of_mem hv)]; simp)
        show stars (ext _ (T.free ρ) T.sat) + s = stars ρ
        rw [h3]; omega

theorem enc_code_length : ∀ (k s : ℕ) (F : DNF n) (ρ : Restr n), s ≤ cdtAux k F ρ →
    (enc k s F ρ).2.length = s := by
  intro k
  induction k with
  | zero =>
    intro s F ρ hb
    rw [cdtAux_zero] at hb
    have : s = 0 := by omega
    subst this; rfl
  | succ k ih =>
    intro s F ρ hb
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · rw [enc_s_zero]; rfl
    · obtain ⟨T, hf, hV, hb'⟩ := bad_unfold hs hb
      rw [enc_succ_some hf]
      split_ifs with hle
      · show (codeBlock T _ ((T.free ρ).take s)).length = s
        rw [codeBlock_length, List.length_take, Nat.min_eq_left hle]
      · have hp := pick_spec (k := k) (m := s - (T.free ρ).length) (F := F) (ρ := ρ)
          (V := T.free ρ) (by omega)
        have h1 := ih _ F _ hp
        show (codeBlock T _ (T.free ρ) ++ _).length = s
        rw [List.length_append, codeBlock_length, h1]; omega

theorem enc_code_lt {w : ℕ} : ∀ (k s : ℕ) (F : DNF n) (ρ : Restr n),
    (∀ T ∈ F, T.length ≤ w) → ∀ e ∈ (enc k s F ρ).2, e.1 < w
  | 0, _, _, _, _, e, he => by simp [enc_zero] at he
  | k + 1, s, F, ρ, hw, e, he => by
    cases hf : firstLive F ρ with
    | none => rw [enc_succ_none hf] at he; simp at he
    | some T =>
      rw [enc_succ_some hf] at he
      have hT := hw T (firstLive_mem hf)
      split_ifs at he with hle
      · exact lt_of_lt_of_le (codeBlock_fst_lt T _ _
          (fun v hv => free_sub v (List.mem_of_mem_take hv)) e he) hT
      · rcases List.mem_append.1 he with he | he
        · exact lt_of_lt_of_le (codeBlock_fst_lt T _ _ free_sub e he) hT
        · exact enc_code_lt k _ F _ hw e he

theorem enc_firstLive {k s : ℕ} {F : DNF n} {ρ : Restr n} {T : Term n}
    (hf : firstLive F ρ = some T) : firstLive F (enc (k + 1) s F ρ).1 = some T := by
  have hnd := firstLive_not_dead hf
  refine firstLive_of_mono hf (fun T' => dead_mono (enc_extends (k + 1) s F ρ)) ?_
  rintro ⟨p, hp, h1 | h2⟩
  · cases hρ : ρ p.1 with
    | some c =>
      rw [enc_extends (k + 1) s F ρ p.1 c hρ] at h1
      exact hnd ⟨p, hp, Or.inl (by rw [hρ]; exact h1)⟩
    | none =>
      have hmem : p.1 ∈ T.free ρ := mem_free.2 ⟨⟨p.2, hp⟩, hρ⟩
      have hsat : T.sat p.1 = p.2 := sat_of_mem hnd (v := p.1) (b := p.2) hp
      rw [enc_succ_some hf] at h1
      split_ifs at h1 with hle
      · change ext ρ ((T.free ρ).take s) T.sat p.1 = some (!p.2) at h1
        by_cases hv : p.1 ∈ (T.free ρ).take s
        · rw [ext_of_mem hv, hsat] at h1
          cases hb : p.2 <;> simp [hb] at h1
        · rw [ext_of_not_mem hv, hρ] at h1; cases h1
      · change ext _ (T.free ρ) T.sat p.1 = some (!p.2) at h1
        rw [ext_of_mem hmem, hsat] at h1
        cases hb : p.2 <;> simp [hb] at h1
  · exact hnd ⟨p, hp, Or.inr h2⟩

theorem enc_inj : ∀ (k s : ℕ) (F : DNF n) (ρ ρ₂ : Restr n), 1 ≤ s → s ≤ cdtAux k F ρ →
    s ≤ cdtAux k F ρ₂ → enc k s F ρ = enc k s F ρ₂ → ρ = ρ₂ := by
  intro k
  induction k with
  | zero =>
    intro s F ρ ρ₂ hs hb _ _
    rw [cdtAux_zero] at hb; omega
  | succ k ih =>
    intro s F ρ ρ₂ hs hb hb₂ he
    obtain ⟨T, hf, hV, hb'⟩ := bad_unfold hs hb
    obtain ⟨T₂, hf₂, hV₂, hb₂'⟩ := bad_unfold hs hb₂
    have hTT : T = T₂ := by
      have a := enc_firstLive (k := k) (s := s) hf
      have b := enc_firstLive (k := k) (s := s) hf₂
      rw [he] at a
      rw [a] at b
      exact Option.some.inj b
    subst hTT
    rw [enc_succ_some hf, enc_succ_some hf₂] at he
    by_cases hle : s ≤ (T.free ρ).length <;> by_cases hle₂ : s ≤ (T.free ρ₂).length
    · rw [ite_eq_left hle, ite_eq_left hle₂] at he
      obtain ⟨heθ, hec⟩ := Prod.mk.inj he
      have hne : (T.free ρ).take s ≠ [] := by
        intro h0
        have := congrArg List.length h0
        rw [List.length_take, Nat.min_eq_left hle] at this
        simp at this; omega
      have hne₂ : (T.free ρ₂).take s ≠ [] := by
        intro h0
        have := congrArg List.length h0
        rw [List.length_take, Nat.min_eq_left hle₂] at this
        simp at this; omega
      have h1 := codeBlock_inj T _ _ _ _ [] [] hne hne₂ (by simpa using hec)
      have h2 := eq_of_map_pos (fun v hv => free_sub v (List.mem_of_mem_take hv))
        (fun v hv => free_sub v (List.mem_of_mem_take hv)) h1.1
      funext v
      by_cases hv : v ∈ (T.free ρ).take s
      · have hv₂ : v ∈ (T.free ρ₂).take s := h2.1 ▸ hv
        rw [free_star (List.mem_of_mem_take hv), free_star (List.mem_of_mem_take hv₂)]
      · have hv₂ : v ∉ (T.free ρ₂).take s := fun h => hv (h2.1 ▸ h)
        have := congrFun heθ v
        rwa [ext_of_not_mem hv, ext_of_not_mem hv₂] at this
    · rw [ite_eq_left hle, ite_eq_right hle₂] at he
      obtain ⟨heθ, hec⟩ := Prod.mk.inj he
      have hne : (T.free ρ).take s ≠ [] := by
        intro h0
        have := congrArg List.length h0
        rw [List.length_take, Nat.min_eq_left hle] at this
        simp at this; omega
      have h1 := codeBlock_inj T _ _ _ _ [] _ hne hV₂ (by simpa using hec)
      have := congrArg List.length h1.1
      rw [List.length_map, List.length_map, List.length_take, Nat.min_eq_left hle] at this
      omega
    · rw [ite_eq_right hle, ite_eq_left hle₂] at he
      obtain ⟨heθ, hec⟩ := Prod.mk.inj he
      have hne₂ : (T.free ρ₂).take s ≠ [] := by
        intro h0
        have := congrArg List.length h0
        rw [List.length_take, Nat.min_eq_left hle₂] at this
        simp at this; omega
      have h1 := codeBlock_inj T _ _ _ _ _ [] hV hne₂ (by simpa using hec)
      have := congrArg List.length h1.1
      rw [List.length_map, List.length_map, List.length_take, Nat.min_eq_left hle₂] at this
      omega
    · rw [ite_eq_right hle, ite_eq_right hle₂] at he
      obtain ⟨heθ, hec⟩ := Prod.mk.inj he
      have h1 := codeBlock_inj T _ _ _ _ _ _ hV hV₂ hec
      have h2 := eq_of_map_pos free_sub free_sub h1.1
      have hVV : T.free ρ₂ = T.free ρ := h2.1.symm
      rw [hVV] at heθ h1 hle₂ hb₂'
      have hπ : ext ρ₂ (T.free ρ) (pick k (s - (T.free ρ).length) F ρ₂ (T.free ρ))
          = ext ρ₂ (T.free ρ) (pick k (s - (T.free ρ).length) F ρ (T.free ρ)) := by
        apply ext_congr
        intro v hv
        have := h2.2 v hv
        rw [hVV] at this
        exact this.symm
      have hp := pick_spec (k := k) (m := s - (T.free ρ).length) (F := F) (ρ := ρ)
        (V := T.free ρ) (by omega)
      have hp₂ := pick_spec (k := k) (m := s - (T.free ρ).length) (F := F) (ρ := ρ₂)
        (V := T.free ρ) (by omega)
      rw [hπ] at hp₂ heθ
      rw [hπ] at h1
      have hr : enc k (s - (T.free ρ).length) F
            (ext ρ (T.free ρ) (pick k (s - (T.free ρ).length) F ρ (T.free ρ)))
          = enc k (s - (T.free ρ).length) F
            (ext ρ₂ (T.free ρ) (pick k (s - (T.free ρ).length) F ρ (T.free ρ))) := by
        refine Prod.ext ?_ h1.2
        funext v
        by_cases hv : v ∈ T.free ρ
        · rw [enc_extends k _ F _ v _ (ext_of_mem hv), enc_extends k _ F _ v _ (ext_of_mem hv)]
        · have := congrFun heθ v
          rwa [ext_of_not_mem hv, ext_of_not_mem hv] at this
      have hee := ih _ F _ _ (by omega) hp hp₂ hr
      funext v
      by_cases hv : v ∈ T.free ρ
      · have hv₂ : v ∈ T.free ρ₂ := by rw [hVV]; exact hv
        rw [free_star hv, free_star hv₂]
      · have := congrFun hee v
        rwa [ext_of_not_mem hv, ext_of_not_mem hv] at this

end Switching.Core

namespace Switching.Core

variable {n : ℕ}

theorem mem_R {ρ : Restr n} {l : ℕ} : ρ ∈ R n l ↔ stars ρ = l := by
  simp [R]

def codes (w t : ℕ) : Finset (List (ℕ × Bool × Bool)) :=
  (Finset.univ : Finset (List.Vector (Fin w × Bool × Bool) t)).image
    fun v => v.toList.map fun e => (e.1.val, e.2)

theorem card_codes (w t : ℕ) : (codes w t).card ≤ (4 * w) ^ t := by
  unfold codes
  refine le_trans Finset.card_image_le ?_
  rw [Finset.card_univ, card_vector]
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  apply le_of_eq; ring

theorem pmap_back {w : ℕ} : ∀ (c : List (ℕ × Bool × Bool)) (h : ∀ e ∈ c, e.1 < w),
    (c.pmap (fun e he => ((⟨e.1, he⟩ : Fin w), e.2)) h).map (fun e => (e.1.val, e.2)) = c
  | [], _ => rfl
  | a :: c, h => by
    simp only [List.pmap, List.map_cons, List.cons.injEq, true_and]
    exact pmap_back c (fun e he => h e (List.mem_cons_of_mem _ he))

theorem mem_codes {w t : ℕ} {c : List (ℕ × Bool × Bool)} (hl : c.length = t)
    (h : ∀ e ∈ c, e.1 < w) : c ∈ codes w t := by
  unfold codes
  rw [Finset.mem_image]
  refine ⟨⟨c.pmap (fun e he => ((⟨e.1, he⟩ : Fin w), e.2)) h, by simp [hl]⟩,
    Finset.mem_univ _, ?_⟩
  exact pmap_back c h

theorem le_of_mem_bad {F : DNF n} {l t : ℕ} {ρ : Restr n} (h : ρ ∈ bad F l t) : t ≤ l := by
  unfold bad at h
  rw [Finset.mem_filter] at h
  have := enc_stars n t F ρ h.2
  rw [mem_R.1 h.1] at this
  omega

theorem eval_false_of_dead {T : Term n} {ρ : Restr n} {x : Fin n → Bool} (hx : Compat ρ x)
    (hd : T.Dead ρ) : T.eval x = false := by
  unfold Term.eval
  rw [Bool.eq_false_iff]
  intro hall
  rw [List.all_eq_true] at hall
  obtain ⟨p, hp, h1 | h2⟩ := hd
  · have := hall p hp
    rw [hx _ _ h1] at this
    cases hb : p.2 <;> simp [hb] at this
  · have a := hall p hp
    have b := hall _ h2
    simp only [beq_iff_eq] at a b
    rw [a] at b
    cases hb : p.2 <;> simp [hb] at b

theorem eval_false_of_firstLive_none {F : DNF n} {ρ : Restr n} {x : Fin n → Bool}
    (hx : Compat ρ x) (h : firstLive F ρ = none) : F.eval x = false := by
  unfold DNF.eval
  rw [Bool.eq_false_iff]
  intro hany
  rw [List.any_eq_true] at hany
  obtain ⟨T, hT, hTx⟩ := hany
  have notLive := List.find?_eq_none.1 h T hT
  have dead : T.Dead ρ := by
    let _ : Decidable (T.Dead ρ) := deadDecidable T ρ
    by_contra live
    exact notLive (decide_eq_true live)
  rw [eval_false_of_dead hx dead] at hTx
  cases hTx

theorem eval_true_of_live_closed {T : Term n} {ρ : Restr n} {x : Fin n → Bool}
    (hx : Compat ρ x) (hd : ¬ T.Dead ρ) (hfree : T.free ρ = []) : T.eval x = true := by
  unfold Term.eval
  rw [List.all_eq_true]
  intro p hp
  simp only [beq_iff_eq]
  cases hρ : ρ p.1 with
  | none =>
    have : p.1 ∈ T.free ρ := mem_free.2 ⟨⟨p.2, hp⟩, hρ⟩
    rw [hfree] at this; cases this
  | some c =>
    rw [hx _ _ hρ]
    by_contra hne
    apply hd
    refine ⟨p, hp, Or.inl ?_⟩
    rw [hρ]
    cases hb : p.2 <;> cases c <;> simp_all

theorem cert_of_cdtAux : ∀ (k : ℕ) (F : DNF n) (ρ : Restr n) (t : ℕ), stars ρ ≤ k →
    cdtAux k F ρ ≤ t → ∀ x, Compat ρ x → ∃ S : Finset (Fin n), S.card ≤ t ∧
      (∀ v ∈ S, ρ v = none) ∧
      ∀ y, Compat ρ y → (∀ v ∈ S, y v = x v) → F.eval y = F.eval x := by
  intro k
  induction k with
  | zero =>
    intro F ρ t hk _ x hx
    refine ⟨∅, by simp, by simp, fun y hy _ => ?_⟩
    have hall : ∀ v, ρ v ≠ none := by
      intro v hv
      have : 0 < stars ρ := by
        unfold stars
        exact Finset.card_pos.2 ⟨v, by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hv⟩⟩
      omega
    have : y = x := by
      funext v
      cases hρ : ρ v with
      | none => exact absurd hρ (hall v)
      | some b => rw [hy _ _ hρ, hx _ _ hρ]
    rw [this]
  | succ k ih =>
    intro F ρ t hk ht x hx
    cases hf : firstLive F ρ with
    | none =>
      refine ⟨∅, by simp, by simp, fun y hy _ => ?_⟩
      rw [eval_false_of_firstLive_none hy hf, eval_false_of_firstLive_none hx hf]
    | some T =>
      have hTF := firstLive_mem hf
      have hnd := firstLive_not_dead hf
      by_cases hV : T.free ρ = []
      · refine ⟨∅, by simp, by simp, fun y hy _ => ?_⟩
        have e1 : F.eval y = true := by
          unfold DNF.eval; rw [List.any_eq_true]
          exact ⟨T, hTF, eval_true_of_live_closed hy hnd hV⟩
        have e2 : F.eval x = true := by
          unfold DNF.eval; rw [List.any_eq_true]
          exact ⟨T, hTF, eval_true_of_live_closed hx hnd hV⟩
        rw [e1, e2]
      · rw [cdtAux_succ_some hf, ite_eq_right hV] at ht
        have hsup : cdtAux k F (ext ρ (T.free ρ) x) ≤
            Finset.univ.sup fun π : Fin n → Bool => cdtAux k F (ext ρ (T.free ρ) π) :=
          Finset.le_sup (f := fun π : Fin n → Bool => cdtAux k F (ext ρ (T.free ρ) π))
            (Finset.mem_univ x)
        have hst := stars_ext (ρ := ρ) x (free_nodup T ρ) (fun v hv => free_star hv)
        have hpos : 0 < (T.free ρ).length := List.length_pos_iff.2 hV
        have hcx : Compat (ext ρ (T.free ρ) x) x := by
          intro v b hvb
          by_cases hv : v ∈ T.free ρ
          · rw [ext_of_mem hv] at hvb; exact Option.some.inj hvb
          · rw [ext_of_not_mem hv] at hvb; exact hx v b hvb
        obtain ⟨S, hS, hstar, hcert⟩ := ih F (ext ρ (T.free ρ) x) (t - (T.free ρ).length)
          (by omega) (by omega) x hcx
        classical
        refine ⟨(T.free ρ).toFinset ∪ S, ?_, ?_, ?_⟩
        · calc ((T.free ρ).toFinset ∪ S).card ≤ (T.free ρ).toFinset.card + S.card :=
              Finset.card_union_le _ _
            _ ≤ (T.free ρ).length + (t - (T.free ρ).length) :=
              Nat.add_le_add (List.toFinset_card_le _) hS
            _ ≤ t := by omega
        · intro v hv
          rcases Finset.mem_union.1 hv with hv | hv
          · exact free_star (List.mem_toFinset.1 hv)
          · have := hstar v hv
            by_cases hv' : v ∈ T.free ρ
            · rw [ext_of_mem hv'] at this; cases this
            · rwa [ext_of_not_mem hv'] at this
        · intro y hy hyx
          apply hcert y
          · intro v b hvb
            by_cases hv : v ∈ T.free ρ
            · rw [ext_of_mem hv] at hvb
              rw [hyx v (Finset.mem_union_left _ (List.mem_toFinset.2 hv))]
              exact Option.some.inj hvb
            · rw [ext_of_not_mem hv] at hvb; exact hy v b hvb
          · intro v hv; exact hyx v (Finset.mem_union_right _ hv)

theorem cert_of_cdt (F : DNF n) (ρ : Restr n) (t : ℕ) (h : cdt F ρ ≤ t) :
    ∀ x, Compat ρ x → ∃ S : Finset (Fin n), S.card ≤ t ∧ (∀ v ∈ S, ρ v = none) ∧
      ∀ y, Compat ρ y → (∀ v ∈ S, y v = x v) → F.eval y = F.eval x :=
  cert_of_cdtAux n F ρ t (stars_le ρ) h

end Switching.Core

namespace Switching.Core

open Plan

section
variable {V : Type} [Fintype V]

noncomputable def termOf (x : V → Bool) (S : Finset V) : Term (Fintype.card V) :=
  S.toList.map fun v => (Fintype.equivFin V v, x v)

theorem termOf_length (x : V → Bool) (S : Finset V) : (termOf x S).length = S.card := by
  simp [termOf]

theorem termOf_eval (x : V → Bool) (S : Finset V) (z : Fin (Fintype.card V) → Bool) :
    (termOf x S).eval z = true ↔ ∀ v ∈ S, z (Fintype.equivFin V v) = x v := by
  unfold termOf Term.eval
  rw [List.all_eq_true]
  constructor
  · intro h v hv
    have := h (Fintype.equivFin V v, x v) (List.mem_map.2 ⟨v, Finset.mem_toList.2 hv, rfl⟩)
    simpa using this
  · intro h p hp
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hp
    simpa using h v (Finset.mem_toList.1 hv)

theorem exists_dnf {w : ℕ} {f : BF V} (hf : Cert1 w f) :
    ∃ F : DNF (Fintype.card V), (∀ T ∈ F, T.length ≤ w) ∧
      ∀ z : Fin (Fintype.card V) → Bool, F.eval z = f (fun v => z (Fintype.equivFin V v)) := by
  classical
  choose! S hS using hf
  refine ⟨(Finset.univ.filter fun x : V → Bool => f x = true).toList.map fun x => termOf x (S x),
    ?_, ?_⟩
  · intro T hT
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hT
    rw [Finset.mem_toList, Finset.mem_filter] at hx
    rw [termOf_length]; exact (hS x hx.2).1
  · intro z
    rw [Bool.eq_iff_iff]
    unfold DNF.eval
    rw [List.any_eq_true]
    constructor
    · rintro ⟨T, hT, hTz⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hT
      rw [Finset.mem_toList, Finset.mem_filter] at hx
      rw [termOf_eval] at hTz
      exact (hS x hx.2).2 _ hTz
    · intro h
      refine ⟨termOf (fun v => z (Fintype.equivFin V v)) (S fun v => z (Fintype.equivFin V v)),
        List.mem_map.2 ⟨_, ?_, rfl⟩, ?_⟩
      · rw [Finset.mem_toList, Finset.mem_filter]; exact ⟨Finset.mem_univ _, h⟩
      · rw [termOf_eval]; intro v _; rfl

noncomputable def tr (ρ : Plan.Restr V) : Restr (Fintype.card V) :=
  fun i => ρ ((Fintype.equivFin V).symm i)

theorem tr_injective : Function.Injective (tr (V := V)) := by
  intro ρ ρ₂ h
  funext v
  have := congrFun h (Fintype.equivFin V v)
  simpa [tr] using this

theorem stars_tr (ρ : Plan.Restr V) [inst : Fintype (Stars ρ)] :
    @Fintype.card (Stars ρ) inst = stars (tr ρ) := by
  unfold stars
  rw [← Fintype.card_subtype]
  refine Fintype.card_congr ((Fintype.equivFin V).subtypeEquiv ?_)
  intro v
  simp [tr]

theorem low_of_cdt {f : BF V} {F : DNF (Fintype.card V)}
    (hF : ∀ z : Fin (Fintype.card V) → Bool, F.eval z = f (fun v => z (Fintype.equivFin V v)))
    (ρ : Plan.Restr V) (t : ℕ) (h : cdt F (tr ρ) ≤ t) : Low t (restr ρ f) := by
  classical
  have key : ∀ y : Stars ρ → Bool, ∃ S : Finset (Stars ρ), S.card ≤ t ∧
      ∀ y' : Stars ρ → Bool, (∀ s ∈ S, y' s = y s) → restr ρ f y' = restr ρ f y := by
    intro y
    have hc : ∀ y' : Stars ρ → Bool,
        Compat (tr ρ) (fun i => fill ρ y' ((Fintype.equivFin V).symm i)) := by
      intro y' i b hib
      have hne : ¬ ρ ((Fintype.equivFin V).symm i) = none := by
        intro h0; rw [tr] at hib; rw [h0] at hib; cases hib
      simp only [fill, dite_eq_right hne]
      rw [tr] at hib; rw [hib]; rfl
    have hval : ∀ y' : Stars ρ → Bool,
        restr ρ f y' = F.eval (fun i => fill ρ y' ((Fintype.equivFin V).symm i)) := by
      intro y'
      rw [hF]; unfold restr; congr 1; funext v; simp
    obtain ⟨S, hS, hstar, hcert⟩ := cert_of_cdt F (tr ρ) t h _ (hc y)
    refine ⟨Finset.univ.filter fun s : Stars ρ => Fintype.equivFin V s.1 ∈ S, ?_, ?_⟩
    · refine le_trans (Finset.card_le_card_of_injOn (fun s : Stars ρ => Fintype.equivFin V s.1)
        ?_ ?_) hS
      · intro s hs
        rw [Finset.mem_coe, Finset.mem_filter] at hs
        exact hs.2
      · intro s _ s₂ _ hss
        exact Subtype.ext ((Fintype.equivFin V).injective hss)
    · intro y' hy'
      rw [hval, hval]
      apply hcert _ (hc y')
      intro i hi
      have hi0 : ρ ((Fintype.equivFin V).symm i) = none := hstar i hi
      simp only [fill, dite_eq_left hi0]
      apply hy'
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by simpa using hi⟩
  constructor
  · intro y hy
    obtain ⟨S, hS, hc⟩ := key y
    exact ⟨S, hS, fun y' hy' => by rw [hc y' hy', hy]⟩
  · intro y hy
    obtain ⟨S, hS, hc⟩ := key y
    exact ⟨S, hS, fun y' hy' => by rw [hc y' hy', hy]⟩

end

end Switching.Core

namespace Switching.Plan

theorem cert1_or {V : Type} {w : ℕ} {g : BF V} {I : Set (BF V)} (hI : ∀ h ∈ I, Cert1 w h)
    (hg : ∀ x, g x = true ↔ ∃ h ∈ I, h x = true) : Cert1 w g := by
  intro x hx
  obtain ⟨h, hh, hhx⟩ := (hg x).mp hx
  obtain ⟨S, hS, hc⟩ := hI h hh x hhx
  exact ⟨S, hS, fun y hy => (hg y).mpr ⟨h, hh, hc y hy⟩⟩

theorem cert0_and {V : Type} {w : ℕ} {g : BF V} {I : Set (BF V)} (hI : ∀ h ∈ I, Cert0 w h)
    (hg : ∀ x, g x = true ↔ ∀ h ∈ I, h x = true) : Cert0 w g := by
  intro x hx
  have : ¬ ∀ h ∈ I, h x = true := fun hall => by rw [(hg x).mpr hall] at hx; cases hx
  push Not at this
  obtain ⟨h, hh, hhx⟩ := this
  obtain ⟨S, hS, hc⟩ := hI h hh x (by simpa using hhx)
  refine ⟨S, hS, fun y hy => ?_⟩
  by_contra hgy
  have hgy' : g y = true := by simpa using hgy
  have := (hg y).mp hgy' h hh
  rw [hc y hy] at this; cases this

theorem level_two {V : Type} {w k : ℕ} {G : Finset (BF V)} {lev : BF V → ℕ}
    (hG : IsCirc w k G lev) {g : BF V} (hg : g ∈ G) (h2 : lev g ≤ 2) : Cert1 w g ∨ Cert0 w g := by
  obtain ⟨-, -, I, hI, hor | hand⟩ := hG g hg
  · left
    refine cert1_or (fun h hh => ?_) hor
    rcases hI h hh with ⟨hh', hlt⟩ | hl
    · have := (hG h hh').1; omega
    · exact hl.1
  · right
    refine cert0_and (fun h hh => ?_) hand
    rcases hI h hh with ⟨hh', hlt⟩ | hl
    · have := (hG h hh').1; omega
    · exact hl.2

end Switching.Plan

namespace Switching.Round

open PEqualNP.CircuitLowerBounds PEqualNP.Outside.L_clb_815.Switching.Plan

open scoped Classical

def neg {V : Type} (f : BF V) : BF V := fun x => !f x

theorem cert1_neg {V : Type} {w : ℕ} {f : BF V} (h : Cert0 w f) : Cert1 w (neg f) := by
  intro x hx
  obtain ⟨S, hS, hc⟩ := h x (by simpa [neg] using hx)
  exact ⟨S, hS, fun y hy => by simp [neg, hc y hy]⟩

theorem cert0_neg {V : Type} {w : ℕ} {f : BF V} (h : Cert1 w f) : Cert0 w (neg f) := by
  intro x hx
  obtain ⟨S, hS, hc⟩ := h x (by simpa [neg] using hx)
  exact ⟨S, hS, fun y hy => by simp [neg, hc y hy]⟩

theorem neg_neg' {V : Type} (f : BF V) : neg (neg f) = f := by
  funext x; simp [neg]

theorem low_neg {V : Type} {w : ℕ} {f : BF V} (h : Low w f) : Low w (neg f) :=
  ⟨cert1_neg h.2, cert0_neg h.1⟩

theorem low_of_neg {V : Type} {w : ℕ} {f : BF V} (h : Low w (neg f)) : Low w f := by
  have := low_neg h
  rwa [neg_neg'] at this

theorem restr_neg {V : Type} (ρ : Restr V) (f : BF V) : restr ρ (neg f) = neg (restr ρ f) := rfl

theorem cert1_mono {V : Type} {w t : ℕ} (hwt : w ≤ t) {f : BF V} (h : Cert1 w f) : Cert1 t f := by
  intro x hx
  obtain ⟨S, hS, hc⟩ := h x hx
  exact ⟨S, hS.trans hwt, hc⟩

theorem cert0_mono {V : Type} {w t : ℕ} (hwt : w ≤ t) {f : BF V} (h : Cert0 w f) : Cert0 t f := by
  intro x hx
  obtain ⟨S, hS, hc⟩ := h x hx
  exact ⟨S, hS.trans hwt, hc⟩

theorem low_mono {V : Type} {w t : ℕ} (hwt : w ≤ t) {f : BF V} (h : Low w f) : Low t f :=
  ⟨cert1_mono hwt h.1, cert0_mono hwt h.2⟩

theorem fill_agree {V : Type} (ρ : Restr V) (S : Finset V) (y y' : Stars ρ → Bool)
    (h : ∀ i ∈ S.subtype (fun v => ρ v = none), y' i = y i) :
    ∀ i ∈ S, fill ρ y' i = fill ρ y i := by
  intro i hi
  unfold fill
  by_cases hρ : ρ i = none
  · rw [dite_eq_left hρ, dite_eq_left hρ]
    exact h ⟨i, hρ⟩ (by simpa [Finset.mem_subtype] using hi)
  · rw [dite_eq_right hρ, dite_eq_right hρ]

theorem card_subtype_le' {V : Type} (ρ : Restr V) (S : Finset V) :
    (S.subtype (fun v => ρ v = none)).card ≤ S.card := by
  rw [Finset.card_subtype]
  exact Finset.card_filter_le _ _

theorem cert1_restr {V : Type} {w : ℕ} (ρ : Restr V) {f : BF V} (h : Cert1 w f) :
    Cert1 w (restr ρ f) := by
  intro y hy
  obtain ⟨S, hS, hc⟩ := h (fill ρ y) hy
  exact ⟨S.subtype (fun v => ρ v = none), (card_subtype_le' ρ S).trans hS,
    fun y' hy' => hc _ (fill_agree ρ S y y' hy')⟩

theorem cert0_restr {V : Type} {w : ℕ} (ρ : Restr V) {f : BF V} (h : Cert0 w f) :
    Cert0 w (restr ρ f) := by
  intro y hy
  obtain ⟨S, hS, hc⟩ := h (fill ρ y) hy
  exact ⟨S.subtype (fun v => ρ v = none), (card_subtype_le' ρ S).trans hS,
    fun y' hy' => hc _ (fill_agree ρ S y y' hy')⟩

theorem low_restr {V : Type} {w : ℕ} (ρ : Restr V) {f : BF V} (h : Low w f) :
    Low w (restr ρ f) :=
  ⟨cert1_restr ρ h.1, cert0_restr ρ h.2⟩

end Switching.Round

namespace Switching.Bridge

open PEqualNP.CircuitLowerBounds

abbrev BF (n : ℕ) : Type := (Fin n → Bool) → Bool

abbrev Entry (n : ℕ) : Type := ℕ × BF n

def negp {n : ℕ} (q : Entry n) : Entry n := (q.1, fun x => !q.2 x)

def dflt {n : ℕ} : Entry n := (0, fun _ => false)

def IsBase {n : ℕ} (f : BF n) : Prop :=
  (∃ b : Bool, f = fun _ => b) ∨ ∃ i : Fin n, f = (fun x => x i) ∨ f = fun x => !x i

def allOf {n : ℕ} (l : List (Entry n)) : BF n := fun x => l.all fun q => q.2 x

def anyOf {n : ℕ} (l : List (Entry n)) : BF n := fun x => l.any fun q => q.2 x

def stepGrade {n : ℕ} (W : List (Entry n)) (g : Gate) : ℕ :=
  match g.op with
  | GateOp.and => (g.inputs.map fun i => (W.getD i dflt).1).foldr max 0 + 1
  | GateOp.or => (g.inputs.map fun i => (W.getD i dflt).1).foldr max 0 + 1
  | GateOp.not => (match g.inputs with
      | [] => 0
      | i :: _ => (W.getD i dflt).1)
  | _ => 0

def stepW {n : ℕ} (W : List (Entry n)) (g : Gate) : Entry n :=
  (stepGrade W g, fun x => g.op.eval (g.inputs.map fun i => (W.getD i dflt).2 x))

def buildFrom {n : ℕ} (gs : List Gate) (W : List (Entry n)) : List (Entry n) :=
  gs.foldl (fun W g => W ++ [stepW W g]) W

theorem le_foldr_max (l : List ℕ) {a : ℕ} (h : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => cases h
  | cons b t ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

theorem foldr_max_map_le {α : Type} (l : List α) (f h : α → ℕ) (hl : ∀ a ∈ l, f a ≤ h a) :
    (l.map f).foldr max 0 ≤ (l.map h).foldr max 0 := by
  induction l with
  | nil => exact le_rfl
  | cons a t ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact max_le_max (hl a (by simp)) (ih fun b hb => hl b (by simp [hb]))

theorem length_build {n : ℕ} (gs : List Gate) :
    ∀ W : List (Entry n), (buildFrom gs W).length = W.length + gs.length := by
  induction gs with
  | nil => intro W; rfl
  | cons g t ih =>
    intro W
    show (buildFrom t (W ++ [stepW W g])).length = _
    rw [ih]; simp; omega

theorem getD_snd {n : ℕ} (W : List (Entry n)) (x : Fin n → Bool) :
    ∀ i : ℕ, (W.map fun p => p.2 x).getD i false = (W.getD i dflt).2 x := by
  induction W with
  | nil => intro i; simp [dflt]
  | cons a t ih =>
    intro i
    cases i with
    | zero => simp
    | succ j => simpa using ih j

theorem build_wires {n : ℕ} (x : Fin n → Bool) (gs : List Gate) :
    ∀ W : List (Entry n), (buildFrom gs W).map (fun p => p.2 x) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
        (W.map fun p => p.2 x) := by
  induction gs with
  | nil => intro W; rfl
  | cons g t ih =>
    intro W
    show (buildFrom t (W ++ [stepW W g])).map _ = _
    rw [ih, List.foldl_cons]
    congr 1
    simp only [List.map_append, List.map_cons, List.map_nil, stepW, getD_snd]

theorem getD_fst_le {n : ℕ} {W : List (Entry n)} {D : List ℕ}
    (h : List.Forall₂ (fun (p : Entry n) (d : ℕ) => p.1 ≤ d) W D) :
    ∀ i : ℕ, (W.getD i dflt).1 ≤ D.getD i 0 := by
  induction h with
  | nil => intro i; simp [dflt]
  | cons hab _ ih =>
    intro i
    cases i with
    | zero => simpa using hab
    | succ j => simpa using ih j

theorem forall₂_snoc {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ R l l') {a : α} {b : β} (hab : R a b) :
    List.Forall₂ R (l ++ [a]) (l' ++ [b]) := by
  induction h with
  | nil => exact List.Forall₂.cons hab List.Forall₂.nil
  | cons h1 _ ih => exact List.Forall₂.cons h1 ih

theorem stepGrade_le {n : ℕ} {W : List (Entry n)} {D : List ℕ}
    (h : List.Forall₂ (fun (p : Entry n) (d : ℕ) => p.1 ≤ d) W D) (g : Gate) :
    stepGrade W g ≤ (g.inputs.map fun i => D.getD i 0).foldr max 0 + 1 := by
  have hm := foldr_max_map_le g.inputs (fun i => (W.getD i dflt).1) (fun i => D.getD i 0)
    fun i _ => getD_fst_le h i
  unfold stepGrade
  split
  · exact Nat.succ_le_succ hm
  · exact Nat.succ_le_succ hm
  · split
    · exact Nat.zero_le _
    · rename_i i t hin
      have h1 : (W.getD i dflt).1 ≤ D.getD i 0 := getD_fst_le h i
      have h2 : D.getD i 0 ≤ (g.inputs.map fun i => D.getD i 0).foldr max 0 :=
        le_foldr_max _ (List.mem_map.2 ⟨i, by simp [hin], rfl⟩)
      omega
  · exact Nat.zero_le _

theorem build_depths {n : ℕ} (gs : List Gate) :
    ∀ (W : List (Entry n)) (D : List ℕ),
      List.Forall₂ (fun (p : Entry n) (d : ℕ) => p.1 ≤ d) W D →
      List.Forall₂ (fun (p : Entry n) (d : ℕ) => p.1 ≤ d) (buildFrom gs W)
        (gs.foldl (fun d g => d ++ [(g.inputs.map fun i => d.getD i 0).foldr max 0 + 1]) D) := by
  induction gs with
  | nil => intro W D h; exact h
  | cons g t ih =>
    intro W D h
    exact ih _ _ (forall₂_snoc h (stepGrade_le h g))

end Switching.Bridge

namespace Balanced816

open PEqualNP.Outside.L_clb_815.Switching.Core
open scoped BigOperators

variable {n : ℕ}

def starSet (ρ : Restr n) : Finset (Fin n) := Finset.univ.filter fun v => ρ v = none

def oneSet (ρ : Restr n) : Finset (Fin n) := Finset.univ.filter fun v => ρ v = some true

def slice (n l a : ℕ) : Finset (Restr n) :=
  Finset.univ.filter fun ρ => stars ρ = l ∧ (oneSet ρ).card = a

theorem mem_starSet (ρ : Restr n) (v : Fin n) : v ∈ starSet ρ ↔ ρ v = none := by simp [starSet]

theorem mem_oneSet (ρ : Restr n) (v : Fin n) : v ∈ oneSet ρ ↔ ρ v = some true := by simp [oneSet]

theorem mem_slice {ρ : Restr n} {l a : ℕ} :
    ρ ∈ slice n l a ↔ stars ρ = l ∧ (oneSet ρ).card = a := by simp [slice]

theorem oneSet_subset_compl (ρ : Restr n) : oneSet ρ ⊆ (starSet ρ)ᶜ := by
  intro v hv
  rw [mem_oneSet] at hv
  simp [mem_starSet, hv]

theorem restrict_ext {ρ σ : Restr n} (hs : starSet ρ = starSet σ) (ht : oneSet ρ = oneSet σ) : ρ = σ := by
  funext v
  have h₁ : ρ v = none ↔ σ v = none := by rw [← mem_starSet, ← mem_starSet, hs]
  have h₂ : ρ v = some true ↔ σ v = some true := by rw [← mem_oneSet, ← mem_oneSet, ht]
  cases hv : ρ v with
  | none => exact (h₁.mp hv).symm
  | some b =>
      cases b with
      | false =>
          cases hσ : σ v with
          | none => simp_all
          | some a => cases a <;> simp_all
      | true => exact (h₂.mp hv).symm

def makeRestr (S A : Finset (Fin n)) : Restr n := fun v =>
  if v ∈ S then none else some (decide (v ∈ A))

theorem starSet_make (S A : Finset (Fin n)) : starSet (makeRestr S A) = S := by
  ext v
  rw [mem_starSet]
  by_cases hv : v ∈ S <;> simp [makeRestr, hv]

theorem oneSet_make {S A : Finset (Fin n)} (hA : A ⊆ Sᶜ) : oneSet (makeRestr S A) = A := by
  ext v
  rw [mem_oneSet]
  by_cases hv : v ∈ S
  · have hna : v ∉ A := fun h => (Finset.mem_compl.mp (hA h)) hv
    simp [makeRestr, hv, hna]
  · simp [makeRestr, hv]

theorem card_slice (n l a : ℕ) : (slice n l a).card = n.choose l * (n - l).choose a := by
  classical
  let sets := (Finset.univ : Finset (Fin n)).powersetCard l
  have hmaps : ∀ ρ ∈ slice n l a, starSet ρ ∈ sets := by
    intro ρ hρ
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (mem_slice.mp hρ).1⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have sameSize (S : Finset (Fin n)) (hS : S ∈ sets) :
      ((slice n l a).filter fun ρ => starSet ρ = S).card = (n - l).choose a := by
    have lS : S.card = l := (Finset.mem_powersetCard.mp hS).2
    have count : ((slice n l a).filter fun ρ => starSet ρ = S).card = (Sᶜ.powersetCard a).card := by
      refine Finset.card_bij (fun ρ _ => oneSet ρ) ?_ ?_ ?_
      · intro ρ hρ
        obtain ⟨h, rfl⟩ := Finset.mem_filter.mp hρ
        exact Finset.mem_powersetCard.mpr ⟨oneSet_subset_compl ρ, (mem_slice.mp h).2⟩
      · intro ρ hρ σ hσ eq
        exact restrict_ext ((Finset.mem_filter.mp hρ).2.trans (Finset.mem_filter.mp hσ).2.symm) eq
      · intro A hA
        obtain ⟨sub, aA⟩ := Finset.mem_powersetCard.mp hA
        refine ⟨makeRestr S A, Finset.mem_filter.mpr ⟨mem_slice.mpr ?_, starSet_make S A⟩, oneSet_make sub⟩
        exact ⟨(congrArg Finset.card (starSet_make S A)).trans lS,
          (congrArg Finset.card (oneSet_make sub)).trans aA⟩
    rw [count, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin, lS]
  rw [Finset.sum_congr rfl sameSize, Finset.sum_const, smul_eq_mul]
  simp [sets, Finset.card_powersetCard]

theorem slice_factorials (l a b : ℕ) :
    (slice (l + a + b) l a).card * (l.factorial * a.factorial * b.factorial) = (l + a + b).factorial := by
  rw [card_slice, show l + a + b - l = a + b by omega]
  calc ((l + a + b).choose l * (a + b).choose a) * (l.factorial * a.factorial * b.factorial)
      = ((l + a + b).choose l * l.factorial) * ((a + b).choose a * a.factorial * b.factorial) := by ring
    _ = _ := by
      have hAB := Nat.choose_mul_factorial_mul_factorial (n := a + b) (k := a) (by omega)
      rw [show a + b - a = b by omega] at hAB
      rw [hAB]
      have h := Nat.choose_mul_factorial_mul_factorial (n := l + a + b) (k := l) (by omega)
      simpa only [show l + a + b - l = a + b by omega] using h

theorem factorial_shrink (l t : ℕ) (h : t ≤ l) :
    l.factorial ≤ (l - t).factorial * l ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
      have ht : t ≤ l := by omega
      have eq : l - t = l - (t + 1) + 1 := by omega
      have facEq : (l - t).factorial = (l - t) * (l - (t + 1)).factorial := by
        nth_rewrite 1 [eq]
        rw [Nat.factorial_succ, ← eq]
      refine (ih ht).trans ?_
      calc (l - t).factorial * l ^ t =
          ((l - (t + 1)).factorial * l ^ t) * (l - t) := by
            rw [facEq]
            ring
        _ ≤ ((l - (t + 1)).factorial * l ^ t) * l := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        _ = (l - (t + 1)).factorial * l ^ (t + 1) := by rw [pow_succ, mul_assoc]

theorem slice_ratio (l a b t r : ℕ) (hl : t ≤ l) (hr : r ≤ t) :
    (slice (l + a + b) (l - t) (a + r)).card * (min a b) ^ t ≤ (slice (l + a + b) l a).card * l ^ t := by
  let A := l.factorial * a.factorial * b.factorial
  let B := (l - t).factorial * (a + r).factorial * (b + (t - r)).factorial
  have firstEq : (slice (l + a + b) l a).card * A = (l + a + b).factorial := slice_factorials l a b
  have secondEq : (slice (l + a + b) (l - t) (a + r)).card * B = (l + a + b).factorial := by
    have general (v : ℕ) (eq : v = l - t + (a + r) + (b + (t - r))) :
        (slice v (l - t) (a + r)).card * B = v.factorial := by
      subst v
      exact slice_factorials (l - t) (a + r) (b + (t - r))
    exact general _ (by omega)
  have ha : a.factorial * (min a b)^r ≤ (a+r).factorial := by
    apply le_trans _ Nat.factorial_mul_pow_le_factorial
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have hb : b.factorial * (min a b)^(t-r) ≤ (b+(t-r)).factorial := by
    apply le_trans _ Nat.factorial_mul_pow_le_factorial
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have muls : A * (min a b)^t ≤ B * l^t := by
    rw [show (min a b)^t = (min a b)^r * (min a b)^(t-r) by rw [← pow_add]; congr 1; omega]
    calc A * ((min a b)^r * (min a b)^(t-r))
        = l.factorial * ((a.factorial * (min a b)^r) * (b.factorial * (min a b)^(t-r))) := by
          dsimp [A]; ring
      _ ≤ ((l-t).factorial * l^t) * ((a+r).factorial * (b+(t-r)).factorial) :=
        Nat.mul_le_mul (factorial_shrink l t hl) (Nat.mul_le_mul ha hb)
      _ = B * l^t := by dsimp [B]; ring
  apply Nat.le_of_mul_le_mul_right _ (show 0 < A by unfold A; positivity)
  calc ((slice (l + a + b) (l-t) (a+r)).card * (min a b)^t) * A
      = (slice (l + a + b) (l-t) (a+r)).card * (A * (min a b)^t) := by ring
    _ ≤ (slice (l + a + b) (l-t) (a+r)).card * (B * l^t) := Nat.mul_le_mul_left _ muls
    _ = ((slice (l + a + b) l a).card * l^t) * A := by
      rw [← mul_assoc, secondEq, ← firstEq]
      ring

theorem ones_extend {ρ σ : Restr n}
    (hext : ∀ i b, ρ i = some b → σ i = some b) :
    (oneSet ρ).card ≤ (oneSet σ).card ∧ (oneSet σ).card ≤ (oneSet ρ).card + (stars ρ - stars σ) := by
  have hOne : oneSet ρ ⊆ oneSet σ := fun i hi =>
    (mem_oneSet σ i).mpr (hext i true ((mem_oneSet ρ i).mp hi))
  have hStar : starSet σ ⊆ starSet ρ := by
    intro i hi
    rw [mem_starSet] at hi ⊢
    cases hr : ρ i with
    | none => rfl
    | some b =>
        have contradiction := hext i b hr
        simp [hi] at contradiction
  have hDiff : oneSet σ \ oneSet ρ ⊆ starSet ρ \ starSet σ := by
    intro i hi
    rw [Finset.mem_sdiff, mem_oneSet, mem_oneSet] at hi
    rw [Finset.mem_sdiff, mem_starSet, mem_starSet, hi.1]
    refine ⟨?_, by simp⟩
    cases hr : ρ i with
    | none => rfl
    | some b =>
        have hs := hext i b hr
        cases b <;> simp_all
  have small := Finset.card_le_card hDiff
  rw [Finset.card_sdiff_of_subset hOne, Finset.card_sdiff_of_subset hStar] at small
  exact ⟨Finset.card_le_card hOne, by
    change (oneSet σ).card - (oneSet ρ).card ≤ stars ρ - stars σ at small
    omega⟩

theorem balanced_bad_ratio (l a b t w : ℕ) (ht : 1 ≤ t)
    (F : DNF (l + a + b)) (hw : ∀ term ∈ F, term.length ≤ w) :
    ((slice (l+a+b) l a).filter fun ρ => t ≤ cdt F ρ).card * (min a b)^t ≤
      (t+1) * (slice (l+a+b) l a).card * (4*w*l)^t := by
  let badSet := (slice (l+a+b) l a).filter fun ρ => t ≤ cdt F ρ
  by_cases empty : badSet = ∅
  · change badSet.card * _ ≤ _
    simp [empty]
  have tl : t ≤ l := by
    obtain ⟨ρ, hρ⟩ := Finset.nonempty_of_ne_empty empty
    obtain ⟨hs, hb⟩ := Finset.mem_filter.mp hρ
    exact le_of_mem_bad (Finset.mem_filter.mpr ⟨mem_R.mpr (mem_slice.mp hs).1, hb⟩)
  let carriers := (Finset.range (t+1)).biUnion fun r => slice (l+a+b) (l-t) (a+r)
  have main : badSet.card ≤ carriers.card * (4*w)^t := by
    have upper : badSet.card ≤ (carriers ×ˢ codes w t).card := by
      refine Finset.card_le_card_of_injOn (fun ρ => enc (l+a+b) t F ρ) ?_ ?_
      · intro ρ hρ
        rw [Finset.mem_coe, Finset.mem_filter] at hρ
        rw [Finset.mem_coe, Finset.mem_product]
        obtain ⟨hStar, hOne⟩ := mem_slice.mp hρ.1
        have newStar := enc_stars (l+a+b) t F ρ hρ.2
        rw [hStar] at newStar
        have newStarEq : stars (enc (l+a+b) t F ρ).1 = l - t := by omega
        have move := ones_extend (enc_extends (l+a+b) t F ρ)
        rw [hOne, hStar, newStarEq] at move
        let r := (oneSet (enc (l+a+b) t F ρ).1).card - a
        have hr : r ≤ t := by dsimp [r]; omega
        have hone : (oneSet (enc (l+a+b) t F ρ).1).card = a + r := by dsimp [r]; omega
        exact ⟨Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr (by omega), mem_slice.mpr ⟨newStarEq, hone⟩⟩,
          mem_codes (enc_code_length _ _ _ _ hρ.2) (enc_code_lt _ _ _ _ hw)⟩
      · intro ρ hρ σ hσ he
        rw [Finset.mem_coe, Finset.mem_filter] at hρ hσ
        exact enc_inj (l+a+b) t F ρ σ ht hρ.2 hσ.2 he
    rw [Finset.card_product] at upper
    exact upper.trans (Nat.mul_le_mul_left _ (card_codes w t))
  have count : carriers.card * (min a b)^t ≤ (t+1) * (slice (l+a+b) l a).card * l^t := by
    calc carriers.card * (min a b)^t
        ≤ (∑ r ∈ Finset.range (t+1), (slice (l+a+b) (l-t) (a+r)).card) * (min a b)^t :=
          Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ r ∈ Finset.range (t+1), (slice (l+a+b) (l-t) (a+r)).card * (min a b)^t := by
          rw [Finset.sum_mul]
      _ ≤ ∑ _ ∈ Finset.range (t+1), (slice (l+a+b) l a).card * l^t := by
          refine Finset.sum_le_sum fun r hr => slice_ratio l a b t r tl ?_
          have := Finset.mem_range.mp hr
          omega
      _ = _ := by simp [Nat.mul_assoc]
  calc badSet.card * (min a b)^t ≤ (carriers.card * (4*w)^t) * (min a b)^t := Nat.mul_le_mul_right _ main
    _ = (carriers.card * (min a b)^t) * (4*w)^t := by ring
    _ ≤ ((t+1) * (slice (l+a+b) l a).card * l^t) * (4*w)^t := Nat.mul_le_mul_right _ count
    _ = _ := by rw [mul_pow]; ring

theorem bad_small {n l a b t w : ℕ} (nEq : n = l+a+b) (ht : 1 ≤ t)
    (wpos : 0 < w) (lpos : 0 < l) (enough : 16*w*l ≤ min a b)
    (F : DNF n) (hw : ∀ term ∈ F, term.length ≤ w) :
    ((slice n l a).filter fun ρ => t ≤ cdt F ρ).card * 2 ^ t ≤ (slice n l a).card := by
  subst n
  let s := (slice (l+a+b) l a).card
  let r := ((slice (l+a+b) l a).filter fun ρ => t ≤ cdt F ρ).card
  let u := 4*w*l
  have uPos : 0 < u := by dsimp [u]; positivity
  have ratio : r * (min a b)^t ≤ (t+1) * s * u^t := balanced_bad_ratio l a b t w ht F hw
  have n4 : u * 4 ≤ min a b := by dsimp [u]; nlinarith only [enough]
  have bound : r * 4^t ≤ (t+1) * s := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos uPos t)
    calc (r * 4^t) * u^t = r * (u * 4)^t := by rw [mul_pow u 4 t]; ring
      _ ≤ r * (min a b)^t := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left n4 t)
      _ ≤ (t+1) * s * u^t := ratio
  have ht' : t+1 ≤ 2^t := Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := t))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (2 : ℕ)^t by positivity)
  calc 2^t * (r * 2^t) = r * 4^t := by rw [show (4 : ℕ) = 2*2 by decide, mul_pow]; ring
    _ ≤ (t+1) * s := bound
    _ ≤ 2^t * s := Nat.mul_le_mul_right _ ht'

open PEqualNP.Outside.L_clb_815.Switching
open PEqualNP.Outside.L_clb_815.Switching.Plan
open PEqualNP.Outside.L_clb_815.Switching.Round

noncomputable def undoTr {V : Type} [Fintype V] (r : Restr (Fintype.card V)) : Plan.Restr V :=
  fun v => r (Fintype.equivFin V v)

theorem tr_undoTr {V : Type} [Fintype V] (r : Restr (Fintype.card V)) : tr (undoTr r) = r := by
  funext i
  simp [tr, undoTr]

theorem goodRestriction (V : Type) [Fintype V] [DecidableEq V] {l a b w W k : ℕ}
    (count : Fintype.card V = l+a+b) (lpos : 0 < l) (wpos : 0 < w)
    (more : 16*w*l ≤ min a b) (G : Finset (BF V)) (lev : BF V → ℕ)
    (hG : IsCirc w k G lev) (few : G.card < 2 ^ (W+1)) :
    ∃ ρ : Plan.Restr V, Fintype.card (Stars ρ) = l ∧ (oneSet (tr ρ)).card = a ∧
      ∀ g ∈ G, lev g ≤ 2 → Low W (restr ρ g) := by
  classical
  let R := slice (Fintype.card V) l a
  let G₂ := G.filter fun g => lev g ≤ 2
  let B (g : BF V) := R.filter fun r => ¬ Low W (restr (undoTr r) g)
  have goodCount (g : BF V) (hg : g ∈ G₂) : (B g).card * 2 ^ (W+1) ≤ R.card := by
    obtain ⟨hgG, hg₂⟩ := Finset.mem_filter.mp hg
    obtain ⟨f, cert, equivalent⟩ : ∃ f : BF V, Cert1 w f ∧
        ∀ ρ : Plan.Restr V, Low W (restr ρ f) ↔ Low W (restr ρ g) := by
      rcases level_two hG hgG hg₂ with h1 | h0
      · exact ⟨g, h1, fun _ => Iff.rfl⟩
      · exact ⟨neg g, cert1_neg h0, fun ρ => by rw [restr_neg]; exact ⟨low_of_neg, low_neg⟩⟩
    obtain ⟨F, hw, hF⟩ := exists_dnf cert
    have subs : B g ⊆ R.filter (fun r => W+1 ≤ cdt F r) := by
      intro r hr
      obtain ⟨rs, bad⟩ := Finset.mem_filter.mp hr
      refine Finset.mem_filter.mpr ⟨rs, ?_⟩
      by_contra! h
      have hl : cdt F (tr (undoTr r)) ≤ W := by rw [tr_undoTr]; omega
      exact bad ((equivalent (undoTr r)).mp (low_of_cdt hF (undoTr r) W hl))
    exact (Nat.mul_le_mul_right _ (Finset.card_le_card subs)).trans
      (bad_small count (by omega) wpos lpos more F hw)
  have rcpos : 0 < R.card := by
    change 0 < (slice (Fintype.card V) l a).card
    rw [card_slice, count]
    exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
  have omitCount : (G₂.biUnion B).card < R.card := by
    have h : (G₂.biUnion B).card * 2^(W+1) ≤ G₂.card * R.card := calc
      _ ≤ (∑ g ∈ G₂, (B g).card) * 2^(W+1) := Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ g ∈ G₂, (B g).card * 2^(W+1) := Finset.sum_mul ..
      _ ≤ ∑ _ ∈ G₂, R.card := Finset.sum_le_sum goodCount
      _ = _ := by simp
    have few' : G₂.card < 2^(W+1) := (Finset.card_filter_le _ _).trans_lt few
    have strict := h.trans_lt (Nat.mul_lt_mul_of_pos_right few' rcpos)
    exact Nat.lt_of_mul_lt_mul_right (by simpa only [mul_comm R.card] using strict)
  obtain ⟨r, hr, good⟩ := Finset.exists_mem_notMem_of_card_lt_card omitCount
  refine ⟨undoTr r, ?_, ?_, ?_⟩
  · rw [stars_tr, tr_undoTr]
    exact (mem_slice.mp hr).1
  · rw [tr_undoTr]
    exact (mem_slice.mp hr).2
  · intro g hg g₂
    by_contra bad
    exact good (Finset.mem_biUnion.mpr ⟨g, Finset.mem_filter.mpr ⟨hg, g₂⟩,
      Finset.mem_filter.mpr ⟨hr, bad⟩⟩)

end Balanced816

namespace Threshold816

open PEqualNP.Outside.L_clb_815.Switching
open PEqualNP.Outside.L_clb_815.Switching.Plan
open PEqualNP.Outside.L_clb_815.Switching.Round
open Balanced816

theorem collapse {V : Type} [Fintype V] [DecidableEq V] {w t k : ℕ}
    (G : Finset (BF V)) (lev : BF V → ℕ) (ρ : Plan.Restr V)
    (hwt : w ≤ t) (hG : IsCirc w k G lev)
    (hgood : ∀ g ∈ G, lev g ≤ 2 → Low t (restr ρ g)) :
    ∃ (G' : Finset (BF (Stars ρ))) (lev' : BF (Stars ρ) → ℕ),
      G'.card ≤ G.card ∧ IsCirc t (k - 1) G' lev' ∧
      ∀ f : BF V, (f ∈ G ∨ Low w f) → (restr ρ f ∈ G' ∨ Low t (restr ρ f)) := by
  classical

  let G3 : Finset (BF V) := G.filter fun g => 3 ≤ lev g
  let G' : Finset (BF (Stars ρ)) := G3.image (restr ρ)

  let P : BF (Stars ρ) → ℕ → Prop := fun h n => ∃ g ∈ G, 3 ≤ lev g ∧ restr ρ g = h ∧ lev g = n
  let lev' : BF (Stars ρ) → ℕ := fun h =>
    if hh : ∃ n, P h n then Nat.find hh - 1 else 0
  have hmemG' : ∀ g ∈ G, 3 ≤ lev g → restr ρ g ∈ G' := fun g hg h3 =>
    Finset.mem_image.mpr ⟨g, Finset.mem_filter.mpr ⟨hg, h3⟩, rfl⟩
  have hlev'le : ∀ g ∈ G, 3 ≤ lev g → lev' (restr ρ g) ≤ lev g - 1 := by
    intro g hg h3
    have hh : ∃ n, P (restr ρ g) n := ⟨lev g, g, hg, h3, rfl, rfl⟩
    have hmin : Nat.find hh ≤ lev g := Nat.find_min' hh ⟨g, hg, h3, rfl, rfl⟩
    show (if hh : ∃ n, P (restr ρ g) n then Nat.find hh - 1 else 0) ≤ lev g - 1
    rw [dite_eq_left hh]; omega
  have hlast : ∀ f : BF V, (f ∈ G ∨ Low w f) → (restr ρ f ∈ G' ∨ Low t (restr ρ f)) := by
    intro f hf
    rcases hf with hf | hf
    · by_cases h3 : 3 ≤ lev f
      · exact Or.inl (hmemG' f hf h3)
      · exact Or.inr (hgood f hf (by omega))
    · exact Or.inr (low_restr ρ (low_mono hwt hf))
  refine ⟨G', lev', ?_, ?_, hlast⟩
  · exact (Finset.card_image_le).trans (Finset.card_filter_le _ _)
  · intro h hh'
    obtain ⟨g0, hg0, rfl⟩ := Finset.mem_image.mp hh'
    have hg0G : g0 ∈ G := (Finset.mem_filter.mp hg0).1
    have hg03 : 3 ≤ lev g0 := (Finset.mem_filter.mp hg0).2
    have hh : ∃ n, P (restr ρ g0) n := ⟨lev g0, g0, hg0G, hg03, rfl, rfl⟩
    obtain ⟨g, hgG, hg3, hgeq, hglev⟩ := Nat.find_spec hh
    have hlev'eq : lev' (restr ρ g0) = lev g - 1 := by
      show (if hh : ∃ n, P (restr ρ g0) n then Nat.find hh - 1 else 0) = lev g - 1
      rw [dite_eq_left hh, hglev]
    obtain ⟨-, hgk, I, hI, hform⟩ := hG g hgG
    refine ⟨by rw [hlev'eq]; omega, by rw [hlev'eq]; omega, (restr ρ) '' I, ?_, ?_⟩
    · rintro h' ⟨i, hi, rfl⟩
      rcases hI i hi with ⟨hiG, hilt⟩ | hlow
      · by_cases h3 : 3 ≤ lev i
        · left
          refine ⟨hmemG' i hiG h3, ?_⟩
          have := hlev'le i hiG h3
          rw [hlev'eq]; omega
        · exact Or.inr (hgood i hiG (by omega))
      · exact Or.inr (low_restr ρ (low_mono hwt hlow))
    · rw [← hgeq]
      rcases hform with hor | hand
      · left
        intro y
        show g (fill ρ y) = true ↔ _
        rw [hor]
        constructor
        · rintro ⟨i, hi, hix⟩
          exact ⟨restr ρ i, ⟨i, hi, rfl⟩, hix⟩
        · rintro ⟨h', ⟨i, hi, rfl⟩, hix⟩
          exact ⟨i, hi, hix⟩
      · right
        intro y
        show g (fill ρ y) = true ↔ _
        rw [hand]
        constructor
        · rintro hall h' ⟨i, hi, rfl⟩
          exact hall i hi
        · intro hall i hi
          exact hall (restr ρ i) ⟨i, hi, rfl⟩

private def trueSet {V : Type} [Fintype V] (x : V → Bool) : Finset V :=
  Finset.univ.filter fun v => x v = true

def weight {V : Type} [Fintype V] (x : V → Bool) : ℕ := (trueSet x).card

private theorem weight_indicator {V : Type} [Fintype V] [DecidableEq V] (s : Finset V) :
    weight (fun v => decide (v ∈ s)) = s.card := by
  have eq : trueSet (fun v => decide (v ∈ s)) = s := by ext v; simp [trueSet]
  rw [weight, eq]

theorem weight_fill {V : Type} [Fintype V] [DecidableEq V] (ρ : Plan.Restr V)
    (y : Stars ρ → Bool) : weight (fill ρ y) = (oneSet (Core.tr ρ)).card + weight y := by
  classical
  let fixed := Finset.univ.filter fun v : V => ρ v = some true
  let free := (trueSet y).map (Function.Embedding.subtype _)
  have cardFixed : fixed.card = (oneSet (Core.tr ρ)).card := by
    let e := Fintype.equivFin V
    have eq : fixed.map e.toEmbedding = oneSet (Core.tr ρ) := by
      ext i
      rw [Finset.mem_map, mem_oneSet]
      constructor
      · rintro ⟨v, hv, rfl⟩
        simpa [fixed, Core.tr, e] using hv
      · intro h
        exact ⟨e.symm i, by simpa [fixed, Core.tr, e] using h, e.apply_symm_apply i⟩
    rw [← eq, Finset.card_map]
  have disjoint : Disjoint fixed free := by
    refine Finset.disjoint_left.mpr fun v hf hv => ?_
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hv
    have h : ρ j.val = some true := by simpa [fixed] using hf
    rw [j.property] at h
    contradiction
  have eq : trueSet (fill ρ y) = fixed ∪ free := by
    ext v
    simp only [trueSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    cases hv : ρ v with
    | none =>
        simp only [fill, dite_eq_left hv]
        constructor
        · intro h
          right
          exact Finset.mem_map.mpr ⟨⟨v, hv⟩, by simp [trueSet, h], rfl⟩
        · rintro (ff | ff)
          · simp [fixed, hv] at ff
          · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp ff
            simpa [trueSet] using hj
    | some b =>
        have notFree : v ∉ free := by
          intro h
          obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp h
          change ρ j.val = some b at hv
          rw [j.property] at hv
          contradiction
        simp [fill, hv, fixed, notFree]
  rw [weight, eq, Finset.card_union_of_disjoint disjoint, cardFixed]
  simp [free, weight]

theorem no_small_certs {V : Type} [Fintype V] [DecidableEq V] (t W : ℕ) (f : BF V)
    (ht : W < t) (room : t + W ≤ Fintype.card V)
    (threshold : ∀ x, f x = true ↔ t ≤ weight x) : ¬ (Cert1 W f ∨ Cert0 W f) := by
  rintro (one | zero)
  · have positive : f (fun _ => true) = true := (threshold _).mpr (by simp [weight, trueSet]; omega)
    obtain ⟨S, hS, tested⟩ := one _ positive
    have accepted := tested (fun v => decide (v ∈ S)) (by intro v hv; simp [hv])
    have counter := (threshold _).mp accepted
    rw [weight_indicator] at counter
    omega
  · have negative : f (fun _ => false) = false := by
      apply Bool.eq_false_iff.mpr
      intro pos
      have counter := (threshold _).mp pos
      simp [weight, trueSet] at counter
      omega
    obtain ⟨S, hS, tested⟩ := zero _ negative
    have rejected := tested (fun v => decide (v ∈ Sᶜ)) (by intro v hv; simp [hv])
    have accepted : f (fun v => decide (v ∈ Sᶜ)) = true := (threshold _).mpr (by
      rw [weight_indicator, Finset.card_compl]
      omega)
    rw [accepted] at rejected
    contradiction

def remaining (W j : ℕ) : ℕ := (W+1) * (32*W+1)^j

theorem no_balanced_family (W : ℕ) (wpos : 0 < W) : ∀ (j : ℕ) (V : Type)
    [Fintype V] [DecidableEq V] (G : Finset (BF V)) (lev : BF V → ℕ) (f : BF V),
    Fintype.card V = 2 * remaining W j → IsCirc W (j+2) G lev → G.card < 2^(W+1) →
    (f ∈ G ∨ Low W f) → (∀ x, f x = true ↔ remaining W j ≤ weight x) → False := by
  classical
  intro j
  induction j with
  | zero =>
      intro V inst _ G lev f count circ few has func
      have cert : Cert1 W f ∨ Cert0 W f := by
        rcases has with mem | low
        · exact level_two circ mem (circ f mem).2.1
        · exact Or.inl low.1
      have pos : W < remaining W 0 := by simp [remaining]
      have room : remaining W 0 + W ≤ Fintype.card V := by simp [count, remaining]; omega
      exact no_small_certs _ _ _ pos room func cert
  | succ j ih =>
      intro V inst _ G lev f count circ few has func
      let r := remaining W j
      let a := 32*W*r
      have later : remaining W (j+1) = r + a := by dsimp [remaining, r, a]; rw [pow_succ]; ring
      have count' : Fintype.card V = 2*r + a + a := by rw [count, later]; ring
      have pos : 0 < 2*r := by dsimp [r, remaining]; positivity
      have enough : 16*W*(2*r) ≤ min a a := by rw [min_self]; dsimp [a]; ring_nf; exact le_rfl
      obtain ⟨ρ, stars, fixed, good⟩ := goodRestriction V count' pos wpos enough G lev circ few
      obtain ⟨newG, newLev, cardG, newCirc, contains⟩ := collapse G lev ρ (le_refl W) circ good
      have c : IsCirc W (j+2) newG newLev := by simpa using newCirc
      refine ih (Stars ρ) newG newLev (restr ρ f) stars c (cardG.trans_lt few) (contains f has) ?_
      intro y
      change f (fill ρ y) = true ↔ _
      rw [func, later, weight_fill, fixed]
      omega

theorem threshold_family_floor {m d t s : ℕ} (depth : 2 ≤ d)
    (G : Finset (BF (Fin m))) (lev : BF (Fin m) → ℕ) (f : BF (Fin m))
    (size : G.card ≤ s) (circ : IsCirc 1 (d+1) G lev) (contains : f ∈ G ∨ Low 1 f)
    (function : ∀ x, f x = true ↔ t ≤ weight x) :
    min t (m-t) < 33 * (max 1 (Nat.log 2 s) + 1) * (32 * max 1 (Nat.log 2 s) + 1) ^ (d-2) := by
  classical
  let W := max 1 (Nat.log 2 s)
  let r := remaining W (d-2)
  have wpos : 0 < W := (le_max_left 1 _)
  rw [Nat.mul_assoc]
  change min t (m-t) < 33*r
  by_contra! large
  have tl : 33*r ≤ t := large.trans (min_le_left _ _)
  have tr : 33*r ≤ m-t := large.trans (min_le_right _ _)
  have rp : 0 < r := by dsimp [r, remaining]; positivity
  have tn : t ≤ m := by omega
  have count : Fintype.card (Fin m) = 2*r + (t-r) + (m-t-r) := by simp only [Fintype.card_fin]; omega
  have enough : 16*1*(2*r) ≤ min (t-r) (m-t-r) := by omega
  have few : G.card < 2^(W+1) := size.trans_lt
    ((Nat.lt_pow_succ_log_self (by decide) s).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right (le_max_right _ _) 1)))
  obtain ⟨ρ, stars, fixed, good⟩ := goodRestriction (Fin m) count (by omega) (by decide) enough G lev circ few
  obtain ⟨newG, newLev, card, newCirc, incl⟩ := collapse G lev ρ wpos circ good
  have c : IsCirc W (d-2+2) newG newLev := by
    simpa only [Nat.sub_add_cancel depth, Nat.add_sub_cancel] using newCirc
  refine no_balanced_family W wpos (d-2) (Stars ρ) newG newLev (restr ρ f)
    stars c (card.trans_lt few) (incl f contains) ?_
  intro x
  change f (fill ρ x) = true ↔ _
  rw [function, weight_fill, fixed]
  omega

end Threshold816

open PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.L_clb_815.Switching
open PEqualNP.Outside.L_clb_815.Switching.Plan
open Bridge (Entry dflt allOf anyOf stepW buildFrom)

private def isAndOr (g : Gate) : Prop := g.op = GateOp.and ∨ g.op = GateOp.or

private def WiresOK {m : ℕ} (xs : List (Entry m)) : Prop :=
  ∀ p ∈ xs, (p.1 = 0 ∧ Low 1 p.2) ∨
    (0 < p.1 ∧ ∃ ys : List (Entry m),
      (∀ q ∈ ys, (q ∈ xs ∨ q = dflt) ∧ q.1 < p.1) ∧ (p.2 = allOf ys ∨ p.2 = anyOf ys))

private theorem low_constant {m : ℕ} (b : Bool) : Low 1 (fun _ : Fin m → Bool => b) :=
  ⟨fun _ h => ⟨∅, by simp, fun _ _ => h⟩, fun _ h => ⟨∅, by simp, fun _ _ => h⟩⟩

private theorem low_literal {m : ℕ} (i : Fin m) : Low 1 (fun x : Fin m → Bool => x i) :=
  ⟨fun x hx => ⟨{i}, by simp, fun y eq => (eq i (by simp)).trans hx⟩,
    fun x hx => ⟨{i}, by simp, fun y eq => (eq i (by simp)).trans hx⟩⟩

private theorem getD_mem_or {m : ℕ} (xs : List (Entry m)) (i : ℕ) :
    xs.getD i dflt ∈ xs ∨ xs.getD i dflt = dflt := by
  by_cases h : i < xs.length
  · exact Or.inl ((List.getD_eq_getElem _ _ h).symm ▸ List.getElem_mem h)
  · exact Or.inr (List.getD_eq_default _ _ (Nat.le_of_not_gt h))

private theorem stepOK {m : ℕ} (xs : List (Entry m)) (g : Gate) (hOK : WiresOK xs) (op : isAndOr g) :
    WiresOK (xs ++ [stepW xs g]) := by
  intro p hp
  rw [List.mem_append, List.mem_singleton] at hp
  rcases hp with input | rfl
  · rcases hOK p input with base | ⟨pos, ys, mem, eval⟩
    · exact Or.inl base
    · refine Or.inr ⟨pos, ys, fun q hq => ?_, eval⟩
      rcases mem q hq with ⟨live | missing, less⟩
      · exact ⟨Or.inl (List.mem_append_left _ live), less⟩
      · exact ⟨Or.inr missing, less⟩
  · let ys := g.inputs.map (fun i => xs.getD i dflt)
    have depthEq : (stepW xs g).1 = (ys.map Prod.fst).foldr max 0 + 1 := by
      rcases op with h | h <;> simp [stepW, Bridge.stepGrade, h, ys, List.map_map, Function.comp_def]
    refine Or.inr ⟨by rw [depthEq]; omega, ys, ?_, ?_⟩
    · intro q hq
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hq
      refine ⟨(getD_mem_or xs i).imp (List.mem_append_left _) id, ?_⟩
      rw [depthEq]
      exact Nat.lt_succ_of_le (Bridge.le_foldr_max _ (List.mem_map_of_mem hq))
    · rcases op with h | h
      · apply Or.inl
        funext x
        calc
          (stepW xs g).2 x = (g.inputs.map fun i => (xs.getD i dflt).2 x).all id := by
            simp only [Bridge.stepW, h, GateOp.eval]
          _ = allOf ys x := by
            simp only [ys, Bridge.allOf, List.all_map]
            rfl
      · apply Or.inr
        funext x
        calc
          (stepW xs g).2 x = (g.inputs.map fun i => (xs.getD i dflt).2 x).any id := by
            simp only [Bridge.stepW, h, GateOp.eval]
          _ = anyOf ys x := by
            simp only [ys, Bridge.anyOf, List.any_map]
            rfl

private theorem buildOK {m : ℕ} (gs : List Gate) (xs : List (Entry m)) (hOK : WiresOK xs)
    (ops : ∀ g ∈ gs, isAndOr g) : WiresOK (buildFrom gs xs) := by
  induction gs generalizing xs with
  | nil => exact hOK
  | cons g gs ih =>
      exact ih _ (stepOK xs g hOK (ops g (by simp))) (fun h hh => ops h (by simp [hh]))

private theorem buildSuffix {m : ℕ} (gs : List Gate) (xs : List (Entry m)) :
    ∃ ys, buildFrom gs xs = xs ++ ys ∧ ys.length = gs.length := by
  induction gs generalizing xs with
  | nil => exact ⟨[], by simp [buildFrom], rfl⟩
  | cons g gs ih =>
      obtain ⟨ys, eq, len⟩ := ih (xs ++ [stepW xs g])
      exact ⟨stepW xs g :: ys, by simpa [buildFrom, List.append_assoc] using eq, by simp [len]⟩

private theorem seedDepth {m : ℕ} (xs : List (Entry m)) (zero : ∀ p ∈ xs, p.1 = 0) :
    List.Forall₂ (fun (p : Entry m) (d : ℕ) => p.1 ≤ d) xs (List.replicate xs.length 0) := by
  induction xs with
  | nil => exact List.Forall₂.nil
  | cons a xs ih =>
      rw [List.length_cons, List.replicate_succ]
      exact List.Forall₂.cons (by simp [zero a (by simp)]) (ih fun p hp => zero p (by simp [hp]))

private def seed (m : ℕ) : List (Entry m) :=
  let base : List (Entry m) := List.ofFn fun i : Fin m => (0, fun x => x i)
  base ++ base.map fun p => (0, fun x => !p.2 x)

private theorem seedLength (m : ℕ) : (seed m).length = 2 * m := by
  simp [seed]
  omega

private theorem seedZero {m : ℕ} (p : Entry m) (hp : p ∈ seed m) : p.1 = 0 := by
  simp only [seed, List.mem_append, List.mem_ofFn, List.mem_map] at hp
  rcases hp with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl

private theorem seedOK (m : ℕ) : WiresOK (seed m) := by
  intro p hp
  refine Or.inl ⟨seedZero p hp, ?_⟩
  simp only [seed, List.mem_append, List.mem_ofFn, List.mem_map] at hp
  rcases hp with ⟨i, rfl⟩ | ⟨q, hq, rfl⟩
  · exact low_literal i
  · obtain ⟨i, rfl⟩ := hq
    exact PEqualNP.Outside.L_clb_815.Switching.Round.low_neg (low_literal i)

private theorem seedValues {m : ℕ} (x : Fin m → Bool) :
    (seed m).map (fun p => p.2 x) = List.ofFn x ++ (List.ofFn x).map (fun b => !b) := by
  simp only [seed, List.map_append, List.map_ofFn, Function.comp_def]

theorem projected_family {m d : ℕ} (C : Circuit)
    (ops : ∀ g ∈ C.gates, isAndOr g) (depth : C.depth (2 * m) ≤ d) :
    ∃ (G : Finset (BF (Fin m))) (lev : BF (Fin m) → ℕ) (f : BF (Fin m)),
      G.card ≤ C.size ∧ IsCirc 1 (d+1) G lev ∧ (f ∈ G ∨ Low 1 f) ∧
      ∀ x, f x = C.eval (List.ofFn x ++ (List.ofFn x).map (fun b => !b)) := by
  classical
  let xs := buildFrom C.gates (seed m)
  let accepted := xs.filter fun p => 0 < p.1 ∧ p.1 ≤ d
  let G : Finset (BF (Fin m)) := (accepted.map Prod.snd).toFinset
  let chooseGrade (f : BF (Fin m)) (j : ℕ) := 0 < j ∧ j ≤ d ∧ (j, f) ∈ xs
  let lev (f : BF (Fin m)) := if h : ∃ j, chooseGrade f j then Nat.find h + 1 else 0
  have member (f : BF (Fin m)) : f ∈ G ↔ ∃ j, chooseGrade f j := by
    simp only [G, accepted, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨j, q⟩, ⟨mem, lo, hi⟩, rfl⟩
      exact ⟨j, lo, hi, mem⟩
    · rintro ⟨j, lo, hi, mem⟩
      exact ⟨(j, f), ⟨mem, lo, hi⟩, rfl⟩
  let p := xs.getD C.output dflt
  have depthP : p.1 ≤ d := by
    have h := Bridge.build_depths C.gates (seed m) (List.replicate (seed m).length 0)
      (seedDepth _ seedZero)
    have dp := Bridge.getD_fst_le h C.output
    rw [seedLength] at dp
    exact dp.trans depth
  have hOK : WiresOK xs := buildOK C.gates _ (seedOK m) ops
  refine ⟨G, lev, p.2, ?_, ?_, ?_, ?_⟩
  · obtain ⟨ys, eq, len⟩ := buildSuffix C.gates (seed m)
    have empty : (seed m).filter (fun (p : Entry m) => 0 < p.1 ∧ p.1 ≤ d) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro q hq
      have this := List.mem_filter.mp hq
      have mem := this.1
      have pos := (decide_eq_true_eq.mp this.2).1
      simp [seedZero q mem] at pos
    calc G.card ≤ (accepted.map Prod.snd).length := List.toFinset_card_le _
      _ ≤ C.size := by
        rw [List.length_map]
        change ((buildFrom C.gates (seed m)).filter _).length ≤ C.gates.length
        rw [eq, List.filter_append, empty, List.nil_append, ← len]
        exact List.length_filter_le _ _
  · intro f hf
    obtain ⟨j, eligible⟩ := (member f).mp hf
    have ex : ∃ j, chooseGrade f j := ⟨j, eligible⟩
    let j₀ := Nat.find ex
    obtain ⟨pos, hi, mem⟩ := Nat.find_spec ex
    have levEq : lev f = j₀ + 1 := by dsimp [lev, j₀]; rw [dite_eq_left ex]
    rcases hOK (j₀, f) mem with base | ⟨_, ys, input, eval⟩
    · exact (Nat.ne_of_gt pos base.1).elim
    refine ⟨by rw [levEq]; omega, by rw [levEq]; omega,
      { g | ∃ q ∈ ys, q.2 = g }, ?_, ?_⟩
    · rintro g ⟨q, hq, rfl⟩
      obtain ⟨hqInput, hqLess⟩ := input q hq
      rcases hqInput with mem | missing
      · rcases hOK q mem with base | valid
        · exact Or.inr base.2
        · have ok : chooseGrade q.2 q.1 := ⟨valid.1, by change q.1 < j₀ at hqLess; omega, mem⟩
          have ex : ∃ j, chooseGrade q.2 j := ⟨q.1, ok⟩
          have below : Nat.find ex ≤ q.1 := Nat.find_min' ex ok
          refine Or.inl ⟨(member _).mpr ex, ?_⟩
          change q.1 < j₀ at hqLess
          rw [levEq]
          dsimp [lev]
          rw [dite_eq_left ex]
          omega
      · exact Or.inr (missing.symm ▸ low_constant false)
    · rcases eval with h | h
      · right
        intro x
        change f = allOf ys at h
        rw [h, allOf, List.all_eq_true]
        constructor
        · rintro hx _ ⟨q, mem, rfl⟩
          exact hx q mem
        · intro hx q mem
          exact hx q.2 ⟨q, mem, rfl⟩
      · left
        intro x
        change f = anyOf ys at h
        rw [h, anyOf, List.any_eq_true]
        constructor
        · rintro ⟨q, mem, hx⟩
          exact ⟨q.2, ⟨q, mem, rfl⟩, hx⟩
        · rintro ⟨_, ⟨q, mem, rfl⟩, hx⟩
          exact ⟨q, mem, hx⟩
  · rcases getD_mem_or xs C.output with mem | missing
    · rcases hOK p mem with base | pos
      · exact Or.inr base.2
      · exact Or.inl ((member _).mpr ⟨p.1, pos.1, depthP, mem⟩)
    · change p = dflt at missing
      rw [missing]
      exact Or.inr (low_constant false)
  · intro x
    have h := Bridge.getD_snd xs x C.output
    change (xs.map fun p => p.2 x).getD C.output false = p.2 x at h
    change p.2 x = _
    rw [show xs = buildFrom C.gates (seed m) by rfl, Bridge.build_wires, seedValues] at h
    exact h.symm

end PEqualNP.Outside.L_clb_815

theorem PEqualNP.Outside.L_clb_815 : ∀ (d m t : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), 2 ≤ d →
  (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) →
  C.depth (2 * m) ≤ d →
  (∀ x : List Bool, x.length = m → (C.eval (x ++ x.map (fun b => !b)) = true ↔ t ≤ x.count true)) →
  min t (m - t) < 33 * (max 1 (Nat.log 2 C.size) + 1) * (32 * max 1 (Nat.log 2 C.size) + 1) ^ (d - 2) := by
  intro d m t C hd ops depth computes
  obtain ⟨G, lev, f, size, circ, contains, eval⟩ :=
    PEqualNP.Outside.L_clb_815.projected_family C ops depth
  apply PEqualNP.Outside.L_clb_815.Threshold816.threshold_family_floor hd G lev f size circ contains
  intro x
  rw [eval, computes (List.ofFn x) List.length_ofFn, List.count_ofFn]
  rfl
