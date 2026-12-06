import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25813

def Good (len : ℕ → ℕ) (lit : ℕ → ℕ → ℕ) (A : ℕ → Bool) (c : ℕ) : Prop :=
  ∃ p, p < len c ∧ ∃ q, q < len c ∧
    (A (lit c p / 2) != (lit c p % 2 == 1)) ≠ (A (lit c q / 2) != (lit c q % 2 == 1))

def sgn (l : ℕ) : ℚ := if l % 2 = 1 then -1 else 1

def mix (w : ℕ → ℚ) (A : ℕ → Bool) (v : ℕ) : Bool :=
  if w v = 0 then A v else decide (0 < w v)

def row (len : ℕ → ℕ) (lit : ℕ → ℕ → ℕ) (w : ℕ → ℚ) (c : ℕ) : ℚ :=
  ∑ p ∈ Finset.range (len c), sgn (lit c p) * w (lit c p / 2)

theorem bit_pos {w : ℕ → ℚ} (A : ℕ → Bool) {l : ℕ} (h : 0 < sgn l * w (l / 2)) :
    (mix w A (l / 2) != (l % 2 == 1)) = true := by
  by_cases e : l % 2 = 1
  · simp [sgn, e] at h
    simp [mix, e, ne_of_lt h, not_lt_of_gt h]
  · simp [sgn, e] at h
    simp [mix, e, ne_of_gt h, h]

theorem bit_neg {w : ℕ → ℚ} (A : ℕ → Bool) {l : ℕ} (h : sgn l * w (l / 2) < 0) :
    (mix w A (l / 2) != (l % 2 == 1)) = false := by
  by_cases e : l % 2 = 1
  · simp [sgn, e] at h
    simp [mix, e, ne_of_gt h, h]
  · simp [sgn, e] at h
    simp [mix, e, ne_of_lt h, not_lt_of_gt h]

theorem touched {len lit w c} (A : ℕ → Bool) (h : row len lit w c = 0)
    (hit : ∃ p, p < len c ∧ w (lit c p / 2) ≠ 0) : Good len lit (mix w A) c := by
  let f := fun p => sgn (lit c p) * w (lit c p / 2)
  change ∑ p ∈ Finset.range (len c), f p = 0 at h
  obtain ⟨i, hi, hn⟩ := hit
  have hne : f i ≠ 0 := mul_ne_zero (by simp [sgn]; split <;> norm_num) hn
  have hp : ∃ p ∈ Finset.range (len c), 0 < f p := by
    by_contra! hh
    exact hne ((Finset.sum_eq_zero_iff_of_nonpos hh).mp h i (Finset.mem_range.mpr hi))
  have hq : ∃ q ∈ Finset.range (len c), f q < 0 := by
    by_contra! hh
    exact hne ((Finset.sum_eq_zero_iff_of_nonneg hh).mp h i (Finset.mem_range.mpr hi))
  obtain ⟨p, pl, pp⟩ := hp
  obtain ⟨q, ql, qq⟩ := hq
  exact ⟨p, Finset.mem_range.mp pl, q, Finset.mem_range.mp ql, by
    rw [bit_pos A pp, bit_neg A qq]; decide⟩

theorem transfer {len lit A B c} (h : Good len lit A c)
    (e : ∀ p, p < len c → B (lit c p / 2) = A (lit c p / 2)) : Good len lit B c := by
  obtain ⟨p, hp, q, hq, hn⟩ := h
  exact ⟨p, hp, q, hq, by rw [e p hp, e q hq]; exact hn⟩

theorem combine {len lit w A c} (h : row len lit w c = 0)
    (g : Good len lit A c) : Good len lit (mix w A) c := by
  by_cases hit : ∃ p, p < len c ∧ w (lit c p / 2) ≠ 0
  · exact touched A h hit
  · push Not at hit
    exact transfer g fun p hp => by simp [mix, hit p hp]

def coord (X : Finset ℕ) (v : ℕ) : (X → ℚ) →ₗ[ℚ] ℚ :=
  if h : v ∈ X then LinearMap.proj (R := ℚ) ⟨v, h⟩ else 0

noncomputable def mat (len : ℕ → ℕ) (lit : ℕ → ℕ → ℕ) (X Y : Finset ℕ) :
    (X → ℚ) →ₗ[ℚ] (Y → ℚ) :=
  LinearMap.pi fun c => ∑ p ∈ Finset.range (len c), sgn (lit c p) • coord X (lit c p / 2)

theorem mat_apply {len lit} {X Y : Finset ℕ} (x : X → ℚ) (c : Y) :
    mat len lit X Y x c = row len lit (fun v => coord X v x) c := by
  simp [mat, row, LinearMap.sum_apply]

theorem row_add {len lit} (u w : ℕ → ℚ) (c : ℕ) :
    row len lit (fun v => u v + w v) c = row len lit u c + row len lit w c := by
  simp [row, mul_add, Finset.sum_add_distrib]

theorem bound (m n : ℕ) (len : ℕ → ℕ) (lit : ℕ → ℕ → ℕ) (S V : Finset ℕ)
    (cov : ∀ v, v < n → ∃ c, c < m ∧ ∃ p, p < len c ∧ lit c p / 2 = v)
    (bad : ¬ ∃ A, ∀ c, c < m → Good len lit A c)
    (minimal : ∀ c, c < m → ∃ A, ∀ d, d < m → d ≠ c → Good len lit A d)
    (sub : S ⊆ Finset.range m) (non : S.Nonempty) (proper : S ≠ Finset.range m)
    (mem : ∀ c ∈ S, ∀ p, p < len c → lit c p / 2 ∈ V) :
    S.card + n < V.card + m := by
  classical
  let X := Finset.range n \ V
  let Y := Finset.range m \ S
  let F := mat len lit X Y
  have outside (c) (hc : c ∈ S) (p) (hp : p < len c) : lit c p / 2 ∉ X :=
    fun h => (Finset.mem_sdiff.mp h).2 (mem c hc p hp)
  have ker (x : X → ℚ) (hx : F x = 0) : x = 0 := by
    funext v
    change x v = 0
    by_contra hv
    let w := fun i => coord X i x
    have zero (d) (hd : d < m) : row len lit w d = 0 := by
      by_cases ds : d ∈ S
      · apply Finset.sum_eq_zero
        intro p hp
        simp [w, coord, outside d ds p (Finset.mem_range.mp hp)]
      · let j : Y := ⟨d, Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hd, ds⟩⟩
        exact (mat_apply x j).symm.trans (congrFun hx j)
    obtain ⟨c, hc, p, hp, he⟩ := cov v (Finset.mem_range.mp (Finset.mem_sdiff.mp v.property).1)
    obtain ⟨A, ha⟩ := minimal c hc
    apply bad
    refine ⟨mix w A, fun d hd => ?_⟩
    by_cases e : d = c
    · subst d
      apply touched A (zero c hc)
      exact ⟨p, hp, by simpa [he, w, coord, v.property, LinearMap.proj_apply] using hv⟩
    · exact combine (zero d hd) (ha d hd e)
  have inj : Function.Injective F := by
    intro x y h
    exact sub_eq_zero.mp (ker (x - y) (by rw [map_sub, h, sub_self]))
  have dim := LinearMap.finrank_le_finrank_of_injective inj
  simp only [Module.finrank_pi, Fintype.card_coe] at dim
  by_contra! fail
  have xn := Finset.card_le_card_sdiff_add_card (s := Finset.range n) (t := V)
  have ym := Finset.card_sdiff_add_card_eq_card sub
  change X.card + V.card ≥ (Finset.range n).card at xn
  change Y.card + S.card = (Finset.range m).card at ym
  rw [Finset.card_range] at xn ym
  have eq : X.card = Y.card := by omega
  have onto : Function.Surjective F :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      simpa only [Module.finrank_pi, Fintype.card_coe] using eq)).mp inj
  obtain ⟨c, hc⟩ := (Finset.sdiff_nonempty.mpr (fun h => proper (Finset.Subset.antisymm sub h)) :
    Y.Nonempty)
  obtain ⟨A, ha⟩ := minimal c (Finset.mem_range.mp (Finset.mem_sdiff.mp hc).1)
  let b := fun v => if A v then (1 : ℚ) else -1
  obtain ⟨x, hx⟩ := onto (fun j => -row len lit b j)
  let w := fun v => coord X v x + b v
  obtain ⟨s, hs⟩ := non
  obtain ⟨B, hb⟩ := minimal s (Finset.mem_range.mp (sub hs))
  apply bad
  refine ⟨mix w B, fun d hd => ?_⟩
  by_cases ds : d ∈ S
  · apply transfer (ha d hd (fun h => (Finset.mem_sdiff.mp hc).2 (h ▸ ds)))
    intro p hp
    cases e : A (lit d p / 2) <;> simp [mix, w, coord, outside d ds p hp, b, e]
  · apply combine _ (hb d hd (fun h => ds (h ▸ hs)))
    let j : Y := ⟨d, Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hd, ds⟩⟩
    have he := (mat_apply x j).symm.trans (congrFun hx j)
    exact (row_add (fun v => coord X v x) b d).trans (by rw [show row len lit (fun v => coord X v x) d = -row len lit b d from he, neg_add_cancel])

end PEqualNP.Outside.L_lib_25813

theorem PEqualNP.Outside.L_lib_25813 : ∀ (Cl : List (List ℕ)) (n : ℕ) (S : Finset ℕ),
  let m : ℕ := Cl.length
  let len : ℕ → ℕ := fun c => (Cl.getD c []).length
  let lit : ℕ → ℕ → ℕ := fun c p => (Cl.getD c []).getD p 0
  let nae : (ℕ → Bool) → ℕ → Prop := fun A c =>
    ∃ p : ℕ, p < len c ∧ ∃ q : ℕ, q < len c ∧
      (A (lit c p / 2) != (lit c p % 2 == 1)) ≠ (A (lit c q / 2) != (lit c q % 2 == 1))
  let vars : Finset ℕ → Finset ℕ := fun S => S.biUnion (fun c => (Finset.range (len c)).image (fun p => lit c p / 2))
  (∀ v : ℕ, v < n → ∃ c : ℕ, c < m ∧ ∃ p : ℕ, p < len c ∧ lit c p / 2 = v) →
  (¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < m → nae A c) →
  (∀ c : ℕ, c < m → ∃ A : ℕ → Bool, ∀ d : ℕ, d < m → d ≠ c → nae A d) →
  S ⊆ Finset.range m →
  S.Nonempty →
  S ≠ Finset.range m →
  S.card + n < (vars S).card + m := by
  intro Cl n S m len lit nae vars cov bad minimal sub non proper
  apply PEqualNP.Outside.L_lib_25813.bound m n len lit S (vars S) cov bad minimal sub non proper
  intro c hc p hp
  exact Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_image.mpr ⟨p, Finset.mem_range.mpr hp, rfl⟩⟩
