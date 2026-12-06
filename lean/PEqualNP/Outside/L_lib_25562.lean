import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25562

open PEqualNP.UniformTemplate

private def tri (b : ℕ) := b * (b - 1) / 2

private theorem triStep (b : ℕ) : tri (b+1) = tri b + b := by
  cases b with
  | zero => rfl
  | succ b =>
    simp only [tri, Nat.add_sub_cancel, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega

private theorem before {a b c : ℕ} (h : a < b) (h' : b < c) : tri b + a < tri c := by
  have hh : tri (b+1) ≤ tri c :=
    Nat.div_le_div_right (Nat.mul_le_mul h' (Nat.sub_le_sub_right h' 1))
  rw [triStep] at hh
  omega

private theorem endpoints {x y u v : ℕ} (xy : x ≠ y) (uv : u ≠ v)
    (h : pairIdx x y = pairIdx u v) : u = x ∨ u = y := by
  change tri (max x y) + min x y = tri (max u v) + min u v at h
  have h₁ : min x y < max x y := by omega
  have h₂ : min u v < max u v := by omega
  have he : max x y = max u v := by
    rcases lt_trichotomy (max x y) (max u v) with hl | he | hg
    · have := before h₁ hl
      omega
    · exact he
    · have := before h₂ hg
      omega
  rw [he] at h
  omega

private theorem colors {n m : ℕ} : threeCol n m = true ↔
    ∃ c : Fin n → Fin 3, ∀ x y : Fin n, adj m x y = true → c x ≠ c y := by
  unfold threeCol
  simp only [List.any_eq_true, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨a, _, ha⟩
    refine ⟨fun x => ⟨dig 3 a (x.val+1), Nat.mod_lt _ (by decide : 0 < 3)⟩, ?_⟩
    intro x y h e
    have eqv := congrArg Fin.val e
    have hh := ha x x.isLt y y.isLt
    change dig 3 a (x.val+1) = dig 3 a (y.val+1) at eqv
    simp [h, eqv] at hh
  · rintro ⟨c, hc⟩
    let a := finFunctionFinEquiv c
    have readDig (i : Fin n) : dig 3 a (i.val+1) = (c i).val :=
      congrArg (fun g : Fin n → Fin 3 => (g i).val) (finFunctionFinEquiv.symm_apply_apply c)
    refine ⟨a, a.isLt, ?_⟩
    intro x hx y hy
    rw [readDig ⟨x, hx⟩, readDig ⟨y, hy⟩]
    by_cases h : adj m x y = true
    · have hn := hc ⟨x, hx⟩ ⟨y, hy⟩ h
      simpa [h] using (Fin.val_ne_of_ne hn)
    · simp_all

end PEqualNP.Outside.L_lib_25562

theorem PEqualNP.Outside.L_lib_25562 : ∀ N m : ℕ,
  PEqualNP.UniformTemplate.threeCol (N + 1) m = false →
  (∀ u : ℕ, u < N + 1 → ∃ v : ℕ, v < N + 1 ∧ PEqualNP.UniformTemplate.adj m u v = true) →
  (∀ u v : ℕ, u < N + 1 → v < N + 1 → PEqualNP.UniformTemplate.adj m u v = true →
    PEqualNP.UniformTemplate.threeCol (N + 1) (m ^^^ 2 ^ PEqualNP.UniformTemplate.pairIdx u v) = true) →
  (∀ (k mH : ℕ) (f : ℕ → ℕ), k ≤ N → PEqualNP.UniformTemplate.threeCol k mH = false →
    ¬ ((∀ x : ℕ, x < k → f x < N + 1) ∧
      ∀ x y : ℕ, x < k → y < k → PEqualNP.UniformTemplate.adj mH x y = true →
        PEqualNP.UniformTemplate.adj m (f x) (f y) = true)) ∧
  (∀ (r : ℕ) (rules : List PEqualNP.UniformTemplate.Rule) (Hs : List (ℕ × ℕ)),
    PEqualNP.UniformTemplate.WellFormed r false rules = true →
    (∀ H ∈ Hs, H.1 ≤ N ∧ PEqualNP.UniformTemplate.threeCol H.1 H.2 = false) →
    (∀ n' m' : ℕ, 1 ≤ n' → (PEqualNP.UniformTemplate.answer n' r m' rules = false ↔
      ∃ H ∈ Hs, ∃ f : ℕ → ℕ, (∀ x : ℕ, x < H.1 → f x < n') ∧
        ∀ x y : ℕ, x < H.1 → y < H.1 → PEqualNP.UniformTemplate.adj H.2 x y = true →
          PEqualNP.UniformTemplate.adj m' (f x) (f y) = true)) →
    PEqualNP.UniformTemplate.answer (N + 1) r m rules = true) := by
  intro N m _ neighbor critical
  have first : ∀ (k mH : ℕ) (f : ℕ → ℕ), k ≤ N → PEqualNP.UniformTemplate.threeCol k mH = false →
      ¬ ((∀ x : ℕ, x < k → f x < N + 1) ∧
        ∀ x y : ℕ, x < k → y < k → PEqualNP.UniformTemplate.adj mH x y = true →
          PEqualNP.UniformTemplate.adj m (f x) (f y) = true) := by
    rintro k mH f hk hbad ⟨hf, hedge⟩
    let g (i : Fin k) : Fin (N+1) := ⟨f i, hf i i.isLt⟩
    have hn : ¬ Function.Surjective g := by
      intro hs
      have := Fintype.card_le_of_surjective g hs
      simp only [Fintype.card_fin] at this
      omega
    unfold Function.Surjective at hn
    push Not at hn
    obtain ⟨u, hu⟩ := hn
    obtain ⟨v, hv, huv⟩ := neighbor u u.isLt
    obtain ⟨c, hc⟩ := L_lib_25562.colors.mp (critical u v u.isLt hv huv)
    have col : PEqualNP.UniformTemplate.threeCol k mH = true := by
      apply L_lib_25562.colors.mpr
      refine ⟨c ∘ g, ?_⟩
      intro x y hxy
      apply hc
      have he := hedge x y x.isLt y.isLt hxy
      simp only [PEqualNP.UniformTemplate.adj, Bool.and_eq_true, bne_iff_ne] at he huv
      have hi : PEqualNP.UniformTemplate.pairIdx u v ≠
          PEqualNP.UniformTemplate.pairIdx (f x) (f y) := by
        intro eqi
        rcases L_lib_25562.endpoints he.1 huv.1 eqi.symm with hx | hy
        · exact hu x (Fin.ext hx.symm)
        · exact hu y (Fin.ext hy.symm)
      change PEqualNP.UniformTemplate.adj _ (f x) (f y) = true
      simp [PEqualNP.UniformTemplate.adj, Nat.testBit_xor, hi, he.1, he.2]
    simp [hbad] at col
  refine ⟨first, ?_⟩
  intro r rules Hs _ hHs hspec
  apply Bool.eq_true_of_not_eq_false
  intro hno
  obtain ⟨H, hm, f, hf⟩ := (hspec (N+1) m (by omega)).mp hno
  exact first H.1 H.2 f (hHs H hm).1 (hHs H hm).2 hf
