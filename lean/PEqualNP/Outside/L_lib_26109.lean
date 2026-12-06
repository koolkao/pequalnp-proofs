import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26109

private theorem align : ∀ a b c d : Bool, (a = b ↔ c = d) →
    ∃ k : Bool, a = Bool.xor c k ∧ b = Bool.xor d k := by decide

private theorem preserve : ∀ a b s t k : Bool, (a != s) ≠ (b != t) →
    (Bool.xor a k != s) ≠ (Bool.xor b k != t) := by decide

end PEqualNP.Outside.L_lib_26109

theorem PEqualNP.Outside.L_lib_26109 : ∀ (Cl : List (List ℕ)) (S : Finset ℕ) (u v : ℕ),
  let m : ℕ := Cl.length
  let len : ℕ → ℕ := fun c => (Cl.getD c []).length
  let lit : ℕ → ℕ → ℕ := fun c p => (Cl.getD c []).getD p 0
  let nae : (ℕ → Bool) → ℕ → Prop := fun A c =>
    ∃ p : ℕ, p < len c ∧ ∃ q : ℕ, q < len c ∧
      (A (lit c p / 2) != (lit c p % 2 == 1)) ≠ (A (lit c q / 2) != (lit c q % 2 == 1))
  let has : ℕ → ℕ → Prop := fun c w => ∃ p : ℕ, p < len c ∧ lit c p / 2 = w
  (¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < m → nae A c) →
  (∀ c : ℕ, c < m → ∃ A : ℕ → Bool, ∀ d : ℕ, d < m → d ≠ c → nae A d) →
  (∃ c : ℕ, c < m ∧ c ∈ S) → (∃ c : ℕ, c < m ∧ c ∉ S) →
  (∀ c d w : ℕ, c < m → d < m → c ∈ S → d ∉ S → has c w → has d w → (w = u ∨ w = v)) →
  (((∀ A : ℕ → Bool, (∀ c : ℕ, c < m → c ∈ S → nae A c) → A u = A v) ∧
    (∀ A : ℕ → Bool, (∀ c : ℕ, c < m → c ∉ S → nae A c) → A u ≠ A v)) ∨
   ((∀ A : ℕ → Bool, (∀ c : ℕ, c < m → c ∈ S → nae A c) → A u ≠ A v) ∧
    (∀ A : ℕ → Bool, (∀ c : ℕ, c < m → c ∉ S → nae A c) → A u = A v))) := by
  classical
  intro Cl S u v m len lit nae has unsat minimal inside outside shared
  let L := fun A : ℕ → Bool => ∀ c, c < m → c ∈ S → nae A c
  let R := fun A : ℕ → Bool => ∀ c, c < m → c ∉ S → nae A c
  have clash (A B : ℕ → Bool) (ha : L A) (hb : R B)
      (h : A u = A v ↔ B u = B v) : False := by
    obtain ⟨k, hu, hv⟩ := L_lib_26109.align _ _ _ _ h
    let used := fun w => ∃ c, c < m ∧ c ∈ S ∧ has c w
    let C := fun w => if used w then A w else Bool.xor (B w) k
    apply unsat
    refine ⟨C, ?_⟩
    intro c hc
    by_cases hs : c ∈ S
    · have eqA (p : ℕ) (hp : p < len c) : C (lit c p / 2) = A (lit c p / 2) :=
        ite_eq_left ⟨c, hc, hs, p, hp, rfl⟩
      obtain ⟨p, hp, q, hq, hn⟩ := ha c hc hs
      exact ⟨p, hp, q, hq, by rw [eqA p hp, eqA q hq]; exact hn⟩
    · have eqB (p : ℕ) (hp : p < len c) :
          C (lit c p / 2) = Bool.xor (B (lit c p / 2)) k := by
        dsimp only [C]
        split
        next hy =>
          obtain ⟨d, hd, hS, hw⟩ := hy
          rcases shared d c _ hd hc hS hs hw ⟨p, hp, rfl⟩ with e | e
          · rw [e]; exact hu
          · rw [e]; exact hv
        next => rfl
      obtain ⟨p, hp, q, hq, hn⟩ := hb c hc hs
      refine ⟨p, hp, q, hq, ?_⟩
      rw [eqB p hp, eqB q hq]
      exact L_lib_26109.preserve _ _ _ _ _ hn
  obtain ⟨i, hi, hI⟩ := inside
  obtain ⟨j, hj, hJ⟩ := outside
  obtain ⟨A, hA⟩ := minimal j hj
  obtain ⟨B, hB⟩ := minimal i hi
  have ha : L A := fun c hc hs => hA c hc (fun e => hJ (e ▸ hs))
  have hb : R B := fun c hc hs => hB c hc (fun e => hs (e ▸ hI))
  by_cases e : A u = A v
  · have hr (D) (hd : R D) : D u ≠ D v := fun f => clash A D ha hd (iff_of_true e f)
    refine Or.inl ⟨?_, hr⟩
    intro D hd
    by_contra f
    exact clash D B hd hb (iff_of_false f (hr B hb))
  · have hr (D) (hd : R D) : D u = D v := by
      by_contra f
      exact clash A D ha hd (iff_of_false e f)
    exact Or.inr ⟨fun D hd f => clash D B hd hb (iff_of_true f (hr B hb)), hr⟩
