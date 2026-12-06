import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25890

private def rows : List (List ℕ) := [[1, 3, 5], [7, 9, 11], [12, 15, 7], [17, 19, 1], [20, 8, 23], [24, 16, 2], [16, 27, 28], [30, 32, 6], [20, 24, 17], [38, 32, 31], [40, 35, 13], [41, 32, 35], [2, 7, 27], [1, 29, 4], [20, 10, 26], [35, 6, 19], [33, 23, 36], [22, 43, 30], [36, 22, 19], [39, 43, 31], [12, 36, 14], [2, 18, 31]]
private def target : List (List ℕ) := [[1, 3, 5], [7, 9, 11], [12, 15, 7], [17, 19, 1], [20, 8, 23], [24, 16, 2], [16, 27, 28], [30, 32, 6], [20, 24, 17], [20, 32, 31], [28, 35, 13], [29, 32, 35], [2, 7, 27], [1, 29, 4], [20, 10, 26], [35, 6, 19], [33, 23, 36], [22, 29, 30], [36, 22, 19], [21, 29, 31], [12, 36, 14], [2, 18, 31]]
private def mapping (v : ℕ) : ℕ := ([0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 20, 28, 28] : List ℕ).getD v 0
private def repair (i : ℕ) : ℕ := ([3678168, 3627645, 2764187, 3612525, 3611245, 3666358, 3493708, 3668574, 3662262, 3182299, 2764251, 3812827, 3638690, 3666099, 3663270, 3681755, 3354075, 1609435, 3665302, 3706587, 3538900, 3673819] : List ℕ).getD i 0

private def value (A : ℕ → Bool) (x : ℕ) : Bool := A (x / 2) != (x % 2 == 1)

private def good (A : ℕ → Bool) (i : ℕ) : Prop :=
  ∃ p : ℕ, p < (rows.getD i []).length ∧ ∃ q : ℕ, q < (rows.getD i []).length ∧
    value A ((rows.getD i []).getD p 0) ≠ value A ((rows.getD i []).getD q 0)

private def hit (A : ℕ → Bool) (C : List ℕ) : Prop := ∃ x ∈ C, value A x = true

private def flip (x : ℕ) : ℕ := 2 * (x / 2) + (1 - x % 2)

private theorem flipped (A : ℕ → Bool) (x : ℕ) : value A (flip x) = !(value A x) := by
  have h : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases h with h | h <;> simp [value, flip, h, Nat.mul_add_div]

private theorem clause (A : ℕ → Bool) (i : ℕ) (h : good A i) :
    hit A (rows.getD i []) ∧ hit A ((rows.getD i []).map flip) := by
  obtain ⟨p, hp, q, hq, hn⟩ := h
  let R := rows.getD i []
  have mem (k : ℕ) (hk : k < R.length) : R.getD k 0 ∈ R := by
    rw [List.getD_eq_getElem _ _ hk]
    exact List.getElem_mem hk
  have pair (x y : ℕ) (hx : x ∈ R) (hy : y ∈ R)
      (tx : value A x = true) (fy : value A y = false) :
      hit A R ∧ hit A (R.map flip) :=
    ⟨⟨x, hx, tx⟩, ⟨flip y, List.mem_map_of_mem hy, by simp [flipped, fy]⟩⟩
  change value A (R.getD p 0) ≠ value A (R.getD q 0) at hn
  cases h₁ : value A (R.getD p 0) <;> cases h₂ : value A (R.getD q 0)
  · exact (hn (h₁.trans h₂.symm)).elim
  · exact pair _ _ (mem q hq) (mem p hp) h₂ h₁
  · exact pair _ _ (mem p hp) (mem q hq) h₁ h₂
  · exact (hn (h₁.trans h₂.symm)).elim

private theorem resolve {A : ℕ → Bool} {U V : List ℕ} (p : ℕ) (W : List ℕ)
    (hu : hit A U) (hv : hit A V)
    (left : ∀ x ∈ U, x = 2 * p ∨ x ∈ W)
    (right : ∀ y ∈ V, y = 2 * p + 1 ∨ y ∈ W) : hit A W := by
  obtain ⟨x, hx, tx⟩ := hu
  obtain ⟨y, hy, ty⟩ := hv
  rcases left x hx with rfl | h
  · rcases right y hy with rfl | h
    · simp [value, Nat.mul_add_div] at tx ty
      simp_all
    · exact ⟨y, h, ty⟩
  · exact ⟨x, h, tx⟩

private theorem impossible (A : ℕ → Bool) (h : ∀ i : ℕ, i < 22 → good A i) : False := by
  have h0 : hit A [30, 32, 6] := (clause A 7 (h 7 (by decide))).1
  have h1 : hit A [2, 18, 31] := (clause A 21 (h 21 (by decide))).1
  have h2 : hit A [3, 6, 26] := (clause A 12 (h 12 (by decide))).2
  have h3 : hit A [16, 27, 28] := (clause A 6 (h 6 (by decide))).1
  have h4 : hit A [16, 18, 0] := (clause A 3 (h 3 (by decide))).2
  have h5 : hit A [1, 29, 4] := (clause A 13 (h 13 (by decide))).1
  have h6 : hit A [1, 3, 5] := (clause A 0 (h 0 (by decide))).1
  have h7 := resolve 2 [1, 3, 29] h5 h6 (by decide) (by decide)
  have h8 := resolve 0 [3, 16, 18, 29] h4 h7 (by decide) (by decide)
  have h9 := resolve 14 [3, 16, 18, 27] h3 h8 (by decide) (by decide)
  have h10 : hit A [20, 24, 17] := (clause A 8 (h 8 (by decide))).1
  have h11 : hit A [25, 17, 3] := (clause A 5 (h 5 (by decide))).2
  have h12 := resolve 12 [3, 17, 20] h10 h11 (by decide) (by decide)
  have h13 := resolve 8 [3, 18, 20, 27] h9 h12 (by decide) (by decide)
  have h14 : hit A [6, 8, 10] := (clause A 1 (h 1 (by decide))).2
  have h15 : hit A [21, 9, 22] := (clause A 4 (h 4 (by decide))).2
  have h16 := resolve 4 [6, 10, 21, 22] h14 h15 (by decide) (by decide)
  have h17 : hit A [21, 11, 27] := (clause A 14 (h 14 (by decide))).2
  have h18 := resolve 5 [6, 21, 22, 27] h16 h17 (by decide) (by decide)
  have h19 := resolve 10 [3, 6, 18, 22, 27] h13 h18 (by decide) (by decide)
  have h20 := resolve 13 [3, 6, 18, 22] h2 h19 (by decide) (by decide)
  have h21 := resolve 1 [6, 18, 22, 31] h1 h20 (by decide) (by decide)
  have h22 := resolve 15 [6, 18, 22, 32] h0 h21 (by decide) (by decide)
  have h23 : hit A [34, 7, 18] := (clause A 15 (h 15 (by decide))).2
  have h24 : hit A [12, 36, 14] := (clause A 20 (h 20 (by decide))).1
  have h25 : hit A [12, 15, 7] := (clause A 2 (h 2 (by decide))).1
  have h26 := resolve 7 [7, 12, 36] h24 h25 (by decide) (by decide)
  have h27 : hit A [40, 35, 13] := (clause A 10 (h 10 (by decide))).1
  have h28 : hit A [41, 32, 35] := (clause A 11 (h 11 (by decide))).1
  have h29 := resolve 20 [13, 32, 35] h27 h28 (by decide) (by decide)
  have h30 := resolve 6 [7, 32, 35, 36] h26 h29 (by decide) (by decide)
  have h31 := resolve 17 [7, 18, 32, 36] h23 h30 (by decide) (by decide)
  have h32 := resolve 3 [18, 22, 32, 36] h22 h31 (by decide) (by decide)
  have h33 : hit A [36, 22, 19] := (clause A 18 (h 18 (by decide))).1
  have h34 := resolve 9 [22, 32, 36] h32 h33 (by decide) (by decide)
  have h35 : hit A [23, 42, 31] := (clause A 17 (h 17 (by decide))).2
  have h36 : hit A [38, 32, 31] := (clause A 9 (h 9 (by decide))).1
  have h37 : hit A [39, 43, 31] := (clause A 19 (h 19 (by decide))).1
  have h38 := resolve 19 [31, 32, 43] h36 h37 (by decide) (by decide)
  have h39 := resolve 21 [23, 31, 32] h35 h38 (by decide) (by decide)
  have h40 := resolve 15 [6, 23, 32] h0 h39 (by decide) (by decide)
  have h41 := resolve 3 [18, 23, 32, 36] h40 h31 (by decide) (by decide)
  have h42 : hit A [20, 10, 26] := (clause A 14 (h 14 (by decide))).1
  have h43 : hit A [20, 8, 23] := (clause A 4 (h 4 (by decide))).1
  have h44 : hit A [7, 9, 11] := (clause A 1 (h 1 (by decide))).1
  have h45 := resolve 4 [7, 11, 20, 23] h43 h44 (by decide) (by decide)
  have h46 := resolve 5 [7, 20, 23, 26] h42 h45 (by decide) (by decide)
  have h47 : hit A [24, 16, 2] := (clause A 5 (h 5 (by decide))).1
  have h48 : hit A [21, 25, 16] := (clause A 8 (h 8 (by decide))).2
  have h49 := resolve 12 [2, 16, 21] h47 h48 (by decide) (by decide)
  have h50 : hit A [0, 2, 4] := (clause A 0 (h 0 (by decide))).2
  have h51 : hit A [0, 28, 5] := (clause A 13 (h 13 (by decide))).2
  have h52 := resolve 2 [0, 2, 28] h50 h51 (by decide) (by decide)
  have h53 : hit A [17, 19, 1] := (clause A 3 (h 3 (by decide))).1
  have h54 := resolve 0 [2, 17, 19, 28] h52 h53 (by decide) (by decide)
  have h55 : hit A [17, 26, 29] := (clause A 6 (h 6 (by decide))).2
  have h56 := resolve 14 [2, 17, 19, 26] h54 h55 (by decide) (by decide)
  have h57 := resolve 8 [2, 19, 21, 26] h49 h56 (by decide) (by decide)
  have h58 := resolve 10 [2, 7, 19, 23, 26] h46 h57 (by decide) (by decide)
  have h59 : hit A [2, 7, 27] := (clause A 12 (h 12 (by decide))).1
  have h60 := resolve 13 [2, 7, 19, 23] h58 h59 (by decide) (by decide)
  have h61 : hit A [3, 19, 30] := (clause A 21 (h 21 (by decide))).2
  have h62 := resolve 1 [7, 19, 23, 30] h60 h61 (by decide) (by decide)
  have h63 := resolve 15 [7, 19, 23, 32] h62 h39 (by decide) (by decide)
  have h64 := resolve 3 [19, 23, 32] h40 h63 (by decide) (by decide)
  have h65 := resolve 9 [23, 32, 36] h41 h64 (by decide) (by decide)
  have h66 := resolve 11 [32, 36] h34 h65 (by decide) (by decide)
  have h67 : hit A [38, 42, 30] := (clause A 19 (h 19 (by decide))).2
  have h68 : hit A [39, 33, 30] := (clause A 9 (h 9 (by decide))).2
  have h69 := resolve 19 [30, 33, 42] h67 h68 (by decide) (by decide)
  have h70 : hit A [22, 43, 30] := (clause A 17 (h 17 (by decide))).1
  have h71 := resolve 21 [22, 30, 33] h69 h70 (by decide) (by decide)
  have h72 := resolve 15 [6, 18, 22, 33] h71 h21 (by decide) (by decide)
  have h73 : hit A [31, 33, 7] := (clause A 7 (h 7 (by decide))).2
  have h74 := resolve 15 [7, 22, 33] h71 h73 (by decide) (by decide)
  have h75 := resolve 3 [18, 22, 33] h72 h74 (by decide) (by decide)
  have h76 := resolve 9 [22, 33, 36] h75 h33 (by decide) (by decide)
  have h77 : hit A [33, 23, 36] := (clause A 16 (h 16 (by decide))).1
  have h78 := resolve 11 [33, 36] h76 h77 (by decide) (by decide)
  have h79 := resolve 16 [36] h66 h78 (by decide) (by decide)
  have h80 : hit A [32, 22, 37] := (clause A 16 (h 16 (by decide))).2
  have h81 : hit A [37, 23, 18] := (clause A 18 (h 18 (by decide))).2
  have h82 := resolve 9 [23, 32, 37] h81 h64 (by decide) (by decide)
  have h83 := resolve 11 [32, 37] h80 h82 (by decide) (by decide)
  have h84 : hit A [40, 33, 34] := (clause A 11 (h 11 (by decide))).2
  have h85 : hit A [41, 34, 12] := (clause A 10 (h 10 (by decide))).2
  have h86 := resolve 20 [12, 33, 34] h84 h85 (by decide) (by decide)
  have h87 : hit A [13, 14, 6] := (clause A 2 (h 2 (by decide))).2
  have h88 : hit A [13, 37, 15] := (clause A 20 (h 20 (by decide))).2
  have h89 := resolve 7 [6, 13, 37] h87 h88 (by decide) (by decide)
  have h90 := resolve 6 [6, 33, 34, 37] h86 h89 (by decide) (by decide)
  have h91 : hit A [35, 6, 19] := (clause A 15 (h 15 (by decide))).1
  have h92 := resolve 17 [6, 19, 33, 37] h90 h91 (by decide) (by decide)
  have h93 := resolve 3 [19, 22, 33, 37] h92 h74 (by decide) (by decide)
  have h94 := resolve 9 [22, 33, 37] h75 h93 (by decide) (by decide)
  have h95 := resolve 15 [7, 19, 23, 33] h62 h73 (by decide) (by decide)
  have h96 := resolve 3 [19, 23, 33, 37] h92 h95 (by decide) (by decide)
  have h97 := resolve 9 [23, 33, 37] h81 h96 (by decide) (by decide)
  have h98 := resolve 11 [33, 37] h94 h97 (by decide) (by decide)
  have h99 := resolve 16 [37] h83 h98 (by decide) (by decide)
  have h100 := resolve 18 [] h79 h99 (by decide) (by decide)
  obtain ⟨x, hx, _⟩ := h100
  exact List.not_mem_nil hx

private theorem bounded : ∀ c : ℕ, c < rows.length → ∀ p : ℕ,
    p < (rows.getD c []).length → (rows.getD c []).getD p 0 / 2 < rows.length := by
  decide

private theorem occurs : ∀ v : ℕ, v < rows.length → ∃ c : ℕ, c < rows.length ∧
    ∃ p : ℕ, p < (rows.getD c []).length ∧ (rows.getD c []).getD p 0 / 2 = v := by
  decide

private theorem minimal : ∀ k : ℕ, k < 22 → ∀ d : ℕ, d < 22 → d ≠ k → good (repair k).testBit d := by
  unfold good
  decide

private theorem mapped : ∀ c : ℕ, c < rows.length → ∃ d : ℕ, d < target.length ∧
    (rows.getD c []).map (fun l => 2 * (mapping (l / 2) / 2) +
      (mapping (l / 2) % 2 + l % 2) % 2) = target.getD d [] := by
  decide

end PEqualNP.Outside.L_lib_25890

theorem PEqualNP.Outside.L_lib_25890 : ∀ (Cl : List (List ℕ)),
  Cl = [[1, 3, 5], [7, 9, 11], [12, 15, 7], [17, 19, 1], [20, 8, 23], [24, 16, 2], [16, 27, 28], [30, 32, 6], [20, 24, 17], [20, 32, 31], [28, 35, 13], [29, 32, 35], [2, 7, 27], [1, 29, 4], [20, 10, 26], [35, 6, 19], [33, 23, 36], [22, 29, 30], [36, 22, 19], [21, 29, 31], [12, 36, 14], [2, 18, 31]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  let minl : List (List ℕ) → Prop := fun F =>
    ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
  let img : (ℕ → ℕ) → ℕ → ℕ := fun f l => 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2
  let onto : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f =>
    ∀ c : ℕ, c < Cp.length → ∃ d : ℕ, d < F.length ∧ (Cp.getD c []).map (img f) = F.getD d []
  let sq : List (List ℕ) → Prop := fun F =>
    (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
    (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)
  let fold : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f => sq Cp ∧ bad Cp ∧ minl Cp ∧ onto Cp F f
  ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 22 := by
  intro Cl hc
  subst Cl
  dsimp only
  refine ⟨PEqualNP.Outside.L_lib_25890.rows, PEqualNP.Outside.L_lib_25890.mapping, ⟨⟨PEqualNP.Outside.L_lib_25890.bounded, PEqualNP.Outside.L_lib_25890.occurs⟩, ?_, ?_, PEqualNP.Outside.L_lib_25890.mapped⟩, by decide⟩
  · rintro ⟨A, h⟩
    exact PEqualNP.Outside.L_lib_25890.impossible A h
  · intro c hc
    exact ⟨(PEqualNP.Outside.L_lib_25890.repair c).testBit, PEqualNP.Outside.L_lib_25890.minimal c hc⟩
