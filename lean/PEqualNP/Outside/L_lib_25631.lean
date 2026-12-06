import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25631

private def signal (b : Bool) : Fin 3 := if b then 1 else 2

private def other (b : Bool) : Fin 3 := if b then 2 else 1

private theorem diff (b : Bool) : other b ≠ signal b := by
  cases b <;> decide

private theorem nz (b : Bool) : other b ≠ 0 := by
  cases b <;> decide

private theorem snz (b : Bool) : signal b ≠ 0 := by
  cases b <;> decide

private def ev (M : ℕ) (w n : Bool) (i j : ℕ) : Fin 3 :=
  if i = M + 1 ∧ j < M then other w
  else if j = M + 1 ∧ i < M then other n else 0

private def od (K M : ℕ) (w e n s : Bool) (i j : ℕ) : Fin 3 :=
  if M ≤ i ∧ i ≤ M + 2 ∧ j ≤ M then signal w
  else if M ≤ j ∧ j ≤ M + 2 ∧ i ≤ M then signal n
  else if i = M + 1 ∧ j = K then signal e
  else if i = K ∧ j = M + 1 then signal s else 1

private def paint (K M : ℕ) (w e n s : Bool) (i j : ℕ) : Fin 3 :=
  if (i + j) % 2 = 0 then ev M w n i j else od K M w e n s i j

private theorem adjacent {K M i j a b : ℕ} {w e n s : Bool}
    (ha : (i = a ∧ (j + 1 = b ∨ b + 1 = j)) ∨ (j = b ∧ (i + 1 = a ∨ a + 1 = i)))
    (hb : (a + b) % 2 ≠ 0) :
    ev M w n i j ≠ od K M w e n s a b := by
  unfold ev
  split
  · have h : M ≤ a ∧ a ≤ M + 2 ∧ b ≤ M := by omega
    simpa [od, h] using diff w
  split
  · have h : M ≤ b ∧ b ≤ M + 2 ∧ a ≤ M := by omega
    have h' : ¬(M ≤ a ∧ a ≤ M + 2 ∧ b ≤ M) := by omega
    simpa [od, h, h'] using diff n
  unfold od
  repeat' split
  all_goals first | exact (snz _).symm | decide

private theorem edge {K M i j a b : ℕ} {w e n s : Bool}
    (ha : (i = a ∧ j + 1 = b) ∨ (j = b ∧ i + 1 = a)) :
    paint K M w e n s i j ≠ paint K M w e n s a b := by
  unfold paint
  split <;> split
  · omega
  · apply adjacent <;> omega
  · apply Ne.symm
    apply adjacent <;> omega
  · omega

private theorem diag {K M i j : ℕ} {w e n s : Bool} (hm : M % 2 = 0)
    (hwn : w ≠ n) (d : Fin 3)
    (hd : d.val = (if i = M ∧ j = M then 2 else if (i = M ∧ j < M) ∨ (j = M ∧ i < M)
      then (if (i + j) % 2 = 0 then 1 else 2) else 0)) :
    (d = 1 → paint K M w e n s i j ≠ paint K M w e n s (i + 1) (j + 1)) ∧
    (d = 2 → paint K M w e n s i (j + 1) ≠ paint K M w e n s (i + 1) j) := by
  split at hd
  · obtain ⟨rfl, rfl⟩ := ‹i = M ∧ j = M›
    constructor
    · intro h
      subst d
      contradiction
    · intro _
      have hh : signal n ≠ signal w := by cases n <;> cases w <;> first | decide | contradiction
      simpa [paint, od, show (j + (j + 1)) % 2 ≠ 0 by omega,
        show (j + 1 + j) % 2 ≠ 0 by omega] using hh
  split at hd
  · constructor <;> intro he <;> subst d <;> norm_num at hd
    all_goals
      rcases ‹(i = M ∧ j < M) ∨ (j = M ∧ i < M)› with hh | hh
      all_goals
        unfold paint ev
        repeat' first | split <;> try (exfalso; omega)
        first | exact (nz _).symm | exact nz _
  · constructor <;> intro h <;> subst d <;> contradiction

end PEqualNP.Outside.L_lib_25631

theorem PEqualNP.Outside.L_lib_25631 : ∀ (K M : ℕ) (pw pe pn ps : Bool) (d : ℕ → ℕ → Fin 3),
  K % 2 = 0 → M % 2 = 0 → 2 ≤ M → M + 4 ≤ K →
  (∀ i j : ℕ, i < K → j < K →
    (d i j).val =
      (if i = M ∧ j = M then 2
       else if (i = M ∧ j < M) ∨ (j = M ∧ i < M) then (if (i + j) % 2 = 0 then 1 else 2) else 0)) →
  pw ≠ pn →
  ∃ col : ℕ → ℕ → Fin 3,
    ((∀ i j : ℕ, i < (K + 1) → j + 1 < (K + 1) → col i j ≠ col i (j + 1)) ∧ (∀ i j : ℕ, i + 1 < (K + 1) → j < (K + 1) → col i j ≠ col (i + 1) j) ∧ (∀ i j : ℕ, i + 1 < (K + 1) → j + 1 < (K + 1) → (d i j = 1 → col i j ≠ col (i + 1) (j + 1)) ∧ (d i j = 2 → col i (j + 1) ≠ col (i + 1) j))) ∧
    (∀ i j : ℕ, i ≤ K → j ≤ K → (i = 0 ∨ i = K ∨ j = 0 ∨ j = K) →
        col i j = (if (i = M + 1 ∧ j = 0 ∧ pw = false) ∨ (i = M + 1 ∧ j = K ∧ pe = false) ∨ (i = 0 ∧ j = M + 1 ∧ pn = false) ∨ (i = K ∧ j = M + 1 ∧ ps = false) then 2 else if (i + j) % 2 = 0 then 0 else 1)) := by
  intro K M pw pe pn ps d hk hm hlo hhi hd hn
  refine ⟨L_lib_25631.paint K M pw pe pn ps, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i j _ _
    exact L_lib_25631.edge (Or.inl ⟨rfl, rfl⟩)
  · intro i j _ _
    exact L_lib_25631.edge (Or.inr ⟨rfl, rfl⟩)
  · intro i j hi hj
    exact L_lib_25631.diag hm hn _ (hd i j (by omega) (by omega))
  · intro i j hi hj hb
    unfold L_lib_25631.paint
    split
    · have ha : ¬(i = M + 1 ∧ j < M) := by omega
      have hc : ¬(j = M + 1 ∧ i < M) := by omega
      rw [ite_eq_right (by omega)]
      simp [L_lib_25631.ev, ha, hc]
    · unfold L_lib_25631.od L_lib_25631.signal
      split
      · have h : i = M + 1 ∧ j = 0 := by omega
        cases pw <;> simp [h.1, h.2]
        omega
      split
      · have h : i = 0 ∧ j = M + 1 := by omega
        cases pn <;> simp [h.1, h.2]
        omega
      split
      · rename_i h
        cases pe <;> simp [h.1, h.2]
        omega
      split
      · rename_i h
        cases ps <;> simp [h.1, h.2]
        omega
      · rw [ite_eq_right (by omega)]
