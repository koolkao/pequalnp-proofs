import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25640

def diag (n i j : ℕ) : ℕ :=
  if i = 0 then 2 else if j = 0 then 1 else if i + 2 = n then 2 else 0

def Good (n : ℕ) (e : ℕ → ℕ → ℕ) (c : ℕ → ℕ → Fin 3) : Prop :=
  (∀ i j, i < n → j + 1 < n → c i j ≠ c i (j+1)) ∧
  (∀ i j, i + 1 < n → j < n → c i j ≠ c (i+1) j) ∧
  (∀ i j, i + 1 < n → j + 1 < n →
    (e i j = 1 → c i j ≠ c (i+1) (j+1)) ∧
    (e i j = 2 → c i (j+1) ≠ c (i+1) j))

def step (p q x y : Fin 3) : ℕ := if (q = p+1 ↔ y = x+1) then 1 else 0

theorem square : ∀ p q x y z w : Fin 3, x ≠ y → x ≠ z → y ≠ w → z ≠ w →
  let s := step p q
  s x y + s y w = s x z + s z w ∧
  (x ≠ w → s x y = s z w ∧ s x z = s y w ∧ s x y = s x z) ∧
  (y ≠ z → s x y = s z w ∧ s x z = s y w ∧ s x y + s x z = 1) := by
  decide

theorem flat (f : ℕ → ℕ) (m : ℕ) (hf : ∀ j < m, f j = f (j+1)) :
    ∀ j ≤ m, f j = f 0 := by
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih => exact (hf j (by omega)).symm.trans (ih (by omega))

def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => total f j + f (j+1)

theorem total_const (f : ℕ → ℕ) (v m : ℕ) (h : ∀ j, 1 ≤ j → j ≤ m → f j = v) :
    total f m = m * v := by
  induction m with
  | zero => simp [total]
  | succ m ih =>
    rw [total, ih (fun j hj h' => h j hj (by omega)), h _ (by omega) (by omega), Nat.succ_mul]

theorem impossible (k : ℕ) (c : ℕ → ℕ → Fin 3) (hc : Good (k+3) (diag (k+3)) c) : False := by
  let s := step (c 0 0) (c 0 1)
  let h := fun i j => s (c i j) (c i (j+1))
  let v := fun i j => s (c i j) (c (i+1) j)
  have law (i j : ℕ) (hi : i ≤ k+1) (hj : j ≤ k+1) :
      h i j + v i (j+1) = v i j + h (i+1) j ∧
      (diag (k+3) i j = 1 → h i j = h (i+1) j ∧ v i j = v i (j+1) ∧ h i j = v i j) ∧
      (diag (k+3) i j = 2 → h i j = h (i+1) j ∧ v i j = v i (j+1) ∧ h i j + v i j = 1) := by
    have t := square (c 0 0) (c 0 1) (c i j) (c i (j+1)) (c (i+1) j) (c (i+1) (j+1))
      (hc.1 _ _ (by omega) (by omega)) (hc.2.1 _ _ (by omega) (by omega))
      (hc.2.1 _ _ (by omega) (by omega)) (hc.1 _ _ (by omega) (by omega))
    have d := hc.2.2 i j (by omega) (by omega)
    exact ⟨t.1, fun e => t.2.1 (d.1 e), fun e => t.2.2 (d.2 e)⟩
  have top (j : ℕ) (hj : j ≤ k+1) := (law 0 j (by omega) hj).2.2 (by simp [diag])
  have leftSide (i : ℕ) (hi : i ≤ k+1) (hp : i ≠ 0) :=
    (law i 0 hi (by omega)).2.1 (by simp [diag, hp])
  have bottom (j : ℕ) (hj : j ≤ k+1) (hp : j ≠ 0) :=
    (law (k+1) j (by omega) hj).2.2 (by simp [diag, hp])
  have h00 : h 0 0 = 1 := by simp [h, s, step]
  have vt := flat (v 0) (k+2) (fun j hj => (top j (by omega)).2.1)
  have th (j : ℕ) (hj : j ≤ k+1) : h 1 j = 1 := by
    rw [← (top j hj).1]
    have e := (top j hj).2.2
    rw [vt j (by omega)] at e
    have z := (top 0 (by omega)).2.2
    rw [h00] at z
    omega
  have hl := flat (fun i => h i 0) (k+2) (by
    intro i hi
    by_cases hz : i = 0
    · subst i
      exact (top 0 (by omega)).1
    · exact (leftSide i (by omega) hz).1)
  have bl := leftSide (k+1) (by omega) (by omega)
  have vb := flat (v (k+1)) (k+2) (by
    intro j hj
    by_cases hz : j = 0
    · subst j
      exact bl.2.1
    · exact (bottom j (by omega) hz).2.1)
  have bh (j : ℕ) (hj : j ≤ k+1) (hp : 1 ≤ j) : h (k+1) j = 0 := by
    have he : h (k+1) 0 = h 0 0 := hl _ (by omega)
    have := vb j (by omega)
    have := bottom j hj (by omega)
    omega
  have strip (i m : ℕ) (hi : i ≤ k+1) (hm : m ≤ k+1) :
      total (h i) m + v i (m+1) = v i 1 + total (h (i+1)) m := by
    induction m with
    | zero => simp [total]
    | succ m ih =>
      have := ih (by omega)
      have := (law i (m+1) hi hm).1
      simp only [total]
      omega
  have bound (t : ℕ) (ht : t ≤ k) :
      total (h 1) (k+1) ≤ total (h (t+1)) (k+1) + t := by
    induction t with
    | zero => simp
    | succ t ih =>
      have := ih (by omega)
      have := strip (t+1) (k+1) (by omega) (by omega)
      have hv : v (t+1) 1 ≤ 1 := by simp [v, s, step]; split <;> omega
      omega
  have hb := bound k (by omega)
  rw [total_const _ 1 _ (fun j _ hj => th j hj), total_const _ 0 _ (fun j hp hj => bh j hj hp)] at hb
  simp at hb

def cut (n a b i j : ℕ) : ℕ := if i = a ∧ j = b then 0 else diag n i j

def Inc (x y : ℕ) := x ≤ y ∧ y ≤ x+1

theorem realize (n a b : ℕ) (f : ℕ → ℕ → ℕ)
    (hh : ∀ i j, Inc (f i j) (f i (j+1)))
    (hv : ∀ i j, Inc (f i j) (f (i+1) j))
    (ht : ∀ j, j+1 < n → ¬ (0 = a ∧ j = b) → f 0 (j+1) ≠ f 1 j)
    (hl : ∀ i, i+1 < n → i ≠ 0 → ¬ (i = a ∧ 0 = b) →
      f (i+1) 1 = f i 0 ∨ f (i+1) 1 = f i 0 + 2)
    (hb : ∀ i j, i+2 = n → j ≠ 0 → j+1 < n → ¬ (i = a ∧ j = b) →
      f i (j+1) ≠ f (i+1) j) :
    ∃ c, Good n (cut n a b) c := by
  let c (i j : ℕ) : Fin 3 := ⟨(f i j + i + j) % 3, by omega⟩
  have eqv (i j u w : ℕ) (e : c i j = c u w) :
      (f i j + i + j) % 3 = (f u w + u + w) % 3 := congrArg Fin.val e
  have anti (i j : ℕ) (hd : f i (j+1) ≠ f (i+1) j) : c i (j+1) ≠ c (i+1) j := by
    intro he
    have E := eqv _ _ _ _ he
    obtain ⟨x,y⟩ := hh i j
    obtain ⟨z,w⟩ := hv i j
    omega
  refine ⟨c, ?_, ?_, ?_⟩
  · intro i j _ _ he
    have E := eqv _ _ _ _ he
    obtain ⟨x,y⟩ := hh i j
    omega
  · intro i j _ _ he
    have E := eqv _ _ _ _ he
    obtain ⟨x,y⟩ := hv i j
    omega
  · intro i j hi hj
    by_cases hd : i = a ∧ j = b
    · simp [cut, hd]
    simp only [cut, hd, ↓reduceIte]
    by_cases iz : i = 0
    · subst i
      simpa [diag] using anti 0 j (ht j hj hd)
    by_cases jz : j = 0
    · subst j
      simp [diag, iz]
      intro he
      have E := eqv _ _ _ _ he
      have H := hl i hi iz hd
      omega
    by_cases ib : i+2 = n
    · simpa [diag, iz, jz, ib] using anti i j (hb i j ib jz hj hd)
    · simp [diag, iz, jz, ib]

def side (a i j : ℕ) := min (i-1) (a-1) + j + (if j = 0 ∧ a < i then 1 else 0)

theorem deleteSide (n a : ℕ) (ha : a+1 < n) :
    ∃ c, Good n (cut n a 0) c := by
  apply realize n a 0 (side a)
  · intro i j
    unfold side Inc
    split_ifs <;> first | omega | tauto
  · intro i j
    unfold side Inc
    split_ifs <;> omega
  · intro j hj hd
    unfold side
    split_ifs <;> omega
  · intro i hi iz hd
    unfold side
    split_ifs <;> first | omega | tauto
  · intro i j hi jz hj hd
    unfold side
    split_ifs <;> omega

def upper (a b j : ℕ) := if a = 0 ∧ b < j then j-1 else j

def lower (a b j : ℕ) := min j 1 + (if a ≠ 0 ∧ b < j then 1 else 0)

def frame (a b i j : ℕ) := max ((i-1) + lower a b j) (upper a b j)

theorem deleteAcross (n a b : ℕ) (hn : 3 ≤ n) (hb : b+1 < n) (bz : b ≠ 0)
    (ha : a = 0 ∨ a+2 = n) : ∃ c, Good n (cut n a b) c := by
  have ui (j : ℕ) : Inc (upper a b j) (upper a b (j+1)) := by
    unfold upper Inc
    split_ifs <;> omega
  have li (j : ℕ) : Inc (lower a b j) (lower a b (j+1)) := by
    unfold lower Inc
    split_ifs <;> omega
  have topRow (i j : ℕ) (hi : i ≤ 1) : frame a b i j = upper a b j := by
    unfold frame upper lower
    split_ifs <;> omega
  have bottomRow (i j : ℕ) (hi : n ≤ i+2) (hj : j < n) :
      frame a b i j = i-1 + lower a b j := by
    unfold frame upper lower
    split_ifs <;> omega
  have leftCols (i j : ℕ) (hj : j ≤ 1) : frame a b i j = i-1+j := by
    unfold frame upper lower
    split_ifs <;> omega
  apply realize n a b (frame a b)
  · intro i j
    obtain ⟨u,w⟩ := ui j
    obtain ⟨v,z⟩ := li j
    unfold frame Inc
    omega
  · intro i j
    unfold frame Inc
    omega
  · intro j hj hd
    rw [topRow _ _ (by omega), topRow _ _ (by omega)]
    unfold upper
    split_ifs <;> omega
  · intro i hi iz hd
    rw [leftCols _ _ (by omega), leftCols _ _ (by omega)]
    omega
  · intro i j hi jz hj hd
    rw [bottomRow _ _ (by omega) hj, bottomRow _ _ (by omega) (by omega)]
    unfold lower
    split_ifs <;> omega

end PEqualNP.Outside.L_lib_25640

theorem PEqualNP.Outside.L_lib_25640 : ∀ n : ℕ, 3 ≤ n →
  let d : ℕ → ℕ → ℕ := fun i j => if i = 0 then 2 else if j = 0 then 1 else if i + 2 = n then 2 else 0
  let ok : (ℕ → ℕ → ℕ) → (ℕ → ℕ → Fin 3) → Prop := fun e col =>
    (∀ i j : ℕ, i < n → j + 1 < n → col i j ≠ col i (j + 1)) ∧
    (∀ i j : ℕ, i + 1 < n → j < n → col i j ≠ col (i + 1) j) ∧
    (∀ i j : ℕ, i + 1 < n → j + 1 < n →
      (e i j = 1 → col i j ≠ col (i + 1) (j + 1)) ∧
      (e i j = 2 → col i (j + 1) ≠ col (i + 1) j))
  (¬ ∃ col : ℕ → ℕ → Fin 3, ok d col) ∧
  (∀ a b : ℕ, a + 1 < n → b + 1 < n → d a b ≠ 0 →
    ∃ col : ℕ → ℕ → Fin 3, ok (fun i j => if i = a ∧ j = b then 0 else d i j) col) := by
  intro n hn
  change (¬ ∃ c, PEqualNP.Outside.L_lib_25640.Good n (PEqualNP.Outside.L_lib_25640.diag n) c) ∧
    (∀ a b, a+1 < n → b+1 < n → PEqualNP.Outside.L_lib_25640.diag n a b ≠ 0 →
      ∃ c, PEqualNP.Outside.L_lib_25640.Good n (PEqualNP.Outside.L_lib_25640.cut n a b) c)
  constructor
  · intro ⟨c, hc⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = k+3 := ⟨n-3, by omega⟩
    exact PEqualNP.Outside.L_lib_25640.impossible k c hc
  · intro a b ha hb hd
    by_cases hz : b = 0
    · subst b
      exact PEqualNP.Outside.L_lib_25640.deleteSide n a ha
    apply PEqualNP.Outside.L_lib_25640.deleteAcross n a b hn hb hz
    unfold PEqualNP.Outside.L_lib_25640.diag at hd
    split_ifs at hd <;> omega
