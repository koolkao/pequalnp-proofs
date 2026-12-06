import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28380

def Adj (E : List (ℕ × ℕ)) (x y : ℕ) : Prop :=
  (x, y) ∈ E ∨ (y, x) ∈ E

def wind (x y : ℤ) : ℤ :=
  if y - x = 2 then 1 else if x - y = 2 then -1 else 0

theorem wind_symm (x y : ℤ) : wind y x = -wind x y := by
  unfold wind
  split_ifs <;> omega

theorem wind_step (a b : Fin 3) (h : a ≠ b) :
    3 * wind a.val b.val - b.val + a.val = 1 ∨
    3 * wind a.val b.val - b.val + a.val = -1 := by
  have hab : a.val ≠ b.val := fun e => h (Fin.ext e)
  have ha := a.isLt
  have hb := b.isLt
  unfold wind
  split_ifs <;> omega

def total (w : ℕ → ℕ → ℤ) (n : ℕ) (p : ℕ → ℕ) : ℤ :=
  ∑ i ∈ Finset.range n, w (p i) (p (i+1))

theorem forwardSum (c : ℕ → Fin 3) (p : ℕ → ℕ) (n : ℕ)
    (h : ∀ i < n, c (p i) ≠ c (p (i+1))) :
    let z := 3 * total (fun a b => wind (c a).val (c b).val) n p -
      (c (p n)).val + (c (p 0)).val
    2 ∣ z - (n : ℤ) ∧ z ≤ (n : ℤ) ∧ -(n : ℤ) ≤ z := by
  dsimp only
  induction n with
  | zero => simp [total]
  | succ n ih =>
    obtain ⟨hp, hle, hge⟩ := ih (fun i hi => h i (by omega))
    have hs := wind_step _ _ (h n (by omega))
    simp only [total, Finset.sum_range_succ, Nat.cast_succ] at *
    rcases hs with hs | hs <;> omega

def Path (A : ℕ → ℕ → Prop) (w : ℕ → ℕ → ℤ) (a b : ℕ) (z : ℤ) : Prop :=
  ∃ n p, p 0 = a ∧ p n = b ∧ (∀ i < n, A (p i) (p (i+1))) ∧ total w n p = z

theorem stay (A w a) : Path A w a a 0 := by
  exact ⟨0, fun _ => a, rfl, rfl, by simp, by simp [total]⟩

theorem single {A w a b} (h : A a b) : Path A w a b (w a b) := by
  refine ⟨1, fun i => if i = 0 then a else b, by simp, by simp, ?_, ?_⟩
  · intro i hi
    have : i = 0 := by omega
    simpa [this] using h
  · simp [total]

theorem join {A w a b c z t} (h : Path A w a b z) (k : Path A w b c t) :
    Path A w a c (z+t) := by
  obtain ⟨n,p,hp,hb,ha,rfl⟩ := h
  obtain ⟨m,q,hq,hc,hd,rfl⟩ := k
  let f := fun i => if i < n then p i else q (i-n)
  have leftEq (i : ℕ) (hi : i ≤ n) : f i = p i := by
    by_cases hh : i < n
    · simp [f, hh]
    · have : i = n := by omega
      simp [this, f, hq, hb]
  have rightEq (i : ℕ) : f (n+i) = q i := by simp [f]
  refine ⟨n+m, f, (leftEq 0 (by omega)).trans hp, (rightEq m).trans hc, ?_, ?_⟩
  · intro i hi
    by_cases hh : i < n
    · rw [leftEq i (by omega), leftEq (i+1) (by omega)]
      exact ha i hh
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ i by omega)
      rw [rightEq, Nat.add_assoc, rightEq]
      exact hd j (by omega)
  · unfold total
    rw [Finset.sum_range_add]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      have hh := Finset.mem_range.mp hi
      rw [leftEq i (by omega), leftEq (i+1) (by omega)]
    · simp only [Nat.add_assoc, rightEq]

def compSet (A : ℕ → ℕ → Prop) (w : ℕ → ℕ → ℤ) (a : ℕ) : Set ℕ :=
  {b | (∃ z, Path A w b a z) ∧ ∃ t, Path A w a b t}

theorem compMove {A w a b} (hab : A a b) (hba : A b a) :
    compSet A w a = compSet A w b := by
  have move {x y : ℕ} (h : A x y) (k : A y x) :
      compSet A w x ⊆ compSet A w y := by
    rintro r ⟨⟨z,hz⟩,⟨t,ht⟩⟩
    exact ⟨⟨_, join hz (single h)⟩, ⟨_, join (single k) ht⟩⟩
  exact Set.Subset.antisymm (move hab hba) (move hba hab)

theorem costSum (g : ℕ → ℕ → ℤ) (n p) :
    total (fun a b => 1 + 3 * g a b) n p = (n : ℤ) + 3 * total g n p := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    simp only [total, Finset.sum_range_succ, Nat.cast_succ] at *
    omega

theorem potential {A : ℕ → ℕ → Prop} {w : ℕ → ℕ → ℤ}
    (closed : ∀ r z, Path A w r r z → 0 ≤ z ∧ 2 ∣ z) :
    ∃ d : ℕ → ℤ, ∀ a b, A a b → A b a →
      d b ≤ d a + w a b ∧ 2 ∣ d a + w a b - d b := by
  classical
  let r := fun a => sInf (compSet A w a)
  have hr (a) : r a ∈ compSet A w a := by
    apply Nat.sInf_mem
    exact ⟨a, ⟨0, stay A w a⟩, ⟨0, stay A w a⟩⟩
  have minimum (a) : ∃ z, Path A w (r a) a z ∧
      ∀ t, Path A w (r a) a t → z ≤ t := by
    obtain ⟨hin, t, ht⟩ := hr a
    apply Int.exists_least_of_bdd _ hin
    refine ⟨-t, fun z hz => ?_⟩
    have hn := (closed _ _ (join hz ht)).1
    omega
  choose d hd hmin using minimum
  refine ⟨d, fun a b hab hba => ?_⟩
  have he : r a = r b := congrArg sInf (compMove (w := w) hab hba)
  have hw := join (hd a) (single (w := w) hab)
  rw [he] at hw
  obtain ⟨_, t, ht⟩ := hr b
  have h₁ := (closed _ _ (join hw ht)).2
  have h₂ := (closed _ _ (join (hd b) ht)).2
  exact ⟨hmin b _ hw, by omega⟩

end PEqualNP.Outside.L_lib_28380

theorem PEqualNP.Outside.L_lib_28380 : ∀ (E : List (ℕ × ℕ)),
  (∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) ↔
  ∃ g : ℕ → ℕ → ℤ,
    (∀ e ∈ E, g e.2 e.1 = - g e.1 e.2) ∧
    ∀ (n : ℕ) (p : ℕ → ℕ), p n = p 0 →
      (∀ i : ℕ, i < n → ((p i, p (i + 1)) ∈ E ∨ (p (i + 1), p i) ∈ E)) →
      ((2 : ℤ) ∣ Finset.sum (Finset.range n) (fun i => g (p i) (p (i + 1))) - (n : ℤ)) ∧
      3 * Finset.sum (Finset.range n) (fun i => g (p i) (p (i + 1))) ≤ (n : ℤ) ∧
      -(n : ℤ) ≤ 3 * Finset.sum (Finset.range n) (fun i => g (p i) (p (i + 1))) := by
  classical
  intro E
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun a b => PEqualNP.Outside.L_lib_28380.wind (c a).val (c b).val,
      fun e _ => PEqualNP.Outside.L_lib_28380.wind_symm _ _, ?_⟩
    intro n p hp ha
    have h := PEqualNP.Outside.L_lib_28380.forwardSum c p n (by
      intro i hi
      rcases ha i hi with hh | hh
      · exact hc _ hh
      · exact (hc _ hh).symm)
    simp only [PEqualNP.Outside.L_lib_28380.total, hp, sub_add_cancel] at h
    obtain ⟨⟨k, hk⟩, hle, hge⟩ := h
    refine ⟨⟨k - ∑ i ∈ Finset.range n, PEqualNP.Outside.L_lib_28380.wind
      (c (p i)).val (c (p (i+1))).val, by dsimp only; omega⟩, hle, hge⟩
  · rintro ⟨g, hg, hwalk⟩
    let w := fun a b => 1 + 3 * g a b
    have closed (r z) (h : PEqualNP.Outside.L_lib_28380.Path
        (PEqualNP.Outside.L_lib_28380.Adj E) w r r z) : 0 ≤ z ∧ 2 ∣ z := by
      obtain ⟨n,p,h₀,h₁,ha,rfl⟩ := h
      obtain ⟨hpar, _, hlo⟩ := hwalk n p (h₁.trans h₀.symm) ha
      change 0 ≤ PEqualNP.Outside.L_lib_28380.total (fun a b => 1 + 3 * g a b) n p ∧ _
      rw [show w = (fun a b => 1 + 3 * g a b) from rfl,
        PEqualNP.Outside.L_lib_28380.costSum]
      unfold PEqualNP.Outside.L_lib_28380.total
      omega
    obtain ⟨d, hd⟩ := PEqualNP.Outside.L_lib_28380.potential closed
    let c := fun a => (⟨(d a % 3).toNat, by omega⟩ : Fin 3)
    refine ⟨c, ?_⟩
    rintro ⟨a,b⟩ he eq
    have h₁ := hd a b (Or.inl he) (Or.inr he)
    have h₂ := (hd b a (Or.inr he) (Or.inl he)).1
    have hs : g b a = -g a b := hg (a,b) he
    dsimp [w] at h₁ h₂
    have hm : (d a % 3).toNat = (d b % 3).toNat := congrArg Fin.val eq
    omega
