import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25791

private theorem square : ∀ w x y z : Fin 3, w ≠ x → w ≠ y → x ≠ z → y ≠ z →
    x = y ∨ w = z := by decide

private theorem evenAround : ∀ c n w s e : Fin 3,
    c ≠ n → c ≠ w → c ≠ s → c ≠ e →
    ((if n = w then 1 else 0) + (if e = s then 1 else 0) +
     (if n = e then 1 else 0) + (if w = s then 1 else 0)) % 2 = 0 := by decide

private def top (m a : ℕ → ℕ → Bool) : ℕ → Bool
  | 0 => false
  | j + 1 => (top m a j ^^ a 0 j) ^^ !(m 0 (j + 1))

private def horiz (m a : ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, j => top m a j
  | i + 1, j => (horiz m a i j ^^ !(m i j)) ^^ a i j

private def vert (m a : ℕ → ℕ → Bool) (i : ℕ) : ℕ → Bool
  | 0 => horiz m a i 0 ^^ !(m i 0)
  | j + 1 => horiz m a i j ^^ a i j

private theorem nextBit : ∀ h k m n a b p q : Bool,
    (h ^^ a) = (k ^^ !n) →
    ((if m = true then 1 else 0) + (if p = true then 1 else 0) +
      (if b = true then 1 else 0) + (if q = true then 1 else 0)) % 2 = 0 →
    (((h ^^ !m) ^^ a) ^^ q) = (((k ^^ !n) ^^ b) ^^ !p) := by decide

private theorem aligned (R C : ℕ) (m a : ℕ → ℕ → Bool)
    (par : ∀ i j, i + 2 < R → j + 2 < C →
      ((if m i j = true then 1 else 0) + (if m (i + 1) (j + 1) = true then 1 else 0) +
       (if a i (j + 1) = true then 1 else 0) + (if a (i + 1) j = true then 1 else 0)) % 2 = 0)
    (i j : ℕ) (hi : i + 1 < R) (hj : j + 1 < C) :
    vert m a i j = (horiz m a i j ^^ !(m i j)) := by
  cases j with
  | zero => rfl
  | succ j =>
    induction i with
    | zero =>
      change _ = (((top m a j ^^ a 0 j) ^^ !(m 0 (j + 1))) ^^ !(m 0 (j + 1)))
      simp [vert, horiz]
    | succ i ih =>
      exact nextBit _ _ _ _ _ _ _ _ (ih (by omega)) (par i j hi hj)

private def step (x : Fin 3) (b : Bool) : Fin 3 := x + (if b then 1 else 2)

private theorem stepNe : ∀ x b, x ≠ step x b := by decide

private theorem commute : ∀ (x : Fin 3) (h m a : Bool), (m = true ∨ a = true) →
    step (step x (h ^^ !m)) ((h ^^ !m) ^^ a) = step (step x h) (h ^^ a) := by decide

private theorem mainNe : ∀ x h, x ≠ step (step x h) (h ^^ false) := by decide

private theorem antiNe : ∀ x h, step x h ≠ step x (h ^^ !false) := by decide

private def firstCol (v : ℕ → ℕ → Bool) : ℕ → Fin 3
  | 0 => 0
  | i + 1 => step (firstCol v i) (v i 0)

private def grid (h v : ℕ → ℕ → Bool) (i : ℕ) : ℕ → Fin 3
  | 0 => firstCol v i
  | j + 1 => step (grid h v i j) (h i j)

private theorem coloring : ∀ (R C : ℕ) (d : ℕ → ℕ → Fin 3),
  ((∃ col : ℕ → ℕ → Fin 3,
      (∀ i j : ℕ, i < R → j + 1 < C → col i j ≠ col i (j + 1)) ∧
      (∀ i j : ℕ, i + 1 < R → j < C → col i j ≠ col (i + 1) j) ∧
      (∀ i j : ℕ, i + 1 < R → j + 1 < C →
        (d i j = 1 → col i j ≠ col (i + 1) (j + 1)) ∧
        (d i j = 2 → col i (j + 1) ≠ col (i + 1) j))) ↔
   (∃ mm aa : ℕ → ℕ → Bool,
      (∀ i j : ℕ, i + 1 < R → j + 1 < C →
        (mm i j = true ∨ aa i j = true) ∧ (d i j = 1 → aa i j = false) ∧ (d i j = 2 → mm i j = false)) ∧
      (∀ i j : ℕ, i + 2 < R → j + 2 < C →
        ((if mm i j = true then 1 else 0) + (if mm (i + 1) (j + 1) = true then 1 else 0) +
         (if aa i (j + 1) = true then 1 else 0) + (if aa (i + 1) j = true then 1 else 0)) % 2 = 0))) := by
  intro R C d
  constructor
  · rintro ⟨c, hh, hv, hd⟩
    refine ⟨fun i j => decide (c i (j + 1) = c (i + 1) j),
      fun i j => decide (c i j = c (i + 1) (j + 1)), ?_, ?_⟩
    · intro i j hi hj
      simpa using And.intro
        (square _ _ _ _ (hh i j (by omega) hj) (hv i j hi (by omega))
          (hv i (j + 1) hi hj) (hh (i + 1) j hi hj)) (hd i j hi hj)
    · intro i j hi hj
      simpa [eq_comm] using evenAround (c (i + 1) (j + 1))
        (c i (j + 1)) (c (i + 1) j) (c (i + 2) (j + 1)) (c (i + 1) (j + 2))
        (hv i (j + 1) (by omega) (by omega)).symm
        (hh (i + 1) j (by omega) (by omega)).symm
        (hv (i + 1) (j + 1) hi (by omega)) (hh (i + 1) (j + 1) (by omega) hj)
  · rintro ⟨m, a, cell, par⟩
    let h := horiz m a
    let v := vert m a
    let c := grid h v
    have H (i j : ℕ) : c i (j + 1) = step (c i j) (h i j) := rfl
    have A (i j : ℕ) (hi : i + 1 < R) (hj : j + 1 < C) :
        v i j = (h i j ^^ !(m i j)) := aligned R C m a par i j hi hj
    have V (i j : ℕ) (hi : i + 1 < R) (hj : j < C) :
        c (i + 1) j = step (c i j) (v i j) := by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [H, ih (by omega), H, A i j hi hj]
        exact commute _ _ _ _ (cell i j hi hj).1
    refine ⟨c, ?_, ?_, ?_⟩
    · intro i j _ _
      rw [H]
      exact stepNe _ _
    · intro i j hi hj
      rw [V i j hi hj]
      exact stepNe _ _
    · intro i j hi hj
      constructor
      · intro hd
        rw [V i (j + 1) hi hj, H]
        change _ ≠ step _ (h i j ^^ a i j)
        rw [(cell i j hi hj).2.1 hd]
        exact mainNe _ _
      · intro hd
        rw [H, V i j hi (by omega), A i j hi hj, (cell i j hi hj).2.2 hd]
        exact antiNe _ _

private abbrev Mask := ℕ → ℕ → ℕ → Bool

private def Sol (C : ℕ) (d : ℕ → ℕ → Fin 3) (T : Mask) : Prop :=
  ∃ m a : ℕ → ℕ → Bool,
      (∀ i j : ℕ, i + 1 < 4 → j + 1 < C →
         (d i j = 1 → m i j = true ∧ a i j = false) ∧
         (d i j = 2 → m i j = false ∧ a i j = true) ∧
         (d i j = 0 →
            (T i j 0 = true ∧ m i j = true ∧ a i j = false) ∨
            (T i j 1 = true ∧ m i j = false ∧ a i j = true) ∨
            (T i j 2 = true ∧ m i j = true ∧ a i j = true) ∨
            (T i j 0 = true ∧ T i j 1 = true ∧ T i j 2 = true ∧ m i j = false ∧ a i j = false))) ∧
      (∀ i j : ℕ, i + 2 < 4 → j + 2 < C → (m i j != m (i + 1) (j + 1)) = (a i (j + 1) != a (i + 1) j))

private def Color (C : ℕ) (d : ℕ → ℕ → Fin 3) : Prop :=
  (∃ col : ℕ → ℕ → Fin 3,
        ((∀ i j : ℕ, i < 4 → j + 1 < C → col i j ≠ col i (j + 1)) ∧ (∀ i j : ℕ, i + 1 < 4 → j < C → col i j ≠ col (i + 1) j) ∧ (∀ i j : ℕ, i + 1 < 4 → j + 1 < C → (d i j = 1 → col i j ≠ col (i + 1) (j + 1)) ∧ (d i j = 2 → col i (j + 1) ≠ col (i + 1) j))))

private def Pin (T : Mask) (i j t : ℕ) : Mask :=
  fun u v s => if u = i ∧ v = j then decide (s = t) else T u v s

private def Active (C : ℕ) (d : ℕ → ℕ → Fin 3) (i j : ℕ) : Prop :=
  i + 1 < 4 ∧ j + 1 < C ∧ d i j = 0

private def Next (C : ℕ) (d : ℕ → ℕ → Fin 3) (P : Mask → Prop) (T : Mask) : Prop :=
  ∃ U : Mask, (∀ i j t, U i j t = true → T i j t = true) ∧
    (∀ i j, i + 1 < 4 → j + 1 < C → d i j = 0 →
      U i j 0 = true ∨ U i j 1 = true ∨ U i j 2 = true) ∧ Sol C d U ∧
    (∀ i j t, i + 1 < 4 → j + 1 < C → t < 3 → d i j = 0 → U i j t = true →
      P (Pin U i j t))

private theorem parity : ∀ m p a b : Bool,
    ((if m = true then 1 else 0) + (if p = true then 1 else 0) +
      (if a = true then 1 else 0) + (if b = true then 1 else 0)) % 2 = 0 ↔
      (m != p) = (a != b) := by decide

private theorem forward {C d} (h : Color C d) (L : ℕ → Mask → Prop)
    (base : ∀ T, L 0 T ↔ Sol C d T) (succ : ∀ k T, L (k+1) T ↔ Next C d (L k) T) :
    L 2 (fun _ _ _ => true) := by
  obtain ⟨m, a, cell, par⟩ := (coloring 4 C d).mp h
  let tag (i j : ℕ) : ℕ := if m i j then (if a i j then 2 else 0) else 1
  let U : Mask := fun i j t => decide (t = tag i j)
  have hu : Sol C d U := by
    refine ⟨m, a, ?_, fun i j hi hj => (parity ..).mp (par i j hi hj)⟩
    intro i j hi hj
    have aux : ∀ (z : Fin 3) (b c : Bool),
        ((b = true ∨ c = true) ∧ (z = 1 → c = false) ∧ (z = 2 → b = false)) →
         (z = 1 → b = true ∧ c = false) ∧
         (z = 2 → b = false ∧ c = true) ∧
         (z = 0 →
            (decide (0 = (if b then (if c then 2 else 0) else 1 : ℕ)) = true ∧ b = true ∧ c = false) ∨
            (decide (1 = (if b then (if c then 2 else 0) else 1 : ℕ)) = true ∧ b = false ∧ c = true) ∨
            (decide (2 = (if b then (if c then 2 else 0) else 1 : ℕ)) = true ∧ b = true ∧ c = true) ∨
            (decide (0 = (if b then (if c then 2 else 0) else 1 : ℕ)) = true ∧ decide (1 = (if b then (if c then 2 else 0) else 1 : ℕ)) = true ∧ decide (2 = (if b then (if c then 2 else 0) else 1 : ℕ)) = true ∧ b = false ∧ c = false)) := by decide
    exact aux _ _ _ (cell i j hi hj)
  have hit (i j : ℕ) : U i j 0 = true ∨ U i j 1 = true ∨ U i j 2 = true := by
    cases hm : m i j <;> cases ha : a i j <;> simp [U, tag, hm, ha]
  have pin (i j t : ℕ) (h : U i j t = true) : Pin U i j t = U := by
    have eq : t = tag i j := of_decide_eq_true h
    funext u v s
    by_cases hh : u = i ∧ v = j
    · obtain ⟨rfl,rfl⟩ := hh
      simp [Pin, U, eq]
    · simp [Pin, hh]
  have allk (k : ℕ) : L k U := by
    induction k with
    | zero => exact (base _).mpr hu
    | succ k ih =>
      apply (succ _ _).mpr
      exact ⟨U, fun _ _ _ h => h, fun i j _ _ _ => hit i j, hu,
        fun i j t _ _ _ _ h => by rw [pin i j t h]; exact ih⟩
  apply (succ 1 _).mpr
  exact ⟨U, fun _ _ _ _ => rfl, fun i j _ _ _ => hit i j, hu,
    fun i j t _ _ _ _ h => by rw [pin i j t h]; exact allk 1⟩


private abbrev Rule := Nat × Nat

private def Hit (w : Nat → Prop) (u : Nat) := ∃ i, w i ∧ u.testBit i = true

private def Holds (w : Nat → Prop) (c : Rule) := Hit w c.1 → Hit w c.2

private def trim (u : Nat) (c : Rule) :=
  if u &&& c.2 = 0 then u ^^^ (u &&& c.1) else u

private def Bounded (w : Nat → Prop) (u : Nat) := ∀ i, w i → u.testBit i = true

private theorem disjBits {u v : Nat} (h : u &&& v = 0) (i : Nat) :
    u.testBit i = true → v.testBit i = false := by
  have e := congrArg (fun n : Nat => n.testBit i) h
  simpa [Nat.testBit_and] using e

private theorem trimBound {w u c} (hu : Bounded w u) (hc : Holds w c) :
    Bounded w (trim u c) := by
  intro i hi
  have a := hu i hi
  unfold trim
  split
  next he =>
    have b : c.1.testBit i = false := by
      cases hb : c.1.testBit i
      · rfl
      · obtain ⟨j,hj,hb'⟩ := hc ⟨i,hi,hb⟩
        rw [disjBits he j (hu j hj)] at hb'
        contradiction
    simp [Nat.testBit_xor, Nat.testBit_and, a, b]
  next => exact a

private theorem sweepBound {w u} (cs : List Rule) (hu : Bounded w u)
    (hc : ∀ c ∈ cs, Holds w c) : Bounded w (cs.foldl trim u) := by
  induction cs generalizing u with
  | nil => exact hu
  | cons c cs ih =>
    exact ih (trimBound hu (hc _ (by simp))) (fun d hd => hc _ (by simp [hd]))

private def passes (u : Nat) (cs : List Rule) (c : Rule) : Bool :=
  let v := u ^^^ (u &&& c.2)
  if v &&& c.1 = 0 then true else
    let a := cs.foldl trim v
    if a &&& c.1 = 0 then true else cs.foldl trim a &&& c.1 == 0

private theorem transfer {w u cs c} (hu : Bounded w u) (hs : ∀ a ∈ cs, Holds w a)
    (hp : passes u cs c) : Holds w c := by
  intro hit
  by_contra hn
  have hv : Bounded w (u ^^^ (u &&& c.2)) := by
    intro i hi
    have h : c.2.testBit i = false := by
      cases hb : c.2.testBit i
      · rfl
      · exact (hn ⟨i,hi,hb⟩).elim
    simp [Nat.testBit_xor, Nat.testBit_and, hu i hi, h]
  obtain ⟨i,hi,ht⟩ := hit
  have done (v : Nat) (hb : Bounded w v) (eq : v &&& c.1 = 0) : False := by
    exact Bool.noConfusion ((disjBits eq i (hb i hi)).symm.trans ht)
  dsimp only [passes] at hp
  split at hp
  next eq => exact done _ hv eq
  next =>
    split at hp
    next eq => exact done _ (sweepBound cs hv hs) eq
    next => exact done _ (sweepBound cs (sweepBound cs hv hs) hs) (beq_iff_eq.mp hp)


private def tile (width : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, v => v % (1 <<< width) ||| (tile width n v <<< width)

private def block (w n : Nat) (select : Bool) (x v : Nat) :=
  if select then (v % (1 <<< w)) <<< (w*x) else tile w n v

private def stripe (i x : Nat) :=
  block 3773 11 (i == 4) x (block 343 11 (i == 3) x
   (block 49 7 (i == 2) x (block 7 7 (i == 1) x (block 1 7 (i == 0) x 1))))
private def catalogMask : Nat := 0x7fc95227f8913fe4000320001fc0540150000fe00000880007fc95227f8913f80000220001fc0000110000fe02a00fe0007f00000640000000000000088000000000000fe022000000000c8000000000000000000001522010141000a900000800005400040500002a00000200001522010141000a800000800005400000400003fe4a912a4489ff2000110000a802800020005000000000003840a10284081400000080000a000000000007fc9522548913fe40002200015005000a8000a000000400007081420508102800000000001400000080000a911520a00105480000400002a00540280001500000100000a911520a00105400000400002a00000200001fc05401fc000fe00000c800000c8022008800064000000001fc044000000000000000000000c8000000002a0002028000150000010000000000000000000000000000028000000000000200000000000000000000005400a80500002a000002000000000000000200000000000005000800000000040000000000000000000000a800080a00005400000400000044000002000020000000000a0000000000000000000000000400000000015002a0140000a8000008000000880100000000400000000014002000000000000000000000080000000003fe40003f8000000000002200fe00000a80000000000000003fc40000000000000000000000002a00000007f0000000000000000000000000000000000000000000000000000007f0000000000004400000000000044a910000a00000000000004002a00000280000000000000000a910000000000000000000000000020000001fe200015000000000000110054000000100000000000000014100000000000000000000000001400000003fc40002a0000000000002200a800000540000000000000002800000000000000000000000000280000000548800050000000000000000150000014000000000000000054880000000000000000000000002a0000000fe00000000000000000000000064000000000000000002200000000000000000000000000000001100000150000000000000000000000000000000000000000000000000000001400000000000008000000000000002a00000000000000000000000000000000000000000000000000000028000000000000000000000000001054000000000000000000000000220000000000000000008000000000000000000000000000000000000000a8000000000000000000000000440000000000000000000000000000000000000000000000000008000001901440180010c808000c00006401000400003200000200001901440180010c800000800006400000400003200880300001900000180000000000000008000000000000320088000000000100000000000000000000040000000404060000000200010000000100008000000080004000000040406000000020001000000010000c80a000800086404000400002000080000001000000000000c002000800084000000200002000000000001901400100010c80800080000400000020000200000010000180040010001080000000000040000002000020004008000110000000000008001000000004000000000002000400800011000000000000800000000000640110060000320000030000000100000000000080000000064011000000000000000000000010000000008000000080004000000040000000000000002000000000000800000000000000000000000000000000000100020000000080000000000000000000000200000000000010002000000000000000000000000000000002000000020001000000010000000000000080000000000000200000000000000000000000000000000000040008000000020000000000000000004000000000000000004000800000000000000000000000000000000ff92a44c912264c0000020003f80a80220001800000000000e182040c10206000000000003000000080001fc0440190000c8000000400000000000001100000000000018001000000000180000000000000000000002a40020202001002000000000a80008080000400000000000284000020200100000000000080000002000070c14204081030600000000014005000000000000000000000708102040810200000010000100000004000e1828408102060c0000000002800a0010000010000000800010000000000000000000000000000000400015202a41000208000000000005400a804000020000000000014202041000208000000000004000000100003f8088032000190000000800001900440110000c000000000300000000000000000000000001800000000050000004000020000000000000000000000000000000000000400040000000004000000000000000000000a00100080000400000000000000000000004000000000000000004000000000000000000000000000000014000001000008000000000000080000004000004000000000000000000000000000000000000000000000280040020000100000000000001000200000000000000000002000400000000000000000000010000000007fc95226489132600000c8001fc0540110000c0000002000070c1020608103000000080001800000000000fe02200c80006400000190000000000000088000000000000c0000000000000c000000000000000000000152001010100080000002000054000404000020000000800014200001010008000000200004000000000003860a10204081830000040000a00280000000040000001000040000000000000000002000000000000000070c14204081030600000800014005000800000000000100000708102040810200000008000100000008000a901520800104008000100002a00540200001000000040000a101020800104000000100002000000000001fc0440190000c8000003200000c802200880006000000000180010000000000000000000000c0000000002800000200001000000040000000000000000000000000000000000000000000000000000000000000000050008004000020000000800000000000000200000000000000400080000000004000000000000000000000a00000080000400000010000004000000200000000000000008000800000000000000000000040000000014002001000008000000200000080010000000004000000000000080000000000000000000000000000000321988430100190c800180000c802000800006400000400003219884301001900000100000c80000080000640110060000320000030000000000000000000000000000064011000000000190000000000000000000008040001002004020000000002000000000001000000000000804000100200400000000000200000000000190cc02100800c864000800004000000000002000000000001808402100800800000040000400000000000321980420100190c8001000008000200400004000000200003010804201001000000000000800000040000402080404020a010000020001000200010000800000008000402080404020a000000020001000000010000c802200c0000640000060000001900400100000c800000000c8022000000000000000000000190000000010000000000008000000000000000000000000000000000001000000000000004000000000000000000000200040002000100000001000000000000000100000000000020004000000000080000000000000000000004000000000002000000000000008000200400004000000000400000000000000000000000000800000000080010000800040000000400000100020001000080000000008001000000000000000000000010000000001ff20001fc0000002a44000227f00000540000000a80000001fe20000000000002a00000000000000000003f80000000000000540000000000000000000000000000011000000000000000000880000000000000000054880005000000000200000015000001400000000080000005488000000000000020000000000000000000ff10000a80000001522000112a00000008000000500000000a000000000000001400000000000000000001fe20001500000002a440002254000002a0000000a000000014100000000000002800000000000000000002a440002800000002a4000020a800000a00000000a80000002a440000000000002a00000000000000000007f00000000000000a8000000003200000000000000440000000000007f0000000000000088000000002200a800000000000000040000000000000000000000000000000000000000000000000000000000000000000150000000000000015000000000000000000000000000000400000000000000000020000000000000000002a00000000000000010000000011000000000000000000000000000028000000000000000000000000080054000000000000005400000000220000000000000020000000000000500000000000000040000000000000c808000c00000000000000003200000200000000000000000c00000000000000000000000000080000000190000000000000000000000000000000000000000000000000000001800000000000000000000000000042000000020000000000000100800000008000000000000000200000000000000000000000000000000000060000004000000000000000010000000000000000000000000404000000000000000000000000040000000c0000008000000000000000020000001000000000000000000000000000000000000000000000000000001000000000000000000000000400000000000000000000000100000000000000000000000000008000000032000000000000000000000000008000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000400000000000002000000000000018000000000000000000000000000000000000000000000000000000000000000000000000000000000001100000000000000000000000000000000000000000000002000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000020000064320006000000000000010019000001000000000000000006020000000000000000000000000400000000c8000000000000000000000000000000000000000000000000000000c000000000000020000000000000010080000000000000000002004000000000000000000000001008000000000000000000000000000000000301000020000000000000080080000000000000000000000000080000000000000000000000000000000006020000400000000000001001000000080000000000000000040200000000000000000000000004000000080400000800000000000002020000000200000000000000008040000000000000000000000000400000001900000000000000000000000003200000000000000000100000000000000000000000000000000080000020000000000000000000000000000000000000000000000000000000000000000000000400000000000000400000000000000000000000000000000000000000000000000000000400000000000001000000000000028000000000000000000000000010000000000000000000400000000000000000000000000000000040000100000000000000000000000000200000000000000000001000000000000000000000000000000004000003202000300000000440000010c800000800000001000000003000000000000000400000000000000000000640000000000000088000000000000000000000000000000800000000000000000000000000000000000008000000080000000000000006000000020000000000000000800000000000000000000000000000000000180000010000000020000000840000000000000000800000000000000000000000000000000000000000003000000200000000400000010800000040000000000000000020200000000000004000000000000000000040000000000000004008000110000000000000001000000004000000000000000400000000000000000000c8000000000000011000000000020000000000000000000000000000c00000000000000040000000000001000000000000000000000000000000000000000000000000200000000000000000000000000000000000020000000000000002000000000000000000000000000000020000000000000000000400000000000000000400000000000000000000000000000000000000000000000000000000400000000000000020000000001008000000000000000800000000000000000000000000400000000000000000000000000002000000000000190c80018000000022100000064000004000000008000000018080000000000002000000000000000000003200000000000000440000000000000000000000000000000000000000000000000200000000000000000040200000000000000004000010000000000000000000000004020000000000000000000000000000000000c0400008000000010080000020000000000000000000000000804000000000000100000000000000000001808000100000000201000000400000020000000008000000000400000000000000000000000000000000020100000200000002010000028000000080000000800000002010000000000000200000000000000000000640000000000000088000000000c80000000000000100000000000006000000000000000000000000008008000000000000000000000000000000000000000000000000000000000000000000080000000000000000100000000000000010000000000000000000000000000000040000000000000000008000000000000000002000000000000000000000000004000000000000000080000000000000000000000000000000000000020040000000000000004000000000080000000000000008000000000000040000000000000004000000000080
private def leftTags : Array Nat := #[stripe 3 0, stripe 3 1, stripe 3 2, stripe 3 3, stripe 3 4, stripe 3 5, stripe 3 6, stripe 3 7, stripe 3 8, stripe 3 9, stripe 3 10]
private def rightTags : Array Nat := #[stripe 4 0, stripe 4 1, stripe 4 2, stripe 4 3, stripe 4 4, stripe 4 5, stripe 4 6, stripe 4 7, stripe 4 8, stripe 4 9, stripe 4 10]

private def uses (i t : Nat) := ((List.range 7).filter (fun x => (x+1).testBit t)).foldr (fun x b => stripe i x ||| b) 0
private def markFilter (i z : Nat) := if z < 2 then stripe i ((1 <<< z)-1) else catalogMask
private def cellUse : Array Nat := #[uses 0 0, uses 0 1, uses 0 2, uses 1 0, uses 1 1, uses 1 2, uses 2 0, uses 2 1, uses 2 2]
private def cellPin : Array Nat := #[stripe 0 0, stripe 0 1, stripe 0 3, stripe 1 0, stripe 1 1, stripe 1 3, stripe 2 0, stripe 2 1, stripe 2 3]
private def marks : Array Nat := #[catalogMask &&& markFilter 0 0 &&& markFilter 1 0 &&& markFilter 2 0, catalogMask &&& markFilter 0 0 &&& markFilter 1 0 &&& markFilter 2 1, catalogMask &&& markFilter 0 0 &&& markFilter 1 0 &&& markFilter 2 2, catalogMask &&& markFilter 0 0 &&& markFilter 1 1 &&& markFilter 2 0, catalogMask &&& markFilter 0 0 &&& markFilter 1 1 &&& markFilter 2 1, catalogMask &&& markFilter 0 0 &&& markFilter 1 1 &&& markFilter 2 2, catalogMask &&& markFilter 0 0 &&& markFilter 1 2 &&& markFilter 2 0, catalogMask &&& markFilter 0 0 &&& markFilter 1 2 &&& markFilter 2 1, catalogMask &&& markFilter 0 0 &&& markFilter 1 2 &&& markFilter 2 2, catalogMask &&& markFilter 0 1 &&& markFilter 1 0 &&& markFilter 2 0, catalogMask &&& markFilter 0 1 &&& markFilter 1 0 &&& markFilter 2 1, catalogMask &&& markFilter 0 1 &&& markFilter 1 0 &&& markFilter 2 2, catalogMask &&& markFilter 0 1 &&& markFilter 1 1 &&& markFilter 2 0, catalogMask &&& markFilter 0 1 &&& markFilter 1 1 &&& markFilter 2 1, catalogMask &&& markFilter 0 1 &&& markFilter 1 1 &&& markFilter 2 2, catalogMask &&& markFilter 0 1 &&& markFilter 1 2 &&& markFilter 2 0, catalogMask &&& markFilter 0 1 &&& markFilter 1 2 &&& markFilter 2 1, catalogMask &&& markFilter 0 1 &&& markFilter 1 2 &&& markFilter 2 2, catalogMask &&& markFilter 0 2 &&& markFilter 1 0 &&& markFilter 2 0, catalogMask &&& markFilter 0 2 &&& markFilter 1 0 &&& markFilter 2 1, catalogMask &&& markFilter 0 2 &&& markFilter 1 0 &&& markFilter 2 2, catalogMask &&& markFilter 0 2 &&& markFilter 1 1 &&& markFilter 2 0, catalogMask &&& markFilter 0 2 &&& markFilter 1 1 &&& markFilter 2 1, catalogMask &&& markFilter 0 2 &&& markFilter 1 1 &&& markFilter 2 2, catalogMask &&& markFilter 0 2 &&& markFilter 1 2 &&& markFilter 2 0, catalogMask &&& markFilter 0 2 &&& markFilter 1 2 &&& markFilter 2 1, catalogMask &&& markFilter 0 2 &&& markFilter 1 2 &&& markFilter 2 2]
private def exactMove : Array (Array Nat) := #[#[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x8, 0x8, 0x8, 0x8, 0x8, 0x8, 0x8, 0x8], #[0x0, 0x0, 0x2, 0x2, 0x0, 0x0, 0x2, 0x2, 0x0, 0x0, 0x2, 0x2, 0x0, 0x0, 0x2, 0x2], #[0x0, 0x0, 0x2, 0x2, 0x0, 0x0, 0x2, 0x2, 0xa, 0xa, 0xa, 0xa, 0xa, 0xa, 0xa, 0xa], #[0x0, 0x1, 0x0, 0x1, 0x0, 0x1, 0x0, 0x1, 0x0, 0x1, 0x0, 0x1, 0x0, 0x1, 0x0, 0x1], #[0x0, 0x0, 0x0, 0x0, 0x4, 0x4, 0x4, 0x4, 0x0, 0x0, 0x0, 0x0, 0x4, 0x4, 0x4, 0x4], #[0x0, 0x5, 0x0, 0x5, 0x4, 0x5, 0x4, 0x5, 0x0, 0x5, 0x0, 0x5, 0x4, 0x5, 0x4, 0x5], #[0x0, 0x1, 0x4, 0x5, 0x0, 0x1, 0x4, 0x5, 0x8, 0x9, 0xc, 0xd, 0x8, 0x9, 0xc, 0xd], #[0x0, 0x0, 0x2, 0x2, 0x4, 0x4, 0x6, 0x6, 0x1, 0x1, 0x3, 0x3, 0x5, 0x5, 0x7, 0x7], #[0x0, 0x5, 0x7, 0x7, 0x4, 0x5, 0x7, 0x7, 0xb, 0xf, 0xf, 0xf, 0xf, 0xf, 0xf, 0xf], #[0x0, 0x0, 0x0, 0x0, 0x4, 0x4, 0x4, 0x4, 0x0, 0x0, 0x0, 0x0, 0x4, 0x4, 0x4, 0x4], #[0x0, 0x1, 0x0, 0x1, 0x0, 0x1, 0x0, 0x1, 0x0, 0x1, 0x0, 0x1, 0x0, 0x1, 0x0, 0x1], #[0x0, 0x1, 0x0, 0x1, 0x5, 0x5, 0x5, 0x5, 0x0, 0x1, 0x0, 0x1, 0x5, 0x5, 0x5, 0x5], #[0x0, 0x0, 0x2, 0x2, 0x0, 0x0, 0x2, 0x2, 0x0, 0x0, 0x2, 0x2, 0x0, 0x0, 0x2, 0x2], #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x8, 0x8, 0x8, 0x8, 0x8, 0x8, 0x8, 0x8], #[0x0, 0x0, 0xa, 0xa, 0x0, 0x0, 0xa, 0xa, 0x8, 0x8, 0xa, 0xa, 0x8, 0x8, 0xa, 0xa], #[0x0, 0x8, 0x2, 0xa, 0x4, 0xc, 0x6, 0xe, 0x0, 0x8, 0x2, 0xa, 0x4, 0xc, 0x6, 0xe], #[0x0, 0x1, 0x0, 0x1, 0x2, 0x3, 0x2, 0x3, 0x8, 0x9, 0x8, 0x9, 0xa, 0xb, 0xa, 0xb], #[0x0, 0xb, 0xa, 0xb, 0x7, 0xf, 0xf, 0xf, 0x8, 0xb, 0xa, 0xb, 0xf, 0xf, 0xf, 0xf], #[0x0, 0x0, 0x0, 0x0, 0xc, 0xc, 0xc, 0xc, 0x8, 0x8, 0x8, 0x8, 0xc, 0xc, 0xc, 0xc], #[0x0, 0x3, 0x2, 0x3, 0x0, 0x3, 0x2, 0x3, 0x0, 0x3, 0x2, 0x3, 0x0, 0x3, 0x2, 0x3], #[0x0, 0x3, 0x2, 0x3, 0xf, 0xf, 0xf, 0xf, 0xa, 0xb, 0xa, 0xb, 0xf, 0xf, 0xf, 0xf], #[0x0, 0x1, 0x3, 0x3, 0x0, 0x1, 0x3, 0x3, 0x0, 0x1, 0x3, 0x3, 0x0, 0x1, 0x3, 0x3], #[0x0, 0x0, 0x0, 0x0, 0x4, 0x4, 0x4, 0x4, 0xc, 0xc, 0xc, 0xc, 0xc, 0xc, 0xc, 0xc], #[0x0, 0x5, 0xf, 0xf, 0x4, 0x5, 0xf, 0xf, 0xc, 0xd, 0xf, 0xf, 0xc, 0xd, 0xf, 0xf], #[0x0, 0xd, 0x7, 0xf, 0xc, 0xd, 0xf, 0xf, 0x8, 0xd, 0xf, 0xf, 0xc, 0xd, 0xf, 0xf], #[0x0, 0x3, 0x2, 0x3, 0x7, 0x7, 0x7, 0x7, 0xd, 0xf, 0xf, 0xf, 0xf, 0xf, 0xf, 0xf], #[0x0, 0xf, 0xf, 0xf, 0xf, 0xf, 0xf, 0xf, 0xf, 0xf, 0xf, 0xf, 0xf, 0xf, 0xf, 0xf]]
private def clauses : Array (List Rule) := #[[(0, 0)],
[(0, 1), (2, 0), (4, 0), (8, 0), (16, 0), (32, 0), (64, 0), (128, 0), (256, 0), (512, 0), (1024, 0)],
[(0, 2), (1, 0), (4, 0), (8, 0), (16, 0), (32, 0), (64, 0), (128, 0), (256, 0), (512, 0), (1024, 0)],
[(0, 3), (4, 0), (8, 0), (16, 1), (16, 2), (32, 0), (64, 0), (128, 0), (256, 0), (512, 0), (1024, 0)],
[(0, 4), (1, 0), (2, 0), (8, 0), (16, 0), (32, 0), (64, 0), (128, 0), (256, 0), (512, 0), (1024, 0)],
[(0, 5), (2, 0), (8, 0), (16, 0), (32, 1), (32, 4), (64, 0), (128, 0), (256, 0), (512, 0), (1024, 0)],
[(0, 6), (1, 0), (8, 0), (16, 0), (32, 0), (64, 2), (64, 4), (128, 0), (256, 0), (512, 0), (1024, 0)],
[(0, 55), (8, 0), (64, 275), (64, 549), (64, 774), (128, 275), (128, 549), (128, 774), (128, 1142), (256, 549), (256, 1142), (512, 275), (512, 1142), (1024, 275), (1024, 549), (1024, 774)],
[(0, 8), (1, 0), (2, 0), (4, 0), (16, 0), (32, 0), (64, 0), (128, 0), (256, 0), (512, 0), (1024, 0)],
[(0, 9), (2, 0), (4, 0), (16, 0), (32, 0), (64, 0), (128, 1), (128, 8), (256, 0), (512, 0), (1024, 0)],
[(0, 10), (1, 0), (4, 0), (16, 0), (32, 0), (64, 0), (128, 0), (256, 2), (256, 8), (512, 0), (1024, 0)],
[(0, 267), (4, 0), (16, 1), (16, 266), (32, 0), (64, 1), (64, 266), (128, 1), (128, 266), (512, 1), (512, 266), (1024, 1), (1024, 266)],
[(0, 12), (1, 0), (2, 0), (16, 0), (32, 0), (64, 0), (128, 0), (256, 0), (512, 4), (512, 8), (1024, 0)],
[(0, 525), (2, 0), (16, 0), (32, 1), (32, 524), (64, 1), (64, 524), (128, 1), (128, 524), (256, 1), (256, 524), (1024, 1), (1024, 524)],
[(0, 14), (1, 0), (16, 0), (32, 0), (64, 2), (64, 4), (128, 0), (256, 2), (256, 8), (512, 4), (512, 8), (1024, 2), (1024, 4), (1024, 8)],
[(0, 2047)]]

private def gather (a : Array Nat) (m : Nat) :=
  (List.range 11).foldl (fun acc i => if m.testBit i then acc ||| a[i]! else acc) 0

private def sideRules (a : Array Nat) (e : Nat) : List Rule :=
  clauses[e]!.map fun (h,t) => (if h = 0 then catalogMask else gather a h, gather a t)

private def pinRules : List Rule :=
  (List.range 9).map fun i => (cellUse[i]!, cellPin[i]!)

private def checkStep (d e : Nat) :=
  let cs := sideRules leftTags e ++ pinRules
  (sideRules rightTags ((exactMove[d]!)[e]!)).all (passes marks[d]! cs)

private def checkLetter (d : Nat) := (List.range 16).all fun e => checkStep d e
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem checked0 : checkLetter 0 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem checked1 : checkLetter 1 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem checked2 : checkLetter 2 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem checked3 : checkLetter 3 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem checked4 : checkLetter 4 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem checked5 : checkLetter 5 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem checked6 : checkLetter 6 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem checked7 : checkLetter 7 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem checked8 : checkLetter 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem checked9 : checkLetter 9 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem checked10 : checkLetter 10 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem checked11 : checkLetter 11 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem checked12 : checkLetter 12 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem checked13 : checkLetter 13 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem checked14 : checkLetter 14 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem checked15 : checkLetter 15 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem checked16 : checkLetter 16 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem checked17 : checkLetter 17 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem checked18 : checkLetter 18 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem checked19 : checkLetter 19 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem checked20 : checkLetter 20 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem checked21 : checkLetter 21 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem checked22 : checkLetter 22 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem checked23 : checkLetter 23 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem checked24 : checkLetter 24 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem checked25 : checkLetter 25 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem checked26 : checkLetter 26 = true := by rfl
private theorem checkSteps : (List.range 27).all (fun d => (List.range 16).all fun e => checkStep d e) = true := by
  apply List.all_eq_true.mpr
  intro d hd
  have bound := List.mem_range.mp hd
  interval_cases d
  · exact checked0
  · exact checked1
  · exact checked2
  · exact checked3
  · exact checked4
  · exact checked5
  · exact checked6
  · exact checked7
  · exact checked8
  · exact checked9
  · exact checked10
  · exact checked11
  · exact checked12
  · exact checked13
  · exact checked14
  · exact checked15
  · exact checked16
  · exact checked17
  · exact checked18
  · exact checked19
  · exact checked20
  · exact checked21
  · exact checked22
  · exact checked23
  · exact checked24
  · exact checked25
  · exact checked26

private theorem certifiedStep {w d e} (hd : d < 27) (he : e < 16)
    (b : Bounded w marks[d]!) (hl : ∀ c ∈ sideRules leftTags e, Holds w c)
    (hc : ∀ c ∈ pinRules, Holds w c) :
    ∀ c ∈ sideRules rightTags ((exactMove[d]!)[e]!), Holds w c := by
  intro c h
  have ok := List.all_eq_true.mp (List.all_eq_true.mp checkSteps d (List.mem_range.mpr hd))
    e (List.mem_range.mpr he)
  exact transfer b (fun k hk => (List.mem_append.mp hk).elim (hl k) (hc k))
    (List.all_eq_true.mp ok c h)


private def mb (w i : Nat) := w.testBit (2*i)
private def ab (w i : Nat) := w.testBit (2*i+1)
private def pack (a b : Bool) := a.toNat + 2*b.toNat
private def leftState (w : Nat) :=
  pack (mb w 1 != ab w 0) (mb w 2 != ab w 1)
private def rightState (w : Nat) :=
  pack (mb w 0 != ab w 1) (mb w 1 != ab w 2)

private def digit (n i : Nat) := n / 3 ^ (2-i) % 3
private def localOK (n w : Nat) : Bool :=
  (List.range 3).all fun i =>
    match digit n i with
    | 0 => mb w i && !ab w i
    | 1 => !mb w i && ab w i
    | _ => mb w i || ab w i

private def oneMove (d : Fin 27) := ∀ (e : Fin 16) (s : Fin 4),
    ((exactMove[d.val]!)[e.val]!).testBit s = true →
    ∃ w : Fin 64, localOK d w = true ∧ rightState w = s ∧
      e.val.testBit (leftState w) = true
private theorem move0 : oneMove 0 := by unfold oneMove; decide
private theorem move1 : oneMove 1 := by unfold oneMove; decide
private theorem move2 : oneMove 2 := by unfold oneMove; decide
private theorem move3 : oneMove 3 := by unfold oneMove; decide
private theorem move4 : oneMove 4 := by unfold oneMove; decide
private theorem move5 : oneMove 5 := by unfold oneMove; decide
private theorem move6 : oneMove 6 := by unfold oneMove; decide
private theorem move7 : oneMove 7 := by unfold oneMove; decide
private theorem move8 : oneMove 8 := by unfold oneMove; decide
private theorem move9 : oneMove 9 := by unfold oneMove; decide
private theorem move10 : oneMove 10 := by unfold oneMove; decide
private theorem move11 : oneMove 11 := by unfold oneMove; decide
private theorem move12 : oneMove 12 := by unfold oneMove; decide
private theorem move13 : oneMove 13 := by unfold oneMove; decide
private theorem move14 : oneMove 14 := by unfold oneMove; decide
private theorem move15 : oneMove 15 := by unfold oneMove; decide
private theorem move16 : oneMove 16 := by unfold oneMove; decide
private theorem move17 : oneMove 17 := by unfold oneMove; decide
private theorem move18 : oneMove 18 := by unfold oneMove; decide
private theorem move19 : oneMove 19 := by unfold oneMove; decide
private theorem move20 : oneMove 20 := by unfold oneMove; decide
private theorem move21 : oneMove 21 := by unfold oneMove; decide
private theorem move22 : oneMove 22 := by unfold oneMove; decide
private theorem move23 : oneMove 23 := by unfold oneMove; decide
private theorem move24 : oneMove 24 := by unfold oneMove; decide
private theorem move25 : oneMove 25 := by unfold oneMove; decide
private theorem move26 : oneMove 26 := by unfold oneMove; decide
private theorem moveOK (d : Fin 27) : oneMove d := by
  fin_cases d
  · exact move0
  · exact move1
  · exact move2
  · exact move3
  · exact move4
  · exact move5
  · exact move6
  · exact move7
  · exact move8
  · exact move9
  · exact move10
  · exact move11
  · exact move12
  · exact move13
  · exact move14
  · exact move15
  · exact move16
  · exact move17
  · exact move18
  · exact move19
  · exact move20
  · exact move21
  · exact move22
  · exact move23
  · exact move24
  · exact move25
  · exact move26

private theorem pack_lt (a b : Bool) : pack a b < 4 := by cases a <;> cases b <;> decide
private theorem pack_eq : ∀ a b c d : Bool, pack a b = pack c d → a = c ∧ b = d := by decide

private def markDigit (a : Fin 3) : Nat := if a = 1 then 0 else if a = 2 then 1 else 2
private def letter (d : Nat → Nat → Fin 3) (j : Nat) :=
  9*markDigit (d 0 j) + 3*markDigit (d 1 j) + markDigit (d 2 j)

private theorem letter_lt (d j) : letter d j < 27 := by
  exact (show ∀ a b c : Fin 3, 9*markDigit a + 3*markDigit b + markDigit c < 27 by decide)
    (d 0 j) (d 1 j) (d 2 j)

private def reachable (d : Nat → Nat → Fin 3) : Nat → Nat
  | 0 => 15
  | j+1 => (exactMove[letter d j]!)[reachable d j]!

private theorem reach_lt (d j) : reachable d j < 16 := by
  induction j with
  | zero => exact (by decide : 15 < 16)
  | succ j ih =>
    have check : ∀ a : Fin 27, ∀ b : Fin 16, (exactMove[a.val]!)[b.val]! < 16 := by decide
    exact check ⟨_,letter_lt d j⟩ ⟨_,ih⟩

private theorem backtrack (d n s) (hs : s < 4) (h : (reachable d n).testBit s = true) :
    ∃ w : Nat → Nat, (∀ j < n, localOK (letter d j) (w j) = true) ∧
      (∀ j, j+1 < n → rightState (w j) = leftState (w (j+1))) ∧
      (∀ j, n = j+1 → rightState (w j) = s) := by
  induction n generalizing s with
  | zero => exact ⟨fun _ => 0, by omega, by omega, by omega⟩
  | succ n ih =>
    obtain ⟨v, ok, hv, hl⟩ := moveOK ⟨_,letter_lt d n⟩ ⟨_,reach_lt d n⟩ ⟨_,hs⟩ h
    obtain ⟨w, hw, hp, ht⟩ := ih _ (pack_lt ..) hl
    refine ⟨Function.update w n v.val, ?_, ?_, ?_⟩
    · intro j hj
      by_cases h : j = n
      · simpa [h] using ok
      · simpa [Function.update_of_ne h] using hw j (by omega)
    · intro j hj
      have hn : j ≠ n := by omega
      by_cases e : j+1 = n
      · simpa [leftState, Function.update_of_ne hn, e] using ht j e.symm
      · simpa [Function.update_of_ne hn, Function.update_of_ne e] using hp j (by omega)
    · intro j hj
      have he : j = n := by omega
      simpa [he] using hv

private theorem toColor {C d} (hn : reachable d (C-1) ≠ 0) : Color C d := by
  have has : ∀ e : Fin 16, e.val ≠ 0 → ∃ s : Fin 4, e.val.testBit s = true := by decide
  obtain ⟨s,h⟩ := has ⟨_,reach_lt d (C-1)⟩ hn
  obtain ⟨w, hw, hp, _⟩ := backtrack d (C-1) s.val s.isLt h
  apply (coloring 4 C d).mpr
  refine ⟨fun i j => mb (w j) i, fun i j => ab (w j) i, ?_, ?_⟩
  · intro i j hi hj
    have aux : ∀ (a b c : Fin 3) (i : Fin 3) (m n : Bool),
        (match digit (9*markDigit a+3*markDigit b+markDigit c) i.val with
        | 0 => m && !n | 1 => !m && n | _ => m || n) = true →
        (m = true ∨ n = true) ∧
        ((if i.val = 0 then a else if i.val = 1 then b else c) = 1 → n = false) ∧
        ((if i.val = 0 then a else if i.val = 1 then b else c) = 2 → m = false) := by decide
    have H := aux (d 0 j) (d 1 j) (d 2 j) ⟨i, by omega⟩ _ _
      (List.all_eq_true.mp (hw j (by omega)) i (List.mem_range.mpr (by omega)))
    have hi' : i ≤ 2 := by omega
    interval_cases i <;> simpa using H
  · intro i j hi hj
    obtain ⟨a,b⟩ := pack_eq _ _ _ _ (hp j (by omega))
    apply (parity ..).mpr
    have shift : ∀ a b c d : Bool, (a != b) = (c != d) → (a != c) = (d != b) := by decide
    have hi' : i ≤ 1 := by omega
    interval_cases i
    · exact shift _ _ _ _ a
    · exact shift _ _ _ _ b

private def AtCut (f : Nat → Prop) (m : Nat) : Prop :=
  ∃ i, i < 11 ∧ f i ∧ m.testBit i = true

private def CutInv (f : Nat → Prop) (e : Nat) :=
  ∀ c ∈ clauses[e]!, (c.1 = 0 ∨ AtCut f c.1) → AtCut f c.2

private def Projects (w f : Nat → Prop) (a : Array Nat) : Prop :=
  ∀ i < 11, f i ↔ Hit w a[i]!

private theorem collect_hit (w : Nat → Prop) (a : Array Nat) (m u : Nat) (is : List Nat) :
    Hit w (is.foldl (fun acc i => if m.testBit i then acc ||| a[i]! else acc) u) ↔
    Hit w u ∨ ∃ i ∈ is, m.testBit i = true ∧ Hit w a[i]! := by
  induction is generalizing u with
  | nil => simp
  | cons i is ih =>
    have join (v : Nat) : Hit w (u ||| v) ↔ Hit w u ∨ Hit w v := by
      simp only [Hit, Nat.testBit_or, Bool.or_eq_true]
      grind only
    simp only [List.foldl_cons, ih, List.mem_cons]
    cases he : m.testBit i
    · simp [he]
    · simp [he, join]
      grind only

private theorem gather_hit {w f a m} (p : Projects w f a) : Hit w (gather a m) ↔ AtCut f m := by
  rw [gather, collect_hit]
  have zero : ¬Hit w 0 := by simp [Hit]
  simp only [zero, false_or, List.mem_range, AtCut]
  grind only [Projects]

private theorem ruleEquiv {w f a e} (p : Projects w f a) (ne : Hit w catalogMask) :
    (∀ c ∈ sideRules a e, Holds w c) ↔ CutInv f e := by
  simp only [sideRules, List.forall_mem_map, CutInv]
  constructor
  · intro h c hc hpre
    apply (gather_hit p).mp
    apply h c hc
    rcases hpre with hz | hp
    · simpa [hz] using ne
    · by_cases hz : c.1 = 0
      · simpa [hz] using ne
      · simpa [hz] using (gather_hit p).mpr hp
  · intro h c hc hp
    apply (gather_hit p).mpr
    apply h c hc
    by_cases hz : c.1 = 0
    · exact Or.inl hz
    · exact Or.inr ((gather_hit p).mp (by simpa [hz] using hp))

private theorem fromProfiles {C d} (f : Nat → Nat → Prop) (w : Nat → Nat → Prop)
    (start : ∃ i < 11, f 0 i)
    (steps : ∀ j < C-1, Hit (w j) catalogMask ∧ Bounded (w j) marks[letter d j]! ∧
      Projects (w j) (f j) leftTags ∧ Projects (w j) (f (j+1)) rightTags ∧
      ∀ c ∈ pinRules, Holds (w j) c) : Color C d := by
  have hi (j : Nat) (hj : j ≤ C-1) : CutInv (f j) (reachable d j) := by
    induction j with
    | zero =>
      have hc : clauses[15]! = [(0,2047)] := by rfl
      simp only [CutInv, reachable, hc, List.mem_singleton, forall_eq]
      intro _
      obtain ⟨i,hi,hf⟩ := start
      exact ⟨i,hi,hf,(show ∀ i : Fin 11, Nat.testBit 2047 i.val = true by decide) ⟨i,hi⟩⟩
    | succ j ih =>
      obtain ⟨hne,hb,pl,pr,hpin⟩ := steps j (by omega)
      exact (ruleEquiv pr hne).mp (certifiedStep (letter_lt d j) (reach_lt d j)
        hb ((ruleEquiv pl hne).mpr (ih (by omega))) hpin)
  apply toColor
  intro hz
  have inv := hi (C-1) (le_refl _)
  rw [hz] at inv
  have hc : (0,0) ∈ clauses[0]! := by decide
  obtain ⟨i,_,_,h⟩ := inv (0,0) hc (Or.inl rfl)
  simp at h

private def SubMask (A B : Mask) := ∀ i j t, A i j t = true → B i j t = true

private def Supported (C d) (U : Mask) :=
  Sol C d U ∧ ∀ i j t, Active C d i j → t < 3 → U i j t = true → Sol C d (Pin U i j t)

private theorem supportFamily {C d} {L : ℕ → Mask → Prop}
    (base : ∀ T, L 0 T ↔ Sol C d T) (succ : ∀ k T, L (k+1) T ↔ Next C d (L k) T)
    (h : L 2 (fun _ _ _ => true)) :
    ∃ T : Mask,
      (∃ U, SubMask U T ∧ Supported C d U) ∧
      (∀ i j t, Active C d i j → t < 3 → T i j t = true →
        ∃ U, SubMask U T ∧ Supported C d U ∧ U i j t = true ∧
          ∀ s, U i j s = true → s = t) := by
  obtain ⟨T, _, hn, hs, pins⟩ := (succ 1 _).mp h
  have one (i j t) (ha : Active C d i j) (ht : t < 3) (hT : T i j t = true) :
      ∃ U, SubMask U T ∧ Supported C d U ∧ U i j t = true ∧
        ∀ s, U i j s = true → s = t := by
    obtain ⟨U, sub, nu, su, pu⟩ := (succ 0 _).mp (pins i j t ha.1 ha.2.1 ht ha.2.2 hT)
    have only (s) (h : U i j s = true) : s = t := by
      simpa [Pin] using sub i j s h
    refine ⟨U, ?_, ⟨su,fun a b v hr hv hh =>
      (base _).mp (pu a b v hr.1 hr.2.1 hv hr.2.2 hh)⟩, ?_, only⟩
    · intro a b s h
      have hh := sub a b s h
      by_cases eq : a = i ∧ b = j
      · obtain ⟨rfl,rfl⟩ := eq
        simpa [only s h] using hT
      · simpa [Pin,eq] using hh
    · rcases nu i j ha.1 ha.2.1 ha.2.2 with h|h|h
      all_goals simpa [← only _ h] using h
  refine ⟨T, ?_, one⟩
  by_cases ex : ∃ i j, Active C d i j
  · obtain ⟨i,j,ha⟩ := ex
    rcases hn i j ha.1 ha.2.1 ha.2.2 with h|h|h
    all_goals obtain ⟨U,a,b,_⟩ := one _ _ _ ha (by decide) h; exact ⟨U,a,b⟩
  · exact ⟨T, fun _ _ _ h => h,hs,fun i j _ ha => (ex ⟨i,j,ha⟩).elim⟩

private abbrev Bits := Nat → Nat → Bool
private def cellOK (z : Fin 3) (x y t m a : Bool) : Prop :=
  (z = 1 → m = true ∧ a = false) ∧ (z = 2 → m = false ∧ a = true) ∧
  (z = 0 → (x = true ∧ m = true ∧ a = false) ∨ (y = true ∧ m = false ∧ a = true) ∨
    (t = true ∧ m = true ∧ a = true) ∨
    (x = true ∧ y = true ∧ t = true ∧ m = false ∧ a = false))

private def fits (C : Nat) (d : Nat → Nat → Fin 3) (U : Mask) (m a : Bits) : Prop :=
  (∀ i j, i+1 < 4 → j+1 < C → cellOK (d i j) (U i j 0) (U i j 1) (U i j 2) (m i j) (a i j)) ∧
  (∀ i j, i+2 < 4 → j+2 < C → (m i j != m (i+1) (j+1)) = (a i (j+1) != a (i+1) j))

private def triple (a b c : Bits) : Bits := fun i j => a i j ^^ b i j ^^ c i j

private theorem cellClosed : ∀ (z : Fin 3) (x y t a b c d e f : Bool),
    cellOK z x y t a b → cellOK z x y t c d → cellOK z x y t e f →
    cellOK z x y t (a ^^ c ^^ e) (b ^^ d ^^ f) := by
  intro z x y t a b c d e f
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> simp [cellOK] <;> grind only

private theorem parClosed : ∀ a b c d e f g h i j k l : Bool,
    (a != b) = (c != d) → (e != f) = (g != h) → (i != j) = (k != l) →
    ((a ^^ e ^^ i) != (b ^^ f ^^ j)) = ((c ^^ g ^^ k) != (d ^^ h ^^ l)) := by decide

private theorem fitClosed {C d U a b c e f g}
    (p : fits C d U a b) (q : fits C d U c e) (r : fits C d U f g) :
    fits C d U (triple a c f) (triple b e g) := by
  exact ⟨fun i j hi hj => cellClosed _ _ _ _ _ _ _ _ _ _ (p.1 i j hi hj) (q.1 i j hi hj) (r.1 i j hi hj),
    fun i j hi hj => parClosed _ _ _ _ _ _ _ _ _ _ _ _ (p.2 i j hi hj) (q.2 i j hi hj) (r.2 i j hi hj)⟩

private def cutVal (m a : Bits) (j : Nat) : Nat :=
  pack (m 1 j != a 0 j) (m 2 j != a 1 j)

private theorem packTriple : ∀ a b c d e f g h i j k l : Bool,
    pack ((a ^^ e ^^ i) != (b ^^ f ^^ j)) ((c ^^ g ^^ k) != (d ^^ h ^^ l)) =
    pack (a != b) (c != d) ^^^ pack (e != f) (g != h) ^^^ pack (i != j) (k != l) := by decide

private def maskFour (P : Nat → Prop) [DecidablePred P] : Nat :=
  (decide (P 0)).toNat + 2*(decide (P 1)).toNat +
  4*(decide (P 2)).toNat + 8*(decide (P 3)).toNat

private def flatMasks : List Nat := [1,2,4,8,3,5,6,9,10,12,15]

private theorem flatClassify (a b c d : Bool) (ne : a || b || c || d)
    (closed : (a && b && c = true → d = true) ∧ (a && b && d = true → c = true) ∧
      (a && c && d = true → b = true) ∧ (b && c && d = true → a = true)) :
    a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat ∈ flatMasks := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [flatMasks]

private theorem tile_bit {w n k q v : Nat} (hk : k < n) (hq : q < w) :
    (tile w n v).testBit (w*k+q) = v.testBit q := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    rw [tile, Nat.one_shiftLeft, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
    cases k with
    | zero => simp [hq, Nat.not_le_of_lt hq]
    | succ k =>
      have hh : w ≤ w*(k+1)+q := by rw [Nat.mul_succ]; omega
      have eq : w*(k+1)+q-w = w*k+q := by rw [Nat.mul_succ]; omega
      simp [hh, Nat.not_lt_of_ge hh, eq, ih (by omega : k < n)]

private theorem block_bit {w n k q x v : Nat} (sel : Bool) (hk : k < n) (hq : q < w) :
    (block w n sel x v).testBit (w*k+q) =
      ((!sel || decide (x=k)) && v.testBit q) := by
  cases sel
  · simpa [block] using tile_bit (v := v) hk hq
  · simp only [block, ite_true, Bool.not_true, Bool.false_or]
    rw [Nat.one_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow]
    rcases lt_trichotomy x k with hx|rfl|hx
    · have h := Nat.mul_le_mul_left w (Nat.succ_le_of_lt hx)
      rw [Nat.mul_succ] at h
      simp [show w*x ≤ w*k+q by omega, show ¬ w*k+q-w*x < w by omega, Nat.ne_of_lt hx]
    · simp [hq]
    · have h := Nat.mul_le_mul_left w (Nat.succ_le_of_lt hx)
      rw [Nat.mul_succ] at h
      simp [show ¬ w*x ≤ w*k+q by omega, Nat.ne_of_gt hx]

private abbrev Cells := Fin 3 → Fin 7
private def loc (a : Cells) (l r : Fin 11) :=
  3773*r.val+(343*l.val+(49*(a 2).val+(7*(a 1).val+(1*(a 0).val+0))))

private def coord (a : Cells) (l r : Fin 11) (i : Nat) : Nat :=
  if i = 0 then a 0 else if i = 1 then a 1 else if i = 2 then a 2 else if i = 3 then l else r

private theorem stripe_bit (a : Cells) (l r : Fin 11) (i : Fin 5) (x : Nat) :
    (stripe i x).testBit (loc a l r) = decide (x = coord a l r i) := by
  have h0 := (a 0).isLt
  have h1 := (a 1).isLt
  have h2 := (a 2).isLt
  unfold loc stripe
  rw [block_bit _ r.isLt (by omega), block_bit _ l.isLt (by omega),
    block_bit _ h2 (by omega), block_bit _ h1 (by omega), block_bit _ h0 (by decide)]
  fin_cases i <;> simp [coord]

private def joinBits (f : Nat → Nat) (xs : List Nat) := xs.foldr (fun x b => f x ||| b) 0

private theorem join_iff (f : Nat → Nat) (xs : List Nat) (p : Nat) :
    (joinBits f xs).testBit p = true ↔ ∃ x ∈ xs, (f x).testBit p = true := by
  induction xs with
  | nil => simp [joinBits]
  | cons a xs ih => simp [joinBits, Nat.testBit_or, ← ih, List.foldr_cons]


private def dim (i : Nat) := if i < 3 then 7 else 11
private def allowed (i x v : Nat) : Bool :=
  if i < 3 then if v = 0 then x == 6 else (x+1).testBit (v-1)
  else flatMasks[x]!.testBit v
private def feat (i v : Nat) := joinBits (fun x => stripe i x)
  ((List.range (dim i)).filter fun x => allowed i x v)

private theorem coord_lt (a l r) (i : Fin 5) : coord a l r i < dim i := by
  fin_cases i <;> simp [coord, dim]

private theorem feat_bit (a l r) (i : Fin 5) (v : Nat) :
    (feat i v).testBit (loc a l r) = true ↔ allowed i (coord a l r i) v = true := by
  simp only [feat, join_iff, List.mem_filter, List.mem_range, stripe_bit, decide_eq_true_eq]
  exact ⟨fun ⟨_,⟨_,h⟩,rfl⟩ => h, fun h => ⟨_,⟨coord_lt ..,h⟩,rfl⟩⟩

private def value (n i : Nat) :=
  if i < 3 then pack (mb n i) (ab n i) else if i = 3 then leftState n else rightState n

private def wordBits (n : Nat) :=
  feat 0 (value n 0) &&& feat 1 (value n 1) &&& feat 2 (value n 2) &&&
    feat 3 (value n 3) &&& feat 4 (value n 4)

private def can (i v : Nat) := joinBits wordBits ((List.range 64).filter fun n => value n i == v)

private def bad (k : Nat) := feat (k/4) (k % 4) ^^^ (feat (k/4) (k % 4) &&& can (k/4) (k % 4))

private theorem join_append (f : Nat → Nat) (x y : List Nat) :
    joinBits f (x ++ y) = joinBits f x ||| joinBits f y := by
  induction x with
  | nil => simp [joinBits]
  | cons a x ih =>
    change f a ||| joinBits f (x ++ y) = (f a ||| joinBits f x) ||| joinBits f y
    rw [ih, Nat.or_assoc]
private def badValues0 : Nat := 0x7f01fc07f0003f80fe03f8000000000000000000000001fc07f01fc07f000007efc02afe0003f7e0157f0001fbf00abf8000fdf8055fc0007efc02afe0003f7e0157f0001fbf00abf80000000000000000000000000000055fdfbf000002afefdf800000000000000000fd56ad50000055fdfbf000000000000000000000000000000fd56ad5000007eab56a80000000000000000157f7efc00000fd56ad50002ad501faa800156a80fd54000ab5407eaa00055aa03f550002ad501faa800156a80fd54000ab5407eaa00000000000000000000000000000000001fc0000000000fe00000000000001fc07f01fc000000000001fc000fdf8055fc0007efc02afe01fff7ffdfff00fffbffefff8000fdf8055fc0007efd56aff01fff7ffdfff000156a80fd54000ab5407eaa03fd5ff57fd501feaffabfea800156a80fd54000ab57f7efe03fd5ff57fd50003f7e0157f0001fbf00abf8000fdfaad5fe0007efd56aff0003f7e0157f00fffbffefff8000fdfaad5fe00055aa03f550002ad501faa800156afefdfc000ab57f7efe00055aa03f5501feaffabfea800156afefdfc0000000000000007ffe0007f0000000000000001fff8001fc0000000000000007ffe0007f000000001fc00000000000000000fffc000fe03f80fe03f8001ffffffffff800003f800000000fffc000fe03f80fe03f800003f7e0157f55abfffd5abfc000fdf8055fd56affff56aff0003f7e0157f55abfffd5abfff7efdfbf7ffc0000000000000003fff0003f800002afefdf807efffff7efe02a80aa02afe0157fffab57f80aa02afefff80000000000000007ffe0007f000007eab56a80abfffd5abfc07e01f807eaa03f7ffffbf7f01f807eabfea800156a80fd57f7efffff7efe00055aa03f55fdfbffffdfbf800156a80fd57f7efffff7eff56ad5ab57fd50000000000000001fff8001fc0000000000fe0007ffe0007f0000000fffff80ffffffffffc0000003ffffe0007efc02afeab57fffab57f80fffbffefffaaffffffffffe02afefe02afeab57fffab57ffefffbffefff8000ab5407eabfbf7ffffbf7f01feaffabfeafeffffffffffc07eabfc07eabfbf7ffffbf7fabfeaffabfea8001fbf00abfaad5fffead5fe0007efd56affab57fffab57f80fdfbf7ffffeaffffffffffffbf7efdfffff0002ad501faafefdffffefdfc000ab57f7efffbf7ffffbf7f0156ad5ffffffeffffffffffead5ab57ffffe03e80fa03ee601f407d01f7300fa03e80fb9807d01f407dcc03e80fa03ee601f407d01f7300fa03e80fb9807d01f407dcc03e80fa03ee6cdff37fcdff366ff9bfe6ff9807d01f407dcdf7efdfbf7effcdff37fcdff300fbfbff8fbf807dfdffc7dfc03efeffe3efe01f7f7ff1f7f00fbfbff8fbf807dfdffc7dfc03efeffe3efe01f407d01f7300fa03e80fb9807df1f7f7ffc03ef8fbfbffe01f407d01f7300fbdffd5fbdc07df1f7f7ffc03e80fa03ee601f407d01f7300fbdffd5fbdc07deffeafdee03e80fa03ee601f7c7dfdfff00fbdffd5fbdc07dabf7bffee03ed5fbdfff701f6afdefffb80fb57ef7ffdc07dabf7bffee03ed5fbdfff701f6afdefffb80fa03e80fb9807d01f407dcdf7efdfbf7efffbf7efdfbf7f80fa03e80fb9b37fcdff37fcdf7efdfbf7eff01f7f7ff1f7f00fbfbff8fbfb37ffdfff7ffd9bffefffbffe01f7f7ff1f7f7dfbffffdfbff37ffdfff7ffc03ed5fbdfff701f6afdefffbe6ffdfff7ffdf37fefffbffee03ed5fbdfff7fbf7efdfffffe6ffdfff7ffdc07dfdffc7dfc03efeffe3efefbf7ffffbf7ffdfbffffdfbfc07dfdffc7dfd9bffefffbffefbf7ffffbf7f80fb57ef7ffdc07dabf7bffeff7efdfbffffffbf7efdfffff80fb57ef7ffdf37fefffbffeff7efdfbfffff00000000000000000337dfbf400000000000000000cdf7efd00000000000000000337dfbf400001f7366cc0000000000000000066fbf7e80fe03f80fe0007ffbffefffa00066cc03ee60003366fbf7f80ff9bfe6ff98000fdf8055fc03c7efdf7eff0003f7e0157f00f1fbf7dfbfc000fdf8055fc03c7efdf7eff01dff7fcddff0000000000000000019befdfa00000abfbf7eefdfbf7ffffff8f1e3c78f1e3c78f1fbefdfbe3c78fbfbf7e00000000000000000337dfbf400001faad5abe3c78fdf7efdefdfbf7efdfbf7efdfbffffffbf7efffbf7ee00055aa03f5501deaf7fbffe800156a80fd54077abdfefffa00055aa03f5501deaf7fbffe80f157ee6fddc00000000000000000cdf7efd00000000003f80019b37dfbfc000fbf4066fa03ffdfff7ffd0003efdcd9bf8001fbf00abf8078fdfbefdfe03ffefffbffeeffffffffffff8f1fbf78fbfbc78fdfbefdffe3ffefffbffe0002ad501faa80ef57bfdfff407fabfeaffabe3ffdfff7ffdefdfbf7efffbf7efdfbffffffbffefffbffee0007efc02afe01e3f7efbf7f8001fbf55abffc78fdfbefdffdfbffffdfbffeffffffffffff7efffff7effc000ab5407eaa03bd5eff7ffd0002ad5fdfbff7efdfbffffffc78fbf7c7efbe3ffdfff7ffdf1e3efdfdfbf800000000000000001f7366cc000000000000000007dcd9b3000000000000000001f7366cc00000cdf7efd000000000000000003ee6cd9807f01fc07f0003fe6ff9bfe60003efd019be8001f7ee6cdfc07ffbffefffa0007efc02afe01dff7fcddff0001fbf00abf8077fdff377fc0007efc02afe01dff7fcddff00f1fbf7dfbfc00000000000000000fb9b3660000055fdfbf78f1e3efefdfbbf7efdfbf7efdfbf7ffdfbf7efdfbf7fffff800000000000000001f7366cc00000fd56ad5efdfbffefdfbf8f1e3c78f1e3c78f1f7f7efde3c78fdf7efd0002ad501faa80f157ee6fddc000ab5407eaa03c55fb9bf770002ad501faa80f157ee6fddc077abdfefffa000000000000000007dcd9b300000000001fc000fbf7366fe00066cc03ee601ff37fcdff300019b37dfbfc000fdf8055fc03bfeff9bbfe01fff7ffdfff78fffbffefffbbf7ffffbf7ffdfbffffdfbffefffffffffff800156a80fd54078abf737eee03fd5ff57fd5efffbffefffbf8f1f7ef8fdf7c78fbf7f7effe3ffdfff7ffd0003f7e0157f00effbfe6eff8000fdfaad5ffdfbffffdfbfff1e3f7ef1f7f78fffbffefffbc78fdfbefdfe00055aa03f5501e2afdcdfbb800156afefdffc78fbf7f7effdfbf7efdfff7efffbffefffbf7efdfbfffffc0660198066fa03300cc0337d0198066019be80cc03300cdf40660198066fa03300cc0337d0198066019be80cc03300cdf40660198066fbf7ffdfff7ffdfbffefffbffe80cc03300cdf7366cd9b366fff7ffdfff7ffd019bf7eefdff80cdfbf77effc066fdfbbf7fe0337efddfbff019bf7eefdff80cdfbf77effc066fdfbbf7fe03300cc0337d0198066019be80cddfbfefdfc066efdff7efe03300cc0337d019bc7eabdfe80cddfbfefdfc0660198066fa03300cc0337d019bc7eabdfe80cde3f55eff40660198066fa03377effbf7f019bc7eabdfe80cd57bf8fdf4066abdfc7efa03355efe3f7d019aaf7f1fbe80cd57bf8fdf4066abdfc7efa03355efe3f7d0198066019be80cc03300cdf7366cd9b366ff9b366cd9b37f0198066019befdfff7ffdfff7366cd9b366fe0337efddfbff019bf7eefdfffdfffffffffffeffffffffffe0337efddfbffcd9bf7eefdfffdffffffffffc066abdfc7efa03355efe3f7dfbffefffbffefdfff7ffdfff4066abdfc7efb9b377effbf7ffbffefffbffe80cdfbf77effc066fdfbbf7ff9b37efddfbffcd9bf7eefdff80cdfbf77efffefffffffffff9b37efddfbff019aaf7f1fbe80cd57bf8fdf7366efdff7eff9b377effbf7f019aaf7f1fbefdfff7ffdfff7366efdff7efe000000000000000000001fc00000000000000000000007f00000000000000000000001fc00001fff8001fc000000000000000000003f8001fc07f01fc000fe03f80fe000000003ffffe0000001fffff01ffffffffff8001fbf00abfbf7efdfbf7ffc0007efc02afefdfbf7efdfff0001fbf00abfbf7efdfbf7ffd56affff56aff000000000000000000000fe000000157f7efc02a80abfbffe01f807e01faa80fc03f55ff5407efffff7efe000000000000000000001fc0000003f55ab5407e01faaffaa02a80aa02afe0154055fdfff00abfffd5abfc000ab5407eab56ad5ab57fd50002ad501faad5ab56ad5ff54000ab5407eab56ad5ab57fd5fdfbffffdfbf8000000000000000000007f0000000000007f0000000fffff800003f80000007f01fc07f000007ffe0007f0003f7e0157f7efdfbf7efff807ffdfff7ffdfbffefffbffe01fbf7effffffefdfbf7ffffeaffffffffffe00055aa03f55ab56ad5abfea80ff57fd5ff56affabfeaffaa02ad5abfffffab56ad5ffffffeffffffffffc000fdf8055fdfbf7efdfbffe0003f7eab57ffefdfbf7ffffc055fdfc055fdfbffefffbffeab57fffab57f800156a80fd56ad5ab56affaa00055abfbf7fab56ad5fffff80fd57f80fd56affabfeaffabfbf7ffffbf7f01f407d01f7300fbffffdfbfc07d01f407dcc03efffff7eff01f407d01f7300fbffffdfbfc07d01f737fcc03e80fa03ee601f7ffffbf7fe6ff9bfe6ff9b37fffffffffe03ee6fe03ee6fbf7ffffbf7fe6ff9bfe6ff9807dfdffc7dfd57efffff7eff01f7f7ff1f7f55fbffffdfbfc07dfdffc7dfd57efffff7efffdfff7ffdfff00fa03e80fb9807dffffefdfe03ef8fbfbffeeffffffffffff8fbe3ef8fbfbc7dffffefdffe3ef8fbfbffe01f407d01f7300fbffffdfbfc07deffeafdefe3efffff7effefffbffefffbf7fffffffffffbffefffbffee03ed5fbdfff7fdffffffffff80fb57ef7ffdff7fffffffffe03ed5fbdfff7fdffffffffffd5fb57ef7ffdc07d01f407dcc03efffff7efffbf7efdfbf7ffdfbffffdfbfc07dfbf7fffff9bfffffffffffbf7efdfffff80fbfbff8fbfaafdffffefdff9bffefffbffeeffffffffffff8fbfbff8fbfbefdffffefdfffbffefffbffe01f6afdefffbfefffffffffff37fefffbffeffbffffffffffefffbffefffbfffffffffffffbffefffbffee03efeffe3efeabf7ffffbf7ffdfbffffdfbffefdffffefdffdfffffffffffefffffffffffffffffffffffc07dabf7bffeffbfffffffffffbf7efdffffffffffffffffffc7dfbf7ffffffbfffffffffffbf7efdfffff80cc03300cdf4066ffff366fe03300cc0337d019bfffcd9bf80cc03300cdf4066ffff366fe03300cdf7ffd0198066019be80cdfffe6cdffefffbffefffbf7ffffffffff019beff019bee6cdfffe6cdffefffbffefffa0337efddfbffabdffffefdff80cdfbf77effeaf7ffffbf7fe0337efddfbffabdffffefdfffefdfbf7ffffc0660198066fa0337fff9b37f019bbf7fdfbff8fdffffefdffbf7efdfbf7ffdfbffffdfbffefdfbf7fffff80cc03300cdf4066ffff366fe03378fd57bfdefdffffefdfff8fde3f78fdf7c7efffff7effe3f78fdf7ffd019aaf7f1fbefefdffffefdfc066abdfc7efbfbf7ffffbf7f019aaf7f1fbefefdffffefdfeaf7abdfefffa03300cc0337d019bfffcd9bfe6cd9b366cdff366ffff366fe03366cdffffffbffffffffffe6cd9b37ffffc066fdfbbf7ff57bffffdfbfffbfffffffffffdfffffffffffbf7ffffbf7ffdfbffffdfbffffffffffffff80cd57bf8fdf7f7efffff7efff7ffdfff7ffdfffffffffffff8fdf7ff8fdf7f7efffff7efff7ffdfff7ffd019bf7eefdffd5efffff7efff366fdfbbf7ffdfbffffdfbfff1fbf7effffffdffffffffffff7efdfbffffe03355efe3f7dfdfbffffdfbfe6cddfbfefdfff7efffff7effdfbf7efffffffffffffffffff7efdfbfffffc07d01f407dcc03e80fb9bfe601f407d01f7300fa03ee6ff9807d01f407dcc03e80fb9bfe601f7ffffbf7f80fa03e80fb9807d01f737fcd9bfe6ff9bfe6cdff37fcdff300fbf7effffffefdfbf7fffff9bffffffffff01f7f7ff1f7f7efffbffefff807dfdffc7dfdfbffefffbffe01f7f7ff1f7f7efffbffefffaafdffffefdfe03e80fa03ee601f407dcdff300fbe3efefffbc7df1f7f7ffddfff7ffdfff7efffbffefffbf7ffffffffffc07d01f407dcc03e80fb9bfe601f7bffabf7bf7ffdfff7ffdfc7df1f7c7dfde3ef8fbfbffef1f7ffffbf7f80fb57ef7ffdeafdabf7bffee03ed5fbdfff7abf6afdefffb80fb57ef7ffdeafdabf7bffeffbffffffffff01f407d01f7300fa03ee6ff9befdfbf7efdfff7efdfbfffff01f737f01f7366ff9bfe6ff9befdffffefdfe03efeffe3efefdfff7ffdfff66fffbffefffbf7ffdfff7ffddffffffffffffffffffffffff7ffffffffffc07dabf7bffef57ed5fbdfff7cdffbffefffbf7ffdfff7ffdfc7dfbf7ffffff7efdfbffffffdffffffffff80fbfbff8fbfbf7ffdfff7ffdf7efffff7efffffffffffffff8fbfbff8fbfbf7ffdfff7ffdf7efffff7eff01f6afdefffbd5fb57ef7ffdfefdfbf7ffffff7efdfbfffffefffbffefffbf7ffdfff7ffdffffffffffffe03300cc0337d0198066fbffe80cc03300cdf4066019befffa03300cc0337d0198066fbffe80cdfffe6cdfc0660198066fa03300cdf7ffdfbffefffbffefdfff7ffdfff4066cd9bfffff9b366cdffffffbffffffffff80cdfbf77effff7efdfbffffe0337efddfbfffdfbf7efffff80cdfbf77effff7efdfbfffff57bffffdfbff0198066019be80cc0337dfff4066efdff7effdfbf7efffffff1fbc7ef1fbef8fde3f7dfff7c7efffff7efe03300cc0337d0198066fbffe80cde3f55eff7c7ef1fbefffbdfbf7efdfbffefdfbf7ffffff7efffff7effc066abdfc7efb57bd5eff7ffd019aaf7f1fbed5ef57bfdfff4066abdfc7efb57bd5eff7ffdfdfbffffdfbf80cc03300cdf4066019befffb9b366cd9b37fcd9b366fffff80cdf7f80cdf7efffbffefffb9b37fff9b37f019bf7eefdfffefdfbf7fffffeffffffffffffffffffffffff1fbf7effffffefdfbf7fffffeffffffffffe03355efe3f7dabdeaf7fbffefdfff7ffdfff7efffbffefffbdfbf7effffffefdfbf7fffffffffffffffffc066fdfbbf7fffbf7efdfffffcd9bf7eefdfffefdfbf7fffffbf7ffffbf7ffffffffffffffefdffffefdff80cd57bf8fdf6af7abdfefffb9b377effbf7fefdfbf7ffffff8fdf7ff8fdf7efffbffefffbfbf7ffffbf7f
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem blockCheck0 : joinBits bad [0,1,2,3] = badValues0 := by rfl
private def badValues1 : Nat := 0x3ffffffffff01ffffffffff800000000000007f01fc07f01ffffffffffff00ad5aa54ac0aa56ad52a560552b56a952b02a95ab54a958154ad5aa54ac0aa56ad52a560552b56a952b02a800000000000000000000000056ad58154a952b56ac0aa54a8000000000000ad5ab540408156ad58154a950000000000000000000000000ad5ab540408156ad5aa0204080000000000015ab560552a54ad5ab540408156ac08156a80ab56040ab54055ab02055aa02ad58102ad50156ac08156a80ab56040ab54055ab02055aa020000000000000000000000007f01fc07f01fff80fe03f80fe000000000000ffffffffffc07f01fc07f01fd5ab54a958154ad5aa54ac0aaffffffffffd57fffffffffea95ab54a958155fd5ff55fc0ffffffffffffd52b56040ab54055ab02055aa03ffffffffff81ffffffffffc0ab56040ab5407fabfe07faaffffffffffff8156ad52a560552b56a952b02abfabfeabf81fffd5ff55fc0ff56ad52a560557fffffffffeabfabfeabf81fead58102ad50156ac08156a80ff57fc0ff55fffabfe07faafead58102ad501ffffffffffc0ff57fc0ff55fc000000000001ffffffffc07f0000000000007ffffffff01fc000000000001ffffffffc07ffffc000fffc00000000000003ffffffff80ffffffffffff80fffffffffffffffffff800003ffffffff80ffffffffffff8056ad52a560557ffffffff03fd5ab54a958155ffffffffc0ff56ad52a560557ffffffff03fffff54abfff54000000000000ffffffffe03fab56ac0aa54abffffffffaafeac0ab02ac0aaffffffffe07ffffeac0fffea8000000000001ffffffffc07f56ad5aa02040fffffffff03fd5aa56a95aa03ffffffffd57ffffd5aafffc0ab56040ab5407ffffffffaafead58102ad501ffffffffeabfab56040ab5407ffffffffaafffff8103fff810000000000007ffffffff01fff80fe03f80ffffffffffc07ffffff80ffffffffffffffffffffffe03ffffead5aa54ac0aaffffffffe07fffffffffffeabffffffffffffffffffeac0aaffffffffe07fffffffffffea95ab02055aa03ffffffffd57fffffffffffc0fffffffffffffffffffd5aa03ffffffffd57fffffffffffc0ab56a952b02abffffffff81fffd5ff55fc0ffffffffffe07ffffffd57ffffffffffffffffffffff55fffff56ac08156a80fffffffff55fffabfe07faaffffffffffd57ffffff81ffffffffffffffffffffffe07ffffe6cc9b326cc823664d99366411b326cc9b3208d993664d99046cc9b326cc823664d99366411b326cc9b3208d993664d99046cc9b326cc82ffffffffffc17fffffffffe08d993664d9905fccff33fccffffffffffffc13f7efdfbb32a9fbf7efdd9954fdfbf7eeccaa7efdfbf766553f7efdfbb32a9fbf7efdd9954fdfbf7eeccaa3664d99366411b326cc9b3209fbf7665fbf54fdfbb32fdfaa3664d99366413f7efdf9f321dfbf7665fbf546cc9b326cc823664d99366413f7efdf9f321dfbf7efcf990e6cc9b326cc827efdd997efd53f7efdf9f321dfbf3e65fbf0efdf9f32fdf877efcf997efc3bf7e7ccbf7e1dfbf3e65fbf0efdf9f32fdf877efcf997efc39b326cc9b3208d993664d9905fccff33fccfffe67f99fe67f9b326cc9b320bffffffffff05fccff33fccff7efdfbf766553f7efdfbb32abffffffffff55ffffffffffaa7efdfbf766557f7ffdfff33ffffffffffff54fdf9f32fdf877efcf997efc3ffffffffffe1fffffffffff0efdf9f32fdf87fefff99fefffffffffffffe1dfbf7efdd9954fdfbf7eeccaafefffbffe67fff7ffdfff33fdfbf7efdd9955ffffffffffaafefffbffe67fbf7e7ccbf7e1dfbf3e65fbf0ffdfff33fdffffefff99fefffbf7e7ccbf7e1fffffffffff0ffdfff33fdfff0000000000001b366c11932640000000000006cd9b0464c990000000000001b366c1193264d9b366410204000000000000366cd823264cffffffffffe03ffffffffff326cd82046cc82fe6ff82fe67fffffffffffe095ab54a958154fddbf54fccbf56ad52a560553f76fd53f32fd5ab54a958154fddbf54fccbf7efdfbf5e1d50000000000000d9b3608c9932ad5ab02a952a7efdf877efdf8810204081021dbb76a8c9932eddbb32a952a0000000000001b366c11932655ab56a808102eddbb5464c990e1c3870e1c3bf7efc3bf7efdfbf7efc3870ead58102ad5017efcf877efccab56040ab5405fbf3e1dfbf32ad58102ad5017efcf877efccbf767ccaf541c0000000000006cd9b0464c99fe03f80fe03fff37fc17f33fcd9b3264d8233ffffffffff99fe6ff99fe0bfab56a952b02a9fbb7ea9f997fffffffffffaaffffffffffdfbb76a953b32abfbbfeabf99ffffffffffffaa56ac08156a80bf7e7c3bf7e67ffffffffff03ffffffffff997efc3877efc3ff7ffc3ff7fffffffffffff0ead5aa54ac0aa7eedfaa7e65fff57fd57f03fffbbfeabf99fefdfbf7efc3bfffffffffffdfff7ffdfff0ffd5ab02055aa02fdf9f0efdf99feaff81feabfff7ffc3ff7ffddbb3265daa33ffffffffff99feeff99feabf8000000000000d9b366410204000000000000366cd99040810000000000000d9b3664102046cd9b0464c990000000000001b366cc82040bffffffffff01ffffffffff82366cc993608cff37fccff05ffffffffffff32ad5aa54ac0aa7efdfbf5e1d52b56a952b02a9fbf7efd78754ad5aa54ac0aa7efdfbf5e1d53f76fd53f32fc0000000000006cd9b320810256ad58154a953b76eccaa54a83870e1c3870efdfbf7e1c3877efdf877efdf8000000000000d9b366410204ad5ab54040817efdfbf0e1c38810204081021dbb766552a54eddbb5464c9956ac08156a80bf767ccaf541d5ab02055aa02fdd9f32bd50756ac08156a80bf767ccaf541dfbf3e1dfbf32000000000000366cd99040817f01fc07f01fff9bfe67f82fe6cd82046cc82ffffffffffc17f37fc17f33fd5ab54a958154fdfbf7ebc3aaffffffffffd57fffffffffea9fbf7efdf877ffdfff7ffc3ffffffffffffdfab56040ab5405fbb3e657aa0fffffffffff81ffffffffffc3bb7664cbb5467fbbfe67faaffffffffffff9956ad52a560553f7efdfaf0eabfabfeabf81fffdfff7ffc3ff76ed52a766557fffffffffeabfbbfeabf99fead58102ad5017eecf995ea83ff57fc0ff55fffbbfe67faafefdf870efdf87ffffffffffc3ff7ffc3ff7ffcd823608d82326c11b046c1193608d823608c9b046c11b0464d823608d82326c11b046c1193608d823608c9b046c11b0464d823608d8233ffffffffff99ffffffffffcc9b046c11b0467f82fe0bf82ffffffffffff997ebdfaa7e1dfbf5efd53f0efdfaf7ea9f877efd7bf54fc3bf7ebdfaa7e1dfbf5efd53f0efdfaf7ea9f877e6c11b046c1193608d823608cbf5efc3bf54fdfaf7e1dfaa7e6c11b046c1197ebddaa3e1ccbf5efc3bf54fcd823608d82326c11b046c1197ebddaa3e1ccbf5eed51f0e64d823608d8232fd7bf0efd53f7ebddaa3e1ccbf5e7c3bb5465faf3e1ddaa32fd79f0eed5197ebcf8776a8cbf5e7c3bb5465faf3e1ddaa32fd79f0eed5193608d823608c9b046c11b0467f82fe0bf82fffc17f05fc17f3608d823608cffffffffffe67f82fe0bf82fefd7bf54fc3bf7ebdfaa7e1dfffffffffffeffffffffffff7efd7bf54fc3bffebffaafe1ffffffffffffefdfaf3e1ddaa32fd79f0eed519ffffffffffccffffffffffe65faf3e1ddaa33fd7ff0ffd57fffffffffffccbf5efd53f0efdfaf7ea9f877ffd7ff55fc3fffebffaafe1ffbf5efd53f0effffffffffff7ffd7ff55fc3ff7ebcf8776a8cbf5e7c3bb5467faffe1ffaafffd7ff0ffd57f7ebcf8776a8cffffffffffe67faffe1ffaafe000000000000fffc000fffc00000000000003fff0003fff00000000000000fffc000fffc07ffffffff01fc000000000001fff8001fff80ffffffffffc07fffffffffe03ffffe03ffffffffff01fffffffffffffffffab56a952b02abfff54abfff54ad5aa54ac0aafffd52afffd52b56a952b02abfff54abfff55ffffffffc0ff0000000000007ffe0007ffe015ab560552a55fffab03fffaa56a95aa56a80fffead57ffe07ffffffffaafe000000000000fffc000fffc02b56ad5010207fff56abfff02ac0ab02ac0aafffd581fffd57ffffffff03fd5ab02055aa03fff8103fff8156ac08156a80fffe040fffe055ab02055aa03fff8103fff81ffffffffeabf8000000000003fff0003fff01fc07f01fc07ffffff80ffffffffffff800003ffffffffff01ffffffffc07f56ad52a560557ffea957ffeabffffffffff55ffffffffffaafffffaaffffffffffd57ffffffffffffffffead58102ad501fffc081fffc0ffffffffffe07ffffffffff03fffff03ffffffffff81fffffffffffffffffd5ab54a958155fffaa55fffaafeaffaafe07ffffffd57fffffffffffd58155ffffffffffaaffffffffe07fab56040ab5407fff0207fff03fd5ff03fd57ffffff81ffffffffffffab5407ffffffffff03ffffffffd57f3664d99366417ffffffff33fcd993664d9905ffffffffccff3664d99366417ffffffff33fffff3667fff046cc9b326cc82ffffffffe67fffffffffffe0bffffffffffffffffffe6cc82ffffffffe67fffffffffffe09fbf7efdd9955ffffffffccff7efdfbf766557ffffffff33fdfbf7efdd9955ffffffffccfffffdfbffffd51b326cc9b320bffffffff99fefdfbb32fdfaaffffffffefffbb32eccbb32abffffffff99fffffbb33fffaa3664d99366417ffffffff33fdfbf7efcf990fffffffffccff7efdfbf7efc3fffffffff7ffffff7efffff0efdf9f32fdf87ffffffffefffbf7e7ccbf7e1fffffffffbffefdf9f32fdf87ffffffffeffffffe7ccfffe1cd993664d9905ffffffffccfffe67f99fe67ffffffffff33ffffffe67ffffffffffffffffffffff99fffffbf7efdfbb32abffffffff99ffffffffffffaafffffffffffffffffffbb32abffffffff99ffffffffffffaa7efcf997efc3fffffffff7fffffffffffff0ffffffffffffffffffff7efc3fffffffff7fffffffffffff0efdfbf7eeccaaffffffffe67fff7ffdfff33ffffffffff99fffffff7fffffffffffffffffffffffdffffffdfbf3e65fbf0fffffffffdffffefff99feffffffffffff7fffffffe67ffffffffffffffffffffff99fffff9b046c11b0467ffffffff82fe6c11b046c119ffffffffe0bf9b046c11b0467ffffffff82fffff9b05fff993608d823608cfffffffff05ffffffffffff33fffffffffffffffffff3608cfffffffff05ffffffffffff32fd7bf54fc3bfffffffffe1ffbf5efd53f0effffffffff87fefd7bf54fc3bfffffffffe1fffffefd57ffefcd823608d8233ffffffffc17f7ebdf877ea9ffffffffff55fdf877e1df877fffffffffc3fffffdf87fffdf9b046c11b0467ffffffff82fefd7bb547c399ffffffffe1ffbb54ed53b5467ffffffffaafffffbb55fff997ebcf8776a8cfffffffff55fdfaf3e1ddaa33ffffffffd57f7ebcf8776a8cfffffffff55fffff3e1ffff326c11b046c119ffffffffe0bfff05fc17f05ffffffffff82fffffff05ffffffffffffffffffffffc17ffffdfaf7ea9f877fffffffffc3ffffffffffffdffffffffffffffffffffdf877fffffffffc3ffffffffffffdfbf5e7c3bb5467ffffffffaaffffffffffff99fffffffffffffffffffbb5467ffffffffaaffffffffffff997ebdfaa7e1dffffffffff0ffffaffeabf87ffffffffffc3fffffffaaffffffffffffffffffffffeabffffefd79f0eed519ffffffffeabfff5ffc3ff55ffffffffffaafffffff0fffffffffffffffffffffffc3fffffcd993664d9905fff9b33fff823664d99366417ffe6ccfffe08d993664d9905fff9b33fff82ffffffffe67f9b326cc9b320bfff3667fff05ffffffffff82ffffffffffc17ffffccffffffffffe67fffffffffffffffff7efdfbf766557ffefdffffea9fbf7efdd9955fffbf7ffffaa7efdfbf766557ffefdffffeabffffffff99fe6cc9b326cc82fffcd99fffc13f7eeccbf7eabfff7667fff54fdfbf7efdf87fffdfbffffc3fffffffff7ffcd993664d9905fff9b33fff827efdfbf3e643fffefdffffe1dd997665d9955fffbb33fffaaffffffffe67fbf7e7ccbf7e1ffff3e67fff0efdf9f32fdf87fffcf99fffc3bf7e7ccbf7e1ffff3e67fff0fffffffffdfff3664d99366417ffe6ccfffe0bf99fe67f99fffffff33ffffffffffff366417fffffffffe0bffffffff99fefdfbf7eeccaafffdfbffffd57fffffffffeabffffffffff55fffff7fffffffffffbffffffffffffffffffdfbf3e65fbf0ffff9f33fff87ffffffffffc3ffffffffffe1fffffe67ffffffffff33fffffffffffffffffbf7efdfbb32abfff7efffff55fdfff7ffccfffffffbfffffffffffffbb32abffffffffff55ffffffffccff7efcf997efc3fffe7ccfffe1ffbffe67fbffffffff33ffffffffffff7efc3ffffffffffe1fffffffffbffe6c11b046c119fffcd82fffcc9b046c11b0467fff360bfff326c11b046c119fffcd82fffccfffffffff05fcd823608d8233fff9b05fff99ffffffffffccffffffffffe67ffffe0bffffffffff05fffffffffffffffffbf5efd53f0efffff7eabfff7efd7bf54fc3bffffdfaafffdfbf5efd53f0efffff7eabfff7fffffffffc3ff3608d823608cfffe6c17ffe65faf7e1dfaa7ffffbf0ffffbf76a9daa76a8cfffeed57ffe67ffffffffaafe6c11b046c119fffcd82fffccbf5eed51f0e67fff76abfff32fc3bf0efc3bffffdf87fffdffffffffff0ffdfaf3e1ddaa33fff9f0ffff997ebcf8776a8cfffe7c3fffe65faf3e1ddaa33fff9f0ffff99ffffffffeabf9b046c11b0467fff360bfff33fc17f05fc17ffffff82ffffffffffff9b0467ffffffffff33ffffffffc17f7ebdfaa7e1dffffefd57ffeffffffffffff7fffffffffffbffffffaaffffffffffd57ffffffffffffffffefd79f0eed519fffcf87fffccffffffffffe67ffffffffff33fffff0fffffffffff87fffffffffffffffffdfaf7ea9f877ffffbf55fffbffebffaafe1fffffffd57fffffffffffdf877fffffffffffbfffffffffe1ffbf5e7c3bb5467fff3e1ffff33fd7ff0ffd57ffffff87ffffffffffffbb5467ffffffffff33ffffffffd57f
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem blockCheck1 : joinBits bad [4,5,6,7] = badValues1 := by rfl
private def badValues2 : Nat := 0x1fc07f01fff80fe03f80fffc07f01fc07f0003f80fe03f8001fc07f01fff80000000001fc07f01fc07f000002a54000aa000152a000550000a950002a800054a8001540002a54000aa000152a000550000a950002a800000ad5ab560000056ad5ab000000154a950000000aa54a800000ad5ab56000005404081000000154a950000015ab56ac00000ad5ab56000005404081000002a020408000015ab56ac000000552a54000005404081000008100a808000040805404000020402a02000010201501000008100a808000040805404000020402a0203f80fe03fff01fc07f01fff80000000001fc0000000000fe03f80fe03fff01fc07f01fc000000000001fc07f55fd5fffe03faafeaffff01fd57f55fd500feabfaafea807f55fd5fffe0002a54040ff01fd57f55fd500fe07fabfffc07f03fd5fffe03f81fe07f8101fc0ff03fc080fe07fabfffc000020552afe03f81fe07f8101fd57f57fff80feabfabfffc00054a8081fe0002a54040ff01fd57f57fff80feabfaafea800054a8081fe03f81feaffff01fc0ff57fff8000040aa55fc000020552afe03f81feaffff01fc0ff03fc08000040aa55fc000fffc07ffe0007ffe0007f0003fff01fff8001fff8001fc000fffc07ffe0007ffe0007f000000001fc000ffffffffffc07fffffffffe03ffffffffff01ffffffffff80fffff80fffc000fffc000fe03f80fe03f8056affff57fff8103fff8103fd5abfffd5fffe040fffe040ff56affff57fff8103fff8103fd52a54a957f54015fffeaffff00affff56aff8057fffaafffc02afffd52afe000fffeaffff0007fff0207f8002000aafea802bfffd5fffe015fffead5ff00affff03fff8003fff8103fc02afffd5fffe0157ffea957f00a802a03fc0ab57fffabfffd52afffd52afead5fffeaffff54abfff54abfab57fffabfffd52afffd52afe040810207f8101ffffffffff80ffffffffffc000ffffffffe0007ffe0007f01ffffffffff80ffffffffffc0000003ffffeafffffffffff03ffffffffffabffffffffffc0ffffffffffeafffffeaffff0207fff0207faafeabfaafea95ffffffffffeabffffffffff57ffffffffffaaffffffffffd5fffffd5fffea957ffea957f03fc0ff03fc0abffffffffffc0ffffffffffead5fffffffff0207fff0207fabffffffffffc0ffffffffffea952a55fffff57ffffffffffaaffffffffffd5abffffffffea957ffea957f57ffffffffffaaffffffffffc0810207ffffe00c803200c82006401900641003200c80320801900640190400c803200c82006401900641003200c803208dff37fcdfffe6ff9bfe6ffff05fc17f05fc102fe0bf82fe08dff37fcdfffe64c993264cff05fc17f05fc10032a9f8832a801954fc4195400caa7e20caa006553f106550032a9f8832a801954fc4195400caa7e20caa00647bf56fd780323dfab7ebc019106553f5400c8832a9faa00647bf56fd780321df81321c019106553f5400c8f7eadfaf00647bf56fd780321df81321c0190efc0990e00c8f7eadfaf006441954fd500321df81321c01902643bf0e00c81321df8700640990efc3803204c877e1c01902643bf0e00c81321df8700640990efc39bfe6ff9bfffcdff37fcdfffe64c993264cff3264c993267f9bfe6ff9bfffc17f05fc17f0464c993264cff37fdfff77fff9bfefffbbfffc17f55fd57f540bfaafeabfaa37fdfff77fff9932fdf9933fc17f55fd57f546ff9ffefffff37fcfff7ffff82fe1ff87fe1c17f0ffc3ff0e6ff9ffefffff3264c997efff82fe1ff87fe1cdff7ffddfffe6ffbffeeffff3265fbf3267f9932fdf9933fcdff7ffddfffe0bfaafeabfaa3265fbf3267f9bfe7ffbffffcdff3ffdffffe64c9932fdfff3264c997efff9bfe7ffbffffc17f0ffc3ff0e64c9932fdfff000001b366cd8000001193264000006cd9b36000000464c99000001b366cd800000119326400000641020403f9bfe6ffff01fcdff33fff80fe6ff9bfe6c07f33fccff3203f82fe6ffff00001023267f80fe0bf82fe0800f54fcd9f7e0042a5464cbf003d53f367df8010a951932fc00f54fcd9f7e0042a5464cbf001d53f041d50f1e3dfbf7efc78f1ebdfbf7e3c78f3efdfbf0e1c3877efdf881021dbb76ec40810a8c99322040832a952a1e3c7bf7efdf8f1e3d7bf7efc78f1efcf9f3e204085464c990e1c3bf7efdf870e1c3bf7efc3870efc3870e007813e6df9f001c08732fcc801e04f9b7e7c007021ccbf32007813e6df9f001c08732fcc801004c82541c07f37fcdfffe03f9bfe67fff0000d9b366ff80000811933fc07f33fcdfffe03f99fe67f990000c99040bf8ffefffbffffc7ff7ffdffffe3ffbffefffbf0ffdfff7ffdf88feabfbbfffc40854a8c99fe23faafeabfaa1ffcfff7ffff8ffe7ffbffffc7ff3ffcfff3e23f99fe67f990ffc3ff7ffff870e1c3bf7ffc3ff0ffc3ff0e3ffbffefffff1ffdfff7ffff8f1efdf9f3ffc40854a8c99fe1ffbffefffff0ffdfff7ffdf870efdf870ffc7ff3ffdffffe3ff9ffefffff1e3cf9f7efff870e1c3bf7ffc47f33fddfffe23f99fe67f991020c9954abf800000d9b366c00000641020400000366cd9b000001904081000000d9b366c000006410204000000464c9901fcdff37fff80fe6ff82fffc07f37fcdff3603f82fe0bf8201fccff37fff800064c8205fc07f33fccff32007aa7e6cfbf001d53f041d5001ea9f9b3efc00754fc10754007aa7e6cfbf001d53f041d50010a951932fc78f1efdfbf7e3c78f7ebd7af1e3c79f7efdf881020caa54a83870efdfbf7e1c3877e1c3870e1c3877efdf8f1e3dfbf7efc78f1efd7af5e3c78f7e7cf9f0e1c3bf0e1c3881021dbb76ec408106552a54204085464c99003c09f36fcf801004c82541c00f027cdbf3e004013209507003c09f36fcf801004c82541c007021ccbf3203f9bfe6ffff01fcdff05fff80006cd9b37fc0003264102fe03f82fe6ffff01fc17f05fc100000811933fc7ff7ffdffffe3ffbffebffff1ffdfff7ffdf88feabfaafea83ff7ffdffffe1c3bf7e1c3ff0ffdfff7ffdf8ffe7ffbffffc7ff3ffd7fffe3ff9ffe7ff9f0ffc3ff0ffc388fe67fbbfffc408326552afe23f99fe67f991ffdfff7ffff8ffefffaffffc78f7efcf9ffe1c3bf7e1c3ff11fd57f77fff88feabfaafea840854a8c99fe3ff9ffefffff1ffcfff5ffff8f1e7cfbf7ffc408326552afe1ff87fefffff0ffc3ff0ffc3870e1c3bf7ffc00200080023200100040011900080020008c800400100046400200080023200100040011900080020008c9bfe6ff9bfffcdff37fcdfffe67f99fe67f9933fccff33fcc9bfe6ff9bfffc1020408102fe67f99fe67f99000952a0e1df8004a95070efc00254a83877e0012a541c3bf000952a0e1df8004a95070efc00254a83877e0010f5ead7bf00087af56bdf80041c3aa54fc0020e1d52a7e0010f5ead7bf000842a021cc80041c3aa54fc0021ebd5af7e0010f5ead7bf000842a021cc8004215010e640021ebd5af7e001070ea953f000842a021cc8004043885464002021c42a32001010e21519000808710a8c8004043885464002021c42a32001010e2151937fcdff37fff9bfe6ff9bfffc1020408102fe08102040817f37fcdff37fff99fe67f99fe641020408102fe6ffbffefffff37fdfff7ffff99fefffbffefccff7ffdfff7e6ffbffefffff040952a0e1ff99fefffbffefcdff3ffddfffe6ff9ffeeffff33fccff33fcc99fe67f99fe64dff3ffddfffe081070ea957f33fccff33fcc9bfefffbffffcdff7ffdffffe0812a541c3ff040952a0e1ff9bfefffbffffccff7ffdfff7e0812a541c3ff37fcfff77fff9bfe7ffbbfffc1020e1d52afe081070ea957f37fcfff77fff99fe67f99fe641020e1d52afe0007ffe03fff000000001fc00001fff80fffc000000007f000007ffe03fff000000001fc00001fff8001fc07fffffffffe03f80fffffff01ffffffffff80fe03f80fe0007fffffffffe0000001fffff01ffffffffffab57fffabfffd52a54a957f54ad5fffeaffff54a952a55fd52b57fffabfffd52a54a957f54040fffe040ff00affff57fff8056015abfeac02bfffd57ffe0008002abfaa00abfff57fff805401501fe0402afffd52afe015fffeaffff00ac02b57fd58057fff81fffc02a00a80ff02000fffeaffff000400155fd50003fff8103fd5abfffd5fffe040810207f8156affff57fff810204081fe055abfffd5fffe040810207f8154abfff54abf80ffffffffffc07f01ffffffe0007ffffffff0000000fffff80fffff80fffc07f01fc07f000007ffe0007f57ffffffffffaafeabffffffd5ffffffffffeabfaafeabfaa57ffffffffffaa54a957ffffc0ffffffffffeafffffffffff03fc0fffffffabffffffffffc0ff03fc0ff02afffffffffff0204081fffffaaffffffffffd5ffffffffffeabfaafffffff56afffffffffaa54a957ffffd5fffffd5fffeabfaafeabfaa0207fff0207fabffffffffffc0ff03ffffffead5fffffffff0204081fffffabfffffabfffc0ff03fc0ff02a957ffea957f0067fff37fff8033fff9933fc019fffcdfffe00cfffe64cff0067fff37fff8033fff9933fc019006417f046fffffffffff37ffffffffff82ffffffffffc17fffffffffe6fffffe6ffff3267fff3267f82fe0bf82fe095bffffddfffe04cfffe64cff56fffff77fff8133fff9933fd5bffffddfffe04cfffe64cff54fd53f55fd50f7ffffbffffc7bffffdfbffe3dffffefffff0efffff7efff8833fffbbfffc419fffcc99fe20c8832abfaa1efffff7ffff8f7ffffbf7ffc7bffffcffffe20cfffe64cff0efffff7ffff877ffffbf7ffc3bf0efc3ff0eadffffefffff54fffff7efffab7ffffbffffd53ffffdfbffeadffffefffff54fffff7efff813204c87fe1cdffffffffffe6fffffffffff3267ffffffff9933fff9933fcdffffffffffe0bffffffffff3264c99fffffbfffffffffffcfffffffffffebfffffffffff0fffffffffffbbfffffbbfffcc99fffcc99feabfaafeabfaa7fffffffffffbfffffffffffd7ffffffffffeabffffffffff7ffffff7ffffbf7ffffbf7ffc3ff0ffc3ff0effffffffffff3fffffffffffbf7fffffffffcc99fffcc99feffffffffffff0fffffffffffbf7efdffffffdfffffffffffeffffffffffff7effffffffffbf7ffffbf7ffddffffffffffeabffffffffff3264c99fffff8005fff9bfffc002fffc102fe0017ffe6ffff000bfff040bf8005fff9bfffc002fffc102fe001000467f9937ffffffffff9bffffffffffccffffffffffe67ffffffffff37fffff37fff8205fff8205fccff33fccff32ad7fffefffff021ffff0e1ffab5ffffbffffc087fffc387fead7fffefffff021ffff0e1ffaa54a953ffefc7affffdffffe3d7fffebd7ff1ebffff7ffff8855fffaa55fc387fffdffffe1c3fffe1c3ff0e1c3877ffdf8f5ffffbffffc7affffd7affe3d7fffe7ffff0e1ffff0e1ff8855fffbbfffc42afffd52afe215085467f9956bffff77fffaa55fffaa55fd5affffddfffea957ffea957f56bffff77fffaa55fffaa55fc087021ccff326fffffffffff37ffffffffff8205ffffffffc102fffc102fe6fffffffffff33ffffffffff82040817ffffdfffffffffffe7fffffffffff7fffffffffff99ffffffffffdffffffdffffe1c3fffe1c3ff7ffdfff7ffdfbfffffffffffdfffffffffffeffffffffffff7fffffffffffbbfffffbbfffd52afffd52afe67f99fe67f997fffffffffff9fffffffffffd7afffffffffe1c3fffe1c3ff77ffffffffff99ffffffffffd52a54abffffeffffffffffff7fffffffffffaf5fffffffffd52afffd52afeffffffffffff7fffffffffff870e1c3fffffc019fffcdfffe00c80320bf820067fff37fff803200c82fe08019fffcdfffe00c80320bf820067fff3267f9bffffffffffcdff37ffffffe0bffffffffff05fc17f05fc11bffffffffffcc993267ffffe0bffffffffff56fffff77fffaa7ea9faafea95bffffddfffea9faa7eabfaa56fffff77fffaa7ea9faafea8099fffcc99fe3dffffefffff1efc7bf5ffd78f7ffffbffffc419106557f541dffffefffff0efc3bf0ffc3877ffffbf7ffc7bffffdffffe3df8f7ebffaf1efffff3ffff877e1df87fe1c419fffddfffe20c8832abfaa1067fff3267fab7ffffbffffc09902643ff0eadffffefffff02640990ffc3ab7ffffbffffc09902643ff0ea9ffffefdfff37ffffffffff9bfe6fffffffcc99ffffffffe64c9933fffff37fffff37fff82fe0bf82fe08c99fffcc99feffffffffffff7ffdffffffffafffffffffffd57f55fd57f54ffffffffffff7efdfbffffff87ffffffffffdfffffffffffe7ff9ffffffff5fffffffffff87fe1ff87fe1ddffffffffffe64c9933fffff55ffffffffffbfffffffffffdfff7fffffffefdffffffffff7efdfbffffffbbfffffbbfffd57f55fd57f5464cfffe64cff7fffffffffff9ffe7fffffffdfbfffffffffe64c9933fffff7ffffff7ffff87fe1ff87fe1dfbffffdfbffe0017ffe6ffff000800233fcc8005fff9bfffc0020008cff320017ffe6ffff000800233fcc8005fff8205fcdffffffffffe6ff9bfffffff33ffffffffff99fe67f99fe64dffffffffffe0810205fffff33ffffffffffab5ffffbffffd52a54a9fff7ead7fffefffff54a952a7ffdfab5ffffbffffd52a54a9fff7e043fffe1c3ff1ebffff7ffff8f5e3d7bffefc7affffdffffe1c3870efffbf10abfff77fff885421519fe6442afffd52afe3d7fffefffff1ebc7af7ffdf8f5ffff9ffffc42a10a8cff321c3fffefffff0e1c3877ffdf870ffff870ffd5affffddfffe043810e67f9956bffff77fff810e04399fe655affffddfffe043810e67f9954abfff54abf9bffffffffffcdff37ffffffe0817ffffffff0408102fffff9bfffff9bfffccff33fccff320817ffe0817f7fffffffffffbffeffffffffdfffffffffffefffbffefffbf77ffffffffffaa54a957ffffccffffffffffeffffffffffff3ffcffffffffbfffffffffffccff33fccff32ffffffffffff0e1c387fffffbfffffffffffdfffffffffffefffbffffffff5ebfffffffffaa54a957ffffdffffffdffffefffbffefffbf0e1ffff0e1ffbfffffffffffcfff3fffffffebd7fffffffff0e1c387fffffbbfffffbbfffccff33fccff32a957ffea957f
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem blockCheck2 : joinBits bad [8,9,10,11] = badValues2 := by rfl
private def badValues3 : Nat := 0xad58056ac00056ac02b5603fabfeaffff01fd5ff57fff8000ad58056ac07f57fd5fffe03fabfeaffff00015ab00ad58000ad58056ac07f57fd5ff5603fabfeaffab00015ab00ad58000ad5ab57fc07f57fd5ff560002a54000aa000152a0005500feabfabfffc07f55fd5fffe0002a54000aa01fd57f57fff80feabfabfffc00056ac02b560002b56015ab01fd5ff55fff80feaffaafffc00056ac02b5603fabfe07fff01fd5ff55fff8000ad58056ac00056ac02b5603fabfe07fff01fd5ff03fff8000ad58056ac07f57fd57ffe03fabfe07fff000008100a80800004080540407f03fd5fffe03f81feaffff000008100a8080fe07fabfffc07f03fd5fffe0002b56015ab00015ab00ad58000ad5ab57fc00056ad5abfe0002b56015ab01fd5ff57fd58000ad5ab57fc00054a8001540002a54000aa01fd57f55fd500feabfaafea800054a8001540002a54040ff01fd57f55fd50000040805404000020402a0203f81fe07f8101fc0ff03fc08000040805404000020552afe03f81fe07f81000152a000550000a950002a800054a8081fe0002a54040ff000152a0005500feabfaafea800054a8081fe000010201501000008100a808000040aa55fc000020552afe00001020150101fc0ff03fc08000040aa55fc00056ac02b56ad5fffead5ff01fd5ff57fffabffffffffffc02b57ffffffeafffffffffff57fd5fffffff8000ad58056ad5abfffd5abfe03fabfeaffab57ffffffffff8056aff8056ad5abfffd5abfeaffabfeaffab000152a000550103fff8103fc07f55fd5fffe07ffffffffff00ad57ffffff81ffffffffffd57f55ffffffe0002b56015ab56affff56aff80feaffaafffd5ffffffffffe000abfffffff57ffffffffffabfeafffffffc00056ac02b56ad5fffead5ff01fd5ff03fffabffffffffffc02a57ffffffeafffffffffff57fd5fffffff800004080540552afffd52afe03f81feaffff55ffffffffff805607ffffffd57fffffffffe07f81fffffff00015ab00ad5ab57fffab57fc00056ad5abfead5fffead5ff00ad5abfffffabffffffffffd5ab56afffffe0002a54000aa0207fff0207f80feabfaafea80ffffffffffe000aafe000aa0207fff0207faafeabfaafea8000020402a02a957ffea957f01fc0ff03fc0aaffffffffffc02a03fc02a02a957ffea957f03fc0ff03fc08000a950002a8081fffc081fe0002a54040ff0207fff0207f8054a957ffffc0ffffffffffea952a55fffff000008100a80aa55fffaa55fc000020552afea957ffea957f0004081fffffaaffffffffffc0810207ffffe00cab7e3dfaf00655bf1efd79bfefffbffffcdff7ffdffffe00cab7e3dfaf37fdfff7ffff9bfefffbffffc01956fc7bf5e00cab7e3dfaf05fd7ff5ffd782febffaffebc01956fc7bf5e64cbf7efdfff05fd7ff5ffd78032a9f8832a801954fc419546ffbffeeffff37fdfff77fff8032a9f8832a8dff7ffddfffe6ffbffeeffff00655bf1efd78032adf8f7ebcdff77fdffffe6ffbbfefffff00655bf1efd79bfefff9ffffcdff77fdffffe00cab7e3dfaf00655bf1efd79bfefff9ffffcdff7ffcffffe00cab7e3dfaf37fddff7ffff9bfefff9ffffc01902643bf0e00c81321df8737fcfff7ffff9bfe7ffbffffc01902643bf0e6ff9ffefffff37fcfff7ffff8032adf8f7ebc01956fc7bf5e64cbf7efdfff3265fbf7efff8032adf8f7ebc17f5ffd7ff5e64cbf7efdfff006553f106550032a9f8832a817f55fd57f540bfaafeabfaa006553f106551932fdf9933fc17f55fd57f5400c81321df8700640990efc382fe1ff87fe1c17f0ffc3ff0e00c81321df873264c997efff82fe1ff87fe1c01954fc4195400caa7e20caa3265fbf3267f9932fdf9933fc01954fc419540bfaafeabfaa3265fbf3267f803204c877e1c01902643bf0e64c9932fdfff3264c997efff803204c877e1c17f0ffc3ff0e64c9932fdfff00015ab00ad5801ead7997efc07f57fd5fffe3ffbffefffff1e3dfbf1efdf8ffefffbffffc7ff7ffd7fffe0002b56015ab003d5af32fdf80feaffabfeac7ff7ffdfff7e3c7af5e3dfaf1e3d7af7efff8ffebffaffebc00054a8001540042a5464cbf01fd57f57fff8ffefffbffffc78f7efc79f7e3ffbffefffff1ffdfff5ffff8000ad58056ac00f56bccbf7e03fabfeabfff0ffdfff7ffff8810edd8876ec47f77fccfffe23fbbfeabfff00015ab00ad5801ead7997efc07f57fc0fffe23fbbfe67fff0e1dfbf0efdf87fefffbffffc3ff7ffc3fffe000010201501001c08732fcc80fe07fabfffc7ff3ffdffffe3c79f3e3df9f1ffcfff7ffff8ffe7ffaffffc00056ac02b56007ab5e65fbf00015ab56aff8f1ebd7bf7ffc78f7efc7af7e3ffbffefffbf1e3dfbf5ebff8000a950002a800854a8c997e03faafeabfaa0ffdfff7ffdf8810a950832a840854a8c99fe23faafeabfaa000008100a80800e043997e6407f03fc0ff0223f99fe67f990e1c3870efc3870e1c3bf7ffc3ff0ffc3ff0e0002a54000aa002152a3265f8000a950103fc40854a8c99fe1c3bf7e1c3bf0ffdfff7ffdf870efdf870ffc000020402a02003810e65f99000008154abf870e1c3bf7ffc408326442a3223f99fe67f991020c9954abf8000ad58056ac00f56fc12f5e03fabfeaffff1ffdfff5ffff8f1efdf8f7efc7ff7ffd7fffe3ffbffefffff00015ab00ad5801eadf825ebc07f57fd5ff563ffaffebffaf1e3dfbf1ebdf8f1efdfaf5ffc7ff7ffdfff7e0002a54000aa001d53f041d500feabfabfffc7ff7ffd7fffe3c7bf7e3cfbf1ffdfff5ffff8ffefffbffffc00056ac02b56007ab7e097af01fd5ff55fff88feeffaafffc3877efc3bf7e1ffbffe1ffff0ffdfff7ffff8000ad58056ac00f56fc12f5e03fabfe07fff0ffdfff0ffff8810edd8876ec47f77fd57ffe23fbbfe67fff000008100a80801004c82541c07f03fd5fffe3ff9ffebffff1e3cf9f1efcf8ffe7ffaffffc7ff3ffdffffe0002b56015ab003d5bf04bd78000ad5ab57fc78f7efd7affe3c7af5e3dfaf1ffd7ff5ffd78f1ebd7bf7ffc00054a800154003aa7e083aa01fd57f55fd508feabfaafea83877efc3877e1c3bf7e1c3ff0ffdfff7ffdf8000040805404008026412a0e03f81fe07f810ffc3ff0ffc3881064c885464408326552afe23f99fe67f99000152a00055000ea9f820ea800054a8081fe1c3bf7e1c3ff102152a1065508feabfaafea840854a8c99fe000010201501002009904a838000040aa55fc408326552afe1c3870e1df870ffc3ff0ffc3870e1c3bf7ffc00256bc7af7e0012b5e3d7bf37fdfff7ffff9bfefffbffffc00256bc7af7e6ffbffefffff37fdfff7ffff8004ad78f5efc00256bc7af7e67fbffefffbf33fdfff7ffdf8004ad78f5efc1025ebd7affe67fbffefffbf000952a0e1df8004a95070efcdff7ffdffffe6ffbffefffff000952a0e1df9bfefffbffffcdff7ffdffffe0012b5e3d7bf00095af1ebdf9bfefffbffffcdff7ffdffffe0012b5e3d7bf37fddff3ffff9bfefffbffffc00256bc7af7e0012b5e3d7bf37fddff3ffff9bfeeff9ffffc00256bc7af7e6ffbffefffff37fddff3ffff8004043885464002021c42a326ff9ffeeffff37fcfff77fff8004043885464dff3ffddfffe6ff9ffeeffff00095af1ebdf8004ad78f5efc1025ebd7affe0812f5ebd7ff00095af1ebdf99fefffbffefc1025ebd7affe0012a541c3bf000952a0e1df99fefffbffefccff7ffdfff7e0012a541c3bf040952a0e1ff99fefffbffefc002021c42a32001010e2151933fccff33fcc99fe67f99fe64002021c42a32081070ea957f33fccff33fcc8004a95070efc00254a83877e0812a541c3ff040952a0e1ff8004a95070efccff7ffdfff7e0812a541c3ff000808710a8c80040438854641020e1d52afe081070ea957f000808710a8c99fe67f99fe641020e1d52afe0002b56015ab56ad5ab57fd580feaffabfffd5ff57ffffffe015abfffffff57fd5fffffffabffffffffffc00056ac02b56ad5ab56affab01fd5ff57fd5abfeaffabfeac02b56afffffead5ab57fffff57ffffffffff8000a950002a952a54a957f5403faafeaffff55fd57ffffff8056abffffffd57f55ffffffe07ffffffffff00015ab00ad5ab56ad5abfeac07f57fd57ffeaffabfffffff00a95fffffffabfeafffffffd5ffffffffffe0002b56015ab56ad5ab57fd580feaff81fffd5ff57ffffffe000abfffffff57fd5fffffffabffffffffffc000020402a02040810207f8101fc0ff57fff81fe07ffffffc02b03ffffffe07f81fffffff55ffffffffff8000ad58056ad5ab56ad5ff560002b56ad5ff56ad5abfffff8056aff8056ad5ff57fd5ff56ad5fffead5ff000152a000552a54a952afea807f55fd57f54abfaafeabfaa00a952afffffaa54a957ffffc0ffffffffffe000010201501020408103fc080fe07f81fe040ff03fc0ff020008103fffff0204081fffffaaffffffffffc00054a800154a952a54abfaa000152a0207faa54a957ffffc00155fc00154abfaafeabfaa0207fff0207f800004080540408102040ff020000102a957f0204081fffff805407f8054040ff03fc0ff02a957ffea957f00655bf1efd7ab7ffffbf7ffcdff7ffdffffeffffffffffff1efdffffffffbfffffffffffdfff7fffffffe00cab7e3dfaf56fffff7efff82febffaffebd7ffffffffffe3dfaffe3dfaf7efffff7efffaffebffaffebc01954fc4195404cfffe64cff37fdfff77fff9fffffffffffc7bf7fffffffe7fffffffffff7ffdffffffff8032adf8f7ebd5bffffdfbffe6ffbbfefffff7fffffffffff8832efffffffddffffffffffeeffbbfffffff00655bf1efd7ab7ffffbf7ffcdff7ffcffffeefffffffffff0efdffffffffbfffffffffffdfff7fffffffe00c81321df8754fffff7efff9bfe7ffbffffdfffffffffffe3df9ffffffff7fffffffffff9ffe7fffffffc01956fc7bf5eadffffefdfff3265fbf7efffbf7ffffbf7ffc7bf7effffffebfffffffffff7efdfbffffff8032a9f8832a8099fffcc99fe0bfaafeabfaa0fffffffffff8832abf8832a8c99fffcc99feabfaafeabfaa00640990efc3aa7ffffbf7ffc17f0ffc3ff0eabffffffffff0efc3ff0efc3bf7ffffbf7ffc3ff0ffc3ff0e00caa7e20caa0267fff3267f9932fdf9933fcc99fffcc99fe1dfbf7ffffff0fffffffffffbf7efdffffffc01902643bf0ea9ffffefdfff3264c997efffbf7ffffbf7ffc4193267ffffeabffffffffff3264c99fffff8004ad78f5efd5affffd7affe6ffbffefffff7fffffffffff8f5effffffffdfffffffffffefffbffffffff00095af1ebdfab5ffffaf5ffccff7ffdfff7effffffffffff1ebdfff1ebdfaf5ffffaf5ffdfff7ffdfff7e0012a541c3bf021ffff0e1ff9bfefffbffffcfffffffffffe3d7bffffffff3fffffffffffbffeffffffffc00256bc7af7ead7fffebd7ff37fdfff7ffffbbffffffffffc3877fffffffeffffffffffff7ffdffffffff8004ad78f5efd5affffd7affe6ffbbfe7ffff7fffffffffff8854efffffffddffffffffffeeffbbfffffff000808710a8caa55fffaa55fcdff3ffddfffeffffffffffff1ebcffffffffbfffffffffffcfff3fffffffe0012b5e3d7bf56bffff5ebff8204bd7af5ffd7affffd7affe3d7af5ffffff7fffffffffffaf5ebd7fffffc00254a83877e043fffe1c3ff33fdfff7ffdf99ffffffffffc3877ffc3877e1c3fffe1c3ff7ffdfff7ffdf800404388546552afffd52afe67f99fe67f997fffffffffff885467f88546552afffd52afe67f99fe67f99000952a0e1df810ffff870ffc10254a8387fe1c3fffe1c3ff10a952afffff99ffffffffffd52a54abffffe001010e2151954abfff54abf82041c3aa55fd52afffd52afe1c3870ffffff7fffffffffff870e1c3fffffc01956fc7bf5eadfab7ebffaf37fdfff7ffffbffeffffffffc7bf7fffffffefffbffffffff7fffffffffff8032adf8f7ebd5bf56fd7ff5e0bfaffebffaf5ffd7ff5ffd78f7efdffffffdfbf7effffffebfffffffffff006553f106552a7ea9faafea8dff7ffddfffefffbffffffff1efdffffffffbffeffffffffcfffffffffffe00cab7e3dfaf56fd5bf5ffd79bfeeffbffffddff77ffffffe1dfbffffffff7ffdffffffffbfffffffffffc01956fc7bf5eadfab7ebffaf37fdfff3ffffbffeffffffffc41977ffffffeeffbbfffffff77ffffffffff803204c877e1c09902643ff0e6ff9ffefffff3ffcffffffff8f7e7fffffffcfff3fffffffeffffffffffff00655bf1efd7ab7eadfaffebcc997efdfbffefdfbf7ffffff1efd7ff1efd7affebffaffebdfbffffdfbffe00caa7e20caa54fd53f55fd502feabfaafea957f55fd57f541dfbf7ffffff7efdfbffffff87ffffffffffc01902643bf0e04c81321ff8705fc3ff0ffc387fe1ff87fe1c4193267ffffe64c9933fffff55ffffffffff8032a9f8832a953f54fd57f5464cbf7e64cff7efdfbffffff8832abf8832a957f55fd57f5464cfffe64cff00640990efc3813204c87fe1cc993265fbffe64c9933fffff0efc3ff0efc387fe1ff87fe1dfbffffdfbffe0012b5e3d7bf56bd5af7ffdf9bfefffbffffdfff7fffffffe3d7bffffffff7ffdffffffffbfffffffffffc00256bc7af7ead7ab5efffbf33fdfff7ffdfbffefffbffefc7af5ebfffffebd7af5ffffff7fffffffffff8004a95070efd52a54a9fff7e6ffbffefffff7ffdffffffff8f5effffffffdfff7fffffffe7fffffffffff00095af1ebdfab5ead7bffefcdff7ffdffffefffbffffffff10a9dfffffffbbfeefffffffddffffffffffe0012b5e3d7bf56bd5af7ffdf9bfeeff9ffffddff77ffffffe1c3bffffffff7ffdffffffffbfffffffffffc002021c42a32043810e67f9937fcfff77fff9ffe7fffffffc7af3fffffffe7ff9ffffffff7fffffffffff8004ad78f5efd5af56bdfff7e0812f5ebd7ff5ebd7affffff8f5efff8f5efdfff7ffdfff7ebd7fffebd7ff000952a0e1dfaa54a953ffefccff7ffdfff7efffbffefffbf10a952afffffaa54a957ffffccffffffffffe001010e21519021c08733fcc99fe67f99fe64cff33fccff321c3870ffffff0e1c387fffffbfffffffffffc00254a83877ea952a54fffbf040952a0e1ffaa54a957ffffc3877ffc3877efffbffefffbf0e1ffff0e1ff8004043885464087021ccff32081070ea957f0e1c387fffff885467f885464cff33fccff32a957ffea957f
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem blockCheck3 : joinBits bad [12,13,14,15] = badValues3 := by rfl
private def badValues4 : Nat := 0x3600d80366c01bfffcdfffe00d803600d9b006ffff37fff803600d80366c01bfffcdfffe00dfffe6ffff006c01b006cd8037fff9bfffcdff37fcdff366fffffffffff006cdfffffff9b37ffffffffcdffffffffffe00daa7e3cfbf56fffff7ffff8036a9f8f3efd5bffffdffffe00daa7e3cfbf56fffff7ffffab7ffffbffffc01b006c01b3600dfffe6ffff006c79f54fdf8f7ffffbffffc7bf1efc7bf7e3dffffe7ffff1efffff7ffff803600d80366c01bfffcdfffe00d8f7e04f9f1efffff3ffff8f7e3df8f7efc7bffffdffffe3dffffe7ffff006c09f1efcfab7ffffbffffc01b027c7bf3eadffffefffff006c09f1efcfab7ffffbffffd5bffffdffffe00d803600d9b006ffff37fff9b366cd9b37fcd9bffffffffe00d9bfffffff37ffffffffff9b37ffffffffc01b54fc79f7eadffffefffff37fdfff7ffdfbfffffffffffc7bf7fffffffefdffffffffff7fffffffffff803604f8f7e7d5bffffdffffe6ff9ffe7ff9f7fffffffffff8f7e7fffffffdfbfffffffffeffffffffffff006d53f1e7dfab7ffffbffffcd9b7efcf9ffefdffffffffff1efdffffffffbfffffffffffdfbfffffffffe00d813e3df9f56fffff7ffff9b367cfbf7ffdfbfffffffffe3df9ffffffff7fffffffffffbf7fffffffffc01b006c01b3600dfffe6cdff006c01b006cd8037fff9b37fc01b006c01b3600dfffe6cdff006c01b37fcd803600d80366c01bfffcd9bfe6ff9bfe6ff9b37ffffffffff80366ff80366cd9bfffcd9bfe6ff9bfe6ff9b006d53f1e7df813ffff9f3ffc01b54fc79f7e04ffffe7cfff006d53f1e7df813ffff9f3ffd53f54fdfff7e00d803600d9b006ffff366ff80363cfaa7efc7bffffdfbffe3cf8f3e3cfbf1e7ffff3e7ff8f3e3cfbffefc01b006c01b3600dfffe6cdff006c7bf027cf8f3ffff9f3ffc7bf1efc7bf3e3dffffefdfff1efc7bf3ffcf803604f8f7e7d53ffffdfbffe00d813e3df9f54fffff7efff803604f8f7e7d53ffffdfbffe04f813e7ff9f006c01b006cd8037fff9b37fcd9b366cd9bfe6cdfffe6cdff006cd9bfffff9bffffffffffcd9b366fffffe00daa7e3cfbf027ffff3e7ff9bfefffbffefcfffffffffffe3cfbffe3cfbf3e7ffff3e7ffbffefffbffefc01b027c7bf3ea9ffffefdfff37fcfff3ffcfbfffffffffffc7bf3ffc7bf3efdffffefdfff3ffcfff3ffcf8036a9f8f3efc09ffffcf9ffe6cdbf7e7cfff3e7ffff3e7ff8f7efdffffffcfffffffffffefdfbf7ffffff006c09f1efcfaa7ffffbf7ffcd9b3e7dfbffefdffffefdfff1e7cf9ffffffbfffffffffffcf9f3e7fffffe00c803200c820067fff37fff803200c803208019fffcdfffe00c803200c820067fff37fff8033fff9bfffc01900640190400cfffe6ffff05fc17f05fc102ffffffffffc01937ffffffe64cfffffffff05ffffffffff8032a9f8832a95bffffddfffe00caa7e20caa56fffff77fff8032a9f8832a95bffffddfffeadffffeeffff0064019006410033fff9bfffc019106553f543dffffefffff1efc7bf1efd78f7ffff9ffffc7bffffdffffe00c803200c820067fff37fff80321df81321c7bffffcffffe3df8f7e3dfaf1efffff7ffff8f7ffff9ffffc01902643bf0eadffffefffff00640990efc3ab7ffffbffffc01902643bf0eadffffefffff56fffff7ffff803200c803208019fffcdfffe64c993264cff3267ffffffff80326fffffffc17fffffffffe64cfffffffff006553f106552b7ffffbbfffc17f55fd57f54bfffffffffff1efdffffffffbf7fffffffffd7ffffffffffe00c81321df8756fffff7ffff82fe1ff87fe1d7ffffffffffe3df9ffffffff7effffffffffafffffffffffc01954fc41954adffffeeffff3265fbf3267fbf7fffffffffc7bf7fffffffebfffffffffff7effffffffff803204c877e1d5bffffdffffe64c9932fdfff7effffffffff8f7e7fffffffd7ffffffffffefdffffffffff006c01b006cd8037fff99fffc01b006c01b3600dfffe67fff006c01b006cd8037fff99fffc01bfffc17ffe00d803600d9b006ffff33fff9bfe6ff9bfe6cdffffffffffe00d82fffffff366fffffffff9bffffffffffc01b54fc79f7eaddfffefffff006d53f1e7dfab77fffbffffc01b54fc79f7eaddfffefffff56fffff5ffff803600d80366c01bfffccfffe00d8f3ea9fbf0efffff7ffff887621d8876ec43bfffccfffe21dfffeabfff006c01b006cd8037fff99fffc01b1efc09f3e21dfffe67fff0efc3bf0efdf877ffffbffffc3bffffc3fffe00d813e3df9f56fffff7ffff803604f8f7e7d5bffffdffffe00d813e3df9f56fffff7ffffab77fffaffffc01b006c01b3600dfffe67fff366cd9b366ff9b37ffffffffc01b33ffffffe6fffffffffff366fffffffff8036a9f8f3efd5bbfffdffffe6ffbffefffbf7fffffffffff8876abffffffddbbffffffffeefffffffffff006c09f1efcfab7ffffbffffcdff3ffcfff3eefffffffffff0efc3fffffffbf7fffffffffdfffffffffffe00daa7e3cfbf56effff7ffff9b36fdf9f3ffddbbffffffffe1dfbffffffff7fffffffffffbf7fffffffffc01b027c7bf3eadffffefffff366cf9f7efffbf7fffffffffc43b33ffffffeefffffffffff76efffffffff803600d80366c01bfffc17ffe00d803600d9b006ffff05fff803600d80366c01bfffc17ffe00dfffe67fff006c01b006cd8037fff82fffcdff37fcdff366fffffffffff006ccfffffff9b37ffffffffcdffffffffffe00daa7e3cfbf56fffff5ffff8036a9f8f3efd5bffffd7fffe00daa7e3cfbf56fffff5ffffab77fffbffffc01b006c01b3600dfffe0bfff006c79f54fdf8877fffaafffc3bf0efc3bf7e1dffffe1ffff0efffff7ffff803600d80366c01bfffc17ffe00d8f7e04f9f0efffff0ffff887621d8876ec43bfffd57ffe21dfffe67fff006c09f1efcfab77fffaffffc01b027c7bf3eaddfffebffff006c09f1efcfab77fffaffffd5bffffdffffe00d803600d9b006ffff05fff9b366cd9b37fcd9bffffffffe00d82fffffff37ffffffffff9b37ffffffffc01b54fc79f7eadffffebffff37fdfff7ffdfbbffffffffffc3bf7fffffffefdffffffffff7fffffffffff803604f8f7e7d5bbfffd7fffe6ff9ffe7ff9f7fffffffffff887667ffffffddbbffffffffeefffffffffff006d53f1e7dfab7ffffaffffcd9b7efcf9ffefdffffffffff10ed57ffffffbbffffffffffddbbffffffffe00d813e3df9f56effff5ffff9b367cfbf7ffddbbffffffffe1df87fffffff7fffffffffffbf7fffffffffc0020008002320017ffe6ffff00080020008c8005fff9bfffc0020008002320017ffe6ffff000bfff37fff8004001000464002fffcdfffe67f99fe67f9933ffffffffff80046fffffffc102ffffffffe67ffffffffff000952a0e1dfab5ffffbffffc00254a83877ead7fffefffff000952a0e1dfab5ffffbffffd5affffdffffe001000400119000bfff37fff80041c3aa54fc7affffdffffe3d78f5e3d7bf1ebffff3ffff8f5ffffbffffc0020008002320017ffe6ffff000842a021cc8f5ffff9ffffc7af1ebc7af7e3d7fffefffff1ebffff3ffff80040438854655affffddfffe001010e2151956bffff77fff80040438854655affffddfffead7fffeeffff00080020008c8005fff9bfffc1020408102fe0817ffffffff0008dfffffff99ffffffffffc102ffffffffe0012a541c3bf56bffff7ffff99fefffbffefdfffffffffffe3d7bffffffff5ebfffffffffbfffffffffffc002021c42a32ad7fffeeffff33fccff33fccbfffffffffffc7af3fffffffebd7fffffffff7fffffffffff8004a95070efd5affffdffffe0812a541c3ff5ebfffffffff8f5effffffffdfffffffffffebd7fffffffff000808710a8cab5ffffbbfffc1020e1d52afebd7fffffffff1ebcffffffffbfffffffffffd7afffffffffe00d803600d9b006c01b37fcd803600d80366c01b006cdff3600d803600d9b006c01b37fcd8037fff9b37fc01b006c01b3600d80366ff9b37fcdff37fcd9bfe6ff9bfe6c01b366fffffe6cd9b37fffff37ffffffffff8036a9f8f3efd53f54fdfff7e00daa7e3cfbf54fd53f7ffdf8036a9f8f3efd53f54fdfff7e04ffffe7cfff006c01b006cd803600d9bfe6c01b1e7d53f7e3cf8f3efffbf1efc7bf1efcf8f7e3df9ffe7c7bffffdfbffe00d803600d9b006c01b37fcd80363df813e7c7bf1efcfff3e3cf8f3e3cfbf1e7c79f7ffdf8f3ffff9f3ffc01b027c7bf3e04f813e7ff9f006c09f1efcf813e04f9ffe7c01b027c7bf3e04f813e7ff9f54fffff7efff803600d80366c01b006cdff366cd9b366cdff366cd9bfffff80366ff80366cdff37fcdff366cdfffe6cdff006d53f1e7dfaa7ea9fbffefcdff7ffdfff7efffbffefffbf1efdfbffffffbf7efdffffffcfffffffffffe00d813e3df9f027c09f3ffcf9bfe7ff9ffe7cfff3ffcfff3e3cf9f3ffffff3e7cf9ffffffbfffffffffffc01b54fc79f7ea9faa7efffbf366dfbf3e7ffbf7efdffffffc79f7ffc79f7efffbffefffbf3e7ffff3e7ff803604f8f7e7c09f027cfff3e6cd9f3efdfff3e7cf9ffffff8f7e7ff8f7e7cfff3ffcfff3efdffffefdfff0064019006410033fff9933fc01900640190400cfffe64cff0064019006410033fff9933fc019006417f0400c803200c820067fff3267f82fe0bf82fe0817fffffffffe00c82fe00c823267fff3267f82fe0bf82fe0801954fc4195404cfffe64cff006553f106550133fff9933fc01954fc4195404cfffe64cff54fd53f55fd5003200c803208019fffcc99fe00c8832a9faa0efffff7efff883220c8832a8419fffcc99fe20c8832abfaa0064019006410033fff9933fc0190efc0990e20cfffe64cff0efc3bf0efc3877ffffbf7ffc3bf0efc3ff0e00c81321df8754fffff7efff803204c877e1d53ffffdfbffe00c81321df8754fffff7efff813204c87fe1c01900640190400cfffe64cff3264c993267f9933fff9933fc0193267ffffe0bffffffffff3264c99fffff8032a9f8832a8099fffcc99fe0bfaafeabfaa0fffffffffff8832abf8832a8c99fffcc99feabfaafeabfaa00640990efc3aa7ffffbf7ffc17f0ffc3ff0eabffffffffff0efc3ff0efc3bf7ffffbf7ffc3ff0ffc3ff0e00caa7e20caa0267fff3267f9932fdf9933fcc99fffcc99fe1dfbf7ffffff0fffffffffffbf7efdffffffc01902643bf0ea9ffffefdfff3264c997efffbf7ffffbf7ffc4193267ffffeabffffffffff3264c99fffff8004001000464002fffc102fe001000400119000bfff040bf8004001000464002fffc102fe001000467f9900080020008c8005fff8205fccff33fccff3267ffffffffff0008cff0008c8205fff8205fccff33fccff320012a541c3bf021ffff0e1ff8004a95070efc087fffc387fe0012a541c3bf021ffff0e1ffaa54a953ffefc0020008002320017ffe0817f000838754a9f8855fffaa55fc3870e1c3877e1c3fffe1c3ff0e1c3877ffdf8004001000464002fffc102fe0010854043990e1ffff0e1ff885421508546442afffd52afe215085467f99000808710a8caa55fffaa55fc002021c42a32a957ffea957f000808710a8caa55fffaa55fc087021ccff32001000400119000bfff040bf82040810205fc102fffc102fe0010205fffff33ffffffffff82040817ffffc00254a83877e043fffe1c3ff33fdfff7ffdf99ffffffffffc3877ffc3877e1c3fffe1c3ff7ffdfff7ffdf800404388546552afffd52afe67f99fe67f997fffffffffff885467f88546552afffd52afe67f99fe67f99000952a0e1df810ffff870ffc10254a8387fe1c3fffe1c3ff10a952afffff99ffffffffffd52a54abffffe001010e2151954abfff54abf82041c3aa55fd52afffd52afe1c3870ffffff7fffffffffff870e1c3fffffc01900640190400c80320bf82006401900641003200c82fe0801900640190400c80320bf820067fff3267f803200c803208019006417f040bf82fe0bf8205fc17f05fc1003264cfffffcc993267ffffe0bffffffffff006553f106552a7ea9faafea801954fc41954a9faa7eabfaa006553f106552a7ea9faafea8099fffcc99fe00c803200c82006401905fc1003220caa7ea8419106557f541df877e1df870efc3bf0ffc3877ffffbf7ffc01900640190400c80320bf8200643bf02643877e1df87fe1c41910644195420c8832abfaa1067fff3267f803204c877e1c09902643ff0e00c81321df8702640990ffc3803204c877e1c09902643ff0ea9ffffefdfff006401900641003200c82fe08c993264c99fe64c9933fffff006417f0064102fe0bf82fe08c99fffcc99fe00caa7e20caa54fd53f55fd502feabfaafea957f55fd57f541dfbf7ffffff7efdfbffffff87ffffffffffc01902643bf0e04c81321ff8705fc3ff0ffc387fe1ff87fe1c4193267ffffe64c9933fffff55ffffffffff8032a9f8832a953f54fd57f5464cbf7e64cff7efdfbffffff8832abf8832a957f55fd57f5464cfffe64cff00640990efc3813204c87fe1cc993265fbffe64c9933fffff0efc3ff0efc387fe1ff87fe1dfbffffdfbffe001000400119000800233fcc80040010004640020008cff32001000400119000800233fcc8005fff8205fc002000800232001000467f9933fccff33fcc99fe67f99fe64002040bffffe0810205fffff33ffffffffff8004a95070efd52a54a9fff7e0012a541c3bf54a952a7ffdf8004a95070efd52a54a9fff7e043fffe1c3ff00080020008c800400119fe640020e1d52a7e1c3870efffbf10a842a10a8c885421519fe6442afffd52afe001000400119000800233fcc8004215010e6442a10a8cff321c3870e1c3bf0e1c3877ffdf870ffff870ffc002021c42a32043810e67f99000808710a8c810e04399fe64002021c42a32043810e67f9954abfff54abf80040010004640020008cff3208102040817f0408102fffff800467f800464cff33fccff320817ffe0817f000952a0e1dfaa54a953ffefccff7ffdfff7efffbffefffbf10a952afffffaa54a957ffffccffffffffffe001010e21519021c08733fcc99fe67f99fe64cff33fccff321c3870ffffff0e1c387fffffbfffffffffffc00254a83877ea952a54fffbf040952a0e1ffaa54a957ffffc3877ffc3877efffbffefffbf0e1ffff0e1ff8004043885464087021ccff32081070ea957f0e1c387fffff885467f885464cff33fccff32a957ffea957f
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem blockCheck4 : joinBits bad [16,17,18,19] = badValues4 := by rfl
private theorem cover : catalogMask ||| joinBits bad (List.range 20) =
  (1 <<< 41503)-1 := by
  rw [show List.range 20 = [0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11] ++ ([12,13,14,15] ++ ([16,17,18,19])))) by decide]
  simp only [join_append, blockCheck0, blockCheck1, blockCheck2, blockCheck3, blockCheck4]
  rfl

private theorem validProfile (a l r)
    (h : ∀ (i : Fin 5) (v : Fin 4), allowed i (coord a l r i) v = true →
      ∃ n < 64, value n i = v ∧ ∀ k : Fin 5, allowed k (coord a l r k) (value n k) = true) :
    catalogMask.testBit (loc a l r) = true := by
  have allbits := congrArg (fun n : Nat => n.testBit (loc a l r)) cover
  have bound : loc a l r < 41503 := by
    have := (a 0).isLt
    have := (a 1).isLt
    have := (a 2).isLt
    have := l.isLt
    have := r.isLt
    unfold loc
    omega
  simp only [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one, bound, decide_true, Nat.testBit_or,
    Bool.or_eq_true, join_iff] at allbits
  rcases allbits with ok | ⟨k,hk,fail⟩
  · exact ok
  have hk' := List.mem_range.mp hk
  let i : Fin 5 := ⟨k/4,by omega⟩
  let v : Fin 4 := ⟨k % 4,by omega⟩
  have ax : (feat i v).testBit (loc a l r) = true ∧ (can i v).testBit (loc a l r) = false := by
    change (feat i v ^^^ (feat i v &&& can i v)).testBit _ = true at fail
    rw [Nat.testBit_xor, Nat.testBit_and] at fail
    revert fail
    generalize (feat i v).testBit (loc a l r) = x
    generalize (can i v).testBit (loc a l r) = y
    cases x <;> cases y <;> decide
  obtain ⟨n,hn,eq,hit⟩ := h i v ((feat_bit ..).mp ax.1)
  have good : (can i v).testBit (loc a l r) = true := by
    apply (join_iff ..).mpr
    refine ⟨n,List.mem_filter.mpr ⟨List.mem_range.mpr hn, by simp [eq]⟩,?_⟩
    simp only [wordBits, Nat.testBit_and, Bool.and_eq_true]
    exact ⟨⟨⟨⟨(feat_bit a l r 0 _).mpr (hit 0),(feat_bit a l r 1 _).mpr (hit 1)⟩,
      (feat_bit a l r 2 _).mpr (hit 2)⟩,(feat_bit a l r 3 _).mpr (hit 3)⟩,
      (feat_bit a l r 4 _).mpr (hit 4)⟩
  exact Bool.noConfusion (ax.2.symm.trans good)

private def sample (m a : Bits) (j k : Nat) :=
  if k < 3 then pack (m k j) (a k j) else if k = 3 then cutVal m a j
  else pack (m 0 j != a 1 j) (m 1 j != a 2 j)

private def proj (C d U j k v) := ∃ m a, fits C d U m a ∧ sample m a j k = v

private theorem sample_lt (m a j k) : sample m a j k < 4 := by
  unfold sample cutVal
  split <;> first | apply pack_lt | split <;> apply pack_lt

private theorem projClosed {C d U j k x y z}
    (px : proj C d U j k x) (py : proj C d U j k y) (pz : proj C d U j k z) :
    proj C d U j k (x ^^^ y ^^^ z) := by
  obtain ⟨a,b,h,rfl⟩ := px
  obtain ⟨c,e,h',rfl⟩ := py
  obtain ⟨f,g,h'',rfl⟩ := pz
  refine ⟨_,_,fitClosed h h' h'',?_⟩
  unfold sample cutVal triple
  split
  · exact (show ∀ a b c d e f : Bool, pack (a ^^ c ^^ e) (b ^^ d ^^ f) =
      pack a b ^^^ pack c d ^^^ pack e f by decide) _ _ _ _ _ _
  · split <;> exact packTriple ..

private def sideTag (C d U j k) (x : Fin 11) :=
  ∀ v : Fin 4, flatMasks[x.val]!.testBit v = true ↔ proj C d U j k v

private theorem hasSide {C d U} (s : Sol C d U) (j k : Nat) :
    ∃ x, sideTag C d U j k x := by
  classical
  let P := proj C d U j k
  obtain ⟨m,a,h⟩ := s
  have hv : P (sample m a j k) := ⟨m,a,h,rfl⟩
  have ht := sample_lt m a j k
  have ne : P 0 ∨ P 1 ∨ P 2 ∨ P 3 := by
    generalize sample m a j k = n at hv ht
    interval_cases n <;> simp_all
  have hm : maskFour P ∈ flatMasks := by
    apply flatClassify
    · simpa [or_assoc] using ne
    · simp only [Bool.and_eq_true, decide_eq_true_eq, and_imp]
      exact ⟨fun a b c => projClosed a b c, fun a b d => projClosed a b d,
        fun a c d => projClosed a c d, fun b c d => projClosed b c d⟩
  obtain ⟨x,hx,hh⟩ := List.getElem_of_mem hm
  refine ⟨⟨x,hx⟩,?_⟩
  intro v
  change flatMasks[x]!.testBit _ = true ↔ _
  rw [getElem!_pos flatMasks x hx, hh]
  have four : ∀ (a b c d : Bool) (i : Fin 4),
      (a.toNat+2*b.toNat+4*c.toNat+8*d.toNat).testBit i =
      (if i = 0 then a else if i = 1 then b else if i = 2 then c else d) := by decide
  rw [maskFour, four]
  fin_cases v <;> simp [P]

private def tag (z : Fin 3) (x y t : Bool) : Fin 7 :=
  if z = 1 then 0 else if z = 2 then 1 else
    ⟨((x.toNat+2*y.toNat+4*t.toNat)-1) % 7, by omega⟩

private def cells (d : Nat → Nat → Fin 3) (U : Mask) (j : Nat) : Cells :=
  fun i => tag (d i j) (U i j 0) (U i j 1) (U i j 2)

private theorem cell_sound : ∀ (z : Fin 3) (x y t m a : Bool),
    cellOK z x y t m a → allowed 0 (tag z x y t) (pack m a) = true := by
  intro z x y t m a
  fin_cases z <;> cases m <;> cases a <;> simp [cellOK, allowed, tag, pack] <;> revert x y t <;> decide

private theorem fitMono {C d U V m a} (hf : fits C d U m a) (hs : SubMask U V) :
    fits C d V m a := by
  refine ⟨fun i j hi hj => ?_,hf.2⟩
  have hx := hf.1 i j hi hj
  unfold cellOK at hx ⊢
  have := hs i j 0
  have := hs i j 1
  have := hs i j 2
  grind only

private theorem findCell {C d U j} (su : Supported C d U) (hj : j+1<C) (i : Fin 3)
    (v : Fin 4) : allowed 0 (cells d U j i) v = true ↔ proj C d U j i v := by
  have hi : i.val+1 < 4 := by omega
  have he (m a : Bits) : sample m a j i = pack (m i j) (a i j) := by simp [sample, i.isLt]
  obtain ⟨m,a,hf'⟩ := su.1
  have hf : fits C d U m a := hf'
  have hcell := hf.1 i j hi hj
  constructor
  · intro ok
    by_cases hz : d i j = 0
    · have nonzero (t : Fin 3) (good : allowed 0 (cells d U j i) (t.val+1) = true) :
          proj C d U j i (t.val+1) := by
        have rule : ∀ (x y z m a : Bool) (t : Fin 3), cellOK 0 x y z m a →
            allowed 0 (tag 0 x y z) (t.val+1) = true →
            (if t.val = 0 then x else if t.val = 1 then y else z) = true := by
          intro x y z m a t
          cases m <;> cases a <;> fin_cases t <;> revert x y z <;> unfold cellOK <;> decide
        have tmp := rule _ _ _ _ _ t (hz ▸ hcell) (by simpa only [cells,hz] using good)
        have hit : U i j t = true := by fin_cases t <;> simpa using tmp
        obtain ⟨p,q,pq'⟩ := su.2 i j t ⟨hi,hj,hz⟩ t.isLt hit
        have pq : fits C d (Pin U i j t) p q := pq'
        have sub : SubMask (Pin U i j t) U := by
          intro u v s hs
          by_cases hh : u = i ∧ v = j
          · obtain ⟨rfl,rfl⟩ := hh
            have eq : s = t := by simpa [Pin] using hs
            simpa [eq] using hit
          · simpa [Pin,hh] using hs
        refine ⟨p,q,fitMono pq sub,?_⟩
        have hh := pq.1 i j hi hj
        rw [he]
        fin_cases t <;> simp [Pin, hz, cellOK] at hh <;> simp [pack, hh.1, hh.2]
      fin_cases v
      · have aux : ∀ x : Fin 7, allowed 0 x 0 = true →
            allowed 0 x 1 = true ∧ allowed 0 x 2 = true ∧ allowed 0 x 3 = true := by decide
        obtain ⟨p,q,r⟩ := aux _ ok
        exact projClosed (nonzero 0 p) (nonzero 1 q) (nonzero 2 r)
      · exact nonzero 0 ok
      · exact nonzero 1 ok
      · exact nonzero 2 ok
    · have rule : ∀ (z : Fin 3) (x y t m a : Bool) (v : Fin 4), z ≠ 0 →
          cellOK z x y t m a → allowed 0 (tag z x y t) v = true → pack m a = v := by
        intro z x y t m a v
        fin_cases z <;> cases m <;> cases a <;> revert x y t v <;> unfold cellOK <;> decide
      exact ⟨m,a,hf,(he m a).trans (rule _ _ _ _ _ _ _ hz hcell ok)⟩
  · rintro ⟨p,q,f,eq⟩
    rw [← eq,he]
    exact cell_sound _ _ _ _ _ _ (f.1 i j hi hj)

private def enc (m a : Bits) (j : Nat) := pack (m 0 j) (a 0 j) +
  4*pack (m 1 j) (a 1 j) + 16*pack (m 2 j) (a 2 j)

private theorem enc_lt (m a j) : enc m a j < 64 := by
  unfold enc
  have := pack_lt (m 0 j) (a 0 j)
  have := pack_lt (m 1 j) (a 1 j)
  have := pack_lt (m 2 j) (a 2 j)
  omega

private theorem readEnc (m a j) (i : Fin 5) : value (enc m a j) i = sample m a j i := by
  have rule : ∀ (a b c d e f : Bool) (i : Fin 5),
      value (pack a b+4*pack c d+16*pack e f) i =
      (if i=0 then pack a b else if i=1 then pack c d else if i=2 then pack e f
       else if i=3 then pack (c != b) (e != d) else pack (a != d) (c != f)) := by decide
  have h := rule (m 0 j) (a 0 j) (m 1 j) (a 1 j) (m 2 j) (a 2 j) i
  fin_cases i <;> simpa [enc, sample, cutVal] using h

private def edge (C : Nat) (d : Nat → Nat → Fin 3) (U : Mask) : Nat → Fin 11 → Prop
  | 0 => sideTag C d U 0 3
  | j+1 => sideTag C d U j 4

private theorem hasEdge {C d U} (s : Sol C d U) (j : Nat) : ∃ x, edge C d U j x := by
  cases j <;> apply hasSide s

private theorem leftEdge {C d U j x} (hj : j+1 < C) (hh : edge C d U j x) :
    sideTag C d U j 3 x := by
  cases j with
  | zero => exact hh
  | succ j =>
    have shift (m a) (f : fits C d U m a) : sample m a j 4 = sample m a (j+1) 3 := by
      have perm : ∀ a b c d : Bool, (a != b) = (c != d) → (a != d) = (b != c) := by decide
      have h0 := perm _ _ _ _ (f.2 0 j (by decide) hj)
      have h1 := perm _ _ _ _ (f.2 1 j (by decide) hj)
      exact congrArg₂ pack h0 h1
    intro v
    rw [hh v]
    exact ⟨fun ⟨m,a,f,eq⟩ => ⟨m,a,f,(shift m a f).symm.trans eq⟩,
      fun ⟨m,a,f,eq⟩ => ⟨m,a,f,(shift m a f).trans eq⟩⟩

private theorem indexGood {C d U j l r} (hj : j+1<C) (su : Supported C d U)
    (hl : edge C d U j l) (hr : edge C d U (j+1) r) :
    catalogMask.testBit (loc (cells d U j) l r) = true := by
  have link (k : Fin 5) (v : Fin 4) :
      allowed k (coord (cells d U j) l r k) v = true ↔ proj C d U j k v := by
    fin_cases k
    · exact findCell su hj 0 v
    · exact findCell su hj 1 v
    · exact findCell su hj 2 v
    · exact leftEdge hj hl v
    · exact hr v
  apply validProfile
  intro k v h
  obtain ⟨m,a,hf,eq⟩ := (link k v).mp h
  refine ⟨enc m a j,enc_lt ..,(readEnc m a j k).trans eq,?_⟩
  intro i
  rw [readEnc]
  exact (link i ⟨_,sample_lt ..⟩).mpr ⟨m,a,hf,rfl⟩

private theorem cellCoord (a l r) (i : Fin 3) :
    coord a l r i = a i := by fin_cases i <;> rfl

private theorem rowBit (a l r) (i : Fin 3) (x : Nat) :
    (stripe i x).testBit (loc a l r) = decide (x = (a i).val) := by
  exact (stripe_bit a l r ⟨i.val,by omega⟩ x).trans (congrArg _ (cellCoord a l r i))

private theorem markBound {d U j l r}
    (hc : catalogMask.testBit (loc (cells d U j) l r) = true) :
    marks[letter d j]!.testBit (loc (cells d U j) l r) = true := by
  have tbl (a b c : Fin 3) :
      marks[9*markDigit a+3*markDigit b+markDigit c]! =
      catalogMask &&& markFilter 0 (markDigit a) &&& markFilter 1 (markDigit b) &&& markFilter 2 (markDigit c) := by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl
  have one (i : Fin 3) :
      (markFilter i (markDigit (d i j))).testBit (loc (cells d U j) l r) = true := by
    by_cases h : d i j = 1
    · simp [markDigit, h, markFilter, rowBit, cells, tag]
    by_cases h' : d i j = 2
    · simp [markDigit, h', markFilter, rowBit, cells, tag]
    simpa [markDigit,h,h',markFilter] using hc
  rw [letter,tbl]
  simp only [Nat.testBit_and, Bool.and_eq_true]
  exact ⟨⟨⟨hc,one 0⟩,one 1⟩,one 2⟩

private theorem left_bit (a l r) (x : Fin 11) :
    leftTags[x.val]!.testBit (loc a l r) = decide (x=l) := by
  have eq : leftTags[x.val]! = stripe 3 x := by fin_cases x <;> rfl
  rw [eq]
  simpa [coord, Fin.val_inj] using stripe_bit a l r 3 x.val

private theorem right_bit (a l r) (x : Fin 11) :
    rightTags[x.val]!.testBit (loc a l r) = decide (x=r) := by
  have eq : rightTags[x.val]! = stripe 4 x := by fin_cases x <;> rfl
  rw [eq]
  simpa [coord, Fin.val_inj] using stripe_bit a l r 4 x.val

private theorem use_bit (a l r) (i t : Fin 3) :
    cellUse[3*i.val+t.val]!.testBit (loc a l r) = true ↔ ((a i).val+1).testBit t = true := by
  have eq : cellUse[3*i.val+t.val]! = uses i t := by fin_cases i <;> fin_cases t <;> rfl
  rw [eq]
  change (joinBits (stripe i) _).testBit _ = true ↔ _
  simp only [join_iff, List.mem_filter, List.mem_range, rowBit, decide_eq_true_eq]
  exact ⟨fun ⟨_,⟨_,h⟩,rfl⟩ => h,fun h => ⟨_,⟨(a i).isLt,h⟩,rfl⟩⟩

private theorem pin_bit (a l r) (i t : Fin 3) :
    cellPin[3*i.val+t.val]!.testBit (loc a l r) = true ↔ (a i).val = (1 <<< t.val)-1 := by
  have eq : cellPin[3*i.val+t.val]! = stripe i ((1 <<< t.val)-1) := by
    fin_cases i <;> fin_cases t <;> rfl
  rw [eq,rowBit,decide_eq_true_eq,eq_comm]

private def family (C d T U) := SubMask U T ∧ Supported C d U
private def familyEdge (C d T j x) := ∃ (U : Mask) (v : Fin 11), family C d T U ∧ edge C d U j v ∧ x = v.val
private def familyWord (C d T j n) := ∃ U l r, family C d T U ∧ edge C d U j l ∧
  edge C d U (j+1) r ∧ n = loc (cells d U j) l r

private theorem projectsL (C d T j) :
    Projects (familyWord C d T j) (familyEdge C d T j) leftTags := by
  intro x hx
  constructor
  · rintro ⟨U,v,fu,hl,rfl⟩
    obtain ⟨r,hr⟩ := hasEdge fu.2.1 (j+1)
    exact ⟨_,⟨U,v,r,fu,hl,hr,rfl⟩,by rw [left_bit]; simp⟩
  · rintro ⟨_,⟨U,l,r,fu,hl,_,rfl⟩,hit⟩
    have eq := (decide_eq_true_eq.mp ((left_bit _ l r ⟨x,hx⟩).symm.trans hit))
    exact ⟨U,l,fu,hl,congrArg Fin.val eq⟩

private theorem projectsR (C d T j) :
    Projects (familyWord C d T j) (familyEdge C d T (j+1)) rightTags := by
  intro x hx
  constructor
  · rintro ⟨U,v,fu,hr,rfl⟩
    obtain ⟨l,hl⟩ := hasEdge fu.2.1 j
    exact ⟨_,⟨U,l,v,fu,hl,hr,rfl⟩,by rw [right_bit]; simp⟩
  · rintro ⟨_,⟨U,l,r,fu,_,hr,rfl⟩,hit⟩
    have eq := (decide_eq_true_eq.mp ((right_bit _ l r ⟨x,hx⟩).symm.trans hit))
    exact ⟨U,r,fu,hr,congrArg Fin.val eq⟩

private theorem pinImp {C d T j} (hj : j+1<C)
    (pins : ∀ i j t, Active C d i j → t < 3 → T i j t = true →
      ∃ U, SubMask U T ∧ Supported C d U ∧ U i j t = true ∧
        ∀ s, U i j s = true → s = t)
    (i t : Fin 3) : Holds (familyWord C d T j)
      (cellUse[3*i.val+t.val]!,cellPin[3*i.val+t.val]!) := by
  rintro ⟨_,⟨U,l,r,fu,hl,hr,rfl⟩,hit⟩
  have hh := (use_bit _ l r i t).mp hit
  have build (V : Mask) (fv : family C d T V)
      (e : (cells d V j i).val = (1 <<< t.val)-1) :
      Hit (familyWord C d T j) cellPin[3*i.val+t.val]! := by
    obtain ⟨p,hp⟩ := hasEdge fv.2.1 j
    obtain ⟨q,hq⟩ := hasEdge fv.2.1 (j+1)
    exact ⟨_,⟨V,p,q,fv,hp,hq,rfl⟩,(pin_bit _ p q i t).mpr e⟩
  by_cases hz : d i j = 0
  · obtain ⟨m,a,f'⟩ := fu.2.1
    have f : fits C d U m a := f'
    have hcell := f.1 i j (by omega) hj
    have rule (x y z m a : Bool) (t : Fin 3) :
        cellOK 0 x y z m a → ((tag 0 x y z).val+1).testBit t = true →
        (if t.val=0 then x else if t.val=1 then y else z) = true := by
      cases m <;> cases a <;> fin_cases t <;> revert x y z <;> unfold cellOK <;> decide
    have tmp := rule _ _ _ _ _ t (hz ▸ hcell) (by simpa only [cells,hz] using hh)
    have hU : U i j t = true := by fin_cases t <;> simpa using tmp
    obtain ⟨V,sub,su,hv,only⟩ := pins i j t ⟨by omega,hj,hz⟩ t.isLt (fu.1 i j t hU)
    apply build V ⟨sub,su⟩
    have eq (s : Nat) : V i j s = decide (s=t.val) := by
      by_cases e : s=t.val
      · simpa [e] using hv
      · cases h : V i j s
        · simp [e]
        · exact (e (only s h)).elim
    simp only [cells,hz,eq]
    fin_cases t <;> rfl
  · apply build U fu
    have rule (z : Fin 3) (x y q : Bool) (t : Fin 3) : z ≠ 0 →
        ((tag z x y q).val+1).testBit t = true → (tag z x y q).val = (1 <<< t.val)-1 := by
      fin_cases z <;> fin_cases t <;> decide +revert
    exact rule _ _ _ _ t hz hh

private theorem result (C : Nat) (d : Nat → Nat → Fin 3) (_ : 2 ≤ C)
    (L : Nat → Mask → Prop) (base : ∀ T, L 0 T ↔ Sol C d T)
    (succ : ∀ k T, L (k+1) T ↔ Next C d (L k) T) :
    Color C d ↔ L 2 (fun _ _ _ => true) := by
  refine ⟨fun c => forward c L base succ,?_⟩
  intro h
  obtain ⟨T,⟨U,sub,su⟩,pin⟩ := supportFamily base succ h
  apply fromProfiles (familyEdge C d T) (familyWord C d T)
  · obtain ⟨x,hx⟩ := hasEdge su.1 0
    exact ⟨x,x.isLt,U,x,⟨sub,su⟩,hx,rfl⟩
  · intro j hj'
    have hj : j+1<C := by omega
    obtain ⟨l,hl⟩ := hasEdge su.1 j
    obtain ⟨r,hr⟩ := hasEdge su.1 (j+1)
    refine ⟨⟨_,⟨U,l,r,⟨sub,su⟩,hl,hr,rfl⟩,indexGood hj su hl hr⟩,?_,
      projectsL C d T j, projectsR C d T j,?_⟩
    · rintro _ ⟨V,p,q,fv,hp,hq,rfl⟩
      exact markBound (indexGood hj fv.2 hp hq)
    · intro pair mem
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp mem
      have hk' := List.mem_range.mp hk
      let i : Fin 3 := ⟨k/3,by omega⟩
      let t : Fin 3 := ⟨k % 3,by omega⟩
      have e : 3*i.val+t.val=k := by dsimp [i,t]; omega
      simpa only [e] using pinImp hj pin i t

end PEqualNP.Outside.L_lib_25791

theorem PEqualNP.Outside.L_lib_25791 : ∀ (C : ℕ) (d : ℕ → ℕ → Fin 3), 2 ≤ C →
  let sol : (ℕ → ℕ → ℕ → Bool) → Prop := fun T =>
    ∃ m a : ℕ → ℕ → Bool,
      (∀ i j : ℕ, i + 1 < 4 → j + 1 < C →
         (d i j = 1 → m i j = true ∧ a i j = false) ∧
         (d i j = 2 → m i j = false ∧ a i j = true) ∧
         (d i j = 0 →
            (T i j 0 = true ∧ m i j = true ∧ a i j = false) ∨
            (T i j 1 = true ∧ m i j = false ∧ a i j = true) ∨
            (T i j 2 = true ∧ m i j = true ∧ a i j = true) ∨
            (T i j 0 = true ∧ T i j 1 = true ∧ T i j 2 = true ∧ m i j = false ∧ a i j = false))) ∧
      (∀ i j : ℕ, i + 2 < 4 → j + 2 < C → (m i j != m (i + 1) (j + 1)) = (a i (j + 1) != a (i + 1) j))
  ∀ L : ℕ → (ℕ → ℕ → ℕ → Bool) → Prop,
    (∀ T : ℕ → ℕ → ℕ → Bool, ((L 0 T) ↔ (sol T))) →
    (∀ (k : ℕ) (T : ℕ → ℕ → ℕ → Bool), ((L (k + 1) T) ↔
       (∃ T' : ℕ → ℕ → ℕ → Bool,
          (∀ i j t : ℕ, T' i j t = true → T i j t = true) ∧
          (∀ i j : ℕ, i + 1 < 4 → j + 1 < C → d i j = 0 → (T' i j 0 = true ∨ T' i j 1 = true ∨ T' i j 2 = true)) ∧
          sol T' ∧
          (∀ i j t : ℕ, i + 1 < 4 → j + 1 < C → t < 3 → d i j = 0 → T' i j t = true →
             L k (fun i' j' t' => if i' = i ∧ j' = j then decide (t' = t) else T' i' j' t'))))) →
    ((∃ col : ℕ → ℕ → Fin 3,
        ((∀ i j : ℕ, i < 4 → j + 1 < C → col i j ≠ col i (j + 1)) ∧ (∀ i j : ℕ, i + 1 < 4 → j < C → col i j ≠ col (i + 1) j) ∧ (∀ i j : ℕ, i + 1 < 4 → j + 1 < C → (d i j = 1 → col i j ≠ col (i + 1) (j + 1)) ∧ (d i j = 2 → col i (j + 1) ≠ col (i + 1) j)))) ↔
     (L 2 (fun _ _ _ => true))) := by
  exact PEqualNP.Outside.L_lib_25791.result
