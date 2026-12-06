import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25576

abbrev Bit := Fin 2

def lit (e : ℕ) (t : Bit) := 2 * e + t.val

def room (L v : ℕ) (k a b : Bit) := L + 8 * v + 4 * k.val + 2 * a.val + b.val

def mark (O : Finset ℕ) (e : ℕ) : Bit := if e ∈ O then 1 else 0

def count (inc : ℕ → ℕ → ℕ) (O : Finset ℕ) (v : ℕ) :=
  ((Finset.range 4).filter (fun i => inc v i ∈ O)).card

def tog (p e : ℕ) := if e / p % 2 = 0 then e + p else e - p

def move (L : ℕ) (inc : ℕ → ℕ → ℕ) (O : Finset ℕ) (x : ℕ) :=
  if x < L then (if x / 2 ∈ O then (if x % 2 = 0 then x + 1 else x - 1) else x)
  else L + (if inc ((x - L) / 8) (2 * ((x - L) / 4 % 2) + 1) ∈ O then tog 1 (if inc ((x - L) / 8) (2 * ((x - L) / 4 % 2)) ∈ O then tog 2 (x - L) else x - L) else (if inc ((x - L) / 8) (2 * ((x - L) / 4 % 2)) ∈ O then tog 2 (x - L) else x - L))

def Adj (L nb : ℕ) (inc : ℕ → ℕ → ℕ) (c : ℕ → ℕ) (x y : ℕ) : Prop :=
    (x < L ∧ y < L ∧ x / 2 = y / 2 ∧ x ≠ y) ∨
    (x < L ∧ L ≤ y ∧ (y - L) / 8 < nb ∧ ((inc ((y - L) / 8) (2 * ((y - L) / 4 % 2)) = x / 2 ∧ x % 2 = (y - L) / 2 % 2) ∨ (inc ((y - L) / 8) (2 * ((y - L) / 4 % 2) + 1) = x / 2 ∧ x % 2 = (y - L) % 2))) ∨
    (y < L ∧ L ≤ x ∧ (x - L) / 8 < nb ∧ ((inc ((x - L) / 8) (2 * ((x - L) / 4 % 2)) = y / 2 ∧ y % 2 = (x - L) / 2 % 2) ∨ (inc ((x - L) / 8) (2 * ((x - L) / 4 % 2) + 1) = y / 2 ∧ y % 2 = (x - L) % 2))) ∨
    (L ≤ x ∧ L ≤ y ∧ (x - L) / 8 = (y - L) / 8 ∧ (x - L) / 8 < nb ∧
      (((x - L) / 4 % 2 = (y - L) / 4 % 2 ∧ (x - L) % 2 = (y - L) % 2 ∧ (x - L) / 2 % 2 ≠ (y - L) / 2 % 2) ∨
       ((x - L) / 4 % 2 ≠ (y - L) / 4 % 2 ∧ ((x - L) / 2 % 2 + (x - L) % 2 + (y - L) / 2 % 2 + (y - L) % 2 + c ((x - L) / 8)) % 2 = 1)))

theorem coords (ne x : ℕ) : (∃ e < ne, ∃ t, x = lit e t) ∨
    ∃ v k a b, x = room (2 * ne) v k a b := by
  by_cases h : x < 2 * ne
  · exact Or.inl ⟨x / 2, by omega, ⟨x % 2, by omega⟩, by dsimp [lit]; omega⟩
  · let r := x - 2 * ne
    refine Or.inr ⟨r / 8, ⟨r / 4 % 2, by omega⟩, ⟨r / 2 % 2, by omega⟩,
      ⟨r % 2, by omega⟩, ?_⟩
    dsimp [room,r]
    omega

theorem lit_low {e ne : ℕ} (he : e < ne) (t : Bit) : lit e t < 2 * ne := by
  dsimp [lit]; omega

@[simp] theorem lit_div (e : ℕ) (t : Bit) : lit e t / 2 = e := by dsimp [lit]; omega
@[simp] theorem lit_mod (e : ℕ) (t : Bit) : lit e t % 2 = t.val := by dsimp [lit]; omega

theorem room_high (L v : ℕ) (k a b : Bit) : L ≤ room L v k a b := by dsimp [room]; omega
@[simp] theorem room_v (L v : ℕ) (k a b : Bit) : (room L v k a b - L) / 8 = v := by
  dsimp [room]; omega
@[simp] theorem room_k (L v : ℕ) (k a b : Bit) : (room L v k a b - L) / 4 % 2 = k.val := by
  dsimp [room]; omega
@[simp] theorem room_a (L v : ℕ) (k a b : Bit) : (room L v k a b - L) / 2 % 2 = a.val := by
  dsimp [room]; omega
@[simp] theorem room_b (L v : ℕ) (k a b : Bit) : (room L v k a b - L) % 2 = b.val := by
  dsimp [room]; omega

theorem move_lit {e ne : ℕ} (he : e < ne) (inc O) (t : Bit) :
    move (2 * ne) inc O (lit e t) = lit e (t + mark O e) := by
  simp only [move,ite_eq_left (lit_low he t),lit_div,lit_mod,mark]
  split <;> simp [lit,Fin.val_add]
  split <;> omega

theorem move_room (L v : ℕ) (inc O) (k a b : Bit) :
    move L inc O (room L v k a b) =
    room L v k (a + mark O (inc v (2 * k.val))) (b + mark O (inc v (2 * k.val + 1))) := by
  simp only [move,ite_eq_right (not_lt.mpr (room_high L v k a b)),room_v,room_k,mark]
  have low (p q : Bit) : tog 1 (room L v k p q - L) = room L v k p (q + 1) - L := by
    unfold tog
    simp only [Nat.div_one,room_b]
    split <;> dsimp [room,Fin.val_add] <;> omega
  have high : tog 2 (room L v k a b - L) = room L v k (a + 1) b - L := by
    unfold tog
    simp only [room_a]
    split <;> dsimp [room,Fin.val_add] <;> omega
  by_cases h : inc v (2 * k.val) ∈ O <;> by_cases j : inc v (2 * k.val + 1) ∈ O <;>
    simp [h,j,high,low, Nat.add_sub_of_le (room_high ..)]

def Mix (inc : ℕ → ℕ → ℕ) (e : ℕ) (t : Bit) (v : ℕ) (k a b : Bit) : Prop :=
  (inc v (2 * k.val) = e ∧ t = a) ∨ (inc v (2 * k.val + 1) = e ∧ t = b)

def Inside (z : Bit) (k a b j p q : Bit) : Prop :=
  (k = j ∧ b = q ∧ a ≠ p) ∨ (k ≠ j ∧ a + b + p + q + z = 1)

theorem adj_ll {ne e f : ℕ} (he : e < ne) (hf : f < ne) (nb inc c t s) :
    Adj (2 * ne) nb inc c (lit e t) (lit f s) ↔ e = f ∧ t ≠ s := by
  simp [Adj, lit_low he, lit_low hf, Nat.not_le.mpr (lit_low he t),
    Nat.not_le.mpr (lit_low hf s)]
  by_cases h : e = f <;> simp [h,lit,Fin.val_inj]

theorem adj_lr {ne e : ℕ} (he : e < ne) (nb inc c t v k a b) :
    Adj (2 * ne) nb inc c (lit e t) (room (2 * ne) v k a b) ↔ v < nb ∧ Mix inc e t v k a b := by
  simp [Adj,Mix,Fin.val_inj,lit_low he, Nat.not_le.mpr (lit_low he t),room_high,
    not_lt.mpr (room_high (2 * ne) v k a b)]

theorem adj_rl {ne e : ℕ} (he : e < ne) (nb inc c t v k a b) :
    Adj (2 * ne) nb inc c (room (2 * ne) v k a b) (lit e t) ↔ v < nb ∧ Mix inc e t v k a b := by
  simp [Adj,Mix,Fin.val_inj,lit_low he, Nat.not_le.mpr (lit_low he t),room_high,
    not_lt.mpr (room_high (2 * ne) v k a b)]

def bit (z : ℕ) : Bit := ⟨z % 2, by omega⟩

theorem parity (a b p q : Bit) (z : ℕ) :
    (a.val + b.val + p.val + q.val + z) % 2 = 1 ↔ a + b + p + q + bit z = 1 := by
  rw [← Fin.val_inj]
  simp only [Fin.val_add,bit,Fin.val_one]
  omega

theorem adj_rr (L nb inc c v w k a b j p q) :
    Adj L nb inc c (room L v k a b) (room L w j p q) ↔
      v = w ∧ v < nb ∧ Inside (bit (c v)) k a b j p q := by
  simp [Adj, Inside, Fin.val_inj, room_high,not_lt.mpr (room_high L v k a b),
    not_lt.mpr (room_high L w j p q),parity]

theorem act_mix (inc O e t v k a b) :
    Mix inc e (t + mark O e) v k (a + mark O (inc v (2 * k.val)))
      (b + mark O (inc v (2 * k.val + 1))) ↔ Mix inc e t v k a b := by
  unfold Mix
  by_cases h : inc v (2 * k.val) = e <;> by_cases j : inc v (2 * k.val + 1) = e <;>
    simp [h,j]

theorem bit_add (x y : ℕ) : bit (x + y) = bit x + bit y := by
  apply Fin.ext
  simp only [bit,Fin.val_add]
  omega

theorem count_four (inc O v) : bit (count inc O v) =
    mark O (inc v 0) + mark O (inc v 1) + mark O (inc v 2) + mark O (inc v 3) := by
  have eqn : count inc O v = ∑ i ∈ Finset.range 4, (if inc v i ∈ O then 1 else 0 : ℕ) := by
    simp [count]
  rw [eqn]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,bit_add]
  have conv (j : ℕ) : bit (if inc v j ∈ O then 1 else 0) = mark O (inc v j) := by
    unfold mark
    split <;> rfl
  simp only [conv]

theorem count_halves (inc O v) (k j : Bit) (h : k ≠ j) :
    bit (count inc O v) = mark O (inc v (2*k.val)) + mark O (inc v (2*k.val+1)) +
    mark O (inc v (2*j.val)) + mark O (inc v (2*j.val+1)) := by
  rw [count_four]
  fin_cases k <;> fin_cases j <;> first | exact (h rfl).elim | rfl | (dsimp; abel)

theorem twice (x : Bit) : x + x = 0 := by fin_cases x <;> decide

theorem bit_cancel (a b p q z h i l m : Bit) :
    a + h + (b + i) + (p + l) + (q + m) + (z + (h + i + l + m)) =
      a + b + p + q + z := by
  calc
    _ = a + b + p + q + z + (h + h) + (i + i) + (l + l) + (m + m) := by abel
    _ = _ := by simp [twice]

theorem act_inside (inc O v z k a b j p q) :
    Inside (bit (z + count inc O v)) k (a + mark O (inc v (2*k.val)))
      (b + mark O (inc v (2*k.val+1))) j (p + mark O (inc v (2*j.val)))
      (q + mark O (inc v (2*j.val+1))) ↔ Inside (bit z) k a b j p q := by
  by_cases h : k = j
  · subst j
    simp [Inside]
  · simp [Inside,h,bit_add,count_halves inc O v k j h,bit_cancel]

theorem adj_move (ne nb inc c O x y) :
    Adj (2*ne) nb inc c x y ↔ Adj (2*ne) nb inc (fun v => c v + count inc O v)
      (move (2*ne) inc O x) (move (2*ne) inc O y) := by
  rcases coords ne x with ⟨e,he,t,rfl⟩ | ⟨v,k,a,b,rfl⟩ <;>
    rcases coords ne y with ⟨f,hf,s,rfl⟩ | ⟨w,j,p,q,rfl⟩
  · simp only [move_lit he,move_lit hf,adj_ll he hf]
    by_cases h : e = f <;> simp [h]
  · simp only [move_lit he,move_room,adj_lr he,act_mix]
  · simp only [move_lit hf,move_room,adj_rl hf,act_mix]
  · simp only [move_room,adj_rr]
    by_cases h : v = w
    · subst w
      simp only [act_inside]
    · simp [h]

theorem move_props (ne nb inc O P x) (hx : x < 2 * ne + 8 * nb) :
    move (2*ne) inc O x < 2*ne + 8*nb ∧ move (2*ne) inc O (move (2*ne) inc O x) = x ∧
    move (2*ne) inc O (move (2*ne) inc P x) = move (2*ne) inc P (move (2*ne) inc O x) := by
  rcases coords ne x with ⟨e,he,t,rfl⟩ | ⟨v,k,a,b,rfl⟩
  · simp only [move_lit he]
    refine ⟨lt_of_lt_of_le (lit_low he _) (by omega), ?_, ?_⟩
    · simp [add_assoc, twice]
    · rw [add_right_comm]
  · simp only [move_room]
    constructor
    · dsimp [room] at hx ⊢
      omega
    constructor
    · simp [add_assoc, twice]
    · congr 1 <;> abel

theorem charges (ne nb inc c d) :
    (∀ x y, x < 2*ne + 8*nb → y < 2*ne + 8*nb →
      (Adj (2*ne) nb inc c x y ↔ Adj (2*ne) nb inc d x y)) ↔
    ∀ v < nb, bit (c v) = bit (d v) := by
  constructor
  · intro h v hv
    have bound (k : Bit) : room (2*ne) v k 0 0 < 2*ne + 8*nb := by
      dsimp [room]; omega
    have eqn := h _ _ (bound 0) (bound 1)
    simp [adj_rr,Inside,hv] at eqn
    generalize bit (c v) = a at *
    generalize bit (d v) = b at *
    fin_cases a <;> fin_cases b <;> simp_all
  · intro h x y _ _
    rcases coords ne x with ⟨e,he,t,rfl⟩ | ⟨v,k,a,b,rfl⟩ <;>
      rcases coords ne y with ⟨f,hf,s,rfl⟩ | ⟨w,j,p,q,rfl⟩
    · simp only [adj_ll he hf]
    · simp only [adj_lr he]
    · simp only [adj_rl hf]
    · by_cases hv : v < nb
      · simp only [adj_rr,h v hv]
      · simp [adj_rr,hv]

theorem result (nb ne inc c O P) :
    (∀ x y, x < 2*ne + 8*nb → y < 2*ne + 8*nb →
      (Adj (2*ne) nb inc c x y ↔ Adj (2*ne) nb inc (fun v => c v + count inc O v)
        (move (2*ne) inc O x) (move (2*ne) inc O y))) ∧
    ((∀ x y, x < 2*ne + 8*nb → y < 2*ne + 8*nb →
      (Adj (2*ne) nb inc c x y ↔ Adj (2*ne) nb inc c
        (move (2*ne) inc O x) (move (2*ne) inc O y))) ↔
      ∀ v < nb, count inc O v % 2 = 0) ∧
    (∀ x, x < 2*ne + 8*nb → move (2*ne) inc O x < 2*ne + 8*nb ∧
      move (2*ne) inc O (move (2*ne) inc O x) = x ∧
      move (2*ne) inc O (move (2*ne) inc P x) = move (2*ne) inc P (move (2*ne) inc O x)) := by
  refine ⟨fun x y _ _ => adj_move ne nb inc c O x y, ?_, move_props ne nb inc O P⟩
  let f := move (2*ne) inc O
  let d := fun v => c v + count inc O v
  constructor
  · intro auto
    have same (x y) (hx : x < 2*ne + 8*nb) (hy : y < 2*ne + 8*nb) :
        Adj (2*ne) nb inc c x y ↔ Adj (2*ne) nb inc d x y := by
      have ix := (move_props ne nb inc O P x hx).2.1
      have iy := (move_props ne nb inc O P y hy).2.1
      exact (auto x y hx hy).trans (by simpa only [f,ix,iy] using adj_move ne nb inc c O (f x) (f y))
    intro v hv
    have hh := (charges ne nb inc c d).mp same v hv
    have hh' := congrArg Fin.val hh
    dsimp [d,bit] at hh'
    omega
  · intro even
    have same := (charges ne nb inc c d).mpr (by
      intro v hv
      apply Fin.ext
      dsimp [d,bit]
      have := even v hv
      omega)
    intro x y hx hy
    exact (adj_move ne nb inc c O x y).trans
      (same (f x) (f y) (move_props ne nb inc O P x hx).1 (move_props ne nb inc O P y hy).1).symm

end PEqualNP.Outside.L_lib_25576

theorem PEqualNP.Outside.L_lib_25576 : ∀ (nb ne : ℕ) (inc : ℕ → ℕ → ℕ) (c : ℕ → ℕ),
  (∀ v i : ℕ, v < nb → i < 4 → inc v i < ne) →
  let L := 2 * ne
  let A : (ℕ → ℕ) → ℕ → ℕ → Prop := fun c x y =>
    (x < L ∧ y < L ∧ x / 2 = y / 2 ∧ x ≠ y) ∨
    (x < L ∧ L ≤ y ∧ (y - L) / 8 < nb ∧ ((inc ((y - L) / 8) (2 * ((y - L) / 4 % 2)) = x / 2 ∧ x % 2 = (y - L) / 2 % 2) ∨ (inc ((y - L) / 8) (2 * ((y - L) / 4 % 2) + 1) = x / 2 ∧ x % 2 = (y - L) % 2))) ∨
    (y < L ∧ L ≤ x ∧ (x - L) / 8 < nb ∧ ((inc ((x - L) / 8) (2 * ((x - L) / 4 % 2)) = y / 2 ∧ y % 2 = (x - L) / 2 % 2) ∨ (inc ((x - L) / 8) (2 * ((x - L) / 4 % 2) + 1) = y / 2 ∧ y % 2 = (x - L) % 2))) ∨
    (L ≤ x ∧ L ≤ y ∧ (x - L) / 8 = (y - L) / 8 ∧ (x - L) / 8 < nb ∧
      (((x - L) / 4 % 2 = (y - L) / 4 % 2 ∧ (x - L) % 2 = (y - L) % 2 ∧ (x - L) / 2 % 2 ≠ (y - L) / 2 % 2) ∨
       ((x - L) / 4 % 2 ≠ (y - L) / 4 % 2 ∧ ((x - L) / 2 % 2 + (x - L) % 2 + (y - L) / 2 % 2 + (y - L) % 2 + c ((x - L) / 8)) % 2 = 1)))
  let tog : ℕ → ℕ → ℕ := fun p e => if e / p % 2 = 0 then e + p else e - p
  let ps : Finset ℕ → ℕ → ℕ := fun O x =>
    if x < L then (if x / 2 ∈ O then (if x % 2 = 0 then x + 1 else x - 1) else x)
    else L + (if inc ((x - L) / 8) (2 * ((x - L) / 4 % 2) + 1) ∈ O then tog 1 (if inc ((x - L) / 8) (2 * ((x - L) / 4 % 2)) ∈ O then tog 2 (x - L) else x - L) else (if inc ((x - L) / 8) (2 * ((x - L) / 4 % 2)) ∈ O then tog 2 (x - L) else x - L))
  let deg : Finset ℕ → ℕ → ℕ := fun O v => ((Finset.range 4).filter (fun i => inc v i ∈ O)).card
  ∀ O O' : Finset ℕ,
    (∀ x y : ℕ, x < L + 8 * nb → y < L + 8 * nb → (A c x y ↔ A (fun v => c v + deg O v) (ps O x) (ps O y))) ∧
    ((∀ x y : ℕ, x < L + 8 * nb → y < L + 8 * nb → (A c x y ↔ A c (ps O x) (ps O y))) ↔ ∀ v : ℕ, v < nb → deg O v % 2 = 0) ∧
    (∀ x : ℕ, x < L + 8 * nb → ps O x < L + 8 * nb ∧ ps O (ps O x) = x ∧ ps O (ps O' x) = ps O' (ps O x)) := by
  intro nb ne inc c _ L A tog ps deg O P
  exact PEqualNP.Outside.L_lib_25576.result nb ne inc c O P
