import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1517_aux

def wave (h m : Nat) := min (m % (2*h)) (2*h-m % (2*h))
def tri (a m : Nat) := wave (2^a) m
def D (t m : Nat) := ∑ a ∈ Finset.range t, tri a m
def gap (u v : Nat) := (u-v)+(v-u)

theorem modPair (x p r : Nat) (hp : 0 < p) (hr : r < 2) :
    (2*x+r) % (2*p) = 2*(x%p)+r := by
  have hx := Nat.mod_lt x hp
  have h : 2*x+r = (2*(x%p)+r) + (2*p)*(x/p) := by
    have := Nat.mod_add_div x p
    calc
      _ = 2*(x%p + p*(x/p))+r := by rw [this]
      _ = _ := by ring
  rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

theorem modNext (x p : Nat) (hp : 0 < p) :
    (x+1)%p = if x%p+1=p then 0 else x%p+1 := by
  rw [← Nat.mod_add_mod]
  have := Nat.mod_lt x hp
  split
  · rename_i h; rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

theorem waveEven (h m : Nat) (hh : 0 < h) :
    wave (2*h) (2*m) = 2*wave h m := by
  unfold wave
  have hm := modPair m (2*h) 0 (by omega) (by decide)
  simp only [Nat.add_zero] at hm
  rw [hm]
  omega

theorem waveOdd (h m : Nat) (hh : 0 < h) :
    wave (2*h) (2*m+1) = wave h m + wave h (m+1) := by
  unfold wave
  rw [modPair _ _ _ (by omega) (by decide), modNext _ _ (by omega)]
  have := Nat.mod_lt m (by omega : 0 < 2*h)
  split <;> omega

theorem evenD (t m : Nat) : D (t+1) (2*m) = 2*D t m := by
  unfold D
  rw [Finset.sum_range_succ', Finset.mul_sum]
  rw [show tri 0 (2*m) = 0 by simp [tri, wave], Nat.add_zero]
  apply Finset.sum_congr rfl
  intro i _
  exact (by simpa only [pow_succ', tri] using waveEven (2^i) m (by positivity))

theorem oddD (t m : Nat) : D (t+1) (2*m+1) = D t m + D t (m+1) + 1 := by
  unfold D
  rw [Finset.sum_range_succ', ← Finset.sum_add_distrib]
  have h : tri 0 (2*m+1) = 1 := by simp [tri, wave]
  rw [h]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simpa only [tri,pow_succ'] using waveOdd (2^i) m (by positivity)

theorem midpoint (t a b : Nat) : D (t+1) (a+b) ≤ D t a + D t b + gap a b := by
  induction t generalizing a b with
  | zero =>
    simp [D, tri, wave, gap]
    omega
  | succ t ih =>
    obtain ⟨i, hi⟩ : ∃ i, a = 2*i ∨ a = 2*i+1 := ⟨a/2, by omega⟩
    obtain ⟨j, hj⟩ : ∃ j, b = 2*j ∨ b = 2*j+1 := ⟨b/2, by omega⟩
    have h₀ := ih i j
    have h₁ := ih (i+1) j
    have h₂ := ih i (j+1)
    simp only [Nat.add_assoc, Nat.add_comm 1 j] at h₁ h₂
    rw [← Nat.add_assoc] at h₁ h₂
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · rw [← Nat.mul_add, evenD, evenD, evenD]
      unfold gap at *
      omega
    · rw [show 2*i+(2*j+1) = 2*(i+j)+1 by omega, oddD, evenD, oddD]
      unfold gap at *
      omega
    · rw [show (2*i+1)+2*j = 2*(i+j)+1 by omega, oddD, oddD, evenD]
      unfold gap at *
      omega
    · rw [show (2*i+1)+(2*j+1) = 2*(i+j+1) by omega, evenD, oddD, oddD]
      unfold gap at *
      omega

theorem waveSub (h a b : Nat) (hh : 0 < h) : wave h (a+b) ≤ wave h a + wave h b := by
  unfold wave
  have ha := Nat.mod_lt a (by omega : 0 < 2*h)
  have hb := Nat.mod_lt b (by omega : 0 < 2*h)
  rw [Nat.add_mod]
  by_cases hs : a%(2*h)+b%(2*h) < 2*h
  · rw [Nat.mod_eq_of_lt hs]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

def mass (t : Nat) (w : Nat → Nat) := ∑ x ∈ Finset.range (2^t), w x

def boundary (t : Nat) (w : Nat → Nat) (a : Nat) :=
  ∑ b ∈ Finset.range (2^(t-1-a)), ∑ x ∈ Finset.range (2^a),
    gap (w (2*2^a*b+x)) (w (2*2^a*b+2^a+x))

theorem massSplit (t : Nat) (w : Nat → Nat) :
    mass (t+1) w = mass t w + mass t (fun x => w (2^t+x)) := by
  simp only [mass, pow_succ, Nat.mul_two, Finset.sum_range_add]

theorem bSplit {a t : Nat} (ha : a < t) (w : Nat → Nat) :
    boundary (t+1) w a = boundary t w a + boundary t (fun x => w (2^t+x)) a := by
  have hpow : 2*2^a * 2^(t-1-a) = 2^t := by
    rw [← pow_succ', ← pow_add]
    congr 1
    omega
  unfold boundary
  rw [show (t+1)-1-a = (t-1-a)+1 by omega, pow_succ, Nat.mul_two, Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro x _
  rw [Nat.mul_add, hpow]
  simp only [Nat.add_assoc]

theorem gapSum (s : Finset Nat) (f g : Nat → Nat) :
    gap (s.sum f) (s.sum g) ≤ ∑ x ∈ s, gap (f x) (g x) := by
  induction s using Finset.induction_on with
  | empty => simp [gap]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    change gap (f i + s.sum f) (g i + s.sum g) ≤ gap (f i) (g i) + _
    unfold gap at *
    omega

theorem topBound (t : Nat) (w : Nat → Nat) :
    gap (mass t w) (mass t (fun x => w (2^t+x))) ≤ boundary (t+1) w t := by
  simpa [mass, boundary] using gapSum (Finset.range (2^t)) w (fun x => w (2^t+x))

theorem prefixBound (t k : Nat) (hk : k ≤ t) (w : Nat → Nat) :
    D k (mass t w) ≤ ∑ a ∈ Finset.range k, boundary t w a := by
  induction t generalizing k w with
  | zero =>
    obtain rfl : k = 0 := by omega
    simp [D]
  | succ t ih =>
    let w' := fun x => w (2^t+x)
    have hs (j : Nat) (hj : j ≤ t) :
        (∑ a ∈ Finset.range j, boundary (t+1) w a) =
        (∑ a ∈ Finset.range j, boundary t w a) + ∑ a ∈ Finset.range j, boundary t w' a := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a ha
      exact bSplit (lt_of_lt_of_le (Finset.mem_range.mp ha) hj) _
    rw [massSplit]
    change D k (mass t w + mass t w') ≤ _
    by_cases he : k = t+1
    · subst k
      rw [Finset.sum_range_succ, hs t le_rfl]
      exact (midpoint t _ _).trans (Nat.add_le_add (Nat.add_le_add (ih t le_rfl w)
        (ih t le_rfl w')) (topBound t w))
    · have hkt : k ≤ t := by omega
      rw [hs k hkt]
      apply le_trans _ (Nat.add_le_add (ih k hkt w) (ih k hkt w'))
      unfold D
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun a _ => waveSub _ _ _ (by positivity)

theorem abel (n : Nat) (p f g : Nat → Nat) (hp : ∀ a b, a ≤ b → b < n → p b ≤ p a)
    (hs : ∀ k, k ≤ n → (∑ a ∈ Finset.range k, f a) ≤ ∑ a ∈ Finset.range k, g a) :
    (∑ a ∈ Finset.range n, p a*f a) ≤ ∑ a ∈ Finset.range n, p a*g a := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    let q := fun a => p a - p n
    have hq : ∀ a b, a ≤ b → b < n → q b ≤ q a := by
      intro a b hab hb
      exact Nat.sub_le_sub_right (hp _ _ hab (by omega)) _
    have h₁ := ih q hq (fun k hk => hs k (by omega))
    have h₂ := Nat.mul_le_mul_left (p n) (hs (n+1) le_rfl)
    have eqn (v : Nat → Nat) : (∑ a ∈ Finset.range (n+1), p a*v a) =
        (∑ a ∈ Finset.range n, q a*v a) + p n*(∑ a ∈ Finset.range (n+1), v a) := by
      rw [Finset.mul_sum, Finset.sum_range_succ, Finset.sum_range_succ (f := fun a => p n*v a),
        ← Nat.add_assoc, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro a ha
      rw [← Nat.add_mul, Nat.sub_add_cancel (hp _ _ (Nat.le_of_lt (Finset.mem_range.mp ha)) (by omega))]
    rw [eqn,eqn]
    exact Nat.add_le_add h₁ h₂

def fill (N m x : Nat) := m/N + if x < m%N then 1 else 0

theorem massFill (t m : Nat) : mass t (fill (2^t) m) = m := by
  let N := 2^t
  have hN : 0 < N := by dsimp [N]; positivity
  have hr := Nat.mod_lt m hN
  have he : ((Finset.range N).filter fun x => x < m%N) = Finset.range (m%N) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  change (∑ x ∈ Finset.range N, (m/N + if x < m%N then 1 else 0)) = _
  simp [Finset.sum_add_distrib, Finset.sum_boole, he, Nat.div_add_mod]

theorem slice (h r : Nat) (hr : r ≤ 2*h) :
    (∑ x ∈ Finset.range h, (if x < r ∧ r ≤ h+x then 1 else 0)) = min r (2*h-r) := by
  rw [Finset.sum_boole]
  have he : ((Finset.range h).filter fun x => x < r ∧ r ≤ h+x) =
      Finset.Ico (r-h) (min r h) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, lt_min_iff]
    omega
  rw [he, Nat.card_Ico]
  change min r h - (r-h) = min r (2*h-r)
  omega

theorem fillBlock (h B m : Nat) (hh : 0 < h) (hB : 0 < B) :
    (∑ b ∈ Finset.range B, ∑ x ∈ Finset.range h,
      gap (fill (2*h*B) m (2*h*b+x)) (fill (2*h*B) m (2*h*b+h+x))) = wave h m := by
  let p := 2*h
  let r := m%(p*B)
  let k := r/p
  let v := r%p
  have hp : 0 < p := by dsimp [p]; omega
  have hr : r < p*B := Nat.mod_lt _ (by positivity)
  have hk : k < B := (Nat.div_lt_iff_lt_mul hp).mpr (by simpa [Nat.mul_comm] using hr)
  have hv : v < p := Nat.mod_lt _ hp
  have he : v + p*k = r := Nat.mod_add_div _ _
  have hstep (b x) :
      gap (fill (p*B) m (p*b+x)) (fill (p*B) m (p*b+h+x)) =
        if p*b+x < r ∧ r ≤ p*b+h+x then 1 else 0 := by
    unfold fill gap
    change (_ + (if p*b+x < r then 1 else 0) - _ + _) = _
    split_ifs <;> omega
  change (∑ b ∈ Finset.range B, ∑ x ∈ Finset.range h,
    gap (fill (p*B) m (p*b+x)) (fill (p*B) m (p*b+h+x))) = _
  simp_rw [hstep]
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hk)]
  · have hs : ∀ x, (p*k+x < r ∧ r ≤ p*k+h+x) ↔ (x < v ∧ v ≤ h+x) := by intro; omega
    simp_rw [hs]
    rw [slice h v (by dsimp [p] at hv; omega)]
    have hm : v = m%p := Nat.mod_mod_of_dvd _ (dvd_mul_right p B)
    rw [hm]
    rfl
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro x hx
    have hx' := Finset.mem_range.mp hx
    rcases lt_or_gt_of_ne hb with hlt | hgt
    · have hle := Nat.mul_le_mul_left p (show b+1 ≤ k by omega)
      rw [Nat.mul_succ] at hle
      have hp' : p = 2*h := rfl
      split_ifs <;> omega
    · have hle := Nat.mul_le_mul_left p (show k+1 ≤ b by omega)
      rw [Nat.mul_succ] at hle
      split_ifs <;> omega

theorem fillBoundary {a t : Nat} (ha : a < t) (m : Nat) :
    boundary t (fill (2^t) m) a = tri a m := by
  have hp : 2*2^a * 2^(t-1-a) = 2^t := by
    rw [← pow_succ', ← pow_add]
    congr 1
    omega
  simpa only [hp, boundary, tri] using fillBlock (2^a) (2^(t-1-a)) m (by positivity) (by positivity)

theorem recorded_statement :
∀ (t m : Nat) (price : Fin t → Nat), Antitone price →
  let N := 2^t
  let boundary := fun (w : Nat → Nat) (a : Fin t) =>
    let h := 2^a.val
    ∑ b ∈ Finset.range (2^(t-1-a.val)), ∑ x ∈ Finset.range h,
      let l := w (2*h*b+x)
      let r := w (2*h*b+h+x)
      (l-r) + (r-l)
  let cost := fun (w : Nat → Nat) => ∑ a, price a * boundary w a
  let target := ∑ a : Fin t, price a *
    (let p := 2^(a.val+1); min (m % p) (p - m % p))
  (∀ w : Nat → Nat, (∑ x ∈ Finset.range N, w x) = m → target ≤ cost w) ∧
    ∃ w : Nat → Nat, (∑ x ∈ Finset.range N, w x) = m ∧ cost w = target := by
  intro t m price hp
  dsimp only
  simp only [pow_succ' 2]
  change (∀ w : Nat → Nat, mass t w = m → (∑ a, price a * tri a.val m) ≤
      ∑ a, price a * boundary t w a.val) ∧
    ∃ w : Nat → Nat, mass t w = m ∧ (∑ a, price a * boundary t w a.val) =
      ∑ a, price a * tri a.val m
  constructor
  · intro w hw
    let p := fun a => if h : a < t then price ⟨a,h⟩ else 0
    have hmono (a b : Nat) (hab : a ≤ b) (hb : b < t) : p b ≤ p a := by
      simp only [p, dite_eq_left hb, dite_eq_left (lt_of_le_of_lt hab hb)]
      exact hp (show (⟨a,lt_of_le_of_lt hab hb⟩ : Fin t) ≤ ⟨b,hb⟩ from hab)
    have hpre (k) (hk : k ≤ t) := prefixBound t k hk w
    rw [hw] at hpre
    have r := abel t p (fun a => tri a m) (boundary t w) hmono hpre
    rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range] at r
    simpa [p] using r
  · refine ⟨fill (2^t) m, massFill t m, Finset.sum_congr rfl ?_⟩
    intro a _
    rw [fillBoundary a.isLt]

end PEqualNP.Outside.L_lib_1517_aux

theorem PEqualNP.Outside.L_lib_1517 :
∀ (t m : Nat) (price : Fin t → Nat), Antitone price →
  let N := 2^t
  let boundary := fun (w : Nat → Nat) (a : Fin t) =>
    let h := 2^a.val
    ∑ b ∈ Finset.range (2^(t-1-a.val)), ∑ x ∈ Finset.range h,
      let l := w (2*h*b+x)
      let r := w (2*h*b+h+x)
      (l-r) + (r-l)
  let cost := fun (w : Nat → Nat) => ∑ a, price a * boundary w a
  let target := ∑ a : Fin t, price a *
    (let p := 2^(a.val+1); min (m % p) (p - m % p))
  (∀ w : Nat → Nat, (∑ x ∈ Finset.range N, w x) = m → target ≤ cost w) ∧
    ∃ w : Nat → Nat, (∑ x ∈ Finset.range N, w x) = m ∧ cost w = target :=
  PEqualNP.Outside.L_lib_1517_aux.recorded_statement
