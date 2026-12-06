import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_693

universe u v
variable {X : Type u} {Z : Type v}

private def Owned (f : X → X → Bool) :=
  (∀ x y y', f x y = f x y') ∨ (∀ x x' y, f x y = f x' y)

private def Game (W : X → X → Z → Prop) : ℕ → (X → X → Prop) → Prop
  | 0, G => ∃ z, ∀ x y, G x y → W x y z
  | k+1, G => ∃ f, Owned f ∧ ∀ b, Game W k (fun x y => G x y ∧ f x y = b)

private theorem weaken {W : X → X → Z → Prop} {k : ℕ} {G G' : X → X → Prop}
    (h : ∀ x y, G' x y → G x y) (p : Game W k G) : Game W k G' := by
  induction k generalizing G G' with
  | zero =>
    obtain ⟨z, hz⟩ := p
    exact ⟨z, fun x y h' => hz x y (h x y h')⟩
  | succ k ih =>
    obtain ⟨f, hf, p⟩ := p
    exact ⟨f, hf, fun b => ih (fun x y hx => ⟨h x y hx.1, hx.2⟩) (p b)⟩

private theorem pad {W : X → X → Z → Prop} {G : X → X → Prop} {d k : ℕ}
    (h : d ≤ k) (p : Game W d G) : Game W k G := by
  induction h with
  | refl => exact p
  | step _ ih =>
    exact ⟨fun _ _ => false, Or.inl (by intros; rfl),
      fun _ => weaken (fun _ _ hx => hx.1) ih⟩

private theorem bitQuery {W : X → X → Z → Prop} {k : ℕ} {G : X → X → Prop}
    (f : X → X → Bool) (hf : Owned f)
    (cont : ∀ b, Game W k (fun x y => G x y ∧ f x y = b)) :
    Game W (k+1) G := ⟨f, hf, cont⟩

private theorem numQuery {W : X → X → Z → Prop} {k : ℕ} {G : X → X → Prop}
    (a : ℕ) (f : X → X → ℕ)
    (hf : (∀ x y y', f x y = f x y') ∨ (∀ x x' y, f x y = f x' y))
    (bound : ∀ x y, G x y → f x y < 2^a)
    (cont : ∀ r, Game W k (fun x y => G x y ∧ f x y = r)) : Game W (k+a) G := by
  induction a generalizing G f with
  | zero =>
    exact weaken (fun x y h => ⟨h, by have := bound x y h; simpa using this⟩) (cont 0)
  | succ a ih =>
    apply bitQuery (fun x y => decide (f x y % 2 = 1))
    · rcases hf with h | h
      · left; intro x y y'; dsimp only; rw [h x y y']
      · right; intro x x' y; dsimp only; rw [h x x' y]
    intro b
    apply ih (f := fun x y => f x y / 2)
    · rcases hf with h | h
      · left; intro x y y'; rw [h x y y']
      · right; intro x x' y; rw [h x x' y]
    · intro x y hx
      have hh := bound x y hx.1
      rw [pow_succ] at hh
      omega
    · intro r
      apply weaken _ (cont (2*r + (if b then 1 else 0)))
      rintro x y ⟨⟨hg, hb⟩, hr⟩
      refine ⟨hg, ?_⟩
      change f x y / 2 = r at hr
      cases b <;> simp_all <;> omega

private def Local {d : ℕ} (τ : X → X → Fin d → Bool) :=
  ∀ t : Fin d, ∀ w : Fin d → Bool,
    (∀ x y y', (∀ u < t, τ x y u = w u) → (∀ u < t, τ x y' u = w u) →
        τ x y t = τ x y' t) ∨
    (∀ x x' y, (∀ u < t, τ x y u = w u) → (∀ u < t, τ x' y u = w u) →
        τ x y t = τ x' y t)

private theorem realize {W : X → X → Z → Prop} {k : ℕ} {G : X → X → Prop}
    (p : Game W k G) : ∃ (τ : X → X → Fin k → Bool) (o : (Fin k → Bool) → Z),
      Local τ ∧ ∀ x y, G x y → W x y (o (τ x y)) := by
  classical
  induction k generalizing G with
  | zero =>
    obtain ⟨z, hz⟩ := p
    exact ⟨fun _ _ => Fin.elim0, fun _ => z, fun t => t.elim0, hz⟩
  | succ k ih =>
    obtain ⟨f, hf, hp⟩ := p
    choose τ o hloc hw using fun b => ih (hp b)
    let tr : X → X → Fin (k+1) → Bool := fun x y => Fin.cons (f x y) (τ (f x y) x y)
    refine ⟨tr, fun w => o (w 0) (Fin.tail w), ?_, ?_⟩
    · intro t
      refine Fin.cases ?_ (fun i => ?_) t
      · intro w
        rcases hf with h | h
        · exact Or.inl (fun x y y' _ _ => h x y y')
        · exact Or.inr (fun x x' y _ _ => h x x' y)
      · intro w
        have past {x y : X} (h : ∀ u < i.succ, tr x y u = w u) :
            f x y = w 0 ∧ ∀ u < i, τ (w 0) x y u = Fin.tail w u := by
          have he := h 0 (by simp)
          change f x y = w 0 at he
          refine ⟨he, fun u hu => ?_⟩
          simpa [tr, he, Fin.tail] using h u.succ (Fin.succ_lt_succ_iff.mpr hu)
        rcases hloc (w 0) i (Fin.tail w) with h | h
        · left
          intro x y y' h₁ h₂
          simpa [tr, (past h₁).1, (past h₂).1] using h x y y' (past h₁).2 (past h₂).2
        · right
          intro x x' y h₁ h₂
          simpa [tr, (past h₁).1, (past h₂).1] using h x x' y (past h₁).2 (past h₂).2
    · intro x y hg
      simpa [tr, Fin.tail] using hw (f x y) x y ⟨hg, rfl⟩

private theorem signQuery {W : X → X → Z → Prop} {k : ℕ} {G : X → X → Prop}
    (a b : X → ℕ) (K t : ℕ) (bits : K+2 ≤ 2^t)
    (range : ∀ x y, G x y → - (K : ℤ) ≤ (a x : ℤ) - b y ∧ (a x : ℤ) - b y ≤ 1)
    (pos : Game W k (fun x y => G x y ∧ b y ≤ a x))
    (neg : Game W k (fun x y => G x y ∧ a x < b y)) : Game W (k+1+t) G := by
  let m := K+2
  let test := fun (r : ℕ) (y : X) =>
    decide ((K : ℤ) ≤ ((r : ℤ) + ((K : ℤ) - b y)) % (m : ℤ))
  have correct (x y : X) (hg : G x y) :
      test (a x % m) y = true ↔ b y ≤ a x := by
    obtain ⟨h₁, h₂⟩ := range x y hg
    simp only [test, decide_eq_true_eq, Int.natCast_mod, Int.emod_add_emod]
    rw [Int.emod_eq_of_lt (by omega) (by dsimp [m]; omega)]
    omega
  apply numQuery t (fun x _ => a x % m) (Or.inl (by intros; rfl))
    (fun x _ _ => lt_of_lt_of_le (Nat.mod_lt _ (by dsimp [m]; omega)) bits)
  intro r
  apply bitQuery (fun _ y => test r y) (Or.inr (by intros; rfl))
  intro bit
  cases bit with
  | true =>
    apply weaken _ pos
    rintro x y ⟨⟨hg, hr⟩, hb⟩
    exact ⟨hg, (correct x y hg).mp (by simpa only [hr] using hb)⟩
  | false =>
    apply weaken _ neg
    rintro x y ⟨⟨hg, hr⟩, hb⟩
    refine ⟨hg, lt_of_not_ge ?_⟩
    intro h
    have ht := (correct x y hg).mpr h
    change a x % m = r at hr
    rw [hr] at ht
    exact Bool.noConfusion (hb.symm.trans ht)

private theorem coarseBounds {a b K : ℕ} (hk : 0 < K)
    (lo : -(K : ℤ) ≤ (a : ℤ) - b) (hi : (a : ℤ) - b ≤ 1) :
    let q := (K+1)/2
    (-2 : ℤ) ≤ (↑(a / q : ℕ) : ℤ) - (↑(b / q : ℕ) : ℤ) ∧
    ((a / q : ℕ) : ℤ) - (↑(b / q : ℕ) : ℤ) ≤ 1 := by
  dsimp only
  let q := (K+1)/2
  have hq : 0 < q := by dsimp [q]; omega
  have h₁ : b ≤ a+q*2 := by dsimp [q]; omega
  have h₂ : a ≤ b+q*1 := by omega
  have e₁ := Nat.div_le_div_right (c := q) h₁
  have e₂ := Nat.div_le_div_right (c := q) h₂
  rw [Nat.add_mul_div_left _ _ hq] at e₁ e₂
  change (-2 : ℤ) ≤ (↑(a / q) : ℤ) - _ ∧ (↑(a / q) : ℤ) - _ ≤ 1
  change (-2 : ℤ) ≤ (↑(a / q) : ℤ) - ↑(b / q) ∧ (↑(a / q) : ℤ) - ↑(b / q) ≤ 1
  omega

private theorem coarsePos {a b q : ℕ} (hq : 0 < q) (h : b/q ≤ a/q) :
    (1 : ℤ) - q ≤ (a : ℤ) - b := by
  have hb := Nat.mod_add_div b q
  have ha := Nat.mod_add_div a q
  have hc := Nat.mul_le_mul_left q h
  have hd := Nat.mod_lt b hq
  omega

private def diff (c : X → ℕ → ℕ) (x y : X) (m : ℕ) : ℤ := (c x m : ℤ) - c y m

private def bracket (P : X → X → Prop) (c : X → ℕ → ℕ) (L R K : ℕ) (x y : X) :=
  P x y ∧ 0 ≤ diff c x y L ∧ -(K : ℤ) ≤ diff c x y R ∧ diff c x y R < 0

private def guardAt (P : X → X → Prop) (c : X → ℕ → ℕ) (A L R K : ℕ) (x y : X) :=
  bracket P c A R K x y ∧ 1 - (↑((K+1)/2) : ℤ) ≤ diff c x y L

private theorem batch {W : X → X → Z → Prop} {P : X → X → Prop} {c : X → ℕ → ℕ}
    (upper : ∀ x y, P x y → ∀ m, diff c x y m ≤ 1)
    (earlier : ∀ x y, P x y → ∀ m R, m ≤ R → diff c x y R < 0 →
      diff c x y R ≤ diff c x y m)
    (A K : ℕ) (hk : 0 < K) (s h k L R : ℕ) (lr : L ≤ R) (width : R-L ≤ 2^(h+s))
    (cont : ∀ l r, L ≤ l → l ≤ r → r ≤ R → r-l ≤ 2^h → Game W k (guardAt P c A l r K)) :
    Game W (k+3*s) (guardAt P c A L R K) := by
  induction s generalizing L R with
  | zero => exact cont L R le_rfl lr le_rfl (by simpa using width)
  | succ s ih =>
    let m := (L+R)/2
    let q := (K+1)/2
    have lm : L ≤ m := by dsimp [m]; omega
    have mr : m ≤ R := by dsimp [m]; omega
    rw [Nat.add_succ, pow_succ] at width
    have wl : m-L ≤ 2^(h+s) := by dsimp [m]; omega
    have wr : R-m ≤ 2^(h+s) := by dsimp [m]; omega
    have hq : 0 < q := by dsimp [q]; omega
    have gl := ih L m lm wl (fun l r hl hlr hr hw => cont l r hl hlr (hr.trans mr) hw)
    have gr := ih m R mr wr (fun l r hl hlr hr hw => cont l r (lm.trans hl) hlr hr hw)
    have dm (x y : X) (hg : guardAt P c A L R K x y) :=
      hg.1.2.2.1.trans (earlier x y hg.1.1 m R mr hg.1.2.2.2)
    rw [show k+3*(s+1) = (k+3*s)+1+2 by omega]
    apply signQuery (fun x => c x m / q) (fun y => c y m / q) 2 2 (by decide)
    · intro x y hg
      exact coarseBounds hk (dm x y hg) (upper x y hg.1.1 m)
    · apply weaken _ gr
      rintro x y ⟨hg, hv⟩
      exact ⟨hg.1, coarsePos hq hv⟩
    · apply weaken _ gl
      rintro x y ⟨hg, hv⟩
      have hn : c x m < c y m := by
        by_contra! hn
        exact (Nat.not_lt_of_ge (Nat.div_le_div_right hn)) hv
      exact ⟨⟨hg.1.1, hg.1.2.1, dm x y hg, by dsimp [diff]; omega⟩, hg.2⟩

private theorem searchGame {W : X → X → Z → Prop} {P : X → X → Prop} {c : X → ℕ → ℕ}
    (upper : ∀ x y, P x y → ∀ m, diff c x y m ≤ 1)
    (earlier : ∀ x y, P x y → ∀ m R, m ≤ R → diff c x y R < 0 →
      diff c x y R ≤ diff c x y m)
    (cost : ℕ)
    (finish : ∀ l, Game W cost (fun x y => P x y ∧ 0 ≤ diff c x y l ∧ diff c x y (l+1) < 0))
    (h K L R : ℕ) (hk : 0 < K) (lr : L ≤ R) (width : R-L ≤ 2^h) :
    Game W (cost + 10*h + 16*K) (bracket P c L R K) := by
  let s := min K h
  let k := cost + 10*h + 16*K - (3*s + K+3)
  have sk : s ≤ K := min_le_left .. 
  have sh : s ≤ h := min_le_right ..
  have enough : k+1+(K+2)+3*s ≤ cost+10*h+16*K := by dsimp [k]; omega
  apply pad enough
  apply weaken (G := guardAt P c L L R K) (fun x y hg => ⟨hg, by
    have hp := hg.2.1
    have : 1 ≤ (K+1)/2 := by omega
    omega⟩)
  apply batch upper earlier L K hk s (h-s) (k+1+(K+2)) L R lr (by rwa [Nat.sub_add_cancel sh])
  intro l r Ll hlr rR hw
  apply signQuery (fun x => c x l) (fun y => c y l) K (K+2) (Nat.le_of_lt Nat.lt_two_pow_self)
  · intro x y hg
    exact ⟨hg.1.2.2.1.trans (earlier x y hg.1.1 l r hlr hg.1.2.2.2), upper x y hg.1.1 l⟩
  · by_cases small : h ≤ K
    · have hhr : r-l ≤ 1 := by simpa [s, min_eq_right small] using hw
      apply pad (d := cost) (by dsimp [k]; omega)
      apply weaken _ (finish l)
      rintro x y ⟨hg, hp⟩
      have dz : 0 ≤ diff c x y l := by dsimp [diff]; omega
      have dn := hg.1.2.2.2
      have hne : l ≠ r := by rintro rfl; omega
      exact ⟨hg.1.1, dz, (show r = l+1 by omega) ▸ dn⟩
    · have hs : s = K := min_eq_left (by omega)
      apply pad (d := cost+10*(h-s)+16*K) (by dsimp [k]; omega)
      apply weaken _ (searchGame upper earlier cost finish (h-s) K l r hk hlr hw)
      rintro x y ⟨hg, hp⟩
      exact ⟨hg.1.1, by dsimp [diff]; omega, hg.1.2.2⟩
  · by_cases half : 0 < K/2
    · apply pad (d := cost+10*h+16*(K/2)) (by dsimp [k]; omega)
      apply weaken _ (searchGame upper earlier cost finish h (K/2) L l half Ll (by omega))
      rintro x y ⟨hg, hn⟩
      have lower := hg.2
      refine ⟨hg.1.1, hg.1.2.1, ?_, ?_⟩
      · omega
      · dsimp [diff]; omega
    · apply pad (d := cost) (by dsimp [k]; omega)
      apply weaken _ (finish l)
      rintro x y ⟨hg, hn⟩
      have lower := hg.2
      dsimp [diff] at lower
      omega
termination_by 10*h + 16*K
decreasing_by all_goals omega

variable {n : ℕ}

private def before (wt : Fin n → ℕ) (p q : Fin n) : Prop :=
  wt q < wt p ∨ wt q = wt p ∧ p < q

private noncomputable def rankOf (wt : Fin n → ℕ) (p : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter (fun q => before wt q p)).card

private theorem rank_lt (wt : Fin n → ℕ) (p : Fin n) : rankOf wt p < n := by
  classical
  have hn : p ∉ Finset.univ.filter (fun q => before wt q p) := by intro hh; have hpp : before wt p p := (Finset.mem_filter.mp hh).2; simp [before] at hpp
  simpa [rankOf] using Finset.card_lt_univ_of_notMem hn

private theorem rank_order {wt : Fin n → ℕ} {p q : Fin n} (hp : before wt p q) :
    rankOf wt p < rankOf wt q := by
  classical
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset ?_).mpr
  · exact ⟨p, by simpa using hp, by intro hh; have hpp : before wt p p := (Finset.mem_filter.mp hh).2; simp [before] at hpp⟩
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    unfold before at *
    omega

private theorem rank_inj (wt : Fin n → ℕ) : Function.Injective (rankOf wt) := by
  intro p q he
  by_contra h
  have hb : before wt p q ∨ before wt q p := by
    unfold before
    have hv : p.val ≠ q.val := fun h => ‹p ≠ q› (Fin.ext h)
    omega
  rcases hb with h | h <;> have := rank_order h <;> omega

private theorem sum_balance (s t : Finset (Fin n)) (f : Fin n → ℕ) :
    s.sum f + (t \ s).sum f = t.sum f + (s \ t).sum f := by
  have hx := Finset.sum_union (f := f) (Finset.disjoint_sdiff_inter s t)
  have hy := Finset.sum_union (f := f) (Finset.disjoint_sdiff_inter t s)
  rw [Finset.sdiff_union_inter] at hx hy
  rw [Finset.inter_comm t s] at hy
  change s.sum f = (s \ t).sum f + (s ∩ t).sum f at hx
  change t.sum f = (t \ s).sum f + (s ∩ t).sum f at hy
  omega

private def arranged (ρ : Fin n → ℕ) (x y : Finset (Fin n)) :=
  ∃ i, x \ y = {i} ∧ ∀ j ∈ y \ x, ρ i < ρ j

private theorem arrange (wt : Fin n → ℕ) (x y : Finset (Fin n))
    (hs : (x \ y).card = 1) (hw : y.sum wt < x.sum wt) : arranged (rankOf wt) x y := by
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hs
  refine ⟨i, hi, fun j hj => rank_order (Or.inl ?_)⟩
  have he := sum_balance x y wt
  rw [hi, Finset.sum_singleton] at he
  have := Finset.single_le_sum (f := wt) (fun _ _ => Nat.zero_le _) hj
  change wt j ≤ (y \ x).sum wt at this
  omega

private def cut (ρ : Fin n → ℕ) (m : ℕ) (s : Finset (Fin n)) :=
  s.filter (fun i => ρ i < m)

private def cnt (ρ : Fin n → ℕ) (s : Finset (Fin n)) (m : ℕ) := (cut ρ m s).card

private theorem cut_diff (ρ : Fin n → ℕ) (m : ℕ) (s t : Finset (Fin n)) :
    cut ρ m s \ cut ρ m t = cut ρ m (s \ t) := by
  ext i
  simp only [cut, Finset.mem_sdiff, Finset.mem_filter]
  tauto

private theorem cut_mono (ρ : Fin n → ℕ) (s : Finset (Fin n)) {a b : ℕ} (hab : a ≤ b) :
    cut ρ a s ⊆ cut ρ b s := by
  intro i hi
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hab⟩

private theorem count_eq {ρ : Fin n → ℕ} {x y : Finset (Fin n)} {i : Fin n}
    (hi : x \ y = {i}) (m : ℕ) :
    diff (cnt ρ) x y m = (if ρ i < m then 1 else 0) - (cnt ρ (y \ x) m : ℤ) := by
  have hx := Finset.card_sdiff_add_card_inter (cut ρ m x) (cut ρ m y)
  have hy := Finset.card_sdiff_add_card_inter (cut ρ m y) (cut ρ m x)
  rw [Finset.inter_comm (cut ρ m y)] at hy
  rw [cut_diff, hi] at hx
  rw [cut_diff] at hy
  unfold diff cnt
  by_cases h : ρ i < m <;> simp [cut, Finset.filter_singleton, h] at hx ⊢ <;>
    dsimp [cut] at hy <;> omega

private theorem no_early {ρ : Fin n → ℕ} {s : Finset (Fin n)} {i : Fin n} {m : ℕ}
    (hi : ∀ j ∈ s, ρ i < ρ j) (hm : ¬ρ i < m) : cnt ρ s m = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro j hj
  have := hi j hj
  omega

private theorem count_upper {ρ : Fin n → ℕ} (x y : Finset (Fin n)) (hp : arranged ρ x y) (m : ℕ) :
    diff (cnt ρ) x y m ≤ 1 := by
  obtain ⟨i, hi, _⟩ := hp
  rw [count_eq hi]
  split <;> omega

private theorem count_earlier {ρ : Fin n → ℕ} (x y : Finset (Fin n)) (hp : arranged ρ x y)
    (m R : ℕ) (hm : m ≤ R) (hr : diff (cnt ρ) x y R < 0) :
    diff (cnt ρ) x y R ≤ diff (cnt ρ) x y m := by
  obtain ⟨i, hi, hj⟩ := hp
  by_cases h : ρ i < m
  · have hR := lt_of_lt_of_le h hm
    have hcnt : cnt ρ (y \ x) m ≤ cnt ρ (y \ x) R := Finset.card_le_card (cut_mono _ _ hm)
    simp [count_eq hi, h, hR]
    omega
  · rw [count_eq hi m, no_early hj h]; simp only [h, ↓reduceIte]
    omega

private theorem count_step (ρ : Fin n → ℕ) (inj : Function.Injective ρ) (s : Finset (Fin n))
    (l : ℕ) : cnt ρ s (l+1) ≤ cnt ρ s l + 1 := by
  have he := Finset.card_sdiff_add_card_eq_card (cut_mono ρ s (Nat.le_succ l))
  have hc : (cut ρ (l+1) s \ cut ρ l s).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    have here (i) (h : i ∈ cut ρ (l+1) s \ cut ρ l s) : ρ i = l := by
      simp [cut] at h
      obtain ⟨⟨his, hil⟩, hn⟩ := h
      have := hn his
      omega
    intro a ha b hb
    exact inj ((here a ha).trans (here b hb).symm)
  change (cut ρ (l+1) s \ cut ρ l s).card + (cut ρ l s).card = (cut ρ (l+1) s).card at he
  unfold cnt
  omega

private theorem crossing {ρ : Fin n → ℕ} (inj : Function.Injective ρ) (x y : Finset (Fin n))
    (l : ℕ) (hp : arranged ρ x y) (hl : 0 ≤ diff (cnt ρ) x y l)
    (hr : diff (cnt ρ) x y (l+1) < 0) :
    ∃ i j, cut ρ l x \ cut ρ l y = {i} ∧ cut ρ l y \ cut ρ l x = {j} ∧ i ∈ x ∧ i ∉ y := by
  obtain ⟨i, hi, hj⟩ := hp
  rw [count_eq hi] at hl hr
  have inR : ρ i < l+1 := by
    by_contra h
    simp only [h, ↓reduceIte, no_early hj h] at hr
    omega
  simp only [inR, ↓reduceIte] at hr
  have hs := count_step ρ inj (y \ x) l
  have inL : ρ i < l := by
    by_contra h
    rw [no_early hj h] at hs
    omega
  simp only [inL, ↓reduceIte] at hl
  obtain ⟨j, hh⟩ := Finset.card_eq_one.mp (show cnt ρ (y \ x) l = 1 by omega)
  have him : i ∈ x \ y := by simp [hi]
  refine ⟨i, j, ?_, (cut_diff ..).trans hh, Finset.mem_sdiff.mp him⟩
  rw [cut_diff, hi]
  simp [cut, inL]

private theorem decode (z₀ : Fin n) (a b c d : ℕ) : ∃ z : Fin n, ∀ i j : Fin n,
    i ≠ j → a + j.val = b + i.val → c + j.val^2 = d + i.val^2 → z = i := by
  by_cases hex : ∃ u v : Fin n, u ≠ v ∧ a + v.val = b + u.val ∧ c + v.val^2 = d + u.val^2
  · obtain ⟨u, v, huv, h₁, h₂⟩ := hex
    refine ⟨u, fun i j _ h₃ h₄ => ?_⟩
    have hn : u.val ≠ v.val := fun hh => huv (Fin.ext hh)
    have e₁ : (u.val : ℤ) - v.val = (i.val : ℤ) - j.val := by omega
    have hs : u.val^2 + j.val^2 = i.val^2 + v.val^2 := by omega
    have e₂ : (u.val : ℤ)^2 + (j.val : ℤ)^2 = (i.val : ℤ)^2 + (v.val : ℤ)^2 := by
      exact_mod_cast hs
    have em : ((u.val : ℤ)-v.val)*(u.val+v.val) = ((i.val : ℤ)-j.val)*(i.val+j.val) := by
      nlinarith only [e₂]
    rw [← e₁] at em
    have := mul_left_cancel₀ (show (u.val : ℤ)-v.val ≠ 0 by omega) em
    apply Fin.ext
    omega
  · exact ⟨z₀, fun i j he h₁ h₂ => (hex ⟨i,j,he,h₁,h₂⟩).elim⟩

private theorem moment_bound {H : ℕ} (bound : n < 2^H) (s : Finset (Fin n)) (f : Fin n → ℕ)
    (hf : ∀ i, f i ≤ n^2) : s.sum f < 2^(3*H) := by
  have hc : s.card ≤ n := by simpa using s.card_le_univ
  calc
    s.sum f ≤ s.card • n^2 := s.sum_le_card_nsmul f _ (fun i _ => hf i)
    _ ≤ n*n^2 := Nat.mul_le_mul_right _ hc
    _ = n^3 := by ring
    _ < (2^H)^3 := Nat.pow_lt_pow_left bound (by decide)
    _ = _ := by rw [← pow_mul, Nat.mul_comm H 3]

private theorem recoverGame (z₀ : Fin n) (ρ : Fin n → ℕ) (inj : Function.Injective ρ)
    (H : ℕ) (hh : n < 2^H) (l : ℕ) :
    Game (fun x y (i : Fin n) => i ∈ x ∧ i ∉ y) (12*H)
      (fun x y => arranged ρ x y ∧ 0 ≤ diff (cnt ρ) x y l ∧ diff (cnt ρ) x y (l+1) < 0) := by
  let m₁ := fun s => (cut ρ l s).sum Fin.val
  let m₂ := fun s => (cut ρ l s).sum (fun i => i.val^2)
  have b₁ (s) : m₁ s < 2^(3*H) := moment_bound hh _ _ (fun i => i.isLt.le.trans (Nat.le_self_pow (by decide) n))
  have b₂ (s) : m₂ s < 2^(3*H) := moment_bound hh _ _ (fun i => Nat.pow_le_pow_left i.isLt.le 2)
  rw [show 12*H = 0+3*H+3*H+3*H+3*H by omega]
  apply numQuery (3*H) (fun x _ => m₁ x) (Or.inl (by intros; rfl)) (fun x _ _ => b₁ x)
  intro a
  apply numQuery (3*H) (fun _ y => m₁ y) (Or.inr (by intros; rfl)) (fun _ y _ => b₁ y)
  intro b
  apply numQuery (3*H) (fun x _ => m₂ x) (Or.inl (by intros; rfl)) (fun x _ _ => b₂ x)
  intro c
  apply numQuery (3*H) (fun _ y => m₂ y) (Or.inr (by intros; rfl)) (fun _ y _ => b₂ y)
  intro d
  obtain ⟨z, hz⟩ := decode z₀ a b c d
  refine ⟨z, ?_⟩
  rintro x y ⟨⟨⟨⟨⟨hp, hl, hr⟩, ha⟩, hb⟩, hc⟩, hd⟩
  obtain ⟨i, j, hi, hj, hw⟩ := crossing inj x y l hp hl hr
  have he : i ≠ j := by
    intro hij
    have hm : i ∈ cut ρ l x \ cut ρ l y := by simp [hi]
    have hm' : i ∈ cut ρ l y \ cut ρ l x := by simp [hj, hij]
    exact (Finset.mem_sdiff.mp hm).2 (Finset.mem_sdiff.mp hm').1
  have bal (f : Fin n → ℕ) : (cut ρ l x).sum f + f j = (cut ρ l y).sum f + f i := by
    simpa only [hi, hj, Finset.sum_singleton] using sum_balance (cut ρ l x) (cut ρ l y) f
  have h₁ := bal Fin.val
  have h₂ := bal (fun p => p.val^2)
  change m₁ x = a at ha
  change m₁ y = b at hb
  change m₂ x = c at hc
  change m₂ y = d at hd
  rw [hz i j he (ha ▸ hb ▸ h₁) (hc ▸ hd ▸ h₂)]
  exact hw

private theorem build (n θ l g : ℕ) (wt : Fin n → ℕ) (hn : 1 ≤ n) (hg : 1 ≤ g) :
    ∃ (d : ℕ) (τ : Finset (Fin n) → Finset (Fin n) → Fin d → Bool) (o : (Fin d → Bool) → Fin n),
      d ≤ 38 * (g + Nat.log 2 n) ∧ Local τ ∧
      ∀ x y : Finset (Fin n), x.card = l → y.card = l+g →
        θ ≤ x.sum wt → ¬ θ ≤ y.sum wt → (x \ y).card = 1 → o (τ x y) ∈ x ∧ o (τ x y) ∉ y := by
  let ρ := rankOf wt
  let H := Nat.log 2 n + 1
  have hH : n < 2^H := Nat.lt_pow_succ_log_self (by decide) _
  have p := searchGame (count_upper (ρ := ρ)) count_earlier (12*H)
    (recoverGame ⟨0, by omega⟩ ρ (rank_inj wt) H hH) H g 0 n hg (Nat.zero_le _) (by omega)
  obtain ⟨τ, o, hl, hw⟩ := realize p
  refine ⟨_, τ, o, by dsimp [H]; omega, hl, ?_⟩
  intro x y hx hy hθ hθ' hs
  apply hw x y
  have full (s : Finset (Fin n)) : cnt ρ s n = s.card :=
    congrArg Finset.card (Finset.filter_eq_self.mpr (fun i _ => rank_lt wt i))
  refine ⟨arrange wt x y hs (by omega), ?_, ?_, ?_⟩
  · simp [diff, cnt, cut]
  all_goals simp only [diff, full, hx, hy, Nat.cast_add]; omega

end PEqualNP.Outside.L_clb_693

theorem PEqualNP.Outside.L_clb_693 : ∃ C : ℕ, ∀ (n θ l g : ℕ) (wt : Fin n → ℕ), 1 ≤ n → 1 ≤ g →
  ∃ (d : ℕ) (τ : Finset (Fin n) → Finset (Fin n) → Fin d → Bool) (o : (Fin d → Bool) → Fin n),
    d ≤ C * (g + Nat.log 2 n) ∧
    (∀ t : Fin d, ∀ w : Fin d → Bool,
      (∀ x y y' : Finset (Fin n), (∀ u < t, τ x y u = w u) → (∀ u < t, τ x y' u = w u) →
        τ x y t = τ x y' t) ∨
      (∀ x x' y : Finset (Fin n), (∀ u < t, τ x y u = w u) → (∀ u < t, τ x' y u = w u) →
        τ x y t = τ x' y t)) ∧
    ∀ x y : Finset (Fin n), x.card = l → y.card = l + g →
      θ ≤ (∑ i ∈ x, wt i) → ¬ θ ≤ (∑ i ∈ y, wt i) → (x \ y).card = 1 → o (τ x y) ∈ x ∧ o (τ x y) ∉ y := by
  exact ⟨38, PEqualNP.Outside.L_clb_693.build⟩
