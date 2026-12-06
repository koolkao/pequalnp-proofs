import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28879

private def Graph (n : Finset ℕ) (e : ℕ → Finset ℕ) :=
  ∀ x ∈ n, (e x).card = 3 ∧ x ∉ e x ∧ e x ⊆ n

private def Colored (n : Finset ℕ) (e : ℕ → Finset ℕ) (s t : ℕ) :=
  ∃ f : ℕ → Bool, f s ≠ f t ∧ ∀ x ∈ n, ∃ y ∈ e x, f y = f x

private def Ranked (n : Finset ℕ) (e : ℕ → Finset ℕ) (s t c : ℕ) (r : ℕ → ℕ) :=
  ∀ x ∈ n, ∀ y ∈ e x, x ∉ ([s,t,c] : List ℕ) → y ∉ ([s,t,c] : List ℕ) → r x < r y

private theorem twin {n e s t a b} (g : Graph n e)
    (ab : b ∈ e a) (ba : a ∈ e b) (h : (s = a ∨ s = b) ∧ t ≠ a ∧ t ≠ b) :
    Colored n e s t := by
  classical
  let f := fun x : ℕ => decide (x = a ∨ x = b)
  refine ⟨f, by rcases h.1 with h1 | h1 <;> simp [f,h1,h.2.1,h.2.2], ?_⟩
  intro x hx
  by_cases ha : x = a
  · subst x
    exact ⟨b, ab, by simp [f]⟩
  by_cases hb : x = b
  · subst x
    exact ⟨a, ba, by simp [f]⟩
  have exc : ¬ e x ⊆ {a,b} := by
    intro sub
    have le := Finset.card_le_card sub
    have hi := Finset.card_insert_le a {b}
    simp only [Finset.card_singleton] at hi
    rw [(g x hx).1] at le
    omega
  obtain ⟨y, hy, hn⟩ := Finset.not_subset.mp exc
  exact ⟨y, hy, by simpa [f, ha, hb] using hn⟩

private def Reduce (n : Finset ℕ) (e : ℕ → Finset ℕ) (s t c : ℕ) :=
  ∀ x ∈ n, ∀ y ∈ e x, (x ∉ ([s,t,c] : List ℕ) ∨ y ∉ ([s,t,c] : List ℕ)) →
    x ∈ e y ∨ ∃ w ∈ n, x ∈ e w ∧ y ∈ e w

private theorem contract {n e s t c r x y} (g : Graph n e) (rk : Ranked n e s t c r)
    (hs : s ∈ n) (ht : t ∈ n) (hc : c ∈ n) (st : s ≠ t) (sc : s ≠ c) (tc : t ≠ c)
    (hx : x ∈ n) (xy : y ∈ e x) (outside : x ∉ ([s,t,c] : List ℕ) ∨ y ∉ ([s,t,c] : List ℕ))
    (back : x ∉ e y) (dom : ¬ ∃ w ∈ n, x ∈ e w ∧ y ∈ e w)
    (ih : ∀ n' ⊂ n, ∀ e' s' t' c' r', Graph n' e' → Ranked n' e' s' t' c' r' →
      s' ∈ n' → t' ∈ n' → c' ∈ n' → s' ≠ t' → s' ≠ c' → t' ≠ c' → Colored n' e' s' t') :
    Colored n e s t := by
  classical
  let f (a : ℕ) := if a = x then y else a
  let m := n.erase x
  let d (a : ℕ) := (e a).image f
  have hy := (g x hx).2.2 xy
  have ne : y ≠ x := fun h => (g x hx).2.1 (h ▸ xy)
  have mem (a) (ha : a ∈ n) : f a ∈ m := by by_cases h : a = x <;> simp [f, m, h, ne, hy, ha]
  have sep (a b : ℕ) (ha : a ∈ [s,t,c]) (hb : b ∈ [s,t,c]) (ab : a ≠ b) : f a ≠ f b := by
    simp only [f]; split_ifs <;> grind only
  have dg : Graph m d := by
    intro a ham
    obtain ⟨ax, han⟩ := Finset.mem_erase.mp ham
    have nd := not_exists.mp dom a
    have inj : Set.InjOn f (e a) := by
      intro i hi j hj h
      change i ∈ e a at hi
      change j ∈ e a at hj
      simp only [f] at h
      split_ifs at h <;> grind only
    refine ⟨(Finset.card_image_of_injOn inj).trans (g a han).1, ?_, ?_⟩
    · rintro h
      obtain ⟨z, hz, eq⟩ := Finset.mem_image.mp h
      by_cases zx : z = x
      · have ya : y = a := by simpa [f,zx] using eq
        exact back (ya ▸ (zx ▸ hz))
      · have za : z = a := by simpa [f,zx] using eq
        exact (g a han).2.1 (za ▸ hz)
    · intro b h
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h
      exact mem z ((g a han).2.2 hz)
  have dr : Ranked m d (f s) (f t) (f c) r := by
    intro a ham b hab ao bo
    obtain ⟨ax, han⟩ := Finset.mem_erase.mp ham
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hab
    have liftM (v) (h : v ∈ [s,t,c]) : f v ∈ [f s,f t,f c] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at *
      rcases h with h | h | h <;> simp [h]
    have an : a ∉ [s,t,c] := fun h => ao (by simpa [f,ax] using liftM a h)
    have zn : z ∉ [s,t,c] := fun h => bo (liftM z h)
    have lt := rk a han z hz an zn
    by_cases zx : z = x
    · subst z
      have fy : f x = y := by simp [f]
      rw [fy] at bo ⊢
      have yn : y ∉ [s,t,c] := fun h => bo (by simpa [f,ne] using liftM y h)
      exact lt_trans lt (rk x hx y xy zn yn)
    · simpa [f,zx] using lt
  obtain ⟨k, diff, step⟩ := ih m (Finset.erase_ssubset hx) d (f s) (f t) (f c) r dg dr
    (mem s hs) (mem t ht) (mem c hc) (sep s t (by simp) (by simp) st)
    (sep s c (by simp) (by simp) sc) (sep t c (by simp) (by simp) tc)
  refine ⟨fun a => k (f a), diff, ?_⟩
  intro a ha
  by_cases ax : a = x
  · subst a
    exact ⟨y, xy, by simp [f]⟩
  obtain ⟨b, hb, eq⟩ := step a (Finset.mem_erase.mpr ⟨ax,ha⟩)
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hb
  exact ⟨z,hz,by simpa [f,ax] using eq⟩

private def liftRows (k : ℕ) (a : ℕ → Finset ℕ) (p q : Finset ℕ) (i : ℕ) :=
  if i = k then q else if i ∈ p then insert k (a i) else a i

private def ok (a : ℕ → Finset ℕ) (p q : Finset ℕ) : Bool := decide
  (p.Nonempty ∧ (∀ i ∈ p, (a i).card < 3 ∧ (i ∈ q ∨ ∃ j ∈ p, i ∈ a j)) ∧
    (∀ i ∈ q, (i ∈ p ∧ i = 2) ∨ (i ∉ p ∧ ∃ j ∈ p, i ∈ a j)) ∧
    (3 ≤ q.card + ∑ i ∈ p, (2 - (a i).card)))

private def check : ℕ → ℕ → (ℕ → Finset ℕ) → Bool
  | 0, _, _ => false
  | d+1, k, a => decide (∃ i ∈ Finset.range k, (a i).card < 3) &&
    decide (∀ p ∈ ((Finset.range k).filter (fun i => (a i).card < 3)).powerset,
      p.Nonempty → (∀ i ∈ p, i = 2 ∨ ∃ j ∈ p, i ∈ a j) →
      ∀ q ∈ (Finset.range 3).powerset,
      ok a p q = true → check d (k+1) (liftRows k a p q) = true)

private def start (a b c : Finset ℕ) (i : ℕ) := if i = 0 then a else if i = 1 then b else c

private theorem cases0 : ∀ a ∈ (Finset.range 3).powerset, 0 ∉ a →
    a = ∅ ∨ a = {1} ∨ a = {2} ∨ a = {1,2} := by decide +kernel

private theorem cases1 : ∀ a ∈ (Finset.range 3).powerset, 1 ∉ a →
    a = ∅ ∨ a = {0} ∨ a = {2} ∨ a = {0,2} := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem testA0B0 : ∀ c ∈ (Finset.range 3).powerset, 2 ∉ c →
    ¬ (2 ∈ (∅ : Finset ℕ) ∧ 0 ∈ c) → ¬ (2 ∈ (∅ : Finset ℕ) ∧ 1 ∈ c) →
    check 7 3 (start ∅ ∅ c) = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem testA0B1 : ∀ c ∈ (Finset.range 3).powerset, 2 ∉ c →
    ¬ (2 ∈ (∅ : Finset ℕ) ∧ 0 ∈ c) → ¬ (2 ∈ ({0} : Finset ℕ) ∧ 1 ∈ c) →
    check 7 3 (start ∅ {0} c) = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem testA0B4 : ∀ c ∈ (Finset.range 3).powerset, 2 ∉ c →
    ¬ (2 ∈ (∅ : Finset ℕ) ∧ 0 ∈ c) → ¬ (2 ∈ ({2} : Finset ℕ) ∧ 1 ∈ c) →
    check 7 3 (start ∅ {2} c) = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem testA0B5 : ∀ c ∈ (Finset.range 3).powerset, 2 ∉ c →
    ¬ (2 ∈ (∅ : Finset ℕ) ∧ 0 ∈ c) → ¬ (2 ∈ ({0,2} : Finset ℕ) ∧ 1 ∈ c) →
    check 7 3 (start ∅ {0,2} c) = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem testA2B0 : ∀ c ∈ (Finset.range 3).powerset, 2 ∉ c →
    ¬ (2 ∈ ({1} : Finset ℕ) ∧ 0 ∈ c) → ¬ (2 ∈ (∅ : Finset ℕ) ∧ 1 ∈ c) →
    check 7 3 (start {1} ∅ c) = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem testA2B1 : ∀ c ∈ (Finset.range 3).powerset, 2 ∉ c →
    ¬ (2 ∈ ({1} : Finset ℕ) ∧ 0 ∈ c) → ¬ (2 ∈ ({0} : Finset ℕ) ∧ 1 ∈ c) →
    check 7 3 (start {1} {0} c) = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem testA2B4 : ∀ c ∈ (Finset.range 3).powerset, 2 ∉ c →
    ¬ (2 ∈ ({1} : Finset ℕ) ∧ 0 ∈ c) → ¬ (2 ∈ ({2} : Finset ℕ) ∧ 1 ∈ c) →
    check 7 3 (start {1} {2} c) = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem testA2B5 : ∀ c ∈ (Finset.range 3).powerset, 2 ∉ c →
    ¬ (2 ∈ ({1} : Finset ℕ) ∧ 0 ∈ c) → ¬ (2 ∈ ({0,2} : Finset ℕ) ∧ 1 ∈ c) →
    check 7 3 (start {1} {0,2} c) = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem testA4B0 : ∀ c ∈ (Finset.range 3).powerset, 2 ∉ c →
    ¬ (2 ∈ ({2} : Finset ℕ) ∧ 0 ∈ c) → ¬ (2 ∈ (∅ : Finset ℕ) ∧ 1 ∈ c) →
    check 7 3 (start {2} ∅ c) = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem testA4B1 : ∀ c ∈ (Finset.range 3).powerset, 2 ∉ c →
    ¬ (2 ∈ ({2} : Finset ℕ) ∧ 0 ∈ c) → ¬ (2 ∈ ({0} : Finset ℕ) ∧ 1 ∈ c) →
    check 7 3 (start {2} {0} c) = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem testA4B4 : ∀ c ∈ (Finset.range 3).powerset, 2 ∉ c →
    ¬ (2 ∈ ({2} : Finset ℕ) ∧ 0 ∈ c) → ¬ (2 ∈ ({2} : Finset ℕ) ∧ 1 ∈ c) →
    check 7 3 (start {2} {2} c) = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem testA4B5 : ∀ c ∈ (Finset.range 3).powerset, 2 ∉ c →
    ¬ (2 ∈ ({2} : Finset ℕ) ∧ 0 ∈ c) → ¬ (2 ∈ ({0,2} : Finset ℕ) ∧ 1 ∈ c) →
    check 7 3 (start {2} {0,2} c) = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem testA6B0 : ∀ c ∈ (Finset.range 3).powerset, 2 ∉ c →
    ¬ (2 ∈ ({1,2} : Finset ℕ) ∧ 0 ∈ c) → ¬ (2 ∈ (∅ : Finset ℕ) ∧ 1 ∈ c) →
    check 7 3 (start {1,2} ∅ c) = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem testA6B1 : ∀ c ∈ (Finset.range 3).powerset, 2 ∉ c →
    ¬ (2 ∈ ({1,2} : Finset ℕ) ∧ 0 ∈ c) → ¬ (2 ∈ ({0} : Finset ℕ) ∧ 1 ∈ c) →
    check 7 3 (start {1,2} {0} c) = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem testA6B4 : ∀ c ∈ (Finset.range 3).powerset, 2 ∉ c →
    ¬ (2 ∈ ({1,2} : Finset ℕ) ∧ 0 ∈ c) → ¬ (2 ∈ ({2} : Finset ℕ) ∧ 1 ∈ c) →
    check 7 3 (start {1,2} {2} c) = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem testA6B5 : ∀ c ∈ (Finset.range 3).powerset, 2 ∉ c →
    ¬ (2 ∈ ({1,2} : Finset ℕ) ∧ 0 ∈ c) → ¬ (2 ∈ ({0,2} : Finset ℕ) ∧ 1 ∈ c) →
    check 7 3 (start {1,2} {0,2} c) = true := by decide +kernel

private theorem checked : ∀ a ∈ (Finset.range 3).powerset, ∀ b ∈ (Finset.range 3).powerset,
    ∀ c ∈ (Finset.range 3).powerset, 0 ∉ a → 1 ∉ b → 2 ∉ c →
    ¬ (2 ∈ a ∧ 0 ∈ c) → ¬ (2 ∈ b ∧ 1 ∈ c) → check 7 3 (start a b c) = true := by
  intro a ha b hb c hc na nb nc ac bc
  rcases cases0 a ha na with rfl | rfl | rfl | rfl <;>
    rcases cases1 b hb nb with rfl | rfl | rfl | rfl
  · exact testA0B0 c hc nc ac bc
  · exact testA0B1 c hc nc ac bc
  · exact testA0B4 c hc nc ac bc
  · exact testA0B5 c hc nc ac bc
  · exact testA2B0 c hc nc ac bc
  · exact testA2B1 c hc nc ac bc
  · exact testA2B4 c hc nc ac bc
  · exact testA2B5 c hc nc ac bc
  · exact testA4B0 c hc nc ac bc
  · exact testA4B1 c hc nc ac bc
  · exact testA4B4 c hc nc ac bc
  · exact testA4B5 c hc nc ac bc
  · exact testA6B0 c hc nc ac bc
  · exact testA6B1 c hc nc ac bc
  · exact testA6B4 c hc nc ac bc
  · exact testA6B5 c hc nc ac bc

private theorem impossible {n e s t c r} (g : Graph n e) (rk : Ranked n e s t c r)
    (red : Reduce n e s t c) (two : ∀ u ∈ n, ∀ v ∈ e u, u ∈ e v →
      u = s → v = t) (two' : ∀ u ∈ n, ∀ v ∈ e u, u ∈ e v → u = t → v = s)
    (d k : ℕ) (a : ℕ → Finset ℕ) (f : ℕ → ℕ) (hcheck : check d k a = true)
    (hk : 3 ≤ k) (roots : f 0 = s ∧ f 1 = t ∧ f 2 = c)
    (inj : Set.InjOn f (Finset.range k)) (inside : ∀ i < k, f i ∈ n)
    (row : ∀ i < k, a i ⊆ Finset.range k ∧ ∀ j < k, j ∈ a i ↔ f j ∈ e (f i))
    (past : ∀ i < k, 3 ≤ i → ∀ w ∈ n, f i ∈ e w → ∃ j < k, f j = w) : False := by
  classical
  induction d generalizing k a f with
  | zero => contradiction
  | succ d ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    obtain ⟨⟨i, hi, low⟩, more⟩ := hcheck
    let V := (Finset.range k).image f
    have seen (z : ℕ) : z ∈ V ↔ ∃ j < k, f j = z := by simp [V]
    have rootSeen (z : ℕ) (hz : z ∈ [s,t,c]) : z ∈ V := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with h | h | h
      · exact (seen z).2 ⟨0,by omega,roots.1.trans h.symm⟩
      · exact (seen z).2 ⟨1,by omega,roots.2.1.trans h.symm⟩
      · exact (seen z).2 ⟨2,by omega,roots.2.2.trans h.symm⟩
    have img (j) (hj : j < k) : (a j).image f = e (f j) ∩ V := by
      ext z
      simp only [Finset.mem_image, Finset.mem_inter]
      constructor
      · rintro ⟨l,hl,rfl⟩
        have lt := Finset.mem_range.mp ((row j hj).1 hl)
        exact ⟨((row j hj).2 l lt).1 hl, (seen _).2 ⟨l,lt,rfl⟩⟩
      · rintro ⟨he,hv⟩
        obtain ⟨l,lt,rfl⟩ := (seen _).1 hv
        exact ⟨l,((row j hj).2 l lt).2 he,rfl⟩
    have cards (j) (hj : j < k) : (a j).card = (e (f j) ∩ V).card := by
      rw [← img j hj, Finset.card_image_of_injOn (inj.mono (by exact (row j hj).1))]
    have rem : (n \ V).Nonempty := by
      by_contra! h
      have sub : n ⊆ V := by simpa using h
      have il := Finset.mem_range.mp hi
      have eq := Finset.inter_eq_left.mpr ((g (f i) (inside i il)).2.2.trans sub)
      rw [cards i il, eq, (g _ (inside i il)).1] at low
      omega
    obtain ⟨x,hx,minr⟩ := Finset.exists_min_image _ r rem
    obtain ⟨xn,xv⟩ := Finset.mem_sdiff.mp hx
    have xo : x ∉ [s,t,c] := fun h => xv (rootSeen x h)
    have pred (w) (wn : w ∈ n) (wx : x ∈ e w) : w ∈ V := by
      by_contra out
      have m := minr w (Finset.mem_sdiff.mpr ⟨wn,out⟩)
      have lt := rk w wn x wx (fun h => out (rootSeen w h)) xo
      omega
    let p := (Finset.range k).filter (fun j => x ∈ e (f j))
    let q := (Finset.range 3).filter (fun j => f j ∈ e x)
    have pre (w) (wn : w ∈ n) (wx : x ∈ e w) : ∃ j ∈ p, f j = w := by
      obtain ⟨j,jk,rfl⟩ := (seen _).1 (pred w wn wx)
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr jk,wx⟩,rfl⟩
    have ix (j) (jk : j < k) (edge : f j ∈ e x) : j < 3 := by
      by_contra! hn
      exact xv ((seen x).2 (past j jk hn x xn edge))
    have pi (j) (hj : j ∈ p) := Finset.mem_filter.mp hj
    have qi (j) (hj : j ∈ q) := Finset.mem_filter.mp hj
    have bound (j) (hj : j ∈ p) : (a j).card < 3 := by
      have jk := Finset.mem_range.mp (pi j hj).1
      rw [cards j jk, ← (g _ (inside j jk)).1]
      apply Finset.card_lt_card
      exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, fun h =>
        xv (Finset.mem_inter.mp (h.symm ▸ (pi j hj).2)).2⟩
    have domP (v) (h : ∃ w ∈ n, x ∈ e w ∧ v ∈ e w) :
        ∃ j ∈ p, v ∈ e (f j) := by
      obtain ⟨w,wn,wx,wv⟩ := h
      obtain ⟨j,hj,rfl⟩ := pre w wn wx
      exact ⟨j,hj,wv⟩
    have noPair (j) (pj : j ∈ p) (qj : j ∈ q) : j = 2 := by
      have lt := Finset.mem_range.mp (qi j qj).1
      have jn := inside j (by omega)
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with h | h | h
      · exact False.elim (xo (by simp [two _ jn _ (pi j pj).2 (qi j qj).2 (h ▸ roots.1)]))
      · exact False.elim (xo (by simp [two' _ jn _ (pi j pj).2 (qi j qj).2 (h ▸ roots.2.1)]))
      · exact h
    have good : ok a p q = true := by
      rw [ok, decide_eq_true_eq]
      have non : p.Nonempty := by
        obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < (e x).card by rw [(g x xn).1]; decide)
        rcases red x xn y hy (.inl xo) with h | ⟨w,wn,wx,_⟩
        · obtain ⟨j,hj,_⟩ := pre y ((g x xn).2.2 hy) h
          exact ⟨j,hj⟩
        · obtain ⟨j,hj,_⟩ := pre w wn wx
          exact ⟨j,hj⟩
      refine ⟨non, ?_, ?_, ?_⟩
      · intro j hj
        have jk := Finset.mem_range.mp (pi j hj).1
        refine ⟨bound j hj, ?_⟩
        rcases red _ (inside j jk) x (pi j hj).2 (.inr xo) with h | ⟨w,wn,wj,wx⟩
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ix j jk h),h⟩)
        · obtain ⟨l,hl,rfl⟩ := pre w wn wx
          exact Or.inr ⟨l,hl,((row l (Finset.mem_range.mp (pi l hl).1)).2 j jk).2 wj⟩
      · intro j hj
        by_cases h : j ∈ p
        · exact Or.inl ⟨h,noPair j h hj⟩
        · refine Or.inr ⟨h,?_⟩
          have jk := Finset.mem_range.mp (qi j hj).1
          rcases red x xn _ (qi j hj).2 (.inl xo) with rev | dom
          · exact False.elim (h (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),rev⟩))
          · obtain ⟨l,hl,le⟩ := domP _ dom
            exact ⟨l,hl,((row l (Finset.mem_range.mp (pi l hl).1)).2 j (by omega)).2 le⟩
      · have qiImg : q.image f = e x ∩ V := by
          ext z
          constructor
          · intro hz
            obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
            exact Finset.mem_inter.mpr ⟨(qi j hj).2,(seen _).2 ⟨j,lt_of_lt_of_le (Finset.mem_range.mp (qi j hj).1) hk,rfl⟩⟩
          · intro h
            obtain ⟨hz,hv⟩ := Finset.mem_inter.mp h
            obtain ⟨j,jk,rfl⟩ := (seen _).1 hv
            exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ix j jk hz),hz⟩,rfl⟩
        have subQ : q ⊆ Finset.range k := fun j hj =>
          Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp (qi j hj).1) hk)
        have cq : (e x ∩ V).card = q.card := qiImg ▸ Finset.card_image_of_injOn (inj.mono (by exact subQ))
        let extra (j : ℕ) := (e (f j) \ V).erase x
        have cap (j) (hj : j ∈ p) : (extra j).card = 2 - (a j).card := by
          have jk := Finset.mem_range.mp (pi j hj).1
          have xm := Finset.mem_sdiff.mpr ⟨(pi j hj).2,xv⟩
          have h := Finset.card_sdiff_add_card_inter (e (f j)) V
          rw [← cards j jk,(g _ (inside j jk)).1] at h
          dsimp [extra]
          rw [Finset.card_erase_of_mem xm]
          omega
        have sub : e x \ V ⊆ p.biUnion extra := by
          intro y hy
          obtain ⟨xy,yv⟩ := Finset.mem_sdiff.mp hy
          rcases red x xn y xy (.inl xo) with rev | dom
          · exact False.elim (yv (pred y ((g x xn).2.2 xy) rev))
          obtain ⟨j,hj,jy⟩ := domP y dom
          have ne : y ≠ x := by intro h; exact (g x xn).2.1 (h ▸ xy)
          exact Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_erase.mpr ⟨ne,Finset.mem_sdiff.mpr ⟨jy,yv⟩⟩⟩
        have le := (Finset.card_le_card sub).trans (Finset.card_biUnion_le)
        rw [Finset.sum_congr rfl cap] at le
        have h := Finset.card_sdiff_add_card_inter (e x) V
        rw [cq,(g x xn).1] at h
        omega
    have gok := good
    rw [ok, decide_eq_true_eq] at gok
    have pp : p ⊆ (Finset.range k).filter (fun i => (a i).card < 3) := fun j hj =>
      Finset.mem_filter.mpr ⟨(pi j hj).1,bound j hj⟩
    have pk (j) (hj : j ∈ p) : j = 2 ∨ ∃ l ∈ p, j ∈ a l := by
      rcases (gok.2.1 j hj).2 with h | h
      · exact Or.inl (noPair j hj h)
      · exact Or.inr h
    have hnew := more p (Finset.mem_powerset.mpr pp) gok.1 pk q
      (Finset.mem_powerset.mpr (Finset.filter_subset _ _)) good
    let F (i : ℕ) := if i = k then x else f i
    have old (i) (hi : i < k) : F i = f i := ite_eq_right (by omega)
    have fresh : F k = x := ite_eq_left rfl
    have diff (j) (hj : j < k) : f j ≠ x := fun he => xv ((seen x).2 ⟨j,hj,he⟩)
    apply ih (k+1) _ F hnew (by omega)
    · simpa only [old 0 (by omega),old 1 (by omega),old 2 (by omega)] using roots
    · intro i hi j hj h
      change i ∈ Finset.range (k+1) at hi
      change j ∈ Finset.range (k+1) at hj
      simp only [Finset.mem_range] at hi hj
      by_cases il : i < k
      · by_cases jl : j < k
        · exact inj (Finset.mem_range.mpr il) (Finset.mem_range.mpr jl) (by simpa [old _ il, old _ jl] using h)
        · have eq : j = k := by omega
          subst j
          exact False.elim (diff i il (by simpa [old _ il,fresh] using h))
      · have eq : i = k := by omega
        subst i
        by_cases jl : j < k
        · exact False.elim (diff j jl (by simpa [old _ jl,fresh] using h.symm))
        · omega
    · intro i hi
      rcases Nat.lt_or_eq_of_le (by omega : i ≤ k) with il | heq
      · rw [old i il]; exact inside i il
      · subst i; rwa [fresh]
    · intro i hi
      have subQ : q ⊆ Finset.range (k+1) := fun j hj =>
        Finset.mem_range.mpr (by have := Finset.mem_range.mp (qi j hj).1; omega)
      rcases Nat.lt_or_eq_of_le (by omega : i ≤ k) with il | heq
      · have subA : a i ⊆ Finset.range (k+1) := (row i il).1.trans (Finset.range_mono (by omega))
        constructor
        · simp only [liftRows, ite_eq_right (Nat.ne_of_lt il)]
          split
          · exact Finset.insert_subset (Finset.mem_range.mpr (by omega)) subA
          · exact subA
        · intro j hj
          rw [old i il]
          rcases Nat.lt_or_eq_of_le (by omega : j ≤ k) with jl | heq
          · by_cases b : i ∈ p <;> simpa [liftRows, Nat.ne_of_lt il, b, Nat.ne_of_lt jl, old j jl] using (row i il).2 j jl
          · subst j
            have nk : k ∉ a i := fun h => (Nat.lt_irrefl k) (Finset.mem_range.mp ((row i il).1 h))
            by_cases h : x ∈ e (f i) <;> simp [liftRows,Nat.ne_of_lt il,fresh,p,il,nk,h]
      · subst i
        simp only [liftRows, fresh]
        refine ⟨subQ,?_⟩
        intro j hj
        rcases Nat.lt_or_eq_of_le (by omega : j ≤ k) with jl | heq
        · simpa [q, old j jl] using ix j jl
        · subst j
          simp [q, Nat.not_lt.mpr hk, fresh, (g x xn).2.1]
    · intro i hi h3 w wn edge
      rcases Nat.lt_or_eq_of_le (by omega : i ≤ k) with il | heq
      · rw [old i il] at edge
        obtain ⟨j,jl,eq⟩ := past i il h3 w wn edge
        exact ⟨j,by omega,(old j jl).trans eq⟩
      · subst i
        rw [fresh] at edge
        obtain ⟨j,jl,eq⟩ := (seen w).1 (pred w wn edge)
        exact ⟨j,by omega,(old j jl).trans eq⟩

private theorem main (n : Finset ℕ) (e : ℕ → Finset ℕ) (s t c : ℕ) (r : ℕ → ℕ)
    (g : Graph n e) (rk : Ranked n e s t c r) (hs : s ∈ n) (ht : t ∈ n) (hc : c ∈ n)
    (st : s ≠ t) (sc : s ≠ c) (tc : t ≠ c) : Colored n e s t := by
  classical
  induction n using Finset.strongInductionOn generalizing e s t c r with
  | _ n ih =>
    by_cases rd : Reduce n e s t c
    swap
    · simp only [Reduce, not_forall, not_or, exists_prop] at rd
      obtain ⟨x,hx,y,xy,out,back,dom⟩ := rd
      exact contract g rk hs ht hc st sc tc hx xy out back dom ih
    by_contra bad
    have noS (u) (_un : u ∈ n) (v) (uv : v ∈ e u) (vu : u ∈ e v) (us : u = s) : v = t := by
      by_contra vt
      exact bad (twin g uv vu ⟨Or.inl us.symm,us ▸ st.symm,Ne.symm vt⟩)
    have noT (u) (_un : u ∈ n) (v) (uv : v ∈ e u) (vu : u ∈ e v) (ut : u = t) : v = s := by
      by_contra vs
      obtain ⟨f,h,step⟩ := twin g uv vu (s := t) (t := s) ⟨Or.inl ut.symm,ut ▸ st,Ne.symm vs⟩
      exact bad ⟨f,h.symm,step⟩
    let f (i : ℕ) := if i = 0 then s else if i = 1 then t else c
    let row (i : ℕ) := (Finset.range 3).filter (fun j => f j ∈ e (f i))
    have rp (i : ℕ) : row i ∈ (Finset.range 3).powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ _)
    have yes := checked (row 0) (rp 0) (row 1) (rp 1) (row 2) (rp 2)
      (by simp [row,f,(g s hs).2.1]) (by simp [row,f,(g t ht).2.1]) (by simp [row,f,(g c hc).2.1])
      (by simp [row,f]; intro h rev; exact tc (noS s hs c h rev rfl).symm)
      (by simp [row,f]; intro h rev; exact sc (noT t ht c h rev rfl).symm)
    apply impossible g rk rd noS noT 7 3 _ f yes (by decide) (by simp [f])
    · intro i hi j hj eq
      change i ∈ Finset.range 3 at hi
      change j ∈ Finset.range 3 at hj
      simp only [Finset.mem_range] at hi hj
      interval_cases i <;> interval_cases j <;> simp_all [f]
    · intro i hi
      interval_cases i <;> simp [f,hs,ht,hc]
    · intro i hi
      have eq : start (row 0) (row 1) (row 2) i = row i := by interval_cases i <;> rfl
      rw [eq]
      exact ⟨Finset.filter_subset _ _,fun j hj => by simp [row,hj]⟩
    · omega

private theorem walk (N : List (List ℕ)) (A : ℕ → Bool)
    (bound : ∀ w, w < N.length → ∀ y ∈ N.getD w [], y < N.length)
    (step : ∀ w, w < N.length → ∃ y ∈ N.getD w [], A y = A w)
    (u : ℕ) (hu : u < N.length) :
    ∃ p : ℕ → ℕ, p 0 = u ∧ (∀ i, p (i + 1) ∈ N.getD (p i) []) ∧
      ∀ i, A (p i) = A u := by
  choose f hf using step
  let next (w : Fin N.length) : Fin N.length :=
    ⟨f w w.isLt, bound w w.isLt _ (hf w w.isLt).1⟩
  let r : ℕ → Fin N.length := Nat.rec ⟨u, hu⟩ (fun _ w => next w)
  have hedge (i : ℕ) : (r (i + 1)).val ∈ N.getD (r i).val [] := by
    change f (r i).val (r i).isLt ∈ N.getD (r i).val []
    exact (hf (r i).val (r i).isLt).1
  refine ⟨fun i => (r i).val, rfl, hedge, ?_⟩
  intro i
  induction i with
  | zero => rfl
  | succ i ih =>
    change A (f (r i).val (r i).isLt) = A u
    exact ((hf (r i).val (r i).isLt).2).trans ih

end PEqualNP.Outside.L_lib_28879

theorem PEqualNP.Outside.L_lib_28879 : ∀ (N : List (List ℕ)) (s t c : ℕ) (rk : ℕ → ℕ),
  (∀ w : ℕ, w < N.length → ∀ y : ℕ, y ∈ N.getD w [] → y < N.length) →
  s < N.length → t < N.length → s ≠ t →
  (∀ w : ℕ, w < N.length → ∃ x y z : ℕ, x ∈ N.getD w [] ∧ y ∈ N.getD w [] ∧ z ∈ N.getD w [] ∧
     x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ x ≠ w ∧ y ≠ w ∧ z ≠ w) →
  (∀ w y : ℕ, y ∈ N.getD w [] → w ≠ s → w ≠ t → w ≠ c → y ≠ s → y ≠ t → y ≠ c → rk w < rk y) →
  ∃ p q : ℕ → ℕ, p 0 = s ∧ q 0 = t ∧
    (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  classical
  intro N s t c rk bound hs ht st three inc
  let n := Finset.range N.length
  choose a b d ha hb hd ab ad bd aw bw dw using three
  let e (x : ℕ) : Finset ℕ := if h : x < N.length then {a x h,b x h,d x h} else ∅
  have subset (x) (hx : x < N.length) (y) (hy : y ∈ e x) : y ∈ N.getD x [] := by
    simp only [e, dite_eq_left hx, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact ha x hx
    · exact hb x hx
    · exact hd x hx
  have g : L_lib_28879.Graph n e := by
    intro x hx
    have h := Finset.mem_range.mp hx
    refine ⟨?_,?_,fun y hy => Finset.mem_range.mpr (bound x h y (subset x h y hy))⟩
    · simp [e,h,ab x h,ad x h,bd x h]
    · simp [e,h,(aw x h).symm,(bw x h).symm,(dw x h).symm]
  obtain ⟨z,zn,zs,zt⟩ : ∃ z ∈ n, z ≠ s ∧ z ≠ t := by
    by_cases h : a s hs = t
    · exact ⟨b s hs,Finset.mem_range.mpr (bound s hs _ (hb s hs)),bw s hs, h ▸ (ab s hs).symm⟩
    · exact ⟨a s hs,Finset.mem_range.mpr (bound s hs _ (ha s hs)),aw s hs,h⟩
  let C := if c ∈ n ∧ c ≠ s ∧ c ≠ t then c else z
  have props : C ∈ n ∧ C ≠ s ∧ C ≠ t := by dsimp [C]; split <;> tauto
  have cover (w) (hw : w ∈ n) (off : w ∉ [s,t,C]) : w ≠ s ∧ w ≠ t ∧ w ≠ c := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at off
    refine ⟨off.1,off.2.1,?_⟩
    rintro rfl
    exact off.2.2 (by simp [C,hw,off.1,off.2.1])
  have ranked : L_lib_28879.Ranked n e s t C rk := by
    intro x hx y hy ox oy
    obtain ⟨xs,xt,xc⟩ := cover x hx ox
    obtain ⟨ys,yt,yc⟩ := cover y ((g x hx).2.2 hy) oy
    exact inc x y (subset x (Finset.mem_range.mp hx) y hy) xs xt xc ys yt yc
  obtain ⟨f,ne,step⟩ := L_lib_28879.main n e s t C rk g ranked (Finset.mem_range.mpr hs)
    (Finset.mem_range.mpr ht) props.1 st props.2.1.symm props.2.2.symm
  have move (w) (hw : w < N.length) : ∃ u ∈ N.getD w [], f u = f w := by
    obtain ⟨u,hu,eq⟩ := step w (Finset.mem_range.mpr hw)
    exact ⟨u,subset w hw u hu,eq⟩
  obtain ⟨p,hp,ep,cp⟩ := L_lib_28879.walk N f bound move s hs
  obtain ⟨q,hq,eq,cq⟩ := L_lib_28879.walk N f bound move t ht
  exact ⟨p,q,hp,hq,fun i => ⟨ep i,eq i⟩,fun i j h =>
    ne ((cp i).symm.trans ((congrArg f h).trans (cq j)))⟩
