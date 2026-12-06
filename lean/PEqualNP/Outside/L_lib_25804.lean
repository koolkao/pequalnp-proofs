import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25804

private abbrev Grid := ℕ → ℕ → Bool
private abbrev Mask := ℕ → ℕ → ℕ → Bool
private abbrev Data := ℕ → ℕ → ℕ

private def Sol (R C : ℕ) (D : Data) (T : Mask) : Prop :=
    ∃ m a : ℕ → ℕ → Bool,
      (∀ i j : ℕ, i + 1 < R → j + 1 < C →
         (D i j = 1 → m i j = true ∧ a i j = false) ∧
         (D i j = 2 → m i j = false ∧ a i j = true) ∧
         (D i j = 0 →
            (T i j 0 = true ∧ m i j = true ∧ a i j = false) ∨
            (T i j 1 = true ∧ m i j = false ∧ a i j = true) ∨
            (T i j 2 = true ∧ m i j = true ∧ a i j = true) ∨
            (T i j 0 = true ∧ T i j 1 = true ∧ T i j 2 = true ∧ m i j = false ∧ a i j = false))) ∧
      (∀ i j : ℕ, i + 2 < R → j + 2 < C → (m i j != m (i + 1) (j + 1)) = (a i (j + 1) != a (i + 1) j))

private def Cert (R C : ℕ) (D : Data) : Prop :=
  ∃ (CH CV : List (List ℕ)) (Kc : ℕ) (RW : List (List (List ℕ))) (OC : List ℕ) (B : List ℕ),
        let eh : ℕ → ℕ → ℕ := fun i j => (CH.getD i []).getD j 0
        let ev : ℕ → ℕ → ℕ := fun i j => (CV.getD i []).getD j 0
        let sg : ℕ → ℤ := fun c => if c % 2 = 0 then 1 else -1
        let co : ℕ → ℕ → ℕ → ℤ := fun i j k =>
          (if eh i j / 2 = k then sg (eh i j) else 0) + (if ev i (j + 1) / 2 = k then sg (ev i (j + 1)) else 0) -
          (if eh (i + 1) j / 2 = k then sg (eh (i + 1) j) else 0) - (if ev i j / 2 = k then sg (ev i j) else 0)
        let rw : ℕ → ℕ → ℕ → ℕ := fun i j x => ((RW.getD i []).getD j []).getD x 0
        let rn : ℕ → ℕ → ℕ := fun i j => (((RW.getD i []).getD j []).length - 1) / 2
        let rk : ℕ → ℕ → ℕ → ℕ := fun i j t => rw i j (2 * t + 1)
        let rc : ℕ → ℕ → ℕ → ℤ := fun i j t => (rw i j (2 * t + 2) : ℤ) - 4
        let sm : ℕ → ℕ → ℤ := fun i j => ((List.range (rn i j)).map (fun t => rc i j t)).sum
        (∀ i : ℕ, i < R → ∀ j : ℕ, j < C → (j + 1 < C → eh i j / 2 < Kc) ∧ (i + 1 < R → ev i j / 2 < Kc)) ∧
        (∀ i : ℕ, i < R → ∀ j : ℕ, j < C → i + 1 < R → j + 1 < C →
           (D i j = 1 → eh i j = ev i (j + 1) ∧ ev i (j + 1) = eh (i + 1) j ∧ eh (i + 1) j = ev i j) ∧
           (D i j = 2 → eh i j = eh (i + 1) j ∧ ev i j = ev i (j + 1) ∧ ev i j / 2 = eh i j / 2 ∧ ev i j % 2 ≠ eh i j % 2) ∧
           (D i j = 0 →
              1 ≤ rw i j 0 ∧
              (∀ t : ℕ, t < rn i j → rk i j t < Kc ∧ rk i j t ∈ OC ∧ rc i j t ≠ 0 ∧ (∀ u : ℕ, u < t → rk i j u ≠ rk i j t)) ∧
              (∀ k : ℕ, k < Kc → co i j k = (rw i j 0 : ℤ) * ((List.range (rn i j)).map (fun t => if rk i j t = k then rc i j t else 0)).sum) ∧
              (rn i j = 0 ∨ ∃ t : ℕ, t < rn i j ∧ (rc i j t = 1 ∨ rc i j t = -1)) ∧
              (sm i j).natAbs % 2 = 0 ∧
              (∀ b : ℕ, b < B.length →
                 ((List.range (rn i j)).filter (fun t => ((rc i j t).natAbs % 2 == 1) && (B.getD b 0).testBit (rk i j t))).length % 2
                   = (if (sm i j).natAbs % 4 = 2 then 1 else 0)))) ∧
        0 < B.length ∧
        (∀ x : ℕ, x < OC.length → ∀ y : ℕ, y < x → OC.getD x 0 ≠ OC.getD y 0 →
           ∃ b : ℕ, b < B.length ∧
             ((B.getD b 0).testBit (OC.getD x 0) != (B.getD b 0).testBit (OC.getD y 0)) ≠ ((B.getD 0 0).testBit (OC.getD x 0) != (B.getD 0 0).testBit (OC.getD y 0)))

private def Par (R C : ℕ) (m a : Grid) := ∀ i j : ℕ, i + 2 < R → j + 2 < C →
    (m i j != m (i + 1) (j + 1)) = (a i (j + 1) != a (i + 1) j)

private def mode (m a : Bool) : ℕ := if m then (if a then 2 else 0) else (if a then 1 else 3)

private def Family (R C : ℕ) (D : Data) (S : Type) (m a : S → Grid) :=
  (∀ s, Par R C (m s) (a s)) ∧
  ∀ i j, i + 1 < R → j + 1 < C →
    (D i j = 1 → ∀ s, mode (m s i j) (a s i j) = 0) ∧
    (D i j = 2 → ∀ s, mode (m s i j) (a s i j) = 1) ∧
    (D i j = 0 → (∃ s, mode (m s i j) (a s i j) = 3) →
      ∀ t, t < 3 → ∃ s, mode (m s i j) (a s i j) = t)

private def cut (T : Mask) (i j t : ℕ) : Mask :=
  fun x y z => if x = i ∧ y = j then decide (z = t) else T x y z

private def Look (R C : ℕ) (D : Data) := ∃ T : Mask,
  (∀ i j, i + 1 < R → j + 1 < C → D i j = 0 →
    T i j 0 = true ∨ T i j 1 = true ∨ T i j 2 = true) ∧
  Sol R C D T ∧ ∀ i j t, i + 1 < R → j + 1 < C → t < 3 → D i j = 0 →
    T i j t = true → Sol R C D (cut T i j t)

private def fits (T : Mask) (i j : ℕ) (m a : Bool) :=
  if mode m a = 3 then ∀ t, t < 3 → T i j t = true else T i j (mode m a) = true

private def good (R C : ℕ) (D : Data) (T : Mask) (p : Grid × Grid) :=
  Par R C p.1 p.2 ∧ ∀ i j, i + 1 < R → j + 1 < C →
    (D i j = 1 → mode (p.1 i j) (p.2 i j) = 0) ∧
    (D i j = 2 → mode (p.1 i j) (p.2 i j) = 1) ∧
    (D i j = 0 → fits T i j (p.1 i j) (p.2 i j))

private theorem good_iff (R C D T) : Sol R C D T ↔ ∃ p, good R C D T p := by
  have aux (i j) : (∀ t : ℕ, t < 3 → T i j t = true) ↔
      T i j 0 = true ∧ T i j 1 = true ∧ T i j 2 = true := by
    constructor
    · intro h
      exact ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide)⟩
    · rintro ⟨a,b,c⟩ t ht
      interval_cases t <;> assumption
  constructor
  · rintro ⟨m,a,h,p⟩
    refine ⟨⟨m,a⟩,p,?_⟩
    intro i j hi hj
    have hh := h i j hi hj
    cases hm : m i j <;> cases ha : a i j <;> simpa [good, fits, mode, hm, ha, aux] using hh
  · rintro ⟨⟨m,a⟩,p,h⟩
    refine ⟨m,a,?_,p⟩
    intro i j hi hj
    have hh := h i j hi hj
    cases hm : m i j <;> cases ha : a i j <;> simpa [fits, mode, hm, ha, aux] using hh

private theorem fits_mono {T U : Mask} (i j : ℕ) (m a : Bool)
    (h : ∀ t, T i j t = true → U i j t = true) : fits T i j m a → fits U i j m a := by
  unfold fits
  split <;> grind

private theorem fromLook {R C D} (h : Look R C D) :
    ∃ (S : Type) (_ : Nonempty S) (m a : S → Grid), Family R C D S m a := by
  obtain ⟨T,_,hs,hc⟩ := h
  let S := {p // good R C D T p}
  obtain ⟨p,hp⟩ := (good_iff ..).mp hs
  refine ⟨S, ⟨⟨p,hp⟩⟩, fun s => s.val.1, fun s => s.val.2,
    fun s => s.property.1, ?_⟩
  intro i j hi hj
  refine ⟨fun hd s => (s.property.2 i j hi hj).1 hd,
    fun hd s => (s.property.2 i j hi hj).2.1 hd, ?_⟩
  rintro hd ⟨s, hb⟩ t ht
  have hf := (s.property.2 i j hi hj).2.2 hd
  simp only [fits, hb, ite_true] at hf
  obtain ⟨q,hq⟩ := (good_iff ..).mp (hc i j t hi hj ht hd (hf t ht))
  have hqt := (hq.2 i j hi hj).2.2 hd
  have hmode : mode (q.1 i j) (q.2 i j) = t := by
    by_cases h3 : mode (q.1 i j) (q.2 i j) = 3
    · simp only [fits,h3,ite_true] at hqt
      have h0 := hqt 0 (by decide)
      have h1 := hqt 1 (by decide)
      simp [cut] at h0 h1
      omega
    · simpa [fits, h3, cut] using hqt
  refine ⟨⟨q,hq.1,?_⟩,hmode⟩
  intro x y hx hy
  obtain ⟨p₁,p₂,p₀⟩ := hq.2 x y hx hy
  refine ⟨p₁,p₂,fun hz => fits_mono x y _ _ ?_ (p₀ hz)⟩
  intro z hh
  by_cases he : x = i ∧ y = j
  · obtain ⟨rfl,rfl⟩ := he
    have : z = t := by simpa [cut] using hh
    exact this ▸ hf t ht
  · simpa [cut,he] using hh

private theorem toLook {R C D S m a} (s₀ : S) (h : Family R C D S m a) : Look R C D := by
  classical
  let T : Mask := fun i j t => decide (∃ s, mode (m s i j) (a s i j) = t)
  have F (s : S) (i j : ℕ) (hi : i + 1 < R) (hj : j + 1 < C) (hd : D i j = 0) :
      fits T i j (m s i j) (a s i j) := by
    unfold fits
    split
    next he => exact fun t ht => decide_eq_true ((h.2 i j hi hj).2.2 hd ⟨s,he⟩ t ht)
    next => exact decide_eq_true ⟨s,rfl⟩
  refine ⟨T, ?_, (good_iff ..).mpr ⟨⟨m s₀,a s₀⟩,h.1 s₀,?_⟩, ?_⟩
  · intro i j hi hj hd
    have hf := F s₀ i j hi hj hd
    cases hm : m s₀ i j <;> cases ha : a s₀ i j <;> simp [fits,mode,hm,ha] at hf
    · exact Or.inl (hf 0 (by decide))
    · exact Or.inr (Or.inl hf)
    · exact Or.inl hf
    · exact Or.inr (Or.inr hf)
  · intro i j hi hj
    exact ⟨fun hd => (h.2 i j hi hj).1 hd s₀, fun hd => (h.2 i j hi hj).2.1 hd s₀,
      F s₀ i j hi hj⟩
  · intro i j t _ _ ht _ hh
    obtain ⟨s,hs⟩ := of_decide_eq_true hh
    apply (good_iff ..).mpr
    refine ⟨⟨m s,a s⟩, h.1 s, ?_⟩
    intro x y hx hy
    refine ⟨fun hd => (h.2 x y hx hy).1 hd s,fun hd => (h.2 x y hx hy).2.1 hd s, ?_⟩
    intro hd
    by_cases he : x = i ∧ y = j
    · obtain ⟨rfl,rfl⟩ := he
      simp [fits,hs,show t ≠ 3 by omega,cut]
    · simpa only [fits,cut,he,and_self,ite_false] using F s x y hx hy hd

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
    (m != p) = (b != q) →
    (((h ^^ !m) ^^ a) ^^ q) = (((k ^^ !n) ^^ b) ^^ !p) := by decide

private theorem aligned (R C : ℕ) (m a : ℕ → ℕ → Bool)
    (par : Par R C m a)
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

open scoped Classical

private def tab {α : Type} (n : ℕ) (f : ℕ → α) := (List.range n).map f

private theorem tab_get {α : Type} {n i : ℕ} (hi : i < n) (f : ℕ → α) (d : α) :
    (tab n f).getD i d = f i := by simp [tab, List.getD_eq_getElem?_getD, hi]

private def table {α : Type} (R C : ℕ) (f : ℕ → ℕ → α) := tab R (fun i => tab C (f i))

private theorem table_get {α : Type} {R C i j : ℕ} (hi : i < R) (hj : j < C)
    (f : ℕ → ℕ → α) (d : α) : ((table R C f).getD i []).getD j d = f i j := by
  simp only [table, tab_get hi, tab_get hj]

private def norm {S : Type} (o : S) (f : S → Bool) := fun s => f s ^^ f o

private noncomputable def code {S : Type} (lib : List (S → Bool)) (o : S) (f : S → Bool) : ℕ := by
  classical
  exact 2 * lib.idxOf (norm o f) + (f o).toNat

private theorem div_code {S : Type} (lib : List (S → Bool)) (o : S) (f : S → Bool) :
    code lib o f / 2 = lib.idxOf (norm o f) := by
  classical
  cases hh : f o <;> simp [code,hh]; omega

private theorem mod_code {S : Type} (lib : List (S → Bool)) (o : S) (f : S → Bool) :
    code lib o f % 2 = (f o).toNat := by
  classical
  cases hh : f o <;> simp [code,hh]

private def negBit (c : ℕ) := decide (c % 2 ≠ 0)
private theorem neg_code {S : Type} (l : List (S → Bool)) (o : S) (f : S → Bool) :
    negBit (code l o f) = f o := by rw [negBit,mod_code]; cases f o <;> decide

private def sg (c : ℕ) : ℤ := if c % 2 = 0 then 1 else -1
private def atom (c k : ℕ) : ℤ := if c / 2 = k then sg c else 0

private theorem opp_code {S : Type} (lib : List (S → Bool)) (o : S) (f g : S → Bool)
    (hh : ∀ s, f s = !g s) :
    code lib o f / 2 = code lib o g / 2 ∧ code lib o f % 2 ≠ code lib o g % 2 ∧
      ∀ k, atom (code lib o f) k = -atom (code lib o g) k := by
  have hn : norm o f = norm o g := by funext s; simp [norm,hh]
  classical
  simp only [div_code,mod_code,hn,true_and]
  constructor
  · rw [hh]; cases g o <;> decide
  · intro k
    simp only [atom,div_code,hn,sg,mod_code,hh]
    split <;> cases g o <;> decide

private def bits (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => if p n then (bits p n ||| 2^n) else bits p n

private theorem bits_at (p : ℕ → Bool) (n i : ℕ) :
    (bits p n).testBit i = (decide (i < n) && p i) := by
  induction n with
  | zero => simp [bits]
  | succ n ih =>
    by_cases he : i = n
    · subst i
      cases hh : p n <;> simp [bits,hh,ih]
    · have hi : i < n+1 ↔ i < n := by omega
      cases hh : p n <;> simp [bits,hh,ih,Ne.symm he,hi]

private theorem bits_lt (p : ℕ → Bool) (n : ℕ) : bits p n < 2^n := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  simp [bits_at, Nat.not_lt.mpr hi]

private def bookMask {S : Type} (lib : List (S → Bool)) (s : S) :=
  bits (fun k => lib.getD k (fun _ => false) s) lib.length

private theorem bookBit {S : Type} (lib : List (S → Bool)) (s : S) (f : S → Bool) (hf : f ∈ lib) :
    (bookMask lib s).testBit (lib.idxOf f) = f s := by
  classical
  simp [bookMask,bits_at,List.idxOf_lt_length_iff.mpr hf,List.getD_eq_getElem?_getD]

private def Sep (O B : List ℕ) := ∀ x, x < O.length → ∀ y, y < x → O.getD x 0 ≠ O.getD y 0 →
    ∃ b, b < B.length ∧ ((B.getD b 0).testBit (O.getD x 0) != (B.getD b 0).testBit (O.getD y 0)) ≠
    ((B.getD 0 0).testBit (O.getD x 0) != (B.getD 0 0).testBit (O.getD y 0))

private theorem book {S : Type} (o : S) (lib : List (S → Bool)) (hn : ∀ f ∈ lib, f o = false) :
    ∃ O B : List ℕ, 0 < B.length ∧ Sep O B ∧ (∀ f ∈ lib, lib.idxOf f ∈ O) ∧
      ∀ b, b < B.length → ∃ s, B.getD b 0 = bookMask lib s := by
  classical
  let O := lib.map lib.idxOf
  let rest := (List.range (2^lib.length)).filter (fun v => decide (∃ s, v = bookMask lib s))
  let B := bookMask lib o :: rest
  refine ⟨O,B,by simp [B],?_,fun f hf => List.mem_map.mpr ⟨f,hf,rfl⟩,?_⟩
  · intro x hx y hy hxy
    have hx' : x < lib.length := by simpa [O] using hx
    have hy' : y < lib.length := by omega
    let f := lib[x]
    let g := lib[y]
    have hf : f ∈ lib := List.getElem_mem hx'
    have hg : g ∈ lib := List.getElem_mem hy'
    have ex : O.getD x 0 = lib.idxOf f := by simp [O,f,List.getD_eq_getElem?_getD,hx']
    have ey : O.getD y 0 = lib.idxOf g := by simp [O,g,List.getD_eq_getElem?_getD,hy']
    rw [ex,ey] at hxy ⊢
    have hnfg : ∃ s, f s ≠ g s := by
      by_contra! hh
      exact hxy (congrArg lib.idxOf (funext hh))
    obtain ⟨s,hs⟩ := hnfg
    have hm : bookMask lib s ∈ B := by
      apply List.mem_cons_of_mem
      simp only [rest,List.mem_filter,List.mem_range,decide_eq_true_eq]
      exact ⟨bits_lt ..,s,rfl⟩
    obtain ⟨b,hb,he⟩ := List.mem_iff_getElem.mp hm
    refine ⟨b,hb,?_⟩
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hb,Option.getD_some,he]
    change (_ != _) ≠ ((bookMask lib o).testBit _ != (bookMask lib o).testBit _)
    rw [bookBit _ _ _ hf,bookBit _ _ _ hg,bookBit _ _ _ hf,bookBit _ _ _ hg,hn f hf,hn g hg]
    simpa using hs
  · intro b hb
    have hm : B.getD b 0 ∈ B := by simp [List.getD_eq_getElem?_getD,hb]
    rcases List.mem_cons.mp hm with he | he
    · exact ⟨o,he⟩
    · exact of_decide_eq_true (List.mem_filter.mp he).2

private def face {α : Type} (x y z w : α) : Fin 4 → α := ![x,y,z,w]

private def co (e : Fin 4 → ℕ) (k : ℕ) := atom (e 0) k + atom (e 1) k - atom (e 2) k - atom (e 3) k
private def nrow (r : List ℕ) := (r.length - 1) / 2
private def key (r : List ℕ) (t : ℕ) := r.getD (2*t+1) 0
private def cf (r : List ℕ) (t : ℕ) := (r.getD (2*t+2) 0 : ℤ) - 4
private def total (r : List ℕ) := ((List.range (nrow r)).map (cf r)).sum
private def tally (r : List ℕ) (b : ℕ) :=
  ((List.range (nrow r)).filter (fun t => ((cf r t).natAbs % 2 == 1) && b.testBit (key r t))).length

private def Row (e : Fin 4 → ℕ) (K : ℕ) (O B r : List ℕ) : Prop :=
  1 ≤ r.getD 0 0 ∧
  (∀ t, t < nrow r → key r t < K ∧ key r t ∈ O ∧ cf r t ≠ 0 ∧
    ∀ u, u < t → key r u ≠ key r t) ∧
  (∀ k, k < K → co e k = (r.getD 0 0 : ℤ) *
    ((List.range (nrow r)).map (fun t => if key r t = k then cf r t else 0)).sum) ∧
  (nrow r = 0 ∨ ∃ t, t < nrow r ∧ (cf r t = 1 ∨ cf r t = -1)) ∧
  (total r).natAbs % 2 = 0 ∧
  ∀ b, b < B.length → tally r (B.getD b 0) % 2 = if (total r).natAbs % 4 = 2 then 1 else 0

private theorem rowZero (e K O B) (hz : ∀ k, co e k = 0) : Row e K O B [1] := by
  simp [Row,nrow,total,tally,hz,List.getD]

private def orient (e : Fin 4 → ℕ) (v : Fin 4) := negBit (e v) ^^ decide (2 ≤ v.val)
private def enc (b : Bool) : ℕ := if b then 3 else 5
private def sign (b : Bool) : ℤ := if b then -1 else 1
private theorem sg_bit (c) : sg c = sign (negBit c) := by unfold sg sign negBit; split_ifs <;> simp_all
private def four (e : Fin 4 → ℕ) : List ℕ :=
  [1,e 0 / 2,enc (orient e 0),e 1 / 2,enc (orient e 1),e 2 / 2,enc (orient e 2),
   e 3 / 2,enc (orient e 3)]

private theorem nk (e) : nrow (four e) = 4 := by simp [nrow,four]
private theorem kk (e) (v : Fin 4) : key (four e) v.val = e v / 2 := by fin_cases v <;> rfl
private theorem cc (e) (v : Fin 4) : cf (four e) v.val = sign (orient e v) := by
  fin_cases v <;> simp [cf,four,List.getD,enc,sign] <;> split <;> decide

private theorem cc0 (e) : cf (four e) 0 = sign (orient e 0) := cc e 0
private theorem cc1 (e) : cf (four e) 1 = sign (orient e 1) := cc e 1
private theorem cc2 (e) : cf (four e) 2 = sign (orient e 2) := cc e 2
private theorem cc3 (e) : cf (four e) 3 = sign (orient e 3) := cc e 3
private theorem kk0 (e) : key (four e) 0 = e 0 / 2 := kk e 0
private theorem kk1 (e) : key (four e) 1 = e 1 / 2 := kk e 1
private theorem kk2 (e) : key (four e) 2 = e 2 / 2 := kk e 2
private theorem kk3 (e) : key (four e) 3 = e 3 / 2 := kk e 3

private theorem sign_ne (b) : sign b ≠ 0 := by cases b <;> decide
private theorem sign_abs (b) : (sign b).natAbs = 1 := by cases b <;> decide
private theorem sign_not (b) : sign (!b) = -sign b := by cases b <;> decide

private theorem four_co (e) (k : ℕ) :
    co e k = ((List.range (nrow (four e))).map
      (fun t => if key (four e) t = k then cf (four e) t else 0)).sum := by
  rw [nk,show List.range 4 = [0,1,2,3] by decide]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  rw [kk0 e,kk1 e,kk2 e,kk3 e,cc0 e,cc1 e,cc2 e,cc3 e]
  simp [co, atom, orient, sg_bit, sign_not]
  split_ifs <;> ring

private theorem local_even : ∀ (a b c d : Bool),
    (sign a + (sign b + (sign c + sign d))).natAbs % 2 = 0 := by decide

private theorem local_mod : ∀ (a b c d x y z w : Bool),
    ((a ^^ x) ^^ (b ^^ y)) = ((c ^^ z) ^^ (d ^^ w)) →
    ([x,y,z,w].filter id).length % 2 =
      (if (sign a + (sign b + (sign c + sign d))).natAbs % 4 = 2 then 1 else 0) := by decide

private theorem lenCons {α} (p : α → Bool) (a : α) (l : List α) :
    ((a::l).filter p).length = (if p a then 1 else 0) + (l.filter p).length := by
  cases h : p a <;> simp [h,Nat.add_comm]

private theorem rowFour (e K O B)
    (hr : ∀ v, e v / 2 < K ∧ e v / 2 ∈ O)
    (hd : Function.Injective (fun v => e v / 2))
    (hp : ∀ b, b < B.length →
      let f := fun v => orient e v ^^ (B.getD b 0).testBit (e v / 2)
      (f 0 ^^ f 1) = (f 2 ^^ f 3)) : Row e K O B (four e) := by
  refine ⟨by exact Nat.le_refl 1, ?_, ?_, Or.inr ⟨0, by rw [nk]; decide, ?_⟩, ?_, ?_⟩
  · intro t ht
    let v : Fin 4 := ⟨t, nk e ▸ ht⟩
    rw [show t = v.val from rfl,kk,cc]
    refine ⟨(hr v).1,(hr v).2,sign_ne _,?_⟩
    intro u hu he
    let w : Fin 4 := ⟨u, by omega⟩
    rw [show u = w.val from rfl,kk] at he
    have : u = t := congrArg Fin.val (hd he)
    exact (Nat.ne_of_lt hu) this
  · intro k _
    change co e k = (1 : ℤ) * _
    rw [one_mul,four_co]
  · rw [cc0 e]
    cases orient e 0 <;> decide
  · unfold total
    rw [nk,show List.range 4 = [0,1,2,3] by decide]
    simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
      cc0 e,cc1 e,cc2 e,cc3 e] using
        (show (sign (orient e 0) + (sign (orient e 1) + (sign (orient e 2) + sign (orient e 3)))).natAbs % 2 = 0 from local_even ..)
  · intro b hb
    unfold total tally
    rw [nk,show List.range 4 = [0,1,2,3] by decide]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero, lenCons,
      cc0 e,cc1 e,cc2 e,cc3 e,kk0 e,kk1 e,kk2 e,kk3 e,sign_abs, Nat.reduceMod, BEq.rfl, Bool.true_and,List.filter_nil,List.length_nil]
    simpa only [lenCons,id_eq,List.filter_nil,List.length_nil,add_zero] using local_mod _ _ _ _ _ _ _ _ (hp b hb)

private def wire (h m a : Bool) := face h (h ^^ a) ((h ^^ !m) ^^ a) (h ^^ !m)
private theorem wirePar : ∀ h m a, (wire h m a 0 ^^ wire h m a 1) =
    (wire h m a 2 ^^ wire h m a 3) := by decide

private theorem distinguish : ∀ (v w : Fin 4) (h j k c : Bool),
    (wire h true false v ^^ wire h true false w) = c →
    (wire j false true v ^^ wire j false true w) = c →
    (wire k true true v ^^ wire k true true w) = c → v = w := by decide

private theorem diff_const {S : Type} (l : List (S → Bool)) (o : S) (f g : S → Bool)
    (hf : norm o f ∈ l) (hg : norm o g ∈ l) (he : code l o f / 2 = code l o g / 2) (s : S) :
    (f s ^^ g s) = (f o ^^ g o) := by
  classical
  rw [div_code,div_code] at he
  have eqn : norm o f = norm o g := by
    have hh := congrArg (fun k => l[k]?) he
    simpa [List.getElem?_idxOf,hf,hg] using hh
  have hh := congrFun eqn s
  unfold norm at hh
  revert hh
  generalize f s = x, g s = y, f o = z, g o = w
  decide +revert

private theorem missing00 : ∀ h m a : Bool, mode m a ≠ 0 → mode m a ≠ 3 →
    wire h m a 0 = !wire h m a 1 := by decide

private theorem missing01 : ∀ h m a : Bool, mode m a ≠ 0 → mode m a ≠ 3 →
    wire h m a 2 = !wire h m a 3 := by decide

private theorem missing10 : ∀ h m a : Bool, mode m a ≠ 1 → mode m a ≠ 3 →
    wire h m a 0 = wire h m a 3 := by decide

private theorem missing11 : ∀ h m a : Bool, mode m a ≠ 1 → mode m a ≠ 3 →
    wire h m a 1 = wire h m a 2 := by decide

private theorem missing20 : ∀ h m a : Bool, mode m a ≠ 2 → mode m a ≠ 3 →
    wire h m a 0 = wire h m a 2 := by decide

private theorem missing21 : ∀ h m a : Bool, mode m a ≠ 2 → mode m a ≠ 3 →
    wire h m a 1 = wire h m a 3 := by decide

private theorem mkCell {S : Type} (o : S) (lib : List (S → Bool)) (O B : List ℕ)
    (memO : ∀ f ∈ lib, lib.idxOf f ∈ O)
    (masks : ∀ b, b < B.length → ∃ s, B.getD b 0 = bookMask lib s)
    (h m a : S → Bool) (f : Fin 4 → S → Bool) (hw : ∀ v s, f v s = wire (h s) (m s) (a s) v)
    (mem : ∀ v, norm o (f v) ∈ lib)
    (flex : (∃ s, mode (m s) (a s) = 3) → ∀ t, t < 3 → ∃ s, mode (m s) (a s) = t) :
    ∃ r, Row (fun v => code lib o (f v)) lib.length O B r := by
  classical
  let e := fun v => code lib o (f v)
  by_cases allm : ∀ t, t < 3 → ∃ s, mode (m s) (a s) = t
  · refine ⟨four e,rowFour e _ _ _ (fun v => ?_) ?_ ?_⟩
    · dsimp [e]
      rw [div_code]
      exact ⟨List.idxOf_lt_length_iff.mpr (mem v),memO _ (mem v)⟩
    · intro v w he
      have same := diff_const lib o _ _ (mem v) (mem w) he
      obtain ⟨x,hx⟩ := allm 0 (by decide)
      obtain ⟨y,hy⟩ := allm 1 (by decide)
      obtain ⟨z,hz⟩ := allm 2 (by decide)
      have modes : ∀ (p q : Bool), (mode p q = 0 → p = true ∧ q = false) ∧
          (mode p q = 1 → p = false ∧ q = true) ∧ (mode p q = 2 → p = true ∧ q = true) := by decide
      obtain ⟨mx,ax⟩ := (modes ..).1 hx
      obtain ⟨my,ay⟩ := (modes ..).2.1 hy
      obtain ⟨mz,az⟩ := (modes ..).2.2 hz
      apply distinguish v w (h x) (h y) (h z) (f v o ^^ f w o)
      · simpa only [hw v x,hw w x,mx,ax] using same x
      · simpa only [hw v y,hw w y,my,ay] using same y
      · simpa only [hw v z,hw w z,mz,az] using same z
    · intro b hb
      obtain ⟨s,hs⟩ := masks b hb
      have val (v : Fin 4) : (orient e v ^^ (B.getD b 0).testBit (e v / 2)) =
          (f v s ^^ decide (2 ≤ v.val)) := by
        rw [orient,hs,show e v = code lib o (f v) from rfl,div_code,bookBit _ _ _ (mem v),neg_code]
        unfold norm
        generalize f v o = p, f v s = q, decide (2 ≤ v.val) = u
        decide +revert
      dsimp only
      simp only [val,hw]
      simpa using wirePar (h s) (m s) (a s)
  · push Not at allm
    obtain ⟨t,ht,hm⟩ := allm
    have no3 (s : S) : mode (m s) (a s) ≠ 3 := fun he => by
      obtain ⟨u,hu⟩ := flex ⟨s,he⟩ t ht
      exact hm u hu
    refine ⟨[1],rowZero _ _ _ _ ?_⟩
    intro k
    interval_cases t
    · have e0 (s : S) : f 0 s = !f 1 s := by
        rw [hw,hw]
        exact missing00 _ _ _ (hm s) (no3 s)
      have v0 := (opp_code lib o _ _ e0).2.2 k
      have e1 (s : S) : f 2 s = !f 3 s := by
        rw [hw,hw]
        exact missing01 _ _ _ (hm s) (no3 s)
      have v1 := (opp_code lib o _ _ e1).2.2 k
      dsimp only [co] at v0 v1 ⊢
      rw [v0,v1]
      ring
    · have e0 (s : S) : f 0 s = f 3 s := by
        rw [hw,hw]
        exact missing10 _ _ _ (hm s) (no3 s)
      have v0 := congrArg (fun g => atom (code lib o g) k) (funext e0)
      have e1 (s : S) : f 1 s = f 2 s := by
        rw [hw,hw]
        exact missing11 _ _ _ (hm s) (no3 s)
      have v1 := congrArg (fun g => atom (code lib o g) k) (funext e1)
      dsimp only [co] at v0 v1 ⊢
      rw [v0,v1]
      ring
    · have e0 (s : S) : f 0 s = f 2 s := by
        rw [hw,hw]
        exact missing20 _ _ _ (hm s) (no3 s)
      have v0 := congrArg (fun g => atom (code lib o g) k) (funext e0)
      have e1 (s : S) : f 1 s = f 3 s := by
        rw [hw,hw]
        exact missing21 _ _ _ (hm s) (no3 s)
      have v1 := congrArg (fun g => atom (code lib o g) k) (funext e1)
      dsimp only [co] at v0 v1 ⊢
      rw [v0,v1]
      ring

private def Quad (d : ℕ) (e : Fin 4 → ℕ) (K : ℕ) (O B r : List ℕ) :=
  (d = 1 → e 0 = e 1 ∧ e 1 = e 2 ∧ e 2 = e 3) ∧
  (d = 2 → e 0 = e 2 ∧ e 3 = e 1 ∧ e 3 / 2 = e 0 / 2 ∧ e 3 % 2 ≠ e 0 % 2) ∧
  (d = 0 → Row e K O B r)

private def Valid (R C : ℕ) (D h v : Data) (K : ℕ) (r : ℕ → ℕ → List ℕ) (O B : List ℕ) :=
  (∀ i, i < R → ∀ j, j < C → (j+1 < C → h i j / 2 < K) ∧ (i+1 < R → v i j / 2 < K)) ∧
  (∀ i, i < R → ∀ j, j < C → i+1 < R → j+1 < C →
    Quad (D i j) (face (h i j) (v i (j+1)) (h (i+1) j) (v i j)) K O B (r i j)) ∧
  0 < B.length ∧ Sep O B

private def readTab {α} (g : List (List α)) (d : α) (i j : ℕ) := (g.getD i []).getD j d

private theorem abstractCert {R C D} : Cert R C D ↔ ∃ h v K r O B, Valid R C D h v K r O B := by
  constructor
  · rintro ⟨H,V,K,A,O,B,h⟩
    exact ⟨readTab H 0,readTab V 0,K,readTab A [],O,B,h⟩
  · rintro ⟨h,v,K,r,O,B,he,hr,hn,hs⟩
    refine ⟨table R C h,table R C v,K,table R C r,O,B,?_,?_,hn,hs⟩
    · intro i hi j hj
      simpa only [table_get hi hj] using he i hi j hj
    · intro i hi j hj hi' hj'
      change Quad (D i j) (face (readTab (table R C h) 0 i j) (readTab (table R C v) 0 i (j+1))
        (readTab (table R C h) 0 (i+1) j) (readTab (table R C v) 0 i j)) K O B
        (readTab (table R C r) [] i j)
      unfold readTab
      simpa only [table_get hi hj, table_get hi hj',table_get hi' hj] using hr i hi j hj hi' hj'

private theorem makeCert {R C D} (look : Look R C D) : Cert R C D := by
  classical
  obtain ⟨S,⟨o⟩,m,a,hfam⟩ := fromLook look
  let H := fun i j (s : S) => horiz (m s) (a s) i j
  let V := fun i j (s : S) => vert (m s) (a s) i j
  let lib := (List.range R).flatMap fun i => (List.range C).flatMap fun j =>
    [norm o (H i j),norm o (V i j)]
  have mem {i j : ℕ} (hi : i < R) (hj : j < C) :
      norm o (H i j) ∈ lib ∧ norm o (V i j) ∈ lib := by
    constructor <;> apply List.mem_flatMap.mpr <;> refine ⟨i,List.mem_range.mpr hi,?_⟩ <;>
      apply List.mem_flatMap.mpr <;> exact ⟨j,List.mem_range.mpr hj,by simp⟩
  obtain ⟨O,B,hB,sep,memO,masks⟩ := book o lib (by
    intro f hf
    obtain ⟨i,_,hfi⟩ := List.mem_flatMap.mp hf
    obtain ⟨j,_,hf⟩ := List.mem_flatMap.mp hfi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl <;> simp [norm])
  let E := code lib o
  let f := fun i j => face (H i j) (V i (j+1)) (H (i+1) j) (V i j)
  have hw (i j) (hi : i+1 < R) (hj : j+1 < C) (v : Fin 4) (s : S) :
      f i j v s = wire (H i j s) (m s i j) (a s i j) v := by
    fin_cases v
    · rfl
    · rfl
    · rfl
    · exact aligned R C _ _ (hfam.1 s) i j hi hj
  have allRows (i j : ℕ) : ∃ r : List ℕ, i+1 < R → j+1 < C →
      Quad (D i j) (fun v => E (f i j v)) lib.length O B r := by
    by_cases active : i+1 < R ∧ j+1 < C
    · obtain ⟨hi,hj⟩ := active
      have mi := hfam.2 i j hi hj
      have mf : ∀ v, norm o (f i j v) ∈ lib := by
        intro v
        fin_cases v
        · exact (mem (by omega) (by omega)).1
        · exact (mem (by omega) hj).2
        · exact (mem hi (by omega)).1
        · exact (mem (by omega) (by omega)).2
      have rz : ∃ r, D i j = 0 → Row (fun v => E (f i j v)) lib.length O B r := by
        by_cases hd : D i j = 0
        · obtain ⟨r,hr⟩ := mkCell o lib O B memO masks _ _ _ _ (hw i j hi hj) mf (mi.2.2 hd)
          exact ⟨r,fun _ => hr⟩
        · exact ⟨[],fun h => (hd h).elim⟩
      obtain ⟨r,hr⟩ := rz
      refine ⟨r,fun _ _ => ⟨?_,?_,hr⟩⟩
      · intro hd
        have he (v : Fin 4) : f i j v = H i j := by
          funext s
          rw [hw i j hi hj]
          have hh := mi.1 hd s
          cases hM : m s i j <;> cases hA : a s i j <;> simp_all [mode]
          fin_cases v <;> simp [wire,face]
        simp only [he,and_self]
      · intro hd
        have he (v : Fin 4) (s : S) : f i j v s =
            face (H i j s) (!(H i j s)) (H i j s) (!(H i j s)) v := by
          rw [hw i j hi hj]
          have hh := mi.2.1 hd s
          cases hM : m s i j <;> cases hA : a s i j <;> simp_all [mode,wire,face]
        have A : f i j 0 = f i j 2 := funext fun s => (he 0 s).trans (he 2 s).symm
        have U : f i j 3 = f i j 1 := funext fun s => (he 3 s).trans (he 1 s).symm
        have opp := opp_code lib o (f i j 3) (f i j 0) (fun s => by rw [he,he]; rfl)
        exact ⟨congrArg E A,congrArg E U,opp.1,opp.2.1⟩
    · exact ⟨[],fun hi hj => (active ⟨hi,hj⟩).elim⟩
  choose r hr using allRows
  apply abstractCert.mpr
  refine ⟨fun i j => E (H i j),fun i j => E (V i j),lib.length,r,O,B,?_,?_,hB,sep⟩
  · intro i hi j hj
    simp only [E,div_code]
    exact ⟨fun _ => List.idxOf_lt_length_iff.mpr (mem hi hj).1,
      fun _ => List.idxOf_lt_length_iff.mpr (mem hi hj).2⟩
  · intro i _ j _ hi hj
    have he : face (E (H i j)) (E (V i (j+1))) (E (H (i+1) j)) (E (V i j)) =
        fun v => E (f i j v) := by funext v; fin_cases v <;> rfl
    rw [he]
    exact hr i j hi hj

private def dotList (r : List ℕ) (p : ℕ → Bool) (l : List ℕ) : ℤ :=
  (l.map fun t => cf r t * sign (p (key r t))).sum
private def dot (r : List ℕ) (p : ℕ → Bool) := dotList r p (List.range (nrow r))

private theorem absMod (z : ℤ) :
    ((z.natAbs : ℤ) = z ∨ (z.natAbs : ℤ) = -z) := by
  cases z <;> simp

private theorem coeffMod (z : ℤ) (b : Bool) :
    (z * sign b - z + 2 * (if (z.natAbs % 2 == 1 && b) then 1 else 0)) % 4 = 0 := by
  have := absMod z
  cases b <;> simp [sign]
  split_ifs <;> omega

private theorem sumMod (r : List ℕ) (p : ℕ → Bool) (l : List ℕ) :
    (dotList r p l - (l.map (cf r)).sum +
      2 * ((l.filter fun t => (cf r t).natAbs % 2 == 1 && p (key r t)).length : ℤ)) % 4 = 0 := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    have hh := coeffMod (cf r t) (p (key r t))
    simp only [dotList,List.map_cons,List.sum_cons,lenCons,Nat.cast_add] at ih ⊢
    split_ifs at hh ⊢ <;> push_cast <;> omega

private theorem bitDot {e K O B r} (row : Row e K O B r) {b} (hb : b < B.length) :
    dot r (B.getD b 0).testBit % 4 = 0 := by
  have hh := sumMod r (B.getD b 0).testBit (List.range (nrow r))
  change (dot r _ - total r + 2 * (tally r _ : ℤ)) % 4 = 0 at hh
  have hs := row.2.2.2.2.1
  have ht := row.2.2.2.2.2 b hb
  have := absMod (total r)
  split_ifs at ht <;> omega

private def mix (p q u : ℕ → Bool) := fun k => p k ^^ q k ^^ u k

private theorem mixMod (z : ℤ) (a b c : Bool) :
    (z * sign (a ^^ b ^^ c) - z * sign a + z * sign b - z * sign c) % 4 = 0 := by
  cases a <;> cases b <;> cases c <;> simp [sign] <;> omega

private theorem mixDot (r : List ℕ) (p q u : ℕ → Bool) (l : List ℕ) :
    (dotList r (mix p q u) l - dotList r p l + dotList r q l - dotList r u l) % 4 = 0 := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    have := mixMod (cf r t) (p (key r t)) (q (key r t)) (u (key r t))
    simp only [dotList, List.map_cons,List.sum_cons,mix] at ih ⊢
    omega

private def raw (p : ℕ → Bool) (c : ℕ) := negBit c ^^ p (c / 2)
private theorem signedRaw (p : ℕ → Bool) (c) : sign (raw p c) = sg c * sign (p (c / 2)) := by
  rw [sg_bit]
  unfold raw
  cases negBit c <;> cases p (c / 2) <;> decide

private theorem rangeSum (n : ℕ) (f : ℕ → ℤ) :
    ((List.range n).map f).sum = ∑ t ∈ Finset.range n, f t := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,Finset.sum_range_succ,ih]

private theorem row_sum {e K O B r} (row : Row e K O B r) (p : ℕ → Bool)
    (hk : ∀ v, e v / 2 < K) :
    sign (raw p (e 0)) + sign (raw p (e 1)) - sign (raw p (e 2)) - sign (raw p (e 3)) =
      (r.getD 0 0 : ℤ) * dot r p := by
  classical
  have one (v : Fin 4) : ∑ k ∈ Finset.range K, atom (e v) k * sign (p k) = sign (raw p (e v)) := by
    rw [signedRaw]
    simp [atom,ite_mul,Finset.sum_ite_eq, hk v]
  have hco : (∑ k ∈ Finset.range K, co e k * sign (p k)) = _ :=
    show _ = sign (raw p (e 0)) + sign (raw p (e 1)) - sign (raw p (e 2)) - sign (raw p (e 3)) by
      simp only [co,add_mul,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,one]
  rw [← hco]
  simp_rw [Finset.sum_congr rfl (fun k hk' => congrArg (· * sign (p k)) (row.2.2.1 k (Finset.mem_range.mp hk')))]
  simp only [mul_assoc,← Finset.mul_sum]
  congr 1
  simp only [dot,dotList,rangeSum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t ht
  have ht' := (row.2.1 t (Finset.mem_range.mp ht)).1
  simp [ite_mul,Finset.sum_ite_eq,ht']

private theorem row_mem {e K O B r} (row : Row e K O B r) {k} (hk : k < K) (hn : co e k ≠ 0) :
    k ∈ O := by
  by_contra hh
  apply hn
  rw [row.2.2.1 k hk,rangeSum]
  have hz : ∑ t ∈ Finset.range (nrow r), (if key r t = k then cf r t else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro t ht
    have := (row.2.1 t (Finset.mem_range.mp ht)).2.1
    split_ifs <;> simp_all
  rw [hz,mul_zero]

private theorem row_key {e K O B r} (row : Row e K O B r) (t) (ht : t < nrow r) :
    co e (key r t) = (r.getD 0 0 : ℤ) * cf r t := by
  rw [row.2.2.1 _ (row.2.1 t ht).1,rangeSum]
  congr 1
  rw [Finset.sum_eq_single t]
  · simp
  · intro u hu hne
    by_cases hlt : u < t
    · simp [(row.2.1 t ht).2.2.2 u hlt]
    · have he := (row.2.1 u (Finset.mem_range.mp hu)).2.2.2 t (by omega)
      simp [Ne.symm he]
  · simp [ht]

private def localMode (f : Fin 4 → Bool) := mode (!(f 0 ^^ f 3)) (f 0 ^^ f 1)
private def balanced (f : Fin 4 → Bool) := (f 0 ^^ f 1) = (f 2 ^^ f 3)
private def curl (f : Fin 4 → Bool) := sign (f 0) + sign (f 1) - sign (f 2) - sign (f 3)

private theorem curlMod : ∀ f : Fin 4 → Bool, curl f % 4 = 0 → balanced f := by unfold balanced; decide
private theorem defectCurl : ∀ f : Fin 4 → Bool, balanced f → localMode f = 3 →
    (curl f = 4 ∨ curl f = -4) ∧ f 1 = f 0 ∧ f 2 = !f 0 ∧ f 3 = !f 0 := by unfold balanced; decide

private def count4 (q : Fin 4 → Bool) : ℤ :=
  ((q 0).toNat : ℤ) + (q 1).toNat + (q 2).toNat + (q 3).toNat
private theorem count_pos : ∀ (q : Fin 4 → Bool) v, q v = true → 0 < count4 q := by decide
private theorem count_one : ∀ (q : Fin 4 → Bool), count4 q = 1 →
    ∃ v, q v = true ∧ ∀ w, w ≠ v → q w = false := by decide
private theorem count_nn : ∀ q, 0 ≤ count4 q := by decide

private theorem atom_mul (c k) (p : ℕ → Bool) : atom c k * sign (p k) =
    if c / 2 = k then sign (raw p c) else 0 := by
  simp [atom,ite_mul,signedRaw]; split_ifs <;> simp_all

private theorem defectCount (e : Fin 4 → ℕ) (p : ℕ → Bool) (k : ℕ)
    (hb : balanced (fun v => raw p (e v))) (hd : localMode (fun v => raw p (e v)) = 3) :
    co e k * sign (p k) = sign (raw p (e 0)) * count4 (fun v => decide (e v / 2 = k)) := by
  obtain ⟨_,ha,hb',hc⟩ := defectCurl _ hb hd
  simp only [co,sub_mul,add_mul,atom_mul,ha,hb',hc,sign_not,count4]
  split_ifs <;> simp_all <;> ring

private theorem sep_pair {O B : List ℕ} (h : Sep O B) {k l} (hk : k ∈ O) (hl : l ∈ O)
    (ne : k ≠ l) : ∃ b, b < B.length ∧
    ((B.getD b 0).testBit k ^^ (B.getD b 0).testBit l) ≠
    ((B.getD 0 0).testBit k ^^ (B.getD 0 0).testBit l) := by
  obtain ⟨x,hx,ex⟩ := List.mem_iff_getElem.mp hk
  obtain ⟨y,hy,ey⟩ := List.mem_iff_getElem.mp hl
  have fx : O.getD x 0 = k := by simp [List.getD_eq_getElem?_getD,hx,ex]
  have fy : O.getD y 0 = l := by simp [List.getD_eq_getElem?_getD,hy,ey]
  have nxy : x ≠ y := by rintro rfl; exact ne (fx.symm.trans fy)
  rcases lt_or_gt_of_ne nxy with hh|hh
  · obtain ⟨b,hb,ht⟩ := h y hy x hh (by rwa [fx,fy,ne_comm])
    rw [fx,fy] at ht
    exact ⟨b,hb,by simpa only [Bool.bne_eq_xor,Bool.xor_comm _ ((B.getD b 0).testBit l),
      Bool.xor_comm _ ((B.getD 0 0).testBit l)] using ht⟩
  · obtain ⟨b,hb,ht⟩ := h x hx y hh (by rwa [fx,fy])
    rw [fx,fy] at ht
    exact ⟨b,hb,ht⟩

private theorem xorMix : ∀ n x y z : Bool, (n ^^ (x ^^ y ^^ z)) =
    ((n ^^ x) ^^ (n ^^ y) ^^ (n ^^ z)) := by decide

private def tag (f : Fin 4 → Bool) : Fin 4 :=
  Fin.ofNat 4 (localMode f)
private theorem tag_val : ∀ f, (tag f).val = localMode f := by decide

private theorem tagMix (f g h : Fin 4 → Bool) :
    tag (fun v => f v ^^ g v ^^ h v) =
      ((tag f ^^^ tag g) ^^^ tag h) := by
  unfold tag localMode
  dsimp only
  generalize f 0 = a, f 1 = b, f 3 = c, g 0 = d, g 1 = e, g 3 = i,
    h 0 = j, h 1 = k, h 3 = l
  decide +revert

private theorem lineFull : ∀ (ok : Fin 4 → Bool), ok 3 = true →
    (∀ a b c, ok a = true → ok b = true → ok c = true → ok (a ^^^ b ^^^ c) = true) →
    (∀ t, ok t = true) ∨ ∃ t, ∀ u, ok u = true → u = 3 ∨ u = t := by decide

private def partner (v t : Fin 4) := v ^^^ (if t = 1 then 3 else if t = 2 then 2 else 1)

private theorem partner_ne : ∀ v t, partner v t ≠ v := by decide
private theorem samePair : ∀ (f : Fin 4 → Bool) v t, balanced f → (tag f = 3 ∨ tag f = t) →
    (f v ^^ f (partner v t)) = decide (t = 1 ∨ t = 2) := by unfold balanced; decide

private theorem rich {S : Type} (P : S → ℕ → Bool) (e : Fin 4 → ℕ) (K : ℕ) (O B r : List ℕ)
    (row : Row e K O B r) (hk : ∀ v, e v / 2 < K) (sep : Sep O B) (hB : 0 < B.length)
    (allB : ∀ b, b < B.length → ∃ s, P s = (B.getD b 0).testBit)
    (allMix : ∀ s t u, ∃ v, P v = mix (P s) (P t) (P u))
    (admitP : ∀ s, dot r (P s) % 4 = 0)
    (bad : ∃ s, localMode (fun v => raw (P s) (e v)) = 3) :
    ∀ t, t < 3 → ∃ s, localMode (fun v => raw (P s) (e v)) = t := by
  classical
  let F := fun s v => raw (P s) (e v)
  have eqn (s) : curl (F s) = (r.getD 0 0 : ℤ) * dot r (P s) := row_sum row _ hk
  have bal (s) : balanced (F s) := by
    apply curlMod
    rw [eqn,Int.mul_emod,admitP]
    simp
  obtain ⟨z,hz⟩ := bad
  have dh := (defectCurl (F z) (bal z) hz).1
  have sc : (r.getD 0 0 : ℤ) = 1 := by
    have hpos : (1 : ℤ) ≤ r.getD 0 0 := by exact_mod_cast row.1
    obtain ⟨j,hj⟩ := Int.dvd_of_emod_eq_zero (admitP z)
    rw [eqn,hj] at dh
    have hun : (r.getD 0 0 : ℤ) * j = 1 ∨ (r.getD 0 0 : ℤ) * j = -1 := by
      rcases dh with h|h
      · left; linarith
      · right; linarith
    rcases hun with h|h
    · exact le_antisymm (Int.le_of_dvd (by decide) ⟨j,h.symm⟩) hpos
    · have hh : (r.getD 0 0 : ℤ) * (-j) = 1 := by rw [mul_neg,h]; decide
      exact le_antisymm (Int.le_of_dvd (by decide) ⟨-j,hh.symm⟩) hpos
  obtain ⟨u,hu,hunit⟩ : ∃ t, t < nrow r ∧ (cf r t = 1 ∨ cf r t = -1) := by
    rcases row.2.2.2.1 with he|he
    · have hzero : dot r (P z) = 0 := by simp [dot,dotList,he]
      rw [eqn,hzero,mul_zero] at dh
      omega
    · exact he
  let k := key r u
  have qone : count4 (fun v => decide (e v / 2 = k)) = 1 := by
    have hc := defectCount e (P z) k (bal z) hz
    rw [show co e k = _ from row_key row u hu,sc,one_mul] at hc
    have hn := count_nn fun v => decide (e v / 2 = k)
    cases hh : P z k <;> cases hh' : raw (P z) (e 0) <;>
      simp only [hh,hh',sign,Bool.false_eq_true,ite_false,ite_true,one_mul,mul_one,
        neg_mul,mul_neg] at hc <;> omega
  obtain ⟨v,hv,huniq⟩ := count_one _ qone
  have belongs (w : Fin 4) : e w / 2 ∈ O := by
    apply row_mem row (hk w)
    intro hn
    have hc := defectCount e (P z) (e w / 2) (bal z) hz
    rw [hn,zero_mul] at hc
    have hpos := count_pos (fun x => decide (e x / 2 = e w / 2)) w (by simp)
    exact (mul_ne_zero (sign_ne _) (ne_of_gt hpos)) hc.symm
  let ok := fun t : Fin 4 => decide (∃ s, tag (F s) = t)
  have yes (s : S) : ok (tag (F s)) = true := decide_eq_true ⟨s,rfl⟩
  have three : tag (F z) = 3 := by apply Fin.ext; rw [tag_val]; exact hz
  have close (a b c : Fin 4) (ha : ok a = true) (hb : ok b = true) (hc : ok c = true) :
      ok (a ^^^ b ^^^ c) = true := by
    obtain ⟨x,rfl⟩ := of_decide_eq_true ha
    obtain ⟨y,rfl⟩ := of_decide_eq_true hb
    obtain ⟨u,rfl⟩ := of_decide_eq_true hc
    obtain ⟨w,hw⟩ := allMix x y u
    apply decide_eq_true
    refine ⟨w,?_⟩
    rw [← tagMix]
    congr 1
    funext n
    simp only [F,raw,hw,mix,xorMix]
  rcases lineFull ok (three ▸ yes z) close with full|⟨l,line⟩
  · intro t ht
    obtain ⟨s,hs⟩ := of_decide_eq_true (full ⟨t,by omega⟩)
    exact ⟨s,(tag_val _).symm.trans (congrArg Fin.val hs)⟩
  · let w := partner v l
    have hw : w ≠ v := partner_ne v l
    have hn : e v / 2 ≠ e w / 2 := by
      have hw' := huniq w hw
      simp at hv hw'
      exact fun h => hw' (h.symm.trans hv)
    obtain ⟨b,hb,hne⟩ := sep_pair sep (belongs v) (belongs w) hn
    obtain ⟨x,hx⟩ := allB b hb
    obtain ⟨y,hy⟩ := allB 0 hB
    have hh : (F x v ^^ F x w) = (F y v ^^ F y w) :=
      (samePair (F x) v l (bal x) (line _ (yes x))).trans
        (samePair (F y) v l (bal y) (line _ (yes y))).symm
    simp only [F,raw,hx,hy] at hh
    exfalso
    apply hne
    revert hh
    generalize negBit (e v) = a, negBit (e w) = d, (B.getD b 0).testBit (e v / 2) = f,
      (B.getD b 0).testBit (e w / 2) = g, (B.getD 0 0).testBit (e v / 2) = m,
      (B.getD 0 0).testBit (e w / 2) = n
    decide +revert

private theorem oppositeM : ∀ f : Fin 4 → Bool, balanced f → (!(f 0 ^^ f 3)) = !(f 2 ^^ f 1) := by unfold balanced; decide
private theorem corner : ∀ (a b c d : Bool), ((! (a ^^ b)) != (!(c ^^ d))) = ((c ^^ b) != (a ^^ d)) := by decide

private def feasible (R C : ℕ) (D : Data) (r : ℕ → ℕ → List ℕ) (p : ℕ → Bool) :=
  ∀ i j, i+1 < R → j+1 < C → D i j = 0 → dot (r i j) p % 4 = 0

private theorem readCert {R C D} (bound : ∀ i, i < R → ∀ j, j < C → D i j ≤ 2)
    (cert : Cert R C D) : Look R C D := by
  classical
  obtain ⟨h,v,K,r,O,B,edges,cells,len,sep⟩ := abstractCert.mp cert
  let E := fun i j => face (h i j) (v i (j+1)) (h (i+1) j) (v i j)
  have cell (i j) (hi : i+1 < R) (hj : j+1 < C) :
      Quad (D i j) (E i j) K O B (r i j) := cells i (by omega) j (by omega) hi hj
  have keys (i j) (hi : i+1 < R) (hj : j+1 < C) (w : Fin 4) : E i j w / 2 < K := by
    fin_cases w
    · exact (edges i (by omega) j (by omega)).1 hj
    · exact (edges i (by omega) (j+1) hj).2 hi
    · exact (edges (i+1) hi j (by omega)).1 hj
    · exact (edges i (by omega) j (by omega)).2 hi
  let S := {p // feasible R C D r p}
  let P := fun s : S => s.val
  have allB (b : ℕ) (hb : b < B.length) : ∃ s : S, P s = (B.getD b 0).testBit := by
    exact ⟨⟨_,fun i j hi hj hd => bitDot ((cell i j hi hj).2.2 hd) hb⟩,rfl⟩
  have allMix (x y z : S) : ∃ s : S, P s = mix (P x) (P y) (P z) := by
    refine ⟨⟨_,?_⟩,rfl⟩
    intro i j hi hj hd
    have hh := mixDot (r i j) (P x) (P y) (P z) (List.range (nrow (r i j)))
    change (dot _ _ - dot _ _ + dot _ _ - dot _ _) % 4 = 0 at hh
    have hx := x.property i j hi hj hd
    have hy := y.property i j hi hj hd
    have hz := z.property i j hi hj hd
    change dot _ (P x) % 4 = 0 at hx
    change dot _ (P y) % 4 = 0 at hy
    change dot _ (P z) % 4 = 0 at hz
    change dot (r i j) (mix (P x) (P y) (P z)) % 4 = 0
    exact (show ∀ a b c d : ℤ, (a - b + c - d) % 4 = 0 → b % 4 = 0 →
      c % 4 = 0 → d % 4 = 0 → a % 4 = 0 by omega) _ _ _ _ hh hx hy hz
  let F := fun (s : S) i j (w : Fin 4) => raw (P s) (E i j w)
  have marked (s i j) (hi : i+1 < R) (hj : j+1 < C) :
      (D i j = 1 → balanced (F s i j) ∧ localMode (F s i j) = 0) ∧
      (D i j = 2 → balanced (F s i j) ∧ localMode (F s i j) = 1) := by
    have hh := cell i j hi hj
    constructor
    · intro hd
      obtain ⟨e₁,e₂,e₃⟩ := hh.1 hd
      simp only [balanced,localMode,F,e₁,e₂,e₃]
      cases raw (P s) (E i j 3) <;> decide
    · intro hd
      obtain ⟨e₁,e₂,ek,en⟩ := hh.2.1 hd
      have hop : negBit (E i j 3) = !negBit (E i j 0) := by
        unfold negBit
        by_cases h0 : E i j 0 % 2 = 0
        · simp [h0,show E i j 3 % 2 ≠ 0 by omega]
        · simp [h0,show E i j 3 % 2 = 0 by omega]
      simp only [balanced,localMode,F,raw,← e₁,← e₂,ek,hop]
      generalize negBit (E i j 0) = x, P s (E i j 0 / 2) = y
      decide +revert
  have bal (s i j) (hi : i+1 < R) (hj : j+1 < C) : balanced (F s i j) := by
    have hb := bound i (by omega) j (by omega)
    rcases (show D i j = 0 ∨ D i j = 1 ∨ D i j = 2 by omega) with hd|hd|hd
    · have hh := row_sum ((cell i j hi hj).2.2 hd) (P s) (keys i j hi hj)
      apply curlMod
      change (_ + _ - _ - _) % 4 = 0
      rw [hh,Int.mul_emod,s.property i j hi hj hd]
      simp
    · exact ((marked s i j hi hj).1 hd).1
    · exact ((marked s i j hi hj).2 hd).1
  obtain ⟨o,_⟩ := allB 0 len
  apply toLook (S := S) (m := fun s i j => !(F s i j 0 ^^ F s i j 3))
    (a := fun s i j => F s i j 0 ^^ F s i j 1) o
  constructor
  · intro s i j hi hj
    have em := oppositeM _ (bal s i j (by omega) (by omega))
    have ea := bal s i (j+1) (by omega) hj
    unfold balanced at ea
    dsimp only
    rw [em,ea]
    exact corner .. 
  · intro i j hi hj
    exact ⟨fun hd s => ((marked s i j hi hj).1 hd).2,fun hd s => ((marked s i j hi hj).2 hd).2,
      fun hd => rich P (E i j) K O B (r i j) ((cell i j hi hj).2.2 hd) (keys i j hi hj)
        sep len allB allMix (fun s => s.property i j hi hj hd)⟩

end PEqualNP.Outside.L_lib_25804

theorem PEqualNP.Outside.L_lib_25804 : ∀ (R C : ℕ) (X : List (List ℕ)),
  let D : ℕ → ℕ → ℕ := fun i j => (X.getD i []).getD j 0
  (∀ i : ℕ, i < R → ∀ j : ℕ, j < C → D i j ≤ 2) →
  let sol : (ℕ → ℕ → ℕ → Bool) → Prop := fun T =>
    ∃ m a : ℕ → ℕ → Bool,
      (∀ i j : ℕ, i + 1 < R → j + 1 < C →
         (D i j = 1 → m i j = true ∧ a i j = false) ∧
         (D i j = 2 → m i j = false ∧ a i j = true) ∧
         (D i j = 0 →
            (T i j 0 = true ∧ m i j = true ∧ a i j = false) ∨
            (T i j 1 = true ∧ m i j = false ∧ a i j = true) ∨
            (T i j 2 = true ∧ m i j = true ∧ a i j = true) ∨
            (T i j 0 = true ∧ T i j 1 = true ∧ T i j 2 = true ∧ m i j = false ∧ a i j = false))) ∧
      (∀ i j : ℕ, i + 2 < R → j + 2 < C → (m i j != m (i + 1) (j + 1)) = (a i (j + 1) != a (i + 1) j))
  ∀ L : ℕ → (ℕ → ℕ → ℕ → Bool) → Prop,
    (∀ T : ℕ → ℕ → ℕ → Bool, ((L 0 T) ↔ (sol T))) →
    (∀ (k : ℕ) (T : ℕ → ℕ → ℕ → Bool), ((L (k + 1) T) ↔
       (∃ T' : ℕ → ℕ → ℕ → Bool,
          (∀ i j t : ℕ, T' i j t = true → T i j t = true) ∧
          (∀ i j : ℕ, i + 1 < R → j + 1 < C → D i j = 0 → (T' i j 0 = true ∨ T' i j 1 = true ∨ T' i j 2 = true)) ∧
          sol T' ∧
          (∀ i j t : ℕ, i + 1 < R → j + 1 < C → t < 3 → D i j = 0 → T' i j t = true →
             L k (fun i' j' t' => if i' = i ∧ j' = j then decide (t' = t) else T' i' j' t'))))) →
    ((∃ (CH CV : List (List ℕ)) (Kc : ℕ) (RW : List (List (List ℕ))) (OC : List ℕ) (B : List ℕ),
        let eh : ℕ → ℕ → ℕ := fun i j => (CH.getD i []).getD j 0
        let ev : ℕ → ℕ → ℕ := fun i j => (CV.getD i []).getD j 0
        let sg : ℕ → ℤ := fun c => if c % 2 = 0 then 1 else -1
        let co : ℕ → ℕ → ℕ → ℤ := fun i j k =>
          (if eh i j / 2 = k then sg (eh i j) else 0) + (if ev i (j + 1) / 2 = k then sg (ev i (j + 1)) else 0) -
          (if eh (i + 1) j / 2 = k then sg (eh (i + 1) j) else 0) - (if ev i j / 2 = k then sg (ev i j) else 0)
        let rw : ℕ → ℕ → ℕ → ℕ := fun i j x => ((RW.getD i []).getD j []).getD x 0
        let rn : ℕ → ℕ → ℕ := fun i j => (((RW.getD i []).getD j []).length - 1) / 2
        let rk : ℕ → ℕ → ℕ → ℕ := fun i j t => rw i j (2 * t + 1)
        let rc : ℕ → ℕ → ℕ → ℤ := fun i j t => (rw i j (2 * t + 2) : ℤ) - 4
        let sm : ℕ → ℕ → ℤ := fun i j => ((List.range (rn i j)).map (fun t => rc i j t)).sum
        (∀ i : ℕ, i < R → ∀ j : ℕ, j < C → (j + 1 < C → eh i j / 2 < Kc) ∧ (i + 1 < R → ev i j / 2 < Kc)) ∧
        (∀ i : ℕ, i < R → ∀ j : ℕ, j < C → i + 1 < R → j + 1 < C →
           (D i j = 1 → eh i j = ev i (j + 1) ∧ ev i (j + 1) = eh (i + 1) j ∧ eh (i + 1) j = ev i j) ∧
           (D i j = 2 → eh i j = eh (i + 1) j ∧ ev i j = ev i (j + 1) ∧ ev i j / 2 = eh i j / 2 ∧ ev i j % 2 ≠ eh i j % 2) ∧
           (D i j = 0 →
              1 ≤ rw i j 0 ∧
              (∀ t : ℕ, t < rn i j → rk i j t < Kc ∧ rk i j t ∈ OC ∧ rc i j t ≠ 0 ∧ (∀ u : ℕ, u < t → rk i j u ≠ rk i j t)) ∧
              (∀ k : ℕ, k < Kc → co i j k = (rw i j 0 : ℤ) * ((List.range (rn i j)).map (fun t => if rk i j t = k then rc i j t else 0)).sum) ∧
              (rn i j = 0 ∨ ∃ t : ℕ, t < rn i j ∧ (rc i j t = 1 ∨ rc i j t = -1)) ∧
              (sm i j).natAbs % 2 = 0 ∧
              (∀ b : ℕ, b < B.length →
                 ((List.range (rn i j)).filter (fun t => ((rc i j t).natAbs % 2 == 1) && (B.getD b 0).testBit (rk i j t))).length % 2
                   = (if (sm i j).natAbs % 4 = 2 then 1 else 0)))) ∧
        0 < B.length ∧
        (∀ x : ℕ, x < OC.length → ∀ y : ℕ, y < x → OC.getD x 0 ≠ OC.getD y 0 →
           ∃ b : ℕ, b < B.length ∧
             ((B.getD b 0).testBit (OC.getD x 0) != (B.getD b 0).testBit (OC.getD y 0)) ≠ ((B.getD 0 0).testBit (OC.getD x 0) != (B.getD 0 0).testBit (OC.getD y 0)))) ↔
     (L 1 (fun _ _ _ => true))) := by
  intro R C X D hd sol L hbase hstep
  have hl : L 1 (fun _ _ _ => true) ↔ L_lib_25804.Look R C D := by
    constructor
    · intro h
      obtain ⟨T,_,hn,hs,hc⟩ := (hstep 0 _).mp h
      exact ⟨T,hn,hs,fun i j t hi hj ht hz he => (hbase _).mp (hc i j t hi hj ht hz he)⟩
    · rintro ⟨T,hn,hs,hc⟩
      exact (hstep 0 _).mpr ⟨T,fun _ _ _ _ => rfl,hn,hs,
        fun i j t hi hj ht hz he => (hbase _).mpr (hc i j t hi hj ht hz he)⟩
  exact (Iff.intro (L_lib_25804.readCert hd) L_lib_25804.makeCert).trans hl.symm
