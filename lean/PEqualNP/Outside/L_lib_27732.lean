import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27732

def rows : List (List ℕ) := [[0, 3, 4], [6, 9, 11], [13, 14, 6], [17, 19, 20], [2, 23, 13], [25, 27, 29], [30, 32, 17], [11, 35, 37], [38, 3, 40], [29, 41, 17], [25, 15, 42], [14, 20, 45], [27, 47, 28], [38, 2, 31], [9, 13, 28], [34, 26, 48], [30, 27, 51], [23, 6, 25], [53, 36, 51], [55, 29, 20], [56, 21, 1], [11, 21, 49], [12, 50, 44], [16, 57, 25], [25, 5, 51], [32, 39, 19], [34, 38, 56], [8, 2, 1], [30, 19, 29], [40, 13, 15], [38, 50, 46], [43, 3, 54], [53, 11, 36], [27, 42, 31], [41, 16, 57], [26, 20, 35], [38, 24, 52], [55, 48, 13], [37, 31, 41]]

def lit (F : List (List ℕ)) (c j : ℕ) := (F.getD c []).getD j 0
def truth (A : ℕ → Bool) (l : ℕ) := A (l / 2) != (l % 2 == 1)
def nae (F : List (List ℕ)) (A : ℕ → Bool) (c : ℕ) := ∃ p < (F.getD c []).length,
  ∃ q < (F.getD c []).length, truth A (lit F c p) ≠ truth A (lit F c q)
def imageCode (f : ℕ → ℕ) (l : ℕ) := 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2
def pull (f : ℕ → ℕ) (b : ℕ → Bool) (x : ℕ) := b x != (f x % 2 == 1)

theorem image_var (f : ℕ → ℕ) (l : ℕ) : imageCode f l / 2 = f (l / 2) / 2 := by
  unfold imageCode
  omega

theorem value_pull (f : ℕ → ℕ) (b : ℕ → Bool) (l : ℕ) :
    truth (pull f b) l = (b (l / 2) != (imageCode f l % 2 == 1)) := by
  simp only [truth,pull,imageCode,Nat.mul_add_mod,Nat.mod_mod]
  generalize f (l / 2) = y
  rcases (by omega : y % 2 = 0 ∨ y % 2 = 1) with hy | hy <;>
    rcases (by omega : l % 2 = 0 ∨ l % 2 = 1) with hl | hl <;>
    cases b (l / 2) <;> simp [hy,hl]

abbrev E := Fin 85
abbrev R := Fin 39
abbrev P := Fin 3
def parent (e : E) : ℕ := ([0, 62, 1, 40, 40, 40, 40, 2, 3, 8, 4, 42, 5, 63, 63, 6, 113, 113, 113, 14, 7, 7, 7, 9, 20, 29, 10, 10, 11, 11, 106, 106, 13, 15, 15, 109, 109, 53, 16, 16, 16, 36, 49, 17, 17, 38, 38, 86, 18, 18, 41, 41, 48, 19, 22, 78, 78, 23, 55, 24, 24, 24, 24, 39, 26, 26, 26, 26, 32, 100, 35, 37, 47, 47, 50, 50, 50, 91, 54, 110, 57, 57, 60, 104, 80] : List ℕ).getD e.val 0
def child (e : E) : ℕ := ([62, 83, 40, 12, 25, 82, 94, 73, 8, 52, 42, 81, 63, 21, 97, 113, 14, 43, 88, 66, 31, 33, 89, 20, 69, 103, 77, 85, 64, 106, 59, 61, 51, 30, 109, 53, 72, 71, 36, 49, 105, 99, 46, 38, 86, 27, 44, 58, 41, 84, 48, 101, 115, 75, 78, 45, 107, 98, 114, 39, 79, 90, 108, 76, 28, 87, 102, 116, 100, 93, 68, 92, 65, 112, 67, 74, 91, 56, 110, 96, 95, 111, 104, 80, 70] : List ℕ).getD e.val 0
def special (e : E) : ℕ := ([0, 0, 1, 1, 1, 1, 1, 2, 3, 3, 4, 4, 5, 5, 5, 6, 6, 6, 6, 6, 7, 7, 7, 8, 8, 8, 9, 9, 10, 10, 10, 10, 11, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 16, 17, 17, 17, 18, 18, 19, 19, 19, 19, 19, 20, 20, 20, 20, 21, 21, 22, 23, 24, 24, 25, 25, 25, 25, 26, 26, 27, 27, 28, 28, 28] : List ℕ).getD e.val 0
def mask (e : E) : ℕ := ([493691285, 319623529, 43177578, 93153390, 226240646, 217247382, 453843259, 43179630, 36235448, 93077596, 36233392, 217247382, 7004340, 455710496, 455972640, 171096811, 171094755, 319623545, 120381648, 468948931, 500635591, 464754627, 93077700, 377898256, 142323590, 51188072, 7005844, 527281041, 7005332, 9589864, 9573992, 43177579, 93079660, 500635591, 527275904, 93081708, 493695377, 142327686, 483864471, 27848808, 527280000, 484914944, 302856505, 11694304, 305002809, 485748631, 319639929, 377968400, 52007531, 462461291, 505919232, 522557184, 25743464, 7071380, 455841536, 93741252, 510633856, 455972608, 511160215, 175871872, 26742888, 142292608, 10117348, 107931280, 52170856, 3727588, 175871872, 511160215, 502732743, 522524416, 468948931, 484914944, 455710496, 365774100, 468948931, 527247761, 510080768, 59527272, 510898071, 523081472, 503781120, 254599312, 217247383, 170628864, 126111865] : List ℕ).getD e.val 0
def colorNum (e : E) : ℕ := ([1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 0, 0] : List ℕ).getD e.val 0
def level (n : ℕ) : ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 2, 0, 2, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0, 2, 1, 0, 1, 2, 2, 0, 0, 2, 0, 2, 2, 0, 2, 1, 1, 1, 1, 3, 1, 1, 2, 3, 3, 2, 1, 1, 1, 2, 1, 1, 1, 2, 2, 2, 2, 1, 1, 1, 1, 2, 1, 1, 1, 1, 2, 2, 1, 2, 2, 1, 2, 1, 2, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 3, 1] : List ℕ).getD n 0

def addr (r : R) (p : P) := 3 * r.val + p.val
def tvar (r : R) (p : P) := lit rows r p / 2
def color (e : E) := colorNum e == 1
def known (e : E) (r : R) (p : P) : Prop :=
  addr r p = child e ∨ addr r p = parent e ∨ tvar r p ≠ special e
def bit (e : E) (r : R) (p : P) : Bool :=
  if addr r p = child e then color e else if addr r p = parent e then !(color e)
  else (mask e).testBit (tvar r p)
def signed (e : E) (r : R) (p : P) :=
  bit e r p != (lit rows r p % 2 == 1)

theorem widths : ∀ r : R, (rows.getD r.val []).length = 3 := by decide

theorem dataOk : ∀ (e : E) (r : R) (p : P),
    (addr r p = child e ∨ addr r p = parent e) → tvar r p = special e := by
  unfold addr child parent tvar lit rows special
  decide +kernel

theorem increasing : ∀ e : E, level (parent e) < level (child e) := by decide
set_option maxRecDepth 8000 in
theorem uniqueChild : Function.Injective child := by
  intro i j
  exact (show ∀ a b : E, child a = child b → a = b by decide +kernel) i j

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem witnesses : ∀ (e : E) (r : R), ∃ p q : P,
    known e r p ∧ known e r q ∧ signed e r p ≠ signed e r q := by
  unfold known
  decide +kernel

theorem countBound {n : ℕ} (g : Fin n × P → ℕ) (key : Fin n × P → ℕ)
    (used : ∀ x : Fin n, ∃ z, g z = x.val)
    (pairs : ∀ e : E, ∃ u v, key u = child e ∧ key v = parent e ∧ g u = g v) :
    85 ≤ 2*n := by
  classical
  let pool (x : Fin n) := Finset.univ.filter (fun z => g z = x.val)
  have nonempty (x : Fin n) : (pool x).Nonempty := by
    obtain ⟨z,hz⟩ := used x
    exact ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩⟩
  have least (x : Fin n) := Finset.exists_min_image (pool x) (fun z => level (key z)) (nonempty x)
  choose rep hrep low using least
  have gr (x : Fin n) : g (rep x) = x.val := (Finset.mem_filter.mp (hrep x)).2
  choose u v hu hv same using pairs
  have separated (x : Fin n) (e : E) : rep x ≠ u e := by
    intro he
    have mem : v e ∈ pool x := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(same e).symm.trans (he ▸ gr x)⟩
    have h := low x (v e) mem
    rw [he,hu,hv] at h
    exact (Nat.not_le_of_lt (increasing e)) h
  have inj : Function.Injective (Sum.elim rep u) := by
    rintro (a|a) (b|b) h
    · exact congrArg Sum.inl (Fin.ext ((gr a).symm.trans ((congrArg g h).trans (gr b))))
    · exact (separated a b h).elim
    · exact (separated b a h.symm).elim
    · exact congrArg Sum.inr (uniqueChild ((hu a).symm.trans ((congrArg key h).trans (hu b))))
  have h := Fintype.card_le_of_injective _ inj
  simp [E,P] at h
  omega

theorem contradiction (F : List (List ℕ)) (f : ℕ → ℕ)
    (used : ∀ x < F.length, ∃ c < F.length, ∃ p < (F.getD c []).length, lit F c p / 2 = x)
    (bad : ¬ ∃ A, ∀ c < F.length, nae F A c)
    (maps : ∀ c < F.length, ∃ d < rows.length, (F.getD c []).map (imageCode f) = rows.getD d [])
    (size : F.length ≤ 41) : False := by
  classical
  have maps' (c : Fin F.length) : ∃ d : R, (F.getD c []).map (imageCode f) = rows.getD d [] := by
    obtain ⟨d,hd,he⟩ := maps c c.isLt
    exact ⟨⟨d,hd⟩,he⟩
  choose m hm using maps'
  have lens (c : Fin F.length) : (F.getD c []).length = 3 := by
    simpa only [List.length_map,widths] using congrArg List.length (hm c)
  have mapped (c : Fin F.length) (j : P) : imageCode f (lit F c j) = lit rows (m c) j := by
    unfold lit
    rw [← List.getD_map (F.getD c []) 0 (n := j.val) (imageCode f),hm c]
    have hj : j.val < (rows.getD (m c) []).length := by rw [widths]; exact j.isLt
    rw [List.getD_eq_getElem _ _ hj,List.getD_eq_getElem _ _ hj]
  let g (z : Fin F.length × P) := lit F z.1 z.2 / 2
  let key (z : Fin F.length × P) := addr (m z.1) z.2
  have proj (z : Fin F.length × P) : f (g z) / 2 = tvar (m z.1) z.2 := by
    rw [tvar, ← mapped,image_var]
  have hit (x : Fin F.length) : ∃ z, g z = x.val := by
    obtain ⟨c,hc,p,hp,he⟩ := used x x.isLt
    let i : Fin F.length := ⟨c,hc⟩
    exact ⟨(i,⟨p, by rw [← lens i]; exact hp⟩),he⟩
  have bound := countBound g key hit
  suffices h : ∀ e : E, ∃ u v, key u = child e ∧ key v = parent e ∧ g u = g v by
    have := bound h
    omega
  intro e
  by_contra! hn
  let marked (x : ℕ) := ∃ z, key z = child e ∧ g z = x
  let b (x : ℕ) := if f x / 2 = special e then
      (if marked x then color e else !(color e)) else (mask e).testBit (f x / 2)
  have consistent (i : Fin F.length) (j : P) (h : known e (m i) j) :
      b (g (i,j)) = bit e (m i) j := by
    let z := (i,j)
    have hp := proj z
    change f (g (i,j)) / 2 = tvar (m i) j at hp
    by_cases hc : addr (m i) j = child e
    · have hh : marked (g z) := ⟨z,hc,rfl⟩
      have tv := dataOk e (m i) j (Or.inl hc)
      simp [b,hp,tv,show marked (g (i,j)) from hh,bit,hc]
    · by_cases ha : addr (m i) j = parent e
      · have hh : ¬ marked (g z) := by
          rintro ⟨y,hy,he⟩
          exact hn y z hy ha he
        have tv := dataOk e (m i) j (Or.inr ha)
        simp only [b,hp,tv,ite_true,show ¬ marked (g (i,j)) from hh,ite_false,bit,ite_eq_right hc,ite_eq_left ha]
      · have tv : tvar (m i) j ≠ special e := (h.resolve_left hc).resolve_left ha
        simp [b,hp,tv,bit,hc,ha]
  apply bad
  refine ⟨pull f b,fun c hc => ?_⟩
  let i : Fin F.length := ⟨c,hc⟩
  obtain ⟨p,q,kp,kq,ne⟩ := witnesses e (m i)
  have val (j : P) (hj : known e (m i) j) :
      truth (pull f b) (lit F i j) = signed e (m i) j := by
    rw [value_pull,mapped]
    exact congrArg (fun t : Bool => t != (lit rows (m i) j % 2 == 1)) (consistent i j hj)
  have w : (F.getD c []).length = 3 := lens i
  exact ⟨p,by rw [w]; exact p.isLt,q,by rw [w]; exact q.isLt,fun he => ne ((val p kp).symm.trans (he.trans (val q kq)))⟩

end PEqualNP.Outside.L_lib_27732

theorem PEqualNP.Outside.L_lib_27732 : ¬ (∀ (Cl : List (List ℕ)),
  Cl = [[0, 3, 4], [6, 9, 11], [13, 14, 6], [17, 19, 20], [2, 23, 13], [25, 27, 29], [30, 32, 17], [11, 35, 37], [38, 3, 40], [29, 41, 17], [25, 15, 42], [14, 20, 45], [27, 47, 28], [38, 2, 31], [9, 13, 28], [34, 26, 48], [30, 27, 51], [23, 6, 25], [53, 36, 51], [55, 29, 20], [56, 21, 1], [11, 21, 49], [12, 50, 44], [16, 57, 25], [25, 5, 51], [32, 39, 19], [34, 38, 56], [8, 2, 1], [30, 19, 29], [40, 13, 15], [38, 50, 46], [43, 3, 54], [53, 11, 36], [27, 42, 31], [41, 16, 57], [26, 20, 35], [38, 24, 52], [55, 48, 13], [37, 31, 41]] →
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
  ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 41) := by
  intro claim
  obtain ⟨F,f,h,_hs⟩ := claim PEqualNP.Outside.L_lib_27732.rows rfl
  exact PEqualNP.Outside.L_lib_27732.contradiction F f h.1.2 h.2.1 h.2.2.2 _hs
