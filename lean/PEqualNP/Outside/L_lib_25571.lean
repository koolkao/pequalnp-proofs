import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25571

def loopB : (ℕ → ℕ → ℕ) → ℕ → Bool := fun inc v =>
    (List.range 4).any (fun i => (List.range 4).any (fun i' => i != i' && inc v i == inc v i'))

def cyc : (ℕ → ℕ → ℕ) → Finset ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop := fun inc V g vs es =>
    2 ≤ g ∧ (∀ i : ℕ, i < g → vs i ∈ V) ∧
    (∀ i i' : ℕ, i < g → i' < g → vs i = vs i' → i = i') ∧
    (∀ i i' : ℕ, i < g → i' < g → es i = es i' → i = i') ∧
    (∀ i : ℕ, i < g → (∃ s : ℕ, s < 4 ∧ inc (vs i) s = es i) ∧ (∃ s : ℕ, s < 4 ∧ inc (vs ((i + 1) % g)) s = es i))

def step : ℕ → Finset ℕ → (ℕ → ℕ → ℕ) → (ℕ → ℕ) → Finset ℕ → (ℕ → ℕ → ℕ) → (ℕ → ℕ) → Prop :=
    fun k V inc c V' inc' c' =>
      (k = 0 ∧ V' = V ∧ (∀ u ∈ V, loopB inc u = false) ∧
        ∃ (g : ℕ) (vs es : ℕ → ℕ) (i0 il ic ic2 j0 j1 js js' : ℕ),
          cyc inc V g vs es ∧ (∀ (g' : ℕ) (vs' es' : ℕ → ℕ), cyc inc V g' vs' es' → g ≤ g') ∧
          [i0, il, ic, ic2].Nodup ∧ i0 < 4 ∧ il < 4 ∧ ic < 4 ∧ ic2 < 4 ∧
          inc (vs 0) i0 = es 0 ∧ inc (vs 0) il = es (g - 1) ∧
          [j0, j1, js, js'].Nodup ∧ j0 < 4 ∧ j1 < 4 ∧ js < 4 ∧ js' < 4 ∧
          inc (vs 1) j0 = es 0 ∧ inc (vs 1) j1 = es 1 ∧
          inc' = (fun u s =>
            if u = vs 0 then [es 0, es (g - 1), es 1, inc (vs 0) ic2].getD s 0
            else if u = vs 1 then [es 0, inc (vs 0) ic, inc (vs 1) js, inc (vs 1) js'].getD s 0
            else inc u s) ∧
          c' = (fun u =>
            if u = vs 0 then (if loopB inc' (vs 0) = true then 0 else (c (vs 0) + c (vs 1)) % 2)
            else if u = vs 1 then (if loopB inc' (vs 0) = true then (c (vs 0) + c (vs 1)) % 2 else 0)
            else c u)) ∨
      ((k = 1 ∨ k = 2) ∧
        ∃ v w w' p1 p2 pa pb s s' : ℕ,
          v ∈ V ∧ loopB inc v = true ∧ (∀ u ∈ V, u < v → loopB inc u = false) ∧
          [p1, p2, pa, pb].Nodup ∧ p1 < 4 ∧ p2 < 4 ∧ pa < 4 ∧ pb < 4 ∧
          inc v p1 = inc v p2 ∧ inc v pa ≠ inc v pb ∧ inc v pa ≠ inc v p1 ∧ inc v pb ≠ inc v p1 ∧
          (k = 2 ↔ c v % 2 = 1) ∧
          w ∈ V ∧ w ≠ v ∧ s < 4 ∧ inc w s = inc v pa ∧
          w' ∈ V ∧ w' ≠ v ∧ s' < 4 ∧ inc w' s' = inc v pb ∧
          V' = V.erase v ∧
          inc' = (fun u q => if u = w' ∧ q = s' then inc v pa else inc u q) ∧
          c' = (fun u => if k = 2 ∧ u = w then (c w + 1) % 2 else if u = v then 0 else c u))

abbrev Inc := ℕ → ℕ → ℕ

def candidate (I : Inc) (V : Finset ℕ) (n : ℕ) :=
  n = V.card - 1 ∨ (n = 0 ∧ ∃ u ∈ V, loopB I u = true) ∨
    ∃ v e, cyc I V (n+1) v e

theorem existsCandidate (I : Inc) (V : Finset ℕ) : ∃ n, candidate I V n :=
  ⟨_, Or.inl rfl⟩

noncomputable def fuel (I : Inc) (V : Finset ℕ) : ℕ := by
  classical exact Nat.find (existsCandidate I V)

theorem fuel_spec (I : Inc) (V : Finset ℕ) : candidate I V (fuel I V) := by
  classical exact Nat.find_spec (existsCandidate I V)

theorem fuel_le {I : Inc} {V : Finset ℕ} {n} (h : candidate I V n) : fuel I V ≤ n := by
  classical exact Nat.find_min' (existsCandidate I V) (m := n) h

theorem fuel_bound (I : Inc) (V : Finset ℕ) : fuel I V ≤ V.card - 1 :=
  fuel_le (Or.inl rfl)

theorem cycle_bound {I : Inc} {V : Finset ℕ} {g v e} (hc : cyc I V g v e) :
    g ≤ V.card := by
  have h := Finset.card_le_card_of_injOn (s := Finset.range g) (t := V) v
    (fun i hi => hc.2.1 i (Finset.mem_range.mp hi))
    (fun i hi j hj eq => hc.2.2.1 i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) eq)
  simpa only [Finset.card_range] using h

theorem shortest_bound {I : Inc} {V : Finset ℕ} {g v e} (hc : cyc I V g v e)
    (hl : ∀ u ∈ V, loopB I u = false)
    (hm : ∀ g' v' e', cyc I V g' v' e' → g ≤ g') : g ≤ fuel I V + 1 := by
  rcases fuel_spec I V with h | ⟨_,u,hu,hlp⟩ | ⟨v',e',hc'⟩
  · have hb := cycle_bound hc
    omega
  · simp [hl u hu] at hlp
  · exact hm _ _ _ hc'

def omitOne (i : ℕ) := if i = 0 then 0 else i+1

theorem shorten {I J : Inc} {V : Finset ℕ} {g : ℕ} {v e : ℕ → ℕ}
    (hc : cyc I V g v e) (hg : 3 ≤ g)
    (h1 : J (v 0) 1 = e (g-1)) (h2 : J (v 0) 2 = e 1)
    (hs : ∀ i, 2 ≤ i → i < g → J (v i) = I (v i)) :
    cyc J V (g-1) (fun i => v (omitOne i)) (fun i => e (i+1)) := by
  obtain ⟨_,hv,hvi,hei,he⟩ := hc
  have lt (i : ℕ) (hi : i < g-1) : omitOne i < g := by
    unfold omitOne
    split <;> omega
  refine ⟨by omega, fun i hi => hv _ (lt i hi), ?_, ?_, ?_⟩
  · intro i j hi hj heq
    have h := hvi _ _ (lt i hi) (lt j hj) heq
    unfold omitOne at h
    split at h <;> split at h <;> omega
  · intro i j hi hj heq
    have h := hei (i+1) (j+1) (by omega) (by omega) heq
    omega
  · intro i hi
    obtain ⟨hout,hin⟩ := he (i+1) (by omega)
    constructor
    · by_cases h : i = 0
      · subst i
        exact ⟨2, by decide, h2⟩
      · simpa only [omitOne, ite_eq_right h, hs (i+1) (by omega) (by omega)] using hout
    · by_cases h : i+1 < g-1
      · have ha : i+1+1 < g := by omega
        rw [Nat.mod_eq_of_lt ha] at hin
        simpa only [Nat.mod_eq_of_lt h, omitOne, Nat.succ_ne_zero, ite_false,
          hs (i+1+1) (by omega) ha] using hin
      · have eq : i+1 = g-1 := by omega
        rw [eq, Nat.mod_self]
        exact ⟨1, by decide, h1.trans (congrArg e eq.symm)⟩

theorem flip_bound {I J : Inc} {V : Finset ℕ} {g : ℕ} {v e : ℕ → ℕ}
    (hc : cyc I V g v e) (hl : ∀ u ∈ V, loopB I u = false)
    (hm : ∀ g' v' e', cyc I V g' v' e' → g ≤ g')
    (h1 : J (v 0) 1 = e (g-1)) (h2 : J (v 0) 2 = e 1)
    (hs : ∀ i, 2 ≤ i → i < g → J (v i) = I (v i)) :
    fuel J V < fuel I V := by
  have low := shortest_bound hc hl hm
  have sz := hc.1
  by_cases g2 : g = 2
  · subst g
    have looped : loopB J (v 0) = true := by
      apply List.any_eq_true.mpr
      refine ⟨1, by decide, List.any_eq_true.mpr ⟨2, by decide, ?_⟩⟩
      have eq : J (v 0) 1 = J (v 0) 2 := h1.trans h2.symm
      simp [eq]
    have h : fuel J V ≤ 0 := fuel_le (Or.inr (Or.inl ⟨rfl,v 0,hc.2.1 0 (by decide),looped⟩))
    omega
  · have hc' := shorten hc (by omega) h1 h2 hs
    have h : fuel J V ≤ g-2 := by
      apply fuel_le
      refine Or.inr (Or.inr ⟨fun i => v (omitOne i), fun i => e (i+1),?_⟩)
      rwa [show g-2+1 = g-1 by omega]
    omega

theorem step_types {k : ℕ} {V W : Finset ℕ} {I J : Inc} {c d : ℕ → ℕ}
    (h : step k V I c W J d) :
    (k = 0 ∧ W = V ∧ fuel J W < fuel I V) ∨ (k ≠ 0 ∧ W.card + 1 = V.card) := by
  rcases h with ⟨hk,rfl,hl,g,v,e,i0,il,ic,ic2,j0,j1,js,js',hc,hm,hd⟩ | ⟨hk,v,w,w',p1,p2,pa,pb,s,s',hv,hd⟩
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hJ,_⟩ := hd
    refine Or.inl ⟨hk,rfl,flip_bound hc hl hm ?_ ?_ ?_⟩
    · rw [hJ]
      simp
    · rw [hJ]
      simp
    · intro i hi hig
      have hg := hc.1
      have h0 : v i ≠ v 0 := fun hh => by
        have := hc.2.2.1 i 0 hig (by omega) hh
        omega
      have h1 : v i ≠ v 1 := fun hh => by
        have := hc.2.2.1 i 1 hig (by omega) hh
        omega
      rw [hJ]
      funext j
      simp [h0,h1]
  · have hW : W = V.erase v := by tauto
    have hpos := Finset.card_pos.mpr (show V.Nonempty from ⟨v,hv⟩)
    rw [hW,Finset.card_erase_of_mem hv]
    exact Or.inr ⟨by rcases hk with h | h <;> omega, by omega⟩

def tri (n : ℕ) := n*(n+1)/2

theorem tri_succ (n : ℕ) : tri (n+1) = tri n + n + 1 := by
  have h : (n+1)*(n+1+1) = n*(n+1)+2*(n+1) := by ring
  unfold tri
  rw [h,Nat.add_mul_div_left _ _ (by decide)]
  omega

theorem tri_prev {n : ℕ} (hn : 0 < n) : tri n = tri (n-1) + n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simpa only [Nat.succ_sub_one, Nat.succ_eq_add_one, Nat.add_assoc] using tri_succ m

theorem interval_bound (p : ℕ → ℕ) {a b : ℕ} (hab : a ≤ b)
    (drop : ∀ i, a ≤ i → i < b → p (i+1) < p i) : p b + (b-a) ≤ p a := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    have prev := ih (by omega) (fun i hi hj => drop i hi (by omega))
    have next := drop (a+d) (by omega) (by omega)
    rw [Nat.add_succ, Nat.succ_eq_add_one]
    omega

theorem run_bound {nb T : ℕ} (V : ℕ → Finset ℕ) (I : ℕ → Inc) (c : ℕ → ℕ → ℕ)
    (kd : ℕ → ℕ) (hnb : 2 ≤ nb) (h0 : V 0 = Finset.range nb)
    (hs : ∀ t, t < T → 2 ≤ (V t).card ∧
      step (kd t) (V t) (I t) (c t) (V (t+1)) (I (t+1)) (c (t+1))) :
    (∀ a b : ℕ, a ≤ b → b ≤ T → (∀ i, a ≤ i → i < b → kd i = 0) → b-a ≤ (V a).card-1) ∧
    ((Finset.range T).filter (fun t => kd t = 0 ∨ kd t = 2)).card ≤ nb*(nb+1)/2-1 := by
  let F := fun t => fuel (I t) (V t)
  let P := fun t => tri ((V t).card-1) + F t
  constructor
  · intro a b hab hb hz
    have imp := interval_bound F hab (fun i hi hj => by
      rcases step_types (hs i (by omega)).2 with h | h
      · exact h.2.2
      · exact False.elim (h.1 (hz i hi hj)))
    have cap : F a ≤ (V a).card-1 := fuel_bound _ _
    omega
  · have drop (t : ℕ) (ht : t < T) : P (t+1) < P t := by
      obtain ⟨size,mv⟩ := hs t ht
      rcases step_types mv with ⟨_,same,less⟩ | ⟨_,size'⟩
      · change tri _ + fuel _ _ < tri _ + fuel _ _
        rw [same] at less ⊢
        omega
      · have cap := fuel_bound (I (t+1)) (V (t+1))
        have eq : (V t).card-1 = (V (t+1)).card := by omega
        have hp := tri_prev (n := (V (t+1)).card) (by omega)
        change tri _ + fuel _ _ < tri _ + fuel _ _
        rw [eq]
        omega
    have bound := interval_bound P (a := 0) (b := T) (by omega) (fun i _ hi => drop i hi)
    have cap := fuel_bound (I 0) (V 0)
    have sz : (V 0).card = nb := by rw [h0,Finset.card_range]
    change tri _ + F 0 ≥ P T + (T-0) at bound
    change F 0 ≤ (V 0).card - 1 at cap
    rw [sz] at bound cap
    have counted := Finset.card_filter_le (Finset.range T) (fun t => kd t = 0 ∨ kd t = 2)
    rw [Finset.card_range] at counted
    change _ ≤ tri nb - 1
    have hp := tri_prev (n := nb) (by omega)
    omega

end PEqualNP.Outside.L_lib_25571

theorem PEqualNP.Outside.L_lib_25571 : ∀ (nb : ℕ) (inc0 : ℕ → ℕ → ℕ) (c0 : ℕ → ℕ),
  let four : (ℕ → ℕ → ℕ) → Finset ℕ → Prop := fun inc V =>
    ∀ j : ℕ, ((V ×ˢ Finset.range 4).filter (fun q => inc q.1 q.2 = j)).card = 0 ∨
      ((V ×ˢ Finset.range 4).filter (fun q => inc q.1 q.2 = j)).card = 2
  let conn : (ℕ → ℕ → ℕ) → Finset ℕ → Prop := fun inc V =>
    ∀ S : Finset ℕ, S ⊆ V → S.Nonempty →
      (∀ u ∈ S, ∀ v ∈ V, (∃ i : ℕ, i < 4 ∧ ∃ i' : ℕ, i' < 4 ∧ inc u i = inc v i') → v ∈ S) → S = V
  let loopB : (ℕ → ℕ → ℕ) → ℕ → Bool := fun inc v =>
    (List.range 4).any (fun i => (List.range 4).any (fun i' => i != i' && inc v i == inc v i'));
  let cyc : (ℕ → ℕ → ℕ) → Finset ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop := fun inc V g vs es =>
    2 ≤ g ∧ (∀ i : ℕ, i < g → vs i ∈ V) ∧
    (∀ i i' : ℕ, i < g → i' < g → vs i = vs i' → i = i') ∧
    (∀ i i' : ℕ, i < g → i' < g → es i = es i' → i = i') ∧
    (∀ i : ℕ, i < g → (∃ s : ℕ, s < 4 ∧ inc (vs i) s = es i) ∧ (∃ s : ℕ, s < 4 ∧ inc (vs ((i + 1) % g)) s = es i))
  let step : ℕ → Finset ℕ → (ℕ → ℕ → ℕ) → (ℕ → ℕ) → Finset ℕ → (ℕ → ℕ → ℕ) → (ℕ → ℕ) → Prop :=
    fun k V inc c V' inc' c' =>
      (k = 0 ∧ V' = V ∧ (∀ u ∈ V, loopB inc u = false) ∧
        ∃ (g : ℕ) (vs es : ℕ → ℕ) (i0 il ic ic2 j0 j1 js js' : ℕ),
          cyc inc V g vs es ∧ (∀ (g' : ℕ) (vs' es' : ℕ → ℕ), cyc inc V g' vs' es' → g ≤ g') ∧
          [i0, il, ic, ic2].Nodup ∧ i0 < 4 ∧ il < 4 ∧ ic < 4 ∧ ic2 < 4 ∧
          inc (vs 0) i0 = es 0 ∧ inc (vs 0) il = es (g - 1) ∧
          [j0, j1, js, js'].Nodup ∧ j0 < 4 ∧ j1 < 4 ∧ js < 4 ∧ js' < 4 ∧
          inc (vs 1) j0 = es 0 ∧ inc (vs 1) j1 = es 1 ∧
          inc' = (fun u s =>
            if u = vs 0 then [es 0, es (g - 1), es 1, inc (vs 0) ic2].getD s 0
            else if u = vs 1 then [es 0, inc (vs 0) ic, inc (vs 1) js, inc (vs 1) js'].getD s 0
            else inc u s) ∧
          c' = (fun u =>
            if u = vs 0 then (if loopB inc' (vs 0) = true then 0 else (c (vs 0) + c (vs 1)) % 2)
            else if u = vs 1 then (if loopB inc' (vs 0) = true then (c (vs 0) + c (vs 1)) % 2 else 0)
            else c u)) ∨
      ((k = 1 ∨ k = 2) ∧
        ∃ v w w' p1 p2 pa pb s s' : ℕ,
          v ∈ V ∧ loopB inc v = true ∧ (∀ u ∈ V, u < v → loopB inc u = false) ∧
          [p1, p2, pa, pb].Nodup ∧ p1 < 4 ∧ p2 < 4 ∧ pa < 4 ∧ pb < 4 ∧
          inc v p1 = inc v p2 ∧ inc v pa ≠ inc v pb ∧ inc v pa ≠ inc v p1 ∧ inc v pb ≠ inc v p1 ∧
          (k = 2 ↔ c v % 2 = 1) ∧
          w ∈ V ∧ w ≠ v ∧ s < 4 ∧ inc w s = inc v pa ∧
          w' ∈ V ∧ w' ≠ v ∧ s' < 4 ∧ inc w' s' = inc v pb ∧
          V' = V.erase v ∧
          inc' = (fun u q => if u = w' ∧ q = s' then inc v pa else inc u q) ∧
          c' = (fun u => if k = 2 ∧ u = w then (c w + 1) % 2 else if u = v then 0 else c u));
  2 ≤ nb → four inc0 (Finset.range nb) → conn inc0 (Finset.range nb) → (∀ v : ℕ, c0 v ≤ 1) →
  ∀ (T : ℕ) (V : ℕ → Finset ℕ) (inc : ℕ → ℕ → ℕ → ℕ) (c : ℕ → ℕ → ℕ) (kd : ℕ → ℕ),
    V 0 = Finset.range nb → inc 0 = inc0 → c 0 = c0 →
    (∀ t : ℕ, t < T → 2 ≤ (V t).card ∧ step (kd t) (V t) (inc t) (c t) (V (t + 1)) (inc (t + 1)) (c (t + 1))) →
    (∀ t1 t2 : ℕ, t1 ≤ t2 → t2 ≤ T → (∀ t : ℕ, t1 ≤ t → t < t2 → kd t = 0) → t2 - t1 ≤ (V t1).card - 1) ∧
    ((Finset.range T).filter (fun t => kd t = 0 ∨ kd t = 2)).card ≤ nb * (nb + 1) / 2 - 1 := by
  intro nb inc0 c0 four conn loopB cyc step hn _ _ _ T V inc c kd h0 _ _ hs
  exact L_lib_25571.run_bound V inc c kd hn h0 hs
