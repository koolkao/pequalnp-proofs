import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1793_aux

abbrev Mask (p : Nat) := Finset (Fin p)
abbrev Panel (p N : Nat) := Fin N → Mask p

def layer (p a : Nat) := (Finset.univ : Mask p).powersetCard a

def occ {p N : Nat} (S : Panel p N) (A : Mask p) :=
  (Finset.univ.filter fun i => A ⊆ S i).card

theorem memLayer {p a} (A : Mask p) : A ∈ layer p a ↔ A.card = a := by simp [layer]

theorem sizeLayer (p a) : (layer p a).card = p.choose a := by simp [layer]

theorem total {p N} (S : Panel p N) (a : Nat) :
    ∑ A ∈ layer p a, occ S A = ∑ i, (S i).card.choose a := by
  simp only [occ, Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_boole]
  have he : (layer p a).filter (fun A => A ⊆ S i) = (S i).powersetCard a := by
    ext A
    simp [layer,Finset.mem_powersetCard,and_comm]
  simp [he,Finset.card_powersetCard]

theorem step {p N k} (S : Panel p N) (hk : ∀ i, (S i).card = k) (A : Mask p) :
    ∑ j ∈ Finset.univ \ A, occ S (insert j A) = (k-A.card)*occ S A := by
  simp only [occ, Finset.card_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_boole]
  by_cases h : A ⊆ S i
  · simp only [h,↓reduceIte,mul_one]
    have he : (Finset.univ \ A).filter (fun j => insert j A ⊆ S i) = S i \ A := by
      ext j
      simp [Finset.insert_subset_iff,h,and_comm]
    simp [he,Finset.card_sdiff_of_subset h,hk]
  · simp [Finset.insert_subset_iff,h]

theorem uniform {p N k t v} (S : Panel p N) (hk : ∀ i, (S i).card = k) (ht : t ≤ k)
    (hv : ∀ A, A.card = t → occ S A = v) (a : Nat) (ha : a ≤ t) :
    ∃ u, ∀ A : Mask p, A.card = a → occ S A = u := by
  by_cases he : a = t
  · exact ⟨v,he ▸ hv⟩
  obtain ⟨w,hw⟩ := uniform S hk ht hv (a+1) (by omega)
  refine ⟨(p-a)*w/(k-a),?_⟩
  intro A hA
  have h := step S hk A
  have hs := Finset.sum_eq_card_nsmul (s := Finset.univ \ A) (b := w)
    (f := fun j => occ S (insert j A)) (fun j hj => hw _ (by
      rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hj).2,hA]))
  rw [hs,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,hA] at h
  exact (Nat.div_eq_of_eq_mul_right (by omega) h).symm
termination_by t-a

theorem chainMin (v : Nat → ℚ) (t : Nat) (h : ∀ a b, a ≤ b → b < t →
    v b ≤ v (b+1) → v a ≤ v (a+1)) (j : Nat) (hj : j ≤ t) :
    min (v 0) (v t) ≤ v j := by
  by_cases hr : ∀ a < j, v a ≤ v (a+1)
  · apply (min_le_left _ _).trans
    induction j with
    | zero => rfl
    | succ j ih => exact (ih (by omega) (fun a ha => hr a (by omega))).trans (hr j (by omega))
  · push Not at hr
    obtain ⟨a,ha,hd⟩ := hr
    have hb (b) (hl : j ≤ b) (hu : b < t) : v (b+1) ≤ v b := by
      by_contra! hn
      exact hd.not_ge (h a b (by omega) hu hn.le)
    apply (min_le_right _ _).trans
    have H (b) (low : j ≤ b) (high : b ≤ t) : v b ≤ v j := by
      induction b,low using Nat.le_induction with
      | base => rfl
      | succ b low ih => exact (hb b low (by omega)).trans (ih (by omega))
    exact H t hj le_rfl

theorem shape {p k t g : Nat} (hp : k ≤ p) (ht : t ≤ k) (u : Nat → Nat)
    (pos : ∀ a ≤ t, g < u a) (dec : ∀ a b, a ≤ b → b ≤ t → u b ≤ u a)
    (rec : ∀ a < t, (p-a)*u (a+1) = (k-a)*u a) (j) (hj : j ≤ t) :
    min (u 0-g) (2^t*(u t-g)) ≤ 2^j*(u j-g) := by
  let v := fun a : Nat => (2:ℚ)^a*((u a:ℚ)-g)
  have eqv (a) (ha : a ≤ t) : v a = ((2^a*(u a-g) : Nat) : ℚ) := by
    simp [v,Nat.cast_sub (pos a ha).le]
  have slope (a) (ha : a < t) : v a ≤ v (a+1) ↔
      1 + (g:ℚ)/u a ≤ 2*((k:ℚ)-a)/((p:ℚ)-a) := by
    have hp' : (0:ℚ) < (p:ℚ)-a := by exact sub_pos.mpr (by exact_mod_cast (show a < p by omega))
    have hu' : (0:ℚ) < u a := by exact_mod_cast Nat.zero_lt_of_lt (pos a (by omega))
    have rr : ((p:ℚ)-a)*(u (a+1):ℚ) = ((k:ℚ)-a)*(u a:ℚ) := by
      have he := congrArg (Nat.cast : ℕ → ℚ) (rec a ha)
      simpa only [Nat.cast_mul,Nat.cast_sub (show a ≤ p by omega),Nat.cast_sub (show a ≤ k by omega)] using he
    rw [le_div_iff₀ hp']
    simp only [v,pow_succ]
    rw [mul_assoc, mul_le_mul_iff_right₀ (by positivity : (0:ℚ) < 2^a)]
    constructor <;> intro he
    · have H := mul_le_mul_of_nonneg_left he hp'.le
      apply (le_of_mul_le_mul_right _ hu')
      field_simp
      nlinarith [rr]
    · have H := mul_le_mul_of_nonneg_right he hu'.le
      field_simp at H
      nlinarith [rr]
  have mon (a b : Nat) (hab : a ≤ b) (hb : b < t) (hv : v b ≤ v (b+1)) : v a ≤ v (a+1) := by
    apply (slope a (by omega)).mpr
    have pb : (0:ℚ) < (p:ℚ)-b := sub_pos.mpr (by exact_mod_cast (show b < p by omega))
    have pa : (0:ℚ) < (p:ℚ)-a := sub_pos.mpr (by exact_mod_cast (show a < p by omega))
    have ub : (0:ℚ) < u b := by exact_mod_cast (show 0 < u b by have := pos b hb.le; omega)
    calc
      _ ≤ 1 + (g:ℚ)/u b := by
        gcongr
        exact_mod_cast dec a b hab hb.le
      _ ≤ _ := (slope b hb).mp hv
      _ ≤ _ := by
        apply (div_le_div_iff₀ pb pa).mpr
        have h1 : (0:ℚ) ≤ (p:ℚ)-k := sub_nonneg.mpr (by exact_mod_cast hp)
        have h2 : (0:ℚ) ≤ (b:ℚ)-a := sub_nonneg.mpr (by exact_mod_cast hab)
        nlinarith [mul_nonneg h1 h2]
  have hres := chainMin v t mon j hj
  rw [eqv 0 (by omega),eqv t le_rfl,eqv j hj] at hres
  simp only [pow_zero,one_mul] at hres
  exact_mod_cast hres

theorem chooseRep {p} (a : Nat) (ha : a ≤ p) : ∃ A : Mask p, A.card = a := by
  obtain ⟨A,hA⟩ := Finset.card_pos.mp (show 0 < (layer p a).card by
    rw [sizeLayer]; exact Nat.choose_pos ha)
  exact ⟨A,(memLayer A).mp hA⟩

theorem balancedBound {p N k t avg g : Nat} (hp : k ≤ p) (ht : t ≤ k)
    (S : Panel p N) (hk : ∀ i, (S i).card = k) (hv : ∀ A : Mask p, A.card = t → occ S A = avg)
    (A : Mask p) (hA : A.card ≤ t) :
    min (N-g) (2^t*(avg-g)) ≤ 2^A.card*(occ S A-g) := by
  classical
  by_cases hg : g < avg
  · let u := fun a => if ha : a ≤ t then (uniform S hk ht hv a ha).choose else 0
    have hu (B : Mask p) (hB : B.card ≤ t) : occ S B = u B.card := by
      simp only [u,dite_eq_left hB]
      exact (uniform S hk ht hv _ hB).choose_spec B rfl
    have h0 : u 0 = N := by simpa [occ] using (hu ∅ (by simp)).symm
    obtain ⟨T,hT⟩ := chooseRep t (by omega : t ≤ p)
    have ht' : u t = avg := by simpa [hT,hv T hT] using (hu T (by omega)).symm
    have recurrence (a) (ha : a < t) : (p-a)*u (a+1) = (k-a)*u a := by
      obtain ⟨B,hB⟩ := chooseRep a (by omega : a ≤ p)
      have hs := Finset.sum_eq_card_nsmul (s := Finset.univ \ B) (b := u (a+1))
        (f := fun j => occ S (insert j B)) (fun j hj => by
          have hm : (insert j B).card = a+1 := by
            rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hj).2,hB]
          simpa [hm] using hu (insert j B) (by omega))
      rw [step S hk, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, hu B (by omega),hB] at hs
      exact hs.symm
    have dec (a b) (hab : a ≤ b) (hb : b ≤ t) : u b ≤ u a := by
      induction b,hab using Nat.le_induction with
      | base => rfl
      | succ b hab ih =>
        have hr := recurrence b (by omega)
        have hpos : 0 < p-b := by omega
        have hh : (k-b)*u b ≤ (p-b)*u b := Nat.mul_le_mul_right _ (by omega)
        exact (Nat.le_of_mul_le_mul_left (hr.trans_le hh) hpos).trans (ih (by omega))
    have h := shape (g := g) hp ht u (fun a ha => by have := dec a t ha le_rfl; omega)
      dec recurrence A.card hA
    simpa only [h0,ht',hu A hA] using h
  · simp [Nat.sub_eq_zero_of_le (by omega : avg ≤ g)]

theorem makePanel {p k t N : Nat} (hk : k ≤ p) (ht : t ≤ k) (hd : p.choose k ∣ N) :
    ∃ S : Panel p N, (∀ i, (S i).card = k) ∧
      ∀ A : Mask p, A.card = t → occ S A = (N*k.choose t)/(p.choose t) := by
  classical
  obtain ⟨q,hq⟩ := hd
  let D := layer p k
  let e : Fin N ≃ D × Fin q := Fintype.equivOfCardEq (by simp [D,sizeLayer,hq])
  let S : Panel p N := fun i => (e i).1.val
  have hS (i) : (S i).card = k := (memLayer _).mp (e i).1.property
  have hu (A : Mask p) (ha : A.card = k) : occ S A = q := by
    let B : D := ⟨A, (memLayer _).mpr ha⟩
    have he (i) : A ⊆ S i ↔ (e i).1 = B := by
      constructor
      · intro h
        apply Subtype.ext
        exact (Finset.eq_of_subset_of_card_le h (by simp [ha,hS])).symm
      · intro h
        exact (show S i = A from congrArg Subtype.val h).ge
    simp only [occ,Finset.card_filter,he]
    rw [← e.symm.sum_comp,Fintype.sum_prod_type]
    simp
  obtain ⟨w,hw⟩ := uniform S hS (le_refl k) hu t ht
  have eqn := total S t
  rw [Finset.sum_eq_card_nsmul (b := w) (fun A ha => hw A ((memLayer A).mp ha)),
    sizeLayer] at eqn
  simp [hS] at eqn
  refine ⟨S,hS,fun A ha => (hw A ha).trans ?_⟩
  exact (Nat.div_eq_of_eq_mul_right (Nat.choose_pos (ht.trans hk)) eqn.symm).symm

theorem strictChoose {n k t : Nat} (ht : 0 < t) (htk : t ≤ k) (hn : n < k) :
    n.choose t < k.choose t := by
  by_cases hnt : n < t
  · rw [Nat.choose_eq_zero_of_lt hnt]
    exact Nat.choose_pos htk
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    apply lt_of_lt_of_le _ (Nat.choose_le_choose _ (show n+1 ≤ k by omega))
    rw [Nat.choose_succ_succ]
    have := Nat.choose_pos (show t ≤ n by omega)
    omega

def bound {p N : Nat} (S : Panel p N) (t g d : Nat) :=
  ∀ A : Mask p, A.card ≤ t → d ≤ 2^A.card*(occ S A-g)

theorem solve {p k t N g : Nat} (ht : 0 < t) (htk : t ≤ k) (hkp : k ≤ p) :
    let avg := (N*k.choose t)/(p.choose t)
    let ceil := min (N-g) (2^t*(avg-g))
    let bal := fun (S : Panel p N) => (∀ i, (S i).card = k) ∧
      ∀ A : Mask p, A.card = t → occ S A = avg
    (∀ S : Panel p N, (∀ i, (S i).card ≤ k) → ∀ d, bound S t g d → d ≤ ceil) ∧
    (∀ S : Panel p N, bal S → bound S t g ceil) ∧
    ((p.choose t ∣ N*k.choose t) → g < avg → 2^t*(avg-g) ≤ N-g →
      ∀ S : Panel p N, (∀ i, (S i).card ≤ k) → (bound S t g ceil ↔ bal S)) ∧
    ((p.choose k ∣ N) → ∃ S : Panel p N, bal S ∧ bound S t g ceil) := by
  classical
  dsimp only
  let avg := (N*k.choose t)/(p.choose t)
  have hp := Nat.choose_pos (htk.trans hkp)
  have htot (S : Panel p N) (hS : ∀ i, (S i).card ≤ k) :
      ∑ A ∈ layer p t, occ S A ≤ N*k.choose t := by
    rw [total]
    simpa using (Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => Nat.choose_le_choose t (hS i)))
  have hb (S : Panel p N) (h : (∀ i, (S i).card = k) ∧
      ∀ A : Mask p, A.card = t → occ S A = avg) :=
    balancedBound (g := g) hkp htk S h.1 h.2
  refine ⟨?_,hb,?_,?_⟩
  · intro S hS d hd
    apply le_min
    · simpa [occ] using hd ∅ (by simp)
    · have ex : ∃ A ∈ layer p t, occ S A ≤ avg := by
        by_contra! hn
        change ∀ A ∈ layer p t, avg+1 ≤ occ S A at hn
        have he := Finset.sum_le_sum hn
        simp [sizeLayer] at he
        have h' := (Nat.le_div_iff_mul_le hp).mpr
          (show (avg+1)*p.choose t ≤ N*k.choose t by
            rw [Nat.mul_comm]; exact he.trans (htot S hS))
        omega
      obtain ⟨A,hA,ha⟩ := ex
      have he := (memLayer A).mp hA
      exact (he ▸ hd A he.le).trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right ha g))
  · intro hdiv hg hmin S hS
    refine ⟨?_,hb S⟩
    intro hd
    have eqn := Nat.mul_div_cancel' hdiv
    change p.choose t * avg = _ at eqn
    have hlo (A) (ha : A ∈ layer p t) : avg ≤ occ S A := by
      have he := (memLayer A).mp ha
      have hh := hd A he.le
      rw [he,min_eq_right hmin] at hh
      have := Nat.le_of_mul_le_mul_left hh (by positivity)
      omega
    have heq : ∑ A ∈ layer p t, occ S A = N*k.choose t := by
      apply le_antisymm (htot _ hS)
      simpa [sizeLayer,eqn] using Finset.sum_le_sum hlo
    constructor
    · intro i
      by_contra! h
      have hl := Finset.sum_lt_sum (s := Finset.univ)
        (fun j _ => Nat.choose_le_choose t (hS j))
        ⟨i,Finset.mem_univ _,strictChoose ht htk (lt_of_le_of_ne (hS i) h)⟩
      rw [← total] at hl
      simp [heq] at hl
    · intro A ha
      have hm := (memLayer A).mpr ha
      apply le_antisymm _ (hlo A hm)
      by_contra! hn
      have hl := Finset.sum_lt_sum hlo ⟨A,hm,hn⟩
      simp [sizeLayer,eqn,heq] at hl
  · intro hd
    obtain ⟨S,hk,hu⟩ := makePanel hkp htk hd
    exact ⟨S,⟨hk,hu⟩,hb S ⟨hk,hu⟩⟩

end PEqualNP.Outside.L_lib_1793_aux

theorem PEqualNP.Outside.L_lib_1793 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (p k t N g : Nat), 0 < t → t ≤ k → k ≤ p →
let Mask := Finset (Fin p)
let Panel := Fin N → Mask
let cap := fun (S : Panel) => ∀ i, (S i).card ≤ k
let occurs := fun (S : Panel) (A : Mask) => (Finset.univ.filter (fun i => A ⊆ S i)).card
let protects := fun (S : Panel) (d : Nat) =>
  ∀ A : Mask, A.card ≤ t → d ≤ 2^A.card * (occurs S A - g)
let avg := (N * Nat.choose k t) / Nat.choose p t
let ceiling := min (N-g) (2^t * (avg-g))
let balanced := fun (S : Panel) =>
  (∀ i, (S i).card = k) ∧ ∀ A : Mask, A.card = t → occurs S A = avg
(∀ S : Panel, cap S → ∀ d : Nat, protects S d → d ≤ ceiling) ∧
(∀ S : Panel, balanced S → protects S ceiling) ∧
((Nat.choose p t ∣ N * Nat.choose k t) → g < avg →
  2^t * (avg-g) ≤ N-g → ∀ S : Panel, cap S → (protects S ceiling ↔ balanced S)) ∧
((Nat.choose p k ∣ N) → ∃ S : Panel, balanced S ∧ protects S ceiling) := by
  classical
  dsimp only
  intro p k t N g ht htk hkp
  have h := PEqualNP.Outside.L_lib_1793_aux.solve (N := N) (g := g) ht htk hkp
  unfold PEqualNP.Outside.L_lib_1793_aux.bound PEqualNP.Outside.L_lib_1793_aux.occ at h
  convert! h using 1 <;> congr!
