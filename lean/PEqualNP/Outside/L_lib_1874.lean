import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1874_aux

theorem unique_exp (u v : ℚ) (hu : 0 < u) (hv : 0 < v) (m n : Nat)
    (h : u * 2^n = v * 2^m) (y : ℚ)
    (hl : 5/7*u ≤ y) (hr : y ≤ 7/5*u) :
    ∃! k : Int, 5/7*v*(2:ℚ)^k ≤ y ∧ y ≤ 7/5*v*(2:ℚ)^k := by
  let k : Int := (m : Int)-n
  have eq : u = v*(2:ℚ)^k := by
    dsimp [k]
    rw [zpow_sub₀ (by norm_num : (2:ℚ) ≠ 0)]
    simp only [zpow_natCast]
    field_simp
    linarith
  rw [eq] at hl hr
  refine ⟨k,⟨by linarith,by linarith⟩,?_⟩
  intro l hll
  have mono (a b : Int) (hab : a < b) : 2*(v*(2:ℚ)^a) ≤ v*(2:ℚ)^b := by
    have he : (2:ℚ)^(a+1) ≤ 2^b := zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [zpow_add₀ (by norm_num : (2:ℚ) ≠ 0),zpow_one] at he
    linarith [mul_le_mul_of_nonneg_left he hv.le]
  rcases lt_trichotomy l k with hlt | he | hgt
  · have hp : 0 < v*(2:ℚ)^l := mul_pos hv (zpow_pos (by norm_num) _)
    linarith [mono l k hlt,hll.2]
  · exact he
  · have hp : 0 < v*(2:ℚ)^k := mul_pos hv (zpow_pos (by norm_num) _)
    linarith [mono k l hgt,hll.1]

section
variable [dec : ∀ P : Prop, Decidable P]

abbrev V (p : Nat) := Fin p
abbrev Mask (p : Nat) := Finset (V p)
abbrev Edge (p : Nat) := V p × V p

def wt {p} (e : Edge p) (X : Mask p) : Nat := if e.1 ∈ X ↔ e.2 ∈ X then 4 else 2
def mix {p} (C X Y : Mask p) := (X ∩ C) ∪ (Y \ C)
abbrev inner {p} (C : Mask p) (v : V p) (e : Edge p) := e.1 ∈ C.erase v ∨ e.2 ∈ C.erase v
def nbr {p} (v : V p) (e : Edge p) := if e.1 = v then e.2 else e.1
abbrev border {p} (B : Mask p) (v : V p) (e : Edge p) := (e.1 = v ∨ e.2 = v) ∧ nbr v e ∈ B
def canon {p} (v u : V p) := if v < u then (v,u) else (u,v)

theorem boundary_count {p} (v : V p) (F : Finset (Edge p)) (B : Mask p)
    (order : ∀ e ∈ F, e.1 < e.2) (pick : V p → Prop) [DecidablePred pick] :
    (F.filter (fun e => border B v e ∧ pick (nbr v e))).card =
    ((B.filter (fun u => (u,v) ∈ F ∨ (v,u) ∈ F)).filter pick).card := by
  classical
  let U := F.filter (fun e => border B v e ∧ pick (nbr v e))
  have inv (e) (he : e ∈ U) : canon v (nbr v e) = e := by
    obtain ⟨hf,⟨ha,_⟩,_⟩ := Finset.mem_filter.mp he
    have ho := order _ hf
    rcases e with ⟨l,r⟩
    change l = v ∨ r = v at ha
    rcases ha with rfl | rfl
    · simp [canon,nbr,ho]
    · simp [canon,nbr,ne_of_lt ho,not_lt_of_ge ho.le]
  have him : U.image (nbr v) = (B.filter (fun u => (u,v) ∈ F ∨ (v,u) ∈ F)).filter pick := by
    ext u
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨e,he,rfl⟩
      obtain ⟨hf,⟨_,hb⟩,hp⟩ := Finset.mem_filter.mp he
      have hh : canon v (nbr v e) ∈ F := by rw [inv e he]; exact hf
      unfold canon at hh
      split at hh <;> tauto
    · rintro ⟨⟨hb,hu⟩,hp⟩
      rcases hu with hu | hu
      · have hne := (order _ hu).ne
        exact ⟨(u,v),Finset.mem_filter.mpr ⟨hu,by simp [border,nbr,hne,hb,hp]⟩,by simp [nbr,hne]⟩
      · exact ⟨(v,u),Finset.mem_filter.mpr ⟨hu,by simp [border,nbr,hb,hp]⟩,by simp [nbr]⟩
  rw [← him,Finset.card_image_of_injOn]
  intro x hx y hy he
  rw [← inv x hx, ← inv y hy,he]

theorem wt_congr {p} (e : Edge p) {X Y : Mask p}
    (h : e.1 ∈ X ↔ e.1 ∈ Y) (k : e.2 ∈ X ↔ e.2 ∈ Y) : wt e X = wt e Y := by
  simp only [wt,h,k]

theorem local_eq {p} (C B S X Y : Mask p) (v : V p) (e : Edge p)
    (hv : v ∈ C) (hd : Disjoint C B) (he : e.1 < e.2)
    (hc : (e.1 ∈ C → e.2 ∈ C ∪ B) ∧ (e.2 ∈ C → e.1 ∈ C ∪ B))
    (hx : X ∩ B = S) (hy : Y ∩ B = S) (vx : v ∈ X) (vy : v ∉ Y) :
    wt e X * (if inner C v e then wt e Y else 1) * (if border B v e ∧ nbr v e ∉ S then 2 else 1) =
    wt e (mix C Y X) * (if inner C v e then wt e (mix C X Y) else 1) * (if border B v e ∧ nbr v e ∈ S then 2 else 1) := by
  have bc (u) (hu : u ∈ B) : u ∉ C := fun h => Finset.disjoint_left.mp hd h hu
  have xb (u) (hu : u ∈ B) : u ∈ X ↔ u ∈ S := by rw [← hx]; simp [hu]
  have yb (u) (hu : u ∈ B) : u ∈ Y ↔ u ∈ S := by rw [← hy]; simp [hu]
  have imin (u) (hu : u ∈ C ∪ B) : (u ∈ mix C Y X ↔ u ∈ Y) ∧ (u ∈ mix C X Y ↔ u ∈ X) := by
    rcases Finset.mem_union.mp hu with h | h
    · simp [mix,h]
    · simp [mix,bc _ h,xb _ h,yb _ h]
  by_cases h : inner C v e
  · have hc' : e.1 ∈ C ∪ B ∧ e.2 ∈ C ∪ B := by
      rcases h with hh | hh
      · have hh' := (Finset.mem_erase.mp hh).2
        exact ⟨Finset.mem_union_left _ hh',hc.1 hh'⟩
      · have hh' := (Finset.mem_erase.mp hh).2
        exact ⟨hc.2 hh',Finset.mem_union_left _ hh'⟩
    have hnb : ¬ border B v e := by
      rintro ⟨hve,hn⟩
      rcases e with ⟨l,r⟩
      change l = v ∨ r = v at hve
      rcases hve with rfl | rfl
      · simp_all [inner,nbr,Finset.mem_erase,Finset.disjoint_left]
      · simp_all [inner,nbr,Finset.mem_erase,Finset.disjoint_left,ne_of_lt he]
    simp [h,hnb,wt_congr e (imin _ hc'.1).1 (imin _ hc'.2).1,
      wt_congr e (imin _ hc'.1).2 (imin _ hc'.2).2,mul_comm]
  · simp only [ite_eq_right h, mul_one]
    by_cases hb : border B v e
    · obtain ⟨heq,hn⟩ := hb
      rcases e with ⟨l,r⟩
      change l = v ∨ r = v at heq
      rcases heq with rfl | rfl
      · have hrb : r ∈ B := by simpa [nbr] using hn
        by_cases hs : r ∈ S <;> simp_all [nbr,wt,mix,border]
      · have hn' : l ∈ B := by simpa [nbr,ne_of_lt he] using hn
        by_cases hs : l ∈ S <;> simp_all [nbr,wt,mix,border,ne_of_lt he]
    · have outside : e.1 ∉ C ∧ e.2 ∉ C := by
        have aux : e.1 ∉ C.erase v ∧ e.2 ∉ C.erase v := not_or.mp h
        have ne := he.ne
        simp only [Finset.mem_erase,not_and] at aux
        rcases e with ⟨l,r⟩
        simp only [Finset.mem_union] at hc
        change ¬ ((l = v ∨ r = v) ∧ (if l = v then r else l) ∈ B) at hb
        by_cases hl : l = v <;> by_cases hr : r = v <;> simp_all
      simp [hb,wt,mix,outside.1,outside.2]

def mass {p} (M F : Finset (Edge p)) (X : Mask p) := 3^(M.card-F.card) * F.prod (fun e => wt e X)

def cells {p} (B S : Mask p) (v : V p) (b : Bool) :=
  Finset.univ.filter (fun X : Mask p => X ∩ B = S ∧ (v ∈ X ↔ b = true))

def cell {p} (M F : Finset (Edge p)) (B S : Mask p) (v : V p) (b : Bool) :=
  (cells B S v b).sum (mass M F)

theorem allpos {p} (M F : Finset (Edge p)) (B S C : Mask p) (v : V p)
    (hv : v ∈ C) (hd : Disjoint C B) (ss : S ⊆ B) (b : Bool) : 0 < cell M F B S v b := by
  have hvb := Finset.disjoint_left.mp hd hv
  have hvs : v ∉ S := fun h => hvb (ss h)
  have non : (cells B S v b).Nonempty := by
    cases b
    · exact ⟨S,by simp [cells,Finset.inter_eq_left.mpr ss,hvs]⟩
    · refine ⟨insert v S,?_⟩
      simp [cells,Finset.insert_inter_of_notMem hvb,Finset.inter_eq_left.mpr ss]
  apply Finset.sum_pos _ non
  intro X hX
  apply Nat.mul_pos (by positivity)
  apply Finset.prod_pos
  intro e he
  unfold wt
  split <;> norm_num

theorem pair_eq {p} (M F : Finset (Edge p)) (C B S : Mask p) (v : V p) (X Y : Mask p)
    (order : ∀ e ∈ F, e.1 < e.2) (hv : v ∈ C) (hd : Disjoint C B)
    (hc : ∀ e ∈ F,(e.1 ∈ C → e.2 ∈ C ∪ B) ∧ (e.2 ∈ C → e.1 ∈ C ∪ B))
    (hx : X ∈ cells B S v true) (hy : Y ∈ cells B S v false) :
    let R := F.filter (inner C v)
    let N := B.filter (fun u => (u,v) ∈ F ∨ (v,u) ∈ F)
    mass M F X * mass M R Y * 2^(N \ S).card =
      mass M F (mix C Y X) * mass M R (mix C X Y) * 2^(N ∩ S).card := by
  dsimp only
  have hx' : X ∩ B = S ∧ v ∈ X := by simpa [cells] using hx
  have hy' : Y ∩ B = S ∧ v ∉ Y := by simpa [cells] using hy
  have loc := Finset.prod_congr (s₁ := F) rfl (fun e he =>
    local_eq C B S X Y v e hv hd (order _ he) (hc _ he) hx'.1 hy'.1 hx'.2 hy'.2)
  simp only [Finset.prod_mul_distrib] at loc
  have out := boundary_count v F B order (fun u => u ∉ S)
  have ins := boundary_count v F B order (fun u => u ∈ S)
  let N := B.filter (fun u => (u,v) ∈ F ∨ (v,u) ∈ F)
  have ho : N.filter (fun u => u ∉ S) = N \ S := by ext; simp
  have hi : N.filter (fun u => u ∈ S) = N ∩ S := by ext; simp
  rw [ho] at out
  rw [hi] at ins
  simp only [← Finset.prod_filter,Finset.prod_const,out,ins] at loc
  unfold mass
  linear_combination (norm := ring1) (3^(M.card-F.card) * 3^(M.card-(F.filter (inner C v)).card)) * loc

theorem mix_cells {p} (C B S : Mask p) (v : V p) (hv : v ∈ C) (hd : Disjoint C B)
    (X Y : Mask p) (a b : Bool) (hx : X ∈ cells B S v a) (hy : Y ∈ cells B S v b) :
    mix C X Y ∈ cells B S v a := by
  obtain ⟨_,hxa⟩ := (Finset.mem_filter.mp hx).2
  obtain ⟨hyb,_⟩ := (Finset.mem_filter.mp hy).2
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_,by simpa [mix,hv] using hxa⟩
  rw [← hyb]
  ext u
  by_cases h : u ∈ B
  · have hn : u ∉ C := fun hc => Finset.disjoint_left.mp hd hc h
    simp [mix,h,hn]
  · simp [h]

theorem remix {p} (C X Y : Mask p) : mix C (mix C X Y) (mix C Y X) = X := by
  ext u
  by_cases h : u ∈ C <;> simp [mix,h]

theorem cell_eq {p} (M F : Finset (Edge p)) (C B S : Mask p) (v : V p)
    (order : ∀ e ∈ F, e.1 < e.2) (hv : v ∈ C) (hd : Disjoint C B)
    (hc : ∀ e ∈ F,(e.1 ∈ C → e.2 ∈ C ∪ B) ∧ (e.2 ∈ C → e.1 ∈ C ∪ B)) :
    let R := F.filter (inner C v)
    let N := B.filter (fun u => (u,v) ∈ F ∨ (v,u) ∈ F)
    cell M F B S v true * cell M R B S v false * 2^(N \ S).card =
      cell M F B S v false * cell M R B S v true * 2^(N ∩ S).card := by
  intro R N
  let A := cells B S v true
  let D := cells B S v false
  have expand (a b : Bool) (k : Nat) : cell M F B S v a * cell M R B S v b * k =
      ∑ z ∈ (cells B S v a) ×ˢ (cells B S v b), mass M F z.1 * mass M R z.2 * k := by
    rw [Finset.sum_product]
    simp [cell,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [expand,expand]
  let sw (z : Mask p × Mask p) := (mix C z.2 z.1, mix C z.1 z.2)
  apply Finset.sum_bij' (fun z _ => sw z) (fun z _ => sw z)
  · intro z hz
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hz
    exact Finset.mem_product.mpr ⟨mix_cells C B S v hv hd _ _ _ _ hy hx,mix_cells C B S v hv hd _ _ _ _ hx hy⟩
  · intro z hz
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hz
    exact Finset.mem_product.mpr ⟨mix_cells C B S v hv hd _ _ _ _ hy hx,mix_cells C B S v hv hd _ _ _ _ hx hy⟩
  · intro z hz
    simp [sw,remix]
  · intro z hz
    simp [sw,remix]
  · intro z hz
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hz
    exact pair_eq M F C B S v _ _ order hv hd hc hx hy

end

end PEqualNP.Outside.L_lib_1874_aux

theorem PEqualNP.Outside.L_lib_1874 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ p : Nat,
let V := Fin p
let Edge := V × V
let Mask := Finset V
let edges := (Finset.univ : Finset Edge).filter (fun e => e.1 < e.2)
∀ M ⊆ edges, ∀ F ⊆ M, ∀ (v : V) (C B S : Mask),
v ∈ C → Disjoint C B → S ⊆ B →
(∀ e ∈ M, (e.1 ∈ C → e.2 ∈ C ∪ B) ∧ (e.2 ∈ C → e.1 ∈ C ∪ B)) →
let mass : Finset Edge → Mask → Nat := fun T X =>
  3^(M.card-T.card) * T.prod (fun e => if (e.1 ∈ X ↔ e.2 ∈ X) then 4 else 2)
let cell : Finset Edge → Bool → Nat := fun T b =>
  (Finset.univ.filter (fun X : Mask => X ∩ B = S ∧ (v ∈ X ↔ b = true))).sum (mass T)
let R := F.filter (fun e => e.1 ∈ C.erase v ∨ e.2 ∈ C.erase v)
let N := B.filter (fun u => (u,v) ∈ F ∨ (v,u) ∈ F)
let odds : Finset Edge → ℚ := fun T => (cell T true : ℚ) / (cell T false : ℚ)
(∀ T ⊆ M, 0 < cell T false ∧ 0 < cell T true) ∧
cell F true * cell R false * 2^(N \ S).card =
  cell F false * cell R true * 2^(N ∩ S).card ∧
(∀ y : ℚ, (5 : ℚ)/7 * odds F ≤ y → y ≤ (7 : ℚ)/5 * odds F →
  ∃! k : Int, (5 : ℚ)/7 * odds R * (2 : ℚ)^k ≤ y ∧
    y ≤ (7 : ℚ)/5 * odds R * (2 : ℚ)^k) := by
  let _ : ∀ P : Prop, Decidable P := Classical.propDecidable
  dsimp only
  intro p M hM F hF v C B S hv hd ss hc
  let R := F.filter (PEqualNP.Outside.L_lib_1874_aux.inner C v)
  let N := B.filter (fun u => (u,v) ∈ F ∨ (v,u) ∈ F)
  let cell (T : Finset (Fin p × Fin p)) := PEqualNP.Outside.L_lib_1874_aux.cell M T B S v
  change (∀ T ⊆ M, 0 < cell T false ∧ 0 < cell T true) ∧
    cell F true * cell R false * 2^(N \ S).card = cell F false * cell R true * 2^(N ∩ S).card ∧ _
  have pos (T) (b) : 0 < cell T b := PEqualNP.Outside.L_lib_1874_aux.allpos M T B S C v hv hd ss b
  have eq := PEqualNP.Outside.L_lib_1874_aux.cell_eq M F C B S v (fun e he => (Finset.mem_filter.mp (hM (hF he))).2) hv hd (fun e he => hc e (hF he))
  refine ⟨fun T _ => ⟨pos T false,pos T true⟩,eq,?_⟩
  let u := (cell F true : ℚ)/(cell F false : ℚ)
  let z := (cell R true : ℚ)/(cell R false : ℚ)
  change ∀ y : ℚ, 5/7*u ≤ y → y ≤ 7/5*u → ∃! k : Int, 5/7*z*(2:ℚ)^k ≤ y ∧ y ≤ 7/5*z*(2:ℚ)^k
  have hp (T) (b) : (0:ℚ) < cell T b := by exact_mod_cast pos T b
  apply PEqualNP.Outside.L_lib_1874_aux.unique_exp u z (div_pos (hp _ _) (hp _ _)) (div_pos (hp _ _) (hp _ _)) (N ∩ S).card (N \ S).card
  dsimp [u,z]
  field_simp [ne_of_gt (hp F false),ne_of_gt (hp R false)]
  have he : (cell F true : ℚ)*cell R false*2^(N \ S).card = (cell F false : ℚ)*cell R true*2^(N ∩ S).card := by exact_mod_cast eq
  linarith
