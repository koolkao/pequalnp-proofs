import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1993_aux

open scoped BigOperators

abbrev Mat := Fin 4 × Fin 5 → ℂ
abbrev Inj := Fin 4 ↪ Fin 5

noncomputable def cof (i : Fin 4) (X : Mat) (j : Fin 5) :=
  ((Finset.univ : Finset Inj).filter (fun f => f i = j)).sum
    (fun f => (Finset.univ.erase i).prod (fun h => X (h,f h)))

noncomputable def level (Z : Mat) := ∑ f : Inj, ∏ i : Fin 4, (1+Z (i,f i))

theorem third (i : Fin 4) (X Y : Mat) (hr : ∀ j, X (i,j) = 0) (f : Inj) :
    (∏ h : Fin 4, (1+(3*X (h,f h)+Y (h,f h)))) -
    3*(∏ h : Fin 4, (1+(2*X (h,f h)+Y (h,f h)))) +
    3*(∏ h : Fin 4, (1+(X (h,f h)+Y (h,f h)))) -
    (∏ h : Fin 4, (1+Y (h,f h))) =
    6*(1+Y (i,f i))*(Finset.univ.erase i).prod (fun h => X (h,f h)) := by
  fin_cases i
  · change ∀ j, X (0,j) = 0 at hr
    have he : (Finset.univ : Finset (Fin 4)).erase 0 = {1,2,3} := by decide
    change _ = 6*(1+Y (0,f 0))*((Finset.univ : Finset (Fin 4)).erase 0).prod _
    rw [he]
    simp [Fin.prod_univ_four,hr]
    ring
  · change ∀ j, X (1,j) = 0 at hr
    have he : (Finset.univ : Finset (Fin 4)).erase 1 = {0,2,3} := by decide
    change _ = 6*(1+Y (1,f 1))*((Finset.univ : Finset (Fin 4)).erase 1).prod _
    rw [he]
    simp [Fin.prod_univ_four,hr]
    ring
  · change ∀ j, X (2,j) = 0 at hr
    have he : (Finset.univ : Finset (Fin 4)).erase 2 = {0,1,3} := by decide
    change _ = 6*(1+Y (2,f 2))*((Finset.univ : Finset (Fin 4)).erase 2).prod _
    rw [he]
    simp [Fin.prod_univ_four,hr]
    ring
  · change ∀ j, X (3,j) = 0 at hr
    have he : (Finset.univ : Finset (Fin 4)).erase 3 = {0,1,2} := by decide
    change _ = 6*(1+Y (3,f 3))*((Finset.univ : Finset (Fin 4)).erase 3).prod _
    rw [he]
    simp [Fin.prod_univ_four,hr]
    ring

theorem sum_third {L : Submodule ℂ Mat} (hL : ∀ Z ∈ L, level Z = 120)
    (X Y : L) (i : Fin 4) (hr : ∀ j, X.val (i,j) = 0) :
    ∑ f : Inj, 6*(1+Y.val (i,f i))*(Finset.univ.erase i).prod (fun h => X.val (h,f h)) = 0 := by
  have h3 := hL _ (L.add_mem (L.smul_mem (3 : ℂ) X.property) Y.property)
  have h2 := hL _ (L.add_mem (L.smul_mem (2 : ℂ) X.property) Y.property)
  have h1 := hL _ (L.add_mem X.property Y.property)
  have h0 := hL _ Y.property
  unfold level at h3 h2 h1 h0
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h3 h2 h1
  simp_rw [← third i X.val Y.val hr]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum,h3,h2,h1,h0]
  norm_num

theorem orth {L : Submodule ℂ Mat} (hL : ∀ Z ∈ L, level Z = 120)
    (X Y : L) (i : Fin 4) (hr : ∀ j, X.val (i,j) = 0) :
    ∑ j, Y.val (i,j)*cof i X.val j = 0 := by
  have h1 := sum_third hL X Y i hr
  have h0 := sum_third hL X 0 i hr
  simp only [Submodule.coe_zero,Pi.zero_apply,add_zero,mul_one] at h0
  have he (f : Inj) : 6*(1+Y.val (i,f i))*(Finset.univ.erase i).prod (fun h => X.val (h,f h)) =
      6*(Finset.univ.erase i).prod (fun h => X.val (h,f h)) +
      6*(Y.val (i,f i)*(Finset.univ.erase i).prod (fun h => X.val (h,f h))) := by ring
  simp_rw [he] at h1
  rw [Finset.sum_add_distrib, h0,zero_add,← Finset.mul_sum] at h1
  have hz := (mul_eq_zero.mp h1).resolve_left (by norm_num)
  unfold cof
  simp_rw [Finset.mul_sum]
  calc
    _ = ∑ j : Fin 5, ∑ f ∈ Finset.univ.filter (fun f : Inj => f i = j),
        Y.val (i,f i)*(Finset.univ.erase i).prod (fun h => X.val (h,f h)) := by
          apply Finset.sum_congr rfl
          intro j hj
          apply Finset.sum_congr rfl
          intro f hf
          rw [(Finset.mem_filter.mp hf).2]
    _ = _ := by rw [Finset.sum_fiberwise]; exact hz

def pair : (Fin 4 → ℂ) →ₗ[ℂ] Module.Dual ℂ (Fin 4 → ℂ) where
  toFun v := ∑ j, v j • LinearMap.proj j
  map_add' v w := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' a v := by simp [Finset.smul_sum,smul_smul]

theorem pair_apply (v w : Fin 4 → ℂ) : pair v w = ∑ j, v j*w j := by
  simp [pair,LinearMap.sum_apply]

theorem inj_pair : Function.Injective pair := by
  intro v w h
  ext j
  have hh := congrArg (fun l : Module.Dual ℂ (Fin 4 → ℂ) => l (Pi.single j 1)) h
  simpa [pair_apply,Pi.single_apply] using hh

end PEqualNP.Outside.L_lib_1993_aux

theorem PEqualNP.Outside.L_lib_1993 :
∀ (L : Submodule ℂ (Fin 4 × Fin 5 → ℂ)),
  (∀ Z ∈ L, (∀ i, (∑ j, Z (i,j)) = 0) ∧ (∀ j, (∑ i, Z (i,j)) = 0) ∧
    (∑ f : Fin 4 ↪ Fin 5, ∏ i : Fin 4, (1 + Z (i,f i))) = 120) →
  ∀ i : Fin 4,
    let T : L →ₗ[ℂ] (Fin 4 → ℂ) :=
      { toFun := fun Z j => Z.val (i, j.castSucc)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let cofactor := fun (X : L) (j : Fin 5) =>
      ((Finset.univ : Finset (Fin 4 ↪ Fin 5)).filter (fun f => f i = j)).sum
        (fun f => (Finset.univ.erase i).prod (fun h => X.val (h, f h)))
    let G := Submodule.span ℂ (Set.range (fun X : LinearMap.ker T =>
      fun j : Fin 4 => cofactor X.val j.castSucc - cofactor X.val (Fin.last 4)))
    Module.finrank ℂ G + Module.finrank ℂ L ≤ 4 + Module.finrank ℂ (LinearMap.ker T) := by
  intro L hL i
  dsimp only
  let T : L →ₗ[ℂ] (Fin 4 → ℂ) :=
    { toFun := fun Z j => Z.val (i,j.castSucc)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let gen (X : LinearMap.ker T) (j : Fin 4) := PEqualNP.Outside.L_lib_1993_aux.cof i X.val.val j.castSucc - PEqualNP.Outside.L_lib_1993_aux.cof i X.val.val (Fin.last 4)
  let G := Submodule.span ℂ (Set.range gen)
  change Module.finrank ℂ G + Module.finrank ℂ L ≤ 4 + Module.finrank ℂ (LinearMap.ker T)
  have hgen (X : LinearMap.ker T) (Y : L) : PEqualNP.Outside.L_lib_1993_aux.pair (gen X) (T Y) = 0 := by
    have hx := X.property
    change T X.val = 0 at hx
    have hx' (j : Fin 4) : X.val.val (i,j.castSucc) = 0 := congrFun hx j
    have hr : ∀ j, X.val.val (i,j) = 0 := by
      intro j
      refine Fin.lastCases ?_ hx' j
      have hz := (hL X.val.val X.val.property).1 i
      rw [Fin.sum_univ_castSucc] at hz
      simpa [hx'] using hz
    have h := PEqualNP.Outside.L_lib_1993_aux.orth (L := L) (fun Z hz => (hL Z hz).2.2) X.val Y i hr
    have hy := (hL Y.val Y.property).1 i
    rw [Fin.sum_univ_castSucc] at h hy
    rw [PEqualNP.Outside.L_lib_1993_aux.pair_apply]
    change ∑ j : Fin 4, (_ - _) * Y.val (i,j.castSucc) = 0
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have comm (j : Fin 4) := mul_comm (PEqualNP.Outside.L_lib_1993_aux.cof i X.val.val j.castSucc) (Y.val (i,j.castSucc))
    simp_rw [comm]
    linear_combination h - PEqualNP.Outside.L_lib_1993_aux.cof i X.val.val (Fin.last 4) * hy
  let ann := (LinearMap.range T).dualAnnihilator
  have inside (v : G) : PEqualNP.Outside.L_lib_1993_aux.pair v.val ∈ ann := by
    change PEqualNP.Outside.L_lib_1993_aux.pair v.val ∈ (LinearMap.range T).dualAnnihilator
    rw [Submodule.mem_dualAnnihilator]
    intro w hw
    obtain ⟨Y,rfl⟩ := hw
    obtain ⟨v,hv⟩ := v
    change v ∈ Submodule.span ℂ (Set.range gen) at hv
    induction hv using Submodule.span_induction with
    | mem x hx => obtain ⟨X,rfl⟩ := hx; exact hgen X Y
    | zero => simp
    | add x y hx hy h1 h2 => simp [h1,h2]
    | smul a x hx ih => simp [ih]
  let U : G →ₗ[ℂ] ann := (PEqualNP.Outside.L_lib_1993_aux.pair.comp G.subtype).codRestrict ann inside
  have hinj : Function.Injective U := fun x y h => Subtype.ext (PEqualNP.Outside.L_lib_1993_aux.inj_pair (congrArg Subtype.val h))
  have hb := LinearMap.finrank_le_finrank_of_injective hinj
  have hsum := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range T)
  have hdim := LinearMap.finrank_range_add_finrank_ker T
  change Module.finrank ℂ G ≤ Module.finrank ℂ ann at hb
  simp only [Module.finrank_fin_fun] at hsum
  dsimp [ann] at hb
  omega
