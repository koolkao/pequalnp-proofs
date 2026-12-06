import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25526
open UniformTemplate

private noncomputable def one (f : Nat → Rule) (a : Nat) : Finset Rule := by
  classical
  exact (Finset.Icc 1 a).image f

private noncomputable def two (f : Nat → Nat → Rule) (a b : Nat) : Finset Rule := by
  classical
  exact ((Finset.Icc 1 a) ×ˢ (Finset.Icc 1 b)).image (fun p => f p.1 p.2)

private theorem card_one {f : Nat → Rule} (hf : Function.Injective f) (a : Nat) :
    (one f a).card = a := by
  classical
  simp [one, Finset.card_image_of_injective _ hf]

private theorem card_two {f : Nat → Nat → Rule}
    (hf : Function.Injective (fun p : Nat × Nat => f p.1 p.2)) (a b : Nat) :
    (two f a b).card = a*b := by
  classical
  simp [two, Finset.card_image_of_injective _ hf]

private noncomputable def choices (r d : Nat) (o : Bool) (j : Nat) : Finset Rule := by
  classical
  exact two .E r r ∪ two .eq r r ∪ two .lt (if o then r else 0) r ∪
    two .and j j ∪ two .or j j ∪ one .not j ∪ two .ex r j ∪ one .prev d

private theorem choice_count (r d : Nat) (o : Bool) (j : Nat) :
    (choices r d o j).card = (if o = true then 3 else 2)*r^2 + 2*j^2 + j + r*j + d := by
  classical
  unfold choices
  repeat rw [Finset.card_union_of_disjoint]
  all_goals try
    apply Finset.disjoint_left.mpr
    intro v
    cases v <;> simp [one,two,Finset.mem_image,Prod.exists]
  repeat rw [card_two (by rintro ⟨_,_⟩ ⟨_,_⟩ h; cases h; rfl)]
  repeat rw [card_one (by intro _ _ h; cases h; rfl)]
  cases o <;> simp <;> ring

private theorem choice_mem (r d : Nat) (o : Bool) (j : Nat) (v : Rule) (vs : List Rule) :
    wfAux r d o j (v :: vs) = true ↔ v ∈ choices r d o j ∧ wfAux r d o (j+1) vs = true := by
  classical
  cases o <;> cases v <;> simp [choices,one,two,wfAux,Finset.mem_image,Prod.exists,and_assoc]

private noncomputable def lists (r d : Nat) (o : Bool) : Nat → Nat → Finset (List Rule)
  | 0, _ => {[]}
  | k+1, j => by
    classical
    exact ((choices r d o j) ×ˢ (lists r d o k (j+1))).image (fun p => p.1 :: p.2)

private theorem lists_mem (r d : Nat) (o : Bool) (k j : Nat) (s : List Rule) :
    s ∈ lists r d o k j ↔ s.length = k ∧ wfAux r d o j s = true := by
  classical
  induction k generalizing j s with
  | zero => cases s <;> simp [lists,wfAux]
  | succ k ih =>
    cases s with
    | nil => simp [lists,Finset.mem_image]
    | cons v vs =>
      simp [lists,Finset.mem_image,Prod.exists,choice_mem,ih]
      tauto

private theorem lists_card (r d : Nat) (o : Bool) (k j : Nat) :
    (lists r d o k j).card = ∏ i ∈ Finset.range k, (choices r d o (j+i)).card := by
  classical
  induction k generalizing j with
  | zero => simp [lists]
  | succ k ih =>
    have inj : Function.Injective (fun p : Rule × List Rule => p.1 :: p.2) := by
      rintro ⟨_,_⟩ ⟨_,_⟩ h
      cases h
      rfl
    simp [lists,Finset.card_image_of_injective _ inj,ih,Finset.prod_range_succ',
      Nat.add_comm,Nat.add_left_comm,Nat.mul_comm]

private theorem solve (r L : Nat) (o : Bool) (hL : 1 ≤ L) :
    ({s : List Rule | s.length = L ∧ WellFormed r o s = true} : Set (List Rule)).ncard =
      ∏ j ∈ Finset.range L, ((if o = true then 3 else 2)*r^2 + 2*j^2 + j + r*j + L) := by
  have h : {s : List Rule | s.length = L ∧ WellFormed r o s = true} = ↑(lists r L o L 0) := by
    ext s
    simp only [Set.mem_ofPred_eq,Finset.mem_coe,lists_mem]
    apply and_congr_right
    intro he
    cases s with
    | nil => simp at he; omega
    | cons v vs => simp [WellFormed,he]
  simp [h,Set.ncard_coe_finset,lists_card,choice_count]

end PEqualNP.Outside.L_lib_25526

theorem PEqualNP.Outside.L_lib_25526 : ∀ (r L : ℕ) (ordered : Bool), 1 ≤ L →
  ({T : List PEqualNP.UniformTemplate.Rule | T.length = L ∧ PEqualNP.UniformTemplate.WellFormed r ordered T = true} : Set (List PEqualNP.UniformTemplate.Rule)).ncard =
    ∏ j ∈ Finset.range L, ((if ordered = true then 3 else 2) * r ^ 2 + 2 * j ^ 2 + j + r * j + L) := by
  exact PEqualNP.Outside.L_lib_25526.solve
