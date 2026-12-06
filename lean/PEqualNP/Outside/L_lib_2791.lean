import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2791_aux

abbrev E (n : Nat) := {p : Fin n × Fin n // p.1 < p.2}

def ends {n} (e : E n) : Finset (Fin n) := {e.val.1,e.val.2}

theorem card_ends {n} (e : E n) : (ends e).card = 2 :=
  Finset.card_pair (ne_of_lt e.property)

theorem incident {n} (v : Fin n) :
    ((Finset.univ : Finset (E n)).filter (fun e => v ∈ ends e)).card ≤ n-1 := by
  classical
  let other (e : E n) := if e.val.1 = v then e.val.2 else e.val.1
  have spec (e : E n) (h : v ∈ ends e) :
      (e.val.1 = v ∧ other e = e.val.2) ∨ (e.val.2 = v ∧ other e = e.val.1) := by
    simp only [ends, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h
    · exact Or.inl ⟨h.symm, by simp [other,h]⟩
    · exact Or.inr ⟨h.symm, by simp [other,h,ne_of_lt e.property]⟩
  have h := Finset.card_le_card_of_injOn (s := Finset.univ.filter (fun e : E n => v ∈ ends e))
    (t := Finset.univ.erase v) other
  rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at h
  apply h
  · intro e he
    rcases spec e (Finset.mem_filter.mp he).2 with H | H <;>
      simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] <;>
      have := e.property <;> grind
  · intro e he f hf eq
    have he' := spec e (Finset.mem_filter.mp he).2
    have hf' := spec f (Finset.mem_filter.mp hf).2
    apply Subtype.ext
    apply Prod.ext <;> have := e.property <;> have := f.property <;> grind

theorem fresh {n} (U : Finset (Fin n)) (A : Finset (E n))
    (h : U.card*(n-1) < A.card) : ∃ e ∈ A, Disjoint (ends e) U := by
  classical
  by_contra! bad
  let hits (v : Fin n) := (Finset.univ : Finset (E n)).filter (fun e => v ∈ ends e)
  have sub : A ⊆ U.biUnion hits := by
    intro e he
    obtain ⟨v,hv,hu⟩ := Finset.not_disjoint_iff.mp (bad e he)
    exact Finset.mem_biUnion.mpr ⟨v,hu,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩⟩
  have bound : A.card ≤ U.card*(n-1) := calc
    _ ≤ _ := Finset.card_le_card sub
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ U, (n-1) := Finset.sum_le_sum fun v _ => incident v
    _ = _ := by simp
  omega

theorem pack {n m} (A B : Finset (E n)) (hn : 4*m ≤ n)
    (ha : ∀ l < m, 4*l*(n-1) < min A.card B.card) :
    ∃ (V : Fin m → Finset (Fin n)) (a b : Fin m → E n),
      (∀ i, (V i).card = 4 ∧ a i ∈ A ∧ b i ∈ B ∧ ends (a i) ⊆ V i ∧ ends (b i) ⊆ V i) ∧
      Pairwise (fun i j => Disjoint (V i) (V j)) := by
  classical
  induction m with
  | zero =>
    exact ⟨Fin.elim0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨V,a,b,H,D⟩ := ih (by omega) (fun l hl => ha l (by omega))
    let U := Finset.univ.biUnion V
    have hc : U.card ≤ 4*m := calc
      _ ≤ _ := Finset.card_biUnion_le
      _ = _ := by simp [(fun i => (H i).1),Nat.mul_comm]
    have bound := Nat.mul_le_mul_right (n-1) hc
    have small := ha m (by omega)
    obtain ⟨e,he,de⟩ := fresh U A (by omega)
    obtain ⟨f,hf,df⟩ := fresh U B (by omega)
    have subs : ends e ∪ ends f ⊆ Uᶜ := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact Finset.mem_compl.mpr (Finset.disjoint_left.mp de hx)
      · exact Finset.mem_compl.mpr (Finset.disjoint_left.mp df hx)
    obtain ⟨S,hS,hU,h4⟩ := Finset.exists_subsuperset_card_eq (n := 4) subs
      (by simpa only [card_ends] using Finset.card_union_le (ends e) (ends f))
      (by rw [Finset.card_compl, Fintype.card_fin]; omega)
    have dis (i : Fin m) : Disjoint S (V i) := by
      apply Finset.disjoint_left.mpr
      intro x hx hi
      exact Finset.mem_compl.mp (hU hx) (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hi⟩)
    refine ⟨Fin.cons S V,Fin.cons e a,Fin.cons f b,?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact ⟨h4,he,hf,Finset.Subset.trans Finset.subset_union_left hS,
          Finset.Subset.trans Finset.subset_union_right hS⟩
      · exact H j
    · intro i j
      refine Fin.cases ?_ (fun x => ?_) i <;> refine Fin.cases ?_ (fun y => ?_) j
      · simp
      · exact fun _ => dis y
      · exact fun _ => (dis x).symm
      · exact fun h => D (fun eq => h (congrArg Fin.succ eq))

theorem localColor {n} (S : Finset (Fin n)) (hS : S.card = 4)
    (e : E n) (he : ends e ⊆ S) :
    ∃ c : Fin n → Fin 3, ∀ f : E n, ends f ⊆ S → f ≠ e → c f.val.1 ≠ c f.val.2 := by
  classical
  have h₁ : e.val.1 ∈ S := he (by simp [ends])
  have h₂ : e.val.2 ∈ S := he (by simp [ends])
  let T := S.erase e.val.2
  have ht : Fintype.card T = 3 := by
    change Fintype.card ↥(S.erase e.val.2) = 3
    rw [Fintype.card_coe, Finset.card_erase_of_mem h₂, hS]
  let t := Fintype.equivFinOfCardEq ht
  let r (x : Fin n) := if x = e.val.2 then e.val.1 else x
  have hr (x) (hx : x ∈ S) : r x ∈ T := by
    by_cases h : x = e.val.2 <;> simp [r,T,h,ne_of_lt e.property,h₁,hx]
  let c (x : Fin n) : Fin 3 := if hx : x ∈ S then t ⟨r x,hr x hx⟩ else 0
  refine ⟨c,fun f hf hne eq => hne ?_⟩
  have hf₁ : f.val.1 ∈ S := hf (by simp [ends])
  have hf₂ : f.val.2 ∈ S := hf (by simp [ends])
  simp only [c,dite_eq_left hf₁,dite_eq_left hf₂,Equiv.apply_eq_iff_eq,Subtype.mk.injEq] at eq
  apply Subtype.ext
  have := f.property
  have := e.property
  dsimp [r] at eq
  apply Prod.ext <;> grind

theorem cliqueBound {n q} (S : Finset (Fin n)) (c : Fin n → Fin q)
    (hc : ∀ e : E n, ends e ⊆ S → c e.val.1 ≠ c e.val.2) : S.card ≤ q := by
  classical
  have diff (x y : Fin n) (hx : x ∈ S) (hy : y ∈ S) (hlt : x < y) : c x ≠ c y :=
    hc ⟨(x,y),hlt⟩ (by intro z hz; simp [ends] at hz; rcases hz with rfl | rfl <;> assumption)
  have inj : Function.Injective (fun x : S => c x.val) := by
    intro x y eq
    apply Subtype.ext
    rcases lt_trichotomy x.val y.val with h | h | h
    · exact False.elim (diff _ _ x.property y.property h eq)
    · exact h
    · exact False.elim (diff _ _ y.property x.property h eq.symm)
  simpa using Fintype.card_le_of_injective _ inj

theorem identify {n m} {V : Fin m → Finset (Fin n)}
    (D : Pairwise fun i j => Disjoint (V i) (V j))
    {i j : Fin m} {x : Fin n} (hi : x ∈ V i) (hj : x ∈ V j) : i = j := by
  by_contra h
  exact Finset.disjoint_left.mp (D h) hi hj

theorem globalColor {n m q} (hq : 3 ≤ q) (V : Fin m → Finset (Fin n))
    (hv : ∀ i, (V i).card = 4) (D : Pairwise fun i j => Disjoint (V i) (V j))
    (R : Finset (Fin n)) (hr : R.card = q-3) (_sep : ∀ i, Disjoint R (V i))
    (miss : Fin m → E n) (hm : ∀ i, ends (miss i) ⊆ V i) :
    ∃ c : Fin n → Fin q, ∀ i (e : E n), ends e ⊆ R ∪ V i → e ≠ miss i →
      c e.val.1 ≠ c e.val.2 := by
  classical
  choose lc hl using fun i => localColor (V i) (hv i) (miss i) (hm i)
  let t := Fintype.equivFinOfCardEq (show Fintype.card R = q-3 by simpa using hr)
  let pick (x : Fin n) : Fin 3 := if h : ∃ i, x ∈ V i then lc h.choose x else 0
  have hpick (i) (x) (h : x ∈ V i) : pick x = lc i x := by
    have ex : ∃ j, x ∈ V j := ⟨i,h⟩
    simp only [pick,dite_eq_left ex,identify D ex.choose_spec h]
  let c (x : Fin n) : Fin q := if h : x ∈ R then
      ⟨3+(t ⟨x,h⟩).val, by have := (t ⟨x,h⟩).isLt; omega⟩
    else ⟨(pick x).val,lt_of_lt_of_le (pick x).isLt hq⟩
  refine ⟨c,fun i e he hne eq => ?_⟩
  have h₁ := Finset.mem_union.mp (he (show e.val.1 ∈ ends e by simp [ends]))
  have h₂ := Finset.mem_union.mp (he (show e.val.2 ∈ ends e by simp [ends]))
  have ec := congrArg Fin.val eq
  by_cases a : e.val.1 ∈ R <;> by_cases b : e.val.2 ∈ R
  · simp only [c,dite_eq_left a,dite_eq_left b,Nat.add_right_inj] at ec
    exact (ne_of_lt e.property) (congrArg Subtype.val (t.injective (Fin.ext ec)))
  · simp only [c,dite_eq_left a,dite_eq_right b] at ec
    have := (pick e.val.2).isLt
    omega
  · simp only [c,dite_eq_right a,dite_eq_left b] at ec
    have := (pick e.val.1).isLt
    omega
  · have ha := h₁.resolve_left a
    have hb := h₂.resolve_left b
    simp only [c,dite_eq_right a,dite_eq_right b,hpick i _ ha,hpick i _ hb] at ec
    apply hl i e _ hne (Fin.ext ec)
    intro z hz
    simp [ends] at hz
    rcases hz with rfl | rfl <;> assumption

end PEqualNP.Outside.L_lib_2791_aux

theorem PEqualNP.Outside.L_lib_2791 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ n q m : Nat, 3 ≤ q → 0 < m → q-3+4*m ≤ n →
    let E := {p : Fin n × Fin n // p.1 < p.2}
    ∀ A B : Finset E, Disjoint A B →
      4*(m-1)*(n-1) < min A.card B.card →
      ∃ (fixed : Finset E) (a b : Fin m → E),
        Function.Injective a ∧ Function.Injective b ∧
        (∀ j, a j ∈ A ∧ b j ∈ B ∧ a j ∉ fixed ∧ b j ∉ fixed) ∧
        ∀ X Y : Finset (Fin m),
          (∃ c : Fin n → Fin q, ∀ e ∈ fixed ∪ X.image a ∪ Y.image b,
            c e.val.1 ≠ c e.val.2) ↔ Disjoint X Y := by
  classical
  dsimp only
  intro n q m hq hm hn A B hAB hab
  let _ : DecidableEq (L_lib_2791_aux.E n) := fun x y => Classical.propDecidable (x = y)
  obtain ⟨V,a,b,H,D⟩ := L_lib_2791_aux.pack (m := m) A B (by omega) (by
    intro l hl
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hab)
  let U := Finset.univ.biUnion V
  have uc : U.card ≤ 4*m := calc
    _ ≤ _ := Finset.card_biUnion_le
    _ = _ := by simp [(fun i => (H i).1),Nat.mul_comm]
  obtain ⟨R,hR,hr⟩ := Finset.exists_subset_card_eq (s := Uᶜ) (n := q-3)
    (by rw [Finset.card_compl,Fintype.card_fin]; omega)
  have sep (i) : Disjoint R (V i) := Finset.disjoint_left.mpr fun _ hx hy =>
    Finset.mem_compl.mp (hR hx) (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hy⟩)
  let fixed := Finset.univ.filter (fun e : L_lib_2791_aux.E n => ∃ i,
    L_lib_2791_aux.ends e ⊆ R ∪ V i ∧ e ≠ a i ∧ e ≠ b i)
  have which {i j : Fin m} {e : L_lib_2791_aux.E n} (hi : L_lib_2791_aux.ends e ⊆ V i)
      (hj : L_lib_2791_aux.ends e ⊆ R ∪ V j) : i = j := by
    have mem : e.val.1 ∈ L_lib_2791_aux.ends e := by simp [L_lib_2791_aux.ends]
    exact L_lib_2791_aux.identify D (hi mem) ((Finset.mem_union.mp (hj mem)).resolve_left
      (fun h => Finset.disjoint_left.mp (sep i) h (hi mem)))
  have unique (f : Fin m → L_lib_2791_aux.E n) (hf : ∀ i, L_lib_2791_aux.ends (f i) ⊆ V i) :
      Function.Injective f := by
    intro i j eq
    apply which (hf i)
    rw [eq]
    exact (hf j).trans Finset.subset_union_right
  have af i := (H i).2.2.2.1
  have bf i := (H i).2.2.2.2
  refine ⟨fixed,a,b,unique _ af,unique _ bf,fun j => ⟨(H j).2.1,(H j).2.2.1,?_,?_⟩,?_⟩
  · intro h
    obtain ⟨i,hs,ha,_⟩ := (Finset.mem_filter.mp h).2
    exact ha (congrArg a (which (af j) hs))
  · intro h
    obtain ⟨i,hs,_,hb⟩ := (Finset.mem_filter.mp h).2
    exact hb (congrArg b (which (bf j) hs))
  · intro X Y
    constructor
    · rintro ⟨c,hc⟩
      apply Finset.disjoint_left.mpr
      intro i hx hy
      have bound := L_lib_2791_aux.cliqueBound (R ∪ V i) c (by
        intro e he
        apply hc
        by_cases ea : e = a i
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,hx,ea.symm⟩))
        by_cases eb : e = b i
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,hy,eb.symm⟩)
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,i,he,ea,eb⟩)))
      rw [Finset.card_union_of_disjoint (sep i),hr,(H i).1] at bound
      omega
    · intro dis
      let miss (i : Fin m) := if i ∈ X then b i else a i
      obtain ⟨c,hc⟩ := L_lib_2791_aux.globalColor hq V (fun i => (H i).1) D R hr sep miss
        (by intro i; dsimp [miss]; split <;> first | apply af | apply bf)
      refine ⟨c,fun e he => ?_⟩
      rcases Finset.mem_union.mp he with he | he
      · rcases Finset.mem_union.mp he with he | he
        · obtain ⟨i,hs,ha,hb⟩ := (Finset.mem_filter.mp he).2
          apply hc i e hs
          dsimp [miss]
          split <;> assumption
        · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
          apply hc i _ ((af i).trans Finset.subset_union_right)
          simp only [miss,ite_eq_left hi]
          exact fun eq => Finset.disjoint_left.mp hAB (H i).2.1 (eq ▸ (H i).2.2.1)
      · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
        apply hc i _ ((bf i).trans Finset.subset_union_right)
        simp only [miss,ite_eq_right (Finset.disjoint_right.mp dis hi)]
        exact fun eq => Finset.disjoint_right.mp hAB (H i).2.2.1 (eq ▸ (H i).2.1)
