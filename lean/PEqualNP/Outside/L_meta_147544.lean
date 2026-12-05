import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147544

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def grid : Circuit :=
  ⟨[⟨.and,[0,1]⟩,
    ⟨.and,[9,2]⟩,
    ⟨.and,[3,4]⟩,
    ⟨.and,[11,5]⟩,
    ⟨.and,[6,7]⟩,
    ⟨.and,[13,8]⟩,
    ⟨.and,[0,3]⟩,
    ⟨.and,[15,6]⟩,
    ⟨.and,[1,4]⟩,
    ⟨.and,[17,7]⟩,
    ⟨.and,[2,5]⟩,
    ⟨.and,[19,8]⟩,
    ⟨.and,[10,12]⟩,
    ⟨.or,[10,12]⟩,
    ⟨.and,[22,14]⟩,
    ⟨.or,[21,23]⟩,
    ⟨.and,[16,18]⟩,
    ⟨.or,[16,18]⟩,
    ⟨.and,[26,20]⟩,
    ⟨.or,[25,27]⟩,
    ⟨.and,[24,28]⟩,
    ⟨.and,[21,14]⟩,
    ⟨.not,[30]⟩,
    ⟨.and,[29,31]⟩],32⟩

theorem gridLegal : FanInTwo grid := by
  intro g hg
  change g ∈ grid.gates at hg
  simp only [grid,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

def aa (x y : Bool) := GateOp.and.eval [x,y]
def oo (x y : Bool) := GateOp.or.eval [x,y]

def pos (i j : Fin 3) : Fin 9 := ⟨3*i.val+j.val,by omega⟩

def flags (v : Fin 3 → Bool) := aa (aa (v 0) (v 1)) (v 2)

def detector (v : Fin 3 → Bool) := oo (aa (v 0) (v 1)) (aa (oo (v 0) (v 1)) (v 2))

def formula (x : Fin 9 → Bool) : Bool :=
  let rows i := flags (fun j => x (pos i j))
  let cols j := flags (fun i => x (pos i j))
  aa (aa (detector rows) (detector cols)) (!(aa (aa (rows 0) (rows 1)) (rows 2)))

theorem gridEval (x : Fin 9 → Bool) : grid.eval (List.ofFn x) = formula x := by
  have start : List.ofFn x = [x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7,x 8] := rfl
  simp only [Circuit.eval,Circuit.wires,grid,start,List.foldl_cons,List.foldl_nil,
    List.map_cons,List.map_nil,List.cons_append,List.nil_append,List.getD_cons_zero,List.getD_cons_succ]
  rfl

def fails (S : Finset (Fin 9)) (x : Fin 9 → Bool) := (S.filter fun i => x i = false).card

def exactly (S : Finset (Fin 9)) (x : Fin 9 → Bool) := decide (fails S x = 1)

theorem failUpdate (S : Finset (Fin 9)) (i : Fin 9) (hi : i ∈ S) (x : Fin 9 → Bool) (b : Bool) :
    fails S (Function.update x i b) = fails (S.erase i) x + if b then 0 else 1 := by
  have clean : (S.erase i).filter (fun j => Function.update x i b j = false) =
      (S.erase i).filter (fun j => x j = false) := by
    ext j
    by_cases h : j = i <;> simp [h]
  have fresh : i ∉ (S.erase i).filter (fun j => x j = false) := by simp
  unfold fails
  conv_lhs => rw [← Finset.insert_erase hi]
  rw [Finset.filter_insert]
  cases b <;> simp_all

theorem symmetry (S : Finset (Fin 9)) (a b : Fin 9) (ha : a ∈ S) (hb : b ∈ S) (hne : a ≠ b)
    (x : Fin 9 → Bool) :
    exactly S (Function.update (Function.update x a true) b false) =
      exactly S (Function.update (Function.update x a false) b true) := by
  have ha' : a ∈ S.erase b := Finset.mem_erase.mpr ⟨hne,ha⟩
  simp [exactly,failUpdate S b hb,failUpdate (S.erase b) a ha']

theorem xorSlice (S : Finset (Fin 9)) (a b : Fin 9) (ha : a ∈ S) (hb : b ∈ S) (hne : a ≠ b) :
    ∃ x : Fin 9 → Bool, ∀ p q : Bool,
      exactly S (Function.update (Function.update x a p) b q) = xor p q := by
  refine ⟨fun _ => true,?_⟩
  intro p q
  have ha' : a ∈ S.erase b := Finset.mem_erase.mpr ⟨hne,ha⟩
  unfold exactly
  rw [failUpdate S b hb,failUpdate (S.erase b) a ha']
  cases p <;> cases q <;> simp [fails]

theorem pin (S : Finset (Fin 9)) (a : Fin 9) (ha : a ∈ S) :
    (fun x => exactly S (Function.update x a true)) = exactly (S.erase a) := by
  funext x
  simp [exactly,failUpdate S a ha]

theorem singlePositive (S : Finset (Fin 9)) (hs : S.card = 1) :
    ¬ HasCircuitSize 9 (exactly S) 0 := by
  rintro ⟨⟨gs,o⟩,_,sz,he⟩
  have ln : gs.length = 0 := by change gs.length ≤ 0 at sz; omega
  obtain rfl := List.length_eq_zero_iff.mp ln
  have bad := he (fun _ => false)
  change (List.ofFn (fun _ : Fin 9 => false)).getD o false = exactly S (fun _ => false) at bad
  have lhs : (List.ofFn (fun _ : Fin 9 => false)).getD o false = false := by
    by_cases ho : o < 9
    · interval_cases o <;> rfl
    · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by simpa using (show 9 ≤ o by omega))]
      rfl
  rw [lhs] at bad
  simp [exactly,fails,hs] at bad

theorem gridNine : HasCircuitSize 9 (exactly Finset.univ) 24 := by
  refine ⟨grid,gridLegal,by decide,?_⟩
  have ev : ∀ x : Fin 9 → Bool, formula x = exactly Finset.univ x := by decide +kernel
  exact fun x => (gridEval x).trans (ev x)

def cheap (j : Nat) := ∃ S : Finset (Fin 9), S.card = j+1 ∧ HasCircuitSize 9 (exactly S) (3*j)

theorem existsCheap : ∃ j, cheap j := ⟨8,Finset.univ,by decide,gridNine⟩

noncomputable def firstIndex : Nat := by
  classical
  exact Nat.find existsCheap

theorem firstSpec : cheap firstIndex := by
  classical
  exact Nat.find_spec existsCheap

noncomputable def badSet : Finset (Fin 9) := Classical.choose firstSpec

theorem badSpec : badSet.card = firstIndex+1 ∧ HasCircuitSize 9 (exactly badSet) (3*firstIndex) :=
  Classical.choose_spec firstSpec

theorem firstPositive : 0 < firstIndex := by
  by_contra! hz
  have eq : firstIndex = 0 := by omega
  have h := badSpec
  rw [eq] at h
  exact singlePositive badSet h.1 h.2

theorem badPin (a : Fin 9) (ha : a ∈ badSet) (s : Nat) (hs : s+3 ≤ 3*firstIndex) :
    ¬ HasCircuitSize 9 (exactly (badSet.erase a)) s := by
  classical
  rintro ⟨C,legal,bound,ev⟩
  have posi := firstPositive
  have card := Finset.card_erase_add_one ha
  have hc := badSpec.1
  apply Nat.find_min existsCheap (m := firstIndex-1) (by change firstIndex-1 < firstIndex; omega)
  exact ⟨badSet.erase a,by omega,C,legal,by omega,ev⟩

end PEqualNP.Outside.L_meta_147544

open PEqualNP.Outside.L_meta_147544 in
theorem PEqualNP.Outside.L_meta_147544 :
¬ (∀ (m s : ℕ) (F : (Fin m → Bool) → Bool) (a b : Fin m), a ≠ b → (∀ x : Fin m → Bool, F (Function.update (Function.update x a true) b false) = F (Function.update (Function.update x a false) b true)) → (∃ x : Fin m → Bool, ∀ p q : Bool, F (Function.update (Function.update x a p) b q) = xor p q) → PEqualNP.MetaComplexity.HasCircuitSize m F s → ∃ s' : ℕ, s' + 3 ≤ s ∧ (PEqualNP.MetaComplexity.HasCircuitSize m (fun x => F (Function.update x a true)) s' ∨ PEqualNP.MetaComplexity.HasCircuitSize m (fun x => F (Function.update x b true)) s')) := by
  intro law
  have hp := firstPositive
  have hc := badSpec.1
  obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp (show 1 < badSet.card by omega)
  obtain ⟨s,hs,h⟩ := law 9 (3*firstIndex) (exactly badSet) a b ne
    (symmetry badSet a b ha hb ne) (xorSlice badSet a b ha hb ne) badSpec.2
  rw [pin badSet a ha,pin badSet b hb] at h
  exact h.elim (badPin a ha s hs) (badPin b hb s hs)
