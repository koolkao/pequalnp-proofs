import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147543

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def grid : Circuit :=
  ⟨[⟨.or,[0,1]⟩,
    ⟨.or,[9,2]⟩,
    ⟨.or,[3,4]⟩,
    ⟨.or,[11,5]⟩,
    ⟨.or,[6,7]⟩,
    ⟨.or,[13,8]⟩,
    ⟨.or,[0,3]⟩,
    ⟨.or,[15,6]⟩,
    ⟨.or,[1,4]⟩,
    ⟨.or,[17,7]⟩,
    ⟨.or,[2,5]⟩,
    ⟨.or,[19,8]⟩,
    ⟨.and,[10,12]⟩,
    ⟨.or,[10,12]⟩,
    ⟨.and,[22,14]⟩,
    ⟨.or,[21,23]⟩,
    ⟨.and,[16,18]⟩,
    ⟨.or,[16,18]⟩,
    ⟨.and,[26,20]⟩,
    ⟨.or,[25,27]⟩,
    ⟨.or,[24,28]⟩],29⟩

theorem gridLegal : FanInTwo grid := by
  intro g hg
  change g ∈ grid.gates at hg
  simp only [grid,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

def aa (x y : Bool) := GateOp.and.eval [x,y]
def oo (x y : Bool) := GateOp.or.eval [x,y]

def pos (i j : Fin 3) : Fin 9 := ⟨3*i.val+j.val,by omega⟩

def flags (v : Fin 3 → Bool) := oo (oo (v 0) (v 1)) (v 2)

def detector (v : Fin 3 → Bool) := oo (aa (v 0) (v 1)) (aa (oo (v 0) (v 1)) (v 2))

theorem gridEval (x : Fin 9 → Bool) : grid.eval (List.ofFn x) =
    oo (detector (fun i => flags (fun j => x (pos i j))))
       (detector (fun j => flags (fun i => x (pos i j)))) := by
  have start : List.ofFn x = [x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7,x 8] := rfl
  simp only [Circuit.eval,Circuit.wires,grid,start,List.foldl_cons,List.foldl_nil,
    List.map_cons,List.map_nil,List.cons_append,List.nil_append,List.getD_cons_zero,List.getD_cons_succ]
  rfl

def one : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => false
  | n+1, x => one n (fun i => x i.castSucc) || x (Fin.last n)

def two : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => false
  | n+1, x => two n (fun i => x i.castSucc) || (one n (fun i => x i.castSucc) && x (Fin.last n))

theorem zeroInput (n : Nat) : one n (fun _ => false) = false ∧ two n (fun _ => false) = false := by
  induction n with
  | zero => decide
  | succ n ih => simp [one,two,ih.1,ih.2]

theorem twoOne (n : Nat) (x : Fin n → Bool) (h : two n x = true) : one n x = true := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    simp only [two,Bool.or_eq_true,Bool.and_eq_true] at h
    rcases h with h | ⟨h,_⟩
    · simp [one,ih _ h]
    · simp [one,h]

theorem distinctOne (n : Nat) : one (n+1) ≠ two (n+1) := by
  let x : Fin (n+1) → Bool := Fin.lastCases true (fun _ => false)
  intro h
  have ev := congrFun h x
  simp [one,two,x,zeroInput] at ev

theorem gridNine : HasCircuitSize 9 (two 9) 21 := by
  refine ⟨grid,gridLegal,by decide,?_⟩
  have ev : ∀ x : Fin 9 → Bool,
      oo (detector (fun i => flags (fun j => x (pos i j))))
        (detector (fun j => flags (fun i => x (pos i j)))) = two 9 x := by decide +kernel
  exact fun x => (gridEval x).trans (ev x)

theorem pairPositive : ¬ HasCircuitSize 2 (two 2) 0 := by
  rintro ⟨⟨gs,o⟩,_,sz,he⟩
  have ln : gs.length = 0 := by change gs.length ≤ 0 at sz; omega
  obtain rfl := List.length_eq_zero_iff.mp ln
  have ev (x : Fin 2 → Bool) : (List.ofFn x).getD o false = two 2 x := he x
  by_cases small : o < 2
  · interval_cases o
    · have bad := ev (fun i => decide (i = 0))
      exact (by decide : ¬ (List.ofFn (fun i : Fin 2 => decide (i = 0))).getD 0 false =
        two 2 (fun i => decide (i = 0))) bad
    · have bad := ev (fun i => decide (i = 1))
      exact (by decide : ¬ (List.ofFn (fun i : Fin 2 => decide (i = 1))).getD 1 false =
        two 2 (fun i => decide (i = 1))) bad
  · have bad := ev (fun _ => true)
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by simpa using (show 2 ≤ o by omega))] at bad
    contradiction

theorem nestedEval (n : Nat) (x : Fin (n+2) → Bool) :
    (two n (fun i => x (Fin.castAdd 2 i)) ||
      (one n (fun i => x (Fin.castAdd 2 i)) && x (Fin.natAdd n 0)) ||
      (one n (fun i => x (Fin.castAdd 2 i)) && x (Fin.natAdd n 1)) ||
      (x (Fin.natAdd n 0) && x (Fin.natAdd n 1))) = two (n+2) x := by
  let g := one n (fun i : Fin n => x (Fin.castAdd 2 i))
  let b := two n (fun i : Fin n => x (Fin.castAdd 2 i))
  let p := x (Fin.natAdd n 0)
  let q := x (Fin.natAdd n 1)
  change (b || (g && p) || (g && q) || (p && q)) = ((b || (g && p)) || ((g || p) && q))
  cases b <;> cases g <;> cases p <;> cases q <;> rfl

def cheap (n : Nat) := HasCircuitSize (n+2) (two (n+2)) (3*n)

theorem existsCheap : ∃ n, cheap n := ⟨7,gridNine⟩

noncomputable def firstIndex : Nat := by
  classical
  exact Nat.find existsCheap

theorem firstSpec : cheap firstIndex := by
  classical
  exact Nat.find_spec existsCheap

theorem firstRange : 0 < firstIndex ∧ firstIndex ≤ 7 := by
  classical
  constructor
  · by_contra! h
    have eq : firstIndex = 0 := by omega
    exact pairPositive (eq ▸ firstSpec : cheap 0)
  · exact Nat.find_min' existsCheap (show cheap 7 from gridNine)

theorem badRestriction :
    ¬ HasCircuitSize (firstIndex+1) (two (firstIndex+1)) (3*(firstIndex-1)) := by
  classical
  have hp := firstRange.1
  have h := Nat.find_min existsCheap (m := firstIndex-1) (by change firstIndex-1 < firstIndex; omega)
  have dim : firstIndex-1+2 = firstIndex+1 := by omega
  change ¬ HasCircuitSize (firstIndex-1+2) (two (firstIndex-1+2)) (3*(firstIndex-1)) at h
  rw [dim] at h
  exact h

end PEqualNP.Outside.L_meta_147543

open PEqualNP.Outside.L_meta_147543 in
theorem PEqualNP.Outside.L_meta_147543 :
¬ (∀ (n s : ℕ) (A B : (Fin n → Bool) → Bool), (∀ x, B x = true → A x = true) → A ≠ B → (∃ x, A x = false) → (PEqualNP.MetaComplexity.HasCircuitSize (n + 2) (fun x : Fin (n + 2) → Bool => B (fun i : Fin n => x (Fin.castAdd 2 i)) || (A (fun i : Fin n => x (Fin.castAdd 2 i)) && x (Fin.natAdd n 0)) || (A (fun i : Fin n => x (Fin.castAdd 2 i)) && x (Fin.natAdd n 1)) || (x (Fin.natAdd n 0) && x (Fin.natAdd n 1))) (s + 3) ↔ PEqualNP.MetaComplexity.HasCircuitSize (n + 1) (fun x : Fin (n + 1) → Bool => B (fun i : Fin n => x i.castSucc) || (A (fun i : Fin n => x i.castSucc) && x (Fin.last n))) s)) := by
  intro law
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero firstRange.1.ne'
  have source := firstSpec
  have lower := badRestriction
  rw [hj] at source lower
  simp only [Nat.succ_sub_one] at lower
  apply lower
  apply (law (j+1) (3*j) (one (j+1)) (two (j+1))
    (twoOne _) (distinctOne _) ⟨fun _ => false,(zeroInput _).1⟩).mp
  simpa only [nestedEval,Nat.mul_succ,cheap] using source
