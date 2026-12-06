import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_529

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def run (gs : List Gate) (w : List Bool) :=
  gs.foldl (fun s g => s ++ [g.op.eval (g.inputs.map (fun j => s.getD j false))]) w

private def ok (gs : List Gate) :=
  ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set _) ∧ g.inputs.length ≤ 2

private theorem okAppend {gs hs : List Gate} (hg : ok gs) (hh : ok hs) : ok (gs ++ hs) := by
  intro g h
  rcases List.mem_append.mp h with h | h
  · exact hg g h
  · exact hh g h

private theorem runAppend (gs hs : List Gate) (w : List Bool) :
    run (gs ++ hs) w = run hs (run gs w) := by simp [run]

private theorem runLength (gs : List Gate) (w : List Bool) :
    (run gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [run]
  | cons g gs ih =>
    change (run gs (w ++ [_])).length = _
    rw [ih]
    simp
    omega

private theorem runOld (gs : List Gate) (w : List Bool) {j : ℕ} (hj : j < w.length) :
    (run gs w).getD j false = w.getD j false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (run gs (w ++ [_])).getD j false = _
    rw [ih (w ++ [_]) (by simp; omega)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

private abbrev Bit (r : ℕ) := (Fin r → Bool) → Bool

private def Known {r : ℕ} (g : List Gate) (f : Bit r) :=
  ∃ i, i < r + g.length ∧ ∀ x, (run g (List.ofFn x)).getD i false = f x

private def Next (g h : List Gate) (n : ℕ) :=
  ∃ t, h = g ++ t ∧ ok t ∧ t.length ≤ n

private theorem same (g : List Gate) : Next g g 0 :=
  ⟨[], by simp, by simp [ok], by simp⟩

private theorem chain {g h l : List Gate} {a b c : ℕ} (p : Next g h a)
    (q : Next h l b) (bound : a+b ≤ c) : Next g l c := by
  obtain ⟨s,rfl,hs,ha⟩ := p
  obtain ⟨t,rfl,ht,hb⟩ := q
  exact ⟨s++t, List.append_assoc .., okAppend hs ht, by simp; omega⟩

private theorem carry {r : ℕ} {g h : List Gate} {n : ℕ} (p : Next g h n)
    {f : Bit r} (hf : Known g f) : Known h f := by
  obtain ⟨t,rfl,_,_⟩ := p
  obtain ⟨i,hi,he⟩ := hf
  refine ⟨i, by simp; omega, fun x => ?_⟩
  rw [runAppend, runOld _ _ (by simpa [runLength] using hi), he]

private theorem gate {r : ℕ} (g : List Gate) (op : GateOp)
    (hop : op ∈ ({GateOp.and, GateOp.or} : Set _))
    (w : List ℕ) (hw : w.length ≤ 2) (f : Bit r)
    (hf : ∀ x, op.eval (w.map (fun i => (run g (List.ofFn x)).getD i false)) = f x) :
    ∃ h, Next g h 1 ∧ Known h f := by
  refine ⟨g ++ [⟨op,w⟩], ⟨_,rfl,?_,by simp⟩,r+g.length,by simp,?_⟩
  · intro j hj
    obtain rfl := List.mem_singleton.mp hj
    exact ⟨hop, hw⟩
  · intro x
    rw [runAppend]
    change ((run g (List.ofFn x)) ++ [_]).getD _ false = _
    rw [show r+g.length = (run g (List.ofFn x)).length by simp [runLength]]
    simpa [List.getD_eq_getElem?_getD] using hf x

private theorem andG {r : ℕ} {g : List Gate} {a b : Bit r}
    (ha : Known g a) (hb : Known g b) :
    ∃ h, Next g h 1 ∧ Known h (fun x => a x && b x) := by
  obtain ⟨i,_,hi⟩ := ha
  obtain ⟨j,_,hj⟩ := hb
  exact gate g .and (by simp) [i,j] (by simp) _ (by intro x; simp only [List.map_cons, List.map_nil, hi, hj]; simp [GateOp.eval])

private theorem orG {r : ℕ} {g : List Gate} {a b : Bit r}
    (ha : Known g a) (hb : Known g b) :
    ∃ h, Next g h 1 ∧ Known h (fun x => a x || b x) := by
  obtain ⟨i,_,hi⟩ := ha
  obtain ⟨j,_,hj⟩ := hb
  exact gate g .or (by simp) [i,j] (by simp) _ (by intro x; simp only [List.map_cons, List.map_nil, hi, hj]; simp [GateOp.eval])

private theorem lookup {xs ys : List Bool} (h : List.Forall₂ (· ≤ ·) xs ys) (i : ℕ) :
    xs.getD i false ≤ ys.getD i false := by
  induction h generalizing i with
  | nil => exact le_rfl
  | cons hab _ ih => cases i with
    | zero => exact hab
    | succ i => exact ih i

private theorem inputs {n : ℕ} {x y : Fin n → Bool} (h : ∀ i, x i ≤ y i) :
    List.Forall₂ (· ≤ ·) (List.ofFn x) (List.ofFn y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    exact .cons (h 0) (ih (fun i => h i.succ))

private def step (w : List Bool) (g : Gate) :=
  w ++ [g.op.eval (g.inputs.map (fun i => w.getD i false))]

private theorem gatesMono (gs : List Gate)
    (hm : ∀ g ∈ gs, g.op = .and ∨ g.op = .or) {x y : List Bool}
    (h : List.Forall₂ (· ≤ ·) x y) :
    List.Forall₂ (· ≤ ·) (gs.foldl step x) (gs.foldl step y) := by
  induction gs generalizing x y with
  | nil => exact h
  | cons g gs ih =>
    apply ih (fun k hk => hm k (List.mem_cons_of_mem _ hk))
    apply List.rel_append h
    apply List.Forall₂.cons _ .nil
    apply Bool.le_iff_imp.mpr
    rcases hm g (by simp) with ha | ho
    · simp [ha, GateOp.eval, List.all_eq_true]
      intro hall i hi
      exact Bool.le_iff_imp.mp (lookup h i) (hall i hi)
    · simp [ho, GateOp.eval, List.any_eq_true]
      intro i hi hv
      exact ⟨i, hi, Bool.le_iff_imp.mp (lookup h i) hv⟩

private theorem constG {r : ℕ} (g : List Gate) (b : Bool) :
    ∃ h, Next g h 1 ∧ Known h (fun _ : Fin r → Bool => b) := by
  cases b with
  | false => exact gate g .or (by simp) [] (by simp) _ (by intro; rfl)
  | true => exact gate g .and (by simp) [] (by simp) _ (by intro; rfl)

private theorem synth {r k : ℕ} (f : Bit k) (hf : Monotone f) (v : Fin k → Bit r)
    (g : List Gate) (hv : ∀ i, Known g (v i)) :
    ∃ h, Next g h (k * 2^k + 1) ∧ Known h (fun x => f (fun i => v i x)) := by
  induction k generalizing g with
  | zero =>
    have he (x : Fin r → Bool) : (fun i => v i x) = (fun _ => false) := funext fun i => i.elim0
    simpa only [he, Nat.zero_mul, Nat.zero_add] using constG (r := r) g (f (fun _ => false))
  | succ k ih =>
    by_cases hk : k = 0
    · subst k
      let lo := f (fun _ => false)
      let hi := f (fun _ => true)
      have he (x : Fin r → Bool) : (fun i => v i x) = (fun _ => v 0 x) :=
        funext fun i => congrArg (fun j => v j x) (by apply Fin.ext; simp)
      have hle : lo ≤ hi := hf (fun _ => Bool.false_le _)
      by_cases eq : lo = hi
      · obtain ⟨h,p,q⟩ := constG (r := r) g lo
        refine ⟨h, chain p (same h) (by decide), ?_⟩
        convert q using 1
        funext x
        rw [he]
        cases v 0 x
        · rfl
        · exact eq.symm
      · have h0 : lo = false := by cases h : lo <;> cases j : hi <;> simp_all [Bool.le_iff_imp]
        have h1 : hi = true := by cases h : lo <;> cases j : hi <;> simp_all [Bool.le_iff_imp]
        refine ⟨g, chain (same g) (same g) (by decide), ?_⟩
        convert hv 0 using 1
        funext x
        rw [he]
        cases v 0 x
        · exact h0
        · exact h1
    · let low : Bit k := fun z => f (Fin.cons false z)
      let high : Bit k := fun z => f (Fin.cons true z)
      have hm (b : Bool) : Monotone (fun z : Fin k → Bool => f (Fin.cons b z)) :=
        fun _ _ h => hf (Fin.cons_le_cons.mpr ⟨le_rfl, h⟩)
      let tail := fun i : Fin k => v i.succ
      obtain ⟨g₁,p,u⟩ := ih low (hm false) tail g (fun i => hv i.succ)
      obtain ⟨g₂,q,w⟩ := ih high (hm true) tail g₁ (fun i => carry p (hv i.succ))
      obtain ⟨g₃,s,t⟩ := andG (carry q (carry p (hv 0))) w
      obtain ⟨g₄,j,z⟩ := orG (carry s (carry q u)) t
      refine ⟨g₄, chain (chain (chain p q (le_refl _)) s (le_refl _)) j ?_, ?_⟩
      · have hpow : 2^1 ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
        rw [pow_succ, Nat.succ_mul, ← Nat.mul_assoc]
        omega
      · convert z using 1
        funext x
        let y := fun i => tail i x
        have hrec : Fin.cons (v 0 x) y = (fun i => v i x) :=
          Fin.cons_self_tail (fun i => v i x)
        have hl : low y ≤ high y := hf (Fin.cons_le_cons.mpr ⟨by decide, le_rfl⟩)
        change f (fun i => v i x) = (low y || (v 0 x && high y))
        rw [← hrec]
        cases v 0 x with
        | false => simp [low]
        | true =>
          change high y = (low y || (true && high y))
          cases h : low y <;> cases h' : high y <;> simp_all [Bool.le_iff_imp]

private theorem build {k : ℕ} (f : Bit k) (hf : Monotone f) :
    ∃ C : Circuit, Monotone2 C ∧ (∀ y, C.eval (List.ofFn y) = f y) ∧
      C.size ≤ k * 2^k + 1 := by
  obtain ⟨g,p,i,_,h⟩ := synth f hf (fun i x => x i) [] (fun i =>
    ⟨i.val, by simp, by
      intro x
      change (List.ofFn x).getD i.val false = x i
      rw [List.getD_eq_getElem _ _ (by simp)]
      simp⟩)
  obtain ⟨t,ht,hok,hlen⟩ := p
  simp only [List.nil_append] at ht
  subst g
  exact ⟨⟨t, i⟩, by simpa [Monotone2, ok] using hok, h, by simpa [Circuit.size] using hlen⟩

private def rho {m k r : ℕ} (j : Fin m) (y : Fin k → Bool) (a : Fin r → Bool)
    (p : Fin (m * k + r)) : Bool :=
  if (p : ℕ) < m * k then
    (if (p : ℕ) / k < (j : ℕ) then true
     else if (j : ℕ) < (p : ℕ) / k then false
     else (List.ofFn y).getD ((p : ℕ) % k) false)
  else (List.ofFn a).getD ((p : ℕ) - m * k) false

private theorem rhoMono {m k r : ℕ} (j : Fin m) (a : Fin r → Bool)
    {x y : Fin k → Bool} (h : x ≤ y) : rho j x a ≤ rho j y a := by
  intro p
  unfold rho
  split
  · split
    · exact le_rfl
    · split
      · exact le_rfl
      · exact lookup (inputs h) _
  · exact le_rfl

private theorem countMono {x y : List Bool} (h : List.Forall₂ (· ≤ ·) x y) :
    x.count true ≤ y.count true := by
  induction h with
  | nil => exact le_rfl
  | @cons a b _ _ hab _ ih =>
    rw [List.count_cons, List.count_cons]
    apply Nat.add_le_add ih
    cases a <;> cases b <;> simp_all [Bool.le_iff_imp]

private theorem endpoint {m k r : ℕ} (j : Fin m) (a : Fin r → Bool) (b : Bool)
    (h : ∀ i : Fin (m*k), rho j (fun _ : Fin k => b) a (i.castLE (Nat.le_add_right ..)) = b) :
    List.ofFn (rho j (fun _ : Fin k => b) a) = List.replicate (m*k) b ++ List.ofFn a := by
  rw [List.ofFn_add]
  congr 1
  · rw [← List.ofFn_const]
    exact congrArg List.ofFn (funext h)
  · apply congrArg List.ofFn
    funext i
    simp [rho, Fin.natAdd, i.isLt]

private theorem width {m k r e W : ℕ} (hm : 1 ≤ m) (a : Fin m → Fin r → Bool)
    (ha : ∀ i j, i ≤ j → ∀ u, a i u = true → a j u = true)
    (hw : ∀ (j : Fin m) (y : Fin k → Bool), e ≤ (List.ofFn (rho j y (a j))).count true ∧
      (List.ofFn (rho j y (a j))).count true + 1 ≤ e + W) : m*k+1 ≤ W := by
  let first : Fin m := ⟨0,by omega⟩
  let last : Fin m := ⟨m-1,by omega⟩
  have l := (hw first (fun _ => false)).1
  have u := (hw last (fun _ => true)).2
  rw [endpoint] at l
  · simp only [List.count_append, List.count_replicate] at l
    simp only [Bool.false_beq, Bool.not_true, Bool.false_eq_true, ite_false, Nat.zero_add] at l
    rw [endpoint] at u
    · simp only [List.count_append, List.count_replicate, beq_self_eq_true, ite_true] at u
      have hle := countMono (inputs (x := a first) (y := a last)
        (fun i => Bool.le_iff_imp.mpr (ha first last (Nat.zero_le _) i)))
      omega
    · intro i
      have hk : 0 < k := by by_contra! he; have := i.isLt; simp_all
      have hd := (Nat.div_lt_iff_lt_mul hk).2 i.isLt
      have hmod := Nat.mod_lt i.val hk
      simp [rho, i.isLt, last, show ¬ m-1 < i.val/k by omega, hmod]
  · intro i
    simp [rho, first, i.isLt, List.ofFn_const, List.getD_eq_getElem?_getD,
      List.getElem?_replicate]
    split <;> simp

end PEqualNP.Outside.L_clb_529

theorem PEqualNP.Outside.L_clb_529 : ∀ (m k r e W : ℕ) (Γ : PEqualNP.CircuitLowerBounds.Circuit) (o : Fin m → ℕ) (a : Fin m → Fin r → Bool),
  1 ≤ m → PEqualNP.MetaComplexity.Monotone2 Γ →
  (∀ j j' : Fin m, j ≤ j' → ∀ u : Fin r, a j u = true → a j' u = true) →
  (∀ (j : Fin m) (y : Fin k → Bool),
    e ≤ (List.ofFn (fun p : Fin (m * k + r) =>
          if (p : ℕ) < m * k then
            (if (p : ℕ) / k < (j : ℕ) then true
             else if (j : ℕ) < (p : ℕ) / k then false
             else (List.ofFn y).getD ((p : ℕ) % k) false)
          else (List.ofFn (a j)).getD ((p : ℕ) - m * k) false)).count true ∧
    (List.ofFn (fun p : Fin (m * k + r) =>
          if (p : ℕ) < m * k then
            (if (p : ℕ) / k < (j : ℕ) then true
             else if (j : ℕ) < (p : ℕ) / k then false
             else (List.ofFn y).getD ((p : ℕ) % k) false)
          else (List.ofFn (a j)).getD ((p : ℕ) - m * k) false)).count true + 1 ≤ e + W) →
  m * k + 1 ≤ W ∧
  ∃ D : Fin m → PEqualNP.CircuitLowerBounds.Circuit,
    (∀ j : Fin m, PEqualNP.MetaComplexity.Monotone2 (D j) ∧
      ∀ y : Fin k → Bool,
        (D j).eval (List.ofFn y) =
          (Γ.wires (List.ofFn (fun p : Fin (m * k + r) =>
            if (p : ℕ) < m * k then
              (if (p : ℕ) / k < (j : ℕ) then true
               else if (j : ℕ) < (p : ℕ) / k then false
               else (List.ofFn y).getD ((p : ℕ) % k) false)
            else (List.ofFn (a j)).getD ((p : ℕ) - m * k) false))).getD (o j) false) ∧
    ∑ j : Fin m, (D j).size ≤ (W - 1) * 2 ^ (W - 1) + m := by
  open PEqualNP.Outside.L_clb_529 in
  intro m k r e W Γ o a hm hΓ ha hw
  have hw' := width hm a ha hw
  refine ⟨hw', ?_⟩
  let f (j : Fin m) : Bit k := fun y => (Γ.wires (List.ofFn (rho j y (a j)))).getD (o j) false
  have mono (j : Fin m) : Monotone (f j) := by
    intro x y h
    apply lookup (gatesMono Γ.gates _ (inputs (rhoMono j (a j) h)))
    intro g hg
    simpa using (hΓ g hg).1
  choose D hD he hs using fun j => build (f j) (mono j)
  refine ⟨D, fun j => ⟨hD j, he j⟩, ?_⟩
  have hmk : m*k ≤ W-1 := by omega
  have hk : k ≤ W-1 := le_trans (by simpa using Nat.mul_le_mul_right k hm) hmk
  calc
    _ ≤ ∑ _j : Fin m, (k * 2^k + 1) := Finset.sum_le_sum (fun j _ => hs j)
    _ = (m*k) * 2^k + m := by simp [Nat.mul_add, Nat.mul_assoc]
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul hmk (Nat.pow_le_pow_right (by decide) hk)) _
