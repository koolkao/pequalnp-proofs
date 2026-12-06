import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28382

private abbrev Perm (k : ℕ) := Equiv.Perm (Fin (k+1))
private abbrev Obs (k : ℕ) := Fin k × Fin (k+1) × (Fin (k+1) → Fin (k+1) → Bool)
private def col {k} (v : Obs k) (p : Perm k) := v.2.2 (p v.1.castSucc) (p.symm v.2.1)
private def miss {k} (p : Perm k) := p (Fin.last k)
private def good {k} (v : Obs k) (p : Perm k) := miss p ≠ v.2.1

private def sat {k} (v : ℕ → Obs k) (C : Finset (ℕ × Bool)) : Prop :=
  ∀ p : Perm k, (∀ l ∈ C, good (v l.1) p) → ∃ l ∈ C, col (v l.1) p = l.2

private theorem resolve {k w : ℕ} (hw : 2*w+3 < k) (v : ℕ → Obs k)
    (A B : Finset (ℕ × Bool)) (x : ℕ)
    (ha : sat v A) (hb : sat v B)
    (hc : (A.erase (x,true) ∪ B.erase (x,false)).card ≤ w) :
    sat v (A.erase (x,true) ∪ B.erase (x,false)) := by
  classical
  let C := A.erase (x,true) ∪ B.erase (x,false)
  change C.card ≤ w at hc
  intro p hp
  change ∀ l ∈ C, good (v l.1) p at hp
  let bad := (C.image fun l => p (v l.1).1.castSucc) ∪ (C.image fun l => (v l.1).2.1) ∪
    {(v x).2.1, miss p}
  have hbad : bad.card < Fintype.card (Fin (k+1)) := by
    have h₁ := Finset.card_union_le (C.image fun l => p (v l.1).1.castSucc) (C.image fun l => (v l.1).2.1)
    have h₂ := Finset.card_union_le ((C.image fun l => p (v l.1).1.castSucc) ∪
      (C.image fun l => (v l.1).2.1)) {(v x).2.1, miss p}
    have h₃ := Finset.card_image_le (s := C) (f := fun l => p (v l.1).1.castSucc)
    have h₄ := Finset.card_image_le (s := C) (f := fun l => (v l.1).2.1)
    have h₅ := Finset.card_insert_le (v x).2.1 ({miss p} : Finset _)
    simp only [Finset.card_singleton, Fintype.card_fin] at *
    dsimp only [bad]
    omega
  obtain ⟨z,hz⟩ : ∃ z, z ∉ bad := by
    by_contra! h
    have e : bad = Finset.univ := Finset.eq_univ_of_forall h
    simp [e] at hbad
  simp only [bad, Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton,
    not_or] at hz
  let q := p.trans (Equiv.swap (miss p) z)
  have hm : miss q = z := by simp [miss, q]
  have liftG (l) (hl : l ∈ C) : good (v l.1) q := by
    rw [good, hm]
    exact fun h => hz.1.2 ⟨l, hl, h.symm⟩
  have same (l) (hl : l ∈ C) : col (v l.1) p = col (v l.1) q := by
    apply congrArg₂ (v l.1).2.2
    · change _ = Equiv.swap (miss p) z _
      exact (Equiv.swap_apply_of_ne_of_ne (fun h => Fin.castSucc_ne_last _ (p.injective h))
        (fun h => hz.1.1 ⟨l,hl,h⟩)).symm
    · change _ = p.symm ((Equiv.swap (miss p) z).symm _)
      rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne (Ne.symm (hp l hl))
        (fun h => hz.1.2 ⟨l,hl,h⟩)]
  have gx : good (v x) q := by simpa [good, hm] using hz.2.1
  have part (S : Finset (ℕ × Bool)) (b : Bool) (hS : sat v S)
      (sub : S.erase (x,b) ⊆ C) (hx : col (v x) q ≠ b) :
      ∃ l ∈ C, col (v l.1) p = l.2 := by
    have gs (l) (hl : l ∈ S) : good (v l.1) q := by
      by_cases he : l = (x,b)
      · exact he ▸ gx
      · exact liftG l (sub (Finset.mem_erase.mpr ⟨he,hl⟩))
    obtain ⟨l, hl, he⟩ := hS q gs
    have ne : l ≠ (x,b) := by rintro rfl; exact hx he
    have hC := sub (Finset.mem_erase.mpr ⟨ne,hl⟩)
    exact ⟨l,hC,(same l hC).trans he⟩
  cases hx : col (v x) q
  · exact part A true ha Finset.subset_union_left (by simp [hx])
  · exact part B false hb Finset.subset_union_right (by simp [hx])


private def Near (d : Bool) (i j : ℕ) := j = i ∨ if d then j = i+1 else j+1 = i
private def Step {k} (d : Bool) (A B : List (Obs k)) := A.length = B.length ∧
  ∀ i a, A[i]? = some a → ∀ p, good a p →
    ∃ j b, B[j]? = some b ∧ Near d i j ∧ col a p = col b p
private abbrev Moves {k} := Relation.ReflTransGen (fun A B : List (Obs k) => ∃ d, Step d A B)
private theorem stepCtx {k d} {A B : List (Obs k)} (h : Step d A B) (L R) :
    Step d (L ++ A ++ R) (L ++ B ++ R) := by
  refine ⟨by simp [h.1], ?_⟩
  intro i a ha p hp
  by_cases hl : i < L.length
  · refine ⟨i,a,?_,Or.inl rfl,rfl⟩
    simpa [List.append_assoc, List.getElem?_append_left hl] using ha
  by_cases hm : i < (L ++ A).length
  · have hi : i - L.length < A.length := by simp at hm; omega
    have e : A[i-L.length]? = some a := by
      rw [List.getElem?_append_left hm,List.getElem?_append_right (by omega)] at ha
      exact ha
    obtain ⟨j,b,hj,hn,he⟩ := h.2 _ _ e p hp
    have jb : j < B.length := (List.getElem?_eq_some_iff.mp hj).1
    refine ⟨L.length+j,b,?_,?_,he⟩
    · rw [List.getElem?_append_left (by simp; omega),List.getElem?_append_right (by omega)]
      simpa using hj
    · cases d <;> simp_all [Near] <;> omega
  · refine ⟨i,a,?_,Or.inl rfl,rfl⟩
    rw [List.getElem?_append_right (by simpa [← h.1] using Nat.le_of_not_gt hm)]
    rw [List.getElem?_append_right (Nat.le_of_not_gt hm)] at ha
    simpa [← h.1] using ha

private theorem ctx {k} {A B : List (Obs k)} (h : Moves A B) (L R) :
    Moves (L ++ A ++ R) (L ++ B ++ R) := by
  induction h with
  | refl => exact .refl
  | tail _ s ih => exact ih.tail ⟨s.choose,stepCtx s.choose_spec L R⟩

private theorem point {k} {A B : List (Obs k)} (h : A.length = B.length)
    (eqv : ∀ i (hi : i < A.length) p, good A[i] p →
      col A[i] p = col (B[i]'(h ▸ hi)) p) : Moves A B := by
  apply Relation.ReflTransGen.single
  refine ⟨true,h,?_⟩
  intro i a ha p hp
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp ha
  exact ⟨i,_,List.getElem?_eq_getElem (h ▸ hi), Or.inl rfl, eqv i hi p hp⟩


private def pack {k} (i : Fin k) (j : Fin (k+1)) (n : ℕ)
    (f : ℕ → Fin (k+1) → Fin (k+1) → Bool) : List (Obs k) :=
  (List.range n).map fun r => (i,j,f r)

private def word (m : ℕ) (r : ℕ) : Bool := decide (r = 1 ∧ 0 < m ∨ r = 3 ∧ 1 < m)
private def ends (dir : Bool) (m c : ℕ) (r : ℕ) :=
  if dir then (if r < 3 then word c r else word m (r-3))
  else (if r < 5 then word m r else word c (r-5))

private def bridge (d : Bool) (m c n b t : ℕ) : ℕ :=
  match d,m,c,n,b with
  | false,0,0,0,0 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][t]?.getD 0
  | false,0,1,0,1 => [64, 32, 16, 8, 4, 2, 2, 2, 2, 2, 2, 2, 2][t]?.getD 0
  | false,0,1,1,0 => [64, 32, 16, 8, 4, 2, 2, 2, 2, 2, 4, 8, 16][t]?.getD 0
  | false,1,0,0,1 => [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2][t]?.getD 0
  | false,1,0,1,0 => [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 8, 16][t]?.getD 0
  | false,1,1,1,1 => [66, 34, 18, 10, 10, 10, 10, 10, 10, 10, 10, 10, 18][t]?.getD 0
  | false,1,1,2,0 => [66, 34, 18, 10, 10, 10, 10, 10, 10, 10, 20, 40, 80][t]?.getD 0
  | false,2,0,1,1 => [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 18][t]?.getD 0
  | false,2,0,2,0 => [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 20, 40, 80][t]?.getD 0
  | false,2,1,2,1 => [74, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 82][t]?.getD 0
  | true,0,0,0,0 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][t]?.getD 0
  | true,0,1,0,1 => [2, 2, 2, 2, 2, 2, 2, 2, 4, 8, 16, 32, 64][t]?.getD 0
  | true,0,1,1,0 => [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2][t]?.getD 0
  | true,1,0,0,1 => [16, 8, 4, 2, 2, 2, 2, 2, 4, 8, 16, 32, 64][t]?.getD 0
  | true,1,0,1,0 => [16, 8, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2][t]?.getD 0
  | true,1,1,1,1 => [18, 10, 10, 10, 10, 10, 10, 10, 10, 10, 18, 34, 66][t]?.getD 0
  | true,1,1,2,0 => [18, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10][t]?.getD 0
  | true,2,0,1,1 => [80, 40, 20, 10, 10, 10, 10, 10, 10, 10, 18, 34, 66][t]?.getD 0
  | true,2,0,2,0 => [80, 40, 20, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10][t]?.getD 0
  | true,2,1,2,1 => [82, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 74][t]?.getD 0
  | _,_,_,_,_ => 0

private theorem bridgeCert : ∀ (d : Bool) (m : Fin 3) (c : Fin 2) (n : Fin 3) (b : Fin 2),
    m.val+c.val = n.val+b.val →
    (∀ r : Fin 8, (bridge d m c n b 0).testBit r = ends d m c r ∧
      (bridge d m c n b 12).testBit r = ends (!d) n b r) ∧
    ∀ (t : Fin 12) (r : Fin 8), ∃ s : Fin 8,
      (s.val = r.val ∨ (if t.val < 6 then s.val+1 = r.val else s.val = r.val+1)) ∧
      (bridge d m c n b t).testBit r = (bridge d m c n b (t+1 : ℕ)).testBit s := by
  decide +kernel

private theorem packStep {k} {i : Fin k} {j : Fin (k+1)} {n : ℕ} {d : Bool}
    {f g : ℕ → Fin (k+1) → Fin (k+1) → Bool}
    (h : ∀ r < n, ∀ p : Perm k, miss p ≠ j → ∃ s < n, Near d r s ∧
      f r (p i.castSucc) (p.symm j) = g s (p i.castSucc) (p.symm j)) :
    Step d (pack i j n f) (pack i j n g) := by
  refine ⟨by simp [pack],?_⟩
  intro r a ha p hp
  obtain ⟨hr,rfl⟩ := List.getElem?_eq_some_iff.mp ha
  simp only [pack,List.length_map,List.length_range] at hr
  simp only [pack,List.getElem_map,List.getElem_range] at hp ⊢
  obtain ⟨s,hs,hn,he⟩ := h r hr p hp
  exact ⟨s,(i,j,g s),by simp [hs],hn,he⟩

private theorem gate {k} (i : Fin k) (j : Fin (k+1)) (d : Bool)
    (m n : Fin (k+1) → Fin 3) (c b : Fin (k+1) → Fin 2)
    (bal : ∀ p : Perm k, miss p ≠ j →
      (m (p i.castSucc)).val + (c (p.symm j)).val =
      (n (p i.castSucc)).val + (b (p.symm j)).val) :
    Moves (pack i j 8 fun r x y => ends d (m x) (c y) r)
      (pack i j 8 fun r x y => ends (!d) (n x) (b y) r) := by
  let V t := pack i j 8 fun r x y => (bridge d (m x) (c y) (n x) (b y) t).testBit r
  have path (t) (ht : t ≤ 12) : Moves (V 0) (V t) := by
    induction t with
    | zero => exact .refl
    | succ t ih =>
      apply (ih (by omega)).tail
      refine ⟨decide (6 ≤ t),packStep ?_⟩
      intro r hr p hp
      obtain ⟨s,hn,he⟩ := (bridgeCert d _ _ _ _ (bal p hp)).2 ⟨t,by omega⟩ ⟨r,hr⟩
      refine ⟨s,s.isLt,?_,he⟩
      by_cases h : t < 6
      · simpa [Near,h,show ¬ 6 ≤ t by omega] using hn
      · simpa [Near,h,show 6 ≤ t by omega] using hn
  have first : Moves (pack i j 8 fun r x y => ends d (m x) (c y) r) (V 0) := by
    apply Relation.ReflTransGen.single
    refine ⟨true,packStep ?_⟩
    intro r hr p hp
    exact ⟨r,hr,Or.inl rfl,((bridgeCert d _ _ _ _ (bal p hp)).1 ⟨r,hr⟩).1.symm⟩
  apply (first.trans (path 12 le_rfl)).trans
  apply Relation.ReflTransGen.single
  refine ⟨true,packStep ?_⟩
  intro r hr p hp
  exact ⟨r,hr,Or.inl rfl,((bridgeCert d _ _ _ _ (bal p hp)).1 ⟨r,hr⟩).2⟩

private def row {k} (i : Fin k) (m : Fin (k+1) → Fin 3) :=
  pack i 0 5 fun r x _ => word (m x) r
private def car {k} [NeZero k] (j : Fin (k+1)) (c : Fin (k+1) → Fin 2) :=
  pack 0 j 3 fun r _ y => word (c y) r
private def joinW {k} [NeZero k] (i : Fin k) (j : Fin (k+1)) (d : Bool) (m c) :=
  if d then car j c ++ row i m else row i m ++ car j c

private theorem repack {k} [NeZero k] (i : Fin k) (j : Fin (k+1)) (d : Bool) (m c) :
    let A := joinW i j d m c
    let B := pack i j 8 fun r x y => ends d (m x) (c y) r
    Moves A B ∧ Moves B A := by
  dsimp only
  have len : (joinW i j d m c).length = 8 := by
    cases d <;> simp [joinW,car,row,pack]
  have e (r) (hr : r < 8) (p : Perm k) :
      col ((joinW i j d m c)[r]'(len ▸ hr)) p = ends d (m (p i.castSucc)) (c (p.symm j)) r := by
    cases d <;> simp only [joinW,Bool.false_eq_true,ite_false,ite_true,ends]
    · by_cases lt : r < 5
      · rw [List.getElem_append_left (by simpa [row,pack] using lt)]
        simp [col,row,pack,lt]
      · rw [List.getElem_append_right (by simpa [row,pack] using Nat.le_of_not_gt lt)]
        simp [col,car,row,pack,lt]
    · by_cases lt : r < 3
      · rw [List.getElem_append_left (by simpa [car,pack] using lt)]
        simp [col,car,pack,lt]
      · rw [List.getElem_append_right (by simpa [car,pack] using Nat.le_of_not_gt lt)]
        simp [col,car,row,pack,lt]
  constructor
  · apply point (by simpa [pack] using len)
    intro r hr p _
    simpa [col,pack] using e r (len ▸ hr) p
  · apply point (by simpa [pack] using len.symm)
    intro r hr p _
    simpa [col,pack] using (e r (by simpa [pack] using hr) p).symm

private theorem block {k} [NeZero k] (i : Fin k) (j : Fin (k+1)) (d : Bool)
    (m n : Fin (k+1) → Fin 3) (c b : Fin (k+1) → Fin 2)
    (bal : ∀ p : Perm k, miss p ≠ j →
      (m (p i.castSucc)).val + (c (p.symm j)).val =
      (n (p i.castSucc)).val + (b (p.symm j)).val) :
    Moves (joinW i j d m c) (joinW i j (!d) n b) :=
  ((repack i j d m c).1.trans (gate i j d m n c b bal)).trans (repack i j (!d) n b).2

private def bit (P : Prop) [Decidable P] : Fin 2 := if P then 1 else 0
private def cnt (a b : Fin 2) : Fin 3 := ⟨a.val+b.val,by omega⟩
private def bef {k} (j : ℕ) (i : Fin k) (x : Fin (k+1)) :=
  cnt (bit (j ≤ i.val)) (bit (x.val < j))
private def mid {k} (j : ℕ) (i : Fin k) (x : Fin (k+1)) :=
  cnt (bit (j < i.val)) (bit (x.val < j))

private def rows {k} (f : Fin k → Fin (k+1) → Fin 3) (L : List (Fin k)) := L.flatMap fun i => row i (f i)
private def ids (k : ℕ) := List.finRange k

private theorem sweep {k} [NeZero k] (j : Fin (k+1)) (lo : ℕ) (L : List (Fin k))
    (ord : ∀ t (ht : t < L.length), (L[t]).val = lo+t)
    (dir : Bool) (f g : Fin k → Fin (k+1) → Fin 3)
    (c : ℕ → Fin (k+1) → Fin 2)
    (h : ∀ i ∈ L, ∀ p : Perm k, miss p ≠ j →
      (f i (p i.castSucc)).val + (c (if dir then i.val else i.val+1) (p.symm j)).val =
      (g i (p i.castSucc)).val + (c (if dir then i.val+1 else i.val) (p.symm j)).val) :
    if dir then Moves (car j (c lo) ++ rows f L) (rows g L ++ car j (c (lo+L.length)))
    else Moves (rows f L ++ car j (c (lo+L.length))) (car j (c lo) ++ rows g L) := by
  induction L generalizing lo with
  | nil => cases dir <;> simp [rows, Relation.ReflTransGen.refl]
  | cons a L ih =>
    have ea : a.val = lo := by exact (ord 0 (by simp)).trans (Nat.add_zero lo)
    have order (t) (ht : t < L.length) : (L[t]).val = lo+1+t := by
      change ((a::L)[t+1]'(by simpa using ht) : Fin k).val = _
      exact (ord (t+1) (by simpa using ht)).trans (by omega)
    have tail := ih (lo+1) order (fun i hi => h i (List.mem_cons_of_mem _ hi))
    have head := block a j dir (f a) (g a) (c (if dir then a.val else a.val+1))
      (c (if dir then a.val+1 else a.val)) (h a (by simp))
    cases dir
    · simp only [Bool.false_eq_true,ite_false,Bool.not_false,joinW,ite_true,ea] at head
      simp only [Bool.false_eq_true,ite_false] at tail ⊢
      have x := ctx tail (row a (f a)) []
      have y := ctx head [] (rows g L)
      simp only [List.append_nil,List.nil_append,List.append_assoc] at x y
      simpa only [rows,List.flatMap_cons,List.length_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm 1] using x.trans y
    · simp only [ite_true,Bool.not_true,joinW,Bool.false_eq_true,ite_false,ea] at head
      simp only [ite_true] at tail ⊢
      have x := ctx head [] (rows f L)
      have y := ctx tail (row a (g a)) []
      simp only [List.append_nil,List.nil_append,List.append_assoc] at x y
      simpa only [rows,List.flatMap_cons,List.length_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm 1] using x.trans y

private theorem up {k} [NeZero k] (j : Fin (k+1)) :
    Moves (rows (bef j) (ids k) ++ car j (fun _ => 0))
      (car j (fun _ => bit (j.val < k)) ++ rows (mid j) (ids k)) := by
  let c (r : ℕ) (_ : Fin (k+1)) := bit (r ≤ j.val ∧ j.val < k)
  have h := sweep j 0 (ids k) (by simp [ids]) false (bef j) (mid j) c (by
    intro i _ p _
    have hi := i.isLt
    simp only [bef,mid,cnt,c,bit,Bool.false_eq_true,ite_false]
    split_ifs <;> simp_all <;> omega)
  have e : c k = fun _ => 0 := by funext x; simp [c,bit]
  change Moves (rows (bef j) (ids k) ++ car j (c (0+(ids k).length)))
    (car j (c 0) ++ rows (mid j) (ids k)) at h
  rw [show 0+(ids k).length = k by simp [ids],e,
    show c 0 = (fun _ => bit (j.val < k)) by funext x; simp [c]] at h
  exact h

private theorem down {k} [NeZero k] (j : Fin (k+1)) :
    Moves (car j (fun _ => 1) ++ rows (mid j) (ids k))
      (rows (bef (j.val+1)) (ids k) ++ car j (fun _ => 0)) := by
  let c (r : ℕ) (y : Fin (k+1)) := bit (r ≤ y.val ∧ r < k)
  have h := sweep j 0 (ids k) (by simp [ids]) true (mid j) (bef (j.val+1)) c (by
    intro i _ p hp
    have hi := i.isLt
    have hy : (p.symm j).val < k := by
      by_contra! h
      have e : p.symm j = Fin.last k := Fin.ext (by simp; omega)
      exact hp (by rw [miss,← e,p.apply_symm_apply])
    have iff : (p i.castSucc).val = j.val ↔ (p.symm j).val = i.val := by
      change _ ↔ (p.symm j).val = i.castSucc.val
      rw [← Fin.ext_iff, ← Fin.ext_iff]
      exact ⟨fun e => by simp [← e], fun e => by simp [← e]⟩
    simp only [bef,mid,cnt,c,bit,ite_true]
    split_ifs <;> simp_all <;> omega)
  have hk := NeZero.pos k
  have e : c k = fun _ => 0 := by funext x; simp [c,bit]
  have z : c 0 = fun _ => 1 := by funext x; simp [c,bit,hk]
  change Moves (car j (c 0) ++ rows (mid j) (ids k))
    (rows (bef (j.val+1)) (ids k) ++ car j (c (0+(ids k).length))) at h
  rw [show 0+(ids k).length = k by simp [ids],e,z] at h
  exact h

private def base {k : ℕ} [NeZero k] (j : ℕ) :=
  rows (bef (k := k) j) (ids k) ++ car (k := k) 0 (fun _ => 0)

private theorem changeCar {k} [NeZero k] (j l : Fin (k+1)) (n : Fin 2) :
    Moves (car j fun _ => n) (car l fun _ => n) := by
  apply point (by simp [car,pack])
  intro r hr p _
  simp [col,car,pack]

private theorem stage {k} [NeZero k] (j : Fin (k+1)) (hj : j.val < k) :
    Moves (base (k := k) j) (base (k := k) (j.val+1)) := by
  have a := ctx (changeCar 0 j 0) (rows (bef j) (ids k)) []
  have b := up j
  have c := down j
  have e := ctx (changeCar j 0 0) (rows (bef (j.val+1)) (ids k)) []
  simp only [List.append_nil] at a e
  simp only [bit,hj,ite_true] at b
  exact ((a.trans b).trans c).trans e

private def hot {k} [NeZero k] (j : Fin (k+1)) := pack (0 : Fin k) j 3 fun r _ _ => decide (r=0)
private theorem spark {k} [NeZero k] (j : Fin (k+1)) :
    Moves (car j fun _ => 0) (hot j) ∧ Moves (hot j) (car j fun _ => 1) := by
  constructor <;> apply Relation.ReflTransGen.single <;> refine ⟨true,packStep ?_⟩ <;>
    intro r hr p _
  · interval_cases r
    · exact ⟨1,by decide,Or.inr rfl,rfl⟩
    · exact ⟨1,by decide,Or.inl rfl,rfl⟩
    · exact ⟨2,by decide,Or.inl rfl,rfl⟩
  · interval_cases r
    · exact ⟨1,by decide,Or.inr rfl,rfl⟩
    · exact ⟨2,by decide,Or.inr rfl,rfl⟩
    · exact ⟨2,by decide,Or.inl rfl,rfl⟩

private theorem cycleWords (k : ℕ) [NeZero k] :
    ∃ A B : List (Obs k), Moves A B ∧ Moves B A ∧
    (∃ a, A[0]? = some a ∧ ∀ p, col a p = false) ∧
    (∃ b, B[0]? = some b ∧ ∀ p, col b p = true) := by
  let j := Fin.last k
  let R := rows (mid j) (ids k)
  have loop (t) (ht : t ≤ k) : Moves (base (k := k) 0) (base (k := k) t) := by
    induction t with
    | zero => exact .refl
    | succ t ih => exact (ih (by omega)).trans (stage ⟨t,by omega⟩ (by simpa using ht))
  have ret : base (k := k) (k+1) = base (k := k) 0 := by
    have e : bef (k := k) (k+1) = bef 0 := by
      funext i x
      have hi := i.isLt
      have hx := x.isLt
      simp [bef,bit,show ¬ k+1 ≤ i.val by omega,hx,cnt]
    simp only [base,e]
  have x := ctx (changeCar 0 j 0) (rows (bef j) (ids k)) []
  have y := ctx (changeCar j 0 0) (rows (bef (j.val+1)) (ids k)) []
  simp only [List.append_nil] at x y
  have u := up j
  simp [j,bit] at u
  have f := ctx (spark j).1 [] R
  have g := ctx (spark j).2 [] R
  simp only [List.nil_append] at f g
  refine ⟨_,_,f,?_,?_,?_⟩
  · apply (g.trans (down j)).trans
    apply y.trans
    change Moves (base (k := k) (k+1)) _
    rw [ret]
    exact (((loop k le_rfl).trans x).trans u)
  · exact ⟨(0,j,fun _ _ => false),by rfl,fun _ => rfl⟩
  · exact ⟨(0,j,fun _ _ => true),by rfl,fun _ => rfl⟩

private theorem trace {k} {A B : List (Obs k)} (m : Moves A B) :
    ∃ (n : ℕ) (F : ℕ → List (Obs k)) (D : ℕ → Bool), F 0 = A ∧ F n = B ∧
      ∀ i < n, Step (D i) (F i) (F (i+1)) := by
  induction m with
  | refl => exact ⟨0,fun _ => A,fun _ => true,rfl,rfl,by simp⟩
  | @tail X Y _ s ih =>
    obtain ⟨n,F,D,f,g,h⟩ := ih
    obtain ⟨d,hd⟩ := s
    let G i := if i = n+1 then Y else F i
    refine ⟨n+1,G,fun i => if i=n then d else D i, by simpa [G] using f, by simp [G],?_⟩
    intro i hi
    by_cases e : i = n
    · subst i
      simpa [G,g] using hd
    · simpa [G,e,show i ≠ n+1 by omega] using h i (by omega)

private theorem clockCycle (k : ℕ) [NeZero k] :
    ∃ (m t : ℕ) (F : ℕ → List (Obs k)) (D : ℕ → Bool), 0 < t ∧ t < m ∧
      (∀ i < m, Step (D i) (F i) (F ((i+1) % m))) ∧
      (∃ a, (F 0)[0]? = some a ∧ ∀ p, col a p = false) ∧
      (∃ b, (F t)[0]? = some b ∧ ∀ p, col b p = true) := by
  obtain ⟨A,B,u,v,⟨a,ha,ca⟩,⟨b,hb,cb⟩⟩ := cycleWords k
  have ne : A ≠ B := by
    rintro rfl
    have eq : a = b := Option.some.inj (ha.symm.trans hb)
    have h := ca (Equiv.refl _)
    rw [eq,cb] at h
    contradiction
  obtain ⟨n,F,D,f,g,h⟩ := trace u
  obtain ⟨l,G,E,f',g',h'⟩ := trace v
  have hn : 0 < n := by by_contra! he; exact ne (f.symm.trans ((show n=0 by omega) ▸ g))
  have hl : 0 < l := by
    by_contra! he
    have el : l = 0 := by omega
    rw [el,f'] at g'
    exact ne g'.symm
  let W i := if i < n then F i else G (i-n)
  refine ⟨n+l,n,W,fun i => if i < n then D i else E (i-n),hn,by omega,?_,
    ⟨a,by simpa [W,hn,f] using ha,ca⟩,⟨b,by simpa [W,f'] using hb,cb⟩⟩
  intro i hi
  by_cases e : i+1 < n
  · simpa [W,e,show i<n by omega,Nat.mod_eq_of_lt (show i+1<n+l by omega)] using h i (by omega)
  by_cases en : i<n
  · have eq : i+1=n := by omega
    simpa [W,en,eq,Nat.mod_eq_of_lt (show n<n+l by omega),f',g] using h i en
  by_cases el : i+1<n+l
  · simpa [W,en,Nat.mod_eq_of_lt el,show ¬ i+1<n by omega,show i+1-n = i-n+1 by omega]
      using h' (i-n) (by omega)
  · have eq : i+1 = n+l := by omega
    simpa [W,en,eq,hn,f,show i-n+1=l by omega,g'] using h' (i-n) (by omega)

private def adj (D : Bool) (H r : ℕ) := if D then min (r+1) (H-1) else r-1
private def edges (H m : ℕ) (D : ℕ → Bool) (x : ℕ) :=
  let j := x % m
  let r := x / m
  let z := (j+1) % m
  [r*m+z, adj (D j) H r*m+z]
private def graph (H m : ℕ) (D : ℕ → Bool) :=
  (List.range (H*m)).map (edges H m D)

private theorem graphAt {H m} {D} {x} (hx : x < H*m) :
    (graph H m D).getD x [] = edges H m D x := by
  simp [graph,List.getD,hx]

private theorem coord {r j m : ℕ} (hj : j < m) :
    (r*m+j) / m = r ∧ (r*m+j) % m = j := by
  have hm : 0 < m := by omega
  constructor
  · rw [Nat.add_comm,Nat.add_mul_div_right _ _ hm,Nat.div_eq_of_lt hj,Nat.zero_add]
  · simp [Nat.mod_eq_of_lt hj]

private theorem bound {r j H m : ℕ} (hr : r < H) (hj : j < m) : r*m+j < H*m := by
  calc
    _ < (r+1)*m := by rw [Nat.add_one_mul]; omega
    _ ≤ _ := Nat.mul_le_mul_right _ hr

private theorem boundAdj {d H r} (hr : r < H) : adj d H r < H ∧ Near d r (adj d H r) := by
  cases d <;> simp [adj,Near] <;> omega

private theorem edgeAt {H m D r j y} (hr : r < H) (hj : j < m) :
    y ∈ (graph H m D).getD (r*m+j) [] ↔
    ∃ s < H, Near (D j) r s ∧ y = s*m + (j+1) % m := by
  rw [graphAt (bound hr hj)]
  simp only [edges,(coord (r := r) hj).1,(coord (r := r) hj).2,List.mem_cons,
    List.not_mem_nil,or_false]
  constructor
  · rintro (e|e)
    · exact ⟨r,hr,Or.inl rfl,e⟩
    · exact ⟨_,(boundAdj hr).1,(boundAdj hr).2,e⟩
  · rintro ⟨s,hs,hn,rfl⟩
    rcases hn with e | e
    · simp [e]
    · right
      suffices s = adj (D j) H r by rw [this]
      cases h : D j <;> simp_all [adj] <;> omega

private def Shift (C : ℕ → Prop) (h m : ℕ) (D : ℕ → Bool) : Prop :=
  ∀ r j, r < h → j < m → C (r*m+j) →
    ∃ s < h, Near (D j) r s ∧ C (s*m + (j+1) % m)

private theorem walkShift {H m D} (p : ℕ → ℕ)
    (e : ∀ i, p (i+1) ∈ (graph H m D).getD (p i) []) :
    Shift (fun x => x ∈ Set.range p) H m D := by
  rintro r j hr hj ⟨i,hi⟩
  have h := e i
  rw [hi] at h
  obtain ⟨s,hs,hn,eq⟩ := (edgeAt hr hj).mp h
  exact ⟨s,hs,hn,i+1,eq⟩

private def Chain : ℕ → (ℕ → Prop) → (ℕ → Prop) → ℕ → ℕ → ℕ → ℕ → Prop
  | 0, _, _, _, _, _, _ => True
  | n + 1, P, Q, k, m, j, l =>
    ∃ r, l ≤ r ∧ r < k ∧ P (r * m + j) ∧ Chain n Q P k m j (r + 1)


private theorem advance {k m j : ℕ} {D} (hj : j < m) (n : ℕ) {P Q : ℕ → Prop}
    (p : Shift P k m D) (q : Shift Q k m D) (dis : ∀ x, P x → Q x → False)
    {l l' : ℕ} (floorH : ∀ r s, l ≤ r → Near (D j) r s → P (s*m+(j+1) % m) → l' ≤ s)
    (c : Chain n P Q k m j l) : Chain n P Q k m ((j + 1) % m) l' := by
  induction n generalizing P Q l l' with
  | zero => trivial
  | succ n ih =>
    obtain ⟨r, hr, hk, hp, tail⟩ := c
    obtain ⟨s, hs, hb, hn⟩ := p r j hk hj hp
    refine ⟨s, floorH r s hr hb hn, hs, hn, ih q p (fun x a b => dis x b a) ?_ tail⟩
    intro u v hu hv hq
    have ne : s ≠ v := by rintro rfl; exact dis _ hn hq
    cases e : D j <;> simp [Near,e] at hb hv <;> omega

private theorem travel {D : ℕ → Bool} {k m j dest n : ℕ} {P Q : ℕ → Prop}
    (p : Shift P k m D) (q : Shift Q k m D) (dis : ∀ x, P x → Q x → False)
    (hj : j < m) (hd : dest < m) (c : Chain n P Q k m j 0) :
    Chain n P Q k m dest 0 := by
  have go (d : ℕ) : Chain n P Q k m ((j + d) % m) 0 := by
    induction d with
    | zero => simpa [Nat.mod_eq_of_lt hj] using c
    | succ d ih =>
      have h := advance (Nat.mod_lt (j + d) (by omega : 0 < m)) n p q dis
        (l' := 0) (fun _ _ _ _ _ => Nat.zero_le _) ih
      simpa [Nat.mod_add_mod, Nat.add_assoc] using h
  have h := go (m - j + dest)
  rwa [show j + (m - j + dest) = dest + m by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt hd] at h

private theorem insertBottom {P Q : ℕ → Prop} {k m j n : ℕ} (hk : 0 < k)
    (qj : Q j) (dis : ∀ x, P x → Q x → False) (c : Chain n P Q k m j 0) :
    Chain (n + 1) Q P k m j 0 := by
  refine ⟨0, le_rfl, hk, by simpa using qj, ?_⟩
  cases n with
  | zero => trivial
  | succ n =>
    obtain ⟨r, _, h, a, t⟩ := c
    refine ⟨r, ?_, h, a, t⟩
    by_contra! e
    have : r = 0 := by omega
    subst r
    exact dis j (by simpa using a) qj

private theorem fits {P Q : ℕ → Prop} {k m j l : ℕ} (n : ℕ) (hl : l ≤ k)
    (c : Chain n P Q k m j l) : n + l ≤ k := by
  induction n generalizing P Q l with
  | zero => simpa using hl
  | succ n ih =>
    obtain ⟨r, h, hk, _, t⟩ := c
    have := ih (by omega : r + 1 ≤ k) t
    omega

private theorem impossible {D : ℕ → Bool} {P Q : ℕ → Prop} {k m a b : ℕ}
    (hk : 0 < k) (ha : a < m) (hb : b < m) (pa : P a) (qb : Q b)
    (p : Shift P k m D) (q : Shift Q k m D) (dis : ∀ x, P x → Q x → False) : False := by
  have rev := fun x (y : Q x) (z : P x) => dis x z y
  have both (n : ℕ) : Chain n P Q k m a 0 ∧ Chain n Q P k m b 0 := by
    induction n with
    | zero => exact ⟨trivial, trivial⟩
    | succ n ih =>
      exact ⟨insertBottom hk pa rev (travel q p rev hb ha ih.2),
        insertBottom hk qb dis (travel p q dis ha hb ih.1)⟩
  have := fits (k + 1) (Nat.zero_le k) (both (k + 1)).1
  omega

private theorem graphShape {H m D} (v : ℕ) (hv : v < (graph H m D).length) :
    (graph H m D).getD v [] ≠ [] ∧ ((graph H m D).getD v []).length ≤ 2 ∧
      ∀ y ∈ (graph H m D).getD v [], y < (graph H m D).length := by
  have size : (graph H m D).length = H*m := by simp [graph]
  rw [size] at hv ⊢
  rw [graphAt hv]
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hv)
  have hr : v / m < H := (Nat.div_lt_iff_lt_mul hm).2 hv
  refine ⟨by simp [edges],by simp [edges],?_⟩
  intro y hy
  simp only [edges,List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl
  · exact bound hr (Nat.mod_lt _ hm)
  · exact bound (boundAdj hr).1 (Nat.mod_lt _ hm)

private theorem noWalk {H m t D} (hh : 0 < H) (ht : t < m) :
    ¬ ∃ p q : ℕ → ℕ, p 0 = t ∧ q 0 = 0 ∧
      (∀ i, p (i+1) ∈ (graph H m D).getD (p i) [] ∧
        q (i+1) ∈ (graph H m D).getD (q i) []) ∧ ∀ i j, p i ≠ q j := by
  rintro ⟨p,q,hp,hq,he,hd⟩
  exact impossible hh ht (show 0 < m by omega) (Set.mem_range.mpr ⟨0,hp⟩)
    (Set.mem_range.mpr ⟨0,hq⟩) (walkShift p fun i => (he i).1)
    (walkShift q fun i => (he i).2)
    (by rintro x ⟨i,hi⟩ ⟨j,hj⟩; exact hd i j (hi.trans hj.symm))

private def obsAt {k} [NeZero k] (F : ℕ → List (Obs k)) (m x : ℕ) : Obs k :=
  ((F (x % m))[x / m]?).getD (0,0,fun _ _ => false)

private theorem obs_eq {k} [NeZero k] {F : ℕ → List (Obs k)} {r j m a}
    (hj : j < m) (h : (F j)[r]? = some a) : obsAt F m (r*m+j) = a := by
  simp [obsAt,(coord (r := r) hj).1,(coord (r := r) hj).2,h]

private theorem modelStep {k} [NeZero k] {F : ℕ → List (Obs k)} {H m D}
    (len : ∀ j < m, (F j).length = H)
    (st : ∀ j < m, Step (D j) (F j) (F ((j+1) % m)))
    (x : ℕ) (hx : x < H*m) (p : Perm k) (hp : good (obsAt F m x) p) :
    ∃ y ∈ (graph H m D).getD x [], col (obsAt F m y) p = col (obsAt F m x) p := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hx)
  let j := x % m
  let r := x / m
  have hj : j < m := Nat.mod_lt _ hm
  have hr : r < H := (Nat.div_lt_iff_lt_mul hm).2 hx
  have hx' : r*m+j = x := Nat.div_add_mod' x m
  have hlen : r < (F j).length := (len j hj).symm ▸ hr
  let a := (F j)[r]
  have ha : (F j)[r]? = some a := List.getElem?_eq_getElem hlen
  have va := obs_eq (m := m) hj ha
  rw [hx'] at va
  obtain ⟨s,b,hb,hn,eq⟩ := (st j hj).2 r a ha p (va ▸ hp)
  have hj' : (j+1) % m < m := Nat.mod_lt _ hm
  have hs := (List.getElem?_eq_some_iff.mp hb).1
  rw [len _ hj'] at hs
  refine ⟨s*m+(j+1) % m,?_,?_⟩
  · rw [← hx']
    exact (edgeAt hr hj).2 ⟨s,hs,hn,rfl⟩
  · rw [obs_eq hj' hb,va,eq]

private theorem inputSat {k} (v : ℕ → Obs k) (x : ℕ) (Y : List ℕ) (b : Bool)
    (h : ∀ p, good (v x) p → ∃ y ∈ Y, col (v y) p = col (v x) p) :
    sat v (insert (x,!b) (Y.toFinset.image fun y => (y,b))) := by
  intro p hp
  by_cases e : col (v x) p = b
  · obtain ⟨y,hy,he⟩ := h p (hp (x,!b) (Finset.mem_insert_self ..))
    exact ⟨(y,b),Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨y,List.mem_toFinset.mpr hy,rfl⟩),he.trans e⟩
  · exact ⟨(x,!b),Finset.mem_insert_self ..,by cases b <;> simp_all⟩

end PEqualNP.Outside.L_lib_28382

theorem PEqualNP.Outside.L_lib_28382 :
¬ (let Der : List (Finset (ℕ × Bool)) → ℕ → Finset (ℕ × Bool) → Prop := fun F w C =>
  ∀ R : Finset (ℕ × Bool) → Prop, (∀ D ∈ F, R D) →
    (∀ (C1 C2 : Finset (ℕ × Bool)) (x : ℕ), R C1 → R C2 → (x, true) ∈ C1 → (x, false) ∈ C2 →
      (¬ ∃ y : ℕ, (y, true) ∈ C1.erase (x, true) ∪ C2.erase (x, false) ∧
        (y, false) ∈ C1.erase (x, true) ∪ C2.erase (x, false)) →
      (C1.erase (x, true) ∪ C2.erase (x, false)).card ≤ w →
      R (C1.erase (x, true) ∪ C2.erase (x, false))) →
    R C
let Cls : List (List ℕ) → ℕ → ℕ → List (Finset (ℕ × Bool)) := fun N s t =>
  ([{(s, true)}, {(t, false)}] : List (Finset (ℕ × Bool))) ++
  (List.range N.length).map (fun w => (insert (w, false) ((N.getD w []).toFinset.image (fun y => (y, true))) : Finset (ℕ × Bool))) ++
  (List.range N.length).map (fun w => (insert (w, true) ((N.getD w []).toFinset.image (fun y => (y, false))) : Finset (ℕ × Bool)))
∃ w : ℕ, ∀ (N : List (List ℕ)) (s t : ℕ),
  (∀ v : ℕ, v < N.length →
     (N.getD v [] ≠ [] ∧ (N.getD v []).length ≤ 2 ∧ ∀ y : ℕ, y ∈ N.getD v [] → y < N.length)) →
  s < N.length → t < N.length →
  (¬ (∃ p q : ℕ → ℕ, p 0 = s ∧ q 0 = t ∧
       (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
       (∀ i j : ℕ, p i ≠ q j))) →
  Der (Cls N s t) w ∅) := by
  classical
  open L_lib_28382 in
    intro ⟨w,hw⟩
    let k := 2*w+4
    have hk : 2*w+3 < k := by dsimp [k]; omega
    let : NeZero k := ⟨by omega⟩
    obtain ⟨m,t,F,D,ht,htm,st,⟨a,ha,ca⟩,⟨b,hb,cb⟩⟩ := clockCycle k
    let H := (F 0).length
    have hh : 0 < H := (List.getElem?_eq_some_iff.mp ha).1
    have hm : 0 < m := by omega
    have len (i) (hi : i < m) : (F i).length = H := by
      induction i with
      | zero => rfl
      | succ i ih =>
        have e := (st i (by omega)).1
        rw [Nat.mod_eq_of_lt hi] at e
        exact e.symm.trans (ih (by omega))
    let N := graph H m D
    have nlen : N.length = H*m := by simp [N,graph]
    have big : m ≤ H*m := by simpa using Nat.mul_le_mul_right m hh
    have der := hw N t 0 graphShape (by omega) (by omega) (noWalk hh htm)
    let v := obsAt F m
    have vb : v t = b := by simpa [v] using obs_eq (r := 0) htm hb
    have va : v 0 = a := by simpa [v] using obs_eq (r := 0) hm ha
    apply (show ¬ sat v ∅ from by
      intro h
      obtain ⟨l,hl,_⟩ := h (Equiv.refl _) (by simp)
      simp at hl)
    apply der (sat v)
    · intro C hC
      simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map,
        List.mem_range] at hC
      rcases hC with ((rfl|rfl)|⟨x,hx,rfl⟩)|⟨x,hx,rfl⟩
      · exact fun p _ => ⟨(t,true),by simp,by simpa [vb] using cb p⟩
      · exact fun p _ => ⟨(0,false),by simp,by simpa [va] using ca p⟩
      · exact inputSat v x _ true (modelStep len st x (by omega))
      · exact inputSat v x _ false (modelStep len st x (by omega))
    · intro A B x hA hB _ _ _ hc
      exact resolve hk v A B x hA hB hc
