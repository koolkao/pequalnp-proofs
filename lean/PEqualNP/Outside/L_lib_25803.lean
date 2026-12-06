import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25803

abbrev Row (V : Type) := (V → V → Bool) × {p : V → V // ∀ x, p (p x) = p x}

def Link {V} (s : Row V) (x y : V) := ∃ u v, s.2.val u = s.2.val x ∧
  s.2.val v = s.2.val y ∧ s.1 u v = true

def Edge {V} (s : Row V) (x y : V) := Link s x y ∧ Link s y x

def Base {V} (s : Row V) := ∃ f : Fin 4 → V, ∀ x y, x ≠ y →
  ∃ u v, s.2.val u = f x ∧ s.2.val v = f y ∧ s.1 u v = true

def plus {V} [DecidableEq V] (s : Row V) (a b : V) : Row V :=
  (fun u v => if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then true else s.1 u v, s.2)

def join {V} [DecidableEq V] (s : Row V) (a b : V) : Row V :=
  (s.1, ⟨fun u => if s.2.val u = s.2.val b then s.2.val a else s.2.val u, by
    intro u
    dsimp only
    by_cases h : s.2.val u = s.2.val b <;> simp [h,s.2.property]⟩)

def Valid {V} [DecidableEq V] (seen : Row V → Prop) (s : Row V) :=
  Base s ∨ ∃ a b, seen (plus s a b) ∧ seen (join s a b)

def Cert {V} [DecidableEq V] (k : ℕ) (s : Row V) :=
  ∃ l : ℕ, 0 < l ∧ l ≤ k ∧ ∃ T : ℕ → Row V, T (l-1) = s ∧
    ∀ i, i < l → Valid (fun r => ∃ j, j < i ∧ T j = r) (T i)

theorem basic {V} [DecidableEq V] {s : Row V} (h : Base s) : Cert 1 s :=
  ⟨1, by decide, le_rfl, fun _ => s, rfl, fun _ _ => Or.inl h⟩

theorem validMono {V} [DecidableEq V] {s : Row V} {P Q : Row V → Prop}
    (h : Valid P s) (f : ∀ r, P r → Q r) : Valid Q s := by
  rcases h with h | ⟨a,b,ha,hb⟩
  · exact Or.inl h
  · exact Or.inr ⟨a,b,f _ ha,f _ hb⟩

theorem branch {V} [DecidableEq V] {s : Row V} {k l : ℕ} (a b : V)
    (h : Cert k (plus s a b)) (g : Cert l (join s a b)) : Cert (k+l+1) s := by
  obtain ⟨r,hr,hrk,R,hR,qR⟩ := h
  obtain ⟨t,ht,htl,T,hT,qT⟩ := g
  let U := fun i => if i < r then R i else if i < r+t then T (i-r) else s
  refine ⟨r+t+1, by omega, by omega, U, by simp [U], ?_⟩
  intro i hi
  by_cases h₁ : i < r
  · rw [show U i = R i by simp [U,h₁]]
    apply validMono (qR i h₁)
    rintro _ ⟨j,hj,rfl⟩
    exact ⟨j,hj,by simp [U,show j < r by omega]⟩
  by_cases h₂ : i < r+t
  · rw [show U i = T (i-r) by simp [U,h₁,h₂]]
    apply validMono (qT (i-r) (by omega))
    rintro _ ⟨j,hj,rfl⟩
    exact ⟨r+j,by omega,by simp [U,show r+j < r+t by omega]⟩
  rw [show U i = s by simp [U,h₁,h₂]]
  exact Or.inr ⟨a,b,⟨r-1,by omega,by simpa [U,show r-1 < r by omega] using hR⟩,
    ⟨r+(t-1),by omega,by simpa [U,show r+(t-1) < r+t by omega] using hT⟩⟩

theorem edgeCong {V} {s : Row V} {x y x' y' : V}
    (hx : s.2.val x = s.2.val x') (hy : s.2.val y = s.2.val y')
    (h : Edge s x y) : Edge s x' y' := by
  simpa only [Edge, Link, ← hx, ← hy] using h

theorem plusEdge {V} [DecidableEq V] {s : Row V} (a b : V) {x y : V}
    (h : Edge s x y) : Edge (plus s a b) x y := by
  have aux : ∀ {u v}, Link s u v → Link (plus s a b) u v := by
    rintro u v ⟨i,j,hi,hj,hij⟩
    exact ⟨i,j,hi,hj,by simp [plus,hij]⟩
  exact ⟨aux h.1,aux h.2⟩

theorem plusPair {V} [DecidableEq V] (s : Row V) (a b : V) :
    Edge (plus s a b) a b :=
  ⟨⟨a,b,rfl,rfl,by simp [plus]⟩,⟨b,a,rfl,rfl,by simp [plus]⟩⟩

theorem joinEq {V} [DecidableEq V] (s : Row V) (a b : V) {x y : V}
    (h : s.2.val x = s.2.val y) : (join s a b).2.val x = (join s a b).2.val y := by
  simp only [join,h]

theorem joinPair {V} [DecidableEq V] (s : Row V) (a b : V) :
    (join s a b).2.val a = (join s a b).2.val b := by
  simp [join]

theorem joinEdge {V} [DecidableEq V] {s : Row V} (a b : V) {x y : V}
    (h : Edge s x y) : Edge (join s a b) x y := by
  have aux : ∀ {u v}, Link s u v → Link (join s a b) u v := by
    rintro u v ⟨i,j,hi,hj,hij⟩
    exact ⟨i,j,joinEq s a b hi,joinEq s a b hj,hij⟩
  exact ⟨aux h.1,aux h.2⟩

theorem four {V} [DecidableEq V] {s : Row V} (a b c d : V)
    (ab : Edge s a b) (ac : Edge s a c) (ad : Edge s a d)
    (bc : Edge s b c) (bd : Edge s b d) (cd : Edge s c d) : Cert 1 s := by
  apply basic
  refine ⟨fun i => s.2.val (![a,b,c,d] i), ?_⟩
  intro x y h
  fin_cases x <;> fin_cases y
  · exact (h rfl).elim
  · exact ab.1
  · exact ac.1
  · exact ad.1
  · exact ab.2
  · exact (h rfl).elim
  · exact bc.1
  · exact bd.1
  · exact ac.2
  · exact bc.2
  · exact (h rfl).elim
  · exact cd.1
  · exact ad.2
  · exact bd.2
  · exact cd.2
  · exact (h rfl).elim

abbrev Edges := List (ℕ × ℕ)

def Cover {V} (s : Row V) (F : ℕ → V) (es : Edges) :=
  ∀ e ∈ es, Edge s (F e.1) (F e.2)

def Sol (V : Type) [DecidableEq V] (k : ℕ) (es : Edges) :=
  ∀ (s : Row V) (F : ℕ → V), Cover s F es → Cert k s

def rep (a b x : ℕ) := if x = b then a else x

def glue (a b : ℕ) (es : Edges) : Edges :=
  es.map fun e => (rep a b e.1, rep a b e.2)

theorem splitSol {V} [DecidableEq V] {k l es} (a b : ℕ)
    (h : Sol V k ((a,b)::es)) (g : Sol V l (glue a b es)) : Sol V (k+l+1) es := by
  intro s F hf
  apply branch (F a) (F b)
  · apply h _ F
    rintro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact plusPair _ _ _
    · exact plusEdge _ _ (hf e he)
  · apply g _ F
    rintro e he
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp he
    have q (i : ℕ) : (join s (F a) (F b)).2.val (F i) =
        (join s (F a) (F b)).2.val (F (rep a b i)) := by
      by_cases hi : i = b
      · subst i
        simpa [rep] using (joinPair s (F a) (F b)).symm
      · simp [rep,hi]
    exact edgeCong (q w.1) (q w.2) (joinEdge _ _ (hf w hw))

def hasPair (es : Edges) (p : ℕ × ℕ) := es.contains p || es.contains p.swap

theorem leafSol {V} [DecidableEq V] {es : Edges} (a b c d : ℕ)
    (h : [(a,b),(a,c),(a,d),(b,c),(b,d),(c,d)].all (hasPair es) = true) : Sol V 1 es := by
  intro s F hf
  have q {x y} (hx : hasPair es (x,y) = true) : Edge s (F x) (F y) := by
    simp [hasPair] at hx
    rcases hx with hx | hx
    · exact hf _ hx
    · exact ⟨(hf _ hx).2,(hf _ hx).1⟩
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  exact four _ _ _ _ (q h.1) (q h.2.1) (q h.2.2.1) (q h.2.2.2.1)
    (q h.2.2.2.2.1) (q h.2.2.2.2.2)

def Gad {V} (s : Row V) (x y z : V) (f : ℕ → V) :=
  Edge s y (f 0) ∧
  Edge s z (f 0) ∧
  Edge s x (f 1) ∧
  Edge s z (f 1) ∧
  Edge s x (f 2) ∧
  Edge s y (f 2) ∧
  Edge s x (f 3) ∧
  Edge s y (f 3) ∧
  Edge s (f 0) (f 1) ∧
  Edge s (f 0) (f 3) ∧
  Edge s (f 1) (f 2)

def slots {V} (x y z w : V) (f g : ℕ → V) : ℕ → V
  | 0 => x
  | 1 => y
  | 2 => z
  | 3 => w
  | 4 => f 0
  | 5 => f 1
  | 6 => f 2
  | 7 => f 3
  | i + 8 => g i

def pairsX : Edges :=
  [(1,4),(2,4),(0,5),(2,5),(0,6),(1,6),(0,7),(1,7),(4,5),(4,7),(5,6),(1,8),(2,8),(3,9),(2,9),(3,10),(1,10),(3,11),(1,11),(8,9),(8,11),(9,10),(0,3)]

theorem solX {V : Type} [DecidableEq V] : Sol V 13 pairsX :=
  (splitSol (k := 9) (l := 3) 0 1
    (splitSol (k := 1) (l := 7) 0 4
    (leafSol 0 1 4 7 (by decide))
    (splitSol (k := 1) (l := 5) 1 5
    (leafSol 0 1 5 6 (by decide))
    (splitSol (k := 1) (l := 3) 1 9
    (leafSol 1 2 8 9 (by decide))
    (splitSol (k := 1) (l := 1) 0 8
    (leafSol 0 1 2 8 (by decide))
    (leafSol 0 1 3 11 (by decide))))))
    (splitSol (k := 1) (l := 1) 0 2
    (leafSol 0 2 4 5 (by decide))
    (leafSol 0 3 9 10 (by decide))))

theorem clashX {V} [DecidableEq V] {s : Row V} {x y z w : V} {f g : ℕ → V}
    (h : Gad s x y z f) (j : Gad s w y z g) (e : Edge s x w) : Cert 13 s := by
  apply solX s (slots x y z w f g)
  intro p hp
  simp only [pairsX, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2.1
  · exact h.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2
  · exact j.1
  · exact j.2.1
  · exact j.2.2.1
  · exact j.2.2.2.1
  · exact j.2.2.2.2.1
  · exact j.2.2.2.2.2.1
  · exact j.2.2.2.2.2.2.1
  · exact j.2.2.2.2.2.2.2.1
  · exact j.2.2.2.2.2.2.2.2.1
  · exact j.2.2.2.2.2.2.2.2.2.1
  · exact j.2.2.2.2.2.2.2.2.2.2
  · exact e

def pairsY : Edges :=
  [(1,4),(2,4),(0,5),(2,5),(0,6),(1,6),(0,7),(1,7),(4,5),(4,7),(5,6),(3,8),(2,8),(0,9),(2,9),(0,10),(3,10),(0,11),(3,11),(8,9),(8,11),(9,10),(1,3)]

theorem solY {V : Type} [DecidableEq V] : Sol V 13 pairsY :=
  (splitSol (k := 9) (l := 3) 0 1
    (splitSol (k := 1) (l := 7) 0 4
    (leafSol 0 1 4 7 (by decide))
    (splitSol (k := 1) (l := 5) 0 8
    (leafSol 0 2 8 9 (by decide))
    (splitSol (k := 1) (l := 3) 1 5
    (leafSol 0 1 5 6 (by decide))
    (splitSol (k := 1) (l := 1) 1 9
    (leafSol 0 1 2 9 (by decide))
    (leafSol 0 1 3 10 (by decide))))))
    (splitSol (k := 1) (l := 1) 0 2
    (leafSol 0 2 4 5 (by decide))
    (leafSol 0 3 8 11 (by decide))))

theorem clashY {V} [DecidableEq V] {s : Row V} {x y z w : V} {f g : ℕ → V}
    (h : Gad s x y z f) (j : Gad s x w z g) (e : Edge s y w) : Cert 13 s := by
  apply solY s (slots x y z w f g)
  intro p hp
  simp only [pairsY, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2.1
  · exact h.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2
  · exact j.1
  · exact j.2.1
  · exact j.2.2.1
  · exact j.2.2.2.1
  · exact j.2.2.2.2.1
  · exact j.2.2.2.2.2.1
  · exact j.2.2.2.2.2.2.1
  · exact j.2.2.2.2.2.2.2.1
  · exact j.2.2.2.2.2.2.2.2.1
  · exact j.2.2.2.2.2.2.2.2.2.1
  · exact j.2.2.2.2.2.2.2.2.2.2
  · exact e

def pairsZ : Edges :=
  [(1,4),(2,4),(0,5),(2,5),(0,6),(1,6),(0,7),(1,7),(4,5),(4,7),(5,6),(1,8),(3,8),(0,9),(3,9),(0,10),(1,10),(0,11),(1,11),(8,9),(8,11),(9,10),(2,3)]

theorem solZ {V : Type} [DecidableEq V] : Sol V 13 pairsZ :=
  (splitSol (k := 9) (l := 3) 0 1
    (splitSol (k := 1) (l := 7) 0 4
    (leafSol 0 1 4 7 (by decide))
    (splitSol (k := 1) (l := 5) 0 8
    (leafSol 0 1 8 11 (by decide))
    (splitSol (k := 1) (l := 3) 1 5
    (leafSol 0 1 5 6 (by decide))
    (splitSol (k := 1) (l := 1) 1 3
    (leafSol 0 1 2 3 (by decide))
    (leafSol 0 1 9 10 (by decide))))))
    (splitSol (k := 1) (l := 1) 0 2
    (leafSol 0 2 4 5 (by decide))
    (leafSol 0 3 8 9 (by decide))))

theorem clashZ {V} [DecidableEq V] {s : Row V} {x y z w : V} {f g : ℕ → V}
    (h : Gad s x y z f) (j : Gad s x y w g) (e : Edge s z w) : Cert 13 s := by
  apply solZ s (slots x y z w f g)
  intro p hp
  simp only [pairsZ, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2.1
  · exact h.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2
  · exact j.1
  · exact j.2.1
  · exact j.2.2.1
  · exact j.2.2.2.1
  · exact j.2.2.2.2.1
  · exact j.2.2.2.2.2.1
  · exact j.2.2.2.2.2.2.1
  · exact j.2.2.2.2.2.2.2.1
  · exact j.2.2.2.2.2.2.2.2.1
  · exact j.2.2.2.2.2.2.2.2.2.1
  · exact j.2.2.2.2.2.2.2.2.2.2
  · exact e

def Up {V} (s t : Row V) :=
  ∀ ⦃x y⦄, Edge s x y → Edge t x y

theorem gadUp {V} {s t : Row V} (h : Up s t) {x y z f}
    (g : Gad s x y z f) : Gad t x y z f :=
  ⟨h g.1, h g.2.1, h g.2.2.1, h g.2.2.2.1, h g.2.2.2.2.1, h g.2.2.2.2.2.1,
   h g.2.2.2.2.2.2.1, h g.2.2.2.2.2.2.2.1, h g.2.2.2.2.2.2.2.2.1,
   h g.2.2.2.2.2.2.2.2.2.1, h g.2.2.2.2.2.2.2.2.2.2⟩

theorem gadCong {V} {s : Row V} {x y z x' y' z' f}
    (hx : s.2.val x = s.2.val x') (hy : s.2.val y = s.2.val y')
    (hz : s.2.val z = s.2.val z') (g : Gad s x y z f) : Gad s x' y' z' f :=
  ⟨edgeCong hy rfl g.1, edgeCong hz rfl g.2.1, edgeCong hx rfl g.2.2.1,
   edgeCong hz rfl g.2.2.2.1, edgeCong hx rfl g.2.2.2.2.1, edgeCong hy rfl g.2.2.2.2.2.1,
   edgeCong hx rfl g.2.2.2.2.2.2.1, edgeCong hy rfl g.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2⟩

theorem chain {V} [DecidableEq V] (s : Row V) (z : ℕ → V) (m k : ℕ)
    (step : ∀ i, i < m → ∃ x y f g, Gad s x y (z i) f ∧ Gad s x y (z (i+1)) g)
    (finish : ∀ t, Up s t → t.2.val (z 0) = t.2.val (z m) → Cert k t) :
    Cert (14*m+k) s := by
  induction m generalizing k with
  | zero => simpa using finish s (fun _ _ h => h) rfl
  | succ m ih =>
    rw [show 14*(m+1)+k = 14*m+(13+k+1) by omega]
    apply ih _ (fun i hi => step i (by omega))
    intro t ht heq
    obtain ⟨x,y,f,g,hf,hg⟩ := step m (by omega)
    let a := z m
    let b := z (m+1)
    apply branch a b
    · have hp : Up s (plus t a b) := fun _ _ h => plusEdge _ _ (ht h)
      exact clashZ (gadUp hp hf) (gadUp hp hg) (plusPair t a b)
    · apply finish _ (fun _ _ h => joinEdge _ _ (ht h))
      exact (joinEq t a b heq).trans (joinPair t a b)

theorem cycleCert {V} [DecidableEq V] (s : Row V) (z : ℕ → V) (m : ℕ)
    (step : ∀ i, i < m → ∃ x y f g, Gad s x y (z i) f ∧ Gad s x y (z (i+1)) g)
    {a b c u v w : V} {f g h j : ℕ → V}
    (end₀ : Gad s a b (z 0) f) (end₁ : Gad s c b (z m) g)
    (tail₀ : Gad s a u w h) (tail₁ : Gad s c v w j) (uv : Edge s u v) :
    Cert (14*m+27) s := by
  apply chain s z m 27 step
  intro t ht heq
  apply branch (k := 13) (l := 13) a c
  · have hp : Up s (plus t a c) := fun _ _ e => plusEdge _ _ (ht e)
    exact clashX (gadUp hp end₀) (gadCong rfl rfl heq.symm (gadUp hp end₁)) (plusPair t a c)
  · have hp : Up s (join t a c) := fun _ _ e => joinEdge _ _ (ht e)
    exact clashY (gadUp hp tail₀)
      (gadCong (joinPair t a c).symm rfl rfl (gadUp hp tail₁)) (hp uv)

def NatG (x y z f a b : ℕ) :=
  (a = y ∧ b = f) ∨ (a = z ∧ b = f) ∨ (a = x ∧ b = f + 1) ∨ (a = z ∧ b = f + 1) ∨
  (a = x ∧ b = f + 2) ∨ (a = y ∧ b = f + 2) ∨ (a = x ∧ b = f + 3) ∨ (a = y ∧ b = f + 3) ∨
  (a = f ∧ b = f + 1) ∨ (a = f ∧ b = f + 3) ∨ (a = f + 1 ∧ b = f + 2)

theorem bounds {x y z f n a b : ℕ} (hx : x < n) (hy : y < n) (hz : z < n) (hf : f+3 < n)
    (h : NatG x y z f a b) : a < n ∧ b < n := by
  rcases h with h|h|h|h|h|h|h|h|h|h|h <;> omega

theorem fromGad {V} (s : Row V) (F : ℕ → V) (x y z f : ℕ)
    (h : ∀ a b, NatG x y z f a b → Edge s (F a) (F b)) :
    Gad s (F x) (F y) (F z) (fun j => F (f+j)) := by
  unfold Gad
  refine ⟨h _ _ ?_,h _ _ ?_,h _ _ ?_,h _ _ ?_,h _ _ ?_,h _ _ ?_,h _ _ ?_,
    h _ _ ?_,h _ _ ?_,h _ _ ?_,h _ _ ?_⟩ <;> simp [NatG]

end PEqualNP.Outside.L_lib_25803

open PEqualNP.Outside.L_lib_25803 in
theorem PEqualNP.Outside.L_lib_25803 : ∀ m : ℕ, 2 ≤ m →
  let nb := m
  let oa : ℕ → ℕ := fun v => 2 * v
  let ob : ℕ → ℕ := fun v => 2 * v + 1
  let ia : ℕ → ℕ := fun v => if v = 0 then 2 * m - 2 else 2 * v - 2
  let ib : ℕ → ℕ := fun v => if v = 0 then 2 * m - 1 else 2 * v - 1
  let chg := 0
  let cc := 1
  let S := 11 * nb
  let t0 := S + 10
  let t1 := S + 11
  let Gd : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop := fun x y z f a b =>
    (a = y ∧ b = f) ∨ (a = z ∧ b = f) ∨ (a = x ∧ b = f + 1) ∨ (a = z ∧ b = f + 1) ∨
    (a = x ∧ b = f + 2) ∨ (a = y ∧ b = f + 2) ∨ (a = x ∧ b = f + 3) ∨ (a = y ∧ b = f + 3) ∨
    (a = f ∧ b = f + 1) ∨ (a = f ∧ b = f + 3) ∨ (a = f + 1 ∧ b = f + 2)
  let B : ℕ → ℕ → Prop := fun a b =>
    (a = t0 ∧ b = t1) ∨
    (∃ v : ℕ, v < nb ∧
      (Gd (oa v) (ob v) (2 * nb + 9 * v) (2 * nb + 9 * v + 1) a b ∨
       (v ≠ chg ∧ Gd (ia v) (ib v) (2 * nb + 9 * v) (2 * nb + 9 * v + 5) a b) ∨
       (v = chg ∧ Gd S (ib v) (2 * nb + 9 * v) (2 * nb + 9 * v + 5) a b))) ∨
    Gd S (if cc = 1 then t0 else t1) (S + 1) (S + 2) a b ∨
    Gd (ia chg) (if cc = 1 then t1 else t0) (S + 1) (S + 6) a b
  let n := 11 * nb + 12
  ∃ (len : ℕ) (D : ℕ → Fin n → Fin n → Bool) (p : ℕ → Fin n → Fin n),
    0 < len ∧ len ≤ 242 * m - 167 ∧ (∀ (i : ℕ) (u : Fin n), p i (p i u) = p i u) ∧
    (∀ u v : Fin n, ((D (len - 1) u v = true) ↔ (B u.val v.val ∨ B v.val u.val))) ∧ p (len - 1) = (fun u => u) ∧
    (∀ i, i < len →
      ((∃ f : Fin 4 → Fin n, ∀ x y, x ≠ y → ∃ u v : Fin n, p i u = f x ∧ p i v = f y ∧ D i u v = true) ∨
        (∃ i1 i2 : ℕ, i1 < i ∧ i2 < i ∧ ∃ a b : Fin n,
          p i1 = p i ∧
          D i1 = (fun u v => if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then true else D i u v) ∧
          D i2 = D i ∧
          p i2 = (fun u => if p i u = p i b then p i a else p i u)) ∨
        (∃ i1 : ℕ, i1 < i ∧ ∃ ψ : Fin n → Fin n,
          (∀ u v : Fin n, p i1 u = p i1 v → p i (ψ u) = p i (ψ v)) ∧
          (∀ u v : Fin n, D i1 u v = true → ∃ u' v' : Fin n, p i u' = p i (ψ u) ∧ p i v' = p i (ψ v) ∧ D i u' v' = true)))) := by
  classical
  intro m hm nb oa ob ia ib chg cc S t0 t1 Gd B n
  let s : Row (Fin n) := (fun u v => decide (B u.val v.val ∨ B v.val u.val), ⟨id, fun _ => rfl⟩)
  have hn : 0 < n := by dsimp [n,nb]; omega
  let F : ℕ → Fin n := fun a => ⟨a % n, Nat.mod_lt _ hn⟩
  let z := fun i => 2*m+9*i
  have raw (a b : ℕ) (ha : a < n) (hb : b < n) (h : B a b) : Edge s (F a) (F b) := by
    have ha' : (F a).val = a := Nat.mod_eq_of_lt ha
    have hb' : (F b).val = b := Nat.mod_eq_of_lt hb
    exact ⟨⟨F a,F b,rfl,rfl,by simp [s,ha',hb',h]⟩,⟨F b,F a,rfl,rfl,by simp [s,ha',hb',h]⟩⟩
  have build (x y v f : ℕ) (hx : x < n) (hy : y < n) (hv : v < n) (hf : f+3 < n)
      (h : ∀ a b, Gd x y v f a b → B a b) :
      Gad s (F x) (F y) (F v) (fun j => F (f+j)) := by
    apply fromGad
    intro a b he
    obtain ⟨ha,hb⟩ := bounds hx hy hv hf he
    exact raw a b ha hb (h a b he)
  have go (i : ℕ) (hi : i < m) : Gad s (F (2*i)) (F (2*i+1)) (F (z i))
      (fun j => F (z i+1+j)) := by
    apply build
    · dsimp [n,nb,z]; omega
    · dsimp [n,nb,z]; omega
    · dsimp [n,nb,z]; omega
    · dsimp [n,nb,z]; omega
    intro a b h
    exact Or.inr (Or.inl ⟨i,hi,Or.inl h⟩)
  have gi (i : ℕ) (hi : i+1 < m) : Gad s (F (2*i)) (F (2*i+1)) (F (z (i+1)))
      (fun j => F (z (i+1)+5+j)) := by
    apply build
    · dsimp [n,nb,z]; omega
    · dsimp [n,nb,z]; omega
    · dsimp [n,nb,z]; omega
    · dsimp [n,nb,z]; omega
    intro a b h
    refine Or.inr (Or.inl ⟨i+1,hi,Or.inr (Or.inl ⟨by dsimp [chg]; omega,?_⟩)⟩)
    have hx : ia (i+1) = 2*i := by dsimp [ia]; omega
    have hy : ib (i+1) = 2*i+1 := by dsimp [ib]; omega
    rwa [hx,hy]
  have hx : ia chg = 2*(m-1) := by dsimp [ia,chg]; omega
  have hy : ib chg = 2*(m-1)+1 := by dsimp [ib,chg]; omega
  have g₀ : Gad s (F S) (F (2*(m-1)+1)) (F (z 0)) (fun j => F (z 0+5+j)) := by
    apply build
    · dsimp [n,nb,z,S]; omega
    · dsimp [n,nb,z,S]; omega
    · dsimp [n,nb,z,S]; omega
    · dsimp [n,nb,z,S]; omega
    intro a b h
    refine Or.inr (Or.inl ⟨chg,by dsimp [chg,nb]; omega,Or.inr (Or.inr ⟨rfl,?_⟩)⟩)
    rwa [hy]
  have g₁ : Gad s (F S) (F t0) (F (S+1)) (fun j => F (S+2+j)) := by
    apply build
    · dsimp [n,nb,t0,S]; omega
    · dsimp [n,nb,t0,S]; omega
    · dsimp [n,nb,t0,S]; omega
    · dsimp [n,nb,t0,S]; omega
    intro a b h
    exact Or.inr (Or.inr (Or.inl h))
  have g₂ : Gad s (F (2*(m-1))) (F t1) (F (S+1)) (fun j => F (S+6+j)) := by
    apply build
    · dsimp [n,nb,t1,S]; omega
    · dsimp [n,nb,t1,S]; omega
    · dsimp [n,nb,t1,S]; omega
    · dsimp [n,nb,t1,S]; omega
    intro a b h
    apply Or.inr
    apply Or.inr
    apply Or.inr
    rwa [hx]
  have e : Edge s (F t0) (F t1) :=
    raw _ _ (by dsimp [n,nb,t0,S]; omega) (by dsimp [n,nb,t1,S]; omega) (Or.inl ⟨rfl,rfl⟩)
  obtain ⟨l,hl,hk,T,hT,ht⟩ := cycleCert s (fun i => F (z i)) (m-1)
    (fun i hi => ⟨_,_,_,_,go i (by omega),gi i (by omega)⟩)
    g₀ (go (m-1) (by omega)) g₁ g₂ e
  refine ⟨l, fun i => (T i).1, fun i => (T i).2.val, hl, by omega,
    fun i => (T i).2.property, ?_, ?_, ?_⟩
  · intro u v
    simp [hT,s]
  · exact congrArg (fun r : Row (Fin n) => r.2.val) hT
  · intro i hi
    rcases ht i hi with h | ⟨a,b,⟨i₁,h₁,e₁⟩,⟨i₂,h₂,e₂⟩⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨i₁,i₂,h₁,h₂,a,b,
        (by simpa only [plus] using congrArg (fun r : Row (Fin n) => r.2.val) e₁), congrArg Prod.fst e₁,
        (by simpa only [join] using congrArg Prod.fst e₂), congrArg (fun r : Row (Fin n) => r.2.val) e₂⟩)
