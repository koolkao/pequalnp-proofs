import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25802

private abbrev Row (A : Type) := (A → A → Bool) × (A → A)

variable {A : Type} [DecidableEq A]

private def Idem (r : Row A) := ∀ x, r.2 (r.2 x) = r.2 x

private def plus (r : Row A) (a b : A) : Row A :=
  (fun u v => if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then true else r.1 u v, r.2)

private def move (a b z : A) := if z = b then a else z

private def joinR (r : Row A) (a b : A) : Row A :=
  (r.1, fun x => move (r.2 a) (r.2 b) (r.2 x))

private def Base (r : Row A) := ∃ f : Fin 4 → A, ∀ x y, x ≠ y →
  ∃ u v, r.2 u = f x ∧ r.2 v = f y ∧ r.1 u v = true

private def Good (r : Row A) (prev : Row A → Prop) :=
  Base r ∨ ∃ a b, prev (plus r a b) ∧ prev (joinR r a b)

private def Der (k : ℕ) (r : Row A) := ∃ (l : ℕ) (s : ℕ → Row A),
  0 < l ∧ l ≤ k ∧ s (l - 1) = r ∧ (∀ i, Idem (s i)) ∧
  ∀ i, i < l → Good (s i) (fun t => ∃ j < i, s j = t)

private theorem one {r : Row A} (h : Idem r) (g : Base r) : Der 1 r :=
  ⟨1, fun _ => r, by decide, le_rfl, rfl, fun _ => h, fun _ _ => Or.inl g⟩

private theorem goodMono {r : Row A} {P Q : Row A → Prop}
    (h : Good r P) (f : ∀ t, P t → Q t) : Good r Q := by
  rcases h with h | ⟨a,b,h,j⟩
  · exact Or.inl h
  · exact Or.inr ⟨a,b,f _ h,f _ j⟩

private theorem combine {r : Row A} (h : Idem r) (a b : A) {k j : ℕ}
    (d : Der k (plus r a b)) (e : Der j (joinR r a b)) : Der (k+j+1) r := by
  obtain ⟨l,s,hl,hk,hs,hsi,hsg⟩ := d
  obtain ⟨n,t,hn,hj,ht,hti,htg⟩ := e
  let z := fun i => if i < l then s i else if i < l+n then t (i-l) else r
  have z₁ {i} (hi : i < l) : z i = s i := by simp [z, hi]
  have z₂ {i} (hi : i < n) : z (l+i) = t i := by simp [z, hi]
  have z₃ {i} (hi : l+n ≤ i) : z i = r := by
    simp [z, show ¬ i < l by omega, show ¬ i < l+n by omega]
  refine ⟨l+n+1,z,by omega,by omega,by simpa using z₃ (i := l+n) le_rfl,?_,?_⟩
  · intro i
    by_cases hi : i < l
    · rw [z₁ hi]; exact hsi _
    by_cases hj' : i < l+n
    · obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (show l ≤ i by omega)
      rw [z₂ (show v < n by omega)]
      exact hti _
    rw [z₃ (by omega)]
    exact h
  · intro i hi
    by_cases hil : i < l
    · rw [z₁ hil]
      apply goodMono (hsg i hil)
      rintro _ ⟨v,hv,rfl⟩
      exact ⟨v,hv,z₁ (by omega)⟩
    by_cases his : i < l+n
    · obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (show l ≤ i by omega)
      have hv : v < n := by omega
      rw [z₂ hv]
      apply goodMono (htg v hv)
      rintro _ ⟨w,hw,rfl⟩
      exact ⟨l+w,by omega,z₂ (by omega)⟩
    rw [z₃ (by omega)]
    exact Or.inr ⟨a,b,⟨l-1,by omega,(z₁ (by omega)).trans hs⟩,
      ⟨l+(n-1),by omega,(z₂ (by omega)).trans ht⟩⟩

private theorem idemPlus {r : Row A} (h : Idem r) (a b : A) : Idem (plus r a b) := h

private theorem idemJoin {r : Row A} (h : Idem r) (a b : A) : Idem (joinR r a b) := by
  intro u
  simp only [joinR,move]
  split <;> rename_i hh
  · rw [h a]; split <;> rfl
  · simp [h u, hh]

private def Link (r : Row A) (x y : A) := ∃ u v, r.2 u = x ∧ r.2 v = y ∧
  r.1 u v = true ∧ r.1 v u = true

omit [DecidableEq A] in
private theorem linkSym {r : Row A} {x y} (e : Link r x y) : Link r y x := by
  obtain ⟨u,v,hu,hv,h,k⟩ := e
  exact ⟨v,u,hv,hu,k,h⟩

private theorem keepPlus {r : Row A} {x y} (a b : A) (e : Link r x y) :
    Link (plus r a b) x y := by
  obtain ⟨u,v,hu,hv,h,k⟩ := e
  exact ⟨u,v,hu,hv,by simp [plus,h],by simp [plus,k]⟩

private theorem newPlus (r : Row A) (a b : A) : Link (plus r a b) (r.2 a) (r.2 b) :=
  ⟨a,b,rfl,rfl,by simp [plus],by simp [plus]⟩

private theorem keepJoin {r : Row A} {x y} (a b : A) (e : Link r x y) :
    Link (joinR r a b) (move (r.2 a) (r.2 b) x) (move (r.2 a) (r.2 b) y) := by
  obtain ⟨u,v,rfl,rfl,h,k⟩ := e
  exact ⟨u,v,rfl,rfl,h,k⟩

private theorem sameJoin (r : Row A) (a b : A) :
    (joinR r a b).2 a = (joinR r a b).2 b := by
  simp [joinR,move]

private abbrev Edges := List (ℕ × ℕ)

private def Fits (r : Row A) (f : ℕ → A) (E : Edges) :=
  ∀ e ∈ E, Link r (r.2 (f e.1)) (r.2 (f e.2))

private def Pattern (A : Type) [DecidableEq A] (E : Edges) (k : ℕ) :=
  ∀ (r : Row A) (f : ℕ → A), Idem r → Fits r f E → Der k r

private def ren (a b i : ℕ) := if i = b then a else i

private def contract (a b : ℕ) (E : Edges) : Edges :=
  E.map (fun (i,j) => (ren a b i, ren a b j))

private theorem patSplit {E : Edges} (a b : ℕ) {k j}
    (d : Pattern A ((a,b)::E) k) (g : Pattern A (contract a b E) j) :
    Pattern A E (k+j+1) := by
  intro r f hr he
  apply combine hr (f a) (f b)
  · apply d _ f (idemPlus hr _ _)
    intro e hh
    rcases List.mem_cons.mp hh with rfl | hh
    · exact newPlus r _ _
    · exact keepPlus _ _ (he e hh)
  · apply g _ f (idemJoin hr _ _)
    have h (i : ℕ) : (joinR r (f a) (f b)).2 (f (ren a b i)) =
        move (r.2 (f a)) (r.2 (f b)) (r.2 (f i)) := by
      by_cases hi : i = b
      · subst i; simp [ren,joinR,move]
      · simp [ren,hi,joinR]
    intro e hh
    obtain ⟨⟨u,v⟩,hu,rfl⟩ := List.mem_map.mp hh
    change Link _ ((joinR r (f a) (f b)).2 (f (ren a b u))) ((joinR r (f a) (f b)).2 (f (ren a b v)))
    rw [h u,h v]
    exact keepJoin (f a) (f b) (he (u,v) hu)

private theorem patBase {E : Edges} (g : Fin 4 → ℕ)
    (h : ∀ i j, i ≠ j → (g i,g j) ∈ E ∨ (g j,g i) ∈ E) : Pattern A E 1 := by
  intro r f hr he
  apply one hr
  refine ⟨fun i => r.2 (f (g i)), ?_⟩
  intro i j hij
  have hh : Link r (r.2 (f (g i))) (r.2 (f (g j))) := by
    rcases h i j hij with hp | hp
    · exact he _ hp
    · exact linkSym (he _ hp)
  obtain ⟨u,v,hu,hv,hed,_⟩ := hh
  exact ⟨u,v,hu,hv,hed⟩

private def localEdges : Edges := [(2,4),(3,4),(0,5),(3,5),(0,6),(2,6),(0,7),(2,7),(4,5),(4,7),(5,6),(2,8),(3,8),(1,9),(3,9),(1,10),(2,10),(1,11),(2,11),(8,9),(8,11),(9,10),(0,1)]

private theorem localPat : Pattern A localEdges 13 := by
  apply patSplit 2 5 (k := 5) (j := 7)
  · apply patSplit 0 2 (k := 1) (j := 3)
    · exact patBase ![0,2,5,6] (by decide)
    · apply patSplit 0 3 (k := 1) (j := 1)
      · exact patBase ![3,4,0,5] (by decide)
      · exact patBase ![9,10,0,1] (by decide)
  · apply patSplit 1 8 (k := 3) (j := 3)
    · apply patSplit 1 2 (k := 1) (j := 1)
      · exact patBase ![1,2,8,11] (by decide)
      · exact patBase ![3,8,1,9] (by decide)
    · apply patSplit 1 4 (k := 1) (j := 1)
      · exact patBase ![2,4,1,3] (by decide)
      · exact patBase ![0,7,1,2] (by decide)


private def Frame (L : A → A → Prop) (x y z a b c d : A) :=
  L y a ∧
  L z a ∧
  L x b ∧
  L z b ∧
  L x c ∧
  L y c ∧
  L x d ∧
  L y d ∧
  L a b ∧
  L a d ∧
  L b c

private def Gadget (r : Row A) (x y z : A) := ∃ a b c d,
  Frame (Link r) x y z (r.2 a) (r.2 b) (r.2 c) (r.2 d)

omit [DecidableEq A] in
private theorem flipG {r : Row A} {x y z} (h : Gadget r x y z) : Gadget r y x z := by
  obtain ⟨a,b,c,d,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10⟩ := h
  exact ⟨b,a,d,c,e2,e3,e0,e1,e7,e6,e5,e4,linkSym e8,e10,e9⟩

omit [DecidableEq A] in
private theorem mapG {r s : Row A} (g : A → A)
    (hp : ∀ u, s.2 u = g (r.2 u))
    (he : ∀ {x y}, Link r x y → Link s (g x) (g y)) {x y z}
    (h : Gadget r x y z) : Gadget s (g x) (g y) (g z) := by
  obtain ⟨a,b,c,d,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10⟩ := h
  refine ⟨a,b,c,d,?_⟩
  rw [hp a,hp b,hp c,hp d]
  exact ⟨he e0,he e1,he e2,he e3,he e4,he e5,he e6,he e7,he e8,he e9,he e10⟩

private theorem two {r : Row A} (hr : Idem r) (x w y z : A)
    (h : Gadget r (r.2 x) (r.2 y) (r.2 z)) (j : Gadget r (r.2 w) (r.2 y) (r.2 z))
    (e : Link r (r.2 x) (r.2 w)) : Der 13 r := by
  obtain ⟨a,b,c,d,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := h
  obtain ⟨a',b',c',d',j0,j1,j2,j3,j4,j5,j6,j7,j8,j9,j10⟩ := j
  let f : ℕ → A
    | 0 => x
    | 1 => w
    | 2 => y
    | 3 => z
    | 4 => a
    | 5 => b
    | 6 => c
    | 7 => d
    | 8 => a'
    | 9 => b'
    | 10 => c'
    | _ => d'
  apply localPat r f hr
  intro p hp
  simp only [localEdges,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact j0
  · exact j1
  · exact j2
  · exact j3
  · exact j4
  · exact j5
  · exact j6
  · exact j7
  · exact j8
  · exact j9
  · exact j10
  · exact e

private theorem forceEq {r : Row A} (hr : Idem r) (x w y z : A)
    (h : Gadget r (r.2 x) (r.2 y) (r.2 z)) (j : Gadget r (r.2 w) (r.2 y) (r.2 z))
    {k} (q : Der k (joinR r x w)) : Der (13+k+1) r := by
  apply combine hr x w _ q
  apply two (idemPlus hr x w) x w y z _ _ (newPlus r x w)
  · exact mapG (r := r) (s := plus r x w) id (fun _ => rfl) (keepPlus x w) h
  · exact mapG (r := r) (s := plus r x w) id (fun _ => rfl) (keepPlus x w) j


private abbrev raw (r : Row A) : Row A := (r.1,id)

omit [DecidableEq A] in
private theorem liftLink (r : Row A) {x y} (h : Link (raw r) x y) : Link r (r.2 x) (r.2 y) := by
  obtain ⟨u,v,hu,hv,he,hf⟩ := h
  exact ⟨u,v,congrArg r.2 hu,congrArg r.2 hv,he,hf⟩

omit [DecidableEq A] in
private theorem liftG (r : Row A) {x y z} (h : Gadget (raw r) x y z) :
    Gadget r (r.2 x) (r.2 y) (r.2 z) :=
  mapG (r := raw r) r.2 (fun _ => rfl) (liftLink r) h

private theorem finish {r : Row A} (hr : Idem r) (a b c s t u z w : A)
    (hac : r.2 a = r.2 c)
    (h₁ : Gadget (raw r) a b z) (h₂ : Gadget (raw r) s c z)
    (h₃ : Gadget (raw r) s t w) (h₄ : Gadget (raw r) b u w) (he : Link (raw r) t u) :
    Der 27 r := by
  apply forceEq (k := 13) hr b s a z (flipG (liftG r h₁))
  · rw [hac]; exact liftG r h₂
  let q := joinR r b s
  apply two (idemJoin hr b s) t u b w
  · rw [sameJoin r b s]
    exact flipG (liftG q h₃)
  · exact flipG (liftG q h₄)
  · exact liftLink q he

private theorem chain (D : A → A → Bool) (ev od z : ℕ → A) (last : A)
    (done : ∀ p, Idem (D,p) → p (ev 0) = p last → Der 27 (D,p))
    (k : ℕ) (hs : ∀ i, i < k →
      Gadget (D,id) (ev (i+1)) (od (i+1)) (z (i+1)) ∧
      Gadget (D,id) (ev i) (od (i+1)) (z (i+1)))
    (p : A → A) (hp : Idem (D,p)) (eq : p (ev k) = p last) :
    Der (14*k+27) (D,p) := by
  induction k generalizing p with
  | zero => exact done p hp eq
  | succ k ih =>
    obtain ⟨hg,hf⟩ := hs k (by omega)
    let r : Row A := (D,p)
    let q := joinR r (ev (k+1)) (ev k)
    rw [show 14*(k+1)+27 = 13+(14*k+27)+1 by omega]
    apply forceEq hp (ev (k+1)) (ev k) (od (k+1)) (z (k+1)) (liftG r hg) (liftG r hf)
    apply ih (fun i hi => hs i (by omega)) q.2 (idemJoin hp _ _)
    calc
      q.2 (ev k) = q.2 (ev (k+1)) := (sameJoin r _ _).symm
      _ = q.2 last := congrArg (move (p (ev (k+1))) (p (ev k))) eq


private def gd : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop := fun x y z f a b =>
    (a = y ∧ b = f) ∨ (a = z ∧ b = f) ∨ (a = x ∧ b = f + 1) ∨ (a = z ∧ b = f + 1) ∨
    (a = x ∧ b = f + 2) ∨ (a = y ∧ b = f + 2) ∨ (a = x ∧ b = f + 3) ∨ (a = y ∧ b = f + 3) ∨
    (a = f ∧ b = f + 1) ∨ (a = f ∧ b = f + 3) ∨ (a = f + 1 ∧ b = f + 2)

private theorem bounds {x y z f i j n : ℕ} (hx : x < n) (hy : y < n) (hz : z < n)
    (hf : f+3 < n) (h : gd x y z f i j) : i < n ∧ j < n := by
  unfold gd at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h <;> omega

omit [DecidableEq A] in
private theorem labelG (D : A → A → Bool) (V : ℕ → A) (x y z f : ℕ)
    (h : ∀ i j, gd x y z f i j → Link (D,id) (V i) (V j)) :
    Gadget (D,id) (V x) (V y) (V z) := by
  refine ⟨V f, V (f+1), V (f+2), V (f+3), ?_⟩
  exact ⟨h _ _ (by simp [gd]),
    h _ _ (by simp [gd]),
    h _ _ (by simp [gd]),
    h _ _ (by simp [gd]),
    h _ _ (by simp [gd]),
    h _ _ (by simp [gd]),
    h _ _ (by simp [gd]),
    h _ _ (by simp [gd]),
    h _ _ (by simp [gd]),
    h _ _ (by simp [gd]),
    h _ _ (by simp [gd])⟩

end PEqualNP.Outside.L_lib_25802

theorem PEqualNP.Outside.L_lib_25802 : ∀ m : ℕ, 2 ≤ m →
  let nb := m
  let oa : ℕ → ℕ := fun v => 2 * v
  let ob : ℕ → ℕ := fun v => 2 * v + 1
  let ia : ℕ → ℕ := fun v => if v = 0 then 1 else 2 * v - 2
  let ib : ℕ → ℕ := fun v => if v = 0 then 2 * m - 2 else 2 * v + 1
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
    0 < len ∧ len ≤ 25 * (m - 1) + 183 ∧ (∀ (i : ℕ) (u : Fin n), p i (p i u) = p i u) ∧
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
  have hn : n = 11*m+12 := rfl
  let V (i : ℕ) : Fin n := ⟨i % n,Nat.mod_lt _ (by omega)⟩
  let D (u v : Fin n) := decide (B u.val v.val ∨ B v.val u.val)
  have edge {i j : ℕ} (hi : i < n) (hj : j < n) (h : B i j) : PEqualNP.Outside.L_lib_25802.Link (D,id) (V i) (V j) := by
    refine ⟨V i,V j,rfl,rfl,?_,?_⟩ <;> simp [D,V,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj,h]
  have gadget (x y z f : ℕ) (hx : x < n) (hy : y < n) (hz : z < n) (hf : f+3 < n)
      (h : ∀ i j, Gd x y z f i j → B i j) : PEqualNP.Outside.L_lib_25802.Gadget (D,id) (V x) (V y) (V z) := by
    apply PEqualNP.Outside.L_lib_25802.labelG D V x y z f
    intro i j hij
    obtain ⟨hi,hj⟩ := PEqualNP.Outside.L_lib_25802.bounds hx hy hz hf hij
    exact edge hi hj (h i j hij)
  let ev (i : ℕ) := V (2*i)
  let od (i : ℕ) := V (2*i+1)
  let z (i : ℕ) := V (2*m+9*i)
  have cert : PEqualNP.Outside.L_lib_25802.Der (14*(m-1)+27) (D,id) := by
    apply PEqualNP.Outside.L_lib_25802.chain D ev od z (ev (m-1)) _ (m-1) _ id (fun _ => rfl) rfl
    · intro p hp heq
      apply PEqualNP.Outside.L_lib_25802.finish hp (ev 0) (od 0) (ev (m-1)) (V S) (V t0) (V t1) (z 0) (V (S+1)) heq
      · apply gadget 0 1 (2*m+9*0) (2*m+9*0+1) (by omega) (by omega) (by omega) (by omega)
        intro i j hij
        exact Or.inr (Or.inl ⟨0,by dsimp [nb]; omega,Or.inl hij⟩)
      · apply gadget S (2*(m-1)) (2*m+9*0) (2*m+9*0+5) (by dsimp [S,nb]; omega)
          (by omega) (by omega) (by omega)
        intro i j hij
        have hb : ib 0 = 2*(m-1) := by simp [ib]; omega
        exact Or.inr (Or.inl ⟨0,by dsimp [nb]; omega,Or.inr (Or.inr ⟨rfl,hb.symm ▸ hij⟩)⟩)
      · apply gadget S t0 (S+1) (S+2)
          (by dsimp [t0,S,nb]; omega) (by dsimp [t0,S,nb]; omega) (by dsimp [t0,S,nb]; omega) (by dsimp [t0,S,nb]; omega)
        intro i j hij
        exact Or.inr (Or.inr (Or.inl hij))
      · apply gadget 1 t1 (S+1) (S+6)
          (by omega) (by dsimp [t1,S,nb]; omega) (by dsimp [t1,S,nb]; omega) (by dsimp [t1,S,nb]; omega)
        intro i j hij
        exact Or.inr (Or.inr (Or.inr hij))
      · exact edge (i := t0) (j := t1) (by dsimp [t0,S,nb]; omega) (by dsimp [t1,S,nb]; omega) (Or.inl ⟨rfl,rfl⟩)
    · intro i hi
      constructor
      · apply gadget (2*(i+1)) (2*(i+1)+1) (2*m+9*(i+1)) (2*m+9*(i+1)+1)
            (by omega) (by omega) (by omega) (by omega)
        intro a b hab
        exact Or.inr (Or.inl ⟨i+1,by dsimp [nb]; omega,Or.inl hab⟩)
      · apply gadget (2*i) (2*(i+1)+1) (2*m+9*(i+1)) (2*m+9*(i+1)+5)
            (by omega) (by omega) (by omega) (by omega)
        intro a b hab
        have ha : ia (i+1) = 2*i := by simp [ia,Nat.mul_add]
        have hb : ib (i+1) = 2*(i+1)+1 := by simp [ib]
        exact Or.inr (Or.inl ⟨i+1,by dsimp [nb]; omega,
          Or.inr (Or.inl ⟨Nat.succ_ne_zero i,ha.symm ▸ hb.symm ▸ hab⟩)⟩)
  obtain ⟨l,s,hl,hk,hs,hd,hg⟩ := cert
  refine ⟨l,fun i => (s i).1,fun i => (s i).2,hl,by omega,hd,?_,?_,?_⟩
  · intro u v
    change (s (l-1)).1 u v = true ↔ _
    rw [hs]
    exact decide_eq_true_iff
  · exact congrArg Prod.snd hs
  · intro i hi
    rcases hg i hi with h | ⟨a,b,⟨v,hv,ev'⟩,⟨w,hw,ew'⟩⟩
    · exact Or.inl h
    · have hvp := congrArg Prod.snd ev'
      have hwd := congrArg Prod.fst ew'
      exact Or.inr (Or.inl ⟨v,w,hv,hw,a,b,hvp,congrArg Prod.fst ev',
        hwd,congrArg Prod.snd ew'⟩)
