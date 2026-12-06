import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25754

variable {X : Type} [DecidableEq X]

abbrev State (X : Type) := (X → X → Bool) × (X → X)

def apart (s : State X) (a b : X) : State X :=
  (fun u v => if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then true else s.1 u v, s.2)

def fuse (s : State X) (a b : X) : State X :=
  (s.1, fun u => if s.2 u = s.2 b then s.2 a else s.2 u)

def Idem (s : State X) := ∀ u, s.2 (s.2 u) = s.2 u

def Base (s : State X) := ∃ f : Fin 4 → X, ∀ x y, x ≠ y →
  ∃ u v, s.2 u = f x ∧ s.2 v = f y ∧ s.1 u v = true

def Rule (earlier : State X → Prop) (s : State X) :=
  Base s ∨ ∃ a b, earlier (apart s a b) ∧ earlier (fuse s a b)

def Valid (F : ℕ → State X) (l : ℕ) := ∀ i, i < l →
  Idem (F i) ∧ Rule (fun t => ∃ j, j < i ∧ F j = t) (F i)

def Win (k : ℕ) (s : State X) := Idem s → ∃ l F,
  0 < l ∧ l ≤ k ∧ F (l-1) = s ∧ Valid F l

theorem monoRule {P Q : State X → Prop} {s} (h : Rule P s) (f : ∀ t, P t → Q t) : Rule Q s := by
  rcases h with h | ⟨a,b,h₁,h₂⟩
  · exact Or.inl h
  · exact Or.inr ⟨a,b,f _ h₁,f _ h₂⟩

theorem widen {s : State X} {k l} (h : Win k s) (hk : k ≤ l) : Win l s := by
  intro hi
  obtain ⟨n,F,hn,hb,he,hF⟩ := h hi
  exact ⟨n,F,hn,hb.trans hk,he,hF⟩

theorem winBase {s : State X} (h : Base s) : Win 1 s := by
  intro hi
  exact ⟨1,fun _ => s,by decide,by decide,rfl,fun _ _ => ⟨hi,Or.inl h⟩⟩

theorem idemFuse {s : State X} (a b : X) (h : Idem s) : Idem (fuse s a b) := by
  intro u
  change ∀ z, s.2 (s.2 z) = s.2 z at h
  by_cases hu : s.2 u = s.2 b
  · by_cases hab : s.2 a = s.2 b <;> simp [fuse, hu, h, hab]
  · simp [fuse, hu, h]

theorem combine {s : State X} {k l} (a b : X)
    (ha : Win k (apart s a b)) (hb : Win l (fuse s a b)) :
    Win (k+l+1) s := by
  intro hi
  obtain ⟨n,F,hn,hk,hF,vF⟩ := ha hi
  obtain ⟨m,G,hm,hl,hG,vG⟩ := hb (idemFuse a b hi)
  let H (i : ℕ) := if i < n then F i else if i < n+m then G (i-n) else s
  have hf {i} (h : i < n) : H i = F i := ite_eq_left h
  have hg {i} (h : i < m) : H (n+i) = G i := by simp [H,h]
  have hs : H (n+m) = s := by simp [H]
  refine ⟨n+m+1,H,by omega,by omega,hs,?_⟩
  intro i hi'
  by_cases h₁ : i < n
  · rw [hf h₁]
    refine ⟨(vF i h₁).1, monoRule (vF i h₁).2 ?_⟩
    rintro t ⟨j,hj,rfl⟩
    exact ⟨j,hj,hf (hj.trans h₁)⟩
  by_cases h₂ : i < n+m
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h₁)
    have hr : r < m := by omega
    rw [hg hr]
    refine ⟨(vG r hr).1, monoRule (vG r hr).2 ?_⟩
    rintro t ⟨j,hj,rfl⟩
    exact ⟨n+j,by omega,hg (hj.trans hr)⟩
  have he : i = n+m := by omega
  subst i
  rw [hs]
  exact ⟨hi,Or.inr ⟨a,b,⟨n-1,by omega,(hf (by omega)).trans hF⟩,
    ⟨n+(m-1),by omega,(hg (by omega)).trans hG⟩⟩⟩

def Same (s : State X) (a b : X) := s.2 a = s.2 b

def Arc (s : State X) (a b : X) :=
  ∃ u v, Same s u a ∧ Same s v b ∧ s.1 u v = true

def Link (s : State X) (a b : X) := Arc s a b ∧ Arc s b a

def Stronger (s t : State X) := (∀ a b, Same s a b → Same t a b) ∧
  ∀ a b, Link s a b → Link t a b

omit [DecidableEq X] in
theorem linkCong {s : State X} {a b x y} (hx : Same s a x) (hy : Same s b y)
    (h : Link s a b) : Link s x y := by
  have tr {i j k z} (h₁ : Same s j k) (h₂ : Same s i z) (hh : Arc s j i) : Arc s k z := by
    rcases hh with ⟨u,v,hu,hv,e⟩
    exact ⟨u,v,Eq.trans hu h₁,Eq.trans hv h₂,e⟩
  exact ⟨tr hx hy h.1,tr hy hx h.2⟩

omit [DecidableEq X] in
theorem rawLink {s : State X} {a b} (h : s.1 a b = true) (h' : s.1 b a = true) :
    Link s a b := ⟨⟨a,b,rfl,rfl,h⟩,⟨b,a,rfl,rfl,h'⟩⟩

theorem branch {s : State X} {k l} (a b : X)
    (ha : ∀ t, Stronger s t → Link t a b → Win k t)
    (hb : ∀ t, Stronger s t → Same t a b → Win l t) : Win (k+l+1) s := by
  apply combine a b
  · apply ha
    · refine ⟨fun _ _ h => h,?_⟩
      have liftArc {x y} (h : Arc s x y) : Arc (apart s a b) x y := by
        obtain ⟨u,v,hu,hv,he⟩ := h
        exact ⟨u,v,hu,hv,by simp [apart,he]⟩
      exact fun _ _ h => ⟨liftArc h.1,liftArc h.2⟩
    · apply rawLink <;> simp [apart]
  · have eqLift {x y} (h : Same s x y) : Same (fuse s a b) x y := by
      change s.2 x = s.2 y at h
      simp [Same,fuse,h]
    apply hb
    · refine ⟨fun _ _ h => eqLift h,?_⟩
      have liftArc {x y} (h : Arc s x y) : Arc (fuse s a b) x y := by
        obtain ⟨u,v,hu,hv,he⟩ := h
        exact ⟨u,v,eqLift hu,eqLift hv,he⟩
      exact fun _ _ h => ⟨liftArc h.1,liftArc h.2⟩
    · simp [Same,fuse]

abbrev Edges := List (ℕ × ℕ)

def Realizes (s : State X) (f : ℕ → X) (E : Edges) :=
  ∀ e ∈ E, Link s (f e.1) (f e.2)

omit [DecidableEq X] in
theorem moveEdges {s t : State X} {f E} (h : Realizes s f E) (ht : Stronger s t) :
    Realizes t f E := fun e he => ht.2 _ _ (h e he)

omit [DecidableEq X] in
theorem includeEdge {s : State X} {f E a b} (h : Realizes s f E) (hl : Link s (f a) (f b)) :
    Realizes s f ((a,b)::E) := by
  rintro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact hl
  · exact h e he

def substEdges (E : Edges) (a b : ℕ) : Edges :=
  E.map fun (x,y) => (if x=b then a else x, if y=b then a else y)

omit [DecidableEq X] in
theorem mergeEdges {s : State X} {f E a b} (h : Realizes s f E) (he : Same s (f a) (f b)) :
    Realizes s f (substEdges E a b) := by
  have hs (i : ℕ) : Same s (f i) (f (if i=b then a else i)) := by
    split
    · subst i; exact Eq.symm he
    · rfl
  rintro e hm
  obtain ⟨⟨x,y⟩,hz,rfl⟩ := List.mem_map.mp hm
  exact linkCong (hs x) (hs y) (h (x,y) hz)

theorem edgeSplit {s : State X} {f E k l} (a b : ℕ) (h : Realizes s f E)
    (h₁ : ∀ t : State X, Realizes t f ((a,b)::E) → Win k t)
    (h₂ : ∀ t : State X, Realizes t f (substEdges E a b) → Win l t) :
    Win (k+l+1) s := by
  apply branch (f a) (f b)
  · exact fun t ht he => h₁ t (includeEdge (moveEdges h ht) he)
  · exact fun t ht he => h₂ t (mergeEdges (moveEdges h ht) he)

def hasPair (E : Edges) (a b : ℕ) := E.contains (a,b) || E.contains (b,a)

theorem clique {s : State X} {f E} (h : Realizes s f E) (v : Fin 4 → ℕ)
    (hc : ∀ i j : Fin 4, i ≠ j → hasPair E (v i) (v j) = true) : Win 1 s := by
  apply winBase
  refine ⟨fun i => s.2 (f (v i)),?_⟩
  intro i j hn
  have hh := hc i j hn
  simp [hasPair] at hh
  rcases hh with hh | hh
  · exact (h _ hh).1
  · exact (h _ hh).2
-- Labels 0 through 7 are ports. Labels 8 through 15 belong to the parity block.
def core (c : Bool) : Edges := if c then
  [(0, 1), (0, 8), (0, 9), (1, 10), (1, 11), (2, 3), (2, 8), (2, 10),
   (3, 9), (3, 11), (4, 5), (4, 12), (4, 13), (5, 14), (5, 15), (6, 7),
   (6, 12), (6, 14), (7, 13), (7, 15), (8, 10), (8, 12), (8, 15), (9, 11),
   (9, 13), (9, 14), (10, 13), (10, 14), (11, 12), (11, 15), (12, 14), (13, 15)]
  else [(0, 1), (0, 8), (0, 9), (1, 10), (1, 11), (2, 3), (2, 8), (2, 10),
   (3, 9), (3, 11), (4, 5), (4, 12), (4, 13), (5, 14), (5, 15), (6, 7),
   (6, 12), (6, 14), (7, 13), (7, 15), (8, 10), (8, 13), (8, 14), (9, 11),
   (9, 12), (9, 15), (10, 12), (10, 15), (11, 13), (11, 14), (12, 14), (13, 15)]

def Mode (s : State X) (d : Bool) (x y : X) := if d then Link s x y else Same s x y

omit [DecidableEq X] in
theorem moveMode {s t : State X} {d x y} (h : Mode s d x y) (hs : Stronger s t) :
    Mode t d x y := by
  cases d
  · exact hs.1 _ _ h
  · exact hs.2 _ _ h

def impose (d : Bool) (E : Edges) (a b : ℕ) :=
  if d then (a,b)::E else substEdges E a b

omit [DecidableEq X] in
theorem imposeMode {s : State X} {d f E a b} (h : Realizes s f E) (hd : Mode s d (f a) (f b)) :
    Realizes s f (impose d E a b) := by
  cases d
  · exact mergeEdges h hd
  · exact includeEdge h hd

theorem bad00 {s : State X} {f} (h : Realizes s f (impose true (impose false (core false) 0 2) 4 6)) : Win 7 s := by
  apply edgeSplit (k := 1) (l := 5) 0 11 h
  · intro t hh
    exact clique hh ![9,11,0,3] (by decide)
  · intro t hh
    apply edgeSplit (k := 1) (l := 3) 10 13 hh
    · intro t hh
      exact clique hh ![0,10,8,13] (by decide)
    · intro t hh
      apply edgeSplit (k := 1) (l := 1) 10 14 hh
      · intro t hh
        exact clique hh ![8,14,0,10] (by decide)
      · intro t hh
        exact clique hh ![6,12,10,4] (by decide)
theorem bad01 {s : State X} {f} (h : Realizes s f (impose false (impose true (core false) 0 2) 4 6)) : Win 7 s := by
  apply edgeSplit (k := 1) (l := 5) 4 15 h
  · intro t hh
    exact clique hh ![4,15,13,7] (by decide)
  · intro t hh
    apply edgeSplit (k := 1) (l := 3) 9 14 hh
    · intro t hh
      exact clique hh ![4,9,12,14] (by decide)
    · intro t hh
      apply edgeSplit (k := 1) (l := 1) 9 10 hh
      · intro t hh
        exact clique hh ![9,10,4,12] (by decide)
      · intro t hh
        exact clique hh ![0,2,8,9] (by decide)
theorem bad10 {s : State X} {f} (h : Realizes s f (impose false (impose false (core true) 0 2) 4 6)) : Win 5 s := by
  apply edgeSplit (k := 1) (l := 3) 0 11 h
  · intro t hh
    exact clique hh ![9,11,0,3] (by decide)
  · intro t hh
    apply edgeSplit (k := 1) (l := 1) 4 15 hh
    · intro t hh
      exact clique hh ![4,15,13,7] (by decide)
    · intro t hh
      exact clique hh ![4,12,8,0] (by decide)
theorem bad11 {s : State X} {f} (h : Realizes s f (impose true (impose true (core true) 0 2) 4 6)) : Win 5 s := by
  apply edgeSplit (k := 1) (l := 3) 0 10 h
  · intro t hh
    exact clique hh ![0,2,8,10] (by decide)
  · intro t hh
    apply edgeSplit (k := 1) (l := 1) 4 14 hh
    · intro t hh
      exact clique hh ![6,12,4,14] (by decide)
    · intro t hh
      exact clique hh ![4,9,0,13] (by decide)

theorem conflict {s : State X} {c d e : Bool} {f : ℕ → X} (h : Realizes s f (core c))
    (h₁ : Mode s d (f 0) (f 2)) (h₂ : Mode s e (f 4) (f 6))
    (hb : (d != e) ≠ c) : Win 7 s := by
  have h₃ := imposeMode (imposeMode h h₁) h₂
  cases c <;> cases d <;> cases e <;> first
    | exact (hb rfl).elim
    | exact bad00 h₃
    | exact bad01 h₃
    | exact widen (bad10 h₃) (by decide)
    | exact widen (bad11 h₃) (by decide)

def place (port head : ℕ → ℕ → X) (m v i : ℕ) :=
  if i < 4 then port (if v = 0 then 0 else v - 1) i
  else if i < 8 then port (if v = 0 then m - 1 else v) (i-4)
  else head v (i-8)

def Blocks (s : State X) (port head : ℕ → ℕ → X) (m : ℕ) :=
  ∀ v, v < m → Realizes s (place port head m v) (core (decide (v=0)))

omit [DecidableEq X] in
theorem moveBlocks {s t : State X} {port head m} (h : Blocks s port head m)
    (ht : Stronger s t) : Blocks t port head m :=
  fun v hv => moveEdges (h v hv) ht

-- Each split tests the next port pair. A change of mode closes the branch locally.
theorem walk {m : ℕ} {port head : ℕ → ℕ → X} (d : Bool)
    (r k : ℕ) (hm : k+r+1=m) {s : State X} (h : Blocks s port head m)
    (h₀ : Mode s d (port 0 0) (port 0 2)) (hk : Mode s d (port k 0) (port k 2)) :
    Win (8*r+7) s := by
  induction r generalizing k s with
  | zero =>
    have he : m-1 = k := by omega
    apply conflict (h 0 (by omega))
    · simpa [place] using h₀
    · simpa [place,he] using hk
    · cases d <;> decide
  | succ r ih =>
    have hstep (e : Bool) (t : State X) (ht : Stronger s t)
        (he : Mode t e (port (k+1) 0) (port (k+1) 2)) :
        Win (if d=e then 8*r+7 else 7) t := by
      by_cases hd : d=e
      · subst e
        rw [ite_eq_left rfl]
        exact ih (k+1) (by omega) (moveBlocks h ht) (moveMode h₀ ht) he
      rw [ite_eq_right hd]
      apply conflict ((moveBlocks h ht) (k+1) (by omega))
      · simpa [place] using moveMode hk ht
      · simpa [place] using he
      · cases d <;> cases e <;> simp_all
    have hb := branch (port (k+1) 0) (port (k+1) 2) (hstep true) (hstep false)
    apply widen hb
    cases d <;> simp <;> omega

theorem cycleWin {m : ℕ} (hm : 4 ≤ m) {port head : ℕ → ℕ → X} {s : State X}
    (h : Blocks s port head m) : Win (25*m+2634) s := by
  have go (d : Bool) (t : State X) (ht : Stronger s t)
      (hd : Mode t d (port 0 0) (port 0 2)) : Win (8*(m-1)+7) t :=
    walk d (m-1) 0 (by omega) (moveBlocks h ht) hd hd
  exact widen (branch (port 0 0) (port 0 2) (go true) (go false)) (by omega)

def lim (m : ℕ) := 2 * (2*m)

def incN (m v s : ℕ) := if v = 0 then (if s < 2 then s else 2*m-4+s) else 2*v-2+s

def meetSide (m x y : ℕ) :=
  x < lim m ∧ lim m ≤ y ∧ (y - lim m) / 8 < m ∧
  ((incN m ((y - lim m) / 8) (2 * ((y - lim m) / 4 % 2)) = x / 2 ∧
    x % 2 = (y - lim m) / 2 % 2) ∨
   (incN m ((y - lim m) / 8) (2 * ((y - lim m) / 4 % 2) + 1) = x / 2 ∧
    x % 2 = (y - lim m) % 2))

def inner (c h k : ℕ) :=
  ((h / 4 % 2 = k / 4 % 2 ∧ h % 2 = k % 2 ∧ h / 2 % 2 ≠ k / 2 % 2) ∨
   (h / 4 % 2 ≠ k / 4 % 2 ∧ (h / 2 % 2 + h % 2 + k / 2 % 2 + k % 2 + c) % 2 = 1))

def adjN (m x y : ℕ) :=
  (x < lim m ∧ y < lim m ∧ x/2 = y/2 ∧ x ≠ y) ∨
  meetSide m x y ∨ meetSide m y x ∨
  (lim m ≤ x ∧ lim m ≤ y ∧ (x-lim m)/8 = (y-lim m)/8 ∧ (x-lim m)/8 < m ∧
    inner (if (x-lim m)/8 = 0 then 1 else 0) (x-lim m) (y-lim m))

theorem adjSym {m x y} (h : adjN m x y) : adjN m y x := by
  rcases h with ⟨hx,hy,he,hn⟩ | h | h | ⟨hx,hy,he,hv,hi⟩
  · exact Or.inl ⟨hy,hx,he.symm,hn.symm⟩
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr (Or.inr ⟨hy,hx,he.symm,he ▸ hv,?_⟩))
    rw [← he]
    rcases hi with ⟨a,b,c⟩ | ⟨a,b⟩
    · exact Or.inl ⟨a.symm,b.symm,c.symm⟩
    · exact Or.inr ⟨a.symm,by convert b using 2; omega⟩

def bank (m v half : ℕ) :=
  if half=0 then (if v=0 then 0 else v-1) else (if v=0 then m-1 else v)

theorem bankLt {m v : ℕ} (hv : v < m) (half : ℕ) : bank m v half < m := by
  unfold bank
  split <;> split <;> omega

theorem incBank {m v half : ℕ} (hm : 4 ≤ m) (ht : half < 2) (b : ℕ) (hb : b < 2) :
    incN m v (2*half+b) = 2*bank m v half + b := by
  unfold incN bank
  split <;> split <;> (first | omega | split <;> omega)

def term (m v i : ℕ) := 4 * bank m v (i/4) + i % 4

def body (m v h : ℕ) := lim m + 8*v + h

def code (m v i : ℕ) := if i < 8 then term m v i else body m v (i-8)

theorem termLt {m v} (hv : v < m) (i : ℕ) : term m v i < lim m := by
  have := bankLt hv (i/4)
  unfold term lim
  omega

theorem termDiv (m v i : ℕ) : term m v i / 2 = 2*bank m v (i/4) + i/2 % 2 := by
  unfold term
  omega

theorem termMod (m v i : ℕ) : term m v i % 2 = i % 2 := by
  unfold term
  omega

theorem normBody (m v : ℕ) {h : ℕ} (hh : h < 8) :
    lim m ≤ body m v h ∧ (body m v h - lim m)/8 = v ∧
    (body m v h - lim m)/4 % 2 = h/4 % 2 ∧
    (body m v h - lim m)/2 % 2 = h/2 % 2 ∧
    (body m v h - lim m) % 2 = h % 2 := by
  unfold body
  omega

def hit (i h : ℕ) :=
  i / 4 = h / 4 % 2 ∧ ((i / 2 % 2 = 0 ∧ i % 2 = h / 2 % 2) ∨
    (i / 2 % 2 = 1 ∧ i % 2 = h % 2))

def tagCond (c : Bool) (i j : ℕ) :=
  i < 16 ∧ j < 16 ∧ ((i < 8 ∧ j < 8 ∧ i/2=j/2 ∧ i≠j) ∨
  (i < 8 ∧ 8 ≤ j ∧ hit i (j-8)) ∨ (8 ≤ i ∧ 8 ≤ j ∧ inner c.toNat (i-8) (j-8)))

def tag (c : Bool) (i j : ℕ) : Bool :=
  @decide (tagCond c i j) (by unfold tagCond hit inner; infer_instance)

theorem coreTag (c : Bool) : ∀ p ∈ core c, tag c p.1 p.2 = true := by
  cases c <;> decide

theorem tagSpec {c : Bool} {i j : ℕ} (ht : tag c i j = true) : tagCond c i j := by
  let : Decidable (tagCond c i j) := by unfold tagCond hit inner; infer_instance
  unfold tag at ht
  exact of_decide_eq_true ht

theorem sideHit {m v i h : ℕ} (hm : 4 ≤ m) (hv : v < m) (hh : h < 8) (hi : hit i h) :
    meetSide m (term m v i) (body m v h) := by
  obtain ⟨hl,hv',hq,hb,hp⟩ := normBody m v hh
  refine ⟨termLt hv i,hl,by rwa [hv'],?_⟩
  rw [hv',hq,hb,hp,termDiv,termMod,hi.1]
  have hhalf : h/4 % 2 < 2 := by omega
  rcases hi.2 with ⟨he,he'⟩ | ⟨he,he'⟩
  · exact Or.inl ⟨by simpa [he] using incBank (v := v) hm hhalf 0 (by decide),he'⟩
  · exact Or.inr ⟨by simpa [he] using incBank (v := v) hm hhalf 1 (by decide),he'⟩

theorem codeAdj {m v i j : ℕ} (hm : 4 ≤ m) (hv : v < m)
    (ht : tag (decide (v=0)) i j = true) : adjN m (code m v i) (code m v j) := by
  obtain ⟨hi,hj, hh | hh | hh⟩ := tagSpec ht
  · obtain ⟨ha,hb,he,hn⟩ := hh
    simp only [code,ha,hb,ite_true]
    have hs : i/4=j/4 := by omega
    refine Or.inl ⟨termLt hv i,termLt hv j,by rw [termDiv,termDiv,hs,he],?_⟩
    intro h
    have h' := congrArg (fun x => x % 2) h
    change term m v i % 2 = term m v j % 2 at h'
    rw [termMod,termMod] at h'
    omega
  · obtain ⟨ha,hb,h⟩ := hh
    simp only [code,ha,Nat.not_lt.mpr hb,ite_true,ite_false]
    exact Or.inr (Or.inl (sideHit hm hv (by omega) h))
  · obtain ⟨ha,hb,h⟩ := hh
    simp only [code,Nat.not_lt.mpr ha,Nat.not_lt.mpr hb,ite_false]
    obtain ⟨hl,hu,hq,hr,hp⟩ := normBody m v (h := i-8) (by omega)
    obtain ⟨hl',hu',hq',hr',hp'⟩ := normBody m v (h := j-8) (by omega)
    refine Or.inr (Or.inr (Or.inr ⟨hl,hl',hu.trans hu'.symm,by rwa [hu],?_⟩))
    unfold inner at *
    rw [hu,hq,hr,hp,hq',hr',hp']
    by_cases hz : v=0 <;> simpa [hz] using h

def bound (m : ℕ) := lim m + 8*m

def clip (m : ℕ) (hm : 4 ≤ m) (x : ℕ) : Fin (bound m) :=
  if h : x < bound m then ⟨x,h⟩ else ⟨0,by unfold bound lim; omega⟩

def portAt (m : ℕ) (hm : 4 ≤ m) (v i : ℕ) := clip m hm (4*v+i)
def headAt (m : ℕ) (hm : 4 ≤ m) (v h : ℕ) := clip m hm (body m v h)

theorem placeCode (m : ℕ) (hm : 4 ≤ m) (v i : ℕ) :
    place (portAt m hm) (headAt m hm) m v i = clip m hm (code m v i) := by
  unfold place code term portAt headAt bank
  by_cases ha : i < 4
  · have hb : i < 8 := by omega
    simp [ha,hb,Nat.div_eq_of_lt ha,Nat.mod_eq_of_lt ha]
  by_cases hb : i < 8
  · have hq : i/4=1 := by omega
    have hr : i % 4=i-4 := by omega
    simp [ha,hb,hq,hr]
  simp [ha,hb]

theorem codeLt {m v i : ℕ} (hv : v < m) (hi : i < 16) : code m v i < bound m := by
  unfold code bound
  split
  · have := termLt hv i
    omega
  · unfold body
    omega

theorem placedVal {m v i : ℕ} (hm : 4 ≤ m) (hv : v < m) (hi : i < 16) :
    (place (portAt m hm) (headAt m hm) m v i).val = code m v i := by
  simp [placeCode,clip,codeLt hv hi]

noncomputable def start (m : ℕ) : State (Fin (bound m)) := by
  classical
  exact (fun x y => decide (adjN m x.val y.val),fun u => u)

theorem startAdj {m} (u v : Fin (bound m)) : (start m).1 u v = true ↔ adjN m u.val v.val := by
  classical
  simp [start]

theorem startBlocks {m} (hm : 4 ≤ m) : Blocks (start m) (portAt m hm) (headAt m hm) m := by
  intro v hv e he
  have ht := coreTag _ e he
  have hp := tagSpec ht
  have he' := codeAdj hm hv ht
  apply rawLink
  · apply (startAdj _ _).2
    rwa [placedVal hm hv hp.1,placedVal hm hv hp.2.1]
  · apply (startAdj _ _).2
    rw [placedVal hm hv hp.2.1,placedVal hm hv hp.1]
    exact adjSym he'

theorem result {m : ℕ} (hm : 4 ≤ m) :
  ∃ (len : ℕ) (D : ℕ → Fin (bound m) → Fin (bound m) → Bool) (p : ℕ → Fin (bound m) → Fin (bound m)),
    0 < len ∧ len ≤ 25 * m + 2634 ∧ (∀ (i : ℕ) (u : Fin (bound m)), p i (p i u) = p i u) ∧
    (∀ u v : Fin (bound m), ((D (len - 1) u v = true) ↔ (adjN m u.val v.val))) ∧ p (len - 1) = (fun u => u) ∧
    (∀ i, i < len →
      ((∃ f : Fin 4 → Fin (bound m), ∀ x y, x ≠ y → ∃ u v : Fin (bound m), p i u = f x ∧ p i v = f y ∧ D i u v = true) ∨
        (∃ i1 i2 : ℕ, i1 < i ∧ i2 < i ∧ ∃ a b : Fin (bound m),
          p i1 = p i ∧
          D i1 = (fun u v => if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then true else D i u v) ∧
          D i2 = D i ∧
          p i2 = (fun u => if p i u = p i b then p i a else p i u)) ∨
        (∃ i1 : ℕ, i1 < i ∧ ∃ ψ : Fin (bound m) → Fin (bound m),
          (∀ u v : Fin (bound m), p i1 u = p i1 v → p i (ψ u) = p i (ψ v)) ∧
          (∀ u v : Fin (bound m), D i1 u v = true → ∃ u' v' : Fin (bound m), p i u' = p i (ψ u) ∧ p i v' = p i (ψ v) ∧ D i u' v' = true)))) := by
  classical
  obtain ⟨l,F,hl,hb,hF,hv⟩ := cycleWin hm
    (startBlocks hm) (fun _ => rfl)
  let S (i : ℕ) := if i < l then F i else start m
  have hS {i : ℕ} (h : i < l) : S i = F i := ite_eq_left h
  have hlast : S (l-1) = start m := (hS (by omega)).trans hF
  refine ⟨l,fun i => (S i).1,fun i => (S i).2,hl,hb,?_,?_,?_,?_⟩
  · intro i u
    dsimp only
    by_cases h : i < l
    · rw [hS h]
      exact (hv i h).1 u
    · simp only [S,ite_eq_right h]
      rfl
  · intro u v
    dsimp only
    rw [hlast]
    exact startAdj u v
  · dsimp only
    rw [hlast]
    rfl
  · intro i hi
    dsimp only
    simp only [hS hi]
    rcases (hv i hi).2 with h | ⟨a,b,⟨j,hj,h₁⟩,⟨k,hk,h₂⟩⟩
    · exact Or.inl h
    · refine Or.inr (Or.inl ⟨j,k,hj,hk,a,b,?_⟩)
      rw [hS (hj.trans hi),hS (hk.trans hi),h₁,h₂]
      exact ⟨rfl,rfl,rfl,rfl⟩

end PEqualNP.Outside.L_lib_25754

theorem PEqualNP.Outside.L_lib_25754 : ∀ m : ℕ, 4 ≤ m →
  let nb := m
  let ne := 2 * m
  let inc : ℕ → ℕ → ℕ := fun v s => if v = 0 then (if s < 2 then s else 2 * m - 4 + s) else 2 * v - 2 + s
  let c : ℕ → ℕ := fun v => if v = 0 then 1 else 0
  let L := 2 * ne
  let A : (ℕ → ℕ) → ℕ → ℕ → Prop := fun c x y =>
    (x < L ∧ y < L ∧ x / 2 = y / 2 ∧ x ≠ y) ∨
    (x < L ∧ L ≤ y ∧ (y - L) / 8 < nb ∧ ((inc ((y - L) / 8) (2 * ((y - L) / 4 % 2)) = x / 2 ∧ x % 2 = (y - L) / 2 % 2) ∨ (inc ((y - L) / 8) (2 * ((y - L) / 4 % 2) + 1) = x / 2 ∧ x % 2 = (y - L) % 2))) ∨
    (y < L ∧ L ≤ x ∧ (x - L) / 8 < nb ∧ ((inc ((x - L) / 8) (2 * ((x - L) / 4 % 2)) = y / 2 ∧ y % 2 = (x - L) / 2 % 2) ∨ (inc ((x - L) / 8) (2 * ((x - L) / 4 % 2) + 1) = y / 2 ∧ y % 2 = (x - L) % 2))) ∨
    (L ≤ x ∧ L ≤ y ∧ (x - L) / 8 = (y - L) / 8 ∧ (x - L) / 8 < nb ∧
      (((x - L) / 4 % 2 = (y - L) / 4 % 2 ∧ (x - L) % 2 = (y - L) % 2 ∧ (x - L) / 2 % 2 ≠ (y - L) / 2 % 2) ∨
       ((x - L) / 4 % 2 ≠ (y - L) / 4 % 2 ∧ ((x - L) / 2 % 2 + (x - L) % 2 + (y - L) / 2 % 2 + (y - L) % 2 + c ((x - L) / 8)) % 2 = 1)))
  let n := L + 8 * nb
  ∃ (len : ℕ) (D : ℕ → Fin n → Fin n → Bool) (p : ℕ → Fin n → Fin n),
    0 < len ∧ len ≤ 25 * m + 2634 ∧ (∀ (i : ℕ) (u : Fin n), p i (p i u) = p i u) ∧
    (∀ u v : Fin n, ((D (len - 1) u v = true) ↔ (A c u.val v.val))) ∧ p (len - 1) = (fun u => u) ∧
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
  intro m hm
  exact PEqualNP.Outside.L_lib_25754.result hm
