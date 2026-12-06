import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25801

variable {N : ℕ}

abbrev V (N : ℕ) := Fin N
abbrev Row (N : ℕ) := (V N → V N → Bool) × (V N → V N)

def Idem (r : Row N) := ∀ u, r.2 (r.2 u) = r.2 u

def Edge (r : Row N) (a b : V N) :=
  ∃ u v, r.2 u = a ∧ r.2 v = b ∧ r.1 u v = true

def Base (r : Row N) :=
  ∃ f : Fin 4 → V N, ∀ x y, x ≠ y → Edge r (f x) (f y)

def MapTo (s r : Row N) :=
  ∃ ψ : V N → V N, (∀ u v, s.2 u = s.2 v → r.2 (ψ u) = r.2 (ψ v)) ∧
    ∀ u v, s.1 u v = true → Edge r (r.2 (ψ u)) (r.2 (ψ v))

def apart (r : Row N) (a b : V N) : Row N :=
  (fun u v => if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then true else r.1 u v, r.2)

def joinR (r : Row N) (a b : V N) : Row N :=
  (r.1, fun u => if r.2 u = r.2 b then r.2 a else r.2 u)

def Rule (P : Row N → Prop) (r : Row N) :=
  Base r ∨ (∃ a b, P (apart r a b) ∧ P (joinR r a b)) ∨ ∃ s, P s ∧ MapTo s r

theorem rule_mono {P Q : Row N → Prop} (h : ∀ s, P s → Q s) {r} :
    Rule P r → Rule Q r := by
  rintro (hb | ⟨a,b,ha,hb⟩ | ⟨s,hs,hm⟩)
  · exact Or.inl hb
  · exact Or.inr (Or.inl ⟨a,b,h _ ha,h _ hb⟩)
  · exact Or.inr (Or.inr ⟨s,h _ hs,hm⟩)

def Earlier (P : Row N → Prop) (l : List (Row N)) (r : Row N) := P r ∨ r ∈ l

def Valid (P : Row N → Prop) : List (Row N) → Prop
  | [] => True
  | r :: l => Idem r ∧ Rule (Earlier P l) r ∧ Valid P l

theorem valid_mono {P Q : Row N → Prop} (h : ∀ s, P s → Q s) {l} :
    Valid P l → Valid Q l := by
  induction l with
  | nil => simp [Valid]
  | cons r l ih =>
    rintro ⟨hi,hr,hl⟩
    exact ⟨hi,rule_mono (fun _ => Or.imp_left (h _)) hr,ih hl⟩

theorem valid_append {P : Row N → Prop} {l t : List (Row N)} (hl : Valid (Earlier P t) l)
    (ht : Valid P t) : Valid P (l ++ t) := by
  induction l with
  | nil => exact ht
  | cons r l ih =>
    rcases hl with ⟨hi,hr,hl⟩
    refine ⟨hi,rule_mono ?_ hr,ih hl⟩
    rintro s ((h | h) | h)
    · exact Or.inl h
    · exact Or.inr (List.mem_append_right _ h)
    · exact Or.inr (List.mem_append_left _ h)

def Der (P : Row N → Prop) (k : ℕ) (r : Row N) :=
  ∃ l : List (Row N), l.length + 1 ≤ k ∧ Valid P (r :: l)

theorem der_mono {P Q : Row N → Prop} (h : ∀ s, P s → Q s) {k r} :
    Der P k r → Der Q k r := by
  rintro ⟨l,hl,hv⟩
  exact ⟨l,hl,valid_mono h hv⟩

theorem der_weaken {P : Row N → Prop} {k j r} (h : k ≤ j) : Der P k r → Der P j r := by
  rintro ⟨l,hl,hv⟩
  exact ⟨l,hl.trans h,hv⟩

theorem der_one {P : Row N → Prop} {r} (hi : Idem r) (h : Rule P r) : Der P 1 r :=
  ⟨[], by simp, hi,rule_mono (fun _ => Or.inl) h,trivial⟩

theorem der_cut {P : Row N → Prop} {k j s r} (hs : Der P k s)
    (hr : Der (fun t => P t ∨ t = s) j r) : Der P (k + j) r := by
  obtain ⟨l,hl,vl⟩ := hs
  obtain ⟨t,ht,vt⟩ := hr
  have hw : Valid (Earlier P (s :: l)) (r :: t) := by
    apply valid_mono _ vt
    rintro u (h | rfl)
    · exact Or.inl h
    · exact Or.inr List.mem_cons_self
  refine ⟨t ++ s :: l, ?_,valid_append hw vl⟩
  simp only [List.length_append, List.length_cons]
  omega

theorem der_split {P : Row N → Prop} {k j r} (hi : Idem r) (a b : V N)
    (ha : Der P k (apart r a b)) (hb : Der P j (joinR r a b)) : Der P (k+j+1) r := by
  have hb' : Der (fun t => P t ∨ t = apart r a b) j (joinR r a b) :=
    der_mono (fun _ => Or.inl) hb
  apply der_weaken (k := k + (j + 1)) (by omega)
  apply der_cut ha (der_cut hb' ?_)
  exact der_one hi (Or.inr (Or.inl ⟨a,b,Or.inl (Or.inr rfl),Or.inr rfl⟩))


def Stronger (r s : Row N) :=
  (∀ u v, r.2 u = r.2 v → s.2 u = s.2 v) ∧ ∀ u v, r.1 u v = true → s.1 u v = true

theorem strong_refl (r : Row N) : Stronger r r := ⟨fun _ _ h => h, fun _ _ h => h⟩

theorem strong_trans {r s t : Row N} (h : Stronger r s) (g : Stronger s t) : Stronger r t :=
  ⟨fun u v e => g.1 u v (h.1 u v e), fun u v e => g.2 u v (h.2 u v e)⟩

theorem apart_strong (r : Row N) (a b) : Stronger r (apart r a b) := by
  refine ⟨fun _ _ h => h, ?_⟩
  intro u v h
  simp [apart,h]

theorem join_strong (r : Row N) (a b) : Stronger r (joinR r a b) := by
  refine ⟨?_, fun _ _ h => h⟩
  intro u v h
  simp [joinR,h]

theorem join_idem {r : Row N} (hr : Idem r) (a b) : Idem (joinR r a b) := by
  intro u
  simp only [joinR]
  by_cases h : r.2 u = r.2 b
  · simp [h,hr a]
  · simp [h,hr u]

theorem join_eq (r : Row N) (a b) : (joinR r a b).2 a = (joinR r a b).2 b := by
  simp [joinR]

def Link (r : Row N) (a b : V N) := Edge r (r.2 a) (r.2 b) ∧ Edge r (r.2 b) (r.2 a)

theorem link_sym {r : Row N} {a b} (h : Link r a b) : Link r b a := h.symm

theorem link_strong {r s : Row N} (hs : Stronger r s) {a b} (h : Link r a b) : Link s a b := by
  have g : ∀ x y, Edge r (r.2 x) (r.2 y) → Edge s (s.2 x) (s.2 y) := by
    rintro x y ⟨u,v,hu,hv,he⟩
    exact ⟨u,v,hs.1 _ _ hu,hs.1 _ _ hv,hs.2 _ _ he⟩
  exact ⟨g _ _ h.1,g _ _ h.2⟩

theorem apart_link (r : Row N) (a b) : Link (apart r a b) a b :=
  ⟨⟨a,b,rfl,rfl,by simp [apart]⟩,⟨b,a,rfl,rfl,by simp [apart]⟩⟩

def Tri (r : Row N) (q : Fin 3 → V N) := ∀ i j, i ≠ j → Link r (q i) (q j)

theorem four {r : Row N} (a b c d : V N) (h1 : Link r a b) (h2 : Link r a c)
    (h3 : Link r a d) (h4 : Link r b c) (h5 : Link r b d) (h6 : Link r c d) : Base r := by
  refine ⟨![r.2 a,r.2 b,r.2 c,r.2 d],?_⟩
  intro i j h
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | exact h1.1 | exact h1.2 | exact h2.1 | exact h2.2 | exact h3.1 | exact h3.2 | exact h4.1 | exact h4.2 | exact h5.1 | exact h5.2 | exact h6.1 | exact h6.2

theorem paint_one {P : Row N → Prop} {k r} (hi : Idem r) (q : Fin 3 → V N)
    (ht : Tri r q) (a : V N) (h : ∀ s, Idem s → Stronger r s →
      (∃ i, s.2 a = s.2 (q i)) → Der P k s) : Der P (3*k+4) r := by
  let r1 := apart r a (q 0)
  let r2 := apart r1 a (q 1)
  let r3 := apart r2 a (q 2)
  have h1 : Stronger r r1 := apart_strong ..
  have h2 : Stronger r1 r2 := apart_strong ..
  have h3 : Stronger r2 r3 := apart_strong ..
  have hs := strong_trans h1 (strong_trans h2 h3)
  have hb : Base r3 := four a (q 0) (q 1) (q 2)
    (link_strong (strong_trans h2 h3) (apart_link ..)) (link_strong h3 (apart_link ..))
    (apart_link ..) (link_strong hs (ht 0 1 (by decide)))
    (link_strong hs (ht 0 2 (by decide))) (link_strong hs (ht 1 2 (by decide)))
  have go {t : Row N} (hei : Idem t) (he : Stronger r t) (i : Fin 3) :
      Der P k (joinR t a (q i)) :=
    h _ (join_idem hei a (q i)) (strong_trans he (join_strong ..)) ⟨i,join_eq t _ _⟩
  have d3 := der_one (P := P) (r := r3) hi (Or.inl hb)
  have d2 := der_split (r := r2) hi a (q 2) d3 (go (t := r2) hi (strong_trans h1 h2) 2)
  have d1 := der_split (r := r1) hi a (q 1) d2 (go (t := r1) hi h1 1)
  exact der_weaken (by omega) (der_split hi a (q 0) d1 (go hi (strong_refl _) 0))

def Painted (r : Row N) (q : Fin 3 → V N) (xs : List (V N)) :=
  ∀ a ∈ xs, ∃ i, r.2 a = r.2 (q i)

theorem paint {P : Row N → Prop} {r} (hi : Idem r) (q : Fin 3 → V N) (ht : Tri r q)
    (xs : List (V N)) (h : ∀ s, Idem s → Stronger r s → Painted s q xs → ¬ Base s →
      Rule P s) : Der P (3^(xs.length+1)-2) r := by
  induction xs generalizing r with
  | nil =>
    apply der_one hi
    by_cases hb : Base r
    · exact Or.inl hb
    · exact h _ hi (strong_refl _) (by simp [Painted]) hb
  | cons a xs ih =>
    have hk : 2 ≤ 3^(xs.length+1) := by
      rw [pow_succ]
      have : 0 < 3^xs.length := by positivity
      omega
    apply der_weaken (k := 3*(3^(xs.length+1)-2)+4) (by
      simp only [List.length_cons, pow_succ (3 : ℕ) (xs.length+1)]
      omega)
    apply paint_one hi q ht a
    rintro s hs hst ⟨i,he⟩
    apply ih hs (fun u v huv => link_strong hst (ht u v huv))
    intro t hti hts hp hb
    apply h t hti (strong_trans hst hts) _ hb
    intro b hmem
    rcases List.mem_cons.mp hmem with rfl | hm
    · exact ⟨i,hts.1 _ _ he⟩
    · exact hp b hm

def Gad (r : Row N) (x y z a b c d : V N) :=
  Link r y a ∧ Link r z a ∧ Link r x b ∧ Link r z b ∧ Link r x c ∧ Link r y c ∧
  Link r x d ∧ Link r y d ∧ Link r a b ∧ Link r a d ∧ Link r b c

def Cell (r : Row N) (x y z : V N) := ∃ a b c d, Gad r x y z a b c d

def Box (r : Row N) (x y u v : V N) := ∃ z, Cell r x y z ∧ Cell r u v z

theorem gad_tri {r : Row N} {x y z a b c d} (g : Gad r x y z a b c d) :
    Tri r ![z,a,b] := by
  obtain ⟨_,za,_,zb,_,_,_,_,ab,_,_⟩ := g
  intro i j h
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | exact za | exact zb | exact ab | exact link_sym za | exact link_sym zb | exact link_sym ab

theorem link_congr {r : Row N} {a b u v} (ha : r.2 a = r.2 u) (hb : r.2 b = r.2 v)
    (h : Link r a b) : Link r u v := by
  simpa only [Link,ha,hb] using h

theorem link_loop {r : Row N} {a b} (h : Link r a b) (e : r.2 a = r.2 b) : Base r := by
  refine ⟨fun _ => r.2 b, fun _ _ _ => ?_⟩
  exact (link_congr e rfl h).1

theorem gad_strong {r s : Row N} (hs : Stronger r s) {x y z a b c d}
    (h : Gad r x y z a b c d) : Gad s x y z a b c d := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩ := h
  exact ⟨link_strong hs h1,link_strong hs h2,link_strong hs h3,link_strong hs h4,
    link_strong hs h5,link_strong hs h6,link_strong hs h7,link_strong hs h8,
    link_strong hs h9,link_strong hs h10,link_strong hs h11⟩

theorem cell_strong {r s : Row N} (hs : Stronger r s) {x y z}
    (h : Cell r x y z) : Cell s x y z := by
  obtain ⟨a,b,c,d,g⟩ := h
  exact ⟨a,b,c,d,gad_strong hs g⟩

def Tint (r : Row N) (q : Fin 3 → V N) (x : V N) (i : Fin 3) := r.2 x = r.2 (q i)

theorem cell_sum {r : Row N} {q : Fin 3 → V N} (ht : Tri r q) (hn : ¬ Base r)
    {x y z} (h : Cell r x y z) {i j k} (hi : Tint r q x i) (hj : Tint r q y j)
    (hk : Tint r q z k) : i+j+k = 0 := by
  obtain ⟨a,b,c,d,ya,za,xb,zb,xc,yc,xd,yd,ab,ad,bc⟩ := h
  by_contra bad
  have hh : (i = j ∧ i ≠ k) ∨ (i = k ∧ i ≠ j) ∨ (j = k ∧ i ≠ j) := by
    revert bad
    exact (by decide : ∀ i j k : Fin 3, ¬ i+j+k = 0 →
      (i = j ∧ i ≠ k) ∨ (i = k ∧ i ≠ j) ∨ (j = k ∧ i ≠ j)) i j k
  apply hn
  rcases hh with ⟨rfl,hne⟩ | ⟨rfl,hne⟩ | ⟨rfl,hne⟩
  · exact four x z a b (link_congr hi.symm hk.symm (ht _ _ hne))
      (link_congr (hj.trans hi.symm) rfl ya) xb za zb ab
  · exact four x y a d (link_congr hi.symm hj.symm (ht _ _ hne))
      (link_congr (hk.trans hi.symm) rfl za) xd ya yd ad
  · exact four x y b c (link_congr hi.symm hj.symm (ht _ _ hne)) xb xc
      (link_congr (hk.trans hj.symm) rfl zb) yc bc

theorem cell_make {r : Row N} {q : Fin 3 → V N} (ht : Tri r q)
    {x y z} {i j k} (hi : Tint r q x i) (hj : Tint r q y j) (hk : Tint r q z k)
    (hs : i+j+k = 0) : Cell r x y z := by
  have ex : ∀ i j k : Fin 3, i+j+k = 0 → ∃ a b c d : Fin 3,
      j ≠ a ∧ k ≠ a ∧ i ≠ b ∧ k ≠ b ∧ i ≠ c ∧ j ≠ c ∧ i ≠ d ∧ j ≠ d ∧
      a ≠ b ∧ a ≠ d ∧ b ≠ c := by decide
  obtain ⟨a,b,c,d,ya,za,xb,zb,xc,yc,xd,yd,ab,ad,bc⟩ := ex _ _ _ hs
  exact ⟨q a,q b,q c,q d,link_congr hj.symm rfl (ht _ _ ya),
    link_congr hk.symm rfl (ht _ _ za),link_congr hi.symm rfl (ht _ _ xb),
    link_congr hk.symm rfl (ht _ _ zb),link_congr hi.symm rfl (ht _ _ xc),
    link_congr hj.symm rfl (ht _ _ yc),link_congr hi.symm rfl (ht _ _ xd),
    link_congr hj.symm rfl (ht _ _ yd),ht _ _ ab,ht _ _ ad,ht _ _ bc⟩

theorem box_make {r : Row N} {q : Fin 3 → V N} (ht : Tri r q)
    {x y u v} {i j k l} (hi : Tint r q x i) (hj : Tint r q y j)
    (hk : Tint r q u k) (hl : Tint r q v l) (hs : i+j = k+l) : Box r x y u v := by
  refine ⟨q (-(i+j)), cell_make ht hi hj (i := i) (k := -(i+j)) rfl (by simp), ?_⟩
  exact cell_make ht hk hl (k := -(i+j)) rfl (by simp [hs])


abbrev Ports (X : Type) := X × X × X × X

def Fits {X : Type} (r : Row N) (f : X → V N) (b : Ports X) :=
  Box r (f b.1) (f b.2.1) (f b.2.2.1) (f b.2.2.2)

def Model {X : Type} (r : Row N) (l : List (Ports X)) (s t : X) :=
  ∃ f : X → V N, Link r (f s) (f t) ∧ ∀ b ∈ l, Fits r f b

theorem box_strong {r s : Row N} (hs : Stronger r s) {x y u v}
    (h : Box r x y u v) : Box s x y u v := by
  obtain ⟨z,h1,h2⟩ := h
  exact ⟨z,cell_strong hs h1,cell_strong hs h2⟩

theorem fits_strong {X : Type} {r s : Row N} (hs : Stronger r s) {f : X → V N} {b}
    (h : Fits r f b) : Fits s f b := box_strong hs h

theorem cell_congr {r : Row N} {x y z x' y'} (hx : r.2 x = r.2 x') (hy : r.2 y = r.2 y')
    (h : Cell r x y z) : Cell r x' y' z := by
  obtain ⟨a,b,c,d,ya,za,xb,zb,xc,yc,xd,yd,ab,ad,bc⟩ := h
  exact ⟨a,b,c,d,link_congr hy rfl ya,za,link_congr hx rfl xb,zb,
    link_congr hx rfl xc,link_congr hy rfl yc,link_congr hx rfl xd,link_congr hy rfl yd,ab,ad,bc⟩

theorem box_congr {r : Row N} {x y u v x' y' u' v'} (hx : r.2 x = r.2 x')
    (hy : r.2 y = r.2 y') (hu : r.2 u = r.2 u') (hv : r.2 v = r.2 v')
    (h : Box r x y u v) : Box r x' y' u' v' := by
  obtain ⟨z,h1,h2⟩ := h
  exact ⟨z,cell_congr hx hy h1,cell_congr hu hv h2⟩

theorem cell_flip {r : Row N} {x y z} (h : Cell r x y z) : Cell r y x z := by
  obtain ⟨a,b,c,d,ya,za,xb,zb,xc,yc,xd,yd,ab,ad,bc⟩ := h
  exact ⟨b,a,d,c,xb,zb,ya,za,yd,xd,yc,xc,link_sym ab,bc,ad⟩

def Pairs {X : Type} (x y z a b c d : X) : List (X × X) :=
  [(y,a),(z,a),(x,b),(z,b),(x,c),(y,c),(x,d),(y,d),(a,b),(a,d),(b,c)]

theorem pairs_iff {X : Type} (r : Row N) (f : X → V N) (x y z a b c d : X) :
    (∀ uv ∈ Pairs x y z a b c d, Link r (f uv.1) (f uv.2)) ↔
      Gad r (f x) (f y) (f z) (f a) (f b) (f c) (f d) := by
  simp [Pairs,Gad]

abbrev Site (X : Type) (m : ℕ) := X ⊕ (Fin m × Fin 9)

def tileEdges {X : Type} {m : ℕ} (b : Ports X) (i : Fin m) : List (Site X m × Site X m) :=
  let a := fun j : Fin 9 => Sum.inr (i,j)
  Pairs (.inl b.1) (.inl b.2.1) (a 0) (a 1) (a 2) (a 3) (a 4) ++
  Pairs (.inl b.2.2.1) (.inl b.2.2.2) (a 0) (a 5) (a 6) (a 7) (a 8)

def Edges {X : Type} (l : List (Ports X)) (s t : X) (u v : Site X l.length) :=
  (u = .inl s ∧ v = .inl t) ∨ ∃ i, (u,v) ∈ tileEdges l[i] i

theorem tile_witness {X : Type} {r : Row N} {f : X → V N} {b} (h : Fits r f b) :
    ∃ a : Fin 9 → V N,
      Gad r (f b.1) (f b.2.1) (a 0) (a 1) (a 2) (a 3) (a 4) ∧
      Gad r (f b.2.2.1) (f b.2.2.2) (a 0) (a 5) (a 6) (a 7) (a 8) := by
  obtain ⟨z,⟨a,b,c,d,h1⟩,a',b',c',d',h2⟩ := h
  exact ⟨![z,a,b,c,d,a',b',c',d'],h1,h2⟩

theorem model_iff {X : Type} {r : Row N} {l : List (Ports X)} {s t} :
    Model r l s t ↔ ∃ g : Site X l.length → V N,
      ∀ u v, Edges l s t u v → Link r (g u) (g v) := by
  classical
  constructor
  · rintro ⟨f,hst,hf⟩
    have haux (i : Fin l.length) := tile_witness (hf l[i] (List.getElem_mem ..))
    choose a ha using haux
    let g : Site X l.length → V N := Sum.elim f (fun p => a p.1 p.2)
    refine ⟨g,?_⟩
    rintro u v (⟨rfl,rfl⟩ | ⟨i,h⟩)
    · exact hst
    · rcases List.mem_append.mp h with h | h
      · exact (pairs_iff r g (.inl l[i].1) (.inl l[i].2.1) (.inr (i,0)) (.inr (i,1)) (.inr (i,2)) (.inr (i,3)) (.inr (i,4))).mpr (ha i).1 (u,v) h
      · exact (pairs_iff r g (.inl l[i].2.2.1) (.inl l[i].2.2.2) (.inr (i,0)) (.inr (i,5)) (.inr (i,6)) (.inr (i,7)) (.inr (i,8))).mpr (ha i).2 (u,v) h
  · rintro ⟨g,hg⟩
    refine ⟨fun x => g (.inl x), hg _ _ (Or.inl ⟨rfl,rfl⟩), ?_⟩
    intro b hb
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hb
    let i : Fin l.length := ⟨j,hj⟩
    let a := fun k : Fin 9 => g (.inr (i,k))
    refine ⟨a 0,⟨a 1,a 2,a 3,a 4,?_⟩,a 5,a 6,a 7,a 8,?_⟩
    · apply (pairs_iff r g ..).mp
      intro uv hm
      exact hg _ _ (Or.inr ⟨i,List.mem_append_left _ hm⟩)
    · apply (pairs_iff r g ..).mp
      intro uv hm
      exact hg _ _ (Or.inr ⟨i,List.mem_append_right _ hm⟩)

theorem present {X : Type} [Fintype X] {l : List (Ports X)} (s t : X)
    (hc : Fintype.card X + l.length * 9 ≤ N) :
    ∃ r : Row N, Idem r ∧ Model r l s t ∧ ∀ y, Model y l s t → MapTo r y := by
  classical
  let A := Site X l.length
  have hc' : Fintype.card A ≤ Fintype.card (V N) := by simpa [A,Site,V] using hc
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc'
  let raw := fun a b : V N => ∃ u v : A, e u = a ∧ e v = b ∧ Edges l s t u v
  let r : Row N := (fun a b => decide (raw a b ∨ raw b a),id)
  refine ⟨r,fun _ => rfl,model_iff.mpr ⟨e,?_⟩,?_⟩
  · intro u v h
    have hh : raw (e u) (e v) := ⟨u,v,rfl,rfl,h⟩
    exact ⟨⟨e u,e v,rfl,rfl,by simp [r,hh]⟩,⟨e v,e u,rfl,rfl,by simp [r,hh]⟩⟩
  · intro y hy
    obtain ⟨g,hg⟩ := model_iff.mp hy
    let ψ := Function.extend e g (fun _ => g (.inl s))
    have he (u : A) : ψ (e u) = g u := e.injective.extend_apply ..
    refine ⟨ψ,fun u v huv => congrArg (fun w => y.2 (ψ w)) huv,?_⟩
    intro a b h
    change decide (raw a b ∨ raw b a) = true at h
    rcases of_decide_eq_true h with ⟨u,v,rfl,rfl,huv⟩ | ⟨u,v,rfl,rfl,huv⟩
    · simpa only [he] using (hg u v huv).1
    · simpa only [he] using (hg u v huv).2


def outs {X : Type} (b : Ports X) := [b.1,b.2.1]
def ins {X : Type} (b : Ports X) := [b.2.2.1,b.2.2.2]

def Good {X : Type} (l : List (Ports X)) (s t : X) :=
  (s :: l.flatMap outs).Nodup ∧ (s :: l.flatMap outs).Perm (t :: l.flatMap ins)

theorem box_rows {r : Row N} {w x y z : V N} (h : Box r w x y z) :
    Box r x w y z ∧ Box r w x z y ∧ Box r x w z y := by
  obtain ⟨a,b,c⟩ := h
  exact ⟨⟨a,cell_flip b,c⟩,⟨a,b,cell_flip c⟩,⟨a,cell_flip b,cell_flip c⟩⟩

def Bisim {X : Type} (l k : List (Ports X)) :=
  (l.flatMap outs).Perm (k.flatMap outs) ∧ (l.flatMap ins).Perm (k.flatMap ins) ∧
  ∀ {n} (r : Row n) (f : X → V n), (∀ b ∈ l, Fits r f b) → ∀ b ∈ k, Fits r f b

theorem bisim_perm {X : Type} {l k : List (Ports X)} (h : l.Perm k) : Bisim l k :=
  ⟨h.flatMap_right outs,h.flatMap_right ins,fun _ _ hfit b hb => hfit b (h.mem_iff.mpr hb)⟩

theorem bisim_trans {X : Type} {l k j : List (Ports X)} (h : Bisim l k) (g : Bisim k j) :
    Bisim l j := ⟨h.1.trans g.1,h.2.1.trans g.2.1,fun r f hf => g.2.2 r f (h.2.2 r f hf)⟩

theorem bisim_append {X : Type} {l k j u : List (Ports X)} (h : Bisim l k) (g : Bisim j u) :
    Bisim (l++j) (k++u) := by
  refine ⟨by simpa only [List.flatMap_append] using h.1.append g.1,
    by simpa only [List.flatMap_append] using h.2.1.append g.2.1,?_⟩
  intro n r f hf b hb
  rcases List.mem_append.mp hb with hb | hb
  · exact h.2.2 r f (fun c hc => hf c (List.mem_append_left _ hc)) b hb
  · exact g.2.2 r f (fun c hc => hf c (List.mem_append_right _ hc)) b hb

theorem bisim_good {X : Type} {l k : List (Ports X)} (h : Bisim l k) {s t}
    (g : Good l s t) : Good k s t :=
  ⟨(h.1.cons s).nodup_iff.mp g.1,((h.1.cons s).symm.trans g.2).trans (h.2.1.cons t)⟩

theorem orient {X : Type} {b : Ports X} {e i} (he : e ∈ outs b) (hi : i ∈ ins b) :
    ∃ x y, Bisim [b] [(e,x,i,y)] := by
  obtain ⟨a,b,c,d⟩ := b
  simp only [outs,ins,List.mem_cons,List.not_mem_nil,or_false] at he hi
  rcases he with rfl | rfl <;> rcases hi with rfl | rfl
  case' inl.inl => refine ⟨b,d,?_,?_,?_⟩
  case' inl.inr => refine ⟨b,c,?_,?_,?_⟩
  case' inr.inl => refine ⟨a,d,?_,?_,?_⟩
  case' inr.inr => refine ⟨a,c,?_,?_,?_⟩
  all_goals first
    | simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,outs,ins]
      first | exact List.Perm.refl _ | exact List.Perm.swap ..
    | intro n r f hfit p hp
      simp only [List.mem_singleton] at hp
      subst p
      obtain hb := hfit _ List.mem_cons_self
      first | exact hb | exact (box_rows hb).1 | exact (box_rows hb).2.1 | exact (box_rows hb).2.2

def Near {X : Type} (a b : Ports X) := ∃ e, e ∈ outs a ∧ e ∈ ins b

theorem next_box {X : Type} {l : List (Ports X)} {s t} (h : Good l s t) (b) (hb : b ∈ l) :
    ∃ c ∈ l, Near b c := by
  classical
  have sub : (outs b).Sublist (l.flatMap outs) := by
    simpa using (List.singleton_sublist.mpr hb).flatMap outs
  have hn := ((List.nodup_cons.mp h.1).2.sublist sub)
  have ha : b.1 ≠ b.2.1 := by simpa [outs] using hn
  have he : ∃ e ∈ outs b, e ≠ t := by
    by_cases hh : b.1 = t
    · exact ⟨b.2.1,by simp [outs],fun ht => ha (hh.trans ht.symm)⟩
    · exact ⟨b.1,by simp [outs],hh⟩
  obtain ⟨e,he,hne⟩ := he
  have hm := h.2.mem_iff.mp (List.mem_cons_of_mem s (List.mem_flatMap.mpr ⟨b,hb,he⟩))
  obtain ⟨c,hc,hec⟩ := List.mem_flatMap.mp ((List.mem_cons.mp hm).resolve_left hne)
  exact ⟨c,hc,e,he,hec⟩


def Path {X : Type} (i : X) : List (Ports X) → X → Prop
  | [], w => i = w
  | b :: l,w => i ∈ ins b ∧ ∃ j ∈ outs b, Path j l w

theorem path_snoc {X : Type} {l : List (Ports X)} {i w b j}
    (h : Path i l w) (hi : w ∈ ins b) (ho : j ∈ outs b) : Path i (l ++ [b]) j := by
  induction l generalizing i with
  | nil => exact ⟨h ▸ hi, j,ho,rfl⟩
  | cons c l ih =>
    obtain ⟨h1,k,hk,h2⟩ := h
    exact ⟨h1,k,hk,ih h2⟩

theorem path_tail {X : Type} {l k : List (Ports X)} {i w b} (h : Path i (l ++ b :: k) w) :
    ∃ j ∈ outs b, Path j k w := by
  induction l generalizing i with
  | nil => exact h.2
  | cons c l ih => exact ih h.2.choose_spec.2

theorem seek {X : Type} {l : List (Ports X)} {s t} (h : Good l s t)
    (seen rest : List (Ports X)) (hp : l.Perm (seen++rest)) (b : Ports X) (hb : b ∈ l)
    (i w : X) (hw : Path i seen w) (hi : w ∈ ins b) :
    ∃ cy other e, cy ≠ [] ∧ l.Perm (cy++other) ∧ Path e cy e := by
  classical
  by_cases hseen : b ∈ seen
  · obtain ⟨a,k,rfl⟩ := List.append_of_mem hseen
    obtain ⟨j,hj,hh⟩ := path_tail hw
    refine ⟨b::k,a++rest,w, List.cons_ne_nil _ _,hp.trans ?_,hi,j,hj,hh⟩
    simpa only [List.append_assoc] using
      (List.perm_append_comm (l₁ := a) (l₂ := b::k)).append_right rest
  · have hrest := (List.mem_append.mp (hp.mem_iff.mp hb)).resolve_left hseen
    obtain ⟨a,k,rfl⟩ := List.append_of_mem hrest
    obtain ⟨c,hc,j,hj,hjc⟩ := next_box h b hb
    apply seek h (seen++[b]) (a++k) _ c hc i j (path_snoc hw hi hj) hjc
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hp.trans (List.perm_middle.append_left seen)
termination_by rest.length
decreasing_by simp_all

theorem has_cycle {X : Type} {l : List (Ports X)} {s t} (h : Good l s t) (hn : l ≠ []) :
    ∃ cy other e, cy ≠ [] ∧ l.Perm (cy++other) ∧ Path e cy e := by
  cases l with
  | nil => contradiction
  | cons b l =>
    apply seek h [] (b::l) (List.Perm.refl _) b List.mem_cons_self b.2.2.1 b.2.2.1 rfl
    simp [ins]

def portMap {X Y : Type} (f : X → Y) (b : Ports X) : Ports Y :=
  (f b.1,f b.2.1,f b.2.2.1,f b.2.2.2)

theorem relabel_lists {X Y : Type} (f : X → Y) (l : List (Ports X)) :
    (l.map (portMap f)).flatMap outs = (l.flatMap outs).map f ∧
    (l.map (portMap f)).flatMap ins = (l.flatMap ins).map f := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons b l ih => simp [portMap,outs,ins,ih.1,ih.2]

def repl {X : Type} [DecidableEq X] (x y a : X) := if a = x then y else a

theorem remove_good {X : Type} [DecidableEq X] {l : List (Ports X)} {e x y s t}
    (h : Good ((e,x,e,y)::l) s t) :
    Good (l.map (portMap (repl x y))) (repl x y s) (repl x y t) := by
  let a := s :: l.flatMap outs
  let b := t :: l.flatMap ins
  have pa : (s :: (((e,x,e,y)::l).flatMap outs)).Perm (e :: x :: a) :=
    List.perm_append_comm (l₁ := [s]) (l₂ := [e,x]) |>.append_right _
  have pb : (t :: (((e,x,e,y)::l).flatMap ins)).Perm (e :: y :: b) :=
    List.perm_append_comm (l₁ := [t]) (l₂ := [e,y]) |>.append_right _
  have hnd := (List.nodup_cons.mp (pa.nodup_iff.mp h.1)).2
  obtain ⟨hnot,ha⟩ := List.nodup_cons.mp hnd
  have heq : a.map (repl x y) = a := by
    apply List.map_congr_left (g := id) (l := a) _ |>.trans (List.map_id a)
    intro i hi
    simp [repl,show i ≠ x from fun h => hnot (h ▸ hi)]
  have hh := (((pa.symm.trans h.2).trans pb).cons_inv.map (repl x y))
  simp only [List.map_cons,repl,ite_true] at hh
  have hy : (if y = x then y else y) = y := by simp
  rw [hy] at hh
  obtain ⟨ho,hi⟩ := relabel_lists (repl x y) l
  unfold Good
  rw [ho,hi]
  change (a.map (repl x y)).Nodup ∧ _
  exact ⟨heq.symm ▸ ha, hh.cons_inv⟩


def Sol {X : Type} (N k : ℕ) (l : List (Ports X)) (s t : X) :=
  ∀ r : Row N, Idem r → Model r l s t → Der (fun _ => False) k r

theorem via {X : Type} [Fintype X] {l : List (Ports X)} {s t k j} {r : Row N}
    (hc : Fintype.card X + l.length*9 ≤ N) (h : Sol N k l s t)
    (g : ∀ P : Row N → Prop, (∀ y, Model y l s t → Rule P y) → Der P j r) :
    Der (fun _ => False) (k+j) r := by
  obtain ⟨u,hu,hm,hh⟩ := present s t hc
  exact der_cut (h u hu hm) (g _ (fun y hy => Or.inr (Or.inr ⟨u,Or.inr rfl,hh y hy⟩)))

theorem remove_sol {X : Type} [Fintype X] [DecidableEq X] {l : List (Ports X)} {e x y s t k}
    (hc : Fintype.card X + l.length*9 ≤ N)
    (small : Sol N k (l.map (portMap (repl x y))) (repl x y s) (repl x y t)) :
    Sol N (k+79) ((e,x,e,y)::l) s t := by
  intro r hr hm
  obtain ⟨f,hst,hf⟩ := hm
  obtain ⟨z,⟨a,b,c,d,hg⟩,hg2⟩ := hf _ List.mem_cons_self
  let q := ![z,a,b]
  have hq : Tri r q := gad_tri hg
  apply via (by simpa using hc) small
  intro P hp
  apply paint hr q hq [f e,f x,f y]
  intro u hu hsu hw hn
  have ht : Tri u q := fun _ _ h => link_strong hsu (hq _ _ h)
  obtain ⟨i,hi⟩ := hw (f e) (by simp)
  obtain ⟨j,hj⟩ := hw (f x) (by simp)
  obtain ⟨k,hk⟩ := hw (f y) (by simp)
  have h0 : Tint u q z 0 := rfl
  have v1 := cell_sum ht hn ⟨a,b,c,d,gad_strong hsu hg⟩ hi hj h0
  have v2 := cell_sum ht hn (cell_strong hsu hg2) hi hk h0
  have hjk : j = k := add_left_cancel (add_right_cancel (v1.trans v2.symm))
  have he (w : X) : u.2 (f w) = u.2 (f (repl x y w)) := by
    by_cases h : w = x
    · subst w
      simpa [repl,hjk] using hj.trans (hjk ▸ hk.symm)
    · simp [repl,h]
  apply hp
  refine ⟨f,link_congr (he _) (he _) (link_strong hsu hst),?_⟩
  rintro _ hb
  obtain ⟨b,hbl,rfl⟩ := List.mem_map.mp hb
  exact box_congr (he _) (he _) (he _) (he _) (fits_strong hsu (hf b (List.mem_cons_of_mem _ hbl)))

theorem rotate_good {X : Type} {l : List (Ports X)} {i j k x y u v s t : X}
    (h : Good ((j,x,i,y)::(k,u,j,v)::l) s t) :
    Good ((k,j,i,y)::(x,u,j,v)::l) s t := by
  have ho : (s :: ([(j,x,i,y),(k,u,j,v)]++l).flatMap outs).Perm
      (s :: ([(k,j,i,y),(x,u,j,v)]++l).flatMap outs) := by
    apply List.Perm.cons
    exact (List.perm_middle (l₁ := [j,x]) (l₂ := u :: l.flatMap outs))
  exact ⟨ho.nodup_iff.mp h.1,ho.symm.trans h.2⟩

theorem rotate_sol {X : Type} [Fintype X] [DecidableEq X] {l : List (Ports X)} {i j k x y u v s t : X}
    {K : ℕ} (hc : Fintype.card X + (l.length+2)*9 ≤ N)
    (hh : Good ((j,x,i,y)::(k,u,j,v)::l) s t)
    (small : Sol N K ((k,j,i,y)::(x,u,j,v)::l) s t) :
    Sol N (K+19681) ((j,x,i,y)::(k,u,j,v)::l) s t := by
  intro r hr hm
  obtain ⟨f,hst,hf⟩ := hm
  obtain ⟨z,⟨a,b,c,d,hg⟩,hg2⟩ := hf _ List.mem_cons_self
  obtain ⟨z',hg3,hg4⟩ := hf _ (List.mem_cons_of_mem _ List.mem_cons_self)
  let q := ![z,a,b]
  have hq : Tri r q := gad_tri hg
  apply via (by simpa using hc) small
  intro P hp
  apply der_weaken (k := 3^(8+1)-2) (by decide)
  apply paint hr q hq [f i,f j,f k,f x,f y,f u,f v,z']
  intro w hw hsw hpaint hn
  have ht : Tri w q := fun _ _ h => link_strong hsw (hq _ _ h)
  obtain ⟨ci,hi⟩ := hpaint (f i) (by simp)
  obtain ⟨cj,hj⟩ := hpaint (f j) (by simp)
  obtain ⟨ck,hk⟩ := hpaint (f k) (by simp)
  obtain ⟨cx,hx⟩ := hpaint (f x) (by simp)
  obtain ⟨cy,hy⟩ := hpaint (f y) (by simp)
  obtain ⟨cu,hu⟩ := hpaint (f u) (by simp)
  obtain ⟨cv,hv⟩ := hpaint (f v) (by simp)
  obtain ⟨cz,hz⟩ := hpaint z' (by simp)
  have h0 : Tint w q z 0 := rfl
  have h1 := cell_sum ht hn ⟨a,b,c,d,gad_strong hsw hg⟩ hj hx h0
  have h2 := cell_sum ht hn (cell_strong hsw hg2) hi hy h0
  have h3 := cell_sum ht hn (cell_strong hsw hg3) hk hu hz
  have h4 := cell_sum ht hn (cell_strong hsw hg4) hj hv hz
  let f' := fun a : X => if a = j then q (cj+cx-ck) else f a
  have hA := hh.1
  have hB := hh.2.nodup_iff.mp hA
  change (s::j::x::k::u::l.flatMap outs).Nodup at hA
  change (t::i::y::j::v::l.flatMap ins).Nodup at hB
  simp only [List.nodup_cons,List.mem_cons,not_or] at hA hB
  obtain ⟨⟨hsj,_⟩,⟨hjx,hjk,hju,hjo⟩,_⟩ := hA
  obtain ⟨⟨_,_,htj,_⟩,⟨_,hij,_⟩,⟨hyj,_⟩,⟨hjv,hji⟩,_⟩ := hB
  have fj : f' j = q (cj+cx-ck) := by simp [f']
  have keep (a : X) (ha : a ≠ j) : f' a = f a := by simp [f',ha]
  have hnew : ck+(cj+cx-ck) = ci+cy := by rw [add_comm ck,sub_add_cancel]; exact add_right_cancel (h1.trans h2.symm)
  have hnew' : cx+cu = (cj+cx-ck)+cv := by
    have hpq := add_right_cancel (h3.trans h4.symm)
    linear_combination (norm := abel) hpq
  apply hp
  refine ⟨f',?_,?_⟩
  · rw [keep s (by solve_by_elim [Ne.symm]),keep t (by solve_by_elim [Ne.symm])]
    exact link_strong hsw hst
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · change Box w (f' k) (f' j) (f' i) (f' y)
      rw [fj,keep k (by solve_by_elim [Ne.symm]),keep i (by solve_by_elim [Ne.symm]),keep y (by solve_by_elim [Ne.symm])]
      exact box_make ht hk (j := cj+cx-ck) rfl hi hy hnew
    rcases List.mem_cons.mp hb with rfl | hb
    · change Box w (f' x) (f' u) (f' j) (f' v)
      rw [fj,keep x (by solve_by_elim [Ne.symm]),keep u (by solve_by_elim [Ne.symm]),keep v (by solve_by_elim [Ne.symm])]
      exact box_make ht hx hu (k := cj+cx-ck) rfl hv hnew'
    have ho : j ∉ l.flatMap outs := hjo
    have hi : j ∉ l.flatMap ins := hji
    have go {o : X} (h : o ∈ outs b) : o ≠ j := fun eq => ho (eq ▸ List.mem_flatMap.mpr ⟨b,hb,h⟩)
    have gi {o : X} (h : o ∈ ins b) : o ≠ j := fun eq => hi (eq ▸ List.mem_flatMap.mpr ⟨b,hb,h⟩)
    change Box w (f' _) (f' _) (f' _) (f' _)
    rw [keep _ (go (by simp [outs] : b.1 ∈ outs b)),keep _ (go (by simp [outs] : b.2.1 ∈ outs b)),
      keep _ (gi (by simp [ins] : b.2.2.1 ∈ ins b)),keep _ (gi (by simp [ins] : b.2.2.2 ∈ ins b))]
    exact fits_strong hsw (hf _ (by simp [hb]))


theorem bisim_sol {X : Type} {k : ℕ} {l m : List (Ports X)} {s t} (h : Bisim l m)
    (hs : Sol N k m s t) : Sol N k l s t := by
  rintro r hi ⟨f,he,hf⟩
  exact hs r hi ⟨f,he,h.2.2 r f hf⟩

theorem cut_cycle {X : Type} [Fintype X] [DecidableEq X] {K : ℕ}
    (b : Ports X) (cs rest : List (Ports X)) (e s t : X)
    (hc : Fintype.card X + (cs.length+rest.length+1)*9 ≤ N) (path : Path e (b::cs) e)
    (good : Good ((b::cs)++rest) s t)
    (rec : ∀ (l : List (Ports X)) (s t), l.length = cs.length+rest.length →
      Good l s t → Sol N K l s t) :
    Sol N (K+79+19681*cs.length) ((b::cs)++rest) s t := by
  induction cs generalizing b e rest with
  | nil =>
    obtain ⟨hi,j,hj,he⟩ := path
    change j = e at he
    subst j
    obtain ⟨x,y,ho⟩ := orient hj hi
    have hsim := bisim_append ho (bisim_perm (List.Perm.refl rest))
    apply bisim_sol hsim
    apply remove_sol (l := rest) (by simp at hc; omega)
    apply rec
    · simp
    · exact remove_good (bisim_good hsim good)
  | cons c cs ih =>
    obtain ⟨hi,j,hj,hp⟩ := path
    obtain ⟨hi',k,hk,hp⟩ := hp
    obtain ⟨x,y,hb⟩ := orient hj hi
    obtain ⟨u,v,hh⟩ := orient hk hi'
    let a : Ports X := (k,j,e,y)
    let d : Ports X := (x,u,j,v)
    have hs := bisim_append hb (bisim_append hh (bisim_perm (List.Perm.refl (cs++rest))))
    have hg := bisim_good hs good
    have hg' := rotate_good hg
    have pm : (a :: d :: (cs++rest)).Perm ((a::cs)++d::rest) :=
      (List.perm_middle.symm.cons a)
    have hm := bisim_perm pm
    have hshort : Path e (a::cs) e := ⟨by simp [a,ins],k,by simp [a,outs],hp⟩
    have hsm := ih a (d::rest) e (by simp_all [List.length_cons]; omega) hshort
      (bisim_good hm hg') (fun l s t hl g => rec l s t (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hl) g)
    have hrot := rotate_sol (by simp_all [List.length_append]; omega) hg (bisim_sol hm hsm)
    intro r hr hmodel
    apply der_weaken _ (bisim_sol hs hrot r hr hmodel)
    simp only [List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

def cost : ℕ → ℕ
  | 0 => 1
  | m+1 => cost m + 79 + 19681*m

theorem solve_net {X : Type} [Fintype X] [DecidableEq X] (m : ℕ)
    (l : List (Ports X)) (s t : X) (hl : l.length = m) (hc : Fintype.card X + m*9 ≤ N)
    (h : Good l s t) : Sol N (cost m) l s t := by
  induction m generalizing l s t with
  | zero =>
    have : l = [] := List.length_eq_zero_iff.mp hl
    subst l
    have he : s = t := by simpa [Good] using h.2
    subst t
    rintro r hi ⟨f,hf,_⟩
    exact der_one hi (Or.inl (link_loop hf rfl))
  | succ m ih =>
    obtain ⟨cy,rest,e,hne,pm,hp⟩ := has_cycle h (by rintro rfl; simp at hl)
    cases cy with
    | nil => contradiction
    | cons b cs =>
      have he := pm.length_eq
      simp only [List.length_append,List.length_cons] at he
      have hh := bisim_perm pm
      have hcut := cut_cycle (K := cost m) b cs rest e s t (by omega) hp (bisim_good hh h)
        (fun k s t hk hg => ih k s t (by omega) (by omega) hg)
      intro r hr hm
      apply der_weaken _ (bisim_sol hh hcut r hr hm)
      simp only [cost]
      omega

theorem cost_bound (m : ℕ) : cost (m+1) + 241 ≤ 74+2185+m*(6559+19681*m) := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [cost]
    nlinarith


theorem listing {l : List (Row N)} (hl : Valid (fun _ => False) l) :
    ∃ A : ℕ → Row N, (∀ i, Idem (A i)) ∧
      (∀ r ∈ l, ∃ i < l.length, A i = r) ∧
      ∀ i < l.length, Rule (fun s => ∃ j < i, A j = s) (A i) := by
  induction l with
  | nil => exact ⟨fun _ => (fun _ _ => false,id),fun _ _ => rfl,by simp,by simp⟩
  | cons r l ih =>
    obtain ⟨hr,hs,hv⟩ := hl
    obtain ⟨A,hi,hm,ha⟩ := ih hv
    let B := fun i => if i = l.length then r else A i
    have hold {i} (h : i < l.length) : B i = A i := by simp [B,Nat.ne_of_lt h]
    refine ⟨B,fun i => ?_,?_,?_⟩
    · by_cases h : i = l.length <;> simp [B,h,hr,hi]
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨l.length,by simp,by simp [B]⟩
      · obtain ⟨i,h,he⟩ := hm _ hb
        exact ⟨i,by simp; omega,(hold h).trans he⟩
    · intro i h
      by_cases he : i = l.length
      · subst i
        change Rule _ (if l.length = l.length then r else _)
        rw [ite_eq_left_iff.mpr (by simp)]
        apply rule_mono _ hs
        rintro b (hbad | hb)
        · contradiction
        · obtain ⟨j,hj,he⟩ := hm b hb
          exact ⟨j,hj,(hold hj).trans he⟩
      · have hh : i < l.length := by simp at h; omega
        rw [hold hh]
        apply rule_mono _ (ha i hh)
        rintro b ⟨j,hj,hb⟩
        exact ⟨j,hj,(hold (hj.trans hh)).trans hb⟩

theorem export_rows {r : Row N} {K} (hd : Der (fun _ => False) K r) :
    ∃ (len : ℕ) (A : ℕ → Row N), 0 < len ∧ len ≤ K ∧ (∀ i, Idem (A i)) ∧ A (len-1) = r ∧
      ∀ i < len, Rule (fun s => ∃ j < i, A j = s) (A i) := by
  obtain ⟨l,hl,hr,hs,hv⟩ := hd
  obtain ⟨A,hi,hm,ha⟩ := listing hv
  let B := fun i => if i = l.length then r else A i
  have hold {i} (h : i < l.length) : B i = A i := by simp [B,Nat.ne_of_lt h]
  refine ⟨l.length+1,B,by omega,hl,?_,by simp [B],?_⟩
  · intro i
    by_cases h : i = l.length <;> simp [B,h,hr,hi]
  · intro i h
    by_cases he : i = l.length
    · subst i
      simp only [B,ite_true]
      apply rule_mono _ hs
      rintro b (hbad | hb)
      · contradiction
      · obtain ⟨j,hj,he⟩ := hm b hb
        exact ⟨j,hj,(hold hj).trans he⟩
    · have hh : i < l.length := by omega
      rw [hold hh]
      apply rule_mono _ (ha i hh)
      rintro b ⟨j,hj,hb⟩
      exact ⟨j,hj,(hold (hj.trans hh)).trans hb⟩

theorem nodup_full {X : Type} [Fintype X] (l : List X) (h : ∀ a, a ∈ l)
    (hl : l.length = Fintype.card X) : l.Nodup := by
  have hs : Function.Surjective l.get := fun a => List.mem_iff_get.mp (h a)
  have hi := ((Fintype.bijective_iff_surjective_and_card l.get).mpr ⟨hs,by simpa using hl⟩).1
  exact List.nodup_iff_injective_get.mpr hi

theorem port_lengths {X : Type} (l : List (Ports X)) :
    (l.flatMap outs).length = 2*l.length ∧ (l.flatMap ins).length = 2*l.length := by
  induction l with
  | nil => simp
  | cons b l ih => simp [outs,ins,ih.1,ih.2]; omega

theorem full_good {m} (l : List (Ports (Fin (2*m+1)))) (s t) (hl : l.length = m)
    (ho : ∀ a, a ∈ s :: l.flatMap outs) (hi : ∀ a, a ∈ t :: l.flatMap ins) : Good l s t := by
  obtain ⟨lo,li⟩ := port_lengths l
  have d1 := nodup_full _ ho (by simp [lo,hl])
  have d2 := nodup_full _ hi (by simp [li,hl])
  exact ⟨d1,(List.perm_ext_iff_of_nodup d1 d2).mpr (fun a => ⟨fun _ => hi a,fun _ => ho a⟩)⟩

theorem discharge {X : Type} [Fintype X] [DecidableEq X] {l : List (Ports X)} {s t : X}
    (good : Good l s t) (hc : Fintype.card X + l.length*9 ≤ N) (r : Row N) (hr : Idem r)
    (f : X → V N) (hf : ∀ b ∈ l, Fits r f b) (a b : V N) (hab : Link r a b)
    (hb : Box r (f s) a (f t) b) : Der (fun _ => False) (cost l.length + 241) r := by
  apply via hc (solve_net l.length l s t rfl hc good)
  intro P hp
  obtain ⟨z,⟨u,v,w,g,hg⟩,hg'⟩ := hb
  let q := ![z,u,v]
  have ht : Tri r q := gad_tri hg
  apply der_weaken (k := 3^(4+1)-2) (by decide)
  apply paint hr q ht [f s,f t,a,b]
  intro y hy hsy hw hn
  have ht' : Tri y q := fun _ _ h => link_strong hsy (ht _ _ h)
  obtain ⟨i,hi⟩ := hw (f s) (by simp)
  obtain ⟨j,hj⟩ := hw (f t) (by simp)
  obtain ⟨k,hk⟩ := hw a (by simp)
  obtain ⟨p,hl⟩ := hw b (by simp)
  have h0 : Tint y q z 0 := rfl
  have h1 := cell_sum ht' hn ⟨u,v,w,g,gad_strong hsy hg⟩ hi hk h0
  have h2 := cell_sum ht' hn (cell_strong hsy hg') hj hl h0
  apply hp
  refine ⟨f,?_,fun c h => fits_strong hsy (hf c h)⟩
  apply link_congr hi.symm hj.symm (ht' i j ?_)
  rintro rfl
  have e : k = p := add_left_cancel (add_right_cancel (h1.trans h2.symm))
  exact hn (link_loop (link_strong hsy hab) (hk.trans (e ▸ hl.symm)))


def wired {X : Type} {m : ℕ} (oa ob ia ib : Fin m → X) (chg : Fin m) (s : X)
    (v : Fin m) : Ports X := (oa v,ob v,if v = chg then s else ia v,ib v)

theorem wired_good {m : ℕ} {oa ob ia ib : Fin m → Fin (2*m+1)} (chg : Fin m) (s : Fin (2*m+1))
    (h₁ : ∀ e, e = s ∨ ∃ i, e = oa i ∨ e = ob i)
    (h₂ : ∀ e, e = s ∨ ∃ i, e = ia i ∨ e = ib i) :
    Good (List.ofFn (wired oa ob ia ib chg s)) s (ia chg) := by
  apply full_good _ _ _ (by simp)
  · intro e
    rcases h₁ e with rfl | ⟨i,he⟩
    · exact List.mem_cons_self
    · apply List.mem_cons_of_mem
      exact List.mem_flatMap.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,by simpa [wired,outs] using he⟩
  · intro e
    rcases h₂ e with rfl | ⟨i,he | he⟩
    · apply List.mem_cons_of_mem
      exact List.mem_flatMap.mpr ⟨_,List.mem_ofFn.mpr ⟨chg,rfl⟩,by simp [wired,ins]⟩
    · by_cases h : i = chg
      · exact List.mem_cons.mpr (Or.inl (h ▸ he))
      · apply List.mem_cons_of_mem
        exact List.mem_flatMap.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,by simp [wired,ins,h,he]⟩
    · apply List.mem_cons_of_mem
      exact List.mem_flatMap.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,by simp [wired,ins,he]⟩

def RawG (x y z f a b : ℕ) :=
    (a = y ∧ b = f) ∨ (a = z ∧ b = f) ∨ (a = x ∧ b = f + 1) ∨ (a = z ∧ b = f + 1) ∨
    (a = x ∧ b = f + 2) ∨ (a = y ∧ b = f + 2) ∨ (a = x ∧ b = f + 3) ∨ (a = y ∧ b = f + 3) ∨
    (a = f ∧ b = f + 1) ∨ (a = f ∧ b = f + 3) ∨ (a = f + 1 ∧ b = f + 2)

theorem read_cell {r : Row N} (g : ℕ → V N) {x y z f : ℕ}
    (h : ∀ a b, RawG x y z f a b → Link r (g a) (g b)) : Cell r (g x) (g y) (g z) := by
  refine ⟨g f,g (f+1),g (f+2),g (f+3),?_⟩
  exact ⟨h _ _ (by simp [RawG]),h _ _ (by simp [RawG]),h _ _ (by simp [RawG]),h _ _ (by simp [RawG]),h _ _ (by simp [RawG]),h _ _ (by simp [RawG]),h _ _ (by simp [RawG]),h _ _ (by simp [RawG]),h _ _ (by simp [RawG]),h _ _ (by simp [RawG]),h _ _ (by simp [RawG])⟩

theorem raw_bounds {x y z f a b n : ℕ} (hx : x<n) (hy : y<n) (hz : z<n) (hf : f+3<n)
    (h : RawG x y z f a b) : a<n ∧ b<n := by
  unfold RawG at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h <;> omega

def vertex (n : ℕ) (hn : 0 < n) (i : ℕ) : Fin n :=
  ⟨if i < n then i else 0,by split <;> assumption⟩

theorem vertex_val {n hn i} (hi : i<n) : (vertex n hn i).val = i := by simp [vertex,hi]

theorem main : ∀ (nb : ℕ) (oa ob ia ib : ℕ → ℕ) (chg cc : ℕ), 1 ≤ nb → chg < nb → (cc = 1 ∨ cc = 2) →
  (∀ v : ℕ, v < nb → oa v < ob v ∧ ob v < 2 * nb ∧ ia v < ib v ∧ ib v < 2 * nb) →
  (∀ e : ℕ, e < 2 * nb → (∃ v : ℕ, v < nb ∧ (oa v = e ∨ ob v = e)) ∧ (∃ v : ℕ, v < nb ∧ (ia v = e ∨ ib v = e))) →
  (∀ u v : ℕ, u < nb → v < nb →
    Relation.ReflTransGen (fun a b : ℕ => a < nb ∧ b < nb ∧
      (oa a = ia b ∨ oa a = ib b ∨ ob a = ia b ∨ ob a = ib b ∨ oa b = ia a ∨ oa b = ib a ∨ ob b = ia a ∨ ob b = ib a)) u v) →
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
    0 < len ∧ len ≤ 74 + 2185 + (nb - 1) * (6559 + 19681 * (nb - 1)) ∧ (∀ (i : ℕ) (u : Fin n), p i (p i u) = p i u) ∧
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
  intro nb oa ob ia ib chg cc hnb hchg _ hbnd hcov _ S t0 t1 Gd B n
  have hn : 0 < n := by dsimp [n]; omega
  let g := vertex n hn
  let r : Row n := (fun u v => decide (B u.val v.val ∨ B v.val u.val),id)
  have rid : Idem r := fun _ => rfl
  have rawlink {a b : ℕ} (ha : a<n) (hb : b<n) (he : B a b) : Link r (g a) (g b) := by
    have he' : B (g a).val (g b).val := by simpa only [g,vertex_val ha,vertex_val hb] using he
    exact ⟨⟨g a,g b,rfl,rfl,by simp [r,he']⟩,⟨g b,g a,rfl,rfl,by simp [r,he']⟩⟩
  have readG {x y z f : ℕ} (hx : x<n) (hy : y<n) (hz : z<n) (hf : f+3<n)
      (he : ∀ a b, Gd x y z f a b → B a b) : Cell r (g x) (g y) (g z) := by
    apply read_cell (f := f)
    intro a b hh
    obtain ⟨ha,hb⟩ := raw_bounds hx hy hz hf hh
    exact rawlink ha hb (he _ _ hh)
  let X := Fin (2*nb+1)
  let s : X := ⟨2*nb,by omega⟩
  let ch : Fin nb := ⟨chg,hchg⟩
  let A (v : Fin nb) : X := ⟨oa v,by have := hbnd v v.isLt; omega⟩
  let C (v : Fin nb) : X := ⟨ob v,by have := hbnd v v.isLt; omega⟩
  let I (v : Fin nb) : X := ⟨ia v,by have := hbnd v v.isLt; omega⟩
  let J (v : Fin nb) : X := ⟨ib v,by have := hbnd v v.isLt; omega⟩
  let l := List.ofFn (wired A C I J ch s)
  have hc : Fintype.card X + l.length*9 ≤ n := by simp [X,l,n]; omega
  have good : Good l s (I ch) := by
    apply wired_good
    · intro e
      by_cases h : e.val = 2*nb
      · exact Or.inl (Fin.ext h)
      · have hel := e.isLt
        obtain ⟨v,hv,hv' | hv'⟩ := (hcov e.val (by omega)).1
        · exact Or.inr ⟨⟨v,hv⟩,Or.inl (Fin.ext hv'.symm)⟩
        · exact Or.inr ⟨⟨v,hv⟩,Or.inr (Fin.ext hv'.symm)⟩
    · intro e
      by_cases h : e.val = 2*nb
      · exact Or.inl (Fin.ext h)
      · have hel := e.isLt
        obtain ⟨v,hv,hv' | hv'⟩ := (hcov e.val (by omega)).2
        · exact Or.inr ⟨⟨v,hv⟩,Or.inl (Fin.ext hv'.symm)⟩
        · exact Or.inr ⟨⟨v,hv⟩,Or.inr (Fin.ext hv'.symm)⟩
  let f := fun i : X => g (if i.val = 2*nb then S else i.val)
  have fs : f s = g S := by simp [f,s]
  have fA (v : Fin nb) : f (A v) = g (oa v) := by
    have := hbnd v v.isLt
    simp [f,A,show oa v ≠ 2*nb by omega]
  have fC (v : Fin nb) : f (C v) = g (ob v) := by
    simp [f,C,ne_of_lt (hbnd v v.isLt).2.1]
  have fI (v : Fin nb) : f (I v) = g (ia v) := by
    have := hbnd v v.isLt
    simp [f,I,show ia v ≠ 2*nb by omega]
  have fJ (v : Fin nb) : f (J v) = g (ib v) := by
    simp [f,J,ne_of_lt (hbnd v v.isLt).2.2.2]
  have hf (b : Ports X) (hm : b ∈ l) : Fits r f b := by
    obtain ⟨v,rfl⟩ := List.mem_ofFn.mp hm
    have hv := v.isLt
    have hports := hbnd v hv
    simp only [Fits,wired,fA,fC,fJ]
    refine ⟨g (2*nb+9*v.val),?_,?_⟩
    · apply readG (f := 2*nb+9*v.val+1) <;> first | exact fun _ _ h => Or.inr (Or.inl ⟨v,hv,Or.inl h⟩) | dsimp [n]; omega
    · by_cases he : v = ch
      · rw [show (if v = ch then s else I v) = s by simp [he],fs]
        apply readG (f := 2*nb+9*v.val+5) (by dsimp [S,n]; omega) (by dsimp [S,n]; omega) (by dsimp [S,n]; omega) (by dsimp [S,n]; omega)
        exact fun _ _ h => Or.inr (Or.inl ⟨v,hv,Or.inr (Or.inr ⟨congrArg Fin.val he,h⟩)⟩)
      · simp only [he,ite_false,fI]
        apply readG (f := 2*nb+9*v.val+5) (by dsimp [n]; omega) (by dsimp [n]; omega) (by dsimp [n]; omega) (by dsimp [n]; omega)
        exact fun _ _ h => Or.inr (Or.inl ⟨v,hv,Or.inr (Or.inl ⟨fun h => he (Fin.ext h),h⟩)⟩)
  let a := if cc = 1 then t0 else t1
  let b := if cc = 1 then t1 else t0
  have h0 : t0 < n := by dsimp [t0,S,n]; omega
  have h1 : t1 < n := by dsimp [t1,S,n]; omega
  have hab : Link r (g a) (g b) := by
    have hh := rawlink h0 h1 (Or.inl ⟨rfl,rfl⟩ : B t0 t1)
    by_cases he : cc = 1
    · simpa [a,b,he] using hh
    · simpa [a,b,he] using link_sym hh
  have hat : a < n := by dsimp [a]; split <;> assumption
  have hbt : b < n := by dsimp [b]; split <;> assumption
  have hbox : Box r (f s) (g a) (f (I ch)) (g b) := by
    rw [fs,fI]
    refine ⟨g (S+1),?_,?_⟩
    · apply readG (f := S+2) (by dsimp [S,n]; omega) hat (by dsimp [S,n]; omega) (by dsimp [S,n]; omega)
      exact fun _ _ h => Or.inr (Or.inr (Or.inl h))
    · apply readG (f := S+6) (by have := hbnd chg hchg; dsimp [ch,n]; omega) hbt (by dsimp [S,n]; omega) (by dsimp [S,n]; omega)
      exact fun _ _ h => Or.inr (Or.inr (Or.inr h))
  have hd := discharge good hc r rid f hf (g a) (g b) hab hbox
  obtain ⟨len,T,hpos,hlen,hid,hend,hstep⟩ := export_rows hd
  refine ⟨len,fun i => (T i).1,fun i => (T i).2,hpos,?_,hid,?_,?_,?_⟩
  · apply hlen.trans
    have hcst := cost_bound (nb-1)
    simpa only [l,List.length_ofFn,show nb-1+1 = nb by omega] using hcst
  · intro u v
    change (T (len-1)).1 u v = true ↔ _
    simp [hend,r]
  · change (T (len-1)).2 = _
    rw [hend]
    rfl
  · intro i hi
    rcases hstep i hi with hh | ⟨u,v,⟨j,hj,ej⟩,k,hk,ek⟩ | ⟨z,⟨j,hj,ej⟩,hh⟩
    · exact Or.inl hh
    · have hjp := congrArg Prod.snd ej
      have hjd := congrArg Prod.fst ej
      have hkp := congrArg Prod.snd ek
      have hkd := congrArg Prod.fst ek
      exact Or.inr (Or.inl ⟨j,k,hj,hk,u,v,hjp,hjd,hkd,hkp⟩)
    · obtain ⟨ψ,hp,hm⟩ := hh
      subst z
      exact Or.inr (Or.inr ⟨j,hj,ψ,hp,hm⟩)

end PEqualNP.Outside.L_lib_25801

theorem PEqualNP.Outside.L_lib_25801 : ∀ (nb : ℕ) (oa ob ia ib : ℕ → ℕ) (chg cc : ℕ), 1 ≤ nb → chg < nb → (cc = 1 ∨ cc = 2) →
  (∀ v : ℕ, v < nb → oa v < ob v ∧ ob v < 2 * nb ∧ ia v < ib v ∧ ib v < 2 * nb) →
  (∀ e : ℕ, e < 2 * nb → (∃ v : ℕ, v < nb ∧ (oa v = e ∨ ob v = e)) ∧ (∃ v : ℕ, v < nb ∧ (ia v = e ∨ ib v = e))) →
  (∀ u v : ℕ, u < nb → v < nb →
    Relation.ReflTransGen (fun a b : ℕ => a < nb ∧ b < nb ∧
      (oa a = ia b ∨ oa a = ib b ∨ ob a = ia b ∨ ob a = ib b ∨ oa b = ia a ∨ oa b = ib a ∨ ob b = ia a ∨ ob b = ib a)) u v) →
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
    0 < len ∧ len ≤ 74 + 2185 + (nb - 1) * (6559 + 19681 * (nb - 1)) ∧ (∀ (i : ℕ) (u : Fin n), p i (p i u) = p i u) ∧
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
  exact PEqualNP.Outside.L_lib_25801.main
