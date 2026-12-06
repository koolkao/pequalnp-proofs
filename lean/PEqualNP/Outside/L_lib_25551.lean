import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25551

def Line (n : ℕ) := (Fin n → Fin n → Bool) ×
  {p : Fin n → Fin n // ∀ u, p (p u) = p u}

variable {n : ℕ}

def tab (z : Line n) := z.1
def part (z : Line n) := z.2.val

def edge (z : Line n) (a b : Fin n) : Line n :=
  (fun u v => if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then true else tab z u v, z.2)

def merge (z : Line n) (a b : Fin n) : Line n :=
  (tab z, ⟨fun u => if part z u = part z b then part z a else part z u, by
    have hi : ∀ u, part z (part z u) = part z u := z.2.property
    intro u
    by_cases h : part z u = part z b <;> simp [h, hi]⟩)

def Base (z : Line n) : Prop :=
  ∃ f : Fin 4 → Fin n, ∀ x y, x ≠ y →
    ∃ u v, part z u = f x ∧ part z v = f y ∧ tab z u v = true

def QuotEdge (s : Line n) (x y : Fin n) := ∃ u v, part s u = x ∧ part s v = y ∧ tab s u v = true

def MapTo (s t : Line n) := ∃ g : Fin n → Fin n,
  (∀ u v, part s u = part s v → part t (g u) = part t (g v)) ∧
  ∀ u v, tab s u v = true → QuotEdge t (part t (g u)) (part t (g v))

theorem MapTo.refl (s : Line n) : MapTo s s :=
  ⟨id, fun _ _ h => h, fun u v h => ⟨u,v,rfl,rfl,h⟩⟩

theorem MapTo.trans {s t z : Line n} (h : MapTo s t) (k : MapTo t z) : MapTo s z := by
  obtain ⟨g,ge,gd⟩ := h
  obtain ⟨f,fe,fd⟩ := k
  refine ⟨f ∘ g, fun u v hh => fe _ _ (ge u v hh),?_⟩
  intro u v hh
  obtain ⟨a,b,ha,hb,hd⟩ := gd u v hh
  simpa only [Function.comp_apply, ← fe _ _ ha, ← fe _ _ hb] using fd a b hd

abbrev Hist (n : ℕ) := List (Line n)

def Ready (d : Hist n) (s : Line n) := ∃ t ∈ d, MapTo t s

def Reason (d : Hist n) (s : Line n) := Base s ∨ Ready d s ∨
  ∃ a b, edge s a b ∈ d ∧ merge s a b ∈ d

def Valid (d : Hist n) : Hist n → Prop
  | [] => True
  | s :: a => Reason (a ++ d) s ∧ Valid d a

def Build (d : Hist n) (k : ℕ) (Q : Hist n → Prop) :=
  ∃ a, Valid d a ∧ a.length ≤ k ∧ Q (a ++ d)

theorem Ready.later {d : Hist n} {s} (h : Ready d s) (a : Hist n) : Ready (a++d) s := by
  obtain ⟨t,ht,hh⟩ := h
  exact ⟨t,List.mem_append_right _ ht,hh⟩

theorem Ready.map {d : Hist n} {s t} (h : Ready d s) (m : MapTo s t) : Ready d t := by
  obtain ⟨u,hu,hh⟩ := h
  exact ⟨u,hu,hh.trans m⟩

theorem valid_join {d a b : Hist n} (ha : Valid d a) (hb : Valid (a++d) b) : Valid d (b++a) := by
  induction b with
  | nil => exact ha
  | cons s b ih => exact ⟨by simpa using hb.1, ih hb.2⟩

theorem bindB {d : Hist n} {k l t} {P Q : Hist n → Prop} (first : Build d k P)
    (next : ∀ a, P (a++d) → Build (a++d) l Q) (bound : k+l ≤ t) : Build d t Q := by
  obtain ⟨a,ha,ka,hp⟩ := first
  obtain ⟨b,hb,kb,hq⟩ := next a hp
  exact ⟨b++a,valid_join ha hb,by simp; omega,by simpa using hq⟩

abbrev Prove (d : Hist n) (k : ℕ) (s : Line n) := Build d k (fun a => s ∈ a)

theorem storeLine {d : Hist n} {s} (h : Reason d s) : Prove d 1 s :=
  ⟨[s],⟨h,trivial⟩,by simp,by simp⟩

theorem cut {d : Hist n} {s} {a b : Fin n} {k l t}
    (one : Prove d k (edge s a b))
    (two : ∀ ds : Hist n, Prove (ds++d) l (merge s a b)) (budget : k+l+1 ≤ t) :
    Prove d t s := by
  apply bindB one _ (show k+(l+1) ≤ t by omega)
  intro ds hs
  apply bindB (two ds) _ le_rfl
  intro es hm
  exact storeLine (Or.inr (Or.inr ⟨a,b,List.mem_append_right _ hs,hm⟩))

theorem base_four {s : Line n} (f : Fin 4 → Fin n)
    (h : ∀ i j, i ≠ j → QuotEdge s (part s (f i)) (part s (f j))) : Base s :=
  ⟨_,h⟩

theorem quotient_strong {s t : Line n} {g : Fin n → Fin n}
    (he : ∀ u v, part s u = part s v → part t (g u) = part t (g v))
    (hd : ∀ u v, tab s u v = true → tab t (g u) (g v) = true) : MapTo s t :=
  ⟨g,he,fun u v hh => ⟨g u,g v,rfl,rfl,hd u v hh⟩⟩

theorem merge_eq (s : Line n) (a b u v) (h : part s u = part s v) :
    part (merge s a b) u = part (merge s a b) v := by
  change (if part s u = part s b then part s a else part s u) =
    (if part s v = part s b then part s a else part s v)
  rw [h]

theorem merge_pair (s : Line n) (a b) : part (merge s a b) a = part (merge s a b) b := by
  change (if part s a = part s b then part s a else part s a) =
    (if part s b = part s b then part s a else part s b)
  simp

theorem merge_label (s : Line n) (a b u) :
    part (merge s a b) u = if part s u = part s b then part s a else part s u := rfl

abbrev Small := Fin 16
abbrev Graph := Small → Small → Bool
abbrev Cert := BinaryTree ((Fin 4 → Small) ⊕ (Small × Small))

def gApart (G : Graph) (a b : Small) : Graph := fun i j =>
  G i j || decide ((i = a ∧ j = b) ∨ (i = b ∧ j = a))

def gSame (G : Graph) (a b : Small) : Graph := fun i j =>
  G i j || (i == a && G b j) || (j == a && G i b) || (i == a && j == a && G b b)

def verify : Cert → Graph → Bool
  | .nil, _ => false
  | .node (.inl f) _ _, G => decide (∀ i j, i ≠ j → G (f i) (f j) = true)
  | .node (.inr (a,b)) l r, G => verify l (gApart G a b) && verify r (gSame G a b)

def cost : Cert → ℕ
  | .nil => 0
  | .node (.inl _) _ _ => 1
  | .node (.inr _) l r => cost l + cost r + 1

def Carries (s : Line n) (G : Graph) (r : Small → Fin n) :=
  ∀ i j, G i j = true → QuotEdge s (part s (r i)) (part s (r j))

theorem keep_apart {s : Line n} {x y} (a b : Fin n)
    (h : QuotEdge s (part s x) (part s y)) :
    QuotEdge (edge s a b) (part (edge s a b) x) (part (edge s a b) y) := by
  obtain ⟨u,v,hu,hv,hd⟩ := h
  exact ⟨u,v,hu,hv,by simp [edge,tab] at hd ⊢; simp [hd]⟩

theorem keep_same {s : Line n} {x y} (a b : Fin n)
    (h : QuotEdge s (part s x) (part s y)) :
    QuotEdge (merge s a b) (part (merge s a b) x) (part (merge s a b) y) := by
  obtain ⟨u,v,hu,hv,hd⟩ := h
  exact ⟨u,v,merge_eq _ _ _ _ _ hu,merge_eq _ _ _ _ _ hv,hd⟩

theorem fromCert (t : Cert) (G : Graph) (s : Line n) (r : Small → Fin n)
    (good : verify t G = true) (h : Carries s G r) (d : Hist n) : Prove d (cost t) s := by
  induction t generalizing G s d with
  | nil => contradiction
  | node v l t il it =>
    rcases v with f | ⟨a,b⟩
    · exact storeLine (Or.inl (base_four (r ∘ f) fun i j hn => h _ _ (of_decide_eq_true good i j hn)))
    · obtain ⟨hl,ht⟩ := Bool.and_eq_true_iff.mp good
      apply cut (a := r a) (b := r b) (k := cost l) (l := cost t) _ _ le_rfl
      · apply il (gApart G a b) _ hl _ d
        intro i j hh
        simp only [gApart,Bool.or_eq_true,decide_eq_true_eq] at hh
        rcases hh with he | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact keep_apart _ _ (h _ _ he)
        · exact ⟨_,_,rfl,rfl,by simp [edge,tab]⟩
        · exact ⟨_,_,rfl,rfl,by simp [edge,tab]⟩
      · intro ds
        apply it (gSame G a b) _ ht _ (ds++d)
        intro i j hh
        have eqn := merge_pair s (r a) (r b)
        simp only [gSame,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at hh
        rcases hh with ((hh | ⟨rfl,hh⟩) | ⟨rfl,hh⟩) | ⟨⟨rfl,rfl⟩,hh⟩
        · exact keep_same _ _ (h _ _ hh)
        · rw [eqn]
          exact keep_same _ _ (h _ _ hh)
        · rw [eqn]
          exact keep_same _ _ (h _ _ hh)
        · rw [eqn]
          exact keep_same _ _ (h _ _ hh)

abbrev inner (c x y : ℕ) : Prop :=
  (x / 4 % 2 = y / 4 % 2 ∧ x % 2 = y % 2 ∧ x / 2 % 2 ≠ y / 2 % 2) ∨
  (x / 4 % 2 ≠ y / 4 % 2 ∧ (x / 2 % 2 + x % 2 + y / 2 % 2 + y % 2 + c) % 2 = 1)



def attach (x y : ℕ) : Bool := decide
  ((x/2 = 2*(y/4 % 2) ∧ x % 2 = y/2 % 2) ∨ (x/2 = 2*(y/4 % 2)+1 ∧ x % 2 = y % 2))

def localG (c : ℕ) (i j : Small) : Bool :=
  if i.val < 8 then
    if j.val < 8 then decide (i.val/2 = j.val/2 ∧ i ≠ j) else attach i.val (j.val-8)
  else if j.val < 8 then attach j.val (i.val-8) else decide (inner c (i.val-8) (j.val-8))

def mismatch (c i j b : ℕ) (x y : Small) : Bool := localG c x y ||
  decide ((x.val/2 = i ∧ x.val < 8 ∧ y.val = 2*j+b) ∨
    (y.val/2 = i ∧ y.val < 8 ∧ x.val = 2*j+b))

def leafC (a b c d : Small) : Cert := .node (.inl ![a,b,c,d]) .nil .nil
def forkC (a b : Small) (l r : Cert) : Cert := .node (.inr (a,b)) l r

def codeC : ℕ → Cert
  | 2 => (forkC 1 8 (leafC 0 1 2 8) (forkC 13 14 (leafC 1 11 13 14) (forkC 7 12 (leafC 6 7 12 13) (forkC 9 13 (leafC 7 9 13 15) (forkC 9 10 (leafC 7 9 10 15) (leafC 0 1 2 9))))))
  | 3 => (forkC 1 9 (leafC 0 1 3 9) (forkC 12 15 (leafC 1 10 12 15) (forkC 7 14 (leafC 6 7 12 14) (forkC 8 12 (leafC 7 8 12 13) (forkC 8 11 (leafC 7 8 11 13) (leafC 0 1 3 8))))))
  | 4 => (forkC 13 14 (forkC 8 11 (leafC 8 11 13 14) (forkC 4 8 (leafC 0 1 4 8) (forkC 9 10 (leafC 4 9 10 12) (leafC 0 1 4 9)))) (forkC 4 15 (leafC 4 5 13 15) (forkC 10 13 (leafC 4 10 12 13) (forkC 9 10 (leafC 4 9 10 12) (leafC 0 1 4 9)))))
  | 5 => (forkC 13 14 (forkC 8 11 (leafC 8 11 13 14) (forkC 5 8 (leafC 0 1 5 8) (forkC 9 10 (leafC 5 9 10 15) (leafC 0 1 5 9)))) (forkC 5 12 (leafC 4 5 12 13) (forkC 10 13 (leafC 5 10 13 15) (forkC 9 10 (leafC 5 9 10 15) (leafC 0 1 5 9)))))
  | 6 => (forkC 13 14 (forkC 8 11 (leafC 8 11 13 14) (forkC 6 8 (leafC 0 1 6 8) (forkC 6 15 (leafC 6 7 13 15) (forkC 12 13 (leafC 6 12 13 14) (forkC 5 12 (leafC 5 6 12 14) (forkC 3 5 (leafC 3 5 6 9) (leafC 2 3 6 10))))))) (forkC 6 15 (leafC 6 7 13 15) (forkC 10 13 (leafC 6 10 12 13) (forkC 9 10 (leafC 6 9 10 12) (leafC 0 1 6 9)))))
  | 7 => (forkC 13 14 (forkC 8 11 (leafC 8 11 13 14) (forkC 7 8 (leafC 0 1 7 8) (forkC 7 12 (leafC 6 7 12 14) (forkC 14 15 (leafC 7 13 14 15) (forkC 4 14 (leafC 4 7 13 14) (forkC 3 4 (leafC 3 4 7 9) (leafC 2 3 7 10))))))) (forkC 7 12 (leafC 6 7 12 13) (forkC 10 13 (leafC 7 10 13 15) (forkC 9 10 (leafC 7 9 10 15) (leafC 0 1 7 9)))))
  | 8 => (forkC 0 11 (leafC 0 3 9 11) (forkC 0 10 (leafC 0 2 8 10) (forkC 0 7 (leafC 0 7 13 15) (leafC 0 6 12 14))))
  | 9 => (forkC 1 9 (leafC 1 3 9 11) (forkC 1 8 (leafC 1 2 8 10) (forkC 1 7 (leafC 1 7 13 15) (leafC 1 6 12 14))))
  | 12 => (forkC 13 14 (forkC 8 11 (leafC 8 11 13 14) (forkC 4 8 (leafC 2 3 4 8) (forkC 9 10 (leafC 4 9 10 12) (leafC 0 1 4 9)))) (forkC 4 15 (leafC 4 5 13 15) (forkC 10 13 (leafC 4 10 12 13) (forkC 9 10 (leafC 4 9 10 12) (leafC 2 3 4 9)))))
  | 13 => (forkC 13 14 (forkC 8 11 (leafC 8 11 13 14) (forkC 5 8 (leafC 2 3 5 8) (forkC 9 10 (leafC 5 9 10 15) (leafC 0 1 5 9)))) (forkC 5 12 (leafC 4 5 12 13) (forkC 10 13 (leafC 5 10 13 15) (forkC 9 10 (leafC 5 9 10 15) (leafC 2 3 5 9)))))
  | 14 => (forkC 13 14 (forkC 8 11 (leafC 8 11 13 14) (forkC 6 8 (leafC 2 3 6 8) (forkC 6 15 (leafC 6 7 13 15) (forkC 12 13 (leafC 6 12 13 14) (forkC 5 12 (leafC 5 6 12 14) (forkC 3 5 (leafC 3 5 6 9) (leafC 2 3 6 10))))))) (forkC 6 15 (leafC 6 7 13 15) (forkC 10 13 (leafC 6 10 12 13) (forkC 9 10 (leafC 6 9 10 12) (leafC 2 3 6 9)))))
  | 15 => (forkC 13 14 (forkC 8 11 (leafC 8 11 13 14) (forkC 7 8 (leafC 2 3 7 8) (forkC 7 12 (leafC 6 7 12 14) (forkC 14 15 (leafC 7 13 14 15) (forkC 4 14 (leafC 4 7 13 14) (forkC 3 4 (leafC 3 4 7 9) (leafC 2 3 7 10))))))) (forkC 7 12 (leafC 6 7 12 13) (forkC 10 13 (leafC 7 10 13 15) (forkC 9 10 (leafC 7 9 10 15) (leafC 2 3 7 9)))))
  | 16 => (forkC 13 14 (forkC 8 11 (leafC 8 11 13 14) (forkC 0 10 (leafC 0 1 8 10) (forkC 8 15 (leafC 0 8 9 15) (forkC 8 12 (leafC 0 8 9 12) (leafC 0 4 5 8))))) (forkC 0 13 (leafC 0 4 5 13) (forkC 12 15 (leafC 0 9 12 15) (leafC 0 4 5 12))))
  | 17 => (forkC 13 14 (forkC 8 11 (leafC 8 11 13 14) (forkC 1 9 (leafC 0 1 8 9) (forkC 8 15 (leafC 1 8 10 15) (forkC 8 12 (leafC 1 8 10 12) (leafC 1 4 5 8))))) (forkC 1 13 (leafC 1 4 5 13) (forkC 12 15 (leafC 1 10 12 15) (leafC 1 4 5 12))))
  | 18 => (forkC 13 14 (forkC 8 11 (leafC 8 11 13 14) (forkC 2 9 (leafC 2 3 8 9) (forkC 8 15 (leafC 2 8 10 15) (forkC 8 12 (leafC 2 8 10 12) (leafC 2 4 5 8))))) (forkC 2 13 (leafC 2 4 5 13) (forkC 2 9 (leafC 2 3 9 11) (forkC 0 10 (leafC 0 2 8 10) (forkC 12 15 (leafC 0 2 12 15) (leafC 2 4 5 12))))))
  | 19 => (forkC 13 14 (forkC 8 11 (leafC 8 11 13 14) (forkC 3 10 (leafC 2 3 8 10) (forkC 8 15 (leafC 3 8 9 15) (forkC 8 12 (leafC 3 8 9 12) (leafC 3 4 5 8))))) (forkC 3 13 (leafC 3 4 5 13) (forkC 3 10 (leafC 2 3 8 10) (forkC 1 9 (leafC 1 3 9 11) (forkC 12 15 (leafC 1 3 12 15) (leafC 3 4 5 12))))))
  | 22 => (forkC 5 12 (leafC 4 5 6 12) (forkC 9 10 (leafC 5 9 10 15) (forkC 3 8 (leafC 2 3 8 9) (forkC 9 13 (leafC 3 9 11 13) (forkC 9 14 (leafC 3 9 11 14) (leafC 4 5 6 9))))))
  | 23 => (forkC 5 13 (leafC 4 5 7 13) (forkC 8 11 (leafC 5 8 11 14) (forkC 3 10 (leafC 2 3 8 10) (forkC 8 12 (leafC 3 8 9 12) (forkC 8 15 (leafC 3 8 9 15) (leafC 4 5 7 8))))))
  | 24 => (forkC 13 14 (forkC 8 11 (leafC 8 11 13 14) (forkC 0 10 (leafC 0 1 8 10) (forkC 0 14 (leafC 0 6 12 14) (leafC 0 7 13 15)))) (forkC 0 13 (leafC 0 6 7 13) (forkC 12 15 (leafC 0 9 12 15) (leafC 0 4 5 12))))
  | 25 => (forkC 13 14 (forkC 8 11 (leafC 8 11 13 14) (forkC 1 9 (leafC 0 1 8 9) (forkC 1 14 (leafC 1 6 12 14) (leafC 1 7 13 15)))) (forkC 1 13 (leafC 1 6 7 13) (forkC 12 15 (leafC 1 10 12 15) (leafC 1 4 5 12))))
  | 26 => (forkC 13 14 (forkC 8 11 (leafC 8 11 13 14) (forkC 2 9 (leafC 2 3 8 9) (forkC 2 14 (leafC 2 6 12 14) (leafC 2 7 13 15)))) (forkC 2 13 (leafC 2 6 7 13) (forkC 2 9 (leafC 2 3 9 11) (forkC 0 10 (leafC 0 2 8 10) (forkC 12 15 (leafC 0 2 12 15) (leafC 2 4 5 12))))))
  | 27 => (forkC 13 14 (forkC 8 11 (leafC 8 11 13 14) (forkC 3 10 (leafC 2 3 8 10) (forkC 3 14 (leafC 3 6 12 14) (leafC 3 7 13 15)))) (forkC 3 13 (leafC 3 6 7 13) (forkC 3 10 (leafC 2 3 8 10) (forkC 1 9 (leafC 1 3 9 11) (forkC 12 15 (leafC 1 3 12 15) (leafC 3 4 5 12))))))
  | 28 => (forkC 4 15 (leafC 4 7 13 15) (forkC 4 14 (leafC 4 6 12 14) (forkC 3 4 (leafC 3 4 9 11) (leafC 2 3 8 10))))
  | 29 => (forkC 5 13 (leafC 5 7 13 15) (forkC 5 12 (leafC 5 6 12 14) (forkC 3 5 (leafC 3 5 9 11) (leafC 2 3 8 10))))
  | 34 => (forkC 1 8 (leafC 0 1 2 8) (forkC 12 15 (leafC 1 11 12 15) (forkC 7 14 (leafC 6 7 12 14) (forkC 9 12 (leafC 7 9 12 13) (forkC 9 10 (leafC 7 9 10 13) (leafC 0 1 2 9))))))
  | 35 => (forkC 1 9 (leafC 0 1 3 9) (forkC 13 14 (leafC 1 10 13 14) (forkC 7 12 (leafC 6 7 12 13) (forkC 8 13 (leafC 7 8 13 15) (forkC 8 11 (leafC 7 8 11 15) (leafC 0 1 3 8))))))
  | 36 => (forkC 13 14 (forkC 9 10 (leafC 9 10 13 14) (forkC 4 9 (leafC 0 1 4 9) (forkC 8 11 (leafC 4 8 11 12) (leafC 0 1 4 8)))) (forkC 4 15 (leafC 4 5 13 15) (forkC 11 13 (leafC 4 11 12 13) (forkC 8 11 (leafC 4 8 11 12) (leafC 0 1 4 8)))))
  | 37 => (forkC 13 14 (forkC 9 10 (leafC 9 10 13 14) (forkC 5 9 (leafC 0 1 5 9) (forkC 8 11 (leafC 5 8 11 15) (leafC 0 1 5 8)))) (forkC 5 12 (leafC 4 5 12 13) (forkC 11 13 (leafC 5 11 13 15) (forkC 8 11 (leafC 5 8 11 15) (leafC 0 1 5 8)))))
  | 38 => (forkC 13 14 (forkC 9 10 (leafC 9 10 13 14) (forkC 6 9 (leafC 0 1 6 9) (forkC 6 15 (leafC 6 7 13 15) (forkC 12 13 (leafC 6 12 13 14) (forkC 5 12 (leafC 5 6 12 14) (forkC 3 5 (leafC 3 5 6 11) (leafC 2 3 6 8))))))) (forkC 6 15 (leafC 6 7 13 15) (forkC 11 13 (leafC 6 11 12 13) (forkC 8 11 (leafC 6 8 11 12) (leafC 0 1 6 8)))))
  | 39 => (forkC 13 14 (forkC 9 10 (leafC 9 10 13 14) (forkC 7 9 (leafC 0 1 7 9) (forkC 7 12 (leafC 6 7 12 14) (forkC 14 15 (leafC 7 13 14 15) (forkC 4 14 (leafC 4 7 13 14) (forkC 3 4 (leafC 3 4 7 11) (leafC 2 3 7 8))))))) (forkC 7 12 (leafC 6 7 12 13) (forkC 11 13 (leafC 7 11 13 15) (forkC 8 11 (leafC 7 8 11 15) (leafC 0 1 7 8)))))
  | 40 => (forkC 0 11 (leafC 0 3 9 11) (forkC 0 10 (leafC 0 2 8 10) (forkC 0 7 (leafC 0 7 13 15) (leafC 0 6 12 14))))
  | 41 => (forkC 1 9 (leafC 1 3 9 11) (forkC 1 8 (leafC 1 2 8 10) (forkC 1 7 (leafC 1 7 13 15) (leafC 1 6 12 14))))
  | 44 => (forkC 13 14 (forkC 9 10 (leafC 9 10 13 14) (forkC 4 9 (leafC 2 3 4 9) (forkC 8 11 (leafC 4 8 11 12) (leafC 0 1 4 8)))) (forkC 4 15 (leafC 4 5 13 15) (forkC 11 13 (leafC 4 11 12 13) (forkC 8 11 (leafC 4 8 11 12) (leafC 2 3 4 8)))))
  | 45 => (forkC 13 14 (forkC 9 10 (leafC 9 10 13 14) (forkC 5 9 (leafC 2 3 5 9) (forkC 8 11 (leafC 5 8 11 15) (leafC 0 1 5 8)))) (forkC 5 12 (leafC 4 5 12 13) (forkC 11 13 (leafC 5 11 13 15) (forkC 8 11 (leafC 5 8 11 15) (leafC 2 3 5 8)))))
  | 46 => (forkC 13 14 (forkC 9 10 (leafC 9 10 13 14) (forkC 6 9 (leafC 2 3 6 9) (forkC 6 15 (leafC 6 7 13 15) (forkC 12 13 (leafC 6 12 13 14) (forkC 5 12 (leafC 5 6 12 14) (forkC 3 5 (leafC 3 5 6 11) (leafC 2 3 6 8))))))) (forkC 6 15 (leafC 6 7 13 15) (forkC 11 13 (leafC 6 11 12 13) (forkC 8 11 (leafC 6 8 11 12) (leafC 2 3 6 8)))))
  | 47 => (forkC 13 14 (forkC 9 10 (leafC 9 10 13 14) (forkC 7 9 (leafC 2 3 7 9) (forkC 7 12 (leafC 6 7 12 14) (forkC 14 15 (leafC 7 13 14 15) (forkC 4 14 (leafC 4 7 13 14) (forkC 3 4 (leafC 3 4 7 11) (leafC 2 3 7 8))))))) (forkC 7 12 (leafC 6 7 12 13) (forkC 11 13 (leafC 7 11 13 15) (forkC 8 11 (leafC 7 8 11 15) (leafC 2 3 7 8)))))
  | 48 => (forkC 13 14 (forkC 9 10 (leafC 9 10 13 14) (forkC 0 11 (leafC 0 1 9 11) (forkC 9 15 (leafC 0 8 9 15) (forkC 9 12 (leafC 0 8 9 12) (leafC 0 4 5 9))))) (forkC 0 13 (leafC 0 4 5 13) (forkC 12 15 (leafC 0 8 12 15) (leafC 0 4 5 12))))
  | 49 => (forkC 13 14 (forkC 9 10 (leafC 9 10 13 14) (forkC 1 8 (leafC 0 1 8 9) (forkC 9 15 (leafC 1 9 11 15) (forkC 9 12 (leafC 1 9 11 12) (leafC 1 4 5 9))))) (forkC 1 13 (leafC 1 4 5 13) (forkC 12 15 (leafC 1 11 12 15) (leafC 1 4 5 12))))
  | 50 => (forkC 13 14 (forkC 9 10 (leafC 9 10 13 14) (forkC 2 11 (leafC 2 3 9 11) (forkC 9 15 (leafC 2 8 9 15) (forkC 9 12 (leafC 2 8 9 12) (leafC 2 4 5 9))))) (forkC 2 13 (leafC 2 4 5 13) (forkC 2 11 (leafC 2 3 9 11) (forkC 1 8 (leafC 1 2 8 10) (forkC 12 15 (leafC 1 2 12 15) (leafC 2 4 5 12))))))
  | 51 => (forkC 13 14 (forkC 9 10 (leafC 9 10 13 14) (forkC 3 8 (leafC 2 3 8 9) (forkC 9 15 (leafC 3 9 11 15) (forkC 9 12 (leafC 3 9 11 12) (leafC 3 4 5 9))))) (forkC 3 13 (leafC 3 4 5 13) (forkC 3 8 (leafC 2 3 8 10) (forkC 0 11 (leafC 0 3 9 11) (forkC 12 15 (leafC 0 3 12 15) (leafC 3 4 5 12))))))
  | 54 => (forkC 5 12 (leafC 4 5 6 12) (forkC 8 11 (leafC 5 8 11 15) (forkC 3 10 (leafC 2 3 8 10) (forkC 8 13 (leafC 3 8 9 13) (forkC 8 14 (leafC 3 8 9 14) (leafC 4 5 6 8))))))
  | 55 => (forkC 5 13 (leafC 4 5 7 13) (forkC 9 10 (leafC 5 9 10 14) (forkC 3 8 (leafC 2 3 8 9) (forkC 9 12 (leafC 3 9 11 12) (forkC 9 15 (leafC 3 9 11 15) (leafC 4 5 7 9))))))
  | 56 => (forkC 13 14 (forkC 9 10 (leafC 9 10 13 14) (forkC 0 11 (leafC 0 1 9 11) (forkC 0 14 (leafC 0 6 12 14) (leafC 0 7 13 15)))) (forkC 0 13 (leafC 0 6 7 13) (forkC 12 15 (leafC 0 8 12 15) (leafC 0 4 5 12))))
  | 57 => (forkC 13 14 (forkC 9 10 (leafC 9 10 13 14) (forkC 1 8 (leafC 0 1 8 9) (forkC 1 14 (leafC 1 6 12 14) (leafC 1 7 13 15)))) (forkC 1 13 (leafC 1 6 7 13) (forkC 12 15 (leafC 1 11 12 15) (leafC 1 4 5 12))))
  | 58 => (forkC 13 14 (forkC 9 10 (leafC 9 10 13 14) (forkC 2 11 (leafC 2 3 9 11) (forkC 2 14 (leafC 2 6 12 14) (leafC 2 7 13 15)))) (forkC 2 13 (leafC 2 6 7 13) (forkC 2 11 (leafC 2 3 9 11) (forkC 1 8 (leafC 1 2 8 10) (forkC 12 15 (leafC 1 2 12 15) (leafC 2 4 5 12))))))
  | 59 => (forkC 13 14 (forkC 9 10 (leafC 9 10 13 14) (forkC 3 8 (leafC 2 3 8 9) (forkC 3 14 (leafC 3 6 12 14) (leafC 3 7 13 15)))) (forkC 3 13 (leafC 3 6 7 13) (forkC 3 8 (leafC 2 3 8 10) (forkC 0 11 (leafC 0 3 9 11) (forkC 12 15 (leafC 0 3 12 15) (leafC 3 4 5 12))))))
  | 60 => (forkC 4 15 (leafC 4 7 13 15) (forkC 4 14 (leafC 4 6 12 14) (forkC 3 4 (leafC 3 4 9 11) (leafC 2 3 8 10))))
  | 61 => (forkC 5 13 (leafC 5 7 13 15) (forkC 5 12 (leafC 5 6 12 14) (forkC 3 5 (leafC 3 5 9 11) (leafC 2 3 8 10))))
  | _ => .nil

def slotGraph (w : ℕ) := mismatch (w/32) (w/8 % 4) (w/2 % 4) (w % 2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem checked : ∀ w : Fin 64, w.val/8 % 4 ≠ w.val/2 % 4 →
    verify (codeC w.val) (slotGraph w.val) = true ∧ cost (codeC w.val) ≤ 21 := by decide

def plain (G : Fin n → Fin n → Bool) : Line n := (G,⟨id,fun _ => rfl⟩)

def pad (G : Graph) : Line n := plain (fun u v =>
  if hu : u.val < 16 then if hv : v.val < 16 then G ⟨u.val,hu⟩ ⟨v.val,hv⟩ else false else false)

theorem pad_carries (hn : 16 ≤ n) (G : Graph) : Carries (pad G) G (Fin.castLE hn) := by
  intro i j h
  exact ⟨Fin.castLE hn i,Fin.castLE hn j,rfl,rfl,by simpa [pad,plain,tab] using h⟩

theorem pad_map {G : Graph} {s : Line n} {r : Small → Fin n} (h : Carries s G r) :
    MapTo (pad G) s := by
  let f (v : Fin n) := if hv : v.val < 16 then r ⟨v.val,hv⟩ else r 0
  refine ⟨f, fun u v (huv : u = v) => congrArg (fun x => part s (f x)) huv,?_⟩
  intro u v hh
  by_cases hu : u.val < 16 <;> by_cases hv : v.val < 16 <;> simp [pad,plain,tab,hu,hv] at hh
  simpa [f,hu,hv] using h _ _ hh

def Library (d : Hist n) := ∀ w : Fin 64, w.val/8 % 4 ≠ w.val/2 % 4 → pad (slotGraph w.val) ∈ d

theorem library_build (hn : 16 ≤ n) : Build ([] : Hist n) (64*21) Library := by
  have go (k) (hk : k ≤ 64) : Build ([] : Hist n) (k*21)
      (fun d => ∀ w : Fin 64, w.val < k → w.val/8 % 4 ≠ w.val/2 % 4 → pad (slotGraph w.val) ∈ d) := by
    induction k with
    | zero => exact ⟨[],trivial,by simp,by simp⟩
    | succ k ih =>
      apply bindB (ih (by omega)) _ (by rw [Nat.succ_mul])
      intro d hd
      let w : Fin 64 := ⟨k,by omega⟩
      by_cases h : k/8 % 4 = k/2 % 4
      · refine ⟨[],trivial,by simp,?_⟩
        intro i hi hn
        exact hd i (by omega) hn
      · obtain ⟨hv,hc⟩ := checked w h
        obtain ⟨a,ha,ka,hm⟩ := fromCert _ _ _ _ hv (pad_carries hn _) (d++[])
        refine ⟨a,ha,ka.trans hc,?_⟩
        intro i hi hh
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | he
        · exact List.mem_append_right _ (hd i lt hh)
        · exact he ▸ hm
  obtain ⟨a,ha,ka,hm⟩ := go 64 le_rfl
  exact ⟨a,ha,ka,fun i => hm i i.isLt⟩

def Covers (s t : Line n) := (∀ u v, part s u = part s v → part t u = part t v) ∧
  ∀ u v, tab s u v = true → tab t u v = true

theorem Covers.refl (s : Line n) : Covers s s := ⟨fun _ _ h => h,fun _ _ h => h⟩
theorem Covers.trans {s t z : Line n} (p : Covers s t) (q : Covers t z) : Covers s z :=
  ⟨fun u v h => q.1 u v (p.1 u v h),fun u v h => q.2 u v (p.2 u v h)⟩

theorem cover_edge (s : Line n) (a b) : Covers s (edge s a b) :=
  ⟨fun _ _ h => h,fun u v h => by change (if _ then true else tab s u v) = true; simp [h]⟩

theorem cover_merge (s : Line n) (a b) : Covers s (merge s a b) :=
  ⟨merge_eq s a b,fun _ _ h => h⟩

theorem Covers.q {s t : Line n} (c : Covers s t) {x y} (h : QuotEdge s (part s x) (part s y)) :
    QuotEdge t (part t x) (part t y) := by
  obtain ⟨u,v,hu,hv,hd⟩ := h
  exact ⟨u,v,c.1 _ _ hu,c.1 _ _ hv,c.2 _ _ hd⟩

def pairAt (i : Fin 4) (b : Fin 2) : Small := ⟨2*i.val+b.val,by omega⟩

def Both (s : Line n) (x y : Fin n) :=
  QuotEdge s (part s x) (part s y) ∧ QuotEdge s (part s y) (part s x)

theorem Both.lift {s t : Line n} {x y} (h : Both s x y) (c : Covers s t) : Both t x y :=
  ⟨c.q h.1,c.q h.2⟩

theorem Both.eq_right {s : Line n} {x y z} (h : Both s x y) (he : part s y = part s z) :
    Both s x z := by simpa only [Both,← he] using h

theorem edgeBoth (s : Line n) (x y) : Both (edge s x y) x y :=
  ⟨⟨x,y,rfl,rfl,by simp [edge,tab]⟩,⟨y,x,rfl,rfl,by simp [edge,tab]⟩⟩

theorem mismatch_ready {d : Hist n} (lib : Library d) {s : Line n} {c : Fin 2}
    {i j : Fin 4} (ne : i ≠ j) (b : Fin 2) (r : Small → Fin n) (hs : Carries s (localG c.val) r)
    (hd : ∀ a : Fin 2, Both s (r (pairAt j b)) (r (pairAt i a))) : Ready d s := by
  let w : Fin 64 := ⟨32*c.val+8*i.val+2*j.val+b.val,by omega⟩
  have wc : w.val/32 = c.val := by dsimp [w]; omega
  have wi : w.val/8 % 4 = i.val := by dsimp [w]; omega
  have wj : w.val/2 % 4 = j.val := by dsimp [w]; omega
  have wb : w.val % 2 = b.val := by dsimp [w]; omega
  refine ⟨_,lib w (by rw [wi,wj]; exact fun he => ne (Fin.ext he)),pad_map (r := r) ?_⟩
  intro x y hh
  simp only [slotGraph,wc,wi,wj,wb,mismatch,Bool.or_eq_true,decide_eq_true_eq] at hh
  rcases hh with h | ⟨hx,_,hy⟩ | ⟨hy,_,hx⟩
  · exact hs x y h
  · let a : Fin 2 := ⟨x.val % 2,by omega⟩
    have ex : x = pairAt i a := Fin.ext (by dsimp [pairAt,a]; omega)
    have ey : y = pairAt j b := Fin.ext hy
    exact ex ▸ ey ▸ (hd a).2
  · let a : Fin 2 := ⟨y.val % 2,by omega⟩
    have ey : y = pairAt i a := Fin.ext (by dsimp [pairAt,a]; omega)
    have ex : x = pairAt j b := Fin.ext hx
    exact ex ▸ ey ▸ (hd a).1

theorem local_split {d : Hist n} (lib : Library d) {s : Line n} {c : Fin 2}
    {i j : Fin 4} (ne : i ≠ j) (r : Small → Fin n) (hs : Carries s (localG c.val) r)
    (finish : ∀ (t : Line n), Covers s t → ∀ b : Fin 2,
      (∀ z : Fin 2, part t (r (pairAt j z)) = part t (r (pairAt i (b+z)))) →
      Base t ∨ Ready d t) : Prove d 9 s := by
  let x := r (pairAt j 0)
  let y := r (pairAt j 1)
  let a := r (pairAt i 0)
  let b := r (pairAt i 1)
  have xy : Both s y x := ⟨hs _ _ (by fin_cases j <;> fin_cases c <;> decide),
    hs _ _ (by fin_cases j <;> fin_cases c <;> decide)⟩
  have bad {t : Line n} (ct : Covers s t) (z : Fin 2)
      (ha : Both t (r (pairAt j z)) a) (hb : Both t (r (pairAt j z)) b) :
      Ready d t := mismatch_ready lib ne z r (fun i j he => ct.q (hs i j he)) (by
        intro v; fin_cases v <;> assumption)
  have close {t : Line n} (ct : Covers s t) (bit : Fin 2)
      (eqs : ∀ z : Fin 2, part t (r (pairAt j z)) = part t (r (pairAt i (bit+z))))
      (ds : Hist n) : Prove (ds++d) 1 t := by
    rcases finish t ct bit eqs with h | h
    · exact storeLine (Or.inl h)
    · exact storeLine (Or.inr (Or.inl (h.later ds)))
  have orient {t : Line n} (ct : Covers s t) (bit : Fin 2)
      (hx : part t x = part t (r (pairAt i bit))) (ds : Hist n) :
      Prove (ds++d) 3 t := by
    let z := r (pairAt i (bit+1))
    apply cut (a := y) (b := z) (k := 1) (l := 1) _ _ (by decide)
    · let u := edge t y z
      have cu := cover_edge t y z
      have ha := ((xy.lift (ct.trans cu)).eq_right (cu.1 _ _ hx))
      have hb := edgeBoth t y z
      have fail : Ready d u := by
        fin_cases bit
        · exact bad (ct.trans cu) 1 ha hb
        · exact bad (ct.trans cu) 1 hb ha
      exact storeLine (Or.inr (Or.inl (fail.later ds)))
    · intro es
      let cm := cover_merge t y z
      have done := close (ct.trans cm) bit (by
        intro e
        fin_cases e
        · simpa only [Fin.zero_eta,add_zero] using cm.1 x _ hx
        · exact merge_pair _ _ _) (es++ds)
      simpa using done
  apply cut (a := x) (b := a) (k := 5) (l := 3) _ _ (by decide)
  · let t := edge s x a
    have ce := cover_edge s x a
    apply cut (a := x) (b := b) (k := 1) (l := 3) _ _ (by decide)
    · let cf := cover_edge t x b
      exact storeLine (Or.inr (Or.inl (bad (ce.trans cf) 0 ((edgeBoth s x a).lift cf) (edgeBoth t x b))))
    · intro es
      exact orient (ce.trans (cover_merge t x b)) 1 (merge_pair _ _ _) es
  · intro es
    exact orient (cover_merge s x a) 0 (merge_pair _ _ _) es

abbrev Bit := Fin 2

def pinSmall (v : Fin 4 → Bit) (x : Small) : Small :=
  if hx : x.val < 8 then ⟨((v ⟨x.val/2,by omega⟩).val + x.val) % 2,by omega⟩ else x

def fourSmall (v : Fin 4 → Bit) : Fin 4 → Small :=
  ![0,1,⟨8+(1+(v 0).val+(v 1).val) % 2,by omega⟩,⟨12+(1+(v 2).val+(v 3).val) % 2,by omega⟩]

set_option maxHeartbeats 4000000 in
theorem wrong_four : ∀ (v : Fin 4 → Bit) (c : Bit), ∑ i, v i ≠ c →
    ∀ i j : Fin 4, i ≠ j → ∃ x y : Small, pinSmall v x = fourSmall v i ∧
      pinSmall v y = fourSmall v j ∧ localG c.val x y = true := by decide

theorem wrong_base {s : Line n} {r : Small → Fin n} {c : Bit} (h : Carries s (localG c.val) r)
    (v : Fin 4 → Bit) (wrong : ∑ i, v i ≠ c) (a : Bit → Fin n)
    (pins : ∀ i z, part s (r (pairAt i z)) = part s (a (v i + z))) : Base s := by
  let g (x : Small) := if hx : x.val < 2 then a ⟨x.val,hx⟩ else r x
  have spec (x : Small) : part s (r x) = part s (g (pinSmall v x)) := by
    by_cases hx : x.val < 8
    · let i : Fin 4 := ⟨x.val/2,by omega⟩
      let z : Bit := ⟨x.val % 2,by omega⟩
      have ex : x = pairAt i z := Fin.ext (by dsimp [i,z,pairAt]; omega)
      calc
        _ = part s (r (pairAt i z)) := congrArg (part s ∘ r) ex
        _ = part s (a (v i+z)) := pins i z
        _ = _ := by
          simp only [g,pinSmall,hx,dite_true,Nat.mod_lt _ (by decide : 0 < 2)]
          congr 2
          apply Fin.ext
          simp [Fin.add_def,z,i]
    · have h2 : ¬x.val < 2 := by omega
      simp only [g,pinSmall,dite_eq_right hx,dite_eq_right h2]
  apply base_four (g ∘ fourSmall v)
  intro i j hij
  obtain ⟨x,y,hx,hy,hd⟩ := wrong_four v c wrong i j hij
  simpa only [Function.comp_apply,← hx,← hy,← spec] using h x y hd

noncomputable def reprR {α : Type} (R : α → α → Prop) (x : α) : α :=
  (Quotient.mk (Relation.EqvGen.setoid R) x).out

theorem repr_rel {α : Type} {R : α → α → Prop} {x y : α} :
    reprR R x = reprR R y ↔ Relation.EqvGen R x y := by
  let mk := Quotient.mk (Relation.EqvGen.setoid R)
  constructor
  · intro h
    apply Quotient.exact (s := Relation.EqvGen.setoid R)
    exact (mk x).out_eq.symm.trans ((congrArg mk h).trans (mk y).out_eq)
  · exact fun h => congrArg Quotient.out (Quotient.sound (s := Relation.EqvGen.setoid R) h)

noncomputable def canon {E : Type} (G : Fin n → Fin n → Bool) (lit : E → Bit → Fin n)
    (root : E) (P : Finset E) (bits : E → Bit) : Line n :=
  let R (x y : Fin n) := ∃ e ∈ P, ∃ z, x = lit e z ∧ y = lit root (bits e+z)
  (G,⟨reprR R,fun u => congrArg Quotient.out (Quotient.mk (Relation.EqvGen.setoid R) u).out_eq⟩)

theorem canon_pin {E : Type} {G : Fin n → Fin n → Bool} {lit : E → Bit → Fin n}
    {root : E} {P : Finset E} {bits : E → Bit} {e} (he : e ∈ P) (z : Bit) :
    let s := canon G lit root P bits
    part s (lit e z) = part s (lit root (bits e+z)) :=
  repr_rel.mpr (.rel _ _ ⟨e,he,z,rfl,rfl⟩)

theorem canon_map {E : Type} {G : Fin n → Fin n → Bool} {lit : E → Bit → Fin n}
    {root : E} {P : Finset E} {bits : E → Bit} {t : Line n} (f : Fin n → Fin n)
    (hp : ∀ e ∈ P, ∀ z, part t (f (lit e z)) = part t (f (lit root (bits e+z))))
    (hd : ∀ u v, G u v = true → QuotEdge t (part t (f u)) (part t (f v))) :
    MapTo (canon G lit root P bits) t := by
  refine ⟨f,?_,hd⟩
  intro x y hh
  have hr := repr_rel.mp hh
  clear hh
  induction hr with
  | rel _ _ h => obtain ⟨e,he,z,rfl,rfl⟩ := h; exact hp e he z
  | refl => rfl
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h g => exact h.trans g

variable {E V : Type} [DecidableEq E]

def Flip (G : Fin n → Fin n → Bool) (lit : E → Bit → Fin n) (P : Finset E) (e : E) :=
  ∃ f : Fin n → Fin n, (∀ u v, G u v = true → G (f u) (f v) = true) ∧
  (∀ j ∈ P, ∀ z, f (lit j z) = lit j z) ∧ ∀ z, f (lit e z) = lit e (z+1)

theorem advance {G : Fin n → Fin n → Bool} {lit : E → Bit → Fin n} {c : Bit}
    {inc : Fin 4 → E} {r : Small → Fin n} {root : E} {P : Finset E} {v : E → Bit}
    {i j : Fin 4} (old : inc i ∈ P) (fresh : inc j ∉ P) (hr : root ∈ P)
    (atLit : ∀ h z, r (pairAt h z) = lit (inc h) z)
    (layout : ∀ x y, localG c.val x y = true → G (r x) (r y) = true)
    (cases : Flip G lit P (inc j) ∨
      ((∀ h, h ≠ j → inc h ∈ P) ∧ ∑ h, v (inc h) = c))
    {d : Hist n} (lib : Library d) (prior : canon G lit root (insert (inc j) P) v ∈ d) :
    Prove d 9 (canon G lit root P v) := by
  let s := canon G lit root P v
  have raw {x y} (h : G x y = true) : tab s x y = true := h
  apply local_split (s := s) lib (i := i) (j := j) (fun he => fresh (he ▸ old)) r
    (fun x y hh => ⟨_,_,rfl,rfl,layout x y hh⟩)
  intro t ct b hrel
  simp only [atLit] at hrel
  have pins (e) (he : e ∈ P) (z) : part t (lit e z) = part t (lit root (v e+z)) :=
    ct.1 _ _ (canon_pin he z)
  have np (z) := (hrel z).trans (pins _ old _)
  let w := v (inc i) + b
  have np' (z) : part t (lit (inc j) z) = part t (lit root (w+z)) := by
    simpa only [w,add_assoc] using np z
  have ed {u v} (h : G u v = true) : QuotEdge t (part t u) (part t v) :=
    ⟨u,v,rfl,rfl,ct.2 _ _ (raw h)⟩
  by_cases he : w = v (inc j)
  · right
    refine ⟨_,prior,canon_map id ?_ (fun _ _ h => ed h)⟩
    intro e hh z
    rcases Finset.mem_insert.mp hh with rfl | hh
    · simpa only [id_eq,← he] using np' z
    · exact pins _ hh _
  rcases cases with ⟨f,hf,fixp,flip⟩ | ⟨all,hv⟩
  · right
    refine ⟨_,prior,canon_map f ?_ (fun _ _ h => ed (hf _ _ h))⟩
    intro e hh z
    rw [fixp _ hr]
    rcases Finset.mem_insert.mp hh with rfl | hh
    · rw [flip,np']
      have bit : ∀ a b t : Bit, a ≠ b → a + (t+1) = b+t := by decide
      rw [bit _ _ _ he]
    · rw [fixp _ hh]
      exact pins _ hh _
  · left
    let u (h : Fin 4) := if h = j then w else v (inc h)
    refine wrong_base (r := r) (c := c) (fun x y hh => ed (layout x y hh)) u ?_ (lit root) ?_
    · rw [← hv]
      have flipSum : ∀ (f : Fin 4 → Bit) (j : Fin 4) (a : Bit), a ≠ f j →
          (∑ i, if i = j then a else f i) ≠ ∑ i, f i := by decide
      exact flipSum _ _ _ he
    · intro h z
      rw [atLit]
      by_cases eqn : h = j
      · subst h; simpa [u] using np' z
      · simpa [u,eqn] using pins _ (all _ eqn) z

theorem onePhase [Fintype E] {G : Fin n → Fin n → Bool} {lit : E → Bit → Fin n}
    {inc : V → Fin 4 → E} {r : V → Small → Fin n} {c : V → Bit}
    (atLit : ∀ u h z, r u (pairAt h z) = lit (inc u h) z)
    (layout : ∀ u x y, localG (c u).val x y = true → G (r u x) (r u y) = true)
    (root : E) (v : E → Bit) (key : E → ℕ) (minimal : ∀ e, key root ≤ key e)
    (wrong : ∃ u, ∑ h, v (inc u h) ≠ c u)
    (move : ∀ (P : Finset E), root ∈ P → (∀ a ∈ P, ∀ b ∉ P, key a ≤ key b) →
      P ≠ Finset.univ → ∃ u i j, inc u i ∈ P ∧ inc u j ∉ P ∧
        (∀ a ∉ P, key (inc u j) ≤ key a) ∧
        (Flip G lit P (inc u j) ∨ ((∀ h, h ≠ j → inc u h ∈ P) ∧ ∑ h, v (inc u h) = c u)))
    {d : Hist n} (lib : Library d) :
    Prove d (9*(Fintype.card E-1)+1) (canon G lit root {root} v) := by
  classical
  have go (m) (P : Finset E) (hm : (Finset.univ \ P).card = m) (hr : root ∈ P)
      (down : ∀ a ∈ P, ∀ b ∉ P, key a ≤ key b) :
      Prove d (9*m+1) (canon G lit root P v) := by
    induction m generalizing P with
    | zero =>
      have full : P = Finset.univ := by
        simpa using (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hm))
      subst P
      obtain ⟨u,hu⟩ := wrong
      apply storeLine (Or.inl ?_)
      apply wrong_base (s := canon G lit root Finset.univ v) (r := r u) (c := c u) (fun x y hh => ⟨_,_,rfl,rfl,layout u x y hh⟩)
        (fun h => v (inc u h)) hu (lit root)
      intro h z
      rw [atLit]
      exact canon_pin (Finset.mem_univ _) z
    | succ m ih =>
      have hn : P ≠ Finset.univ := by rintro rfl; simp at hm
      obtain ⟨u,i,j,ho,hf,hmin,how⟩ := move P hr down hn
      let e := inc u j
      have erase : Finset.univ \ insert e P = (Finset.univ \ P).erase e := by ext x; simp
      have count : (Finset.univ \ insert e P).card = m := by
        rw [erase,Finset.card_erase_of_mem (by simp [e,hf]),hm]; omega
      apply bindB (l := 9) (ih (insert e P) count (Finset.mem_insert_of_mem hr) ?_) _ (by omega)
      · intro a ha b hb
        rcases Finset.mem_insert.mp ha with rfl | ha
        · exact hmin _ (fun h => hb (Finset.mem_insert_of_mem h))
        · exact down a ha b (fun h => hb (Finset.mem_insert_of_mem h))
      · intro ds hs
        exact advance ho hf hr (atLit u) (layout u) how (fun w h => List.mem_append_right _ (lib w h)) hs
  apply go _ _ (by simp [Finset.card_sdiff_of_subset]) (by simp)
  intro a ha b _
  exact (Finset.mem_singleton.mp ha) ▸ minimal b

def charge {m : ℕ} (inc : Fin m → Fin 4 → E) (f : E → Bit) (u : Fin m) : Bit := ∑ j, f (inc u j)
def unit {α : Type} [DecidableEq α] (a x : α) : Bit := if x = a then 1 else 0

theorem twice (x : Bit) : x+x = 0 := by fin_cases x <;> decide

theorem charge_unit {m : ℕ} (inc : Fin m → Fin 4 → E) (lo hi : E → Fin m)
    (distinct : ∀ e, lo e < hi e) (inj : ∀ u, Function.Injective (inc u))
    (ends : ∀ u e, (∃ i, inc u i = e) ↔ u = lo e ∨ u = hi e) (e u) :
    charge inc (unit e) u = unit (lo e) u + unit (hi e) u := by
  by_cases h : ∃ j, inc u j = e
  · obtain ⟨j,hj⟩ := h
    have one : charge inc (unit e) u = 1 := by
      unfold charge unit
      simp only [← hj, (inj u).eq_iff,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    rcases (ends u e).mp ⟨j,hj⟩ with rfl | rfl <;> simp [one,unit,(distinct e).ne,(distinct e).ne']
  · have he := mt (ends u e).mpr h
    simp only [not_or] at he
    have hn (j) : inc u j ≠ e := fun h' => h ⟨j,h'⟩
    simp [charge,unit,hn,he.1,he.2]

theorem flows {m : ℕ} (inc : Fin m → Fin 4 → E) (lo hi : E → Fin m) (last : Fin m)
    (par : Fin m → E) (hpar : ∀ u, u ≠ last → lo (par u) = u)
    (lt : ∀ e, lo e < hi e)
    (hunit : ∀ e u, charge inc (unit e) u = unit (lo e) u + unit (hi e) u)
    (u : Fin m) : ∃ f : E → Bit,
    (∀ x, charge inc f x = unit u x + unit last x) ∧
    ∀ e, f e ≠ 0 → par (lo e) = e ∧ u ≤ lo e := by
  by_cases hl : u = last
  · subst u; exact ⟨fun _ => 0,by simp [charge,twice],by simp⟩
  · let e := par u
    have he : lo e = u := hpar _ hl
    have hlt : u < hi e := he ▸ lt e
    obtain ⟨f,hf,supp⟩ := flows inc lo hi last par hpar lt hunit (hi e)
    refine ⟨fun t => unit e t + f t,?_,?_⟩
    · intro x
      change (∑ j, (unit e (inc x j) + f (inc x j))) = _
      rw [Finset.sum_add_distrib]
      change charge inc (unit e) x + charge inc f x = _
      rw [hunit,hf,he]
      generalize unit u x = a
      generalize unit (hi e) x = b
      generalize unit last x = c
      fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
    · intro t ht
      by_cases eqn : t = e
      · subst t; exact ⟨congrArg par he,he.ge⟩
      · have hp := supp t (by simpa [unit,eqn] using ht)
        exact ⟨hp.1,hlt.le.trans hp.2⟩
termination_by m-u.val
decreasing_by have h := hlt; change u.val < (hi (par u)).val at h; have := (hi (par u)).isLt; omega

theorem topology [Fintype E] {m : ℕ} (inc : Fin m → Fin 4 → E) (lo hi : E → Fin m)
    (last : Fin m) (par : Fin m → E) (root : E) (c : Fin m → Bit)
    (hr0 : (lo root).val = 0) (rootOff : par (lo root) ≠ root)
    (lt : ∀ e, lo e < hi e) (top : ∀ e, lo e ≠ last)
    (parent : ∀ u, u ≠ last → lo (par u) = u)
    (back : ∀ u : Fin m, u.val ≠ 0 → ∃ e, hi e = u)
    (inj : ∀ u, Function.Injective (inc u))
    (ends : ∀ u e, (∃ i, inc u i = e) ↔ u = lo e ∨ u = hi e)
    (odd : ∑ u, c u = 1)
    {G : Fin n → Fin n → Bool} {lit : E → Bit → Fin n}
    (act : ∀ (f : E → Bit), (∀ u, charge inc f u = 0) →
      ∃ g : Fin n → Fin n, (∀ u v, G u v = true → G (g u) (g v) = true) ∧
      ∀ e z, g (lit e z) = lit e (z+f e))
    {r : Fin m → Small → Fin n} (atLit : ∀ u i z, r u (pairAt i z) = lit (inc u i) z)
    (layout : ∀ u x y, localG (c u).val x y = true → G (r u x) (r u y) = true)
    {d : Hist n} (lib : Library d) :
    ∃ v : E → Bit, v root = 0 ∧ Prove d (9*(Fintype.card E-1)+1) (canon G lit root {root} v) := by
  classical
  have single := charge_unit inc lo hi lt inj ends
  choose path boundary support using flows inc lo hi last par parent lt single
  let v (e : E) : Bit := ∑ u, c u * path u e
  have val (x) : charge inc v x = c x + unit last x := by
    unfold charge v
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    change (∑ u, c u * charge inc (path u) x) = _
    simp_rw [boundary,mul_add]
    rw [Finset.sum_add_distrib,← Finset.sum_mul,odd,one_mul]
    simp [unit]
  let key (e : E) := 2*(lo e).val + (if par (lo e) = e then 1 else 0)
  have minroot : key root = 0 := by simp [key,rootOff,hr0]
  have rz : v root = 0 := by
    apply Finset.sum_eq_zero
    intro u _
    have h : path u root = 0 := by_contra fun he => rootOff (support u root he).1
    simp [h]
  refine ⟨v,rz,onePhase atLit layout root v key (fun _ => minroot ▸ Nat.zero_le _) ?_ ?_ lib⟩
  · use last
    change charge inc v last ≠ c last
    rw [val]; simp [unit]
  · intro P hroot down hn
    have non : (Finset.univ \ P).Nonempty := by
      by_contra! h
      apply hn
      simpa using Finset.sdiff_eq_empty_iff_subset.mp h
    obtain ⟨e,he,hmin⟩ := (Finset.univ \ P).exists_min_image key non
    have fresh := (Finset.mem_sdiff.mp he).2
    let u := lo e
    obtain ⟨j,hj⟩ := (ends u e).mpr (Or.inl rfl)
    have lower {b} (h : key b < key e) : b ∈ P := by
      by_contra hb
      exact (hmin b (by simp [hb])).not_gt h
    have previous : ∃ i, inc u i ∈ P := by
      by_cases hu : u.val = 0
      · have eqn : u = lo root := Fin.ext (hu.trans hr0.symm)
        obtain ⟨i,hi⟩ := (ends u root).mpr (Or.inl eqn)
        exact ⟨i,hi ▸ hroot⟩
      · obtain ⟨b,hb⟩ := back u hu
        obtain ⟨i,hh⟩ := (ends u b).mpr (Or.inr hb.symm)
        have less := lt b
        rw [hb] at less
        change (lo b).val < (lo e).val at less
        exact ⟨i,hh ▸ lower (by simp only [key]; split_ifs <;> omega)⟩
    obtain ⟨i,ho⟩ := previous
    refine ⟨u,i,j,ho,hj ▸ fresh,fun a ha => hj ▸ hmin a (by simp [ha]),?_⟩
    by_cases pe : par u = e
    · right
      refine ⟨?_,?_⟩
      · intro h hh
        have neq : inc u h ≠ e := fun eqn => hh (inj u (eqn.trans hj.symm))
        rcases (ends u (inc u h)).mp ⟨h,rfl⟩ with low | high
        · apply lower
          change 2*(lo (inc u h)).val + _ < 2*u.val + (if par u = e then 1 else 0)
          rw [← low]
          simp [pe,neq.symm]
        · have less := lt (inc u h)
          rw [← high] at less
          change (lo (inc u h)).val < (lo e).val at less
          apply lower
          simp only [key]; split_ifs <;> omega
      · change charge inc v u = c u
        simp [val,unit,top e,u]
    · left
      let f (b : E) := unit e b + (path u b + path (hi e) b)
      have cancel (x) : charge inc f x = 0 := by
        unfold charge f
        simp only [Finset.sum_add_distrib]
        change charge inc (unit e) x + (charge inc (path u) x + charge inc (path (hi e)) x) = _
        rw [single,boundary,boundary]
        dsimp only [u]
        generalize unit (lo e) x = a
        generalize unit (hi e) x = b
        generalize unit last x = z
        fin_cases a <;> fin_cases b <;> fin_cases z <;> decide
      obtain ⟨g,hg,gl⟩ := act f cancel
      have onE (x) : path x e = 0 := by_contra fun h => pe (support x e h).1
      have here : f e = 1 := by simp [f,unit,onE]
      have off (a) (ha : a ∈ P) : f a = 0 := by
        have le := down a ha e fresh
        have ne : a ≠ e := fun eqn => fresh (eqn ▸ ha)
        have z (x) (hx : u ≤ x) : path x a = 0 := by
          by_contra hp
          obtain ⟨tree,lower⟩ := support x a hp
          have lc := hx.trans lower
          change (lo e).val ≤ (lo a).val at lc
          change par (lo e) ≠ e at pe
          simp [key,tree,pe] at le
          omega
        simp [f,unit,ne,z u le_rfl,z _ (lt e).le]
      exact ⟨g,hg,fun a ha z => by simp [gl,off a ha],fun z => by simp [hj,gl,here]⟩

abbrev Site (k : ℕ) := Fin (k*k)
abbrev GridE (k : ℕ) := (Fin k × Fin k) × Bit

def tailV {k} (e : GridE k) : Site k := finProdFinEquiv e.1

def headV {k} [NeZero k] (e : GridE k) : Site k := finProdFinEquiv
  (if e.2 = 0 then (e.1.1,e.1.2+1) else (e.1.1+1,e.1.2))

def slots {k} [NeZero k] (v : Site k) : Fin 4 → GridE k :=
  let p := finProdFinEquiv.symm v
  ![(p,0),(p,1),((p.1-1,p.2),1),((p.1,p.2-1),0)]

def lowV {k} [NeZero k] (e : GridE k) := min (tailV e) (headV e)
def highV {k} [NeZero k] (e : GridE k) := max (tailV e) (headV e)

theorem coord_ne {k} [NeZero k] (hk : 2 ≤ k) (i : Fin k) : i+1 ≠ i := by
  have ho : (1 : Fin k).val = 1 := by change 1 % k = 1; exact Nat.mod_eq_of_lt (by omega)
  intro h
  have : (1 : Fin k) = 0 := add_left_cancel (a := i) (by simpa using h)
  exact (by simpa only [Fin.val_zero,ho] using congrArg Fin.val this : (1 : ℕ) = 0) |> Nat.noConfusion

theorem grid_lt {k} [NeZero k] (hk : 2 ≤ k) (e : GridE k) : lowV e < highV e := by
  have hn : tailV e ≠ headV e := by
    intro he
    have h := finProdFinEquiv.injective he
    change _ = (if _ then _ else _) at h
    split at h
    · exact coord_ne hk _ (congrArg Prod.snd h).symm
    · exact coord_ne hk _ (congrArg Prod.fst h).symm
  rcases lt_or_gt_of_ne hn with h | h <;> simp [lowV,highV,h.le,h]

theorem grid_inj {k} [NeZero k] (hk : 2 ≤ k) (v : Site k) : Function.Injective (slots v) := by
  let p : Fin k × Fin k := finProdFinEquiv.symm v
  have hn (i : Fin k) : i ≠ i-1 := by
    intro he
    exact coord_ne hk i (by simpa only [sub_add_cancel] using congrArg (fun x : Fin k => x+1) he)
  intro i j
  fin_cases i <;> fin_cases j <;> simp [slots,hn,Ne.symm (hn _)]

theorem grid_ends {k} [NeZero k] (v : Site k) (e : GridE k) :
    (∃ i, slots v i = e) ↔ v = lowV e ∨ v = highV e := by
  have same : (v = lowV e ∨ v = highV e) ↔ v = tailV e ∨ v = headV e := by
    rcases le_total (tailV e) (headV e) with h | h <;> simp [lowV,highV,h,or_comm]
  rw [same]
  obtain ⟨p,rfl⟩ := finProdFinEquiv.surjective v
  obtain ⟨⟨a,b⟩,z⟩ := e
  fin_cases z <;>
    simp [Fin.exists_fin_succ,slots,tailV,headV,sub_eq_iff_eq_add,Prod.ext_iff]

def gridPar {k} (v : Site k) : GridE k :=
  let p := finProdFinEquiv.symm v
  (p,if p.2.val+1 < k then 0 else 1)

def lastV {k} [NeZero k] : Site k := ⟨k*k-1, by have := Nat.pos_of_ne_zero (NeZero.ne k); nlinarith [Nat.sub_lt (Nat.mul_pos (by omega : 0<k) (by omega : 0<k)) (by decide : 0<1)]⟩

theorem grid_parent {k} [NeZero k] (hk : 2 ≤ k) (u : Site k) (hn : u ≠ lastV) :
    lowV (gridPar u) = u := by
  obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective u
  have val (a b : Fin k) : (finProdFinEquiv (a,b)).val = b.val + k*a.val := rfl
  have forward (x : Fin k) (hx : x.val+1 < k) : (x+1).val = x.val+1 := by
    simp [Fin.add_def,Nat.mod_eq_of_lt hx]
  by_cases hb : b.val+1 < k
  · simp [lowV,gridPar,hb,tailV,headV,Fin.le_def,val,forward b hb]
  · have ha : a.val+1 < k := by
      by_contra hh
      apply hn
      apply Fin.ext
      change b.val+k*a.val = k*k-1
      have eqn : k=a.val+1 := by omega
      have eqb : k=b.val+1 := by omega
      have eqprod := congrArg (k * ·) eqn
      simp only [Nat.mul_add,Nat.mul_one] at eqprod
      omega
    simp [lowV,gridPar,hb,tailV,headV,Fin.le_def,val,forward a ha,Nat.mul_add]

theorem grid_back {k} [NeZero k] (_hk : 2 ≤ k) (u : Site k) (hn : u.val ≠ 0) :
    ∃ e, highV e = u := by
  obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective u
  have back (x : Fin k) (hx : x.val ≠ 0) : (x-1).val < x.val := by
    have hy : x ≠ 0 := fun he => hx (congrArg Fin.val he)
    rw [Fin.val_sub_one_of_ne_zero hy]; omega
  have val (a b : Fin k) : (finProdFinEquiv (a,b)).val = b.val + k*a.val := rfl
  by_cases hb : b.val = 0
  · have ha : a.val ≠ 0 := by intro he; exact hn (by simp [val,hb,he])
    refine ⟨((a-1,b),1),?_⟩
    simp [highV,headV,tailV]
    change b.val+k*(a-1).val ≤ b.val+k*a.val
    exact Nat.add_le_add_left (Nat.mul_le_mul_left k (back a ha).le) _
  · refine ⟨((a,b-1),0),?_⟩
    simp [highV,headV,tailV]
    change (b-1).val+k*a.val ≤ b.val+k*a.val
    exact Nat.add_le_add_right (back b hb).le _

abbrev offset (k : ℕ) := 2*(2*k*k)
abbrev sizeK (k : ℕ) := offset k + 8*(k*k)
abbrev Obj (k : ℕ) := (GridE k × Bit) ⊕ (Site k × Fin 8)
def eid {k} (e : GridE k) := 2*(tailV e).val + e.2.val

def code {k} : Obj k → Fin (sizeK k)
  | .inl (e,z) => ⟨2*eid e+z.val,by
      have h := (tailV e).isLt
      have := e.2.isLt
      have := z.isLt
      dsimp [sizeK,offset,eid]; rw [Nat.mul_assoc 2 k k]; omega⟩
  | .inr (u,x) => ⟨offset k+8*u.val+x.val,by have := u.isLt; dsimp [sizeK]; omega⟩

theorem code_left_lt {k} (e : GridE k) (z : Bit) : 2*eid e+z.val < offset k := by
  have := (tailV e).isLt
  have := e.2.isLt
  dsimp [offset,eid]; rw [Nat.mul_assoc 2 k k]; omega

theorem code_inj {k} : Function.Injective (@code k) := by
  rintro (⟨⟨p,b⟩,z⟩ | ⟨u,x⟩) (⟨⟨q,t⟩,y⟩ | ⟨v,w⟩) he <;> have eqn := congrArg Fin.val he
  · change 2*(2*(finProdFinEquiv p).val+b.val)+z.val = 2*(2*(finProdFinEquiv q).val+t.val)+y.val at eqn
    have pq : p = q := finProdFinEquiv.injective (Fin.ext (by omega))
    have bz : b=t := Fin.ext (by omega)
    have zy : z=y := Fin.ext (by omega)
    simp [pq,bz,zy]
  · have := code_left_lt (p,b) z
    change 2*eid (p,b)+z.val = offset k+8*v.val+w.val at eqn
    omega
  · have := code_left_lt (q,t) y
    change offset k+8*u.val+x.val = 2*eid (q,t)+y.val at eqn
    omega
  · change offset k+8*u.val+x.val = offset k+8*v.val+w.val at eqn
    have uv : u=v := Fin.ext (by omega)
    have xw : x=w := Fin.ext (by omega)
    simp [uv,xw]

def litV {k} (e : GridE k) (z : Bit) := code (Sum.inl (e,z))
def room {k} (v : Site k) (x : Fin 8) := code (Sum.inr (v,x))
def innerAt (x : Fin 8) : Small := ⟨8+x.val,by omega⟩

def place {k} [NeZero k] (v : Site k) (x : Small) :=
  if hx : x.val < 8 then litV (slots v ⟨x.val/2,by omega⟩) ⟨x.val % 2,by omega⟩
  else room v ⟨x.val-8,by omega⟩

theorem place_lit {k} [NeZero k] (v : Site k) (h : Fin 4) (z : Bit) :
    place v (pairAt h z) = litV (slots v h) z := by
  fin_cases h <;> fin_cases z <;> rfl

theorem place_inner {k} [NeZero k] (v : Site k) (x : Fin 8) : place v (innerAt x) = room v x := by
  simp [place,innerAt]

theorem small_cases (x : Small) :
    (∃ i z, x = pairAt i z) ∨ ∃ t, x = innerAt t := by
  by_cases hx : x.val < 8
  · exact Or.inl ⟨⟨x.val/2,by omega⟩,⟨x.val % 2,by omega⟩,Fin.ext (by dsimp [pairAt]; omega)⟩
  · exact Or.inr ⟨⟨x.val-8,by omega⟩,Fin.ext (by dsimp [innerAt]; omega)⟩

def innerChange (f : Fin 4 → Bit) (x : Fin 8) : Fin 8 :=
  let h := x.val/4
  let a : Fin 4 := ⟨2*h,by dsimp [h]; omega⟩
  let b : Fin 4 := ⟨2*h+1,by dsimp [h]; omega⟩
  ⟨4*h+2*((x.val/2+(f a).val) % 2)+(x.val+(f b).val) % 2,by dsimp [h]; omega⟩

def permSmall (f : Fin 4 → Bit) (x : Small) : Small :=
  if hx : x.val < 8 then
    let h : Fin 4 := ⟨x.val/2,by omega⟩
    pairAt h (⟨x.val % 2,by omega⟩+f h)
  else innerAt (innerChange f ⟨x.val-8,by omega⟩)

set_option maxHeartbeats 1600000 in
theorem symLocal : ∀ (f : Fin 4 → Bit), ∑ i, f i = 0 →
    (∀ c : Bit, ∀ x y : Small, localG c.val x y = true →
      localG c.val (permSmall f x) (permSmall f y) = true) ∧
    (∀ i z, permSmall f (pairAt i z) = pairAt i (z+f i)) ∧
    (∀ x, permSmall f (innerAt x) = innerAt (innerChange f x)) := by decide

def graphK {k} [NeZero k] (c : Site k → Bit) (x y : Fin (sizeK k)) : Bool :=
  decide (∃ v i j, localG (c v).val i j = true ∧ place v i = x ∧ place v j = y)

theorem actionK {k} [NeZero k] (c : Site k → Bit) (f : GridE k → Bit)
    (hf : ∀ u, charge slots f u = 0) : ∃ g : Fin (sizeK k) → Fin (sizeK k),
    (∀ x y, graphK c x y = true → graphK c (g x) (g y) = true) ∧
    ∀ e z, g (litV e z) = litV e (z+f e) := by
  classical
  let act : Obj k → Obj k := Sum.map (fun p => (p.1,p.2+f p.1))
    (fun p => (p.1,innerChange (fun i => f (slots p.1 i)) p.2))
  let g (x : Fin (sizeK k)) := if h : ∃ a, code a = x then code (act h.choose) else x
  have spec (a : Obj k) : g (code a) = code (act a) := by
    have h : ∃ u, code u = code a := ⟨a,rfl⟩
    simp only [g,dite_eq_left h,code_inj h.choose_spec]
  have placeSpec v x : g (place v x) = place v (permSmall (fun i => f (slots v i)) x) := by
    obtain ⟨_,hl,hi⟩ := symLocal _ (hf v)
    rcases small_cases x with ⟨i,z,rfl⟩ | ⟨t,rfl⟩
    · rw [hl,place_lit,place_lit]; exact spec (.inl _)
    · rw [hi,place_inner,place_inner]; exact spec (.inr _)
  refine ⟨g,?_,fun _ _ => spec (.inl _)⟩
  intro x y h
  obtain ⟨v,i,j,he,rfl,rfl⟩ := of_decide_eq_true h
  exact decide_eq_true ⟨v,_,_,(symLocal _ (hf v)).1 _ i j he,(placeSpec v i).symm,(placeSpec v j).symm⟩

def incN (k v s : ℕ) := if s = 0 then 2 * v else if s = 1 then 2 * v + 1 else if s = 2 then 2 * (((v / k + k - 1) % k) * k + v % k) + 1 else 2 * ((v / k) * k + (v % k + k - 1) % k)

abbrev Raw (k : ℕ) (c : ℕ → ℕ) (x y : ℕ) : Prop :=
    (x < (offset k) ∧ y < (offset k) ∧ x / 2 = y / 2 ∧ x ≠ y) ∨
    (x < (offset k) ∧ (offset k) ≤ y ∧ (y - (offset k)) / 8 < (k*k) ∧ ((incN k ((y - (offset k)) / 8) (2 * ((y - (offset k)) / 4 % 2)) = x / 2 ∧ x % 2 = (y - (offset k)) / 2 % 2) ∨ (incN k ((y - (offset k)) / 8) (2 * ((y - (offset k)) / 4 % 2) + 1) = x / 2 ∧ x % 2 = (y - (offset k)) % 2))) ∨
    (y < (offset k) ∧ (offset k) ≤ x ∧ (x - (offset k)) / 8 < (k*k) ∧ ((incN k ((x - (offset k)) / 8) (2 * ((x - (offset k)) / 4 % 2)) = y / 2 ∧ y % 2 = (x - (offset k)) / 2 % 2) ∨ (incN k ((x - (offset k)) / 8) (2 * ((x - (offset k)) / 4 % 2) + 1) = y / 2 ∧ y % 2 = (x - (offset k)) % 2))) ∨
    ((offset k) ≤ x ∧ (offset k) ≤ y ∧ (x - (offset k)) / 8 = (y - (offset k)) / 8 ∧ (x - (offset k)) / 8 < (k*k) ∧
      (((x - (offset k)) / 4 % 2 = (y - (offset k)) / 4 % 2 ∧ (x - (offset k)) % 2 = (y - (offset k)) % 2 ∧ (x - (offset k)) / 2 % 2 ≠ (y - (offset k)) / 2 % 2) ∨
       ((x - (offset k)) / 4 % 2 ≠ (y - (offset k)) / 4 % 2 ∧ ((x - (offset k)) / 2 % 2 + (x - (offset k)) % 2 + (y - (offset k)) / 2 % 2 + (y - (offset k)) % 2 + c ((x - (offset k)) / 8)) % 2 = 1)))
theorem eid_slots {k} [NeZero k] (hk : 2 ≤ k) (v : Site k) (i : Fin 4) :
    eid (slots v i) = incN k v.val i.val := by
  obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective v
  have pos : 0 < k := by omega
  have num (a b : Fin k) : (finProdFinEquiv (a,b)).val = b.val+k*a.val := rfl
  have row : (b.val+k*a.val)/k = a.val := by
    rw [Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt b.isLt,Nat.zero_add]
  have col : (b.val+k*a.val) % k = b.val := by simp [Nat.mod_eq_of_lt b.isLt]
  have prev (x : Fin k) : (x-1).val = (x.val+k-1) % k := by
    have one : (1 : Fin k).val = 1 := by change 1 % k=1; exact Nat.mod_eq_of_lt (by omega)
    rw [Fin.sub_def]
    change (k-(1 : Fin k).val+x.val) % k = _
    rw [one]
    congr 1
    omega
  fin_cases i <;> simp [slots,eid,tailV,incN,num,prev,row,col,Nat.mul_comm,Nat.add_comm]

def chargeV {k} (c : ℕ → ℕ) (v : Site k) : Bit := ⟨c v.val % 2,by omega⟩

theorem raw_layout {k} [NeZero k] (hk : 2 ≤ k) (c : ℕ → ℕ) (v : Site k) (x y : Small)
    (h : localG (chargeV c v).val x y = true) : Raw k c (place v x).val (place v y).val := by
  let d := chargeV c v
  let l (i : Fin 4) (z : Bit) := (litV (slots v i) z).val
  let q (t : Fin 8) := (room v t).val
  have lv (i z) : l i z = 2*eid (slots v i)+z.val := rfl
  have qv (t) : q t = offset k + 8*v.val+t.val := rfl
  have ll (i z) : l i z < offset k := code_left_lt _ _
  have dl (i z) : l i z / 2 = incN k v.val i.val := by rw [lv,← eid_slots hk]; omega
  have ml (i z) : l i z % 2 = z.val := by rw [lv]; omega
  have ql (t) : offset k ≤ q t := by rw [qv]; omega
  have dq (t) : (q t-offset k)/8 = v.val := by rw [qv]; omega
  have m4 (t) : (q t-offset k)/4 % 2 = t.val/4 % 2 := by rw [qv]; omega
  have m2 (t) : (q t-offset k)/2 % 2 = t.val/2 % 2 := by rw [qv]; omega
  have m1 (t) : (q t-offset k) % 2 = t.val % 2 := by rw [qv]; omega
  let cross (a b : ℕ) := a < offset k ∧ offset k ≤ b ∧ (b-offset k)/8 < k*k ∧
    ((incN k ((b-offset k)/8) (2*((b-offset k)/4 % 2)) = a/2 ∧ a % 2=(b-offset k)/2 % 2) ∨
    (incN k ((b-offset k)/8) (2*((b-offset k)/4 % 2)+1) = a/2 ∧ a % 2=(b-offset k) % 2))
  have mixed : ∀ d : Bit, ∀ i z t, (localG d.val (pairAt i z) (innerAt t) = true ∨
      localG d.val (innerAt t) (pairAt i z) = true) →
      (i.val = 2*(t.val/4 % 2) ∧ z.val=t.val/2 % 2) ∨
      (i.val = 2*(t.val/4 % 2)+1 ∧ z.val=t.val % 2) := by decide
  have cr (i z t) (he : localG d.val (pairAt i z) (innerAt t) = true ∨
      localG d.val (innerAt t) (pairAt i z) = true) : cross (l i z) (q t) := by
    refine ⟨ll _ _,ql _,by rw [dq]; exact v.isLt,?_⟩
    rw [dq,m4,dl,ml,m2,m1]
    rcases mixed d _ _ _ he with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact Or.inl ⟨congrArg _ ha.symm,hb⟩
    · exact Or.inr ⟨congrArg _ ha.symm,hb⟩
  rcases small_cases x with ⟨i,z,rfl⟩ | ⟨t,rfl⟩ <;>
    rcases small_cases y with ⟨j,b,rfl⟩ | ⟨w,rfl⟩
  · have pairs : ∀ d : Bit, ∀ i z j b, localG d.val (pairAt i z) (pairAt j b) = true →
        i=j ∧ z≠b := by decide
    obtain ⟨rfl,hn⟩ := pairs _ _ _ _ _ h
    rw [place_lit,place_lit]
    refine Or.inl ⟨ll _ _,ll _ _,(dl i z).trans (dl i b).symm,?_⟩
    intro eqn
    exact hn (Fin.ext ((ml i z).symm.trans ((congrArg (·%2) eqn).trans (ml i b))))
  · rw [place_lit,place_inner]
    exact Or.inr (Or.inl (cr _ _ _ (Or.inl h)))
  · rw [place_inner,place_lit]
    exact Or.inr (Or.inr (Or.inl (cr _ _ _ (Or.inr h))))
  · rw [place_inner,place_inner]
    refine Or.inr (Or.inr (Or.inr ⟨ql _,ql _,(dq t).trans (dq w).symm,by rw [dq]; exact v.isLt,?_⟩))
    change inner (c ((q t-offset k)/8)) (q t-offset k) (q w-offset k)
    rw [dq]
    have fact : ∀ d : Bit, ∀ t w, localG d.val (innerAt t) (innerAt w) = true →
        inner d.val t.val w.val := by decide
    have sub := fact _ _ _ h
    simp only [inner,m4,m2,m1]
    change inner (c v.val % 2) t.val w.val at sub
    unfold inner at sub
    omega

def Indexed (F : ℕ → Line n) (i : ℕ) := Base (F i) ∨
  (∃ j k, j < i ∧ k < i ∧ ∃ a b, F j = edge (F i) a b ∧ F k = merge (F i) a b) ∨
  ∃ j, j < i ∧ MapTo (F j) (F i)

theorem indexSeq {db : Hist n} (ok : Valid [] db) :
    ∃ F : ℕ → Line n, (∀ i < db.length, Indexed F i) ∧
      ∀ t ∈ db, ∃ i, i < db.length ∧ F i = t := by
  induction db with
  | nil => exact ⟨fun _ => plain (fun _ _ => false),by simp,by simp⟩
  | cons s db ih =>
    obtain ⟨F,hF,hm⟩ := ih ok.2
    let K (i : ℕ) := if i < db.length then F i else s
    have old (i) (hi : i < db.length) : K i = F i := ite_eq_left hi
    have cur : K db.length = s := by simp [K]
    refine ⟨K,?_,?_⟩
    · intro i hi
      simp only [List.length_cons] at hi
      rcases Nat.lt_or_eq_of_le (by omega : i ≤ db.length) with ho | rfl
      · unfold Indexed; rw [old i ho]
        rcases hF i ho with hb | ⟨j,k,hj,hk,a,b,h₁,h₂⟩ | ⟨j,hj,map⟩
        · exact Or.inl hb
        · exact Or.inr (Or.inl ⟨j,k,hj,hk,a,b,(old _ (by omega)).trans h₁,(old _ (by omega)).trans h₂⟩)
        · exact Or.inr (Or.inr ⟨j,hj,old j (by omega) ▸ map⟩)
      · unfold Indexed; rw [cur]
        have find {v} (hv : v ∈ db++[]) : ∃ j, j < db.length ∧ K j = v := by
          obtain ⟨j,hj,h⟩ := hm v (by simpa using hv)
          exact ⟨j,hj,(old j hj).trans h⟩
        rcases ok.1 with h | ⟨t,ht,map⟩ | ⟨a,b,ha,hb⟩
        · exact Or.inl h
        · obtain ⟨j,hj,he⟩ := find ht
          exact Or.inr (Or.inr ⟨j,hj,he ▸ map⟩)
        · obtain ⟨j,hj,he⟩ := find ha
          obtain ⟨k,hk,hf⟩ := find hb
          exact Or.inr (Or.inl ⟨j,k,hj,hk,a,b,he,hf⟩)
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact ⟨db.length,by simp,cur⟩
      · obtain ⟨j,hj,he⟩ := hm _ ht
        exact ⟨j,by simp; omega,(old j hj).trans he⟩

theorem charge_odd {k} {c : ℕ → ℕ}
    (odd : ((Finset.range (k*k)).filter (fun v => c v % 2=1)).card % 2 = 1) :
    ∑ v : Site k, chargeV c v = 1 := by
  have ch (v : Site k) : chargeV c v = (if c v.val % 2=1 then 1 else 0) := by
    split <;> apply Fin.ext <;> dsimp [chargeV] <;> omega
  simp_rw [ch]
  rw [Fin.sum_univ_eq_sum_range (fun v => if c v % 2=1 then (1 : Bit) else 0)]
  rw [← Finset.sum_filter, Finset.sum_const]
  let t := ((Finset.range (k*k)).filter (fun v => c v % 2=1)).card
  change t • (1 : Fin 2) = 1
  have eqn : t = 2*(t/2)+1 := by change t % 2=1 at odd; omega
  conv_lhs => rw [eqn,add_nsmul,mul_nsmul]
  simp [show (2 : ℕ) • (1 : Fin 2) = 0 by decide]

theorem gridProof {k} [NeZero k] (hk : 2 ≤ k) (c : ℕ → ℕ)
    (odd : ((Finset.range (k*k)).filter (fun v => c v % 2=1)).card % 2 = 1) :
    ∃ (len : ℕ) (F : ℕ → Line (sizeK k)), 0 < len ∧ len ≤ 25*k^2+3129 ∧
    (∀ u v, tab (F (len-1)) u v = true ↔ Raw k c u.val v.val) ∧ part (F (len-1)) = id ∧
    ∀ i < len, Indexed F i := by
  classical
  let G := graphK (chargeV c : Site k → Bit)
  let T : Line (sizeK k) := plain (fun x y => decide (Raw k c x.val y.val))
  let root : GridE k := ((0,0),1)
  have tail0 : (tailV root).val = 0 := by simp [tailV,root,finProdFinEquiv]
  have low : lowV root = tailV root := min_eq_left (by change (tailV root).val ≤ _; rw [tail0]; omega)
  have off : gridPar (lowV root) ≠ root := by
    rw [low]; simp [gridPar,tailV,root,show 1 < k by omega]
  have top (e : GridE k) : lowV e ≠ lastV := by
    have hl := grid_lt hk e
    have hh := (highV e).isLt
    intro h
    rw [h] at hl
    change k*k-1 < (highV e).val at hl
    omega
  have layout (v : Site k) (x y) (he : localG (chargeV c v).val x y = true) :
      G (place v x) (place v y) = true := decide_eq_true ⟨v,x,y,he,rfl,rfl⟩
  have card : Fintype.card (GridE k) = k*k*2 := by simp [GridE,Bit]
  have proof : Prove [] (25*k^2+3129) T := by
    apply bindB (library_build (n := sizeK k) (by dsimp [sizeK,offset]; nlinarith)) (l := 9*(Fintype.card (GridE k)-1)+1+1)
    · intro d lib
      obtain ⟨bits,hzero,phase⟩ := topology slots lowV highV lastV gridPar root (chargeV c)
        (low ▸ tail0) off (grid_lt hk) top (grid_parent hk) (grid_back hk)
        (grid_inj hk) grid_ends (charge_odd odd) (actionK _) place_lit layout lib
      apply bindB phase _ le_rfl
      intro es hs
      apply storeLine (Or.inr (Or.inl ⟨_,hs,?_⟩))
      apply canon_map id
      · intro e he z
        obtain rfl := Finset.mem_singleton.mp he
        simp only [hzero,zero_add]
      · intro x y he
        have h' : ∃ v i j, localG (chargeV c v).val i j = true ∧ place v i = x ∧ place v j = y :=
          of_decide_eq_true he
        obtain ⟨v,i,j,h,rfl,rfl⟩ := h'
        exact ⟨_,_,rfl,rfl,decide_eq_true (raw_layout hk c v i j h)⟩
    · rw [card,pow_two]
      omega
  obtain ⟨db,ok,bound,hT⟩ := proof
  obtain ⟨F,hF,find⟩ := indexSeq ok
  obtain ⟨i,hi,he⟩ := find T (by simpa using hT)
  refine ⟨i+1,F,by omega,by omega,?_,?_,fun j hj => hF _ (by omega)⟩
  · simp only [Nat.add_sub_cancel,he,T,plain,tab,decide_eq_true_eq,implies_true]
  · simp only [Nat.add_sub_cancel,he]; rfl

end PEqualNP.Outside.L_lib_25551

theorem PEqualNP.Outside.L_lib_25551 : ∀ (k : ℕ) (c : ℕ → ℕ), 2 ≤ k →
  ((Finset.range (k * k)).filter (fun v => c v % 2 = 1)).card % 2 = 1 →
  let nb := k * k
  let ne := 2 * k * k
  let inc : ℕ → ℕ → ℕ := fun v s => if s = 0 then 2 * v else if s = 1 then 2 * v + 1 else if s = 2 then 2 * (((v / k + k - 1) % k) * k + v % k) + 1 else 2 * ((v / k) * k + (v % k + k - 1) % k)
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
    0 < len ∧ len ≤ 25 * k ^ 2 + 3129 ∧ (∀ (i : ℕ) (u : Fin n), p i (p i u) = p i u) ∧
    (∀ u v : Fin n, D (len - 1) u v = true ↔ A c u.val v.val) ∧ p (len - 1) = (fun u => u) ∧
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
  intro k c hk odd nb ne inc L A n
  obtain ⟨len,F,hl,hb,last,ident,valid⟩ := @L_lib_25551.gridProof k ⟨by omega⟩ hk c odd
  refine ⟨len,fun i => L_lib_25551.tab (F i),fun i => L_lib_25551.part (F i),hl,hb,
    fun i => (F i).2.property,last,ident,?_⟩
  intro i hi
  rcases valid i hi with base | ⟨j,t,hj,ht,a,b,he,hm⟩ | ⟨j,hj,ψ,hp,hd⟩
  · exact Or.inl base
  · have pj := congrArg L_lib_25551.part he
    have dj := congrArg L_lib_25551.tab he
    have dt := congrArg L_lib_25551.tab hm
    have pt := congrArg L_lib_25551.part hm
    exact Or.inr (Or.inl ⟨j,t,hj,ht,a,b,pj,dj,dt,pt⟩)
  · exact Or.inr (Or.inr ⟨j,hj,ψ,hp,hd⟩)
