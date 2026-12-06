import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25554

abbrev V (n : ℕ) := Fin n
abbrev Clause (n : ℕ) := Finset (Sym2 (V n) × Bool)
abbrev Table (n : ℕ) := V n → V n → Bool
abbrev MapV (n : ℕ) := V n → V n
abbrev State (n : ℕ) := Table n × MapV n

variable {n : ℕ}

def Base (s : State n) := ∃ f : Fin 4 → V n, ∀ x y, x ≠ y →
  ∃ u v, s.2 u = f x ∧ s.2 v = f y ∧ s.1 u v = true

def Weak (s t : State n) := (∃ q : MapV n, t.2 = fun u => q (s.2 u)) ∧
  ∀ u v, s.1 u v = true → t.1 u v = true

def apart (s : State n) (a b : V n) : State n :=
  (fun u v => if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then true else s.1 u v, s.2)

def same (s : State n) (a b : V n) : State n :=
  (s.1, fun u => if s.2 u = s.2 b then s.2 a else s.2 u)

def Valid (F : ℕ → State n) (i : ℕ) :=
  Base (F i) ∨ (∃ j k, j < i ∧ k < i ∧ ∃ a b,
    F j = apart (F i) a b ∧ F k = same (F i) a b) ∨
    ∃ j, j < i ∧ Weak (F j) (F i)

def Ax (adj : Table n) (C : Clause n) :=
    (∃ a b c : Fin n, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      C = {(s(a, b), false), (s(b, c), false), (s(a, c), true)}) ∨
    (∃ f : Fin 4 → Fin n, Function.Injective f ∧
      C = Finset.image (fun xy : Fin 4 × Fin 4 => (s(f xy.1, f xy.2), true))
        ((Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun xy => xy.1 < xy.2))) ∨
    (∃ u v : Fin n, adj u v = true ∧ C = {(s(u, v), false)})

def Refut (adj : Table n) (S : ℕ) :=
    ∃ R : ℕ → Clause n, 0 < S ∧ R (S - 1) = ∅ ∧
      ∀ j, j < S → ∃ (C1 C2 : Clause n) (x : Sym2 (Fin n)),
        (Ax adj C1 ∨ ∃ j1, j1 < j ∧ R j1 = C1) ∧ (Ax adj C2 ∨ ∃ j2, j2 < j ∧ R j2 = C2) ∧
        (x, true) ∈ C1 ∧ (x, false) ∈ C2 ∧ R j = C1.erase (x, true) ∪ C2.erase (x, false)

def GoalD (adj : Table n) (L : ℕ) := ∃ F : ℕ → State n, 0 < L ∧
  F (L-1) = (adj, id) ∧ ∀ i < L, Valid F i

def Rel (C : Clause n) (u v : V n) := Relation.EqvGen (fun x y => (s(x,y), false) ∈ C) u v

noncomputable def rep (C : Clause n) (u : V n) : V n :=
  Classical.choose (show ∃ v : V n, Rel C v = Rel C u from ⟨u,rfl⟩)

theorem rep_spec (C : Clause n) (u : V n) : Rel C (rep C u) = Rel C u :=
  Classical.choose_spec (show ∃ v : V n, Rel C v = Rel C u from ⟨u,rfl⟩)

theorem rep_eq {C : Clause n} {u v : V n} : rep C u = rep C v ↔ Rel C u v := by
  constructor
  · intro h
    have g := (rep_spec C u).symm.trans ((congrArg (Rel C) h).trans (rep_spec C v))
    exact Eq.mp (congrFun g.symm v) (.refl v)
  · intro h
    have g : Rel C u = Rel C v := by
      funext w
      exact propext ⟨(Relation.EqvGen.trans _ _ _ (.symm _ _ h) ·),
        (Relation.EqvGen.trans _ _ _ h ·)⟩
    unfold rep
    congr 1
    rw [g]

noncomputable def state (adj : Table n) (C : Clause n) : State n :=
  (fun u v => decide (adj u v = true ∨ (s(u,v), true) ∈ C), rep C)

def Holds (adj : Table n) (C : Clause n) (s : State n) :=
  (∀ u v, adj u v = true → s.1 u v = true) ∧
  (∀ u v, (s(u,v),true) ∈ C → s.1 u v = true) ∧
  (∀ u v, (s(u,v),false) ∈ C → s.2 u = s.2 v)

theorem state_holds (adj : Table n) (C : Clause n) : Holds adj C (state adj C) :=
  ⟨fun _ _ h => decide_eq_true (Or.inl h), fun _ _ h => decide_eq_true (Or.inr h),
   fun u v h => rep_eq.mpr (.rel u v h)⟩

theorem factor {p t : MapV n} (h : ∀ x y, p x = p y → t x = t y) :
    ∃ q : MapV n, t = fun u => q (p u) := by
  classical
  refine ⟨fun z => if e : ∃ v, p v = z then t e.choose else z, ?_⟩
  funext u
  have e : ∃ v, p v = p u := ⟨u,rfl⟩
  simpa only [dite_eq_left e] using h u e.choose e.choose_spec.symm

theorem from_holds {adj : Table n} {C : Clause n} {s} (h : Holds adj C s) :
    Weak (state adj C) s := by
  refine ⟨factor ?_, ?_⟩
  · intro x y he
    have rel := rep_eq.mp he
    clear he
    induction rel with
    | rel a b hab => exact h.2.2 a b hab
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ij => exact ih.trans ij
  · intro x y hh
    exact (of_decide_eq_true hh).elim (h.1 x y) (h.2.1 x y)

theorem base_loop {s : State n} {a b} (he : s.2 a = s.2 b) (hd : s.1 a b = true) : Base s :=
  ⟨fun _ => s.2 b, fun _ _ _ => ⟨a,b,he,rfl,hd⟩⟩

theorem base_of_ax {adj : Table n} {C : Clause n} {s : State n} (h : Holds adj C s)
    (ha : Ax adj C) : Base s := by
  rcases ha with ⟨a,b,c,_,_,_,rfl⟩ | ⟨f,_,rfl⟩ | ⟨u,v,he,rfl⟩
  · exact base_loop ((h.2.2 a b (by simp)).trans (h.2.2 b c (by simp)))
      (h.2.1 a c (by simp))
  · refine ⟨s.2 ∘ f, fun x y hxy => ⟨f x, f y, rfl, rfl, h.2.1 _ _ ?_⟩⟩
    rcases lt_or_gt_of_ne hxy with hlt | hlt
    · exact Finset.mem_image.mpr ⟨(x,y), by simpa using hlt, rfl⟩
    · exact Finset.mem_image.mpr ⟨(y,x), by simpa using hlt, by simp [Sym2.eq_swap]⟩
  · exact base_loop (h.2.2 u v (by simp)) (h.1 u v he)

theorem branches {adj : Table n} {C A B : Clause n} {a b : V n}
    (eqn : C = A.erase (s(a,b),true) ∪ B.erase (s(a,b),false)) :
    Holds adj A (apart (state adj C) a b) ∧ Holds adj B (same (state adj C) a b) := by
  have h := state_holds adj C
  have leftMem {l} (hl : l ∈ A) (hn : l ≠ (s(a,b),true)) : l ∈ C :=
    eqn ▸ Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hn,hl⟩)
  have rightMem {l} (hl : l ∈ B) (hn : l ≠ (s(a,b),false)) : l ∈ C :=
    eqn ▸ Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hn,hl⟩)
  have keep {u v} (ht : (state adj C).1 u v = true) :
      (apart (state adj C) a b).1 u v = true := by simp [apart, ht]
  refine ⟨⟨fun u v he => keep (h.1 u v he), ?_, fun u v hl =>
    h.2.2 u v (leftMem hl (by simp))⟩, ⟨h.1, fun u v hl =>
    h.2.1 u v (rightMem hl (by simp)), ?_⟩⟩
  · intro u v hl
    by_cases e : s(u,v) = s(a,b)
    · exact ite_eq_left (Sym2.eq_iff.mp e)
    · exact keep (h.2.1 u v (leftMem hl (by simp [e])))
  · intro u v hl
    by_cases e : s(u,v) = s(a,b)
    · rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [same]
    · have hv := h.2.2 u v (rightMem hl (by simp [e]))
      simp only [same, hv]

theorem valid_congr {F G : ℕ → State n} {i} (hg : ∀ t ≤ i, G t = F t)
    (h : Valid F i) : Valid G i := by
  unfold Valid at *
  rw [hg i le_rfl]
  rcases h with h | ⟨j,k,hj,hk,a,b,h₁,h₂⟩ | ⟨j,hj,hw⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨j,k,hj,hk,a,b,(hg j hj.le).trans h₁,(hg k hk.le).trans h₂⟩)
  · exact Or.inr (Or.inr ⟨j,hj,hg j hj.le ▸ hw⟩)

theorem simulate {adj : Table n} {S} (hr : Refut adj S) :
    ∃ L, L ≤ 3*S+1 ∧ GoalD adj L := by
  classical
  obtain ⟨R,hS,hLast,lines⟩ := hr
  have build (k : ℕ) (hk : k ≤ S) : ∃ F : ℕ → State n,
      (∀ i < 3*k, Valid F i) ∧ ∀ j < k, F (3*j+2) = state adj (R j) := by
    induction k with
    | zero => exact ⟨fun _ => (adj,id), by simp, by simp⟩
    | succ k ih =>
      obtain ⟨F,hF,hmap⟩ := ih (by omega)
      obtain ⟨A,B,x,hA,hB,_,_,eqn⟩ := lines k (by omega)
      induction x using Sym2.inductionOn with
      | _ a b =>
        let s := state adj (R k)
        let G (i : ℕ) := if i < 3*k then F i else if i = 3*k then apart s a b
          else if i = 3*k+1 then same s a b else s
        have old (i) (hi : i < 3*k) : G i = F i := ite_eq_left hi
        have g₀ : G (3*k) = apart s a b := by simp [G]
        have g₁ : G (3*k+1) = same s a b := by simp [G]
        have g₂ : G (3*k+2) = s := by simp [G]
        obtain ⟨l,r⟩ := branches eqn
        have prem {i C} (hi : 3*k ≤ i) (hh : Holds adj C (G i))
            (hC : Ax adj C ∨ ∃ j, j < k ∧ R j = C) : Valid G i := by
          rcases hC with ha | ⟨j,hj,rfl⟩
          · exact Or.inl (base_of_ax hh ha)
          · apply Or.inr ∘ Or.inr
            refine ⟨3*j+2,by omega,?_⟩
            rw [old _ (by omega),hmap _ hj]
            exact from_holds hh
        refine ⟨G, ?_, ?_⟩
        · intro i hi
          by_cases ho : i < 3*k
          · exact valid_congr (fun t ht => old t (by omega)) (hF i ho)
          rcases (show i = 3*k ∨ i = 3*k+1 ∨ i = 3*k+2 by omega) with e | e | e <;> subst i
          · exact prem (by omega) (g₀.symm ▸ l) hA
          · exact prem (by omega) (g₁.symm ▸ r) hB
          · exact Or.inr (Or.inl ⟨3*k,3*k+1,by omega,by omega,a,b,g₂.symm ▸ g₀,g₂.symm ▸ g₁⟩)
        · intro j hj
          by_cases he : j = k
          · exact he ▸ g₂
          · exact (old _ (by omega)).trans (hmap _ (by omega))
  obtain ⟨F,hF,hmap⟩ := build S le_rfl
  let G (i : ℕ) := if i < 3*S then F i else (adj,id)
  have old (i) (hi : i < 3*S) : G i = F i := ite_eq_left hi
  have last : G (3*S) = (adj,id) := by simp [G]
  refine ⟨3*S+1,le_rfl,G,by omega,by simpa using last,?_⟩
  intro i hi
  by_cases ho : i < 3*S
  · exact valid_congr (fun t ht => old t (by omega)) (hF i ho)
  have e : i = 3*S := by omega
  subst i
  refine Or.inr (Or.inr ⟨3*(S-1)+2,by omega,?_⟩)
  rw [last,old _ (by omega),hmap _ (by omega),hLast]
  apply from_holds
  exact ⟨fun _ _ h => h, by simp, by simp⟩


abbrev Lit (n : ℕ) := Sym2 (V n) × Bool
abbrev Ctx (n : ℕ) := Set (Lit n)
abbrev Hist (n : ℕ) := List (Clause n)

def Available (adj : Table n) (db : Hist n) (C : Clause n) := Ax adj C ∨ C ∈ db

def Step (adj : Table n) (db : Hist n) (C : Clause n) :=
  ∃ A B x, Available adj db A ∧ Available adj db B ∧ (x,true) ∈ A ∧ (x,false) ∈ B ∧
    C = A.erase (x,true) ∪ B.erase (x,false)

def Steps (adj : Table n) (db : Hist n) : Hist n → Prop
  | [] => True
  | C :: tail => Step adj (tail ++ db) C ∧ Steps adj db tail

theorem steps_join {adj : Table n} {db a b : Hist n} (ha : Steps adj db a)
    (hb : Steps adj (a ++ db) b) : Steps adj db (b ++ a) := by
  induction b with
  | nil => exact ha
  | cons C b ih => exact ⟨by simpa using hb.1, ih hb.2⟩

def Bad (adj : Table n) (db : Hist n) (g : Ctx n) :=
  (∃ x, (x,true) ∈ g ∧ (x,false) ∈ g) ∨ ∃ C, Available adj db C ∧ ↑C ⊆ g

theorem Bad.mono {adj : Table n} {db : Hist n} {g h : Ctx n} (bad : Bad adj db g)
    (sub : g ⊆ h) : Bad adj db h := by
  rcases bad with ⟨x,hp,hn⟩ | ⟨C,ha,hc⟩
  · exact Or.inl ⟨x,sub hp,sub hn⟩
  · exact Or.inr ⟨C,ha,hc.trans sub⟩

theorem Bad.later {adj : Table n} {db : Hist n} {g : Ctx n} (bad : Bad adj db g)
    (more : Hist n) : Bad adj (more ++ db) g := by
  rcases bad with h | ⟨C,ha,hc⟩
  · exact Or.inl h
  · exact Or.inr ⟨C,ha.imp_right (List.mem_append_right _),hc⟩

def Build (adj : Table n) (db : Hist n) (k : ℕ) (Q : Hist n → Prop) :=
  ∃ a : Hist n, Steps adj db a ∧ a.length ≤ k ∧ Q (a ++ db)

theorem pureB {adj : Table n} {db : Hist n} {Q : Hist n → Prop} {k} (h : Q db) :
    Build adj db k Q := ⟨[],trivial,Nat.zero_le _,h⟩

theorem bindB {adj : Table n} {db : Hist n} {k l t} {P Q : Hist n → Prop}
    (first : Build adj db k P) (next : ∀ a, P (a ++ db) → Build adj (a ++ db) l Q)
    (bound : k+l ≤ t) : Build adj db t Q := by
  obtain ⟨a,ha,ka,hp⟩ := first
  obtain ⟨b,hb,kb,hq⟩ := next a hp
  refine ⟨b++a,steps_join ha hb,by simp; omega,by simpa using hq⟩

abbrev Prove (adj : Table n) (db : Hist n) (k : ℕ) (g : Ctx n) :=
  Build adj db k (fun d => Bad adj d g)

theorem cut {adj : Table n} {db : Hist n} {g : Ctx n} {x : Sym2 (V n)}
    (pos : Bad adj db (insert (x,true) g)) (neg : Bad adj db (insert (x,false) g)) :
    Prove adj db 1 g := by
  classical
  by_cases hp : (x,true) ∈ g
  · exact pureB (pos.mono (Set.insert_subset hp (fun _ h => h)))
  by_cases hn : (x,false) ∈ g
  · exact pureB (neg.mono (Set.insert_subset hn (fun _ h => h)))
  rcases pos with ⟨y,pt,pf⟩ | ⟨A,ha,sa⟩
  · simp only [Set.mem_insert_iff, Prod.mk.injEq, Bool.false_eq_true, and_false,
      false_or, and_true] at pt pf
    rcases pt with rfl | ht
    · exact (hn pf).elim
    · exact pureB (Or.inl ⟨y,ht,pf⟩)
  rcases neg with ⟨y,pt,pf⟩ | ⟨B,hb,sb⟩
  · simp only [Set.mem_insert_iff, Prod.mk.injEq, Bool.true_eq_false, and_false,
      false_or, and_true] at pt pf
    rcases pf with rfl | hf
    · exact (hp pt).elim
    · exact pureB (Or.inl ⟨y,pt,hf⟩)
  by_cases hA : (x,true) ∈ A
  · by_cases hB : (x,false) ∈ B
    · let C := A.erase (x,true) ∪ B.erase (x,false)
      refine ⟨[C],⟨⟨A,B,x,ha,hb,hA,hB,rfl⟩,trivial⟩,by simp,Or.inr ⟨C,Or.inr (by simp),?_⟩⟩
      intro z hz
      rcases Finset.mem_union.mp hz with h | h
      · obtain ⟨hne,hm⟩ := Finset.mem_erase.mp h
        exact (sa hm).resolve_left hne
      · obtain ⟨hne,hm⟩ := Finset.mem_erase.mp h
        exact (sb hm).resolve_left hne
    · exact pureB (Or.inr ⟨B,hb,fun z hz => (sb hz).resolve_left (fun he => hB (he ▸ hz))⟩)
  · exact pureB (Or.inr ⟨A,ha,fun z hz => (sa hz).resolve_left (fun he => hA (he ▸ hz))⟩)

def env (s : State n) : Ctx n := {l |
  ∃ u v, l.1 = s(u,v) ∧ if l.2 then s.1 u v = true else s.2 u = s.2 v}

theorem eqLit {s : State n} {u v} (h : s.2 u = s.2 v) : (s(u,v),false) ∈ (env s : Ctx n) :=
  ⟨u,v,rfl,h⟩

theorem neLit {s : State n} {u v} (h : s.1 u v = true) : (s(u,v),true) ∈ (env s : Ctx n) :=
  ⟨u,v,rfl,h⟩

theorem tri {adj : Table n} {db : Hist n} {g : Ctx n} {a b c : V n}
    (ab : (s(a,b),false) ∈ g) (bc : (s(b,c),false) ∈ g) (ac : (s(a,c),true) ∈ g)
    (diag : (s(a,a),false) ∈ g) : Bad adj db g := by
  by_cases h : a = b
  · subst b
    exact Or.inl ⟨_,ac,bc⟩
  by_cases j : b = c
  · subst c
    exact Or.inl ⟨_,ac,ab⟩
  by_cases k : a = c
  · subst c
    exact Or.inl ⟨_,ac,diag⟩
  refine Or.inr ⟨_,Or.inl (Or.inl ⟨a,b,c,h,j,k,rfl⟩),?_⟩
  intro z hz
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl <;> assumption

theorem symLit {g : Ctx n} {a b : V n} {v : Bool} (h : (s(a,b),v) ∈ g) :
    (s(b,a),v) ∈ g := by rwa [Sym2.eq_swap]

theorem stripMany {ι : Type} [DecidableEq ι] {adj : Table n} {g : Ctx n}
    (T : Finset ι) (mark : ι → Lit n) (k : ℕ)
    (strip : ∀ i ∈ T, ∀ (db : Hist n) (h : Ctx n), g ⊆ h →
      Bad adj db (insert (mark i) h) → Prove adj db k h)
    (db : Hist n) (bad : Bad adj db (g ∪ mark '' (↑T : Set ι))) :
    Prove adj db (T.card*k) g := by
  induction T using Finset.induction_on generalizing db with
  | empty => exact pureB (by simpa using bad)
  | insert i T hi ih =>
    let h := g ∪ mark '' (↑T : Set ι)
    have hb : Bad adj db (insert (mark i) h) := by
      apply bad.mono
      intro z hz
      rcases hz with hz | ⟨j,hj,rfl⟩
      · exact Or.inr (Or.inl hz)
      · rcases Finset.mem_insert.mp hj with rfl | hj
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨j,hj,rfl⟩)
    apply bindB (strip i (Finset.mem_insert_self _ _) db h Set.subset_union_left hb)
    · intro a hh
      exact ih (fun j hj => strip j (Finset.mem_insert_of_mem hj)) _ hh
    · rw [Finset.card_insert_of_notMem hi,Nat.add_mul]
      omega

theorem shiftPos {adj : Table n} {db : Hist n} {g : Ctx n} {a b c : V n}
    (bad : Bad adj db (insert (s(a,b),true) g)) (ca : (s(c,a),false) ∈ g)
    (cb : (s(c,b),true) ∈ g) (cc : (s(c,c),false) ∈ g) : Prove adj db 1 g :=
  cut bad (tri (Set.mem_insert_of_mem _ ca) (Set.mem_insert _ _)
    (Set.mem_insert_of_mem _ cb) (Set.mem_insert_of_mem _ cc))

theorem base_prove {adj : Table n} {db : Hist n} {s : State n} (base : Base s) :
    Prove adj db 12 (env s) := by
  classical
  obtain ⟨f,hf⟩ := base
  have pre (x : Fin 4) : ∃ a, s.2 a = f x := by
    have hn : x ≠ x+1 := by omega
    obtain ⟨u,_,hu,_,_⟩ := hf x (x+1) hn
    exact ⟨u,hu⟩
  choose r hr using pre
  let T := (Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun z => z.1 < z.2)
  let mark (z : Fin 4 × Fin 4) : Lit n := (s(r z.1,r z.2),true)
  by_cases inj : Function.Injective r
  · have card : T.card = 6 := by decide
    have bad : Bad adj db (env s ∪ mark '' (↑T : Set _)) :=
      Or.inr ⟨T.image mark,Or.inl (Or.inr (Or.inl ⟨r,inj,rfl⟩)), fun _ hz =>
        Or.inr (Finset.mem_image.mp hz)⟩
    have go := stripMany T mark 2 (adj := adj) (g := env s)
    rw [card] at go
    apply go _ db bad
    intro z hz d g sub hb
    have hlt : z.1 < z.2 := (Finset.mem_filter.mp hz).2
    obtain ⟨u,v,hu,hv,hd⟩ := hf _ _ hlt.ne
    let key : Lit n := (s(u,r z.2),true)
    have first : Prove adj d 1 (insert key g) := by
      apply shiftPos (a := r z.1) (b := r z.2) (c := u)
      · exact hb.mono (Set.insert_subset_insert (Set.subset_insert _ _))
      · exact Or.inr (sub (eqLit (hu.trans (hr _).symm)))
      · exact Or.inl rfl
      · exact Or.inr (sub (eqLit (s := s) (u := u) rfl))
    apply bindB first _ (by decide : 1+1 ≤ 2)
    intro ds hs
    apply shiftPos (a := r z.2) (b := u) (c := v)
    · simpa only [key, Sym2.eq_swap (a := u) (b := r z.2)] using hs
    · exact sub (eqLit (hv.trans (hr _).symm))
    · exact symLit (sub (neLit hd))
    · exact sub (eqLit (s := s) (u := v) rfl)
  · obtain ⟨x,y,he,hne⟩ : ∃ x y, r x = r y ∧ x ≠ y := by
      simpa [Function.Injective] using inj
    obtain ⟨u,v,hu,hv,hd⟩ := hf x y hne
    have eqv : s.2 u = s.2 v := by rw [hu,hv,← hr,← hr,he]
    exact pureB (Or.inl ⟨_,neLit hd,eqLit eqv⟩)

theorem weak_env {s t : State n} (hw : Weak s t) : env s ⊆ env t := by
  obtain ⟨⟨q,hq⟩,hd⟩ := hw
  rintro ⟨x,v⟩ ⟨a,b,rfl,hh⟩
  cases v with
  | false => exact eqLit (by simpa only [hq] using congrArg q hh)
  | true => exact neLit (hd a b hh)

theorem apart_env {s : State n} {a b} : env (apart s a b) ⊆ insert (s(a,b),true) (env s) := by
  rintro ⟨x,v⟩ ⟨u,w,rfl,hh⟩
  cases v with
  | false => exact Or.inr (eqLit hh)
  | true =>
    change (if (u = a ∧ w = b) ∨ (u = b ∧ w = a) then true else s.1 u w) = true at hh
    split at hh
    · rename_i h
      exact Or.inl (Prod.ext (Sym2.eq_iff.mpr h) rfl)
    · exact Or.inr (neLit hh)

def fiber (s : State n) (a : V n) := Finset.univ.filter (fun u => s.2 u = s.2 a)

theorem cross_bound {s : State n} {a b} (hne : s.2 a ≠ s.2 b) :
    ((fiber s a) ×ˢ (fiber s b)).card * 2 ≤ n^2/2 := by
  have dis : Disjoint (fiber s a) (fiber s b) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact hne ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)
  have h := Finset.card_le_univ ((fiber s a) ∪ (fiber s b))
  rw [Finset.card_union_of_disjoint dis] at h
  change _ ≤ Fintype.card (Fin n) at h
  rw [Fintype.card_fin] at h
  have sq := Nat.pow_le_pow_left h 2
  rw [Finset.card_product, Nat.le_div_iff_mul_le (by decide : 0 < 2)]
  zify at sq ⊢
  nlinarith [sq_nonneg (((fiber s a).card : ℤ) - (fiber s b).card)]

def crossLit (z : V n × V n) : Lit n := (s(z.1,z.2),false)

theorem same_env {s : State n} {a b} :
    env (same s a b) ⊆ env s ∪ crossLit '' (↑(fiber s a ×ˢ fiber s b) : Set _) := by
  rintro ⟨x,v⟩ ⟨u,w,rfl,hh⟩
  cases v with
  | true => exact Or.inl (neLit hh)
  | false =>
    change (if s.2 u = s.2 b then s.2 a else s.2 u) =
      (if s.2 w = s.2 b then s.2 a else s.2 w) at hh
    split_ifs at hh with hu hw hw
    · exact Or.inl (eqLit (hu.trans hw.symm))
    · exact Or.inr ⟨(w,u),by simp [fiber,hh,hu],Prod.ext Sym2.eq_swap rfl⟩
    · exact Or.inr ⟨(u,w),by simp [fiber,hh,hw],rfl⟩
    · exact Or.inl (eqLit hh)

theorem split_prove {adj : Table n} {db : Hist n} {s : State n} {a b}
    (pa : Bad adj db (env (apart s a b))) (pb : Bad adj db (env (same s a b))) :
    Prove adj db (n^2/2+12) (env s) := by
  by_cases he : s.2 a = s.2 b
  · have h : same s a b = s := by
      refine Prod.ext ?_ ?_
      · rfl
      funext u
      change (if s.2 u = s.2 b then s.2 a else s.2 u) = s.2 u
      split <;> grind
    exact pureB (h ▸ pb)
  let g := insert (s(a,b),false) (env s)
  let T := fiber s a ×ˢ fiber s b
  have hb : Bad adj db (g ∪ crossLit '' (↑T : Set _)) :=
    (pb.mono same_env).mono (Set.union_subset_union_left _ (Set.subset_insert _ _))
  have doneNeg : Prove adj db (T.card*2) g := by
    apply stripMany T crossLit 2 _ db hb
    intro z hz d h sub bad
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hz
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    have inside {l} (hl : l ∈ env s) : l ∈ h := sub (Or.inr hl)
    let g' := insert (s(z.1,z.2),true) h
    have inG {l} (hl : l ∈ h) : l ∈ g' := Or.inr hl
    have hxy : (s(z.1,z.2),true) ∈ g' := Or.inl rfl
    have guess : Prove adj d 1 g' := by
      apply cut (x := s(a,z.2))
      · exact tri (Or.inr (inG (sub (Or.inl rfl))))
          (Or.inr (inG (inside (eqLit hy'.symm)))) (Or.inl rfl)
          (Or.inr (inG (inside (eqLit (u := a) rfl))))
      · exact tri (Or.inr (inG (inside (eqLit hx')))) (Or.inl rfl)
          (Or.inr hxy) (Or.inr (inG (inside (eqLit (u := z.1) rfl))))
    apply bindB guess _ (by decide : 1+1 ≤ 2)
    intro ds hs
    exact cut hs (bad.later ds)
  apply bindB doneNeg (fun ds hn => cut ((pa.mono apart_env).later ds) hn) ?_
  have h := cross_bound he
  change T.card*2 ≤ _ at h
  omega

theorem enlarge {adj : Table n} {db : Hist n} {Q : Hist n → Prop} {k l}
    (h : Build adj db k Q) (hl : k ≤ l) : Build adj db l Q := by
  obtain ⟨a,ha,hk,hq⟩ := h
  exact ⟨a,ha,hk.trans hl,hq⟩

theorem buildStates {adj : Table n} {L} {F : ℕ → State n} (valid : ∀ i < L, Valid F i)
    (k : ℕ) (hk : k ≤ L) :
    Build adj [] (k*(n^2/2+12)) (fun d => ∀ i < k, Bad adj d (env (F i))) := by
  induction k with
  | zero => exact pureB (by simp)
  | succ k ih =>
    apply bindB (ih (by omega)) _ (by rw [Nat.succ_mul])
    intro d hd
    have step : Prove adj (d++[]) (n^2/2+12) (env (F k)) := by
      rcases valid k (by omega) with h | ⟨j,t,hj,ht,a,b,ha,hb⟩ | ⟨j,hj,hw⟩
      · exact enlarge (base_prove h) (by omega)
      · exact split_prove (ha ▸ hd j hj) (hb ▸ hd t ht)
      · exact pureB ((hd j hj).mono (weak_env hw))
    obtain ⟨a,ha,ka,hb⟩ := step
    refine ⟨a,ha,ka,?_⟩
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · exact (hd i h).later a
    · exact hb

def edges (adj : Table n) := (Finset.univ : Finset (V n × V n)).filter
  (fun e => e.1 < e.2 ∧ adj e.1 e.2 = true)

def edgeLit (z : V n × V n) : Lit n := (s(z.1,z.2),true)
def diagonals (n : ℕ) : Ctx n := {l | ∃ u, l = (s(u,u),false)}

theorem clearEdges {adj : Table n} (sy : ∀ u v, adj u v = adj v u)
    (ir : ∀ u, adj u u = false) {db : Hist n} (bad : Bad adj db (env (adj,id))) :
    Prove adj db (edges adj).card (diagonals n) := by
  have sub : env (adj,id) ⊆ diagonals n ∪ edgeLit '' (↑(edges adj) : Set _) := by
    rintro ⟨x,v⟩ ⟨a,b,rfl,hh⟩
    cases v with
    | false =>
      change a = b at hh
      exact Or.inl ⟨a,hh ▸ rfl⟩
    | true =>
      change adj a b = true at hh
      have hn : a ≠ b := by rintro rfl; simp [ir] at hh
      rcases lt_or_gt_of_ne hn with h | h
      · exact Or.inr ⟨(a,b),by simp [edges,h,hh],rfl⟩
      · exact Or.inr ⟨(b,a),by simp [edges,h,← sy a b,hh],Prod.ext Sym2.eq_swap rfl⟩
  have go := stripMany (edges adj) edgeLit 1 (adj := adj) (g := diagonals n)
  simp only [Nat.mul_one] at go
  apply go _ db (bad.mono sub)
  intro z hz d g _ hh
  apply cut hh
  refine Or.inr ⟨{(s(z.1,z.2),false)},Or.inl (Or.inr (Or.inr ?_)),?_⟩
  · exact ⟨_,_,(Finset.mem_filter.mp hz).2.2,rfl⟩
  · simp

def Clean (C : Clause n) := ∀ u : V n, (s(u,u),false) ∉ C

theorem ax_clean {adj : Table n} (ir : ∀ u, adj u u = false) {C : Clause n}
    (ha : Ax adj C) : Clean C ∧ C.Nonempty := by
  rcases ha with ⟨a,b,c,hab,hbc,_,rfl⟩ | ⟨f,_,rfl⟩ | ⟨a,b,hd,rfl⟩
  · refine ⟨?_,by simp⟩
    intro u
    simp
    grind
  · refine ⟨?_,?_⟩
    · intro u
      simp
    · apply Finset.Nonempty.image
      exact ⟨(0,1),by decide⟩
  · refine ⟨?_,by simp⟩
    intro u
    have hn : a ≠ b := by rintro rfl; simp [ir] at hd
    simp
    grind

theorem history_clean {adj : Table n} (ir : ∀ u, adj u u = false) {db : Hist n}
    (h : Steps adj [] db) {C} (hc : C ∈ db) : Clean C := by
  induction db generalizing C with
  | nil => simp at hc
  | cons A db ih =>
    rcases List.mem_cons.mp hc with rfl | hc
    · obtain ⟨P,Q,x,hP,hQ,_,_,rfl⟩ := h.1
      have clf {B} (hb : Available adj (db ++ []) B) : Clean B := by
        rcases hb with ha | hd
        · exact (ax_clean ir ha).1
        · exact ih h.2 (by simpa using hd)
      intro u hu
      rcases Finset.mem_union.mp hu with hp | hq
      · exact clf hP u (Finset.mem_of_mem_erase hp)
      · exact clf hQ u (Finset.mem_of_mem_erase hq)
    · exact ih h.2 hc

def Prior (adj : Table n) (R : ℕ → Clause n) (j : ℕ) (C : Clause n) :=
  Ax adj C ∨ ∃ i, i < j ∧ R i = C

def Entry (adj : Table n) (R : ℕ → Clause n) (j : ℕ) :=
  ∃ A B x, Prior adj R j A ∧ Prior adj R j B ∧ (x,true) ∈ A ∧ (x,false) ∈ B ∧
    R j = A.erase (x,true) ∪ B.erase (x,false)

theorem sequence {adj : Table n} {db : Hist n} (h : Steps adj [] db) :
    ∃ R, (∀ j < db.length, Entry adj R j) ∧ ∀ C ∈ db, ∃ i, i < db.length ∧ R i = C := by
  induction db with
  | nil => exact ⟨fun _ => ∅,by simp,by simp⟩
  | cons C db ih =>
    obtain ⟨R,hr,hm⟩ := ih h.2
    let T (i : ℕ) := if i < db.length then R i else C
    have old (i) (hi : i < db.length) : T i = R i := ite_eq_left hi
    have cur : T db.length = C := by simp [T]
    refine ⟨T,?_,?_⟩
    · intro j hj
      simp only [List.length_cons] at hj
      rcases Nat.lt_or_eq_of_le (by omega : j ≤ db.length) with ho | rfl
      · obtain ⟨A,B,x,ha,hb,hp,hn,he⟩ := hr j ho
        have transfer {P} (hp : Prior adj R j P) : Prior adj T j P := by
          rcases hp with ha | ⟨i,hi,hh⟩
          · exact Or.inl ha
          · exact Or.inr ⟨i,hi,(old i (by omega)).trans hh⟩
        exact ⟨A,B,x,transfer ha,transfer hb,hp,hn,(old j ho).trans he⟩
      · obtain ⟨A,B,x,ha,hb,hp,hn,he⟩ := h.1
        have transfer {P} (hp : Available adj (db++[]) P) : Prior adj T db.length P := by
          rcases hp with ha | hd
          · exact Or.inl ha
          · obtain ⟨i,hi,he⟩ := hm P (by simpa using hd)
            exact Or.inr ⟨i,hi,(old i hi).trans he⟩
        exact ⟨A,B,x,transfer ha,transfer hb,hp,hn,cur.trans he⟩
    · intro A hA
      rcases List.mem_cons.mp hA with rfl | ha
      · exact ⟨db.length,by simp,cur⟩
      · obtain ⟨i,hi,he⟩ := hm _ ha
        exact ⟨i,by simp; omega,(old i hi).trans he⟩

theorem forwardSim {adj : Table n} (sy : ∀ u v, adj u v = adj v u)
    (ir : ∀ u, adj u u = false) {L} (der : GoalD adj L) :
    ∃ S, S ≤ L*(n^2/2+12)+(edges adj).card ∧ Refut adj S := by
  obtain ⟨F,hl,last,valid⟩ := der
  have build : Prove adj [] (L*(n^2/2+12)+(edges adj).card) (diagonals n) := by
    apply bindB (buildStates valid L le_rfl) _ le_rfl
    intro a ha
    exact clearEdges sy ir (last ▸ ha (L-1) (by omega))
  obtain ⟨db,ok,bound,bad⟩ := build
  simp only [List.append_nil] at bad
  obtain clash | ⟨C,ha,sub⟩ := bad
  · obtain ⟨_,⟨_,hh⟩,_⟩ := clash
    simp at hh
  have empty_of (h : Clean C) : C = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro l hl
    obtain ⟨u,rfl⟩ := sub hl
    exact h u hl
  have mem : (∅ : Clause n) ∈ db := by
    rcases ha with hx | hd
    · obtain ⟨cl,non⟩ := ax_clean ir hx
      exact (non.ne_empty (empty_of cl)).elim
    · exact empty_of (history_clean ir ok hd) ▸ hd
  obtain ⟨R,hr,hm⟩ := sequence ok
  obtain ⟨j,hj,he⟩ := hm ∅ mem
  refine ⟨j+1,by omega,R,by omega,by simpa using he,?_⟩
  intro i hi
  exact hr i (by omega)

end PEqualNP.Outside.L_lib_25554

theorem PEqualNP.Outside.L_lib_25554 : ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
  (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
  let ax : Finset (Sym2 (Fin n) × Bool) → Prop := fun C =>
    (∃ a b c : Fin n, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      C = {(s(a, b), false), (s(b, c), false), (s(a, c), true)}) ∨
    (∃ f : Fin 4 → Fin n, Function.Injective f ∧
      C = Finset.image (fun xy : Fin 4 × Fin 4 => (s(f xy.1, f xy.2), true))
        ((Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun xy => xy.1 < xy.2))) ∨
    (∃ u v : Fin n, adj u v = true ∧ C = {(s(u, v), false)});
  let refut : ℕ → Prop := fun S =>
    ∃ R : ℕ → Finset (Sym2 (Fin n) × Bool), 0 < S ∧ R (S - 1) = ∅ ∧
      ∀ j, j < S → ∃ (C1 C2 : Finset (Sym2 (Fin n) × Bool)) (x : Sym2 (Fin n)),
        (ax C1 ∨ ∃ j1, j1 < j ∧ R j1 = C1) ∧ (ax C2 ∨ ∃ j2, j2 < j ∧ R j2 = C2) ∧
        (x, true) ∈ C1 ∧ (x, false) ∈ C2 ∧ R j = C1.erase (x, true) ∪ C2.erase (x, false);
  let deriv : ℕ → Prop := fun len =>
    ∃ (D : ℕ → Fin n → Fin n → Bool) (p : ℕ → Fin n → Fin n),
    0 < len ∧
    D (len - 1) = adj ∧ p (len - 1) = (fun u => u) ∧
    (∀ i, i < len →
      ((∃ f : Fin 4 → Fin n, ∀ x y, x ≠ y → ∃ u v : Fin n, p i u = f x ∧ p i v = f y ∧ D i u v = true) ∨
        (∃ i1 i2 : ℕ, i1 < i ∧ i2 < i ∧ ∃ a b : Fin n,
          p i1 = p i ∧
          D i1 = (fun u v => if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then true else D i u v) ∧
          D i2 = D i ∧
          p i2 = (fun u => if p i u = p i b then p i a else p i u)) ∨
        (∃ i1 : ℕ, i1 < i ∧ ∃ q : Fin n → Fin n,
          p i = (fun u => q (p i1 u)) ∧ ∀ u v, D i1 u v = true → D i u v = true)));
  let E := ((Finset.univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2 ∧ adj e.1 e.2 = true)).card;
  (∀ L : ℕ, deriv L → ∃ S : ℕ, S ≤ L * (n ^ 2 / 2 + 12) + E ∧ refut S) ∧
  (∀ S : ℕ, refut S → ∃ L : ℕ, L ≤ 3 * S + 1 ∧ deriv L) := by
  intro n adj sy ir ax refut deriv E
  constructor
  · rintro L ⟨D,p,hl,hd,hp,lines⟩
    apply L_lib_25554.forwardSim sy ir
    refine ⟨fun i => (D i,p i),hl,Prod.ext hd hp,?_⟩
    intro i hi
    rcases lines i hi with hb | ⟨j,k,hj,hk,a,b,hpj,hdj,hdk,hpk⟩ | ⟨j,hj,q,he,hs⟩
    · exact Or.inl hb
    · exact Or.inr (Or.inl ⟨j,k,hj,hk,a,b,Prod.ext hdj hpj,Prod.ext hdk hpk⟩)
    · exact Or.inr (Or.inr ⟨j,hj,⟨q,he⟩,hs⟩)
  · intro S hs
    obtain ⟨L,hbound,F,hl,last,valid⟩ := L_lib_25554.simulate (adj := adj) (S := S) hs
    refine ⟨L,hbound,fun i => (F i).1,fun i => (F i).2,hl,
      congrArg Prod.fst last,congrArg Prod.snd last,?_⟩
    intro i hi
    rcases valid i hi with hb | ⟨j,k,hj,hk,a,b,he,hf⟩ | ⟨j,hj,⟨q,he⟩,hs⟩
    · exact Or.inl hb
    · have hpj := congrArg Prod.snd he
      have hdj := congrArg Prod.fst he
      have hdk := congrArg Prod.fst hf
      have hpk := congrArg Prod.snd hf
      exact Or.inr (Or.inl ⟨j,k,hj,hk,a,b,hpj,hdj,hdk,hpk⟩)
    · exact Or.inr (Or.inr ⟨j,hj,q,he,hs⟩)
