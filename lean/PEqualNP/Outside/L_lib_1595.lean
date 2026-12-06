import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1595_aux

abbrev Block := Finset (Fin 3)

def evenB (b : Block) := b.card % 2 = 0

def vis (b : Block) := decide (2 ∈ b)

def opp (p : Block) (v : Bool) := xor v (xor (decide (0 ∈ p)) (decide (1 ∈ p)))

def extra (p b : Block) := opp p (vis b) && decide (0 ∈ b)

def meetB (p x y : Block) := ((x ∩ y) \ p) ∪ ((x ∪ y) ∩ p)

def joinB (p x y : Block) := ((x ∪ y) \ p) ∪ ((x ∩ y) ∩ p)

def rep (p : Block) (v t : Bool) : Block :=
  let a := if opp p v then t else xor (decide (0 ∈ p)) (!(xor v (decide (2 ∈ p))))
  Finset.univ.filter (fun i => if i = 0 then a else if i = 1 then xor a v else v)

theorem local_rep : ∀ (p : Block) (v t : Bool), evenB (rep p v t) ∧
    vis (rep p v t) = v ∧ extra p (rep p v t) = (opp p v && t) := by
  unfold evenB
  decide

theorem local_sep : ∀ (p : Block) (v t w u : Bool),
    evenB (meetB p (rep p v t) (rep p w u)) →
    v = w ∧ (opp p v && t) = (opp p w && u) := by
  unfold evenB
  decide

theorem local_close : ∀ (p x y : Block), evenB x → evenB y → vis x = vis y →
    extra p x = extra p y →
    (meetB p x y = x ∨ meetB p x y = y) ∧ (joinB p x y = x ∨ joinB p x y = y) := by
  unfold evenB
  decide

abbrev Word (m : Nat) := Fin m → Block

def mode {m : Nat} (x : Word m) := Finset.univ.filter (fun i => (2 : Fin 3) ∈ x i)

def opposite {m : Nat} (p : Word m) (c : Finset (Fin m)) :=
  Finset.univ.filter (fun i => opp (p i) (decide (i ∈ c)))

def extras {m : Nat} (p x : Word m) := Finset.univ.filter (fun i => extra (p i) (x i))

abbrev Label {m : Nat} (p : Word m) := Σ c : Finset (Fin m), ↥((opposite p c).powerset)

def label {m : Nat} (p x : Word m) : Label p :=
  ⟨mode x, extras p x, by
    apply Finset.mem_powerset.mpr
    intro i h
    simpa [extras, opposite, mode, extra, vis] using (Bool.and_eq_true_iff.mp (Finset.mem_filter.mp h).2).1⟩

def wordOf {m : Nat} (p : Word m) (l : Label p) : Word m := fun i =>
  rep (p i) (decide (i ∈ l.1)) (decide (i ∈ l.2.val))

theorem l_ext {m : Nat} {p : Word m} {a b : Label p} (h : a.1 = b.1) (e : a.2.val = b.2.val) :
    a = b := by
  obtain ⟨a,x⟩ := a
  obtain ⟨b,y⟩ := b
  dsimp at h e
  subst b
  rw [Subtype.ext e]

theorem extra_rep {m : Nat} (p : Word m) (l : Label p) (i : Fin m) :
    (opp (p i) (decide (i ∈ l.1)) && decide (i ∈ l.2.val)) = decide (i ∈ l.2.val) := by
  by_cases h : i ∈ l.2.val
  · have h' := Finset.mem_powerset.mp l.2.property h
    simpa [h] using (Finset.mem_filter.mp h').2
  · simp [h]

theorem label_rep {m : Nat} (p : Word m) (l : Label p) : label p (wordOf p l) = l := by
  apply l_ext
  · ext i
    change i ∈ mode (wordOf p l) ↔ _
    simp only [mode, Finset.mem_filter, Finset.mem_univ, true_and]
    have h := (local_rep (p i) (decide (i ∈ l.1)) (decide (i ∈ l.2.val))).2.1
    simpa [vis, wordOf] using (Bool.eq_iff_iff.mp h)
  · ext i
    change i ∈ extras p (wordOf p l) ↔ _
    simp only [extras, Finset.mem_filter, Finset.mem_univ, true_and, wordOf, (local_rep _ _ _).2.2,
      extra_rep, decide_eq_true_eq]

theorem separate {m : Nat} {p : Word m} (l t : Label p)
    (h : ∀ i, evenB (meetB (p i) (wordOf p l i) (wordOf p t i))) : l = t := by
  have hs (i : Fin m) := local_sep _ _ _ _ _ (h i)
  apply l_ext
  · ext i
    simpa using Bool.eq_iff_iff.mp (hs i).1
  · ext i
    simpa only [extra_rep, decide_eq_true_eq] using Bool.eq_iff_iff.mp (hs i).2

theorem fiber {m : Nat} (p x y : Word m) (hx : ∀ i, evenB (x i)) (hy : ∀ i, evenB (y i))
    (he : label p x = label p y) (z : Word m)
    (hz : ∀ i, z i = meetB (p i) (x i) (y i) ∨ z i = joinB (p i) (x i) (y i)) :
    (∀ i, evenB (z i)) ∧ label p z = label p x := by
  have hm : mode x = mode y := congrArg Sigma.fst he
  have ht : extras p x = extras p y := congrArg (fun l : Label p => l.2.val) he
  have v (i : Fin m) : vis (x i) = vis (y i) := by
    apply Bool.eq_iff_iff.mpr
    simpa [vis, mode] using Finset.ext_iff.mp hm i
  have t (i : Fin m) : extra (p i) (x i) = extra (p i) (y i) := by
    apply Bool.eq_iff_iff.mpr
    simpa [extras] using Finset.ext_iff.mp ht i
  have hh (i : Fin m) : z i = x i ∨ z i = y i := by
    have hc := local_close _ _ _ (hx i) (hy i) (v i) (t i)
    rcases hz i with h | h
    · simpa only [h] using hc.1
    · simpa only [h] using hc.2
  refine ⟨fun i => (hh i).elim (fun h => h ▸ hx i) (fun h => h ▸ hy i), l_ext ?_ ?_⟩
  · ext i
    change i ∈ mode z ↔ i ∈ mode x
    simp only [mode, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hh i with h | h
    · rw [h]
    · rw [h]
      simpa [vis] using Bool.eq_iff_iff.mp (v i).symm
  · ext i
    change i ∈ extras p z ↔ i ∈ extras p x
    simp only [extras, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hh i with h | h
    · rw [h]
    · rw [h, t i]

theorem emb {α β : Type} [Fintype α] [Fintype β] (h : Fintype.card α ≤ Fintype.card β) :
    Nonempty (α ↪ β) := by
  classical
  exact ⟨(Fintype.equivFin α).toEmbedding.trans ((Fin.castLEEmb h).trans (Fintype.equivFin β).symm.toEmbedding)⟩

abbrev Copy {m : Nat} (p : Word m) (d : Finset (Fin m) → Nat) := Σ l : Label p, Fin (d l.1)

theorem copies {m : Nat} (p : Word m) (d : Finset (Fin m) → Nat) :
    Fintype.card (Copy p d) = ∑ c, d c * 2^(opposite p c).card := by
  simp [Copy, Label, Fintype.card_sigma, Fintype.sum_sigma, Nat.mul_comm]

theorem packing {m r : Nat} (p : Word m) (d : Finset (Fin m) → Nat)
    (pieces : Fin r → Finset (Word m))
    (hit : ∀ l : Label p, d l.1 ≤ (Finset.univ.filter (fun j => wordOf p l ∈ pieces j)).card)
    (sep : ∀ j l t, wordOf p l ∈ pieces j → wordOf p t ∈ pieces j → l = t) :
    Fintype.card (Copy p d) ≤ r := by
  classical
  let H (l : Label p) := Finset.univ.filter (fun j => wordOf p l ∈ pieces j)
  have E (l : Label p) : Nonempty (Fin (d l.1) ↪ ↥(H l)) := emb (by rw [Fintype.card_coe, Fintype.card_fin]; exact hit l)
  let e (l : Label p) := (E l).some
  let f (z : Copy p d) : Fin r := (e z.1 z.2).val
  have hf (l : Label p) (i : Fin (d l.1)) : wordOf p l ∈ pieces (f ⟨l,i⟩) :=
    (Finset.mem_filter.mp (e l i).property).2
  have hinj : Function.Injective f := by
    rintro ⟨l,i⟩ ⟨t,j⟩ h
    have hh := sep _ l t (hf l i) (h.symm ▸ hf t j)
    subst t
    have hij : i = j := (e l).injective (Subtype.ext h)
    rw [hij]
  simpa using Fintype.card_le_of_injective f hinj

theorem upper {m r : Nat} (p : Word m) (d : Finset (Fin m) → Nat)
    (h : Fintype.card (Copy p d) ≤ r) :
    ∃ P : Fin r → Finset (Word m),
      (∀ j x, x ∈ P j → (∀ i, evenB (x i)) ∧ 0 < d (mode x)) ∧
      (∀ j x, x ∈ P j → ∀ y, y ∈ P j →
        (fun i => meetB (p i) (x i) (y i)) ∈ P j ∧ (fun i => joinB (p i) (x i) (y i)) ∈ P j) ∧
      ∀ x, (∀ i, evenB (x i)) → (Finset.univ.filter (fun j => x ∈ P j)).card = d (mode x) := by
  classical
  obtain ⟨e⟩ := emb (α := Copy p d) (β := Fin r) (by simpa using h)
  let P (j : Fin r) := Finset.univ.filter (fun x : Word m =>
    (∀ i, evenB (x i)) ∧ ∃ t : Copy p d, e t = j ∧ t.1 = label p x)
  have memP (x : Word m) (j : Fin r) : x ∈ P j ↔
      (∀ i, evenB (x i)) ∧ ∃ t : Copy p d, e t = j ∧ t.1 = label p x := by simp [P]
  refine ⟨P,?_,?_,?_⟩
  · intro j x hx
    obtain ⟨hv, t, _, ht⟩ := (memP x j).mp hx
    refine ⟨hv, ?_⟩
    have hd := Nat.zero_lt_of_lt t.2.isLt
    change 0 < d (label p x).1
    rw [← ht]
    exact hd
  · intro j x hx y hy
    obtain ⟨vx,s,hs,hx⟩ := (memP x j).mp hx
    obtain ⟨vy,t,ht,hy⟩ := (memP y j).mp hy
    have eqst := e.injective (hs.trans ht.symm)
    subst t
    have useZ (z : Word m) (hz : ∀ i, z i = meetB (p i) (x i) (y i) ∨ z i = joinB (p i) (x i) (y i)) :
        z ∈ P j := by
      obtain ⟨vz,eqz⟩ := fiber p x y vx vy (hx.symm.trans hy) z hz
      exact (memP z j).mpr ⟨vz,s,hs,hx.trans eqz.symm⟩
    exact ⟨useZ _ (fun _ => Or.inl rfl),useZ _ (fun _ => Or.inr rfl)⟩
  · intro x hx
    let f (i : Fin (d (label p x).1)) := e ⟨label p x,i⟩
    have he : Finset.univ.filter (fun j => x ∈ P j) = Finset.univ.image f := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, memP, hx, implies_true, Finset.mem_image]
      constructor
      · rintro ⟨⟨l,i⟩,h,he⟩
        change l = label p x at he
        subst l
        exact ⟨i,h⟩
      · rintro ⟨i,rfl⟩
        exact ⟨⟨label p x,i⟩,rfl,rfl⟩
    have hf : Function.Injective f := by
      intro i j h
      exact eq_of_heq (Sigma.mk.inj_iff.mp (e.injective h)).2
    rw [he, Finset.card_image_of_injective _ hf]
    exact Fintype.card_fin _

theorem main :
∀ (m : Nat) (demand : Finset (Fin m) → Nat),
let Block := Finset (Fin 3)
let Word := Fin m → Block
let valid := fun (X : Word) => ∀ i, (X i).card % 2 = 0
let mode := fun (X : Word) => Finset.univ.filter (fun i : Fin m => (2 : Fin 3) ∈ X i)
∀ (phase : Word) (r : Nat) (exact : Bool),
let meet := fun (X Y : Word) (i : Fin m) =>
  (((X i ∩ Y i) \ phase i) ∪ ((X i ∪ Y i) ∩ phase i))
let join := fun (X Y : Word) (i : Fin m) =>
  (((X i ∪ Y i) \ phase i) ∪ ((X i ∩ Y i) ∩ phase i))
let opposite := fun (c : Finset (Fin m)) => Finset.univ.filter (fun i : Fin m =>
  xor (decide (i ∈ c)) (xor (decide ((0 : Fin 3) ∈ phase i)) (decide ((1 : Fin 3) ∈ phase i))) = true)
(∃ pieces : Fin r → Finset Word,
  (∀ j, ∀ X ∈ pieces j, valid X ∧ 0 < demand (mode X)) ∧
  (∀ j, ∀ X ∈ pieces j, ∀ Y ∈ pieces j, meet X Y ∈ pieces j ∧ join X Y ∈ pieces j) ∧
  (∀ X : Word, valid X →
    let hits := (Finset.univ.filter (fun j : Fin r => X ∈ pieces j)).card
    if exact then hits = demand (mode X) else demand (mode X) ≤ hits)) ↔
  (∑ c : Finset (Fin m), demand c * 2^(opposite c).card) ≤ r := by
  dsimp only
  intro m demand phase r exactB
  constructor
  · rintro ⟨P, Hv, Hc, Hh⟩
    change (∑ c, demand c * 2^(opposite phase c).card) ≤ r
    rw [← PEqualNP.Outside.L_lib_1595_aux.copies phase demand]
    apply PEqualNP.Outside.L_lib_1595_aux.packing phase demand P
    · intro l
      have hl := Hh (PEqualNP.Outside.L_lib_1595_aux.wordOf phase l) (fun i =>
        (PEqualNP.Outside.L_lib_1595_aux.local_rep _ _ _).1)
      have hm := congrArg Sigma.fst (PEqualNP.Outside.L_lib_1595_aux.label_rep phase l)
      change PEqualNP.Outside.L_lib_1595_aux.mode _ = l.1 at hm
      change (if exactB then _ = demand (mode _) else demand (mode _) ≤ _) at hl
      cases exactB <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hl
      · simpa only [← hm] using hl
      · simpa only [← hm] using hl.ge
    · intro j l t hl ht
      apply PEqualNP.Outside.L_lib_1595_aux.separate
      exact (Hv j _ (Hc j _ hl _ ht).1).1
  · intro h
    obtain ⟨P,hv,hc,hh⟩ := PEqualNP.Outside.L_lib_1595_aux.upper phase demand
      (r := r) (by rwa [PEqualNP.Outside.L_lib_1595_aux.copies])
    refine ⟨P,hv,hc,?_⟩
    intro x hx
    cases exactB
    · exact (hh x hx).ge
    · exact hh x hx

end PEqualNP.Outside.L_lib_1595_aux

theorem PEqualNP.Outside.L_lib_1595 :
letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ (m : Nat) (demand : Finset (Fin m) → Nat),
let Block := Finset (Fin 3)
let Word := Fin m → Block
let valid := fun (X : Word) => ∀ i, (X i).card % 2 = 0
let mode := fun (X : Word) => Finset.univ.filter (fun i : Fin m => (2 : Fin 3) ∈ X i)
∀ (phase : Word) (r : Nat) (exact : Bool),
let meet := fun (X Y : Word) (i : Fin m) =>
  (((X i ∩ Y i) \ phase i) ∪ ((X i ∪ Y i) ∩ phase i))
let join := fun (X Y : Word) (i : Fin m) =>
  (((X i ∪ Y i) \ phase i) ∪ ((X i ∩ Y i) ∩ phase i))
let opposite := fun (c : Finset (Fin m)) => Finset.univ.filter (fun i : Fin m =>
  xor (decide (i ∈ c)) (xor (decide ((0 : Fin 3) ∈ phase i)) (decide ((1 : Fin 3) ∈ phase i))) = true)
(∃ pieces : Fin r → Finset Word,
  (∀ j, ∀ X ∈ pieces j, valid X ∧ 0 < demand (mode X)) ∧
  (∀ j, ∀ X ∈ pieces j, ∀ Y ∈ pieces j, meet X Y ∈ pieces j ∧ join X Y ∈ pieces j) ∧
  (∀ X : Word, valid X →
    let hits := (Finset.univ.filter (fun j : Fin r => X ∈ pieces j)).card
    if exact then hits = demand (mode X) else demand (mode X) ≤ hits)) ↔
  (∑ c : Finset (Fin m), demand c * 2^(opposite c).card) ≤ r := by
  dsimp only
  intro m demand phase r exactB
  convert! PEqualNP.Outside.L_lib_1595_aux.main m demand phase r exactB using 0
  congr!
