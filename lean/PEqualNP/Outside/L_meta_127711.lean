import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_127711

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

def val (x : List Bool) (g : List Gate) (w : ℕ) : Bool :=
  ((⟨g, 0⟩ : Circuit).wires x).getD w false

def Ok (n : ℕ) (g : List Gate) : Prop :=
  (∀ h ∈ g, (h.op = GateOp.and ∨ h.op = GateOp.or) ∧ h.inputs.length ≤ 2) ∧
  (∀ j (hj : j < g.length), ∀ i ∈ (g[j]).inputs, i < n + j)

def Ext (n : ℕ) (g g' : List Gate) : Prop :=
  Ok n g' ∧ g.length ≤ g'.length ∧ ∀ x : List Bool, x.length = n → ∀ w < n + g.length, val x g' w = val x g w

lemma wires_snoc (x : List Bool) (g : List Gate) (h : Gate) :
    (⟨g ++ [h], 0⟩ : Circuit).wires x =
      (⟨g, 0⟩ : Circuit).wires x ++ [h.op.eval (h.inputs.map fun i => val x g i)] := by
  simp [Circuit.wires, val, List.foldl_append]

lemma wires_length (x : List Bool) (g : List Gate) : ((⟨g, 0⟩ : Circuit).wires x).length = x.length + g.length := by
  induction g using List.reverseRecOn with
  | nil => simp [Circuit.wires]
  | append_singleton g h ih => rw [wires_snoc]; simp [ih]; omega

lemma Ext.refl {n g} (h : Ok n g) : Ext n g g := ⟨h, le_rfl, fun _ _ _ _ => rfl⟩

lemma Ext.trans {n g g' g''} (a : Ext n g g') (b : Ext n g' g'') : Ext n g g'' :=
  ⟨b.1, a.2.1.trans b.2.1, fun x hx w hw => by
    rw [b.2.2 x hx w (by have := a.2.1; omega), a.2.2 x hx w hw]⟩

lemma add_gate {n g} (hg : Ok n g) (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (a b : ℕ)
    (ha : a < n + g.length) (hb : b < n + g.length) :
    Ext n g (g ++ [⟨op, [a, b]⟩]) ∧ n + g.length < n + (g ++ [(⟨op, [a, b]⟩ : Gate)]).length ∧
      ∀ x : List Bool, x.length = n → val x (g ++ [⟨op, [a, b]⟩]) (n + g.length) = op.eval [val x g a, val x g b] := by
  refine ⟨⟨⟨?_, ?_⟩, by simp, ?_⟩, by simp, ?_⟩
  · intro h hh
    rcases List.mem_append.1 hh with hh | hh
    · exact hg.1 h hh
    · rw [List.mem_singleton.1 hh]; exact ⟨hop, by simp⟩
  · intro j hj i hi
    by_cases hlt : j < g.length
    · rw [List.getElem_append_left hlt] at hi
      exact hg.2 j hlt i hi
    · have : j = g.length := by simp at hj; omega
      subst this
      simp at hi
      rcases hi with rfl | rfl <;> assumption
  · intro x hx w hw
    unfold val
    rw [wires_snoc, List.getD_append _ _ _ _ (by rw [wires_length, hx]; exact hw)]
  · intro x hx
    have hl : ((⟨g, 0⟩ : Circuit).wires x).length = n + g.length := by rw [wires_length, hx]
    unfold val
    rw [wires_snoc, List.getD_append_right _ _ _ _ (by rw [hl])]
    simp [hl, val]

lemma chain_and {n g} (hg : Ok n g) (acc : ℕ) (l : List ℕ) (ha : acc < n + g.length) (hl : ∀ i ∈ l, i < n) :
    ∃ g' w, Ext n g g' ∧ w < n + g'.length ∧
      ∀ x : List Bool, x.length = n → val x g' w = (val x g acc && l.all (fun i => val x g i)) := by
  induction l generalizing g acc with
  | nil => exact ⟨g, acc, Ext.refl hg, ha, fun x _ => by simp⟩
  | cons i l ih =>
    have hi : i < n + g.length := by have := hl i (by simp); omega
    obtain ⟨e, hw, hv⟩ := add_gate hg GateOp.and (Or.inl rfl) acc i ha hi
    obtain ⟨g', w, e', hw', hv'⟩ := ih e.1 (n + g.length) hw (fun j hj => hl j (by simp [hj]))
    refine ⟨g', w, e.trans e', hw', fun x hx => ?_⟩
    rw [hv' x hx, hv x hx]
    have : l.all (fun j => val x (g ++ [⟨GateOp.and, [acc, i]⟩]) j) = l.all (fun j => val x g j) := by
      rw [Bool.eq_iff_iff]
      simp only [List.all_eq_true]
      constructor <;> intro H j hj
      · rw [← e.2.2 x hx j (by have := hl j (by simp [hj]); omega)]; exact H j hj
      · rw [e.2.2 x hx j (by have := hl j (by simp [hj]); omega)]; exact H j hj
    rw [this]
    simp [GateOp.eval, Bool.and_assoc]

def dnf (x : List Bool) (T : List (List ℕ)) : Bool := T.any (fun t => t.all (fun i => x.getD i false))

lemma val_input (x : List Bool) (g : List Gate) (i : ℕ) (hi : i < x.length) : val x g i = x.getD i false := by
  induction g using List.reverseRecOn with
  | nil => simp [val, Circuit.wires]
  | append_singleton g h ih =>
    unfold val at ih ⊢
    rw [wires_snoc, List.getD_append _ _ _ _ (by rw [wires_length]; omega)]
    exact ih

lemma build_dnf {n g} (hg : Ok n g) (f t : ℕ) (hf : f < n) (ht : t < n) (T : List (List ℕ))
    (hT : ∀ term ∈ T, ∀ i ∈ term, i < n) :
    ∃ g' w, Ext n g g' ∧ w < n + g'.length ∧
      ∀ x : List Bool, x.length = n → x.getD f false = false → x.getD t false = true → val x g' w = dnf x T := by
  induction T generalizing g with
  | nil =>
    refine ⟨g, f, Ext.refl hg, by omega, fun x hx h0 _ => ?_⟩
    rw [val_input x g f (by omega), h0]; simp [dnf]
  | cons term T ih =>
    obtain ⟨g1, r, e1, hr, hv1⟩ := ih hg (fun s hs => hT s (by simp [hs]))
    obtain ⟨g2, a, e2, ha, hv2⟩ := chain_and e1.1 t term (by omega) (hT term (by simp))
    have hr2 : r < n + g2.length := by have := e2.2.1; omega
    obtain ⟨e3, hw, hv3⟩ := add_gate e2.1 GateOp.or (Or.inr rfl) a r ha hr2
    refine ⟨_, _, (e1.trans e2).trans e3, hw, fun x hx h0 h1 => ?_⟩
    have hterm : term.all (fun i => val x g1 i) = term.all (fun i => x.getD i false) := by
      rw [Bool.eq_iff_iff]
      simp only [List.all_eq_true]
      constructor <;> intro H i hi
      · rw [← val_input x g1 i (by have := hT term (by simp) i hi; omega)]; exact H i hi
      · rw [val_input x g1 i (by have := hT term (by simp) i hi; omega)]; exact H i hi
    rw [hv3 x hx, hv2 x hx, e2.2.2 x hx r hr, hv1 x hx h0 h1, hterm, val_input x g1 t (by omega), h1]
    simp [GateOp.eval, dnf]

lemma build_many {n} (f t : ℕ) (hf : f < n) (ht : t < n) : ∀ (k : ℕ) (T : Fin k → List (List ℕ)),
    (∀ j, ∀ term ∈ T j, ∀ i ∈ term, i < n) → ∀ g, Ok n g →
    ∃ g' : List Gate, ∃ o : Fin k → ℕ, Ext n g g' ∧ (∀ j, o j < n + g'.length) ∧
      ∀ x : List Bool, x.length = n → x.getD f false = false → x.getD t false = true → ∀ j, val x g' (o j) = dnf x (T j) := by
  intro k
  induction k with
  | zero =>
    intro T _ g hg
    exact ⟨g, fun j => j.elim0, Ext.refl hg, fun j => j.elim0, fun _ _ _ _ j => j.elim0⟩
  | succ k ih =>
    intro T hT g hg
    obtain ⟨g1, w, e1, hw, hv1⟩ := build_dnf hg f t hf ht (T 0) (hT 0)
    obtain ⟨g2, o, e2, ho, hv2⟩ := ih (fun j => T j.succ) (fun j => hT j.succ) g1 e1.1
    refine ⟨g2, Fin.cases w o, e1.trans e2, ?_, ?_⟩
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · have := e2.2.1; simp; omega
      · simpa using ho j
    · intro x hx h0 h1 j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp only [Fin.cases_zero]
        rw [e2.2.2 x hx w hw, hv1 x hx h0 h1]
      · simpa using hv2 x hx h0 h1 j

lemma circuit_mono (g : List Gate) (hg : ∀ h ∈ g, (h.op = GateOp.and ∨ h.op = GateOp.or))
    (x y : List Bool) (hl : x.length = y.length) (hxy : ∀ w, x.getD w false = true → y.getD w false = true) :
    ∀ w, val x g w = true → val y g w = true := by
  induction g using List.reverseRecOn with
  | nil => simpa [val, Circuit.wires] using hxy
  | append_singleton g h ih =>
    have ih' := ih (fun k hk => hg k (by simp [hk]))
    intro w hw
    have lx : ((⟨g, 0⟩ : Circuit).wires x).length = x.length + g.length := wires_length x g
    have ly : ((⟨g, 0⟩ : Circuit).wires y).length = x.length + g.length := by rw [wires_length, hl]
    unfold val at hw ⊢
    rw [wires_snoc] at hw ⊢
    by_cases hlt : w < x.length + g.length
    · rw [List.getD_append _ _ _ _ (by omega)] at hw ⊢
      exact ih' w hw
    · rw [List.getD_append_right _ _ _ _ (by omega)] at hw ⊢
      rw [lx] at hw
      rw [ly]
      cases hk : w - (x.length + g.length) with
      | succ k => rw [hk] at hw; simp at hw
      | zero =>
        rw [hk] at hw
        simp only [List.getD_cons_zero] at hw ⊢
        rcases hg h (by simp) with hop | hop
        · rw [hop] at hw ⊢
          simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq] at hw ⊢
          rintro b ⟨i, hi, rfl⟩
          exact ih' i (hw _ ⟨i, hi, rfl⟩)
        · rw [hop] at hw ⊢
          simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq] at hw ⊢
          obtain ⟨b, ⟨i, hi, rfl⟩, hb⟩ := hw
          exact ⟨_, ⟨i, hi, rfl⟩, ih' i hb⟩

lemma reads_of_ok' {n : ℕ} {g : List Gate} (h : Ok n g) (o : ℕ) : ReadsBack n ⟨g, o⟩ := by
  intro j hj i hi
  have e : gateAt ⟨g, o⟩ j = g[j] := by
    simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  rw [e] at hi
  exact h.2 j hj i hi

open Finset

lemma wire_of {α : Type} [DecidableEq (α → Bool)] (L : List (α → Bool)) (g : α → Bool) (hg : g ∈ L) (x : α) :
    L.idxOf g < L.length ∧ (L.map (fun h => h x)).getD (L.idxOf g) false = g x := by
  have lt := List.idxOf_lt_length_iff.2 hg
  refine ⟨lt, ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem lt]
  simp

def Has {α : Type} (L : List (α → Bool)) (g : List Gate) (f : α → Bool) : Prop :=
  ∃ w, w < L.length + g.length ∧ ∀ x : α, val (L.map (fun h => h x)) g w = f x

lemma Has.mono {α : Type} {L : List (α → Bool)} {g g' : List Gate} {f : α → Bool}
    (e : Ext L.length g g') (h : Has L g f) : Has L g' f := by
  obtain ⟨w, hw, hv⟩ := h
  refine ⟨w, by have := e.2.1; omega, fun x => ?_⟩
  rw [e.2.2 _ (List.length_map _) w hw]
  exact hv x

lemma Has.input {α : Type} [DecidableEq (α → Bool)] {L : List (α → Bool)} (g : List Gate) {f : α → Bool}
    (h : f ∈ L) : Has L g f := by
  refine ⟨L.idxOf f, by have := List.idxOf_lt_length_iff.2 h; omega, fun x => ?_⟩
  have w := wire_of L f h x
  rw [val_input _ g _ (by rw [List.length_map]; exact w.1)]
  exact w.2

lemma Has.gate {α : Type} {L : List (α → Bool)} {g : List Gate} (ok : Ok L.length g) (op : GateOp)
    (hop : op = GateOp.and ∨ op = GateOp.or) {a b f : α → Bool} (ha : Has L g a) (hb : Has L g b)
    (hf : ∀ x, op.eval [a x, b x] = f x) :
    ∃ g', Ext L.length g g' ∧ g'.length = g.length + 1 ∧ Has L g' f := by
  obtain ⟨i, hi, vi⟩ := ha
  obtain ⟨j, hj, vj⟩ := hb
  obtain ⟨e, hw, hv⟩ := add_gate ok op hop i j hi hj
  refine ⟨_, e, by simp, L.length + g.length, hw, fun x => ?_⟩
  rw [hv _ (List.length_map _), vi, vj]
  exact hf x

lemma sum_alpha (a b c d : Prop) [Decidable a] [Decidable b] [Decidable c] [Decidable d]
    (p : (¬a ∧ ¬b) ↔ (¬c ∧ ¬d)) (q : (¬¬a ∧ ¬¬b) ↔ (¬¬c ∧ ¬¬d)) :
    (if a then 1 else 0 : ℕ) + (if b then 1 else 0) = (if c then 1 else 0) + (if d then 1 else 0) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;> simp [ha, hb, hc, hd] at p q ⊢

lemma sum_beta (a b c d : Prop) [Decidable a] [Decidable b] [Decidable c] [Decidable d]
    (p : (a ∧ ¬b) ↔ (c ∧ ¬d)) (q : (¬a ∧ ¬¬b) ↔ (¬c ∧ ¬¬d)) :
    (if a then 1 else 0 : ℕ) + (if d then 1 else 0) = (if c then 1 else 0) + (if b then 1 else 0) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;> simp [ha, hb, hc, hd] at p q ⊢

lemma neg_alpha (v a b : Prop) (p : ¬v ↔ (¬a ∧ ¬b)) (q : ¬¬v ↔ (¬¬a ∧ ¬¬b)) : a ↔ b := by
  by_cases hv : v <;> by_cases ha : a <;> by_cases hb : b <;> simp [hv, ha, hb] at p q ⊢

lemma card4 {α : Type} {inst : DecidableEq α} {A B C D : Finset α} {a b c d : ℕ}
    (h1 : A.card ≤ a) (h2 : B.card ≤ b) (h3 : C.card ≤ c) (h4 : D.card ≤ d) :
    (A ∪ B ∪ (C ∪ D)).card ≤ a + b + (c + d) :=
  (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2))
    ((Finset.card_union_le _ _).trans (Nat.add_le_add h3 h4)))

lemma memU {α : Type} {i : DecidableEq α} {A B : Finset α} {x : α} (h : x ∈ A ∨ x ∈ B) : x ∈ A ∪ B :=
  Finset.mem_union.2 h

lemma memI {α β : Type} {i : DecidableEq β} {s : Finset α} {f : α → β} {a : α} (h : a ∈ s) : f a ∈ s.image f :=
  Finset.mem_image_of_mem f h

lemma memSd {α : Type} {i : DecidableEq α} {s t : Finset α} {x : α} : x ∈ s \ t ↔ x ∈ s ∧ x ∉ t := Finset.mem_sdiff

lemma memF {α : Type} {p : α → Prop} {i : DecidablePred p} {s : Finset α} {x : α} : x ∈ s.filter p ↔ x ∈ s ∧ p x :=
  Finset.mem_filter

lemma and_wires (x : List Bool) (ps : List (ℕ × ℕ)) (h : ∀ p ∈ ps, p.1 < x.length ∧ p.2 < x.length) :
    (⟨ps.map (fun p => ⟨GateOp.and, [p.1, p.2]⟩), 0⟩ : Circuit).wires x =
      x ++ ps.map (fun p => x.getD p.1 false && x.getD p.2 false) := by
  induction ps using List.reverseRecOn with
  | nil => simp [Circuit.wires]
  | append_singleton ps p ih =>
    have ih' := ih (fun q hq => h q (by simp [hq]))
    obtain ⟨h1, h2⟩ := h p (by simp)
    rw [List.map_append, List.map_cons, List.map_nil, wires_snoc]
    unfold val
    rw [ih', List.map_append, ← List.append_assoc]
    congr 1
    simp only [List.map_cons, List.map_nil, GateOp.eval, List.all_cons, List.all_nil, id_eq, Bool.and_true]
    rw [List.getD_append _ _ _ _ h1, List.getD_append _ _ _ _ h2]

lemma memI' {α β : Type} {i : DecidableEq β} {s : Finset α} {f : α → β} {b : β} (h : b ∈ s.image f) : ∃ a ∈ s, f a = b :=
  Finset.mem_image.1 h

lemma memI'' {α β : Type} {i : DecidableEq β} {s : Finset α} {f : α → β} {b : β} (h : b ∈ s.image f) : ∃ a ∈ s, f a = b :=
  Finset.mem_image.1 h

lemma memI'.symm' {α β : Type} {i : DecidableEq β} {s : Finset α} {f : α → β} {a : α} {b : β} (h : a ∈ s) (e : f a = b) :
    b ∈ s.image f :=
  Finset.mem_image.2 ⟨a, h, e⟩

lemma memIns {α : Type} {i : DecidableEq α} {s : Finset α} {a x : α} : x ∈ insert a s ↔ x = a ∨ x ∈ s :=
  Finset.mem_insert

lemma memU' {α : Type} {i : DecidableEq α} {A B : Finset α} {x : α} : x ∈ A ∪ B ↔ x ∈ A ∨ x ∈ B :=
  Finset.mem_union

lemma cardU {α : Type} {i : DecidableEq α} {A B : Finset α} : (A ∪ B).card ≤ A.card + B.card :=
  Finset.card_union_le A B

lemma cardDis {α : Type} {i : DecidableEq α} {A B : Finset α} (h : Disjoint A B) : (A ∪ B).card = A.card + B.card :=
  Finset.card_union_of_disjoint h

set_option maxHeartbeats 0 in
lemma sample : ∀ (n c : Nat) (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c),
  (∀ e ∈ E, e.1 < e.2) → Function.Surjective color →
  (∀ Z : Finset (Fin n), (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) ↔
    ∀ i j, color i = color j → (i ∈ Z ↔ j ∈ Z)) →
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let W := Finset (Fin n)
  let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
  let neg := fun (i : Fin n) (x : W) => !(bit i x)
  let same := fun (e : Fin n × Fin n) (x : W) => bit e.1 x == bit e.2 x
  let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit ∪
    E.image same ∪ E.image (fun e x => !(same e x))
  let need := Finset.univ.image neg ∪ E.image (fun e x => neg e.1 x && neg e.2 x) ∪
    E.image (fun e x => bit e.1 x && neg e.2 x) ∪ E.image (fun e x => neg e.1 x && bit e.2 x)
  let keeps := fun A : Finset W => ∀ (S : W) (p : Nat),
    let L := (raw ∪ S.image neg).toList
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
    (∀ j, ∃ i ∈ S, color i = j) ∧ n+3*E.card-S.card ≤ p
  let comp := fun j : Fin c => Finset.univ.filter (fun i : Fin n => color i = j)
  let norm := fun x : W => x.filter (fun i => ¬ comp (color i) ⊆ x)
  let flips := fun B : Finset W => ∀ j, ∃ x ∈ B, Disjoint x (comp j) ∧ x ∪ comp j ∈ B
  let delta := fun (f : W → Bool) (j : Fin c) =>
    ((f (comp j)).toNat : Int) - ((f ∅).toNat : Int)
  let admissible := fun P : Finset W => P.image norm = P ∧
    (∀ j, ∃ z ∈ P, Disjoint z (comp j)) ∧
    ∀ f ∈ need, ∀ g : W → Bool, (g ∈ raw ∨ (g ∈ need ∧ f ≠ g)) →
      delta f = delta g → ∃ z ∈ P, f z ≠ g z
  (∀ A : Finset W, keeps A ↔ admissible (A.image norm) ∧ flips A) ∧
  (∀ (P : Finset W) (b : Nat),
    (∃ A : Finset W, A.image norm = P ∧ keeps A ∧ A.card ≤ b) ↔
      admissible P ∧ c+P.card ≤ b) ∧
  ∀ P : Finset W, admissible P → ∀ s : Fin c → W,
    (∀ j, s j ∈ P ∧ Disjoint (s j) (comp j)) →
    let B := P ∪ Finset.univ.image (fun j => s j ∪ comp j)
    B.image norm = P ∧ keeps B ∧ B.card = c+P.card := by
  intro n c E color hE hsurj hcomp W bit neg same raw need keeps comp norm flips delta admissible
  let dec : DecidableEq (W → Bool) := fun a b => Classical.propDecidable (a = b)
  let decW : DecidableEq W := fun a b => Classical.propDecidable (a = b)
  have bitT : ∀ i x, bit i x = true ↔ i ∈ x := fun i x => by simp [bit]
  have bitF : ∀ i x, bit i x = false ↔ i ∉ x := fun i x => by rw [← Bool.not_eq_true, bitT]
  have negT : ∀ i x, neg i x = true ↔ i ∉ x := fun i x => by simp [neg, bitF]
  have negF : ∀ i x, neg i x = false ↔ i ∈ x := fun i x => by simp [neg, bitT]
  have sameT : ∀ e x, same e x = true ↔ (e.1 ∈ x ↔ e.2 ∈ x) := by
    intro e x
    simp only [same, beq_iff_eq]
    rw [Bool.eq_iff_iff, bitT, bitT]
  have edgeColor : ∀ e ∈ E, color e.1 = color e.2 := by
    intro e he
    have := (hcomp (Finset.univ.filter (fun i => color i = color e.1))).2 (fun i j h => by simp [h]) e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, true_iff] at this
    exact this.symm
  have rawF : (fun _ => false : W → Bool) ∈ raw :=
    Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl (Finset.mem_insert_self _ _))))))
  have rawT : (fun _ => true : W → Bool) ∈ raw :=
    Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))))
  have rawB : ∀ i, bit i ∈ raw := fun i =>
    Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inr
      (Finset.mem_image_of_mem _ (Finset.mem_univ _)))))))
  have rawS : ∀ e ∈ E, same e ∈ raw := fun e he =>
    Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inr (Finset.mem_image.2 ⟨e, he, rfl⟩))))
  have rawD : ∀ e ∈ E, (fun x => !(same e x)) ∈ raw := fun e he =>
    Finset.mem_union.2 (Or.inr (Finset.mem_image.2 ⟨e, he, rfl⟩))
  let atom : (Fin n × Fin n) × Fin 3 → (W → Bool) := fun q =>
    ![fun x => neg q.1.1 x && neg q.1.2 x, fun x => bit q.1.1 x && neg q.1.2 x, fun x => neg q.1.1 x && bit q.1.2 x] q.2
  have a0 : ∀ e x, atom (e, 0) x = true ↔ e.1 ∉ x ∧ e.2 ∉ x := fun e x => by
    show (neg e.1 x && neg e.2 x) = true ↔ _
    rw [Bool.and_eq_true, negT, negT]
  have a1 : ∀ e x, atom (e, 1) x = true ↔ e.1 ∈ x ∧ e.2 ∉ x := fun e x => by
    show (bit e.1 x && neg e.2 x) = true ↔ _
    rw [Bool.and_eq_true, bitT, negT]
  have a2 : ∀ e x, atom (e, 2) x = true ↔ e.1 ∉ x ∧ e.2 ∈ x := fun e x => by
    show (neg e.1 x && bit e.2 x) = true ↔ _
    rw [Bool.and_eq_true, negT, bitT]
  have mComp : ∀ j i, i ∈ comp j ↔ color i = j := fun j i =>
    ⟨fun h => (PEqualNP.Outside.L_meta_127711.memF.1 h).2,
      fun h => PEqualNP.Outside.L_meta_127711.memF.2 ⟨Finset.mem_univ _, h⟩⟩
  have mNorm : ∀ (x : W) i, i ∈ (norm x : Finset (Fin n)) ↔ i ∈ (x : Finset (Fin n)) ∧ ¬ (comp (color i) ⊆ (x : Finset (Fin n))) :=
    fun x i => PEqualNP.Outside.L_meta_127711.memF
  have sub_ : ∀ (x : W) j, comp j ⊆ (x : Finset (Fin n)) ↔ ∀ i, color i = j → i ∈ (x : Finset (Fin n)) := fun x j =>
    ⟨fun h i hi => h ((mComp j i).2 hi), fun h i hi => h i ((mComp j i).1 hi)⟩
  have normNorm : ∀ x : W, norm (norm x) = norm x := by
    intro x
    refine Finset.ext (fun i => ?_)
    show i ∈ (norm (norm x) : Finset (Fin n)) ↔ i ∈ (norm x : Finset (Fin n))
    rw [mNorm (norm x)]
    refine ⟨fun h => h.1, fun h => ⟨h, fun s => ?_⟩⟩
    exact ((mNorm x i).1 h).2 (fun k hk => ((mNorm x k).1 (s hk)).1)
  have normLow : ∀ (x : W) j, (∀ i, color i = j → i ∉ (x : Finset (Fin n))) → Disjoint (norm x : Finset (Fin n)) (comp j) := by
    intro x j h
    rw [Finset.disjoint_left]
    intro i hi hc
    exact h i ((mComp j i).1 hc) ((mNorm x i).1 hi).1
  let Fl : W → W → Fin c → Prop := fun x y j =>
    (∀ i, color i = j → i ∉ (x : Finset (Fin n))) ∧
    (∀ i, i ∈ (y : Finset (Fin n)) ↔ i ∈ (x : Finset (Fin n)) ∨ color i = j)
  have normFlip : ∀ x y j, Fl x y j → norm y = norm x := by
    intro x y j ⟨d, u⟩
    refine Finset.ext (fun i => ?_)
    show i ∈ (norm y : Finset (Fin n)) ↔ i ∈ (norm x : Finset (Fin n))
    rw [mNorm, mNorm, sub_, sub_, u]
    by_cases h : color i = j
    · refine iff_of_false (fun k => k.2 (fun i' hi' => (u i').2 (Or.inr (hi'.trans h)))) (fun k => d i h k.1)
    · have e : ∀ i', color i' = color i → (i' ∈ (y : Finset (Fin n)) ↔ i' ∈ (x : Finset (Fin n))) := fun i' hi' =>
        (u i').trans (or_iff_left (fun k => h (hi'.symm.trans k)))
      refine and_congr (or_iff_left h) (not_congr ?_)
      exact ⟨fun k i' hi' => (e i' hi').1 (k i' hi'), fun k i' hi' => (e i' hi').2 (k i' hi')⟩
  have flipsIff : ∀ B : Finset W, flips B ↔ ∀ j, ∃ x ∈ B, ∃ y ∈ B, Fl x y j := by
    intro B
    constructor
    · intro h j
      obtain ⟨x, hx, d, u⟩ := h j
      refine ⟨x, hx, _, u, fun i hi k => Finset.disjoint_left.1 d k ((mComp j i).2 hi), fun i => ?_⟩
      exact PEqualNP.Outside.L_meta_127711.memU'.trans (or_congr_right (mComp j i))
    · intro h j
      obtain ⟨x, hx, y, hy, d, u⟩ := h j
      refine ⟨x, hx, Finset.disjoint_left.2 (fun i k m => d i ((mComp j i).1 m) k), ?_⟩
      refine Eq.subst (motive := fun z : W => z ∈ B) ?_ hy
      refine Finset.ext (fun i => ?_)
      exact (u i).trans (PEqualNP.Outside.L_meta_127711.memU'.trans (or_congr_right (mComp j i))).symm
  let Good : (W → Bool) → Prop := fun f =>
    (∀ x y j, Fl x y j → ((f y).toNat : Int) - (f x).toNat = delta f j) ∧
    (∀ x, ((f x).toNat : Int) - (f (norm x)).toNat =
      ∑ j ∈ Finset.univ.filter (fun j => comp j ⊆ (x : Finset (Fin n))), delta f j)
  have goodConst : ∀ f : W → Bool, (∀ x y, f x = f y) → Good f := by
    intro f h
    have d0 : ∀ j, delta f j = 0 := fun j => by
      show ((f (comp j)).toNat : Int) - ((f ∅).toNat : Int) = 0
      rw [h (comp j) ∅, sub_self]
    constructor
    · intro x y j _
      rw [d0, h y x, sub_self]
    · intro x
      rw [h x (norm x), sub_self, Finset.sum_eq_zero (fun j _ => d0 j)]
  have goodLocal : ∀ (f : W → Bool) (k : Fin c),
      (∀ x y : W, (∀ i, color i = k → (i ∈ (x : Finset (Fin n)) ↔ i ∈ (y : Finset (Fin n)))) → f x = f y) → Good f := by
    intro f k loc
    have d0 : ∀ j, j ≠ k → delta f j = 0 := fun j hj => by
      show ((f (comp j)).toNat : Int) - ((f ∅).toNat : Int) = 0
      rw [loc (comp j) ∅ (fun i hi => iff_of_false (fun m => hj (((mComp j i).1 m).symm.trans hi)) (Finset.notMem_empty i)), sub_self]
    have full : ∀ x : W, (∀ i, color i = k → i ∈ (x : Finset (Fin n))) → f x = f (comp k) := fun x h =>
      loc _ _ (fun i hi => iff_of_true (h i hi) ((mComp k i).2 hi))
    have low : ∀ x : W, (∀ i, color i = k → i ∉ (x : Finset (Fin n))) → f x = f ∅ := fun x h =>
      loc _ _ (fun i hi => iff_of_false (h i hi) (Finset.notMem_empty i))
    constructor
    · intro x y j ⟨d, u⟩
      by_cases h : j = k
      · subst h
        rw [full y (fun i hi => (u i).2 (Or.inr hi)), low x d]
      · rw [d0 j h, loc y x (fun i hi => (u i).trans (or_iff_left (fun m => h (m.symm.trans hi)))), sub_self]
    · intro x
      by_cases h : comp k ⊆ (x : Finset (Fin n))
      · have a := full x ((sub_ x k).1 h)
        have b := low (norm x) (fun i hi m => ((mNorm x i).1 m).2 (by rw [hi]; exact h))
        rw [a, b, Finset.sum_eq_single_of_mem k (PEqualNP.Outside.L_meta_127711.memF.2 ⟨Finset.mem_univ _, h⟩)
          (fun j _ hj => d0 j hj)]
      · have a : f x = f (norm x) := by
          refine loc _ _ (fun i hi => ?_)
          refine Iff.symm ((mNorm x i).trans (and_iff_left ?_))
          rw [hi]; exact h
        rw [a, sub_self, Finset.sum_eq_zero]
        intro j hj
        refine d0 j (fun e => h ?_)
        rw [← e]; exact (PEqualNP.Outside.L_meta_127711.memF.1 hj).2
  have bitLoc : ∀ (i : Fin n) (x y : W), (i ∈ (x : Finset (Fin n)) ↔ i ∈ (y : Finset (Fin n))) → bit i x = bit i y := by
    intro i x y h
    rw [Bool.eq_iff_iff, bitT, bitT]; exact h
  have sameLoc : ∀ e ∈ E, ∀ (x y : W), (∀ i, color i = color e.1 → (i ∈ (x : Finset (Fin n)) ↔ i ∈ (y : Finset (Fin n)))) →
      same e x = same e y := by
    intro e he x y h
    rw [Bool.eq_iff_iff, sameT, sameT]
    exact iff_congr (h _ rfl) (h _ (edgeColor e he).symm)
  have atomLoc : ∀ e ∈ E, ∀ k, ∀ (x y : W), (∀ i, color i = color e.1 → (i ∈ (x : Finset (Fin n)) ↔ i ∈ (y : Finset (Fin n)))) →
      atom (e, k) x = atom (e, k) y := by
    intro e he k x y h
    have p := bitLoc e.1 x y (h _ rfl)
    have q := bitLoc e.2 x y (h _ (edgeColor e he).symm)
    have n1 : neg e.1 x = neg e.1 y := by show (!(bit e.1 x)) = !(bit e.1 y); rw [p]
    have n2 : neg e.2 x = neg e.2 y := by show (!(bit e.2 x)) = !(bit e.2 y); rw [q]
    fin_cases k
    · show (neg e.1 x && neg e.2 x) = (neg e.1 y && neg e.2 y); rw [n1, n2]
    · show (bit e.1 x && neg e.2 x) = (bit e.1 y && neg e.2 y); rw [p, n2]
    · show (neg e.1 x && bit e.2 x) = (neg e.1 y && bit e.2 y); rw [n1, q]
  have needCases : ∀ f ∈ need, (∃ v, f = neg v) ∨ ∃ e ∈ E, ∃ k, f = atom (e, k) := by
    intro f hfn
    simp only [need, Finset.mem_union, Finset.mem_image] at hfn
    rcases hfn with ((⟨i, -, rfl⟩ | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨e, he, 0, rfl⟩
    · exact Or.inr ⟨e, he, 1, rfl⟩
    · exact Or.inr ⟨e, he, 2, rfl⟩
  have goodNeed : ∀ f ∈ need, Good f := by
    intro f hf
    rcases needCases f hf with ⟨v, rfl⟩ | ⟨e, he, k, rfl⟩
    · refine goodLocal _ (color v) (fun x y h => ?_)
      show (!(bit v x)) = !(bit v y)
      rw [bitLoc v x y (h v rfl)]
    · exact goodLocal _ (color e.1) (atomLoc e he k)
  have goodRaw : ∀ g ∈ raw, Good g := by
    intro g hg
    rcases Finset.mem_union.1 hg with hg | hg
    · rcases Finset.mem_union.1 hg with hg | hg
      · rcases Finset.mem_union.1 hg with hg | hg
        · rcases Finset.mem_insert.1 hg with h | h
          · exact goodConst _ (fun x y => by rw [h])
          · exact goodConst _ (fun x y => by rw [Finset.mem_singleton.1 h])
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hg
          exact goodLocal _ (color i) (fun x y h => bitLoc i x y (h i rfl))
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hg
        exact goodLocal _ (color e.1) (sameLoc e he)
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hg
      refine goodLocal _ (color e.1) (fun x y h => ?_)
      show (!(same e x)) = !(same e y)
      rw [sameLoc e he x y h]
  have toNatInj : ∀ a b : Bool, (a.toNat : Int) = b.toNat → a = b := by decide
  have notInj : ∀ i : Fin n, i ∉ (∅ : Finset (Fin n)) := fun i => Finset.notMem_empty i
  have negNeNeg : ∀ v w : Fin n, neg v = neg w → v = w := by
    intro v w h
    by_contra hne
    have q := congrFun h ({v} : Finset (Fin n))
    have a : neg v ({v} : Finset (Fin n)) = false := by
      rw [← Bool.not_eq_true, negT, not_not]; exact Finset.mem_singleton_self _
    have b : neg w ({v} : Finset (Fin n)) = true :=
      (negT _ _).2 (fun m => hne (Finset.mem_singleton.1 m).symm)
    rw [a, b] at q
    exact Bool.noConfusion q
  have dependsOn : ∀ e ∈ E, ∀ (k : Fin 3) (i : Fin n), (i = e.1 ∨ i = e.2) ↔
      ∃ x y : W, (∀ w, w ≠ i → (w ∈ (x : Finset (Fin n)) ↔ w ∈ (y : Finset (Fin n)))) ∧ atom (e, k) x ≠ atom (e, k) y := by
    intro e he k i
    have ne12 : e.1 ≠ e.2 := ne_of_lt (hE e he)
    constructor
    · intro hi
      have key : ∀ (x y : Finset (Fin n)), (∀ w, w ≠ i → (w ∈ x ↔ w ∈ y)) →
          ((atom (e, k) x = true ∧ ¬ atom (e, k) y = true)) →
          ∃ x y : W, (∀ w, w ≠ i → (w ∈ (x : Finset (Fin n)) ↔ w ∈ (y : Finset (Fin n)))) ∧ atom (e, k) x ≠ atom (e, k) y :=
        fun x y h t => ⟨x, y, h, fun q => t.2 (q ▸ t.1)⟩
      have one : ∀ u w : Fin n, w ≠ u → (w ∈ ({u} : Finset (Fin n)) ↔ w ∈ (∅ : Finset (Fin n))) := fun u w h =>
        iff_of_false (fun m => h (Finset.mem_singleton.1 m)) (notInj w)
      have two : ∀ u v w : Fin n, w ≠ v → (w ∈ ({u} : Finset (Fin n)) ↔ w ∈ (insert v {u} : Finset (Fin n))) := fun u v w h => by
        rw [Finset.mem_insert]; exact (or_iff_right h).symm
      have s1 : ∀ u : Fin n, u ∈ ({u} : Finset (Fin n)) := fun u => Finset.mem_singleton_self u
      have s2 : ∀ u v : Fin n, u ≠ v → u ∉ ({v} : Finset (Fin n)) := fun u v h m => h (Finset.mem_singleton.1 m)
      fin_cases k
      · refine key ∅ {i} (fun w h => (one i w h).symm) ⟨(a0 _ _).2 ⟨notInj _, notInj _⟩, fun t => ?_⟩
        have t' := (a0 _ _).1 t
        rcases hi with h | h
        · exact t'.1 (h ▸ s1 i)
        · exact t'.2 (h ▸ s1 i)
      · rcases hi with h | h
        · refine key {i} ∅ (one i) ⟨(a1 _ _).2 ⟨h ▸ s1 i, s2 _ _ (fun m => ne12 (h.symm.trans m.symm))⟩, fun t => ?_⟩
          exact notInj _ ((a1 _ _).1 t).1
        · refine key {e.1} (insert i {e.1}) (two e.1 i)
            ⟨(a1 _ _).2 ⟨s1 _, s2 _ _ ne12.symm⟩, fun t => ?_⟩
          exact ((a1 _ _).1 t).2 (h ▸ Finset.mem_insert_self _ _)
      · rcases hi with h | h
        · refine key {e.2} (insert i {e.2}) (two e.2 i)
            ⟨(a2 _ _).2 ⟨s2 _ _ ne12, s1 _⟩, fun t => ?_⟩
          exact ((a2 _ _).1 t).1 (h ▸ Finset.mem_insert_self _ _)
        · refine key {i} ∅ (one i) ⟨(a2 _ _).2 ⟨s2 _ _ (fun m => ne12 (m.trans h)), h ▸ s1 i⟩, fun t => ?_⟩
          exact notInj _ ((a2 _ _).1 t).2
    · rintro ⟨x, y, h, d⟩
      by_contra hno
      rw [not_or] at hno
      apply d
      have p := bitLoc e.1 x y (h _ (Ne.symm hno.1))
      have q := bitLoc e.2 x y (h _ (Ne.symm hno.2))
      have n1 : neg e.1 x = neg e.1 y := by show (!(bit e.1 x)) = !(bit e.1 y); rw [p]
      have n2 : neg e.2 x = neg e.2 y := by show (!(bit e.2 x)) = !(bit e.2 y); rw [q]
      fin_cases k
      · show (neg e.1 x && neg e.2 x) = (neg e.1 y && neg e.2 y); rw [n1, n2]
      · show (bit e.1 x && neg e.2 x) = (bit e.1 y && neg e.2 y); rw [p, n2]
      · show (neg e.1 x && bit e.2 x) = (neg e.1 y && bit e.2 y); rw [n1, q]
  have negNeAtom : ∀ v, ∀ e ∈ E, ∀ k, neg v ≠ atom (e, k) := by
    intro v e he k h
    have ne12 : e.1 ≠ e.2 := ne_of_lt (hE e he)
    obtain ⟨u, hu, uv⟩ : ∃ u, (u = e.1 ∨ u = e.2) ∧ u ≠ v := by
      by_cases q : e.1 = v
      · exact ⟨e.2, Or.inr rfl, fun r => ne12 (q.trans r.symm)⟩
      · exact ⟨e.1, Or.inl rfl, q⟩
    obtain ⟨x, y, s, d⟩ := (dependsOn e he k u).1 hu
    apply d
    rw [← h]
    show (!(bit v x)) = !(bit v y)
    rw [bitLoc v x y (s v (Ne.symm uv))]
  have atomInj : ∀ e ∈ E, ∀ e' ∈ E, ∀ k k' : Fin 3, atom (e, k) = atom (e', k') → (e, k) = (e', k') := by
    intro e he e' he' k k' h
    have mv : ∀ i, (i = e.1 ∨ i = e.2) ↔ (i = e'.1 ∨ i = e'.2) := fun i => by
      rw [dependsOn e he k i, dependsOn e' he' k' i, h]
    have ee : e = e' := by
      have l := hE e he
      have l' := hE e' he'
      have A1 := (mv e.1).1 (Or.inl rfl)
      have A2 := (mv e.2).1 (Or.inr rfl)
      have B1 := (mv e'.1).2 (Or.inl rfl)
      have B2 := (mv e'.2).2 (Or.inr rfl)
      rw [Fin.lt_def] at l l'
      simp only [Fin.ext_iff] at A1 A2 B1 B2
      refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> omega
    subst ee
    have ne12 : e.1 ≠ e.2 := ne_of_lt (hE e he)
    have s1 : ∀ u : Fin n, u ∈ ({u} : Finset (Fin n)) := fun u => Finset.mem_singleton_self u
    have s2 : ∀ u v : Fin n, u ≠ v → u ∉ ({v} : Finset (Fin n)) := fun u v h m => h (Finset.mem_singleton.1 m)
    have w : ∀ k : Fin 3, ∃ x : W, ∀ k' : Fin 3, atom (e, k') x = true → k' = k := by
      intro k
      fin_cases k
      · refine ⟨(∅ : Finset (Fin n)), fun k' t => ?_⟩
        fin_cases k'
        · rfl
        · exact absurd ((a1 _ _).1 t).1 (notInj _)
        · exact absurd ((a2 _ _).1 t).2 (notInj _)
      · refine ⟨({e.1} : Finset (Fin n)), fun k' t => ?_⟩
        fin_cases k'
        · exact absurd (s1 _) ((a0 _ _).1 t).1
        · rfl
        · exact absurd ((a2 _ _).1 t).2 (s2 _ _ ne12.symm)
      · refine ⟨({e.2} : Finset (Fin n)), fun k' t => ?_⟩
        fin_cases k'
        · exact absurd (s1 _) ((a0 _ _).1 t).2
        · exact absurd ((a1 _ _).1 t).1 (s2 _ _ ne12)
        · rfl
    have wt : ∀ k : Fin 3, ∀ x : W, (∀ k' : Fin 3, atom (e, k') x = true → k' = k) → ∃ z : W, atom (e, k) z = true ∧ ∀ k' : Fin 3, atom (e, k') z = true → k' = k := by
      intro k _ _
      fin_cases k
      · refine ⟨(∅ : Finset (Fin n)), (a0 _ _).2 ⟨notInj _, notInj _⟩, fun k' t => ?_⟩
        fin_cases k'
        · rfl
        · exact absurd ((a1 _ _).1 t).1 (notInj _)
        · exact absurd ((a2 _ _).1 t).2 (notInj _)
      · refine ⟨({e.1} : Finset (Fin n)), (a1 _ _).2 ⟨s1 _, s2 _ _ ne12.symm⟩, fun k' t => ?_⟩
        fin_cases k'
        · exact absurd (s1 _) ((a0 _ _).1 t).1
        · rfl
        · exact absurd ((a2 _ _).1 t).2 (s2 _ _ ne12.symm)
      · refine ⟨({e.2} : Finset (Fin n)), (a2 _ _).2 ⟨s2 _ _ ne12, s1 _⟩, fun k' t => ?_⟩
        fin_cases k'
        · exact absurd (s1 _) ((a0 _ _).1 t).2
        · exact absurd ((a1 _ _).1 t).1 (s2 _ _ ne12)
        · rfl
    obtain ⟨x, hx⟩ := w k
    obtain ⟨z, tz, uz⟩ := wt k x hx
    have : k' = k := uz k' (by rw [← h]; exact tz)
    rw [this]
  have build : ∀ (B : Finset W) (S : Finset (Fin n)) (p : ℕ),
      ((∀ j, ∃ i ∈ S, color i = j) ∧ n+3*E.card-S.card ≤ p) →
      ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.Monotone2 C ∧
        PEqualNP.MetaComplexity.NestedCover.ReadsBack (raw ∪ S.image neg).toList.length C ∧
        C.output < (raw ∪ S.image neg).toList.length+C.size ∧ C.size ≤ p ∧
        ∀ f ∈ need, ∃ j < (raw ∪ S.image neg).toList.length+C.size,
          ∀ x ∈ B, (C.wires ((raw ∪ S.image neg).toList.map (fun g => g x))).getD j false = f x := by
    intro B S p
    let L := (raw ∪ S.image neg).toList
    have inL : ∀ g, g ∈ raw ∨ g ∈ S.image neg → g ∈ L := fun g h => Finset.mem_toList.2 (Finset.mem_union.2 h)
    rintro ⟨meets, budget⟩
    have inRaw : ∀ g ∈ raw, g ∈ L := fun g h => inL g (Or.inl h)
    have ok0 : PEqualNP.Outside.L_meta_127711.Ok L.length [] := ⟨by simp, by simp⟩
    let Has := fun (g : List PEqualNP.CircuitLowerBounds.Gate) (f : W → Bool) => PEqualNP.Outside.L_meta_127711.Has L g f
    have three : ∀ g, PEqualNP.Outside.L_meta_127711.Ok L.length g → ∀ e : Fin n × Fin n, ∀ a b c' d e' f' : W → Bool,
        Has g a → Has g b → Has g c' → Has g d → Has g e' → Has g f' →
        (∀ x, (a x && b x) = atom (e, 0) x) → (∀ x, (c' x && d x) = atom (e, 1) x) → (∀ x, (e' x && f' x) = atom (e, 2) x) →
        ∃ g', PEqualNP.Outside.L_meta_127711.Ext L.length g g' ∧ g'.length = g.length + 3 ∧ ∀ k, Has g' (atom (e, k)) := by
      intro g ok e a b c' d e' f' ha hb hc hd he hf q0 q1 q2
      obtain ⟨g1, x1, l1, h1⟩ := PEqualNP.Outside.L_meta_127711.Has.gate ok PEqualNP.CircuitLowerBounds.GateOp.and (Or.inl rfl) ha hb
        (f := atom (e, 0)) (fun x => by rw [← q0]; simp [PEqualNP.CircuitLowerBounds.GateOp.eval])
      obtain ⟨g2, x2, l2, h2⟩ := PEqualNP.Outside.L_meta_127711.Has.gate x1.1 PEqualNP.CircuitLowerBounds.GateOp.and (Or.inl rfl)
        (hc.mono x1) (hd.mono x1) (f := atom (e, 1)) (fun x => by rw [← q1]; simp [PEqualNP.CircuitLowerBounds.GateOp.eval])
      obtain ⟨g3, x3, l3, h3⟩ := PEqualNP.Outside.L_meta_127711.Has.gate x2.1 PEqualNP.CircuitLowerBounds.GateOp.and (Or.inl rfl)
        (he.mono (x1.trans x2)) (hf.mono (x1.trans x2)) (f := atom (e, 2)) (fun x => by rw [← q2]; simp [PEqualNP.CircuitLowerBounds.GateOp.eval])
      refine ⟨g3, (x1.trans x2).trans x3, by omega, fun k => ?_⟩
      fin_cases k
      · exact h1.mono (x2.trans x3)
      · exact h2.mono x3
      · exact h3
    have val3 : ∀ (e : Fin n × Fin n) (x : W), atom (e, 0) x = (!(bit e.1 x) && !(bit e.2 x)) ∧
        atom (e, 1) x = (bit e.1 x && !(bit e.2 x)) ∧ atom (e, 2) x = (!(bit e.1 x) && bit e.2 x) :=
      fun e x => ⟨rfl, rfl, rfl⟩
    have sameBit : ∀ (e : Fin n × Fin n) (x : W), same e x = (bit e.1 x == bit e.2 x) := by
      intro e x
      rw [Bool.eq_iff_iff, sameT, beq_iff_eq, Bool.eq_iff_iff, bitT, bitT]
    have grow : ∀ m, ∀ (T : Finset (Fin n)) (F : Finset (Fin n × Fin n)) (g : List PEqualNP.CircuitLowerBounds.Gate),
        (Tᶜ).card = m → S ⊆ T → F ⊆ E → (∀ e ∈ F, e.1 ∈ T ∧ e.2 ∈ T) → PEqualNP.Outside.L_meta_127711.Ok L.length g →
        (∀ v ∈ T, Has g (neg v)) → (∀ e ∈ F, ∀ k, Has g (atom (e, k))) → g.length + S.card = 3 * F.card + T.card →
        ∃ (F' : Finset (Fin n × Fin n)) (g' : List PEqualNP.CircuitLowerBounds.Gate), F' ⊆ E ∧
          PEqualNP.Outside.L_meta_127711.Ok L.length g' ∧ (∀ v, Has g' (neg v)) ∧ (∀ e ∈ F', ∀ k, Has g' (atom (e, k))) ∧
          g'.length + S.card = 3 * F'.card + n := by
      intro m
      induction m with
      | zero =>
        intro T F g hm _ hF _ ok hn ha len
        have full : T = Finset.univ := by
          rw [Finset.card_eq_zero, Finset.compl_eq_empty_iff] at hm
          · exact hm
        refine ⟨F, g, hF, ok, fun v => hn v (full ▸ Finset.mem_univ v), ha, ?_⟩
        rw [full, Finset.card_univ, Fintype.card_fin] at len
        exact len
      | succ m ih =>
        intro T F g hm hS hF hFT ok hn ha len
        have cross : ∃ e ∈ E, ¬ (e.1 ∈ T ↔ e.2 ∈ T) := by
          by_contra hno
          have closed : ∀ e ∈ E, e.1 ∈ T ↔ e.2 ∈ T := fun e he => by
            by_contra h
            exact hno ⟨e, he, h⟩
          have inv := (hcomp T).1 closed
          have : T = Finset.univ := by
            refine Finset.eq_univ_of_forall (fun v => ?_)
            obtain ⟨s, hs, cs⟩ := meets (color v)
            exact (inv s v cs).1 (hS hs)
          rw [this, Finset.compl_univ, Finset.card_empty] at hm
          omega
        obtain ⟨e, he, hx⟩ := cross
        have eF : e ∉ F := fun h => hx (iff_of_true (hFT e h).1 (hFT e h).2)
        have bitHas : ∀ i, Has g (bit i) := fun i => PEqualNP.Outside.L_meta_127711.Has.input g (inRaw _ (rawB i))
        have sHas : Has g (same e) := PEqualNP.Outside.L_meta_127711.Has.input g (inRaw _ (rawS e he))
        have dHas : Has g (fun x => !(same e x)) := PEqualNP.Outside.L_meta_127711.Has.input g (inRaw _ (rawD e he))
        have step : ∀ v, v ∉ T → (v = e.1 ∨ v = e.2) → (∀ w, (w = e.1 ∨ w = e.2) → w ≠ v → w ∈ T) →
            ∀ g3 : List PEqualNP.CircuitLowerBounds.Gate, PEqualNP.Outside.L_meta_127711.Ext L.length g g3 → g3.length = g.length + 3 →
            (∀ k, Has g3 (atom (e, k))) → ∀ i j : Fin 3, (∀ x, (atom (e, i) x || atom (e, j) x) = neg v x) →
            ∃ (F' : Finset (Fin n × Fin n)) (g' : List PEqualNP.CircuitLowerBounds.Gate), F' ⊆ E ∧
              PEqualNP.Outside.L_meta_127711.Ok L.length g' ∧ (∀ v, Has g' (neg v)) ∧ (∀ e ∈ F', ∀ k, Has g' (atom (e, k))) ∧
              g'.length + S.card = 3 * F'.card + n := by
          intro v vT vend other g3 x3 l3 h3 i j hor
          obtain ⟨g4, x4, l4, h4⟩ := PEqualNP.Outside.L_meta_127711.Has.gate x3.1 PEqualNP.CircuitLowerBounds.GateOp.or (Or.inr rfl)
            (h3 i) (h3 j) (f := neg v) (fun x => by rw [← hor]; simp [PEqualNP.CircuitLowerBounds.GateOp.eval])
          have inT : ∀ w, (w = e.1 ∨ w = e.2) → w ∈ insert v T := by
            intro w hw
            by_cases h : w = v
            · rw [h]; exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (other w hw h)
          have cm : ((insert v T)ᶜ).card = m := by
            rw [Finset.compl_insert, Finset.card_erase_of_mem (Finset.mem_compl.2 vT), hm]
            rfl
          refine ih (insert v T) (insert e F) g4 cm (hS.trans (Finset.subset_insert _ _)) (Finset.insert_subset he hF) ?_ x4.1 ?_ ?_ ?_
          · intro f hf
            rcases Finset.mem_insert.1 hf with rfl | hf
            · exact ⟨inT _ (Or.inl rfl), inT _ (Or.inr rfl)⟩
            · exact ⟨Finset.mem_insert_of_mem (hFT f hf).1, Finset.mem_insert_of_mem (hFT f hf).2⟩
          · intro w hw
            rcases Finset.mem_insert.1 hw with rfl | hw
            · exact h4
            · exact (hn w hw).mono (x3.trans x4)
          · intro f hf k
            rcases Finset.mem_insert.1 hf with rfl | hf
            · exact (h3 k).mono x4
            · exact (ha f hf k).mono (x3.trans x4)
          · rw [Finset.card_insert_of_notMem eF, Finset.card_insert_of_notMem vT, l4, l3]
            omega
        by_cases h1 : e.1 ∈ T
        · have h2 : e.2 ∉ T := fun h => hx (iff_of_true h1 h)
          have nu := hn _ h1
          obtain ⟨g3, x3, l3, h3⟩ := three g ok e (same e) (neg e.1) (fun x => !(same e x)) (bit e.1) (fun x => !(same e x)) (neg e.1)
            sHas nu dHas (bitHas _) dHas nu
            (fun x => by
              rw [(val3 e x).1, sameBit]; show ((bit e.1 x == bit e.2 x) && !(bit e.1 x)) = _
              cases bit e.1 x <;> cases bit e.2 x <;> rfl)
            (fun x => by
              rw [(val3 e x).2.1, sameBit]
              cases bit e.1 x <;> cases bit e.2 x <;> rfl)
            (fun x => by
              rw [(val3 e x).2.2, sameBit]; show ((!(bit e.1 x == bit e.2 x)) && !(bit e.1 x)) = _
              cases bit e.1 x <;> cases bit e.2 x <;> rfl)
          refine step e.2 h2 (Or.inr rfl) (fun w hw hne => ?_) g3 x3 l3 h3 0 1 (fun x => ?_)
          · rcases hw with rfl | rfl
            · exact h1
            · exact absurd rfl hne
          · rw [(val3 e x).1, (val3 e x).2.1]
            show _ = !(bit e.2 x)
            cases bit e.1 x <;> cases bit e.2 x <;> rfl
        · have h2 : e.2 ∈ T := by
            by_contra h
            exact hx (iff_of_false h1 h)
          have nv := hn _ h2
          obtain ⟨g3, x3, l3, h3⟩ := three g ok e (same e) (neg e.2) (fun x => !(same e x)) (neg e.2) (fun x => !(same e x)) (bit e.2)
            sHas nv dHas nv dHas (bitHas _)
            (fun x => by
              rw [(val3 e x).1, sameBit]; show ((bit e.1 x == bit e.2 x) && !(bit e.2 x)) = _
              cases bit e.1 x <;> cases bit e.2 x <;> rfl)
            (fun x => by
              rw [(val3 e x).2.1, sameBit]; show ((!(bit e.1 x == bit e.2 x)) && !(bit e.2 x)) = _
              cases bit e.1 x <;> cases bit e.2 x <;> rfl)
            (fun x => by
              rw [(val3 e x).2.2, sameBit]
              cases bit e.1 x <;> cases bit e.2 x <;> rfl)
          refine step e.1 h1 (Or.inl rfl) (fun w hw hne => ?_) g3 x3 l3 h3 0 2 (fun x => ?_)
          · rcases hw with rfl | rfl
            · exact absurd rfl hne
            · exact h2
          · rw [(val3 e x).1, (val3 e x).2.2]
            show _ = !(bit e.1 x)
            cases bit e.1 x <;> cases bit e.2 x <;> rfl
    obtain ⟨F, g, hF, ok, hn, ha, len⟩ := grow _ S ∅ [] rfl (Finset.Subset.refl _) (Finset.empty_subset _) (by simp) ok0
      (fun v hv => PEqualNP.Outside.L_meta_127711.Has.input [] (inL _ (Or.inr (Finset.mem_image_of_mem _ hv))))
      (by simp) (by simp)
    have rest : ∀ R : Finset (Fin n × Fin n), R ⊆ E → Disjoint F R →
        ∃ g', PEqualNP.Outside.L_meta_127711.Ok L.length g' ∧ (∀ v, Has g' (neg v)) ∧ (∀ e ∈ F ∪ R, ∀ k, Has g' (atom (e, k))) ∧
          g'.length + S.card = 3 * (F ∪ R).card + n := by
      intro R
      induction R using Finset.induction with
      | empty =>
        intro _ _
        exact ⟨g, ok, hn, by simpa using ha, by simpa using len⟩
      | insert e R heR ih =>
        intro hsub hdis
        obtain ⟨g1, ok1, n1, at1, l1⟩ := ih ((Finset.subset_insert _ _).trans hsub)
          (Finset.disjoint_of_subset_right (Finset.subset_insert _ _) hdis)
        have he : e ∈ E := hsub (Finset.mem_insert_self _ _)
        have eF : e ∉ F := fun h => Finset.disjoint_left.1 hdis h (Finset.mem_insert_self _ _)
        have bitHas : ∀ i, Has g1 (bit i) := fun i => PEqualNP.Outside.L_meta_127711.Has.input g1 (inRaw _ (rawB i))
        obtain ⟨g3, x3, l3, h3⟩ := three g1 ok1 e (neg e.1) (neg e.2) (bit e.1) (neg e.2) (neg e.1) (bit e.2)
          (n1 _) (n1 _) (bitHas _) (n1 _) (n1 _) (bitHas _) (fun x => rfl) (fun x => rfl) (fun x => rfl)
        refine ⟨g3, x3.1, fun v => (n1 v).mono x3, ?_, ?_⟩
        · intro f hf k
          rcases Finset.mem_union.1 hf with hf | hf
          · exact (at1 f (Finset.mem_union_left _ hf) k).mono x3
          rcases Finset.mem_insert.1 hf with rfl | hf
          · exact h3 k
          · exact (at1 f (Finset.mem_union_right _ hf) k).mono x3
        · have ne : e ∉ F ∪ R := fun h => (Finset.mem_union.1 h).elim eF heR
          rw [Finset.union_insert, Finset.card_insert_of_notMem ne, l3]
          omega
    obtain ⟨g', ok', hn', ha', len'⟩ := rest (E \ F) Finset.sdiff_subset Finset.disjoint_sdiff
    have all : F ∪ (E \ F) = E := Finset.union_sdiff_of_subset hF
    rw [all] at ha' len'
    have Lpos : 0 < L.length := lt_of_le_of_lt (Nat.zero_le _) (List.idxOf_lt_length_iff.2 (inRaw _ rawF))
    have Sn : S.card ≤ n := by simpa using Finset.card_le_univ S
    refine ⟨⟨g', 0⟩, ?_, PEqualNP.Outside.L_meta_127711.reads_of_ok' ok' 0, ?_, ?_, ?_⟩
    · intro x hx
      have := ok'.1 x hx
      exact ⟨by simpa using this.1, this.2⟩
    · show 0 < L.length + g'.length
      omega
    · show g'.length ≤ p
      omega
    · intro f hf
      have out : Has g' f := by
        rcases Finset.mem_union.1 hf with hf | hf
        · rcases Finset.mem_union.1 hf with hf | hf
          · rcases Finset.mem_union.1 hf with hf | hf
            · obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hf
              exact hn' v
            · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hf
              exact ha' e he 0
          · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hf
            exact ha' e he 1
        · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hf
          exact ha' e he 2
      obtain ⟨w, hw, hv⟩ := out
      exact ⟨w, hw, fun x _ => hv x⟩
  have equiv : ∀ A : Finset W, keeps A ↔ admissible (A.image norm) ∧ flips A := by
    intro A
    constructor
    · intro hk
      have universal : ∀ L : List (W → Bool), (fun _ => false) ∈ L → (fun _ => true) ∈ L →
          (∀ f ∈ need, ∀ x ∈ A, ∀ y ∈ A, (∀ g ∈ L, g x = true → g y = true) → f x = true → f y = true) →
          ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
            PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
            C.output < L.length+C.size ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
              ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x := by
        intro L hf ht mono
        have f0 := List.idxOf_lt_length_iff.2 hf
        have t0 := List.idxOf_lt_length_iff.2 ht
        let ord := need.equivFin
        let T : Fin need.card → List (List ℕ) := fun k =>
          (A.toList.filter (fun x => decide ((ord.symm k).1 x = true))).map
            (fun x => (List.range L.length).filter (fun i => (L.map (fun g => g x)).getD i false))
        have bnd : ∀ k, ∀ term ∈ T k, ∀ i ∈ term, i < L.length := by
          intro k term hterm i hi
          obtain ⟨x, -, rfl⟩ := List.mem_map.1 hterm
          exact List.mem_range.1 (List.mem_filter.1 hi).1
        have ok0 : PEqualNP.Outside.L_meta_127711.Ok L.length [] := ⟨by simp, by simp⟩
        obtain ⟨g, o, ext, ho, hv⟩ := PEqualNP.Outside.L_meta_127711.build_many (n := L.length) _ _ f0 t0 need.card T bnd [] ok0
        have f1 := List.idxOf_lt_length_iff.2 hf
        refine ⟨⟨g, L.idxOf (fun _ => false)⟩, ?_, PEqualNP.Outside.L_meta_127711.reads_of_ok' ext.1 _, ?_, ?_⟩
        · intro h hh
          have := ext.1.1 h hh
          exact ⟨by simpa using this.1, this.2⟩
        · show L.idxOf (fun _ => false) < L.length + g.length
          omega
        · intro f hfn
          refine ⟨o (ord ⟨f, hfn⟩), ho _, fun y hy => ?_⟩
          have len : (L.map (fun g => g y)).length = L.length := List.length_map _
          have e0 := (PEqualNP.Outside.L_meta_127711.wire_of L _ hf y).2
          have e1 := (PEqualNP.Outside.L_meta_127711.wire_of L _ ht y).2
          have key := hv _ len e0 e1 (ord ⟨f, hfn⟩)
          change PEqualNP.Outside.L_meta_127711.val (L.map (fun g => g y)) g (o (ord ⟨f, hfn⟩)) = f y
          rw [key, Bool.eq_iff_iff]
          unfold PEqualNP.Outside.L_meta_127711.dnf
          rw [List.any_eq_true]
          simp only [T, Equiv.symm_apply_apply]
          constructor
          · rintro ⟨term, hterm, hall⟩
            obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hterm
            obtain ⟨hxA, hfx⟩ := List.mem_filter.1 hx
            refine mono f hfn x (Finset.mem_toList.1 hxA) y hy (fun h hh hx1 => ?_) (of_decide_eq_true hfx)
            have wx := PEqualNP.Outside.L_meta_127711.wire_of L h hh x
            have wy := PEqualNP.Outside.L_meta_127711.wire_of L h hh y
            have := List.all_eq_true.1 hall (L.idxOf h) (List.mem_filter.2 ⟨List.mem_range.2 wx.1, by rw [wx.2]; exact hx1⟩)
            rw [wy.2] at this
            exact this
          · intro hfy
            refine ⟨_, List.mem_map.2 ⟨y, List.mem_filter.2 ⟨Finset.mem_toList.2 hy, decide_eq_true hfy⟩, rfl⟩, ?_⟩
            exact List.all_eq_true.2 (fun i hi => (List.mem_filter.1 hi).2)
      have flip0 : ∀ j : Fin c, ∃ x ∈ A, Disjoint x (Finset.univ.filter (fun i => color i = j)) ∧
          x ∪ Finset.univ.filter (fun i => color i = j) ∈ A := by
        intro j
        by_contra hno
        set K := Finset.univ.filter (fun i => color i = j) with hK
        set S : Finset (Fin n) := Finset.univ.filter (fun i => color i ≠ j) with hS
        let L := (raw ∪ S.image neg).toList
        have mem : ∀ g, g ∈ raw ∨ g ∈ S.image neg → g ∈ L := fun g h => Finset.mem_toList.2 (Finset.mem_union.2 h)
        have hf : (fun _ => false : W → Bool) ∈ raw := rawF
        have ht : (fun _ => true : W → Bool) ∈ raw := rawT
        obtain ⟨C, c1, c2, c3, c4⟩ := universal L (mem _ (Or.inl hf)) (mem _ (Or.inl ht)) (by
          intro f hfn x hx y hy hle hfx
          have hbit : ∀ i, i ∈ x → i ∈ y := by
            intro i hi
            have m : bit i ∈ raw := rawB i
            exact (bitT i y).1 (hle _ (mem _ (Or.inl m)) ((bitT i x).2 hi))
          have hsame : ∀ e ∈ E, same e x = same e y := by
            intro e he
            have m1 : same e ∈ raw :=
              Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inr (Finset.mem_image.2 ⟨e, he, rfl⟩))))
            have m2 : (fun x => !(same e x)) ∈ raw :=
              Finset.mem_union.2 (Or.inr (Finset.mem_image.2 ⟨e, he, rfl⟩))
            have a := hle _ (mem _ (Or.inl m1))
            have b := hle _ (mem _ (Or.inl m2))
            cases h1 : same e x
            · rw [h1] at b
              simp only [Bool.not_false, true_implies, Bool.not_eq_true'] at b
              exact b.symm
            · exact (a h1).symm
          have hS' : ∀ i, color i ≠ j → i ∈ y → i ∈ x := by
            intro i hi hy'
            by_contra hx'
            have m : neg i ∈ S.image neg := Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩, rfl⟩
            exact (negT i y).1 (hle _ (mem _ (Or.inr m)) ((negT i x).2 hx')) hy'
          have closed : ∀ e ∈ E, e.1 ∈ y \ x ↔ e.2 ∈ y \ x := by
            intro e he
            have k : ∀ z : W, same e z = true ↔ (e.1 ∈ z ↔ e.2 ∈ z) := by
              intro z
              simp only [same, beq_iff_eq]
              rw [Bool.eq_iff_iff, bitT, bitT]
            have s' : (e.1 ∈ x ↔ e.2 ∈ x) ↔ (e.1 ∈ y ↔ e.2 ∈ y) := by
              rw [← k x, ← k y, hsame e he]
            have a := hbit e.1
            have b := hbit e.2
            have m : ∀ i, i ∈ y \ x ↔ i ∈ y ∧ i ∉ x := fun i => Finset.mem_sdiff
            rw [m, m]
            clear k hsame
            tauto
          have inv := (hcomp (y \ x)).1 closed
          have yx : y = x := by
            by_contra hne'
            have : (y \ x).Nonempty := by
              rw [Finset.sdiff_nonempty]
              intro sub
              exact hne' (Finset.Subset.antisymm sub (fun i hi => hbit i hi))
            obtain ⟨i, hi⟩ := this
            have ci : color i = j := by
              by_contra h
              obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hi
              exact h2 (hS' i h h1)
            have all : ∀ i', color i' = j → i' ∈ y \ x := fun i' h => (inv i i' (ci.trans h.symm)).1 hi
            apply hno
            refine ⟨x, hx, ?_, ?_⟩
            · rw [Finset.disjoint_right]
              intro i' h
              exact (Finset.mem_sdiff.1 (all i' (Finset.mem_filter.1 h).2)).2
            · have : x ∪ K = y := by
                ext i'
                constructor
                · intro h
                  rcases Finset.mem_union.1 h with h | h
                  · exact hbit i' h
                  · exact (Finset.mem_sdiff.1 (all i' (Finset.mem_filter.1 h).2)).1
                · intro h
                  refine Finset.mem_union.2 ?_
                  by_cases hx' : i' ∈ x
                  · exact Or.inl hx'
                  · right
                    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
                    by_contra hc'
                    exact hx' (hS' i' hc' h)
              rw [this]; exact hy
          rw [yx]; exact hfx)
        have res := (hk S C.size).1 ⟨C, c1, c2, c3, le_rfl, c4⟩
        obtain ⟨i, hi, hci⟩ := res.1 j
        exact (Finset.mem_filter.1 hi).2 hci
      have flipsA : ∀ j, ∃ x ∈ A, ∃ y ∈ A, Fl x y j := by
        intro j
        obtain ⟨x, hx, d, u⟩ := flip0 j
        refine ⟨x, hx, _, u, fun i hi k => ?_, fun i => ?_⟩
        · exact Finset.disjoint_left.1 d k (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
        · refine PEqualNP.Outside.L_meta_127711.memU'.trans (or_congr_right ?_)
          exact PEqualNP.Outside.L_meta_127711.memF.trans (and_iff_right (Finset.mem_univ i))
      let first : (Fin n × Fin n) × Fin 3 → (Fin n → W → Bool) → (W → Bool) := fun q r => ![r q.1.1, bit q.1.1, r q.1.1] q.2
      let second : (Fin n × Fin n) × Fin 3 → (Fin n → W → Bool) → (W → Bool) := fun q r => ![r q.1.2, r q.1.2, bit q.1.2] q.2
      have atomEq : ∀ q (r : Fin n → W → Bool) (x : W), (∀ i, r i x = neg i x) → atom q x = (first q r x && second q r x) := by
        rintro ⟨e, k⟩ r x h
        fin_cases k
        · show (neg e.1 x && neg e.2 x) = (r e.1 x && r e.2 x); rw [h, h]
        · show (bit e.1 x && neg e.2 x) = (bit e.1 x && r e.2 x); rw [h]
        · show (neg e.1 x && bit e.2 x) = (r e.1 x && bit e.2 x); rw [h]
      let Q := E ×ˢ (Finset.univ : Finset (Fin 3))
      have cardQ : Q.card = 3 * E.card := by simp [Q, mul_comm]
      have small : ∀ (S : Finset (Fin n)) (r : Fin n → W → Bool) (R0 : Finset ((Fin n × Fin n) × Fin 3)) (v0 : W → Bool),
          v0 ∈ raw → (∀ i, r i ∈ raw ∨ r i ∈ S.image neg) → (∀ i, ∀ x ∈ A, r i x = neg i x) →
          ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
            PEqualNP.MetaComplexity.Monotone2 C ∧
            PEqualNP.MetaComplexity.NestedCover.ReadsBack (raw ∪ S.image neg).toList.length C ∧
            C.output < (raw ∪ S.image neg).toList.length+C.size ∧ C.size = R0.card ∧
            (∀ h, h ∈ raw ∨ h ∈ S.image neg → ∃ j < (raw ∪ S.image neg).toList.length+C.size,
              ∀ x : W, (C.wires ((raw ∪ S.image neg).toList.map (fun g => g x))).getD j false = h x) ∧
            (∀ q ∈ R0, ∃ j < (raw ∪ S.image neg).toList.length+C.size,
              ∀ x ∈ A, (C.wires ((raw ∪ S.image neg).toList.map (fun g => g x))).getD j false = atom q x) := by
        intro S r R0 v0 hv0 hr hrA
        let L := (raw ∪ S.image neg).toList
        have mem : ∀ g, g ∈ raw ∨ g ∈ S.image neg → g ∈ L := fun g h => Finset.mem_toList.2 (Finset.mem_union.2 h)
        have firstL : ∀ q', first q' r ∈ L := by
          rintro ⟨e, k⟩
          fin_cases k
          · exact mem _ (hr _)
          · exact mem _ (Or.inl (rawB _))
          · exact mem _ (hr _)
        have secondL : ∀ q', second q' r ∈ L := by
          rintro ⟨e, k⟩
          fin_cases k
          · exact mem _ (hr _)
          · exact mem _ (hr _)
          · exact mem _ (Or.inl (rawB _))
        let R := R0.toList
        let ps : List (ℕ × ℕ) := R.map (fun q' => (L.idxOf (first q' r), L.idxOf (second q' r)))
        let gates : List PEqualNP.CircuitLowerBounds.Gate := ps.map (fun p => ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [p.1, p.2]⟩)
        let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨gates, 0⟩
        have psb : ∀ p ∈ ps, p.1 < L.length ∧ p.2 < L.length := by
          intro p hp
          obtain ⟨q', -, rfl⟩ := List.mem_map.1 hp
          exact ⟨List.idxOf_lt_length_iff.2 (firstL q'), List.idxOf_lt_length_iff.2 (secondL q')⟩
        have size : C.size = R0.card := by
          show gates.length = _
          simp only [gates, ps, R, List.length_map, Finset.length_toList]
        have Lpos : 0 < L.length := lt_of_le_of_lt (Nat.zero_le _) (List.idxOf_lt_length_iff.2 (mem v0 (Or.inl hv0)))
        have wiresC : ∀ x : W, C.wires (L.map (fun g => g x)) =
            L.map (fun g => g x) ++ ps.map (fun p => (L.map (fun g => g x)).getD p.1 false && (L.map (fun g => g x)).getD p.2 false) := by
          intro x
          refine PEqualNP.Outside.L_meta_127711.and_wires _ ps (fun p hp => ?_)
          rw [List.length_map]
          exact psb p hp
        refine ⟨C, ?_, ?_, ?_, size, ?_, ?_⟩
        · intro h hh
          obtain ⟨p, -, rfl⟩ := List.mem_map.1 hh
          exact ⟨by simp, by simp⟩
        · intro j hj i hi
          have hj' : j < gates.length := hj
          have e : PEqualNP.MetaComplexity.NestedCover.gateAt C j = gates[j] := by
            simp [PEqualNP.MetaComplexity.NestedCover.gateAt, C, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
          rw [e] at hi
          have : gates[j] ∈ gates := List.getElem_mem _
          obtain ⟨p, hp, ep⟩ := List.mem_map.1 this
          rw [← ep] at hi
          simp at hi
          have := psb p hp
          change i < L.length + j
          omega
        · show 0 < L.length + C.size
          omega
        · intro h hh
          have w := List.idxOf_lt_length_iff.2 (mem h hh)
          refine ⟨L.idxOf h, lt_of_lt_of_le w (Nat.le_add_right _ _), fun x => ?_⟩
          rw [wiresC, List.getD_append _ _ _ _ (by rw [List.length_map]; exact w)]
          exact (PEqualNP.Outside.L_meta_127711.wire_of L h (mem h hh) x).2
        · intro q' hq'
          have inR : q' ∈ R := Finset.mem_toList.2 hq'
          have m := List.idxOf_lt_length_iff.2 inR
          refine ⟨L.length + R.idxOf q', ?_, fun x hx => ?_⟩
          · have : C.size = R.length := by show gates.length = _; simp [gates, ps]
            show L.length + R.idxOf q' < L.length + C.size
            omega
          · rw [wiresC, List.getD_append_right _ _ _ _ (by rw [List.length_map]; omega), List.length_map,
              Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD]
            simp only [ps, List.map_map, List.getElem?_map, List.getElem?_eq_getElem m, List.getElem_idxOf, Option.map_some,
              Option.getD_some, Function.comp]
            rw [(PEqualNP.Outside.L_meta_127711.wire_of L _ (firstL q') x).2,
              (PEqualNP.Outside.L_meta_127711.wire_of L _ (secondL q') x).2, atomEq q' r x (fun i => hrA i x hx)]
      have inQ : ∀ e ∈ E, ∀ k : Fin 3, (e, k) ∈ Q := fun e he k => Finset.mem_product.2 ⟨he, Finset.mem_univ _⟩
      have noAtom : ∀ e ∈ E, ∀ k : Fin 3, ∀ g : W → Bool,
          (g ∈ raw ∨ (∃ w, g = neg w) ∨ ∃ e' ∈ E, ∃ k' : Fin 3, (e', k') ≠ (e, k) ∧ g = atom (e', k')) →
          (∀ x ∈ A, atom (e, k) x = g x) → False := by
        intro e he k g hg eqA
        have hq := inQ e he k
        obtain ⟨C, c1, c2, c3, size, inputs, atoms⟩ := small Finset.univ neg (Q.erase (e, k)) _ rawF
          (fun i => Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ _))) (fun _ _ _ => rfl)
        have size' : C.size = 3 * E.card - 1 := by
          rw [size, Finset.card_erase_of_mem hq, cardQ]
        have res := (hk Finset.univ (3 * E.card - 1)).1 (by
          refine ⟨C, c1, c2, c3, size'.le, fun f hf => ?_⟩
          have atomCase : ∀ e' ∈ E, ∀ k' : Fin 3, ∃ j < (raw ∪ Finset.univ.image neg).toList.length + C.size,
              ∀ x ∈ A, (C.wires ((raw ∪ Finset.univ.image neg).toList.map (fun g => g x))).getD j false = atom (e', k') x := by
            intro e' he' k'
            by_cases h : (e', k') = (e, k)
            · rcases hg with hg | ⟨w, rfl⟩ | ⟨e2, he2, k2, ne2, rfl⟩
              · obtain ⟨j, hj, w⟩ := inputs g (Or.inl hg)
                exact ⟨j, hj, fun x hx => (w x).trans (h ▸ (eqA x hx).symm)⟩
              · obtain ⟨j, hj, w'⟩ := inputs (neg w) (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
                exact ⟨j, hj, fun x hx => (w' x).trans (h ▸ (eqA x hx).symm)⟩
              · obtain ⟨j, hj, w⟩ := atoms (e2, k2) (Finset.mem_erase.2 ⟨ne2, inQ e2 he2 k2⟩)
                exact ⟨j, hj, fun x hx => (w x hx).trans (h ▸ (eqA x hx).symm)⟩
            · exact atoms (e', k') (Finset.mem_erase.2 ⟨h, inQ e' he' k'⟩)
          rcases needCases f hf with ⟨v, rfl⟩ | ⟨e', he', k', rfl⟩
          · obtain ⟨j, hj, w⟩ := inputs (neg v) (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
            exact ⟨j, hj, fun x _ => w x⟩
          · exact atomCase e' he' k')
        have epos : 0 < E.card := Finset.card_pos.2 ⟨e, he⟩
        have := res.2
        rw [Finset.card_univ, Fintype.card_fin] at this
        omega
      have noNeg : ∀ v : Fin n, ∀ g : W → Bool, (g ∈ raw ∨ ∃ w, w ≠ v ∧ g = neg w) →
          (∀ x ∈ A, neg v x = g x) → False := by
        intro v g hg eqA
        let S : Finset (Fin n) := Finset.univ.erase v
        let r : Fin n → W → Bool := fun i => if i = v then g else neg i
        have negS : ∀ i, i ≠ v → neg i ∈ S.image neg := fun i h =>
          Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩)
        have gL : g ∈ raw ∨ g ∈ S.image neg := by
          rcases hg with hg | ⟨w, hw, rfl⟩
          · exact Or.inl hg
          · exact Or.inr (negS w hw)
        obtain ⟨C, c1, c2, c3, size, inputs, atoms⟩ := small S r Q _ rawF
          (fun i => by
            by_cases h : i = v
            · have : r i = g := ite_eq_left h
              rw [this]; exact gL
            · have : r i = neg i := ite_eq_right h
              rw [this]; exact Or.inr (negS i h))
          (fun i x hx => by
            by_cases h : i = v
            · have : r i = g := ite_eq_left h
              rw [this, h]; exact (eqA x hx).symm
            · have : r i = neg i := ite_eq_right h
              rw [this])
        have res := (hk S (3 * E.card)).1 (by
          refine ⟨C, c1, c2, c3, (size.trans cardQ).le, fun f hf => ?_⟩
          rcases needCases f hf with ⟨u, rfl⟩ | ⟨e', he', k', rfl⟩
          · by_cases h : u = v
            · obtain ⟨j, hj, w⟩ := inputs g gL
              exact ⟨j, hj, fun x hx => (w x).trans (h ▸ (eqA x hx).symm)⟩
            · obtain ⟨j, hj, w⟩ := inputs (neg u) (Or.inr (negS u h))
              exact ⟨j, hj, fun x _ => w x⟩
          · exact atoms (e', k') (inQ e' he' k'))
        have Sc : S.card = n - 1 := by
          show (Finset.univ.erase v).card = n - 1
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        have npos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) v.isLt
        have := res.2
        omega
      have cheap : ∀ f ∈ need, ∀ g : W → Bool, (g ∈ raw ∨ (g ∈ need ∧ f ≠ g)) → (∀ x ∈ A, f x = g x) → False := by
        intro f hf g hg eqA
        rcases needCases f hf with ⟨v, rfl⟩ | ⟨e, he, k, rfl⟩
        · rcases hg with hg | ⟨hg, ne'⟩
          · exact noNeg v g (Or.inl hg) eqA
          rcases needCases g hg with ⟨w, rfl⟩ | ⟨e, he, k, rfl⟩
          · exact noNeg v _ (Or.inr ⟨w, fun h => ne' (by rw [h]), rfl⟩) eqA
          · exact noAtom e he k (neg v) (Or.inr (Or.inl ⟨v, rfl⟩)) (fun x hx => (eqA x hx).symm)
        · refine noAtom e he k g ?_ eqA
          rcases hg with hg | ⟨hg, ne'⟩
          · exact Or.inl hg
          rcases needCases g hg with ⟨w, rfl⟩ | ⟨e', he', k', rfl⟩
          · exact Or.inr (Or.inl ⟨w, rfl⟩)
          · exact Or.inr (Or.inr ⟨e', he', k', fun h => ne' (by rw [h]), rfl⟩)
      refine ⟨⟨?_, ?_, ?_⟩, (flipsIff A).2 flipsA⟩
      · refine Finset.ext (fun z => ⟨fun h => ?_, fun h => ?_⟩)
        · obtain ⟨y, hy, rfl⟩ := PEqualNP.Outside.L_meta_127711.memI'' h
          obtain ⟨x, hx, rfl⟩ := PEqualNP.Outside.L_meta_127711.memI'' hy
          rw [normNorm]
          exact PEqualNP.Outside.L_meta_127711.memI'.symm' hx rfl
        · obtain ⟨x, hx, rfl⟩ := PEqualNP.Outside.L_meta_127711.memI'' h
          exact PEqualNP.Outside.L_meta_127711.memI'.symm' h (normNorm x)
      · intro j
        obtain ⟨x, hx, -, -, d, -⟩ := flipsA j
        exact ⟨norm x, PEqualNP.Outside.L_meta_127711.memI'.symm' hx rfl, normLow x j d⟩
      · intro f hf g hg hd
        by_contra hno
        refine cheap f hf g hg (fun x hx => ?_)
        have same_ : f (norm x) = g (norm x) := by
          by_contra h
          exact hno ⟨norm x, PEqualNP.Outside.L_meta_127711.memI'.symm' hx rfl, h⟩
        have Gg : Good g := by
          rcases hg with hg | hg
          · exact goodRaw g hg
          · exact goodNeed g hg.1
        have p := (goodNeed f hf).2 x
        have q := Gg.2 x
        rw [hd] at p
        have r := p.trans q.symm
        rw [same_] at r
        exact toNatInj _ _ (sub_left_inj.1 r)
    · rintro ⟨⟨-, -, adm⟩, fl⟩ S p
      intro L
      have flipsA := (flipsIff A).1 fl
      let Eq' : (W → Bool) → (W → Bool) → Prop := fun f g => ∀ x ∈ A, f x = g x
      have distinct : ∀ f ∈ need, ∀ g : W → Bool, (g ∈ raw ∨ (g ∈ need ∧ f ≠ g)) → ¬ Eq' f g := by
        intro f hf g hg heq
        have Gg : Good g := by
          rcases hg with hg | hg
          · exact goodRaw g hg
          · exact goodNeed g hg.1
        by_cases hd : delta f = delta g
        · obtain ⟨z, hz, d⟩ := adm f hf g hg hd
          obtain ⟨x, hx, rfl⟩ := PEqualNP.Outside.L_meta_127711.memI'' hz
          have p := (goodNeed f hf).2 x
          have q := Gg.2 x
          rw [hd] at p
          have r := p.trans q.symm
          rw [heq x hx] at r
          exact d (toNatInj _ _ (sub_right_inj.1 r))
        · obtain ⟨j, hj⟩ := Function.ne_iff.1 hd
          obtain ⟨x, hx, y, hy, F⟩ := flipsA j
          apply hj
          rw [← (goodNeed f hf).1 x y j F, ← Gg.1 x y j F, heq x hx, heq y hy]
      have inL : ∀ g, g ∈ raw ∨ g ∈ S.image neg → g ∈ L := fun g h => Finset.mem_toList.2 (Finset.mem_union.2 h)
      have ofL : ∀ g ∈ L, g ∈ raw ∨ ∃ s ∈ S, neg s = g := fun g hg =>
        (Finset.mem_union.1 (Finset.mem_toList.1 hg)).imp id Finset.mem_image.1
      have needNeg : ∀ v, neg v ∈ need := fun v =>
        Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl
          (Finset.mem_image_of_mem _ (Finset.mem_univ _)))))))
      have needAtom : ∀ e ∈ E, ∀ k, atom (e, k) ∈ need := by
        intro e he k
        fin_cases k
        · exact Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inr (Finset.mem_image.2 ⟨e, he, rfl⟩))))))
        · exact Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inr (Finset.mem_image.2 ⟨e, he, rfl⟩))))
        · exact Finset.mem_union.2 (Or.inr (Finset.mem_image.2 ⟨e, he, rfl⟩))
      have negneg : ∀ v w, Eq' (neg v) (neg w) → v = w := by
        intro v w he
        by_contra hne'
        exact distinct _ (needNeg v) _ (Or.inr ⟨needNeg w, fun h => hne' (negNeNeg v w h)⟩) he
      have negAtom : ∀ v, ∀ e ∈ E, ∀ k, ¬ Eq' (neg v) (atom (e, k)) := fun v e he k =>
        distinct _ (needNeg v) _ (Or.inr ⟨needAtom e he k, negNeAtom v e he k⟩)
      have negRaw : ∀ v, ∀ g ∈ raw, ¬ Eq' (neg v) g := fun v g hg => distinct _ (needNeg v) g (Or.inl hg)
      have atomRaw : ∀ e ∈ E, ∀ k, ∀ g, g ∈ raw ∨ (∃ i, g = neg i) → ¬ Eq' (atom (e, k)) g := by
        intro e he k g hg
        refine distinct _ (needAtom e he k) g ?_
        rcases hg with hg | ⟨i, rfl⟩
        · exact Or.inl hg
        · exact Or.inr ⟨needNeg i, (negNeAtom i e he k).symm⟩
      have atomAtom : ∀ e ∈ E, ∀ e' ∈ E, ∀ k k', Eq' (atom (e, k)) (atom (e', k')) → (e, k) = (e', k') := by
        intro e he e' he' k k' heq
        by_contra hne'
        exact distinct _ (needAtom e he k) _
          (Or.inr ⟨needAtom e' he' k', fun h => hne' (atomInj e he e' he' k k' h)⟩) heq
      constructor
      · rintro ⟨C, mono, -, -, size, comp_⟩
        have meets : ∀ j : Fin c, ∃ i ∈ S, color i = j := by
          intro j
          by_contra hno
          obtain ⟨v, hv⟩ := hsurj j
          obtain ⟨X, hX, Y, hY, d, u⟩ := flipsA j
          obtain ⟨w, -, hw⟩ := comp_ (neg v) (needNeg v)
          have r0 := hw _ hX
          have r1 := hw _ hY
          have n0 : neg v X = true := (negT _ _).2 (d v hv)
          have n1 : neg v Y = false := by
            rw [← Bool.not_eq_true, negT, not_not]; exact (u v).2 (Or.inr hv)
          rw [n0] at r0
          rw [n1] at r1
          have keepOut : ∀ i, color i ≠ j → (i ∈ (Y : Finset (Fin n)) ↔ i ∈ (X : Finset (Fin n))) := fun i h =>
            (u i).trans (or_iff_left h)
          have sameInv : ∀ e ∈ E, same e Y = same e X := by
            intro e he
            by_cases h : color e.1 = j
            · have h2 : color e.2 = j := (edgeColor e he).symm.trans h
              rw [Bool.eq_iff_iff, sameT, sameT]
              exact iff_of_true (iff_of_true ((u _).2 (Or.inr h)) ((u _).2 (Or.inr h2)))
                (iff_of_false (d _ h) (d _ h2))
            · exact sameLoc e he Y X (fun i hi => keepOut i (fun k => h (hi.symm.trans k)))
          have up : ∀ i, (L.map (fun g : W → Bool => g X)).getD i false = true →
              (L.map (fun g : W → Bool => g Y)).getD i false = true := by
            intro i hi
            by_cases hlt : i < L.length
            swap
            · rw [List.getD_eq_default _ _ (by rw [List.length_map]; omega)] at hi
              exact Bool.noConfusion hi
            rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt] at hi ⊢
            change L[i] X = true at hi
            change L[i] Y = true
            rcases ofL _ (List.getElem_mem hlt) with hg | ⟨s, hs, e⟩
            · rcases Finset.mem_union.1 hg with hg | hg
              · rcases Finset.mem_union.1 hg with hg | hg
                · rcases Finset.mem_union.1 hg with hg | hg
                  · rcases Finset.mem_insert.1 hg with e | hg
                    · rw [e] at hi; exact Bool.noConfusion hi
                    · rw [Finset.mem_singleton.1 hg]
                  · obtain ⟨i', -, e⟩ := Finset.mem_image.1 hg
                    rw [← e] at hi ⊢
                    exact (bitT _ _).2 ((u _).2 (Or.inl ((bitT _ _).1 hi)))
                · obtain ⟨f, hf, e⟩ := Finset.mem_image.1 hg
                  rw [← e] at hi ⊢
                  rw [sameInv f hf]; exact hi
              · obtain ⟨f, hf, e⟩ := Finset.mem_image.1 hg
                rw [← e] at hi ⊢
                show (!(same f Y)) = true
                rw [sameInv f hf]; exact hi
            · rw [← e] at hi ⊢
              have : color s ≠ j := fun h => hno ⟨s, hs, h⟩
              refine (negT _ _).2 (fun m => ?_)
              exact (negT _ _).1 hi ((keepOut s this).1 m)
          have gk : ∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or :=
            fun g hg => by simpa using (mono g hg).1
          have := PEqualNP.Outside.L_meta_127711.circuit_mono C.gates gk
            (L.map (fun g : W → Bool => g X)) (L.map (fun g : W → Bool => g Y))
            (by rw [List.length_map, List.length_map]) up w r0
          have h3 : (C.wires (L.map (fun g : W → Bool => g Y))).getD w false = true := this
          rw [r1] at h3
          exact Bool.noConfusion h3
        refine ⟨meets, ?_⟩
        let N : Finset (Fin n ⊕ ((Fin n × Fin n) × Fin 3)) := (Sᶜ).disjSum (E ×ˢ (Finset.univ : Finset (Fin 3)))
        let fn : Fin n ⊕ ((Fin n × Fin n) × Fin 3) → (W → Bool) := Sum.elim neg atom
        have fnNeed : ∀ q ∈ N, fn q ∈ need := by
          rintro (v | ⟨e, k⟩) hq
          · exact needNeg v
          · exact needAtom e (Finset.mem_product.1 (Finset.inr_mem_disjSum.1 hq)).1 k
        have notInput : ∀ q ∈ N, ∀ g ∈ L, ¬ Eq' (fn q) g := by
          rintro (v | ⟨e, k⟩) hq g hg heq
          · have vS : v ∉ S := Finset.mem_compl.1 (Finset.inl_mem_disjSum.1 hq)
            rcases ofL g hg with h | ⟨s, hs, rfl⟩
            · exact negRaw v g h heq
            · exact vS ((negneg v s heq) ▸ hs)
          · have he := (Finset.mem_product.1 (Finset.inr_mem_disjSum.1 hq)).1
            rcases ofL g hg with h | ⟨s, -, rfl⟩
            · exact atomRaw e he k g (Or.inl h) heq
            · exact atomRaw e he k _ (Or.inr ⟨s, rfl⟩) heq
        have distinct : ∀ q ∈ N, ∀ q' ∈ N, Eq' (fn q) (fn q') → q = q' := by
          rintro (v | ⟨e, k⟩) hq (w | ⟨e', k'⟩) hq' heq
          · rw [negneg v w heq]
          · exact absurd heq (negAtom v e' (Finset.mem_product.1 (Finset.inr_mem_disjSum.1 hq')).1 k')
          · exact absurd (fun x hx => (heq x hx).symm)
              (negAtom w e (Finset.mem_product.1 (Finset.inr_mem_disjSum.1 hq)).1 k)
          · rw [atomAtom e (Finset.mem_product.1 (Finset.inr_mem_disjSum.1 hq)).1 e'
              (Finset.mem_product.1 (Finset.inr_mem_disjSum.1 hq')).1 k k' heq]
        have wire : ∀ q : ↥N, ∃ j, j < L.length + C.size ∧ ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = fn q.1 x :=
          fun q => comp_ _ (fnNeed q.1 q.2)
        choose wj hlt hval using wire
        have high : ∀ q, L.length ≤ wj q := by
          intro q
          by_contra hc
          have hc' : wj q < L.length := not_le.1 hc
          refine notInput q.1 q.2 (L[wj q]) (List.getElem_mem hc') (fun x hx => ?_)
          rw [← hval q x hx]
          have := PEqualNP.Outside.L_meta_127711.val_input (L.map (fun g => g x)) C.gates (wj q) (by rw [List.length_map]; exact hc')
          change (C.wires (L.map (fun g => g x))).getD (wj q) false = _ at this
          rw [this, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hc']
          rfl
        let slot : ↥N → Fin C.size := fun q => ⟨wj q - L.length, by have := hlt q; have := high q; omega⟩
        have inj : Function.Injective slot := by
          intro q q' e
          have e' : wj q = wj q' := by
            have := congrArg Fin.val e
            have h1 := high q
            have h2 := high q'
            simp only [slot] at this
            omega
          exact Subtype.ext (distinct q.1 q.2 q'.1 q'.2 (fun x hx => by rw [← hval q x hx, ← hval q' x hx, e']))
        have count := Fintype.card_le_of_injective slot inj
        rw [Fintype.card_coe, Fintype.card_fin] at count
        have cardN : N.card = (n - S.card) + 3 * E.card := by
          simp only [N, Finset.card_disjSum, Finset.card_product, Finset.card_univ, Fintype.card_fin]
          rw [Finset.card_compl, Fintype.card_fin]
          ring
        have : S.card ≤ n := by simpa using Finset.card_le_univ S
        omega
      · intro h
        exact build A S p h
  have third : ∀ P : Finset W, admissible P → ∀ s : Fin c → W,
      (∀ j, s j ∈ P ∧ Disjoint (s j : Finset (Fin n)) (comp j)) →
      ∃ B : Finset W, B = P ∪ Finset.univ.image (fun j => ((s j : Finset (Fin n)) ∪ comp j : W)) ∧
        B.image norm = P ∧ keeps B ∧ B.card = c+P.card := by
    intro P adm s hs
    let up : Fin c → W := fun j => ((s j : Finset (Fin n)) ∪ comp j : W)
    refine ⟨_, rfl, ?_⟩
    have mU : ∀ j i, i ∈ (up j : Finset (Fin n)) ↔ i ∈ (s j : Finset (Fin n)) ∨ color i = j := fun j i =>
      PEqualNP.Outside.L_meta_127711.memU'.trans (or_congr_right (mComp j i))
    have F : ∀ j, Fl (s j) (up j) j := fun j =>
      ⟨fun i hi k => Finset.disjoint_left.1 (hs j).2 k ((mComp j i).2 hi), mU j⟩
    have fix : ∀ z ∈ P, norm z = z := by
      intro z hz
      have : z ∈ P.image norm := by rw [adm.1]; exact hz
      obtain ⟨x, -, rfl⟩ := PEqualNP.Outside.L_meta_127711.memI'' this
      exact normNorm x
    have notP : ∀ j, up j ∉ P := by
      intro j h
      obtain ⟨v, hv⟩ := hsurj j
      have m : v ∈ (norm (up j) : Finset (Fin n)) := by
        rw [fix _ h]; exact (mU j v).2 (Or.inr hv)
      refine ((mNorm _ v).1 m).2 ?_
      rw [hv]
      exact (sub_ _ j).2 (fun i hi => (mU j i).2 (Or.inr hi))
    have inj : Function.Injective up := by
      intro i j h
      by_contra hne'
      have nij : s i = s j := by
        have a := normFlip _ _ _ (F i)
        have b := normFlip _ _ _ (F j)
        rw [h, b, fix _ (hs i).1, fix _ (hs j).1] at a
        exact a.symm
      obtain ⟨v, hv⟩ := hsurj i
      have m : v ∈ (up j : Finset (Fin n)) := by
        rw [← h]; exact (mU i v).2 (Or.inr hv)
      rcases (mU j v).1 m with k | k
      · rw [← nij] at k
        exact (F i).1 v hv k
      · exact hne' (hv.symm.trans k)
    have img : (P ∪ Finset.univ.image up).image norm = P := by
      refine Finset.ext (fun z => ⟨fun h => ?_, fun h => ?_⟩)
      · obtain ⟨x, hx, rfl⟩ := PEqualNP.Outside.L_meta_127711.memI'' h
        rcases PEqualNP.Outside.L_meta_127711.memU'.1 hx with k | k
        · rw [fix x k]; exact k
        · obtain ⟨j, -, rfl⟩ := PEqualNP.Outside.L_meta_127711.memI'' k
          rw [normFlip _ _ _ (F j), fix _ (hs j).1]
          exact (hs j).1
      · exact PEqualNP.Outside.L_meta_127711.memI'.symm' (PEqualNP.Outside.L_meta_127711.memU'.2 (Or.inl h)) (fix z h)
    refine ⟨img, ?_, ?_⟩
    · refine (equiv _).2 ⟨?_, (flipsIff _).2 (fun j => ?_)⟩
      · exact Eq.subst (motive := admissible) img.symm adm
      · refine ⟨s j, PEqualNP.Outside.L_meta_127711.memU'.2 (Or.inl (hs j).1), up j,
          PEqualNP.Outside.L_meta_127711.memU'.2 (Or.inr (PEqualNP.Outside.L_meta_127711.memI'.symm' (Finset.mem_univ j) rfl)), F j⟩
    · have dis : Disjoint P (Finset.univ.image up) := by
        rw [Finset.disjoint_right]
        intro z hz
        obtain ⟨j, -, rfl⟩ := PEqualNP.Outside.L_meta_127711.memI'' hz
        exact notP j
      refine (PEqualNP.Outside.L_meta_127711.cardDis dis).trans ?_
      rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin, Nat.add_comm]
  refine ⟨equiv, fun P b => ?_, ?_⟩
  swap
  · intro P adm s hs B
    obtain ⟨B', e, h⟩ := third P adm s hs
    have : B' = B := by
      rw [e]
      show _ = P ∪ _
      congr!
    rw [this] at h
    exact h
  constructor
  · rintro ⟨A, rfl, hk, hb⟩
    obtain ⟨adm, fl⟩ := (equiv A).1 hk
    refine ⟨adm, le_trans ?_ hb⟩
    have ex := (flipsIff A).1 fl
    choose X hX Y hY F using ex
    let xj : Fin c → Finset (Fin n) := X
    let K : Fin c → Finset (Fin n) := fun j => Finset.univ.filter (fun i => color i = j)
    have mK : ∀ j i, i ∈ K j ↔ color i = j := fun j i => by simp [K]
    have hxj : ∀ j, xj j ∈ (A : Finset (Finset (Fin n))) := hX
    have eY : ∀ j, (Y j : Finset (Fin n)) = xj j ∪ K j := by
      intro j
      ext i
      rw [Finset.mem_union, mK]
      exact (F j).2 i
    have hflip : ∀ j, xj j ∪ K j ∈ (A : Finset (Finset (Fin n))) := fun j => eY j ▸ hY j
    have hdis : ∀ j, Disjoint (xj j) (K j) := fun j =>
      Finset.disjoint_left.2 (fun i h k => (F j).1 i ((mK j i).1 k) h)
    let Rel : Finset (Fin c) → ↥(A : Finset (Finset (Fin n))) → ↥(A : Finset (Finset (Fin n))) → Prop :=
      fun J a b => ∃ j ∈ J, a.1 = xj j ∧ b.1 = xj j ∪ K j
    let ψ : Finset (Fin c) → Finset (Fin n) → Finset (Fin n) := fun J x => x.filter (fun i => color i ∉ J)
    have psiInv : ∀ J a b, Rel J a b → ψ J a.1 = ψ J b.1 := by
      rintro J a b ⟨j, hj, h1, h2⟩
      rw [h1, h2]
      ext i
      show i ∈ (xj j).filter (fun i => color i ∉ J) ↔ i ∈ (xj j ∪ K j).filter (fun i => color i ∉ J)
      rw [Finset.mem_filter, Finset.mem_filter]
      constructor
      · rintro ⟨h, hc'⟩; exact ⟨Finset.mem_union.2 (Or.inl h), hc'⟩
      · rintro ⟨h, hc'⟩
        rcases Finset.mem_union.1 h with h | h
        · exact ⟨h, hc'⟩
        · exact absurd (((mK _ _).1 h).symm ▸ hj) hc'
    have count : ∀ J : Finset (Fin c), Nat.card (Quot (Rel J)) + J.card ≤ A.card := by
      intro J
      induction J using Finset.induction with
      | empty =>
        have : Nat.card (Quot (Rel ∅)) ≤ Nat.card ↥(A : Finset (Finset (Fin n))) :=
          Nat.card_le_card_of_surjective (Quot.mk (Rel ∅)) Quot.mk_surjective
        simpa using this
      | insert k J hkJ ih =>
        let φ : Quot (Rel J) → Quot (Rel (insert k J)) :=
          Quot.map id (fun a b ⟨j, hj, h⟩ => ⟨j, Finset.mem_insert_of_mem hj, h⟩)
        have surj : Function.Surjective φ := by
          intro q
          obtain ⟨a, rfl⟩ := Quot.mk_surjective q
          exact ⟨Quot.mk _ a, rfl⟩
        have notinj : ¬ Function.Injective φ := by
          intro inj
          let a : ↥(A : Finset (Finset (Fin n))) := ⟨xj k, hxj k⟩
          let b : ↥(A : Finset (Finset (Fin n))) := ⟨xj k ∪ K k, hflip k⟩
          have e : φ (Quot.mk _ a) = φ (Quot.mk _ b) :=
            Quot.sound ⟨k, Finset.mem_insert_self _ _, rfl, rfl⟩
          have e' := inj e
          have := congrArg (Quot.lift (fun a : ↥(A : Finset (Finset (Fin n))) => ψ J a.1) (psiInv J)) e'
          change ψ J (xj k) = ψ J (xj k ∪ K k) at this
          obtain ⟨i, hi⟩ := hsurj k
          have h2 : i ∈ ψ J (xj k ∪ K k) := by
            refine Finset.mem_filter.2 ⟨Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩), ?_⟩
            rw [hi]; exact hkJ
          rw [← this] at h2
          exact Finset.disjoint_left.1 (hdis k) (Finset.mem_filter.1 h2).1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
        have fin1 : Finite (Quot (Rel J)) := Finite.of_surjective _ Quot.mk_surjective
        have fin2 : Finite (Quot (Rel (insert k J))) := Finite.of_surjective _ Quot.mk_surjective
        have lt : Nat.card (Quot (Rel (insert k J))) < Nat.card (Quot (Rel J)) := by
          have i1 := Fintype.ofFinite (Quot (Rel J))
          have i2 := Fintype.ofFinite (Quot (Rel (insert k J)))
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
          exact Fintype.card_lt_of_surjective_not_injective φ surj notinj
        rw [Finset.card_insert_of_notMem hkJ]
        omega
    have total := count Finset.univ
    rw [Finset.card_univ, Fintype.card_fin] at total
    have normInv : ∀ a b : ↥(A : Finset (Finset (Fin n))), Rel Finset.univ a b → norm a.1 = norm b.1 := by
      rintro a b ⟨j, -, h1, h2⟩
      have e : (b.1 : W) = Y j := h2.trans (eY j).symm
      rw [e, h1]
      exact (normFlip _ _ _ (F j)).symm
    have fin1 : Finite (Quot (Rel Finset.univ)) := Finite.of_surjective _ Quot.mk_surjective
    have le : (A.image norm).card ≤ Nat.card (Quot (Rel Finset.univ)) := by
      have i1 := Fintype.ofFinite (Quot (Rel Finset.univ))
      rw [Nat.card_eq_fintype_card]
      have sub : A.image norm ⊆ Finset.univ.image
          (Quot.lift (fun a : ↥(A : Finset (Finset (Fin n))) => norm a.1) normInv) := by
        intro z hz
        obtain ⟨x, hx, rfl⟩ := PEqualNP.Outside.L_meta_127711.memI'' hz
        exact PEqualNP.Outside.L_meta_127711.memI'.symm' (a := Quot.mk _ ⟨x, hx⟩) (Finset.mem_univ _) rfl
      exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (le_of_eq Finset.card_univ))
    have cA : (A : Finset (Finset (Fin n))).card = A.card := rfl
    omega
  · rintro ⟨adm, hb⟩
    choose s hs using adm.2.1
    obtain ⟨B, -, img, hk, hc⟩ := third P adm s hs
    exact ⟨B, img, hk, hc.le.trans hb⟩

set_option maxHeartbeats 0 in
lemma pull : ∀ (n N : Nat) (E : Finset (Fin n × Fin n)) (F : Finset (Fin N × Fin N)) (π : Fin N → Fin n),
  E.Nonempty → F.Nonempty →
  let connected := fun (s : Nat) (G : Finset (Fin s × Fin s)) =>
    (∀ e ∈ G, e.1 < e.2) ∧
    ∀ Z : Finset (Fin s), (∀ e ∈ G, e.1 ∈ Z ↔ e.2 ∈ Z) → Z = ∅ ∨ Z = Finset.univ
  connected n E → connected N F →
  let key := fun e : Fin N × Fin N => (min (π e.1) (π e.2), max (π e.1) (π e.2))
  (∀ e ∈ F, key e ∈ E) →
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let keeps := fun (s : Nat) (G : Finset (Fin s × Fin s)) (A : Finset (Finset (Fin s))) =>
    let W := Finset (Fin s)
    let bit := fun (i : Fin s) (x : W) => decide (i ∈ x)
    let neg := fun (i : Fin s) (x : W) => !(bit i x)
    let same := fun (e : Fin s × Fin s) (x : W) => bit e.1 x == bit e.2 x
    let raw : Finset (W → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit ∪
      G.image same ∪ G.image (fun e x => !(same e x))
    let need := Finset.univ.image neg ∪ G.image (fun e x => neg e.1 x && neg e.2 x) ∪
      G.image (fun e x => bit e.1 x && neg e.2 x) ∪ G.image (fun e x => neg e.1 x && bit e.2 x)
    ∀ (S : W) (p : Nat),
      let L := (raw ∪ S.image neg).toList
      (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧
        PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧ C.output < L.length+C.size ∧
        C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size, ∀ x ∈ A,
          (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
      S.Nonempty ∧ s+3*G.card-S.card ≤ p
  ∀ A : Finset (Finset (Fin n)), keeps n E A →
    let liftRows := A.image (fun z => (Finset.univ : Finset (Fin N)).filter (fun v => π v ∈ z))
    ∀ B : Finset (Finset (Fin N)),
      let label := fun v : Fin N => B.filter (fun z => v ∈ z)
      let arcs := F ∪ F.image (fun e => (e.2,e.1))
      keeps N F (liftRows ∪ B) ↔
        (∀ u v, π u = π v → label u = label v → u = v) ∧
        (∀ e ∈ F, ∀ f ∈ F, key e = key f →
          label e.1 ∪ label e.2 = label f.1 ∪ label f.2 → e = f) ∧
        (∀ e ∈ arcs, ∀ f ∈ arcs, π e.1 = π f.1 → π e.2 = π f.2 →
          label e.1 \ label e.2 = label f.1 \ label f.2 → e = f) := by
  intro n N E F π hEne hFne connected hE hF key hkey keeps A hkA liftRows B label arcs
  let dec : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let bitOf : (s : ℕ) → Fin s → Finset (Fin s) → Bool := fun s i x => decide (i ∈ x)
  let rawOf : (s : ℕ) → Finset (Fin s × Fin s) → Finset (Finset (Fin s) → Bool) := fun s G =>
    {fun _ => false, fun _ => true} ∪ Finset.univ.image (bitOf s) ∪
      G.image (fun e x => bitOf s e.1 x == bitOf s e.2 x) ∪ G.image (fun e x => !(bitOf s e.1 x == bitOf s e.2 x))
  let needOf : (s : ℕ) → Finset (Fin s × Fin s) → Finset (Finset (Fin s) → Bool) := fun s G =>
    Finset.univ.image (fun i x => !(bitOf s i x)) ∪ G.image (fun e x => !(bitOf s e.1 x) && !(bitOf s e.2 x)) ∪
      G.image (fun e x => bitOf s e.1 x && !(bitOf s e.2 x)) ∪ G.image (fun e x => !(bitOf s e.1 x) && bitOf s e.2 x)
  have char : ∀ (s : ℕ) (G : Finset (Fin s × Fin s)) (A : Finset (Finset (Fin s))), G.Nonempty → connected s G →
      (keeps s G A ↔ (∅ : Finset (Fin s)) ∈ A ∧ (Finset.univ : Finset (Fin s)) ∈ A ∧
        ∀ f ∈ needOf s G, ∀ g : Finset (Fin s) → Bool, (g ∈ rawOf s G ∨ (g ∈ needOf s G ∧ f ≠ g)) → ∃ x ∈ A, f x ≠ g x) := by
    intro s G A hne con
    have spos : 0 < s := by
      obtain ⟨e, -⟩ := hne
      exact lt_of_le_of_lt (Nat.zero_le _) e.1.isLt
    let color : Fin s → Fin 1 := fun _ => 0
    have hsurj : Function.Surjective color := fun j => ⟨⟨0, spos⟩, Subsingleton.elim _ _⟩
    have hcomp : ∀ (Z : Finset (Fin s)), (∀ e ∈ G, e.1 ∈ Z ↔ e.2 ∈ Z) ↔ ∀ i j, color i = color j → (i ∈ Z ↔ j ∈ Z) := by
      intro Z
      constructor
      · intro h i j _
        rcases con.2 Z h with q | q
        · exact iff_of_false (fun m => Finset.notMem_empty i (Eq.subst (motive := fun S => i ∈ S) q m))
            (fun m => Finset.notMem_empty j (Eq.subst (motive := fun S => j ∈ S) q m))
        · exact iff_of_true (Eq.subst (motive := fun S => i ∈ S) q.symm (Finset.mem_univ i))
            (Eq.subst (motive := fun S => j ∈ S) q.symm (Finset.mem_univ j))
      · intro h e _
        exact h _ _ rfl
    have base := (PEqualNP.Outside.L_meta_127711.sample s 1 G color con.1 hsurj hcomp).1 A
    have cond : ∀ S : Finset (Fin s), (∀ j : Fin 1, ∃ i ∈ S, color i = j) ↔ S.Nonempty := by
      intro S
      constructor
      · intro h
        obtain ⟨i, hi, -⟩ := h 0
        exact ⟨i, hi⟩
      · rintro ⟨i, hi⟩ j
        exact ⟨i, hi, Subsingleton.elim _ _⟩
    let comp : Fin 1 → Finset (Fin s) := fun j => Finset.univ.filter (fun i => color i = j)
    have compU : ∀ j, comp j = Finset.univ := fun j =>
      Finset.eq_univ_of_forall (fun i => PEqualNP.Outside.L_meta_127711.memF.2 ⟨Finset.mem_univ _, Subsingleton.elim _ _⟩)
    let norm : Finset (Fin s) → Finset (Fin s) := fun x => x.filter (fun i => ¬ comp (color i) ⊆ x)
    have mN : ∀ x i, i ∈ norm x ↔ i ∈ x ∧ ¬ comp (color i) ⊆ x := fun x i => PEqualNP.Outside.L_meta_127711.memF
    have normU : norm Finset.univ = ∅ := by
      refine Finset.eq_empty_of_forall_notMem (fun i hi => ?_)
      exact ((mN _ i).1 hi).2 (Finset.subset_univ _)
    have normO : ∀ x : Finset (Fin s), x ≠ Finset.univ → norm x = x := by
      intro x hx
      refine Finset.ext (fun i => (mN x i).trans (and_iff_left (fun h => hx ?_)))
      rw [compU] at h
      exact Finset.eq_univ_of_forall (fun j => h (Finset.mem_univ j))
    have emptyNe : (∅ : Finset (Fin s)) ≠ Finset.univ := fun h =>
      Finset.notMem_empty (⟨0, spos⟩ : Fin s) (Eq.subst (motive := fun S => (⟨0, spos⟩ : Fin s) ∈ S) h.symm (Finset.mem_univ _))
    have normE : norm ∅ = ∅ := normO ∅ emptyNe
    have normNorm : ∀ x, norm (norm x) = norm x := by
      intro x
      by_cases h : x = Finset.univ
      · rw [h, normU, normE]
      · rw [normO x h, normO x h]
    have toNatInj : ∀ a b : Bool, (a.toNat : Int) = b.toNat → a = b := by
      intro a b
      cases a <;> cases b <;> simp
    constructor
    · intro hk
      obtain ⟨⟨-, -, h3⟩, h4⟩ := base.1 (fun S p => (hk S p).trans (and_congr_left' (cond S).symm))
      obtain ⟨x, hx, d, u⟩ := h4 0
      have x0 : x = (∅ : Finset (Fin s)) := by
        refine Finset.eq_empty_of_forall_notMem (fun i hi => Finset.disjoint_left.1 d hi ?_)
        exact Eq.subst (motive := fun S : Finset (Fin s) => i ∈ S) (compU 0).symm (Finset.mem_univ i)
      have e0 : (∅ : Finset (Fin s)) ∈ A := x0 ▸ hx
      have eU : (Finset.univ : Finset (Fin s)) ∈ A := by
        refine Eq.subst (motive := fun S : Finset (Fin s) => S ∈ A) ?_ u
        refine Finset.eq_univ_of_forall (fun i => PEqualNP.Outside.L_meta_127711.memU'.2 (Or.inr ?_))
        exact Eq.subst (motive := fun S : Finset (Fin s) => i ∈ S) (compU 0).symm (Finset.mem_univ i)
      refine ⟨e0, eU, fun f hf g hg => ?_⟩
      by_cases h : f ∅ = g ∅ ∧ f Finset.univ = g Finset.univ
      swap
      · by_cases h0 : f ∅ = g ∅
        · exact ⟨Finset.univ, eU, fun q => h ⟨h0, q⟩⟩
        · exact ⟨∅, e0, h0⟩
      have de : (fun j : Fin 1 => ((f (comp j)).toNat : Int) - ((f ∅).toNat : Int)) =
          (fun j : Fin 1 => ((g (comp j)).toNat : Int) - ((g ∅).toNat : Int)) := by
        funext j
        rw [compU, h.1, h.2]
      obtain ⟨z, hz, ne_⟩ := h3 f hf g hg de
      obtain ⟨y, hy, rfl⟩ := PEqualNP.Outside.L_meta_127711.memI'' hz
      by_cases yu : y = Finset.univ
      · exact absurd (show f (norm y) = g (norm y) by rw [yu, normU]; exact h.1) ne_
      · refine ⟨y, hy, fun q => ne_ ?_⟩
        show f (norm y) = g (norm y)
        rw [normO y yu]; exact q
    · rintro ⟨e0, eU, dis⟩ S p
      refine Iff.trans ((base.2 ⟨⟨?_, ?_, ?_⟩, ?_⟩) S p) (and_congr_left' (cond S))
      · refine Finset.ext (fun z => ⟨fun h => ?_, fun h => ?_⟩)
        · obtain ⟨y, hy, rfl⟩ := PEqualNP.Outside.L_meta_127711.memI'' h
          obtain ⟨x, hx, rfl⟩ := PEqualNP.Outside.L_meta_127711.memI'' hy
          exact PEqualNP.Outside.L_meta_127711.memI'.symm' hx (normNorm x).symm
        · obtain ⟨x, hx, rfl⟩ := PEqualNP.Outside.L_meta_127711.memI'' h
          exact PEqualNP.Outside.L_meta_127711.memI'.symm' h (normNorm x)
      · intro j
        refine ⟨∅, PEqualNP.Outside.L_meta_127711.memI'.symm' e0 normE, ?_⟩
        exact Finset.disjoint_left.2 (fun i hi => absurd hi (Finset.notMem_empty i))
      · intro f hf g hg de
        obtain ⟨x, hx, ne_⟩ := dis f hf g hg
        by_cases xu : x = Finset.univ
        · refine ⟨∅, PEqualNP.Outside.L_meta_127711.memI'.symm' e0 normE, fun q => ne_ ?_⟩
          have d0 := congrFun de 0
          change ((f (comp 0)).toNat : Int) - ((f ∅).toNat : Int) = ((g (comp 0)).toNat : Int) - ((g ∅).toNat : Int) at d0
          rw [compU, q] at d0
          rw [xu]
          exact toNatInj _ _ (sub_left_inj.1 d0)
        · exact ⟨x, PEqualNP.Outside.L_meta_127711.memI'.symm' hx (normO x xu), ne_⟩
      · intro j
        refine ⟨∅, e0, Finset.disjoint_left.2 (fun i hi => absurd hi (Finset.notMem_empty i)), ?_⟩
        refine Eq.subst (motive := fun S : Finset (Fin s) => S ∈ A) ?_ eU
        symm
        refine Finset.eq_univ_of_forall (fun i => PEqualNP.Outside.L_meta_127711.memU'.2 (Or.inr ?_))
        exact Eq.subst (motive := fun S : Finset (Fin s) => i ∈ S) (compU j).symm (Finset.mem_univ i)
  have bitT : ∀ s (i : Fin s) (x : Finset (Fin s)), bitOf s i x = true ↔ i ∈ x := fun s i x => by simp [bitOf]
  let ng : (s : ℕ) → Fin s → Finset (Fin s) → Bool := fun s i x => !(bitOf s i x)
  let nr : (s : ℕ) → Fin s → Fin s → Finset (Fin s) → Bool := fun s a b x => !(bitOf s a x) && !(bitOf s b x)
  let df : (s : ℕ) → Fin s → Fin s → Finset (Fin s) → Bool := fun s a b x => bitOf s a x && !(bitOf s b x)
  have ngT : ∀ s i (x : Finset (Fin s)), ng s i x = true ↔ i ∉ x := fun s i x => by
    show (!(bitOf s i x)) = true ↔ _
    rw [Bool.not_eq_true', ← Bool.not_eq_true, bitT]
  have nrT : ∀ s a b (x : Finset (Fin s)), nr s a b x = true ↔ a ∉ x ∧ b ∉ x := fun s a b x => by
    show (ng s a x && ng s b x) = true ↔ _
    rw [Bool.and_eq_true, ngT, ngT]
  have dfT : ∀ s a b (x : Finset (Fin s)), df s a b x = true ↔ a ∈ x ∧ b ∉ x := fun s a b x => by
    show (bitOf s a x && ng s b x) = true ↔ _
    rw [Bool.and_eq_true, bitT, ngT]
  have swapped : ∀ s (e : Fin s × Fin s), (fun x : Finset (Fin s) => !(bitOf s e.1 x) && bitOf s e.2 x) = df s e.2 e.1 := by
    intro s e
    funext x
    exact Bool.and_comm _ _
  let arcsOf : (s : ℕ) → Finset (Fin s × Fin s) → Fin s × Fin s → Prop := fun _ G a => a ∈ G ∨ (a.2, a.1) ∈ G
  have forms : ∀ s (G : Finset (Fin s × Fin s)) f, f ∈ needOf s G ↔
      (∃ i, f = ng s i) ∨ (∃ e ∈ G, f = nr s e.1 e.2) ∨ ∃ a, arcsOf s G a ∧ f = df s a.1 a.2 := by
    intro s G f
    constructor
    · intro h
      rcases Finset.mem_union.1 h with h | h
      · rcases Finset.mem_union.1 h with h | h
        · rcases Finset.mem_union.1 h with h | h
          · obtain ⟨i, -, e⟩ := PEqualNP.Outside.L_meta_127711.memI'' h
            exact Or.inl ⟨i, e.symm⟩
          · obtain ⟨e, he, q⟩ := PEqualNP.Outside.L_meta_127711.memI'' h
            exact Or.inr (Or.inl ⟨e, he, q.symm⟩)
        · obtain ⟨e, he, q⟩ := PEqualNP.Outside.L_meta_127711.memI'' h
          exact Or.inr (Or.inr ⟨e, Or.inl he, q.symm⟩)
      · obtain ⟨e, he, q⟩ := PEqualNP.Outside.L_meta_127711.memI'' h
        exact Or.inr (Or.inr ⟨(e.2, e.1), Or.inr he, q.symm.trans (swapped s e)⟩)
    · rintro (⟨i, rfl⟩ | ⟨e, he, rfl⟩ | ⟨a, ha | ha, rfl⟩)
      · exact Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl
          (PEqualNP.Outside.L_meta_127711.memI'.symm' (Finset.mem_univ i) rfl))))))
      · exact Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inr
          (PEqualNP.Outside.L_meta_127711.memI'.symm' he rfl))))))
      · exact Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inr
          (PEqualNP.Outside.L_meta_127711.memI'.symm' ha rfl))))
      · exact Finset.mem_union.2 (Or.inr (PEqualNP.Outside.L_meta_127711.memI'.symm' ha (swapped s (a.2, a.1))))
  have s1 : ∀ s (u : Fin s), u ∈ ({u} : Finset (Fin s)) := fun s u => Finset.mem_singleton_self u
  have s2 : ∀ s (u v : Fin s), u ≠ v → u ∉ ({v} : Finset (Fin s)) := fun s u v h m => h (Finset.mem_singleton.1 m)
  have differ : ∀ s (f g : Finset (Fin s) → Bool) (x : Finset (Fin s)), f = g → f x = true → ¬ g x = true → False :=
    fun s f g x h a b => b (h ▸ a)
  have ngNg : ∀ s (u v : Fin s), ng s u = ng s v → u = v := by
    intro s u v h
    by_contra ne_
    refine differ s _ _ {u} h.symm ((ngT _ _ _).2 (s2 s v u (Ne.symm ne_))) (fun k => ?_)
    exact (ngT _ _ _).1 k (s1 s u)
  have ngNr : ∀ s (w a b : Fin s), a ≠ b → ng s w ≠ nr s a b := by
    intro s w a b ab h
    obtain ⟨r, hr, rw_⟩ : ∃ r, (r = a ∨ r = b) ∧ r ≠ w := by
      by_cases q : a = w
      · exact ⟨b, Or.inr rfl, fun r => ab (q.trans r.symm)⟩
      · exact ⟨a, Or.inl rfl, q⟩
    refine differ s _ _ {r} h ((ngT _ _ _).2 (s2 s w r (Ne.symm rw_))) (fun k => ?_)
    have k' := (nrT _ _ _ _).1 k
    rcases hr with q | q
    · exact k'.1 (q ▸ s1 s r)
    · exact k'.2 (q ▸ s1 s r)
  have ngDf : ∀ s (w a b : Fin s), ng s w ≠ df s a b := by
    intro s w a b h
    refine differ s _ _ ∅ h ((ngT _ _ _).2 (Finset.notMem_empty _)) (fun k => ?_)
    exact Finset.notMem_empty _ ((dfT _ _ _ _).1 k).1
  have nrDf : ∀ s (a b c d : Fin s), nr s a b ≠ df s c d := by
    intro s a b c d h
    refine differ s _ _ ∅ h ((nrT _ _ _ _).2 ⟨Finset.notMem_empty _, Finset.notMem_empty _⟩) (fun k => ?_)
    exact Finset.notMem_empty _ ((dfT _ _ _ _).1 k).1
  have nrNr : ∀ s (a b c d : Fin s), a ≠ b → nr s a b = nr s c d → (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
    intro s a b c d ab h
    have mem : ∀ r, (r = a ∨ r = b) → r = c ∨ r = d := by
      intro r hr
      by_contra no
      rw [not_or] at no
      refine differ s _ _ {r} h.symm ((nrT _ _ _ _).2 ⟨s2 s c r (Ne.symm no.1), s2 s d r (Ne.symm no.2)⟩) (fun k => ?_)
      have k' := (nrT _ _ _ _).1 k
      rcases hr with q | q
      · exact k'.1 (q ▸ s1 s r)
      · exact k'.2 (q ▸ s1 s r)
    rcases mem a (Or.inl rfl) with p | p <;> rcases mem b (Or.inr rfl) with q | q
    · exact absurd (p.trans q.symm) ab
    · exact Or.inl ⟨p, q⟩
    · exact Or.inr ⟨p, q⟩
    · exact absurd (p.trans q.symm) ab
  have dfDf : ∀ s (a b c d : Fin s), a ≠ b → df s a b = df s c d → a = c ∧ b = d := by
    intro s a b c d ab h
    have ac : a = c := by
      by_contra ne_
      refine differ s _ _ {a} h ((dfT _ _ _ _).2 ⟨s1 s a, s2 s b a ab.symm⟩) (fun k => ?_)
      exact s2 s c a (Ne.symm ne_) ((dfT _ _ _ _).1 k).1
    refine ⟨ac, ?_⟩
    by_contra ne_
    refine differ s _ _ (insert d {a}) h ((dfT _ _ _ _).2 ⟨Finset.mem_insert_of_mem (s1 s a), fun m => ?_⟩) (fun k => ?_)
    · rcases Finset.mem_insert.1 m with q | q
      · exact ne_ q
      · exact ab (Finset.mem_singleton.1 q).symm
    · exact ((dfT _ _ _ _).1 k).2 (Finset.mem_insert_self _ _)
  have ends : ∀ s (G : Finset (Fin s × Fin s)), connected s G → ∀ a, arcsOf s G a → a.1 ≠ a.2 := by
    intro s G con a h
    rcases h with h | h
    · exact ne_of_lt (con.1 _ h)
    · exact (ne_of_lt (con.1 _ h)).symm
  obtain ⟨e0, eU, disA⟩ := (char n E A hEne hE).1 hkA
  let pull : Finset (Fin n) → Finset (Fin N) := fun z => Finset.univ.filter (fun v => π v ∈ z)
  have mP : ∀ z v, v ∈ pull z ↔ π v ∈ z := fun z v =>
    PEqualNP.Outside.L_meta_127711.memF.trans (and_iff_right (Finset.mem_univ _))
  have mLift : ∀ x, x ∈ liftRows ↔ ∃ z ∈ A, pull z = x := by
    intro x
    constructor
    · intro h
      obtain ⟨z, hz, q⟩ := PEqualNP.Outside.L_meta_127711.memI'' h
      refine ⟨z, hz, Finset.ext (fun v => (mP z v).trans ?_)⟩
      rw [← q]
      exact (Iff.trans (PEqualNP.Outside.L_meta_127711.memF (p := fun w => π w ∈ z)) (and_iff_right (Finset.mem_univ v))).symm
    · rintro ⟨z, hz, rfl⟩
      refine PEqualNP.Outside.L_meta_127711.memI'.symm' hz (Finset.ext (fun v => ?_))
      exact (Iff.trans (PEqualNP.Outside.L_meta_127711.memF (p := fun w => π w ∈ z)) (and_iff_right (Finset.mem_univ v))).trans (mP z v).symm
  have bitP : ∀ v z, bitOf N v (pull z) = bitOf n (π v) z := by
    intro v z
    rw [Bool.eq_iff_iff, bitT, bitT, mP]
  have ngP : ∀ v z, ng N v (pull z) = ng n (π v) z := fun v z => by
    show (!(bitOf N v (pull z))) = !(bitOf n (π v) z); rw [bitP]
  have nrP : ∀ a b z, nr N a b (pull z) = nr n (π a) (π b) z := fun a b z => by
    show (!(bitOf N a (pull z)) && !(bitOf N b (pull z))) = (!(bitOf n (π a) z) && !(bitOf n (π b) z)); rw [bitP, bitP]
  have dfP : ∀ a b z, df N a b (pull z) = df n (π a) (π b) z := fun a b z => by
    show (bitOf N a (pull z) && !(bitOf N b (pull z))) = (bitOf n (π a) z && !(bitOf n (π b) z)); rw [bitP, bitP]
  have ordered : ∀ a b : Fin N, (a, b) ∈ F → ((π a, π b) ∈ E ∨ (π b, π a) ∈ E) := by
    intro a b h
    have k := hkey _ h
    change (min (π a) (π b), max (π a) (π b)) ∈ E at k
    rcases le_total (π a) (π b) with q | q
    · rw [min_eq_left q, max_eq_right q] at k; exact Or.inl k
    · rw [min_eq_right q, max_eq_left q] at k; exact Or.inr k
  have arcImg : ∀ a, arcsOf N F a → arcsOf n E (π a.1, π a.2) := by
    intro a h
    rcases h with h | h
    · exact ordered _ _ h
    · exact (ordered _ _ h).symm
  have nrComm : ∀ s (a b : Fin s), nr s a b = nr s b a := fun s a b => funext (fun x => Bool.and_comm _ _)
  have push : ∀ f ∈ needOf N F, ∃ f' ∈ needOf n E, ∀ z, f (pull z) = f' z := by
    intro f hf
    rcases (forms N F f).1 hf with ⟨i, rfl⟩ | ⟨e, he, rfl⟩ | ⟨a, ha, rfl⟩
    · exact ⟨ng n (π i), (forms _ _ _).2 (Or.inl ⟨_, rfl⟩), ngP i⟩
    · rcases ordered e.1 e.2 he with q | q
      · exact ⟨nr n (π e.1) (π e.2), (forms _ _ _).2 (Or.inr (Or.inl ⟨_, q, rfl⟩)), nrP _ _⟩
      · exact ⟨nr n (π e.2) (π e.1), (forms _ _ _).2 (Or.inr (Or.inl ⟨_, q, rfl⟩)),
          fun z => (nrP _ _ z).trans (congrFun (nrComm n _ _) z)⟩
    · exact ⟨df n (π a.1) (π a.2), (forms _ _ _).2 (Or.inr (Or.inr ⟨_, arcImg a ha, rfl⟩)), dfP _ _⟩
  have pushRaw : ∀ g ∈ rawOf N F, ∃ g' ∈ rawOf n E, ∀ z, g (pull z) = g' z := by
    intro g hg
    have sameOf : ∀ e ∈ F, ∃ e' ∈ E, ∀ z, (bitOf N e.1 (pull z) == bitOf N e.2 (pull z)) = (bitOf n e'.1 z == bitOf n e'.2 z) := by
      intro e he
      rcases ordered e.1 e.2 he with q | q
      · exact ⟨_, q, fun z => by rw [bitP, bitP]⟩
      · exact ⟨_, q, fun z => by rw [bitP, bitP]; exact Bool.beq_comm⟩
    rcases Finset.mem_union.1 hg with hg | hg
    · rcases Finset.mem_union.1 hg with hg | hg
      · rcases Finset.mem_union.1 hg with hg | hg
        · refine ⟨fun _ => g ∅, ?_, fun z => ?_⟩
          · refine Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl ?_)))))
            rcases PEqualNP.Outside.L_meta_127711.memIns.1 hg with h | h
            · rw [h]; exact PEqualNP.Outside.L_meta_127711.memIns.2 (Or.inl rfl)
            · rw [Finset.mem_singleton.1 h]
              exact PEqualNP.Outside.L_meta_127711.memIns.2 (Or.inr (Finset.mem_singleton_self _))
          · rcases PEqualNP.Outside.L_meta_127711.memIns.1 hg with h | h
            · rw [h]
            · rw [Finset.mem_singleton.1 h]
        · obtain ⟨i, -, q⟩ := PEqualNP.Outside.L_meta_127711.memI'' hg
          refine ⟨bitOf n (π i), Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inr
            (PEqualNP.Outside.L_meta_127711.memI'.symm' (Finset.mem_univ _) rfl)))))), fun z => ?_⟩
          rw [← q]; exact bitP i z
      · obtain ⟨e, he, q⟩ := PEqualNP.Outside.L_meta_127711.memI'' hg
        obtain ⟨e', he', r⟩ := sameOf e he
        refine ⟨fun z => bitOf n e'.1 z == bitOf n e'.2 z, Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inr
          (PEqualNP.Outside.L_meta_127711.memI'.symm' he' rfl)))), fun z => ?_⟩
        rw [← q]; exact r z
    · obtain ⟨e, he, q⟩ := PEqualNP.Outside.L_meta_127711.memI'' hg
      obtain ⟨e', he', r⟩ := sameOf e he
      refine ⟨fun z => !(bitOf n e'.1 z == bitOf n e'.2 z), Finset.mem_union.2 (Or.inr
        (PEqualNP.Outside.L_meta_127711.memI'.symm' he' rfl)), fun z => ?_⟩
      rw [← q]
      exact congrArg (fun b => !b) (r z)
  have mLab : ∀ v z, z ∈ label v ↔ z ∈ B ∧ v ∈ z := fun v z => PEqualNP.Outside.L_meta_127711.memF
  have labNg : ∀ u v, label u = label v ↔ ∀ x ∈ B, ng N u x = ng N v x := by
    intro u v
    constructor
    · intro h x hx
      have q := iff_of_eq (congrArg (x ∈ ·) h)
      rw [mLab, mLab, and_iff_right hx, and_iff_right hx] at q
      rw [Bool.eq_iff_iff, ngT, ngT]
      exact not_congr q
    · intro h
      refine Finset.ext (fun x => ?_)
      rw [mLab, mLab]
      refine and_congr_right (fun hx => ?_)
      have q := h x hx
      rw [Bool.eq_iff_iff, ngT, ngT] at q
      exact not_iff_not.1 q
  have labNr : ∀ a b c d, label a ∪ label b = label c ∪ label d ↔ ∀ x ∈ B, nr N a b x = nr N c d x := by
    intro a b c d
    have m : ∀ a b x, x ∈ B → (x ∈ label a ∪ label b ↔ (a ∈ x ∨ b ∈ x)) := fun a b x hx => by
      rw [PEqualNP.Outside.L_meta_127711.memU', mLab, mLab, and_iff_right hx, and_iff_right hx]
    constructor
    · intro h x hx
      have q := iff_of_eq (congrArg (x ∈ ·) h)
      rw [m a b x hx, m c d x hx] at q
      rw [Bool.eq_iff_iff, nrT, nrT, ← not_or, ← not_or]
      exact not_congr q
    · intro h
      refine Finset.ext (fun x => ?_)
      by_cases hx : x ∈ B
      · rw [m a b x hx, m c d x hx]
        have q := h x hx
        rw [Bool.eq_iff_iff, nrT, nrT, ← not_or, ← not_or] at q
        exact not_iff_not.1 q
      · simp only [PEqualNP.Outside.L_meta_127711.memU', mLab, hx, false_and]
  have labDf : ∀ a b c d, label a \ label b = label c \ label d ↔ ∀ x ∈ B, df N a b x = df N c d x := by
    intro a b c d
    have m : ∀ a b x, x ∈ B → (x ∈ label a \ label b ↔ (a ∈ x ∧ b ∉ x)) := fun a b x hx => by
      rw [PEqualNP.Outside.L_meta_127711.memSd, mLab, mLab, and_iff_right hx, and_iff_right hx]
    constructor
    · intro h x hx
      have q := iff_of_eq (congrArg (x ∈ ·) h)
      rw [m a b x hx, m c d x hx] at q
      rw [Bool.eq_iff_iff, dfT, dfT]
      exact q
    · intro h
      refine Finset.ext (fun x => ?_)
      by_cases hx : x ∈ B
      · rw [m a b x hx, m c d x hx]
        have q := h x hx
        rw [Bool.eq_iff_iff, dfT, dfT] at q
        exact q
      · simp only [PEqualNP.Outside.L_meta_127711.memSd, mLab, hx, false_and]
  have memArcs : ∀ a, a ∈ arcs ↔ arcsOf N F a := by
    intro a
    refine PEqualNP.Outside.L_meta_127711.memU'.trans (or_congr_right ?_)
    constructor
    · intro h
      obtain ⟨e, he, q⟩ := PEqualNP.Outside.L_meta_127711.memI'' h
      rw [← q]; exact he
    · intro h
      exact PEqualNP.Outside.L_meta_127711.memI'.symm' h rfl
  refine (char N F (liftRows ∪ B) hFne hF).trans ?_
  have inL : ∀ z ∈ A, pull z ∈ liftRows ∪ B := fun z hz =>
    PEqualNP.Outside.L_meta_127711.memU'.2 (Or.inl ((mLift _).2 ⟨z, hz, rfl⟩))
  have inB : ∀ x ∈ B, x ∈ liftRows ∪ B := fun x hx => PEqualNP.Outside.L_meta_127711.memU'.2 (Or.inr hx)
  constructor
  · rintro ⟨-, -, dis⟩
    have clash : ∀ f ∈ needOf N F, ∀ g ∈ needOf N F, (∀ z, f (pull z) = g (pull z)) → (∀ x ∈ B, f x = g x) → f = g := by
      intro f hf g hg h1 h2
      by_contra ne_
      obtain ⟨x, hx, d⟩ := dis f hf g (Or.inr ⟨hg, ne_⟩)
      rcases PEqualNP.Outside.L_meta_127711.memU'.1 hx with q | q
      · obtain ⟨z, -, rfl⟩ := (mLift _).1 q
        exact d (h1 z)
      · exact d (h2 x q)
    refine ⟨fun u v hp hl => ?_, fun e he f hf hk hl => ?_, fun e he f hf p1 p2 hl => ?_⟩
    · refine ngNg N u v (clash _ ((forms _ _ _).2 (Or.inl ⟨u, rfl⟩)) _ ((forms _ _ _).2 (Or.inl ⟨v, rfl⟩))
        (fun z => ?_) ((labNg u v).1 hl))
      rw [ngP, ngP, hp]
    · have ne1 : e.1 ≠ e.2 := ne_of_lt (hF.1 e he)
      have same_ : ∀ z, nr N e.1 e.2 (pull z) = nr N f.1 f.2 (pull z) := by
        intro z
        rw [nrP, nrP]
        have k1 : min (π e.1) (π e.2) = min (π f.1) (π f.2) := congrArg Prod.fst hk
        have k2 : max (π e.1) (π e.2) = max (π f.1) (π f.2) := congrArg Prod.snd hk
        have can : ∀ a b : Fin n, nr n a b = nr n (min a b) (max a b) := by
          intro a b
          rcases le_total a b with q | q
          · rw [min_eq_left q, max_eq_right q]
          · rw [min_eq_right q, max_eq_left q, nrComm]
        rw [can (π e.1), can (π f.1), k1, k2]
      have eq_ := clash _ ((forms _ _ _).2 (Or.inr (Or.inl ⟨e, he, rfl⟩))) _ ((forms _ _ _).2 (Or.inr (Or.inl ⟨f, hf, rfl⟩)))
        same_ ((labNr _ _ _ _).1 hl)
      rcases nrNr N _ _ _ _ ne1 eq_ with h | h
      · exact Prod.ext h.1 h.2
      · have a := hF.1 e he
        have b := hF.1 f hf
        rw [h.1, h.2] at a
        exact absurd (lt_trans a b) (lt_irrefl _)
    · have he' := (memArcs e).1 he
      have hf' := (memArcs f).1 hf
      have eq_ := clash _ ((forms _ _ _).2 (Or.inr (Or.inr ⟨e, he', rfl⟩))) _ ((forms _ _ _).2 (Or.inr (Or.inr ⟨f, hf', rfl⟩)))
        (fun z => by rw [dfP, dfP, p1, p2]) ((labDf _ _ _ _).1 hl)
      obtain ⟨a, b⟩ := dfDf N _ _ _ _ (ends N F hF e he') eq_
      exact Prod.ext a b
  · rintro ⟨c1, c2, c3⟩
    refine ⟨?_, ?_, fun f hf g hg => ?_⟩
    · have : pull ∅ = ∅ := Finset.eq_empty_of_forall_notMem (fun v hv => Finset.notMem_empty _ ((mP _ _).1 hv))
      exact this ▸ inL ∅ e0
    · have : pull Finset.univ = Finset.univ := Finset.eq_univ_of_forall (fun v => (mP _ _).2 (Finset.mem_univ _))
      exact this ▸ inL Finset.univ eU
    by_contra no
    have agree : ∀ x ∈ liftRows ∪ B, f x = g x := fun x hx => by
      by_contra d
      exact no ⟨x, hx, d⟩
    obtain ⟨f', hf', ef⟩ := push f hf
    have onA : ∀ g' : Finset (Fin n) → Bool, (g' ∈ rawOf n E ∨ (g' ∈ needOf n E ∧ f' ≠ g')) →
        (∀ z, g (pull z) = g' z) → False := by
      intro g' hg' eg
      obtain ⟨z, hz, d⟩ := disA f' hf' g' hg'
      apply d
      rw [← ef, ← eg]
      exact agree _ (inL z hz)
    rcases hg with hg | ⟨hg, ne_⟩
    · obtain ⟨g', hg', eg⟩ := pushRaw g hg
      exact onA g' (Or.inl hg') eg
    obtain ⟨g', hg', eg⟩ := push g hg
    have same_ : f' = g' := by
      by_contra h
      exact onA g' (Or.inr ⟨hg', h⟩) eg
    have up : ∀ z, f (pull z) = g (pull z) → True := fun _ _ => trivial
    have img : ∀ z, f (pull z) = g (pull z) := fun z => by rw [ef, eg, same_]
    have onB : ∀ x ∈ B, f x = g x := fun x hx => agree x (inB x hx)
    apply ne_
    have funP : ∀ (p q : Finset (Fin n) → Bool), (∀ z, f (pull z) = p z) → (∀ z, g (pull z) = q z) → p = q :=
      fun p q hp hq => funext (fun z => by rw [← hp, ← hq]; exact img z)
    rcases (forms N F f).1 hf with ⟨u, fu⟩ | ⟨e, he, fe⟩ | ⟨a, ha, fa⟩ <;>
      rcases (forms N F g).1 hg with ⟨v, gv⟩ | ⟨d, hd, gd⟩ | ⟨b, hb, gb⟩
    · have p := funP (ng n (π u)) (ng n (π v)) (fun z => by rw [fu]; exact ngP u z) (fun z => by rw [gv]; exact ngP v z)
      have l : label u = label v := (labNg u v).2 (fun x hx => by rw [← fu, ← gv]; exact onB x hx)
      rw [fu, gv, c1 u v (ngNg n _ _ p) l]
    · have p := funP (ng n (π u)) (nr n (π d.1) (π d.2)) (fun z => by rw [fu]; exact ngP u z) (fun z => by rw [gd]; exact nrP _ _ z)
      exact absurd p (ngNr n (π u) (π d.1) (π d.2) (ends n E hE _ (arcImg d (Or.inl hd))))
    · have p := funP (ng n (π u)) (df n (π b.1) (π b.2)) (fun z => by rw [fu]; exact ngP u z) (fun z => by rw [gb]; exact dfP _ _ z)
      exact absurd p (ngDf n _ _ _)
    · have p := funP (nr n (π e.1) (π e.2)) (ng n (π v)) (fun z => by rw [fe]; exact nrP _ _ z) (fun z => by rw [gv]; exact ngP v z)
      exact absurd p.symm (ngNr n (π v) (π e.1) (π e.2) (ends n E hE _ (arcImg e (Or.inl he))))
    · have p := funP (nr n (π e.1) (π e.2)) (nr n (π d.1) (π d.2)) (fun z => by rw [fe]; exact nrP _ _ z) (fun z => by rw [gd]; exact nrP _ _ z)
      have k : key e = key d := by
        show (min (π e.1) (π e.2), max (π e.1) (π e.2)) = (min (π d.1) (π d.2), max (π d.1) (π d.2))
        rcases nrNr n (π e.1) (π e.2) (π d.1) (π d.2) (ends n E hE _ (arcImg e (Or.inl he))) p with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2, min_comm, max_comm]
      have l : label e.1 ∪ label e.2 = label d.1 ∪ label d.2 :=
        (labNr _ _ _ _).2 (fun x hx => by rw [← fe, ← gd]; exact onB x hx)
      rw [fe, gd, c2 e he d hd k l]
    · have p := funP (nr n (π e.1) (π e.2)) (df n (π b.1) (π b.2)) (fun z => by rw [fe]; exact nrP _ _ z) (fun z => by rw [gb]; exact dfP _ _ z)
      exact absurd p (nrDf n _ _ _ _)
    · have p := funP (df n (π a.1) (π a.2)) (ng n (π v)) (fun z => by rw [fa]; exact dfP _ _ z) (fun z => by rw [gv]; exact ngP v z)
      exact absurd p.symm (ngDf n _ _ _)
    · have p := funP (df n (π a.1) (π a.2)) (nr n (π d.1) (π d.2)) (fun z => by rw [fa]; exact dfP _ _ z) (fun z => by rw [gd]; exact nrP _ _ z)
      exact absurd p.symm (nrDf n _ _ _ _)
    · have p := funP (df n (π a.1) (π a.2)) (df n (π b.1) (π b.2)) (fun z => by rw [fa]; exact dfP _ _ z) (fun z => by rw [gb]; exact dfP _ _ z)
      obtain ⟨p1, p2⟩ := dfDf n _ _ _ _ (ends n E hE _ (arcImg a ha)) p
      have l : label a.1 \ label a.2 = label b.1 \ label b.2 :=
        (labDf _ _ _ _).2 (fun x hx => by rw [← fa, ← gb]; exact onB x hx)
      rw [fa, gb, c3 a ((memArcs a).2 ha) b ((memArcs b).2 hb) p1 p2 l]

lemma labV {α : Type} (B : Finset α) (p q : α → Prop) [DecidablePred p] [DecidablePred q] :
    B.filter p = B.filter q ↔ ∀ z ∈ B, (p z ↔ q z) := by
  constructor
  · intro h z hz
    have := Finset.ext_iff.1 h z
    rw [Finset.mem_filter, Finset.mem_filter] at this
    constructor
    · intro hp
      exact (this.1 ⟨hz, hp⟩).2
    · intro hq
      exact (this.2 ⟨hz, hq⟩).2
  · intro h
    ext z
    rw [Finset.mem_filter, Finset.mem_filter]
    constructor
    · rintro ⟨hz, hp⟩
      exact ⟨hz, (h z hz).1 hp⟩
    · rintro ⟨hz, hq⟩
      exact ⟨hz, (h z hz).2 hq⟩

lemma labU {α : Type} [DecidableEq α] (B : Finset α) (p q p' q' : α → Prop) [DecidablePred p] [DecidablePred q]
    [DecidablePred p'] [DecidablePred q'] :
    B.filter p ∪ B.filter q = B.filter p' ∪ B.filter q' ↔ ∀ z ∈ B, ((p z ∨ q z) ↔ (p' z ∨ q' z)) := by
  constructor
  · intro h z hz
    have := Finset.ext_iff.1 h z
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter,
      Finset.mem_filter] at this
    tauto
  · intro h
    ext z
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter,
      Finset.mem_filter]
    by_cases hz : z ∈ B
    · have := h z hz
      tauto
    · tauto

lemma labD {α : Type} [DecidableEq α] (B : Finset α) (p q p' q' : α → Prop) [DecidablePred p] [DecidablePred q]
    [DecidablePred p'] [DecidablePred q'] :
    B.filter p \ B.filter q = B.filter p' \ B.filter q' ↔ ∀ z ∈ B, ((p z ∧ ¬ q z) ↔ (p' z ∧ ¬ q' z)) := by
  constructor
  · intro h z hz
    have := Finset.ext_iff.1 h z
    rw [Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter,
      Finset.mem_filter] at this
    tauto
  · intro h
    ext z
    rw [Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter,
      Finset.mem_filter]
    by_cases hz : z ∈ B
    · have := h z hz
      tauto
    · tauto

lemma keyfacts {n N : ℕ} (E : Finset (Fin n × Fin n)) (hE : ∀ e ∈ E, e.1 < e.2) (π : Fin N → Fin n) (u v : Fin N)
    (h : (min (π u) (π v), max (π u) (π v)) ∈ E) :
    (π u < π v ∧ (π u, π v) ∈ E) ∨ (π v < π u ∧ (π v, π u) ∈ E) := by
  have lt : min (π u) (π v) < max (π u) (π v) := hE _ h
  rcases lt_trichotomy (π u) (π v) with q | q | q
  · left
    refine ⟨q, ?_⟩
    rwa [min_eq_left q.le, max_eq_right q.le] at h
  · rw [q, min_self, max_self] at lt
    exact absurd lt (lt_irrefl _)
  · right
    refine ⟨q, ?_⟩
    rwa [min_eq_right q.le, max_eq_left q.le] at h

lemma touch {n : ℕ} (E : Finset (Fin n × Fin n)) (hne : E.Nonempty)
    (hc : ∀ Z : Finset (Fin n), (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) → Z = ∅ ∨ Z = Finset.univ) (x : Fin n) :
    ∃ e ∈ E, e.1 = x ∨ e.2 = x := by
  by_contra h
  push Not at h
  rcases hc {x} (fun e he => by
    rw [Finset.mem_singleton, Finset.mem_singleton]
    exact iff_of_false (h e he).1 (h e he).2) with q | q
  · exact Finset.singleton_ne_empty x q
  · obtain ⟨e, he⟩ := hne
    have : e.1 ∈ ({x} : Finset (Fin n)) := by
      rw [q]
      exact Finset.mem_univ _
    exact (h e he).1 (Finset.mem_singleton.1 this)

lemma exi {α : Type} {B : Finset α} {P Q : α → Prop} (h : ∀ z, P z ↔ Q z) : (∃ z ∈ B, P z) ↔ ∃ z ∈ B, Q z :=
  ⟨fun ⟨z, hz, hp⟩ => ⟨z, hz, (h z).1 hp⟩, fun ⟨z, hz, hq⟩ => ⟨z, hz, (h z).2 hq⟩⟩

lemma cvO (P Q P' Q' : Prop) [Decidable P] [Decidable Q] [Decidable P'] [Decidable Q'] :
    ¬ ((P ∨ Q) ↔ (P' ∨ Q')) ↔ (decide P || decide Q) ≠ (decide P' || decide Q') := by
  by_cases P <;> by_cases Q <;> by_cases P' <;> by_cases Q' <;> simp [*]

lemma cvA (P Q P' Q' : Prop) [Decidable P] [Decidable Q] [Decidable P'] [Decidable Q'] :
    ¬ ((P ∧ ¬ Q) ↔ (P' ∧ ¬ Q')) ↔ (decide P && !decide Q) ≠ (decide P' && !decide Q') := by
  by_cases P <;> by_cases Q <;> by_cases P' <;> by_cases Q' <;> simp [*]

lemma cvV (P Q : Prop) [Decidable P] [Decidable Q] :
    ¬ (P ↔ Q) ↔ decide P ≠ decide Q := by
  by_cases P <;> by_cases Q <;> simp [*]

lemma full : ∀ (n N : Nat) (E : Finset (Fin n × Fin n)) (F : Finset (Fin N × Fin N)) (π : Fin N → Fin n),
  (∀ e ∈ E, e.1 < e.2) → (∀ e ∈ F, e.1 < e.2) →
  let key := fun e : Fin N × Fin N => (min (π e.1) (π e.2), max (π e.1) (π e.2))
  (∀ e ∈ F, key e ∈ E) →
  (∀ u v : Fin N, u < v → key (u,v) ∈ E → (u,v) ∈ F) →
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ B : Finset (Finset (Fin N)),
      let label := fun v : Fin N => B.filter (fun z => v ∈ z)
      let arcs := F ∪ F.image (fun e => (e.2,e.1))
      ((∀ u v, π u = π v → label u = label v → u = v) ∧
      (∀ e ∈ F, ∀ f ∈ F, key e = key f →
        label e.1 ∪ label e.2 = label f.1 ∪ label f.2 → e = f) ∧
      (∀ e ∈ arcs, ∀ f ∈ arcs, π e.1 = π f.1 → π e.2 = π f.2 →
        label e.1 \ label e.2 = label f.1 \ label f.2 → e = f)) ↔
      ((∀ u v, π u = π v → u ≠ v → ∃ z ∈ B, ¬ (u ∈ z ↔ v ∈ z)) ∧
       ∀ e ∈ E, ∀ u u' v v' : Fin N, π u = e.1 → π u' = e.1 → π v = e.2 → π v' = e.2 → (u ≠ u' ∨ v ≠ v') →
         (∃ z ∈ B, ¬ ((u ∈ z ∨ v ∈ z) ↔ (u' ∈ z ∨ v' ∈ z))) ∧
         (∃ z ∈ B, ¬ ((u ∈ z ∧ v ∉ z) ↔ (u' ∈ z ∧ v' ∉ z))) ∧
         (∃ z ∈ B, ¬ ((v ∈ z ∧ u ∉ z) ↔ (v' ∈ z ∧ u' ∉ z)))) := by
  intro n N E F π hE hF key hkey hfull B label arcs
  let dec : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  have lV : ∀ a b : Fin N, label a = label b ↔ ∀ z ∈ B, (a ∈ z ↔ b ∈ z) := fun a b => labV B _ _
  have lU : ∀ a b c d : Fin N, label a ∪ label b = label c ∪ label d ↔
      ∀ z ∈ B, ((a ∈ z ∨ b ∈ z) ↔ (c ∈ z ∨ d ∈ z)) := fun a b c d => labU B _ _ _ _
  have lD : ∀ a b c d : Fin N, label a \ label b = label c \ label d ↔
      ∀ z ∈ B, ((a ∈ z ∧ b ∉ z) ↔ (c ∈ z ∧ d ∉ z)) := fun a b c d => labD B _ _ _ _
  have marcs : ∀ a b : Fin N, (a, b) ∈ arcs ↔ (a, b) ∈ F ∨ (b, a) ∈ F := by
    intro a b
    show (a, b) ∈ F ∪ F.image (fun e => (e.2, e.1)) ↔ _
    rw [Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (h | ⟨⟨c, d⟩, he, q⟩)
      · exact Or.inl h
      · cases q
        exact Or.inr he
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr ⟨(b, a), h, rfl⟩
  have pne : ∀ {a b c d : Fin N}, (a, b) ≠ (c, d) → a ≠ c ∨ b ≠ d := by
    intro a b c d h
    by_contra hh
    push Not at hh
    exact h (Prod.ext hh.1 hh.2)
  have hedge : ∀ e ∈ E, ∀ u v : Fin N, π u = e.1 → π v = e.2 → (u, v) ∈ F ∨ (v, u) ∈ F := by
    intro e he u v hu hv
    have lt := hE e he
    have ne : u ≠ v := by
      rintro rfl
      rw [hu] at hv
      exact (ne_of_lt lt) hv
    rcases lt_or_gt_of_ne ne with q | q
    · left
      refine hfull u v q ?_
      show (min (π u) (π v), max (π u) (π v)) ∈ E
      rw [hu, hv, min_eq_left lt.le, max_eq_right lt.le]
      exact he
    · right
      refine hfull v u q ?_
      show (min (π v) (π u), max (π v) (π u)) ∈ E
      rw [hu, hv, min_eq_right lt.le, max_eq_left lt.le]
      exact he
  have keyval : ∀ e ∈ E, ∀ u v : Fin N, π u = e.1 → π v = e.2 → key (u, v) = e ∧ key (v, u) = e := by
    intro e he u v hu hv
    have lt := hE e he
    constructor
    · show (min (π u) (π v), max (π u) (π v)) = e
      rw [hu, hv, min_eq_left lt.le, max_eq_right lt.le]
    · show (min (π v) (π u), max (π v) (π u)) = e
      rw [hu, hv, min_eq_right lt.le, max_eq_left lt.le]
  constructor
  · rintro ⟨c1, c2, c3⟩
    refine ⟨?_, ?_⟩
    · intro u v hπ hne
      by_contra hno
      exact hne (c1 u v hπ ((lV u v).2 (fun z hz => by_contra (fun hz' => hno ⟨z, hz, hz'⟩))))
    · intro e he u u' v v' hu hu' hv hv' hne
      have lt := hE e he
      have k1 := keyval e he u v hu hv
      have k2 := keyval e he u' v' hu' hv'
      have dist : ∀ a b : Fin N, π a = e.1 → π b = e.2 → a ≠ b := fun a b ha hb h => by
        rw [h] at ha
        exact (ne_of_lt lt) (ha.symm.trans hb)
      have a1 : (u, v) ∈ arcs := (marcs u v).2 (hedge e he u v hu hv)
      have a2 : (u', v') ∈ arcs := (marcs u' v').2 (hedge e he u' v' hu' hv')
      have a3 : (v, u) ∈ arcs := (marcs v u).2 (hedge e he u v hu hv).symm
      have a4 : (v', u') ∈ arcs := (marcs v' u').2 (hedge e he u' v' hu' hv').symm
      refine ⟨?_, ?_, ?_⟩
      · by_contra hno
        have all : ∀ z ∈ B, ((u ∈ z ∨ v ∈ z) ↔ (u' ∈ z ∨ v' ∈ z)) :=
          fun z hz => by_contra (fun h => hno ⟨z, hz, h⟩)
        rcases hedge e he u v hu hv with m | m <;> rcases hedge e he u' v' hu' hv' with m' | m'
        · have := c2 (u, v) m (u', v') m' (k1.1.trans k2.1.symm) ((lU u v u' v').2 all)
          have h1 : u = u' := congrArg Prod.fst this
          have h2 : v = v' := congrArg Prod.snd this
          exact hne.elim (fun h => h h1) (fun h => h h2)
        · have := c2 (u, v) m (v', u') m' (k1.1.trans k2.2.symm)
            ((lU u v v' u').2 (fun z hz => (all z hz).trans or_comm))
          have h1 : u = v' := congrArg Prod.fst this
          exact dist u v' hu hv' h1
        · have := c2 (v, u) m (u', v') m' (k1.2.trans k2.1.symm)
            ((lU v u u' v').2 (fun z hz => or_comm.trans (all z hz)))
          have h1 : v = u' := congrArg Prod.fst this
          exact dist u' v hu' hv h1.symm
        · have := c2 (v, u) m (v', u') m' (k1.2.trans k2.2.symm)
            ((lU v u v' u').2 (fun z hz => or_comm.trans ((all z hz).trans or_comm)))
          have h1 : v = v' := congrArg Prod.fst this
          have h2 : u = u' := congrArg Prod.snd this
          exact hne.elim (fun h => h h2) (fun h => h h1)
      · by_contra hno
        have all : ∀ z ∈ B, ((u ∈ z ∧ v ∉ z) ↔ (u' ∈ z ∧ v' ∉ z)) :=
          fun z hz => by_contra (fun h => hno ⟨z, hz, h⟩)
        have := c3 (u, v) a1 (u', v') a2 (hu.trans hu'.symm) (hv.trans hv'.symm) ((lD u v u' v').2 all)
        have h1 : u = u' := congrArg Prod.fst this
        have h2 : v = v' := congrArg Prod.snd this
        exact hne.elim (fun h => h h1) (fun h => h h2)
      · by_contra hno
        have all : ∀ z ∈ B, ((v ∈ z ∧ u ∉ z) ↔ (v' ∈ z ∧ u' ∉ z)) :=
          fun z hz => by_contra (fun h => hno ⟨z, hz, h⟩)
        have := c3 (v, u) a3 (v', u') a4 (hv.trans hv'.symm) (hu.trans hu'.symm) ((lD v u v' u').2 all)
        have h1 : v = v' := congrArg Prod.fst this
        have h2 : u = u' := congrArg Prod.snd this
        exact hne.elim (fun h => h h2) (fun h => h h1)
  · rintro ⟨d1, d2⟩
    refine ⟨?_, ?_, ?_⟩
    · intro u v hπ hl
      by_contra hne
      obtain ⟨z, hz, h⟩ := d1 u v hπ hne
      exact h ((lV u v).1 hl z hz)
    · rintro ⟨a, b⟩ he ⟨c, d⟩ hf hk hl
      have ke := hkey _ he
      have kf := hkey _ hf
      have all := (lU a b c d).1 hl
      have ab : a < b := hF _ he
      have cd : c < d := hF _ hf
      have hk1 : min (π a) (π b) = min (π c) (π d) := congrArg Prod.fst hk
      have hk2 : max (π a) (π b) = max (π c) (π d) := congrArg Prod.snd hk
      by_contra hne
      rcases keyfacts E hE π a b ke with ⟨q, m⟩ | ⟨q, m⟩ <;> rcases keyfacts E hE π c d kf with ⟨q', m'⟩ | ⟨q', m'⟩
      · rw [min_eq_left q.le, min_eq_left q'.le] at hk1
        rw [max_eq_right q.le, max_eq_right q'.le] at hk2
        obtain ⟨z, hz, h⟩ := (d2 (π a, π b) m a c b d rfl hk1.symm rfl hk2.symm (pne hne)).1
        exact h (all z hz)
      · rw [min_eq_left q.le, min_eq_right q'.le] at hk1
        rw [max_eq_right q.le, max_eq_left q'.le] at hk2
        have ne' : a ≠ d ∨ b ≠ c := by
          by_contra hh
          push Not at hh
          rw [hh.1, hh.2] at ab
          exact lt_asymm ab cd
        obtain ⟨z, hz, h⟩ := (d2 (π a, π b) m a d b c rfl hk1.symm rfl hk2.symm ne').1
        exact h ((all z hz).trans or_comm)
      · rw [min_eq_right q.le, min_eq_left q'.le] at hk1
        rw [max_eq_left q.le, max_eq_right q'.le] at hk2
        have ne' : b ≠ c ∨ a ≠ d := by
          by_contra hh
          push Not at hh
          rw [hh.1, hh.2] at ab
          exact lt_asymm ab cd
        obtain ⟨z, hz, h⟩ := (d2 (π b, π a) m b c a d rfl hk1.symm rfl hk2.symm ne').1
        exact h (or_comm.trans (all z hz))
      · rw [min_eq_right q.le, min_eq_right q'.le] at hk1
        rw [max_eq_left q.le, max_eq_left q'.le] at hk2
        obtain ⟨z, hz, h⟩ := (d2 (π b, π a) m b d a c rfl hk1.symm rfl hk2.symm (pne hne).symm).1
        exact h (or_comm.trans ((all z hz).trans or_comm))
    · rintro ⟨a, b⟩ he ⟨c, d⟩ hf h1 h2 hl
      have all := (lD a b c d).1 hl
      by_contra hne
      have kf : (π a < π b ∧ (π a, π b) ∈ E) ∨ (π b < π a ∧ (π b, π a) ∈ E) := by
        rcases (marcs a b).1 he with m | m
        · exact keyfacts E hE π a b (hkey _ m)
        · exact (keyfacts E hE π b a (hkey _ m)).symm
      rcases kf with ⟨q, m⟩ | ⟨q, m⟩
      · obtain ⟨z, hz, h⟩ := (d2 (π a, π b) m a c b d rfl h1.symm rfl h2.symm (pne hne)).2.1
        exact h (all z hz)
      · obtain ⟨z, hz, h⟩ := (d2 (π b, π a) m b d a c rfl h2.symm rfl h1.symm (pne hne).symm).2.2
        exact h (all z hz)

lemma comb (ax0 ax1 ay0 ay1 pt pf : Prop) (a1 : ax0 ∨ ay0 ∨ pt) (a2 : ax0 ∨ ay1 ∨ pf) (a3 : ax1 ∨ ay0 ∨ pf)
    (c1 : ax0 ∨ ay0 ∨ pf) (c2 : ax0 ∨ ay1 ∨ pt) (c3 : ax1 ∨ ay0 ∨ pt) :
    (pt ∧ pf) ∨ (ax0 ∧ ax1) ∨ (ay0 ∧ ay1) ∨ (ax0 ∧ ay0) := by
  tauto

set_option maxHeartbeats 4000000 in
lemma twinB0 {α : Type} (B : Finset α) (X Y : Bool → α → Bool) :
    (∀ a a' b b' : Bool, (a ≠ a' ∨ b ≠ b') →
      (∃ z ∈ B, (X a z || Y b z) ≠ (X a' z || Y b' z)) ∧
      (∃ z ∈ B, (X a z && !Y b z) ≠ (X a' z && !Y b' z)) ∧
      (∃ z ∈ B, (Y b z && !X a z) ≠ (Y b' z && !X a' z))) ↔
    ((∀ i b : Bool, ∃ z ∈ B, Y false z ≠ Y true z ∧ X i z = b) ∧
     (∀ i b : Bool, ∃ z ∈ B, X false z ≠ X true z ∧ Y i z = b) ∧
     (((∃ z ∈ B, X false z ≠ X true z ∧ Y false z ≠ Y true z ∧ X false z = Y false z) ∧ (∃ z ∈ B, X false z ≠ X true z ∧ Y false z ≠ Y true z ∧ X false z ≠ Y false z)) ∨ ((∃ z ∈ B, X false z ≠ X true z ∧ ¬ Y false z ≠ Y true z ∧ Y false z = false) ∧ (∃ z ∈ B, X false z ≠ X true z ∧ ¬ Y false z ≠ Y true z ∧ Y false z = true)) ∨ ((∃ z ∈ B, Y false z ≠ Y true z ∧ ¬ X false z ≠ X true z ∧ X false z = false) ∧ (∃ z ∈ B, Y false z ≠ Y true z ∧ ¬ X false z ≠ X true z ∧ X false z = true)) ∨ ((∃ z ∈ B, X false z ≠ X true z ∧ ¬ Y false z ≠ Y true z ∧ Y false z = false) ∧ (∃ z ∈ B, Y false z ≠ Y true z ∧ ¬ X false z ≠ X true z ∧ X false z = false)))) := by
  constructor
  · intro H
    refine ⟨?_, ?_, ?_⟩
    · intro i b
      have s0 := (H i i false true (Or.inr (by decide))).1
      have s1 := (H i i false true (Or.inr (by decide))).2.1
      cases b
      · obtain ⟨z, hz, h⟩ := s0
        refine ⟨z, hz, ?_⟩
        revert h
        cases X i z <;> cases Y false z <;> cases Y true z <;> decide
      · obtain ⟨z, hz, h⟩ := s1
        refine ⟨z, hz, ?_⟩
        revert h
        cases X i z <;> cases Y false z <;> cases Y true z <;> decide
    · intro i b
      have s0 := (H false true i i (Or.inl (by decide))).1
      have s1 := (H false true i i (Or.inl (by decide))).2.2
      cases b
      · obtain ⟨z, hz, h⟩ := s0
        refine ⟨z, hz, ?_⟩
        revert h
        cases Y i z <;> cases X false z <;> cases X true z <;> decide
      · obtain ⟨z, hz, h⟩ := s1
        refine ⟨z, hz, ?_⟩
        revert h
        cases Y i z <;> cases X false z <;> cases X true z <;> decide
    · have hA := H false true false true (Or.inl (by decide))
      have hC := H false true true false (Or.inl (by decide))
      have a1 : (∃ z ∈ B, X false z ≠ X true z ∧ ¬ Y false z ≠ Y true z ∧ Y false z = false) ∨ (∃ z ∈ B, Y false z ≠ Y true z ∧ ¬ X false z ≠ X true z ∧ X false z = false) ∨ (∃ z ∈ B, X false z ≠ X true z ∧ Y false z ≠ Y true z ∧ X false z = Y false z) := by
        obtain ⟨z, hz, h⟩ := hA.1
        have k : (X false z ≠ X true z ∧ ¬ Y false z ≠ Y true z ∧ Y false z = false) ∨ (Y false z ≠ Y true z ∧ ¬ X false z ≠ X true z ∧ X false z = false) ∨ (X false z ≠ X true z ∧ Y false z ≠ Y true z ∧ X false z = Y false z) := by
          revert h
          cases X false z <;> cases X true z <;> cases Y false z <;> cases Y true z <;> decide
        rcases k with k | k | k
        · exact Or.inl ⟨z, hz, k⟩
        · exact Or.inr (Or.inl ⟨z, hz, k⟩)
        · exact Or.inr (Or.inr ⟨z, hz, k⟩)
      have a2 : (∃ z ∈ B, X false z ≠ X true z ∧ ¬ Y false z ≠ Y true z ∧ Y false z = false) ∨ (∃ z ∈ B, Y false z ≠ Y true z ∧ ¬ X false z ≠ X true z ∧ X false z = true) ∨ (∃ z ∈ B, X false z ≠ X true z ∧ Y false z ≠ Y true z ∧ X false z ≠ Y false z) := by
        obtain ⟨z, hz, h⟩ := hA.2.1
        have k : (X false z ≠ X true z ∧ ¬ Y false z ≠ Y true z ∧ Y false z = false) ∨ (Y false z ≠ Y true z ∧ ¬ X false z ≠ X true z ∧ X false z = true) ∨ (X false z ≠ X true z ∧ Y false z ≠ Y true z ∧ X false z ≠ Y false z) := by
          revert h
          cases X false z <;> cases X true z <;> cases Y false z <;> cases Y true z <;> decide
        rcases k with k | k | k
        · exact Or.inl ⟨z, hz, k⟩
        · exact Or.inr (Or.inl ⟨z, hz, k⟩)
        · exact Or.inr (Or.inr ⟨z, hz, k⟩)
      have a3 : (∃ z ∈ B, X false z ≠ X true z ∧ ¬ Y false z ≠ Y true z ∧ Y false z = true) ∨ (∃ z ∈ B, Y false z ≠ Y true z ∧ ¬ X false z ≠ X true z ∧ X false z = false) ∨ (∃ z ∈ B, X false z ≠ X true z ∧ Y false z ≠ Y true z ∧ X false z ≠ Y false z) := by
        obtain ⟨z, hz, h⟩ := hA.2.2
        have k : (X false z ≠ X true z ∧ ¬ Y false z ≠ Y true z ∧ Y false z = true) ∨ (Y false z ≠ Y true z ∧ ¬ X false z ≠ X true z ∧ X false z = false) ∨ (X false z ≠ X true z ∧ Y false z ≠ Y true z ∧ X false z ≠ Y false z) := by
          revert h
          cases X false z <;> cases X true z <;> cases Y false z <;> cases Y true z <;> decide
        rcases k with k | k | k
        · exact Or.inl ⟨z, hz, k⟩
        · exact Or.inr (Or.inl ⟨z, hz, k⟩)
        · exact Or.inr (Or.inr ⟨z, hz, k⟩)
      have c1 : (∃ z ∈ B, X false z ≠ X true z ∧ ¬ Y false z ≠ Y true z ∧ Y false z = false) ∨ (∃ z ∈ B, Y false z ≠ Y true z ∧ ¬ X false z ≠ X true z ∧ X false z = false) ∨ (∃ z ∈ B, X false z ≠ X true z ∧ Y false z ≠ Y true z ∧ X false z ≠ Y false z) := by
        obtain ⟨z, hz, h⟩ := hC.1
        have k : (X false z ≠ X true z ∧ ¬ Y false z ≠ Y true z ∧ Y false z = false) ∨ (Y false z ≠ Y true z ∧ ¬ X false z ≠ X true z ∧ X false z = false) ∨ (X false z ≠ X true z ∧ Y false z ≠ Y true z ∧ X false z ≠ Y false z) := by
          revert h
          cases X false z <;> cases X true z <;> cases Y false z <;> cases Y true z <;> decide
        rcases k with k | k | k
        · exact Or.inl ⟨z, hz, k⟩
        · exact Or.inr (Or.inl ⟨z, hz, k⟩)
        · exact Or.inr (Or.inr ⟨z, hz, k⟩)
      have c2 : (∃ z ∈ B, X false z ≠ X true z ∧ ¬ Y false z ≠ Y true z ∧ Y false z = false) ∨ (∃ z ∈ B, Y false z ≠ Y true z ∧ ¬ X false z ≠ X true z ∧ X false z = true) ∨ (∃ z ∈ B, X false z ≠ X true z ∧ Y false z ≠ Y true z ∧ X false z = Y false z) := by
        obtain ⟨z, hz, h⟩ := hC.2.1
        have k : (X false z ≠ X true z ∧ ¬ Y false z ≠ Y true z ∧ Y false z = false) ∨ (Y false z ≠ Y true z ∧ ¬ X false z ≠ X true z ∧ X false z = true) ∨ (X false z ≠ X true z ∧ Y false z ≠ Y true z ∧ X false z = Y false z) := by
          revert h
          cases X false z <;> cases X true z <;> cases Y false z <;> cases Y true z <;> decide
        rcases k with k | k | k
        · exact Or.inl ⟨z, hz, k⟩
        · exact Or.inr (Or.inl ⟨z, hz, k⟩)
        · exact Or.inr (Or.inr ⟨z, hz, k⟩)
      have c3 : (∃ z ∈ B, X false z ≠ X true z ∧ ¬ Y false z ≠ Y true z ∧ Y false z = true) ∨ (∃ z ∈ B, Y false z ≠ Y true z ∧ ¬ X false z ≠ X true z ∧ X false z = false) ∨ (∃ z ∈ B, X false z ≠ X true z ∧ Y false z ≠ Y true z ∧ X false z = Y false z) := by
        obtain ⟨z, hz, h⟩ := hC.2.2
        have k : (X false z ≠ X true z ∧ ¬ Y false z ≠ Y true z ∧ Y false z = true) ∨ (Y false z ≠ Y true z ∧ ¬ X false z ≠ X true z ∧ X false z = false) ∨ (X false z ≠ X true z ∧ Y false z ≠ Y true z ∧ X false z = Y false z) := by
          revert h
          cases X false z <;> cases X true z <;> cases Y false z <;> cases Y true z <;> decide
        rcases k with k | k | k
        · exact Or.inl ⟨z, hz, k⟩
        · exact Or.inr (Or.inl ⟨z, hz, k⟩)
        · exact Or.inr (Or.inr ⟨z, hz, k⟩)
      exact comb _ _ _ _ _ _ a1 a2 a3 c1 c2 c3
  · rintro ⟨sxy, syx, dj⟩ a a' b b' hne
    obtain ⟨z1, m1, h1⟩ := sxy false false
    obtain ⟨z2, m2, h2⟩ := sxy false true
    obtain ⟨z3, m3, h3⟩ := sxy true false
    obtain ⟨z4, m4, h4⟩ := sxy true true
    obtain ⟨z5, m5, h5⟩ := syx false false
    obtain ⟨z6, m6, h6⟩ := syx false true
    obtain ⟨z7, m7, h7⟩ := syx true false
    obtain ⟨z8, m8, h8⟩ := syx true true
    clear sxy syx
    rcases dj with ⟨⟨z9, m9, h9⟩, ⟨z10, m10, h10⟩⟩ | ⟨⟨z9, m9, h9⟩, ⟨z10, m10, h10⟩⟩ | ⟨⟨z9, m9, h9⟩, ⟨z10, m10, h10⟩⟩ | ⟨⟨z9, m9, h9⟩, ⟨z10, m10, h10⟩⟩
    all_goals (cases a <;> cases a' <;> cases b <;> cases b' <;> try exact absurd hne (by decide))
    all_goals clear hne
    all_goals refine ⟨?_, ?_, ?_⟩
    all_goals first | (refine ⟨z9, m9, ?_⟩; revert h9; (cases X false z9 <;> cases X true z9 <;> cases Y false z9 <;> cases Y true z9 <;> decide)) | (refine ⟨z10, m10, ?_⟩; revert h10; (cases X false z10 <;> cases X true z10 <;> cases Y false z10 <;> cases Y true z10 <;> decide)) | (refine ⟨z1, m1, ?_⟩; revert h1; (cases X false z1 <;> cases X true z1 <;> cases Y false z1 <;> cases Y true z1 <;> decide)) | (refine ⟨z2, m2, ?_⟩; revert h2; (cases X false z2 <;> cases X true z2 <;> cases Y false z2 <;> cases Y true z2 <;> decide)) | (refine ⟨z3, m3, ?_⟩; revert h3; (cases X false z3 <;> cases X true z3 <;> cases Y false z3 <;> cases Y true z3 <;> decide)) | (refine ⟨z4, m4, ?_⟩; revert h4; (cases X false z4 <;> cases X true z4 <;> cases Y false z4 <;> cases Y true z4 <;> decide)) | (refine ⟨z5, m5, ?_⟩; revert h5; (cases X false z5 <;> cases X true z5 <;> cases Y false z5 <;> cases Y true z5 <;> decide)) | (refine ⟨z6, m6, ?_⟩; revert h6; (cases X false z6 <;> cases X true z6 <;> cases Y false z6 <;> cases Y true z6 <;> decide)) | (refine ⟨z7, m7, ?_⟩; revert h7; (cases X false z7 <;> cases X true z7 <;> cases Y false z7 <;> cases Y true z7 <;> decide)) | (refine ⟨z8, m8, ?_⟩; revert h8; (cases X false z8 <;> cases X true z8 <;> cases Y false z8 <;> cases Y true z8 <;> decide))

lemma twinB {α : Type} (B : Finset α) (X Y : Bool → α → Bool) (PT PF : Prop)
    (hpt : PT ↔ ∃ z ∈ B, X false z ≠ X true z ∧ Y false z ≠ Y true z ∧ X false z = Y false z)
    (hpf : PF ↔ ∃ z ∈ B, X false z ≠ X true z ∧ Y false z ≠ Y true z ∧ X false z ≠ Y false z) :
    (∀ a a' b b' : Bool, (a ≠ a' ∨ b ≠ b') →
      (∃ z ∈ B, (X a z || Y b z) ≠ (X a' z || Y b' z)) ∧
      (∃ z ∈ B, (X a z && !Y b z) ≠ (X a' z && !Y b' z)) ∧
      (∃ z ∈ B, (Y b z && !X a z) ≠ (Y b' z && !X a' z))) ↔
    ((∀ i b : Bool, ∃ z ∈ B, Y false z ≠ Y true z ∧ X i z = b) ∧
     (∀ i b : Bool, ∃ z ∈ B, X false z ≠ X true z ∧ Y i z = b) ∧
     ((PT ∧ PF) ∨ ((∃ z ∈ B, X false z ≠ X true z ∧ ¬ Y false z ≠ Y true z ∧ Y false z = false) ∧ (∃ z ∈ B, X false z ≠ X true z ∧ ¬ Y false z ≠ Y true z ∧ Y false z = true)) ∨ ((∃ z ∈ B, Y false z ≠ Y true z ∧ ¬ X false z ≠ X true z ∧ X false z = false) ∧ (∃ z ∈ B, Y false z ≠ Y true z ∧ ¬ X false z ≠ X true z ∧ X false z = true)) ∨ ((∃ z ∈ B, X false z ≠ X true z ∧ ¬ Y false z ≠ Y true z ∧ Y false z = false) ∧ (∃ z ∈ B, Y false z ≠ Y true z ∧ ¬ X false z ≠ X true z ∧ X false z = false)))) := by
  rw [hpt, hpf]
  exact twinB0 B X Y

lemma two_choose (m : ℕ) : 2 * m.choose 2 = m * m - m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.mul_add, ih]
    have h1 := Nat.le_mul_self k
    have h2 : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by ring
    rw [h2]
    generalize k * k = t at h1
    omega

lemma ind_sum {γ : Type} [DecidableEq γ] (T S : Finset γ) (c : ℕ) :
    T.sum (fun p => if p ∈ S then c else 0) ≤ c * S.card := by
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
  exact Nat.mul_le_mul_left c (Finset.card_le_card (fun p hp => (Finset.mem_filter.1 hp).2))

lemma filt {α : Type} (p : α → Prop) (d : DecidablePred p) (s : Finset α) (a : α)
    (h : a ∈ @Finset.filter α p d s) : p a := (Finset.mem_filter.1 h).2

lemma split_le (r u : ℕ) (hu : u ≤ r) : u * (r - u) ≤ (r / 2) * (r - r / 2) := by
  obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le hu
  obtain ⟨h', hh⟩ := Nat.exists_eq_add_of_le (Nat.div_le_self r 2)
  have e1 : r - u = v := by omega
  have e2 : r - r / 2 = h' := by omega
  rw [e1, e2]
  have h1 : r / 2 ≤ h' := by omega
  have h2 : h' ≤ r / 2 + 1 := by omega
  generalize r / 2 = h at hh h1 h2 ⊢
  rcases Nat.lt_or_ge h u with c | c
  · have c' : h' ≤ u := by omega
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le c'
    have hv' : h = v + d := by omega
    subst hv'
    have hint := Nat.mul_le_mul_left d (show v ≤ h' by omega)
    nlinarith
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le c
    have hv' : v = h' + d := by omega
    subst hv'
    have hint := Nat.mul_le_mul_left d (show u ≤ h' by omega)
    nlinarith

lemma pairsplit {α β : Type} [DecidableEq α] (fib : Finset α) (C : Finset β) (mem : α → β → Prop) (r : ℕ)
    (hr : fib.card = r) (h2 : 2 ≤ r) :
    ∃ a ∈ fib, ∃ b ∈ fib, a ≠ b ∧ ∀ U : Finset β, (∀ z, z ∈ U ↔ z ∈ C ∧ ¬ (mem a z ↔ mem b z)) →
      U.card * Nat.choose r 2 ≤ C.card * ((r / 2) * (r - r / 2)) := by
  classical
  let sc : α → α → β → ℕ := fun a b z => if ¬ (mem a z ↔ mem b z) then 1 else 0
  have step1 : ∀ z, fib.offDiag.sum (fun p => sc p.1 p.2 z) ≤ 2 * ((r / 2) * (r - r / 2)) := by
    intro z
    let Z1 := fib.filter (fun a => mem a z)
    let Z0 := fib.filter (fun a => ¬ mem a z)
    have hsplit : Z1.card + Z0.card = r := by
      rw [← hr]
      exact Finset.card_filter_add_card_filter_not (fun a => mem a z)
    have pw : ∀ p ∈ fib.offDiag, sc p.1 p.2 z ≤ (if p ∈ Z0 ×ˢ Z1 then 1 else 0) +
        (if p ∈ Z1 ×ˢ Z0 then 1 else 0) := by
      rintro ⟨a, b⟩ hp
      obtain ⟨ha, hb, hab⟩ := Finset.mem_offDiag.1 hp
      by_cases g1 : mem a z <;> by_cases g2 : mem b z <;>
        simp [sc, Z0, Z1, Finset.mem_product, Finset.mem_filter, g1, g2, ha, hb]
    have hsum := Finset.sum_le_sum pw
    rw [Finset.sum_add_distrib] at hsum
    have b2 := ind_sum fib.offDiag (Z0 ×ˢ Z1) 1
    have b3 := ind_sum fib.offDiag (Z1 ×ˢ Z0) 1
    rw [Finset.card_product] at b2 b3
    have hu : Z1.card ≤ r := by omega
    have hw := split_le r Z1.card hu
    have hm : r - Z1.card = Z0.card := by omega
    rw [hm] at hw
    have e1 : Z0.card * Z1.card = Z1.card * Z0.card := Nat.mul_comm _ _
    rw [e1] at b2
    generalize Z1.card * Z0.card = w at hw b2 b3
    generalize (r / 2) * (r - r / 2) = sp at hw ⊢
    omega
  have hD : 0 < Nat.choose r 2 := Nat.choose_pos h2
  have hP : 2 * Nat.choose r 2 = fib.offDiag.card := by
    rw [Finset.offDiag_card, hr]
    exact two_choose r
  have total : fib.offDiag.sum (fun p => C.sum (fun z => sc p.1 p.2 z)) ≤
      C.card * (2 * ((r / 2) * (r - r / 2))) := by
    rw [Finset.sum_comm]
    have := Finset.sum_le_card_nsmul C (fun z => fib.offDiag.sum (fun p => sc p.1 p.2 z))
      (2 * ((r / 2) * (r - r / 2))) (fun z _ => step1 z)
    rwa [smul_eq_mul] at this
  have ex : ∃ p ∈ fib.offDiag, C.sum (fun z => sc p.1 p.2 z) * Nat.choose r 2 ≤
      C.card * ((r / 2) * (r - r / 2)) := by
    by_contra hno
    push Not at hno
    have h3 : fib.offDiag.sum (fun _ => C.card * ((r / 2) * (r - r / 2)) + 1) ≤
        fib.offDiag.sum (fun p => C.sum (fun z => sc p.1 p.2 z) * Nat.choose r 2) :=
      Finset.sum_le_sum (fun p hp => hno p hp)
    rw [Finset.sum_const, smul_eq_mul, ← Finset.sum_mul, ← hP] at h3
    have h4 := Nat.mul_le_mul_right (Nat.choose r 2) total
    have h5 : C.card * (2 * ((r / 2) * (r - r / 2))) * Nat.choose r 2 =
        2 * Nat.choose r 2 * (C.card * ((r / 2) * (r - r / 2))) := by ring
    have h6 : 2 * Nat.choose r 2 * (C.card * ((r / 2) * (r - r / 2)) + 1) =
        2 * Nat.choose r 2 * (C.card * ((r / 2) * (r - r / 2))) + 2 * Nat.choose r 2 := by ring
    rw [h5] at h4
    rw [h6] at h3
    omega
  obtain ⟨⟨a, b⟩, hp, hle⟩ := ex
  obtain ⟨ha, hb, hab⟩ := Finset.mem_offDiag.1 hp
  refine ⟨a, ha, b, hb, hab, fun U hU => ?_⟩
  have hUe : U = C.filter (fun z => ¬ (mem a z ↔ mem b z)) := by
    ext z
    rw [hU z, Finset.mem_filter]
  rw [hUe, Finset.card_filter]
  exact hle

lemma signcol {β ι : Type} [DecidableEq β] (C : Finset β) (q k : ℕ) (hC : C.card ≤ q)
    (U P : ι → Finset β) (hU : ∀ x, U x ⊆ C) (hne : ∀ x, (U x).Nonempty) (hk : ∀ x, (U x).card ≤ k)
    (hP : ∀ x, P x ⊆ U x) :
    ∃ col : ι → Fin ((∑ j ∈ Finset.range k, Nat.choose q (j + 1) * 2 ^ (j + 1)) / 2),
      ∀ x y, col x = col y → U x = U y ∧ (P x = P y ∨ P x = U y \ P y) := by
  classical
  let top : Finset β → Finset β → Prop := fun V Q => ∃ h : V.Nonempty, h.choose ∈ Q
  let norm : Finset β → Finset β → Finset β := fun V Q => if top V Q then Q else V \ Q
  have normT : ∀ V Q, top V Q → norm V Q = Q := fun V Q h => ite_eq_left h
  have normF : ∀ V Q, ¬ top V Q → norm V Q = V \ Q := fun V Q h => ite_eq_right h
  have topI : ∀ V Q (h : V.Nonempty), h.choose ∈ Q → top V Q := fun V Q h hz => ⟨h, hz⟩
  have topE : ∀ V Q (h : V.Nonempty), top V Q → h.choose ∈ Q := fun V Q h ht => by
    obtain ⟨_, hz⟩ := ht
    exact hz
  let T : Finset (Finset β × Finset β) := (Finset.range k).biUnion (fun j =>
    (C.powersetCard (j + 1)).biUnion (fun V =>
      (V.powerset.filter (fun Q => top V Q)).image (fun Q => (V, Q))))
  have hT : T.card ≤ (∑ j ∈ Finset.range k, Nat.choose q (j + 1) * 2 ^ (j + 1)) / 2 := by
    rw [Nat.le_div_iff_mul_le (Nat.succ_pos 1)]
    have h1 : T.card ≤ ∑ j ∈ Finset.range k, Nat.choose q (j + 1) * 2 ^ j := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun j _ => ?_))
      refine Finset.card_biUnion_le.trans ?_
      have hb : ∀ V ∈ C.powersetCard (j + 1),
          ((V.powerset.filter (fun Q => top V Q)).image (fun Q => (V, Q))).card ≤ 2 ^ j := by
        intro V hV
        obtain ⟨hVC, hVc⟩ := Finset.mem_powersetCard.1 hV
        refine Finset.card_image_le.trans ?_
        have hVne : V.Nonempty := Finset.card_pos.1 (by omega)
        have hinj : (V.powerset.filter (fun Q => top V Q)).card ≤ ((V.erase hVne.choose).powerset).card := by
          refine Finset.card_le_card_of_injOn (fun Q => Q.erase hVne.choose) ?_ ?_
          · intro Q hQ
            have hQV := (Finset.mem_filter.1 hQ).1
            exact Finset.mem_powerset.2 (Finset.erase_subset_erase _ (Finset.mem_powerset.1 hQV))
          · intro Q hQ Q' hQ' he
            have hz : hVne.choose ∈ Q := topE V Q hVne (Finset.mem_filter.1 hQ).2
            have hz' : hVne.choose ∈ Q' := topE V Q' hVne (Finset.mem_filter.1 hQ').2
            have h3 : insert hVne.choose (Q.erase hVne.choose) = insert hVne.choose (Q'.erase hVne.choose) :=
              congrArg (insert hVne.choose) he
            rwa [Finset.insert_erase hz, Finset.insert_erase hz'] at h3
        rw [Finset.card_powerset, Finset.card_erase_of_mem hVne.choose_spec, hVc, Nat.add_sub_cancel] at hinj
        exact hinj
      calc ∑ V ∈ C.powersetCard (j + 1),
            ((V.powerset.filter (fun Q => top V Q)).image (fun Q => (V, Q))).card
          ≤ ∑ _V ∈ C.powersetCard (j + 1), 2 ^ j := Finset.sum_le_sum hb
        _ = (C.powersetCard (j + 1)).card * 2 ^ j := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ Nat.choose q (j + 1) * 2 ^ j := Nat.mul_le_mul_right _ (by
            rw [Finset.card_powersetCard]
            exact Nat.choose_le_choose _ hC)
    calc T.card * 2 ≤ (∑ j ∈ Finset.range k, Nat.choose q (j + 1) * 2 ^ j) * 2 := Nat.mul_le_mul_right _ h1
      _ = ∑ j ∈ Finset.range k, Nat.choose q (j + 1) * 2 ^ (j + 1) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [pow_succ, Nat.mul_assoc]
  have hcard : Fintype.card {p // p ∈ T} ≤
      Fintype.card (Fin ((∑ j ∈ Finset.range k, Nat.choose q (j + 1) * 2 ^ (j + 1)) / 2)) := by
    rw [Fintype.card_coe, Fintype.card_fin]
    exact hT
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard
  have memT : ∀ x, (U x, norm (U x) (P x)) ∈ T := by
    intro x
    have hc := Finset.card_pos.2 (hne x)
    have hkx := hk x
    refine Finset.mem_biUnion.2 ⟨(U x).card - 1, Finset.mem_range.2 (by omega), ?_⟩
    refine Finset.mem_biUnion.2 ⟨U x, Finset.mem_powersetCard.2 ⟨hU x, by omega⟩, ?_⟩
    refine Finset.mem_image.2 ⟨norm (U x) (P x), Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ?_, ?_⟩, rfl⟩
    · by_cases ht : top (U x) (P x)
      · rw [normT _ _ ht]
        exact hP x
      · rw [normF _ _ ht]
        exact Finset.sdiff_subset
    · by_cases ht : top (U x) (P x)
      · rw [normT _ _ ht]
        exact ht
      · rw [normF _ _ ht]
        exact topI _ _ (hne x) (Finset.mem_sdiff.2 ⟨(hne x).choose_spec, fun hz => ht (topI _ _ (hne x) hz)⟩)
  refine ⟨fun x => emb ⟨(U x, norm (U x) (P x)), memT x⟩, fun x y hxy => ?_⟩
  have h0 := congrArg Subtype.val (emb.injective hxy)
  have hUe : U x = U y := congrArg Prod.fst h0
  have hNe : norm (U x) (P x) = norm (U y) (P y) := congrArg Prod.snd h0
  refine ⟨hUe, ?_⟩
  rw [hUe] at hNe
  have hPx : P x ⊆ U y := hUe ▸ hP x
  by_cases t1 : top (U y) (P x) <;> by_cases t2 : top (U y) (P y)
  · left
    rwa [normT _ _ t1, normT _ _ t2] at hNe
  · right
    rwa [normT _ _ t1, normF _ _ t2] at hNe
  · right
    rw [normF _ _ t1, normT _ _ t2] at hNe
    rw [← hNe, Finset.sdiff_sdiff_eq_self hPx]
  · left
    rw [normF _ _ t1, normF _ _ t2] at hNe
    have h3 : U y \ (U y \ P x) = U y \ (U y \ P y) := congrArg (fun S => U y \ S) hNe
    rwa [Finset.sdiff_sdiff_eq_self hPx, Finset.sdiff_sdiff_eq_self (hP y)] at h3

lemma term_le (c i d e : ℕ) :
    c * 2 ^ i * 3 ^ (i + d) * 2 ^ (i + e) ≤ 4 ^ (i + d) * (3 ^ i * 2 ^ e * c) := by
  have h3 : (3 : ℕ) ^ d ≤ 4 ^ d := Nat.pow_le_pow_left (Nat.le_succ 3) d
  have h4 : (4 : ℕ) ^ i = 2 ^ i * 2 ^ i := by
    have e4 : (4 : ℕ) = 2 * 2 := rfl
    rw [e4, mul_pow]
  have h5 := Nat.mul_le_mul_left (c * 2 ^ i * 3 ^ i * 2 ^ i * 2 ^ e) h3
  calc c * 2 ^ i * 3 ^ (i + d) * 2 ^ (i + e) = c * 2 ^ i * 3 ^ i * 2 ^ i * 2 ^ e * 3 ^ d := by ring
    _ ≤ c * 2 ^ i * 3 ^ i * 2 ^ i * 2 ^ e * 4 ^ d := h5
    _ = 4 ^ (i + d) * (3 ^ i * 2 ^ e * c) := by
        rw [pow_add 4 i d, h4]
        ring

lemma binom_tail (q k : ℕ) :
    (∑ j ∈ Finset.range k, Nat.choose q (j + 1) * 2 ^ (j + 1)) * 3 ^ k * 2 ^ q ≤ 5 ^ q * 4 ^ k := by
  have hterm : ∀ j ∈ Finset.range k, Nat.choose q (j + 1) * 2 ^ (j + 1) * 3 ^ k * 2 ^ q ≤
      4 ^ k * (3 ^ (j + 1) * 2 ^ (q - (j + 1)) * Nat.choose q (j + 1)) := by
    intro j hj
    have hjk : j + 1 ≤ k := Finset.mem_range.1 hj
    rcases Nat.lt_or_ge q (j + 1) with hq | hq
    · rw [Nat.choose_eq_zero_of_lt hq]
      simp
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
      obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hq
      rw [Nat.add_sub_cancel_left]
      exact term_le _ _ _ _
  have h5 : (∑ m ∈ Finset.range (q + 1), 3 ^ m * 2 ^ (q - m) * Nat.choose q m) = 5 ^ q :=
    (add_pow 3 2 q).symm
  have hsub : (∑ j ∈ Finset.range k, 3 ^ (j + 1) * 2 ^ (q - (j + 1)) * Nat.choose q (j + 1)) ≤
      ∑ m ∈ Finset.range (q + 1), 3 ^ m * 2 ^ (q - m) * Nat.choose q m := by
    calc (∑ j ∈ Finset.range k, 3 ^ (j + 1) * 2 ^ (q - (j + 1)) * Nat.choose q (j + 1))
        ≤ (∑ j ∈ Finset.range k, 3 ^ (j + 1) * 2 ^ (q - (j + 1)) * Nat.choose q (j + 1)) +
            3 ^ 0 * 2 ^ (q - 0) * Nat.choose q 0 := Nat.le_add_right _ _
      _ = ∑ m ∈ Finset.range (k + 1), 3 ^ m * 2 ^ (q - m) * Nat.choose q m :=
          (Finset.sum_range_succ' (fun m => 3 ^ m * 2 ^ (q - m) * Nat.choose q m) k).symm
      _ ≤ ∑ m ∈ Finset.range (max k q + 1), 3 ^ m * 2 ^ (q - m) * Nat.choose q m :=
          Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      _ = ∑ m ∈ Finset.range (q + 1), 3 ^ m * 2 ^ (q - m) * Nat.choose q m :=
          (Finset.sum_subset (Finset.range_mono (by omega)) (fun m _ hm => by
            have hlt : q < m := by
              have := Finset.mem_range.not.1 hm
              omega
            rw [Nat.choose_eq_zero_of_lt hlt, Nat.mul_zero])).symm
  calc (∑ j ∈ Finset.range k, Nat.choose q (j + 1) * 2 ^ (j + 1)) * 3 ^ k * 2 ^ q
      = ∑ j ∈ Finset.range k, Nat.choose q (j + 1) * 2 ^ (j + 1) * 3 ^ k * 2 ^ q := by
        rw [Finset.sum_mul, Finset.sum_mul]
    _ ≤ ∑ j ∈ Finset.range k, 4 ^ k * (3 ^ (j + 1) * 2 ^ (q - (j + 1)) * Nat.choose q (j + 1)) :=
        Finset.sum_le_sum hterm
    _ = 4 ^ k * ∑ j ∈ Finset.range k, 3 ^ (j + 1) * 2 ^ (q - (j + 1)) * Nat.choose q (j + 1) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 4 ^ k * 5 ^ q := Nat.mul_le_mul_left _ (hsub.trans (le_of_eq h5))
    _ = 5 ^ q * 4 ^ k := Nat.mul_comm _ _

lemma growth (q k S : ℕ) (hS : S * 3 ^ k * 2 ^ q ≤ 5 ^ q * 4 ^ k) (hk : 5 * k ≤ 3 * q) :
    S ^ 5 * 27 ^ q ≤ 6250 ^ q := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
  have h1 : (S * 3 ^ k * 2 ^ q) ^ 5 ≤ (5 ^ q * 4 ^ k) ^ 5 := Nat.pow_le_pow_left hS 5
  have h3 : (3 : ℕ) ^ d ≤ 4 ^ d := Nat.pow_le_pow_left (Nat.le_succ 3) d
  have e27 : (27 : ℕ) ^ q = 3 ^ (3 * q) := by
    have e : (27 : ℕ) = 3 ^ 3 := by norm_num
    rw [e, ← pow_mul]
  have e6250 : (6250 : ℕ) ^ q = 5 ^ (5 * q) * 2 ^ q := by
    have e : (6250 : ℕ) = 5 ^ 5 * 2 := by norm_num
    rw [e, mul_pow, ← pow_mul]
  have e4 : (4 : ℕ) ^ (5 * k) * 4 ^ d = 2 ^ (6 * q) := by
    rw [← pow_add, ← hd]
    have e : (4 : ℕ) = 2 ^ 2 := by norm_num
    rw [e, ← pow_mul]
    congr 1
    omega
  have pos : 0 < 3 ^ (5 * k) * 2 ^ (5 * q) := Nat.mul_pos (Nat.pow_pos (Nat.succ_pos 2)) (Nat.pow_pos (Nat.succ_pos 1))
  refine Nat.le_of_mul_le_mul_right ?_ pos
  calc S ^ 5 * 27 ^ q * (3 ^ (5 * k) * 2 ^ (5 * q))
      = (S * 3 ^ k * 2 ^ q) ^ 5 * 3 ^ (5 * k) * 3 ^ d := by
        rw [e27, hd, pow_add]
        ring
    _ ≤ (5 ^ q * 4 ^ k) ^ 5 * 3 ^ (5 * k) * 4 ^ d := Nat.mul_le_mul (Nat.mul_le_mul_right _ h1) h3
    _ = 6250 ^ q * (3 ^ (5 * k) * 2 ^ (5 * q)) := by
        have e : (5 ^ q * 4 ^ k) ^ 5 * 3 ^ (5 * k) * 4 ^ d =
            5 ^ (5 * q) * (4 ^ (5 * k) * 4 ^ d) * 3 ^ (5 * k) := by ring
        rw [e, e4, e6250]
        ring

lemma ratio (r : ℕ) (h : 5 ≤ r) : 5 * ((r / 2) * (r - r / 2)) ≤ 3 * Nat.choose r 2 := by
  have tc := two_choose r
  have hle := Nat.le_mul_self r
  obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' r
  · subst hm
    have e1 : 2 * m / 2 = m := Nat.mul_div_cancel_left m (Nat.succ_pos 1)
    have e2 : 2 * m - m = m := by omega
    rw [e1, e2]
    have hm3 : 3 ≤ m := by omega
    have e3 : 2 * m * (2 * m) = 4 * (m * m) := by ring
    rw [e3] at tc hle
    have h3 := Nat.mul_le_mul_right m hm3
    generalize m * m = t at tc hle h3 ⊢
    omega
  · subst hm
    have e1 : (2 * m + 1) / 2 = m := by omega
    have e2 : 2 * m + 1 - m = m + 1 := by omega
    rw [e1, e2]
    have hm2 : 2 ≤ m := by omega
    have e3 : (2 * m + 1) * (2 * m + 1) = 4 * (m * m) + 4 * m + 1 := by ring
    rw [e3] at tc hle
    have h3 := Nat.mul_le_mul_right m hm2
    have e4 : m * (m + 1) = m * m + m := by ring
    rw [e4]
    generalize m * m = t at tc hle h3 ⊢
    omega

lemma same_sign (a1 b1 a2 b2 c u p : Prop) (hc : c) (h1 : u ↔ c ∧ ¬ (a1 ↔ b1)) (h2 : u ↔ c ∧ ¬ (a2 ↔ b2))
    (h3 : p ↔ c ∧ (a1 ∧ ¬ b1)) (h4 : p ↔ c ∧ (a2 ∧ ¬ b2)) : (a1 ∧ ¬ a2) ↔ (b1 ∧ ¬ b2) := by
  tauto

lemma opp_sign (a1 b1 a2 b2 c u p : Prop) (hc : c) (h1 : u ↔ c ∧ ¬ (a1 ↔ b1)) (h2 : u ↔ c ∧ ¬ (a2 ↔ b2))
    (h3 : (u ∧ ¬ p) ↔ c ∧ (a1 ∧ ¬ b1)) (h4 : p ↔ c ∧ (a2 ∧ ¬ b2)) : (a1 ∧ ¬ b2) ↔ (b1 ∧ ¬ a2) := by
  tauto

end PEqualNP.Outside.L_meta_127711

theorem PEqualNP.Outside.L_meta_127711 :
∀ (n N : Nat) (E : Finset (Fin n × Fin n)) (F : Finset (Fin N × Fin N)) (π : Fin N → Fin n),
  E.Nonempty → F.Nonempty →
  let connected := fun (s : Nat) (G : Finset (Fin s × Fin s)) =>
    (∀ e ∈ G, e.1 < e.2) ∧
    ∀ Z : Finset (Fin s), (∀ e ∈ G, e.1 ∈ Z ↔ e.2 ∈ Z) → Z = ∅ ∨ Z = Finset.univ
  connected n E → connected N F →
  let key := fun e : Fin N × Fin N => (min (π e.1) (π e.2), max (π e.1) (π e.2))
  (∀ e ∈ F, key e ∈ E) →
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let keeps := fun (s : Nat) (G : Finset (Fin s × Fin s)) (A : Finset (Finset (Fin s))) =>
    let W := Finset (Fin s)
    let bit := fun (i : Fin s) (x : W) => decide (i ∈ x)
    let neg := fun (i : Fin s) (x : W) => !(bit i x)
    let same := fun (e : Fin s × Fin s) (x : W) => bit e.1 x == bit e.2 x
    let raw : Finset (W → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit ∪
      G.image same ∪ G.image (fun e x => !(same e x))
    let need := Finset.univ.image neg ∪ G.image (fun e x => neg e.1 x && neg e.2 x) ∪
      G.image (fun e x => bit e.1 x && neg e.2 x) ∪ G.image (fun e x => neg e.1 x && bit e.2 x)
    ∀ (S : W) (p : Nat),
      let L := (raw ∪ S.image neg).toList
      (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧
        PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧ C.output < L.length+C.size ∧
        C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size, ∀ x ∈ A,
          (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
      S.Nonempty ∧ s+3*G.card-S.card ≤ p
  ∀ A : Finset (Finset (Fin n)), keeps n E A →
    let liftRows := A.image (fun z => (Finset.univ : Finset (Fin N)).filter (fun v => π v ∈ z))
    let fiber := fun x : Fin n => (Finset.univ : Finset (Fin N)).filter (fun v => π v = x)
    ∀ r : Nat, 2 ≤ r → (∀ x, (fiber x).card = r) →
    (∀ u v : Fin N, u < v → key (u,v) ∈ E → (u,v) ∈ F) →
    let colorable := fun (c : Nat) =>
      ∃ color : Fin n → Fin c, ∀ e ∈ E, color e.1 ≠ color e.2
    ∀ q : Nat, (∃ C : Finset (Finset (Fin N)), C.card ≤ q ∧ keeps N F (liftRows ∪ C)) →
      let splits := (r/2) * (r-r/2)
      let k := q*splits / Nat.choose r 2
      let colors := ((Finset.range k).sum (fun j => Nat.choose q (j+1) * 2^(j+1))) / 2
      colorable colors ∧ (5 ≤ r → (2*colors)^5 * 27^q ≤ 6250^q) := by
  intro n N E F π hEne hFne connected hE hF key hkey keeps A hkA liftRows fiber r hr hfib hfull colorable q hfit splits k
    colors
  obtain ⟨C, hCq, hk⟩ := hfit
  obtain ⟨VN, EdN⟩ := (PEqualNP.Outside.L_meta_127711.full n N E F π hE.1 hF.1 hkey hfull C).1
    ((PEqualNP.Outside.L_meta_127711.pull n N E F π hEne hFne hE hF hkey A hkA C).1 hk)
  have hDpos : 0 < Nat.choose r 2 := Nat.choose_pos hr
  have ch : ∀ x : Fin n, ∃ a b : Fin N, π a = x ∧ π b = x ∧ a ≠ b ∧ ∀ U : Finset (Finset (Fin N)),
      (∀ z, z ∈ U ↔ z ∈ C ∧ ¬ (a ∈ z ↔ b ∈ z)) → U.card ≤ k := by
    intro x
    obtain ⟨a, ha, b, hb, hab, hs⟩ := PEqualNP.Outside.L_meta_127711.pairsplit (fiber x) C (fun u z => u ∈ z) r (hfib x) hr
    refine ⟨a, b, PEqualNP.Outside.L_meta_127711.filt (fun v => π v = x) _ _ a ha,
      PEqualNP.Outside.L_meta_127711.filt (fun v => π v = x) _ _ b hb, hab, fun U hU => ?_⟩
    exact (Nat.le_div_iff_mul_le hDpos).2 ((hs U hU).trans (Nat.mul_le_mul_right _ hCq))
  choose a b ha hb hab hs using ch
  let U : Fin n → Finset (Finset (Fin N)) := fun x => C.filter (fun z => ¬ (a x ∈ z ↔ b x ∈ z))
  let P : Fin n → Finset (Finset (Fin N)) := fun x => C.filter (fun z => a x ∈ z ∧ b x ∉ z)
  have mU : ∀ x z, z ∈ U x ↔ z ∈ C ∧ ¬ (a x ∈ z ↔ b x ∈ z) := fun x z => Finset.mem_filter
  have mP : ∀ x z, z ∈ P x ↔ z ∈ C ∧ (a x ∈ z ∧ b x ∉ z) := fun x z => Finset.mem_filter
  have hne : ∀ x, (U x).Nonempty := by
    intro x
    obtain ⟨z, hz, h⟩ := VN (a x) (b x) (by rw [ha, hb]) (hab x)
    exact ⟨z, (mU x z).2 ⟨hz, h⟩⟩
  have hPU : ∀ x, P x ⊆ U x := by
    intro x z hz
    obtain ⟨hzC, h1, h2⟩ := (mP x z).1 hz
    exact (mU x z).2 ⟨hzC, fun hiff => h2 (hiff.1 h1)⟩
  obtain ⟨col, hcol⟩ := PEqualNP.Outside.L_meta_127711.signcol C q k hCq U P (fun x => Finset.filter_subset _ _) hne
    (fun x => hs x (U x) (mU x)) hPU
  refine ⟨⟨col, fun e he hce => ?_⟩, fun h5 => ?_⟩
  · obtain ⟨hUe, hPe⟩ := hcol e.1 e.2 hce
    rcases hPe with hP | hP
    · obtain ⟨z, hz, h⟩ := (EdN e he (a e.1) (b e.1) (a e.2) (b e.2) (ha _) (hb _) (ha _) (hb _)
        (Or.inl (hab _))).2.1
      have u1 : z ∈ U e.2 ↔ z ∈ C ∧ ¬ (a e.1 ∈ z ↔ b e.1 ∈ z) := by
        rw [← hUe]
        exact mU e.1 z
      have p1 : z ∈ P e.2 ↔ z ∈ C ∧ (a e.1 ∈ z ∧ b e.1 ∉ z) := by
        rw [← hP]
        exact mP e.1 z
      exact h (PEqualNP.Outside.L_meta_127711.same_sign _ _ _ _ _ _ _ hz u1 (mU e.2 z) p1 (mP e.2 z))
    · obtain ⟨z, hz, h⟩ := (EdN e he (a e.1) (b e.1) (b e.2) (a e.2) (ha _) (hb _) (hb _) (ha _)
        (Or.inl (hab _))).2.1
      have u1 : z ∈ U e.2 ↔ z ∈ C ∧ ¬ (a e.1 ∈ z ↔ b e.1 ∈ z) := by
        rw [← hUe]
        exact mU e.1 z
      have p1 : (z ∈ U e.2 ∧ ¬ z ∈ P e.2) ↔ z ∈ C ∧ (a e.1 ∈ z ∧ b e.1 ∉ z) := by
        rw [← Finset.mem_sdiff, ← hP]
        exact mP e.1 z
      exact h (PEqualNP.Outside.L_meta_127711.opp_sign _ _ _ _ _ _ _ hz u1 (mU e.2 z) p1 (mP e.2 z))
  · have h1 : k * Nat.choose r 2 ≤ q * splits := Nat.div_mul_le_self _ _
    have h2 := PEqualNP.Outside.L_meta_127711.ratio r h5
    have h3 : 5 * k * Nat.choose r 2 ≤ 3 * q * Nat.choose r 2 := by
      calc 5 * k * Nat.choose r 2 = 5 * (k * Nat.choose r 2) := by ring
        _ ≤ 5 * (q * splits) := Nat.mul_le_mul_left 5 h1
        _ = q * (5 * splits) := by ring
        _ ≤ q * (3 * Nat.choose r 2) := Nat.mul_le_mul_left q h2
        _ = 3 * q * Nat.choose r 2 := by ring
    have hk5 : 5 * k ≤ 3 * q := Nat.le_of_mul_le_mul_right h3 hDpos
    have hg := PEqualNP.Outside.L_meta_127711.growth q k _ (PEqualNP.Outside.L_meta_127711.binom_tail q k) hk5
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_div_le _ 2) 5)).trans hg
