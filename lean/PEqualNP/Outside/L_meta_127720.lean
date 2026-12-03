import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_127720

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
    ⟨fun h => (PEqualNP.Outside.L_meta_127720.memF.1 h).2,
      fun h => PEqualNP.Outside.L_meta_127720.memF.2 ⟨Finset.mem_univ _, h⟩⟩
  have mNorm : ∀ (x : W) i, i ∈ (norm x : Finset (Fin n)) ↔ i ∈ (x : Finset (Fin n)) ∧ ¬ (comp (color i) ⊆ (x : Finset (Fin n))) :=
    fun x i => PEqualNP.Outside.L_meta_127720.memF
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
      exact PEqualNP.Outside.L_meta_127720.memU'.trans (or_congr_right (mComp j i))
    · intro h j
      obtain ⟨x, hx, y, hy, d, u⟩ := h j
      refine ⟨x, hx, Finset.disjoint_left.2 (fun i k m => d i ((mComp j i).1 m) k), ?_⟩
      refine Eq.subst (motive := fun z : W => z ∈ B) ?_ hy
      refine Finset.ext (fun i => ?_)
      exact (u i).trans (PEqualNP.Outside.L_meta_127720.memU'.trans (or_congr_right (mComp j i))).symm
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
        rw [a, b, Finset.sum_eq_single_of_mem k (PEqualNP.Outside.L_meta_127720.memF.2 ⟨Finset.mem_univ _, h⟩)
          (fun j _ hj => d0 j hj)]
      · have a : f x = f (norm x) := by
          refine loc _ _ (fun i hi => ?_)
          refine Iff.symm ((mNorm x i).trans (and_iff_left ?_))
          rw [hi]; exact h
        rw [a, sub_self, Finset.sum_eq_zero]
        intro j hj
        refine d0 j (fun e => h ?_)
        rw [← e]; exact (PEqualNP.Outside.L_meta_127720.memF.1 hj).2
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
    have ok0 : PEqualNP.Outside.L_meta_127720.Ok L.length [] := ⟨by simp, by simp⟩
    let Has := fun (g : List PEqualNP.CircuitLowerBounds.Gate) (f : W → Bool) => PEqualNP.Outside.L_meta_127720.Has L g f
    have three : ∀ g, PEqualNP.Outside.L_meta_127720.Ok L.length g → ∀ e : Fin n × Fin n, ∀ a b c' d e' f' : W → Bool,
        Has g a → Has g b → Has g c' → Has g d → Has g e' → Has g f' →
        (∀ x, (a x && b x) = atom (e, 0) x) → (∀ x, (c' x && d x) = atom (e, 1) x) → (∀ x, (e' x && f' x) = atom (e, 2) x) →
        ∃ g', PEqualNP.Outside.L_meta_127720.Ext L.length g g' ∧ g'.length = g.length + 3 ∧ ∀ k, Has g' (atom (e, k)) := by
      intro g ok e a b c' d e' f' ha hb hc hd he hf q0 q1 q2
      obtain ⟨g1, x1, l1, h1⟩ := PEqualNP.Outside.L_meta_127720.Has.gate ok PEqualNP.CircuitLowerBounds.GateOp.and (Or.inl rfl) ha hb
        (f := atom (e, 0)) (fun x => by rw [← q0]; simp [PEqualNP.CircuitLowerBounds.GateOp.eval])
      obtain ⟨g2, x2, l2, h2⟩ := PEqualNP.Outside.L_meta_127720.Has.gate x1.1 PEqualNP.CircuitLowerBounds.GateOp.and (Or.inl rfl)
        (hc.mono x1) (hd.mono x1) (f := atom (e, 1)) (fun x => by rw [← q1]; simp [PEqualNP.CircuitLowerBounds.GateOp.eval])
      obtain ⟨g3, x3, l3, h3⟩ := PEqualNP.Outside.L_meta_127720.Has.gate x2.1 PEqualNP.CircuitLowerBounds.GateOp.and (Or.inl rfl)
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
        (Tᶜ).card = m → S ⊆ T → F ⊆ E → (∀ e ∈ F, e.1 ∈ T ∧ e.2 ∈ T) → PEqualNP.Outside.L_meta_127720.Ok L.length g →
        (∀ v ∈ T, Has g (neg v)) → (∀ e ∈ F, ∀ k, Has g (atom (e, k))) → g.length + S.card = 3 * F.card + T.card →
        ∃ (F' : Finset (Fin n × Fin n)) (g' : List PEqualNP.CircuitLowerBounds.Gate), F' ⊆ E ∧
          PEqualNP.Outside.L_meta_127720.Ok L.length g' ∧ (∀ v, Has g' (neg v)) ∧ (∀ e ∈ F', ∀ k, Has g' (atom (e, k))) ∧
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
        have bitHas : ∀ i, Has g (bit i) := fun i => PEqualNP.Outside.L_meta_127720.Has.input g (inRaw _ (rawB i))
        have sHas : Has g (same e) := PEqualNP.Outside.L_meta_127720.Has.input g (inRaw _ (rawS e he))
        have dHas : Has g (fun x => !(same e x)) := PEqualNP.Outside.L_meta_127720.Has.input g (inRaw _ (rawD e he))
        have step : ∀ v, v ∉ T → (v = e.1 ∨ v = e.2) → (∀ w, (w = e.1 ∨ w = e.2) → w ≠ v → w ∈ T) →
            ∀ g3 : List PEqualNP.CircuitLowerBounds.Gate, PEqualNP.Outside.L_meta_127720.Ext L.length g g3 → g3.length = g.length + 3 →
            (∀ k, Has g3 (atom (e, k))) → ∀ i j : Fin 3, (∀ x, (atom (e, i) x || atom (e, j) x) = neg v x) →
            ∃ (F' : Finset (Fin n × Fin n)) (g' : List PEqualNP.CircuitLowerBounds.Gate), F' ⊆ E ∧
              PEqualNP.Outside.L_meta_127720.Ok L.length g' ∧ (∀ v, Has g' (neg v)) ∧ (∀ e ∈ F', ∀ k, Has g' (atom (e, k))) ∧
              g'.length + S.card = 3 * F'.card + n := by
          intro v vT vend other g3 x3 l3 h3 i j hor
          obtain ⟨g4, x4, l4, h4⟩ := PEqualNP.Outside.L_meta_127720.Has.gate x3.1 PEqualNP.CircuitLowerBounds.GateOp.or (Or.inr rfl)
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
      (fun v hv => PEqualNP.Outside.L_meta_127720.Has.input [] (inL _ (Or.inr (Finset.mem_image_of_mem _ hv))))
      (by simp) (by simp)
    have rest : ∀ R : Finset (Fin n × Fin n), R ⊆ E → Disjoint F R →
        ∃ g', PEqualNP.Outside.L_meta_127720.Ok L.length g' ∧ (∀ v, Has g' (neg v)) ∧ (∀ e ∈ F ∪ R, ∀ k, Has g' (atom (e, k))) ∧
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
        have bitHas : ∀ i, Has g1 (bit i) := fun i => PEqualNP.Outside.L_meta_127720.Has.input g1 (inRaw _ (rawB i))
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
    refine ⟨⟨g', 0⟩, ?_, PEqualNP.Outside.L_meta_127720.reads_of_ok' ok' 0, ?_, ?_, ?_⟩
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
        have ok0 : PEqualNP.Outside.L_meta_127720.Ok L.length [] := ⟨by simp, by simp⟩
        obtain ⟨g, o, ext, ho, hv⟩ := PEqualNP.Outside.L_meta_127720.build_many (n := L.length) _ _ f0 t0 need.card T bnd [] ok0
        have f1 := List.idxOf_lt_length_iff.2 hf
        refine ⟨⟨g, L.idxOf (fun _ => false)⟩, ?_, PEqualNP.Outside.L_meta_127720.reads_of_ok' ext.1 _, ?_, ?_⟩
        · intro h hh
          have := ext.1.1 h hh
          exact ⟨by simpa using this.1, this.2⟩
        · show L.idxOf (fun _ => false) < L.length + g.length
          omega
        · intro f hfn
          refine ⟨o (ord ⟨f, hfn⟩), ho _, fun y hy => ?_⟩
          have len : (L.map (fun g => g y)).length = L.length := List.length_map _
          have e0 := (PEqualNP.Outside.L_meta_127720.wire_of L _ hf y).2
          have e1 := (PEqualNP.Outside.L_meta_127720.wire_of L _ ht y).2
          have key := hv _ len e0 e1 (ord ⟨f, hfn⟩)
          change PEqualNP.Outside.L_meta_127720.val (L.map (fun g => g y)) g (o (ord ⟨f, hfn⟩)) = f y
          rw [key, Bool.eq_iff_iff]
          unfold PEqualNP.Outside.L_meta_127720.dnf
          rw [List.any_eq_true]
          simp only [T, Equiv.symm_apply_apply]
          constructor
          · rintro ⟨term, hterm, hall⟩
            obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hterm
            obtain ⟨hxA, hfx⟩ := List.mem_filter.1 hx
            refine mono f hfn x (Finset.mem_toList.1 hxA) y hy (fun h hh hx1 => ?_) (of_decide_eq_true hfx)
            have wx := PEqualNP.Outside.L_meta_127720.wire_of L h hh x
            have wy := PEqualNP.Outside.L_meta_127720.wire_of L h hh y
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
        · refine PEqualNP.Outside.L_meta_127720.memU'.trans (or_congr_right ?_)
          exact PEqualNP.Outside.L_meta_127720.memF.trans (and_iff_right (Finset.mem_univ i))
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
          refine PEqualNP.Outside.L_meta_127720.and_wires _ ps (fun p hp => ?_)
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
          exact (PEqualNP.Outside.L_meta_127720.wire_of L h (mem h hh) x).2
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
            rw [(PEqualNP.Outside.L_meta_127720.wire_of L _ (firstL q') x).2,
              (PEqualNP.Outside.L_meta_127720.wire_of L _ (secondL q') x).2, atomEq q' r x (fun i => hrA i x hx)]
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
        · obtain ⟨y, hy, rfl⟩ := PEqualNP.Outside.L_meta_127720.memI'' h
          obtain ⟨x, hx, rfl⟩ := PEqualNP.Outside.L_meta_127720.memI'' hy
          rw [normNorm]
          exact PEqualNP.Outside.L_meta_127720.memI'.symm' hx rfl
        · obtain ⟨x, hx, rfl⟩ := PEqualNP.Outside.L_meta_127720.memI'' h
          exact PEqualNP.Outside.L_meta_127720.memI'.symm' h (normNorm x)
      · intro j
        obtain ⟨x, hx, -, -, d, -⟩ := flipsA j
        exact ⟨norm x, PEqualNP.Outside.L_meta_127720.memI'.symm' hx rfl, normLow x j d⟩
      · intro f hf g hg hd
        by_contra hno
        refine cheap f hf g hg (fun x hx => ?_)
        have same_ : f (norm x) = g (norm x) := by
          by_contra h
          exact hno ⟨norm x, PEqualNP.Outside.L_meta_127720.memI'.symm' hx rfl, h⟩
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
          obtain ⟨x, hx, rfl⟩ := PEqualNP.Outside.L_meta_127720.memI'' hz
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
          have := PEqualNP.Outside.L_meta_127720.circuit_mono C.gates gk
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
          have := PEqualNP.Outside.L_meta_127720.val_input (L.map (fun g => g x)) C.gates (wj q) (by rw [List.length_map]; exact hc')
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
      PEqualNP.Outside.L_meta_127720.memU'.trans (or_congr_right (mComp j i))
    have F : ∀ j, Fl (s j) (up j) j := fun j =>
      ⟨fun i hi k => Finset.disjoint_left.1 (hs j).2 k ((mComp j i).2 hi), mU j⟩
    have fix : ∀ z ∈ P, norm z = z := by
      intro z hz
      have : z ∈ P.image norm := by rw [adm.1]; exact hz
      obtain ⟨x, -, rfl⟩ := PEqualNP.Outside.L_meta_127720.memI'' this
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
      · obtain ⟨x, hx, rfl⟩ := PEqualNP.Outside.L_meta_127720.memI'' h
        rcases PEqualNP.Outside.L_meta_127720.memU'.1 hx with k | k
        · rw [fix x k]; exact k
        · obtain ⟨j, -, rfl⟩ := PEqualNP.Outside.L_meta_127720.memI'' k
          rw [normFlip _ _ _ (F j), fix _ (hs j).1]
          exact (hs j).1
      · exact PEqualNP.Outside.L_meta_127720.memI'.symm' (PEqualNP.Outside.L_meta_127720.memU'.2 (Or.inl h)) (fix z h)
    refine ⟨img, ?_, ?_⟩
    · refine (equiv _).2 ⟨?_, (flipsIff _).2 (fun j => ?_)⟩
      · exact Eq.subst (motive := admissible) img.symm adm
      · refine ⟨s j, PEqualNP.Outside.L_meta_127720.memU'.2 (Or.inl (hs j).1), up j,
          PEqualNP.Outside.L_meta_127720.memU'.2 (Or.inr (PEqualNP.Outside.L_meta_127720.memI'.symm' (Finset.mem_univ j) rfl)), F j⟩
    · have dis : Disjoint P (Finset.univ.image up) := by
        rw [Finset.disjoint_right]
        intro z hz
        obtain ⟨j, -, rfl⟩ := PEqualNP.Outside.L_meta_127720.memI'' hz
        exact notP j
      refine (PEqualNP.Outside.L_meta_127720.cardDis dis).trans ?_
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
        obtain ⟨x, hx, rfl⟩ := PEqualNP.Outside.L_meta_127720.memI'' hz
        exact PEqualNP.Outside.L_meta_127720.memI'.symm' (a := Quot.mk _ ⟨x, hx⟩) (Finset.mem_univ _) rfl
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
    have base := (PEqualNP.Outside.L_meta_127720.sample s 1 G color con.1 hsurj hcomp).1 A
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
      Finset.eq_univ_of_forall (fun i => PEqualNP.Outside.L_meta_127720.memF.2 ⟨Finset.mem_univ _, Subsingleton.elim _ _⟩)
    let norm : Finset (Fin s) → Finset (Fin s) := fun x => x.filter (fun i => ¬ comp (color i) ⊆ x)
    have mN : ∀ x i, i ∈ norm x ↔ i ∈ x ∧ ¬ comp (color i) ⊆ x := fun x i => PEqualNP.Outside.L_meta_127720.memF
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
        refine Finset.eq_univ_of_forall (fun i => PEqualNP.Outside.L_meta_127720.memU'.2 (Or.inr ?_))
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
      obtain ⟨y, hy, rfl⟩ := PEqualNP.Outside.L_meta_127720.memI'' hz
      by_cases yu : y = Finset.univ
      · exact absurd (show f (norm y) = g (norm y) by rw [yu, normU]; exact h.1) ne_
      · refine ⟨y, hy, fun q => ne_ ?_⟩
        show f (norm y) = g (norm y)
        rw [normO y yu]; exact q
    · rintro ⟨e0, eU, dis⟩ S p
      refine Iff.trans ((base.2 ⟨⟨?_, ?_, ?_⟩, ?_⟩) S p) (and_congr_left' (cond S))
      · refine Finset.ext (fun z => ⟨fun h => ?_, fun h => ?_⟩)
        · obtain ⟨y, hy, rfl⟩ := PEqualNP.Outside.L_meta_127720.memI'' h
          obtain ⟨x, hx, rfl⟩ := PEqualNP.Outside.L_meta_127720.memI'' hy
          exact PEqualNP.Outside.L_meta_127720.memI'.symm' hx (normNorm x).symm
        · obtain ⟨x, hx, rfl⟩ := PEqualNP.Outside.L_meta_127720.memI'' h
          exact PEqualNP.Outside.L_meta_127720.memI'.symm' h (normNorm x)
      · intro j
        refine ⟨∅, PEqualNP.Outside.L_meta_127720.memI'.symm' e0 normE, ?_⟩
        exact Finset.disjoint_left.2 (fun i hi => absurd hi (Finset.notMem_empty i))
      · intro f hf g hg de
        obtain ⟨x, hx, ne_⟩ := dis f hf g hg
        by_cases xu : x = Finset.univ
        · refine ⟨∅, PEqualNP.Outside.L_meta_127720.memI'.symm' e0 normE, fun q => ne_ ?_⟩
          have d0 := congrFun de 0
          change ((f (comp 0)).toNat : Int) - ((f ∅).toNat : Int) = ((g (comp 0)).toNat : Int) - ((g ∅).toNat : Int) at d0
          rw [compU, q] at d0
          rw [xu]
          exact toNatInj _ _ (sub_left_inj.1 d0)
        · exact ⟨x, PEqualNP.Outside.L_meta_127720.memI'.symm' hx (normO x xu), ne_⟩
      · intro j
        refine ⟨∅, e0, Finset.disjoint_left.2 (fun i hi => absurd hi (Finset.notMem_empty i)), ?_⟩
        refine Eq.subst (motive := fun S : Finset (Fin s) => S ∈ A) ?_ eU
        symm
        refine Finset.eq_univ_of_forall (fun i => PEqualNP.Outside.L_meta_127720.memU'.2 (Or.inr ?_))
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
          · obtain ⟨i, -, e⟩ := PEqualNP.Outside.L_meta_127720.memI'' h
            exact Or.inl ⟨i, e.symm⟩
          · obtain ⟨e, he, q⟩ := PEqualNP.Outside.L_meta_127720.memI'' h
            exact Or.inr (Or.inl ⟨e, he, q.symm⟩)
        · obtain ⟨e, he, q⟩ := PEqualNP.Outside.L_meta_127720.memI'' h
          exact Or.inr (Or.inr ⟨e, Or.inl he, q.symm⟩)
      · obtain ⟨e, he, q⟩ := PEqualNP.Outside.L_meta_127720.memI'' h
        exact Or.inr (Or.inr ⟨(e.2, e.1), Or.inr he, q.symm.trans (swapped s e)⟩)
    · rintro (⟨i, rfl⟩ | ⟨e, he, rfl⟩ | ⟨a, ha | ha, rfl⟩)
      · exact Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl
          (PEqualNP.Outside.L_meta_127720.memI'.symm' (Finset.mem_univ i) rfl))))))
      · exact Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inr
          (PEqualNP.Outside.L_meta_127720.memI'.symm' he rfl))))))
      · exact Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inr
          (PEqualNP.Outside.L_meta_127720.memI'.symm' ha rfl))))
      · exact Finset.mem_union.2 (Or.inr (PEqualNP.Outside.L_meta_127720.memI'.symm' ha (swapped s (a.2, a.1))))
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
    PEqualNP.Outside.L_meta_127720.memF.trans (and_iff_right (Finset.mem_univ _))
  have mLift : ∀ x, x ∈ liftRows ↔ ∃ z ∈ A, pull z = x := by
    intro x
    constructor
    · intro h
      obtain ⟨z, hz, q⟩ := PEqualNP.Outside.L_meta_127720.memI'' h
      refine ⟨z, hz, Finset.ext (fun v => (mP z v).trans ?_)⟩
      rw [← q]
      exact (Iff.trans (PEqualNP.Outside.L_meta_127720.memF (p := fun w => π w ∈ z)) (and_iff_right (Finset.mem_univ v))).symm
    · rintro ⟨z, hz, rfl⟩
      refine PEqualNP.Outside.L_meta_127720.memI'.symm' hz (Finset.ext (fun v => ?_))
      exact (Iff.trans (PEqualNP.Outside.L_meta_127720.memF (p := fun w => π w ∈ z)) (and_iff_right (Finset.mem_univ v))).trans (mP z v).symm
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
            rcases PEqualNP.Outside.L_meta_127720.memIns.1 hg with h | h
            · rw [h]; exact PEqualNP.Outside.L_meta_127720.memIns.2 (Or.inl rfl)
            · rw [Finset.mem_singleton.1 h]
              exact PEqualNP.Outside.L_meta_127720.memIns.2 (Or.inr (Finset.mem_singleton_self _))
          · rcases PEqualNP.Outside.L_meta_127720.memIns.1 hg with h | h
            · rw [h]
            · rw [Finset.mem_singleton.1 h]
        · obtain ⟨i, -, q⟩ := PEqualNP.Outside.L_meta_127720.memI'' hg
          refine ⟨bitOf n (π i), Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inr
            (PEqualNP.Outside.L_meta_127720.memI'.symm' (Finset.mem_univ _) rfl)))))), fun z => ?_⟩
          rw [← q]; exact bitP i z
      · obtain ⟨e, he, q⟩ := PEqualNP.Outside.L_meta_127720.memI'' hg
        obtain ⟨e', he', r⟩ := sameOf e he
        refine ⟨fun z => bitOf n e'.1 z == bitOf n e'.2 z, Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inr
          (PEqualNP.Outside.L_meta_127720.memI'.symm' he' rfl)))), fun z => ?_⟩
        rw [← q]; exact r z
    · obtain ⟨e, he, q⟩ := PEqualNP.Outside.L_meta_127720.memI'' hg
      obtain ⟨e', he', r⟩ := sameOf e he
      refine ⟨fun z => !(bitOf n e'.1 z == bitOf n e'.2 z), Finset.mem_union.2 (Or.inr
        (PEqualNP.Outside.L_meta_127720.memI'.symm' he' rfl)), fun z => ?_⟩
      rw [← q]
      exact congrArg (fun b => !b) (r z)
  have mLab : ∀ v z, z ∈ label v ↔ z ∈ B ∧ v ∈ z := fun v z => PEqualNP.Outside.L_meta_127720.memF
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
      rw [PEqualNP.Outside.L_meta_127720.memU', mLab, mLab, and_iff_right hx, and_iff_right hx]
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
      · simp only [PEqualNP.Outside.L_meta_127720.memU', mLab, hx, false_and]
  have labDf : ∀ a b c d, label a \ label b = label c \ label d ↔ ∀ x ∈ B, df N a b x = df N c d x := by
    intro a b c d
    have m : ∀ a b x, x ∈ B → (x ∈ label a \ label b ↔ (a ∈ x ∧ b ∉ x)) := fun a b x hx => by
      rw [PEqualNP.Outside.L_meta_127720.memSd, mLab, mLab, and_iff_right hx, and_iff_right hx]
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
      · simp only [PEqualNP.Outside.L_meta_127720.memSd, mLab, hx, false_and]
  have memArcs : ∀ a, a ∈ arcs ↔ arcsOf N F a := by
    intro a
    refine PEqualNP.Outside.L_meta_127720.memU'.trans (or_congr_right ?_)
    constructor
    · intro h
      obtain ⟨e, he, q⟩ := PEqualNP.Outside.L_meta_127720.memI'' h
      rw [← q]; exact he
    · intro h
      exact PEqualNP.Outside.L_meta_127720.memI'.symm' h rfl
  refine (char N F (liftRows ∪ B) hFne hF).trans ?_
  have inL : ∀ z ∈ A, pull z ∈ liftRows ∪ B := fun z hz =>
    PEqualNP.Outside.L_meta_127720.memU'.2 (Or.inl ((mLift _).2 ⟨z, hz, rfl⟩))
  have inB : ∀ x ∈ B, x ∈ liftRows ∪ B := fun x hx => PEqualNP.Outside.L_meta_127720.memU'.2 (Or.inr hx)
  constructor
  · rintro ⟨-, -, dis⟩
    have clash : ∀ f ∈ needOf N F, ∀ g ∈ needOf N F, (∀ z, f (pull z) = g (pull z)) → (∀ x ∈ B, f x = g x) → f = g := by
      intro f hf g hg h1 h2
      by_contra ne_
      obtain ⟨x, hx, d⟩ := dis f hf g (Or.inr ⟨hg, ne_⟩)
      rcases PEqualNP.Outside.L_meta_127720.memU'.1 hx with q | q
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

lemma neD {α : Type} [DecidableEq α] (B : Finset α) (p q p' q' : α → Prop) [DecidablePred p] [DecidablePred q]
    [DecidablePred p'] [DecidablePred q'] :
    B.filter p \ B.filter q ≠ B.filter p' \ B.filter q' ↔ ∃ z ∈ B, ¬ ((p z ∧ ¬ q z) ↔ (p' z ∧ ¬ q' z)) := by
  constructor
  · intro h
    by_contra hno
    exact h ((labD B p q p' q').2 (fun z hz => by_contra (fun hh => hno ⟨z, hz, hh⟩)))
  · rintro ⟨z, hz, h⟩ he
    exact h ((labD B p q p' q').1 he z hz)

lemma neU {α : Type} [DecidableEq α] (B : Finset α) (p q p' q' : α → Prop) [DecidablePred p] [DecidablePred q]
    [DecidablePred p'] [DecidablePred q'] :
    B.filter p ∪ B.filter q ≠ B.filter p' ∪ B.filter q' ↔ ∃ z ∈ B, ¬ ((p z ∨ q z) ↔ (p' z ∨ q' z)) := by
  constructor
  · intro h
    by_contra hno
    exact h ((labU B p q p' q').2 (fun z hz => by_contra (fun hh => hno ⟨z, hz, hh⟩)))
  · rintro ⟨z, hz, h⟩ he
    exact h ((labU B p q p' q').1 he z hz)

lemma multi {α : Type} [DecidableEq α] (B An : Finset α) (r : ℕ) (X Y : Fin r → α → Prop)
    (hs : ∀ k : Fin r, ∃ z ∈ An, (∀ a, X a z ↔ a = k) ∧ (∀ b, Y b z ↔ b = k))
    (hc : ∀ k : Fin r, ∃ z ∈ An, (∀ a, X a z ↔ a ≠ k) ∧ (∀ b, Y b z ↔ b ≠ k))
    (hall : ∀ z ∈ An, (∃ k, (∀ a, X a z ↔ a = k) ∧ (∀ b, Y b z ↔ b = k)) ∨
      (∃ k, (∀ a, X a z ↔ a ≠ k) ∧ (∀ b, Y b z ↔ b ≠ k))) :
    (∀ a a' b b' : Fin r, (a ≠ a' ∨ b ≠ b') →
      (∃ z ∈ An ∪ B, ¬ ((X a z ∨ Y b z) ↔ (X a' z ∨ Y b' z))) ∧
      (∃ z ∈ An ∪ B, ¬ ((X a z ∧ ¬ Y b z) ↔ (X a' z ∧ ¬ Y b' z))) ∧
      (∃ z ∈ An ∪ B, ¬ ((Y b z ∧ ¬ X a z) ↔ (Y b' z ∧ ¬ X a' z)))) ↔
    (∀ i j : Fin r, i < j →
      (∃ z ∈ B, ¬ ((X i z ∧ ¬ Y i z) ↔ (X j z ∧ ¬ Y j z))) ∧
      (∃ z ∈ B, ¬ ((Y i z ∧ ¬ X i z) ↔ (Y j z ∧ ¬ X j z))) ∧
      (∃ z ∈ B, ¬ ((X i z ∨ Y j z) ↔ (X j z ∨ Y i z)))) := by
  constructor
  · intro H i j hij
    have ne : i ≠ j := ne_of_lt hij
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨z, hz, h⟩ := (H i j i j (Or.inl ne)).2.1
      rcases Finset.mem_union.1 hz with ha | hb
      · exfalso
        apply h
        rcases hall z ha with ⟨k, hx, hy⟩ | ⟨k, hx, hy⟩
        · rw [hx i, hy i, hx j, hy j]
          tauto
        · rw [hx i, hy i, hx j, hy j]
          tauto
      · exact ⟨z, hb, h⟩
    · obtain ⟨z, hz, h⟩ := (H i j i j (Or.inl ne)).2.2
      rcases Finset.mem_union.1 hz with ha | hb
      · exfalso
        apply h
        rcases hall z ha with ⟨k, hx, hy⟩ | ⟨k, hx, hy⟩
        · rw [hx i, hy i, hx j, hy j]
          tauto
        · rw [hx i, hy i, hx j, hy j]
          tauto
      · exact ⟨z, hb, h⟩
    · obtain ⟨z, hz, h⟩ := (H i j j i (Or.inl ne)).1
      rcases Finset.mem_union.1 hz with ha | hb
      · exfalso
        apply h
        rcases hall z ha with ⟨k, hx, hy⟩ | ⟨k, hx, hy⟩
        · rw [hx i, hy i, hx j, hy j]
          tauto
        · rw [hx i, hy i, hx j, hy j]
          tauto
      · exact ⟨z, hb, h⟩
  · intro D a a' b b' hne
    have D1 : ∀ i j : Fin r, i ≠ j → ∃ z ∈ An ∪ B, ¬ ((X i z ∧ ¬ Y i z) ↔ (X j z ∧ ¬ Y j z)) := by
      intro i j h
      rcases lt_or_gt_of_ne h with q | q
      · obtain ⟨z, hz, hh⟩ := (D i j q).1
        exact ⟨z, Finset.mem_union_right _ hz, hh⟩
      · obtain ⟨z, hz, hh⟩ := (D j i q).1
        exact ⟨z, Finset.mem_union_right _ hz, fun w => hh w.symm⟩
    have D2 : ∀ i j : Fin r, i ≠ j → ∃ z ∈ An ∪ B, ¬ ((Y i z ∧ ¬ X i z) ↔ (Y j z ∧ ¬ X j z)) := by
      intro i j h
      rcases lt_or_gt_of_ne h with q | q
      · obtain ⟨z, hz, hh⟩ := (D i j q).2.1
        exact ⟨z, Finset.mem_union_right _ hz, hh⟩
      · obtain ⟨z, hz, hh⟩ := (D j i q).2.1
        exact ⟨z, Finset.mem_union_right _ hz, fun w => hh w.symm⟩
    have D3 : ∀ i j : Fin r, i ≠ j → ∃ z ∈ An ∪ B, ¬ ((X i z ∨ Y j z) ↔ (X j z ∨ Y i z)) := by
      intro i j h
      rcases lt_or_gt_of_ne h with q | q
      · obtain ⟨z, hz, hh⟩ := (D i j q).2.2
        exact ⟨z, Finset.mem_union_right _ hz, hh⟩
      · obtain ⟨z, hz, hh⟩ := (D j i q).2.2
        exact ⟨z, Finset.mem_union_right _ hz, fun w => hh w.symm⟩
    have AN : ∀ k : Fin r, ∃ z ∈ An ∪ B, (∀ a, X a z ↔ a = k) ∧ (∀ b, Y b z ↔ b = k) := fun k => by
      obtain ⟨z, hz, h⟩ := hs k
      exact ⟨z, Finset.mem_union_left _ hz, h⟩
    have CN : ∀ k : Fin r, ∃ z ∈ An ∪ B, (∀ a, X a z ↔ a ≠ k) ∧ (∀ b, Y b z ↔ b ≠ k) := fun k => by
      obtain ⟨z, hz, h⟩ := hc k
      exact ⟨z, Finset.mem_union_left _ hz, h⟩
    clear D hs hc hall
    refine ⟨?_, ?_, ?_⟩
    · by_cases c : a = b' ∧ b = a'
      · obtain ⟨rfl, rfl⟩ := c
        exact D3 a b (fun q => hne.elim (fun h => h q) (fun h => h q.symm))
      · by_cases c1 : a = a' ∨ a = b'
        · by_cases c2 : b = a' ∨ b = b'
          · by_cases c3 : a' = a ∨ a' = b
            · obtain ⟨z, hz, hx, hy⟩ := AN b'
              refine ⟨z, hz, ?_⟩
              rw [hx a, hy b, hx a', hy b']
              tauto
            · obtain ⟨z, hz, hx, hy⟩ := AN a'
              refine ⟨z, hz, ?_⟩
              rw [hx a, hy b, hx a', hy b']
              tauto
          · obtain ⟨z, hz, hx, hy⟩ := AN b
            refine ⟨z, hz, ?_⟩
            rw [hx a, hy b, hx a', hy b']
            tauto
        · obtain ⟨z, hz, hx, hy⟩ := AN a
          refine ⟨z, hz, ?_⟩
          rw [hx a, hy b, hx a', hy b']
          tauto
    · by_cases e1 : a = b
      · by_cases e2 : a' = b'
        · subst e1
          subst e2
          exact D1 a a' (hne.elim id id)
        · obtain ⟨z, hz, hx, hy⟩ := AN a'
          refine ⟨z, hz, ?_⟩
          rw [hx a, hy b, hx a', hy b']
          subst_vars
          tauto
      · by_cases e2 : a' = b'
        · obtain ⟨z, hz, hx, hy⟩ := AN a
          refine ⟨z, hz, ?_⟩
          rw [hx a, hy b, hx a', hy b']
          subst_vars
          tauto
        · by_cases e3 : a = a'
          · obtain ⟨z, hz, hx, hy⟩ := CN b
            refine ⟨z, hz, ?_⟩
            rw [hx a, hy b, hx a', hy b']
            subst_vars
            tauto
          · obtain ⟨z, hz, hx, hy⟩ := AN a
            refine ⟨z, hz, ?_⟩
            rw [hx a, hy b, hx a', hy b']
            tauto
    · by_cases e1 : a = b
      · by_cases e2 : a' = b'
        · subst e1
          subst e2
          exact D2 a a' (hne.elim id id)
        · obtain ⟨z, hz, hx, hy⟩ := AN b'
          refine ⟨z, hz, ?_⟩
          rw [hx a, hy b, hx a', hy b']
          subst_vars
          tauto
      · by_cases e2 : a' = b'
        · obtain ⟨z, hz, hx, hy⟩ := AN b
          refine ⟨z, hz, ?_⟩
          rw [hx a, hy b, hx a', hy b']
          subst_vars
          tauto
        · by_cases e3 : b = b'
          · obtain ⟨z, hz, hx, hy⟩ := CN a
            refine ⟨z, hz, ?_⟩
            rw [hx a, hy b, hx a', hy b']
            subst_vars
            tauto
          · obtain ⟨z, hz, hx, hy⟩ := AN b
            refine ⟨z, hz, ?_⟩
            rw [hx a, hy b, hx a', hy b']
            tauto

lemma filt3 {α : Type} (p : α → Prop) (d : DecidablePred p) (s : Finset α) (a : α)
    (h : a ∈ @Finset.filter α p d s) : p a := (Finset.mem_filter.1 h).2

lemma filtI {α : Type} (p : α → Prop) (d : DecidablePred p) (s : Finset α) (a : α)
    (hs : a ∈ s) (h : p a) : a ∈ @Finset.filter α p d s := Finset.mem_filter.2 ⟨hs, h⟩

lemma balanced_exists (r d : ℕ) :
    ∃ w0 : Fin (r * d) → Fin r,
      ∀ i, ((Finset.univ : Finset (Fin (r * d))).filter (fun p => w0 p = i)).card = d := by
  refine ⟨fun p => (finProdFinEquiv.symm p).1, fun i => ?_⟩
  have h : (({i} : Finset (Fin r)) ×ˢ (Finset.univ : Finset (Fin d))).card =
      ((Finset.univ : Finset (Fin (r * d))).filter (fun p => (finProdFinEquiv.symm p).1 = i)).card := by
    refine Finset.card_bij (fun q _ => finProdFinEquiv q) ?_ ?_ ?_
    · intro q hq
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rw [Equiv.symm_apply_apply]
      exact Finset.mem_singleton.1 (Finset.mem_product.1 hq).1
    · intro q _ q' _ h
      exact finProdFinEquiv.injective h
    · intro p hp
      exact ⟨finProdFinEquiv.symm p, Finset.mem_product.2 ⟨Finset.mem_singleton.2 (Finset.mem_filter.1 hp).2,
        Finset.mem_univ _⟩, Equiv.apply_symm_apply _ _⟩
  rw [← h, Finset.card_product, Finset.card_singleton, Finset.card_univ, Fintype.card_fin, Nat.one_mul]

lemma perm2 {α : Type} [Fintype α] [DecidableEq α] (A A' S S' : Finset α) (h1 : A.card = S.card)
    (h2 : A'.card = S'.card) (hA : Disjoint A A') (hS : Disjoint S S') :
    ∃ σ : Equiv.Perm α, A.image σ = S ∧ A'.image σ = S' := by
  let e1 := Finset.equivOfCardEq h1
  let e2 := Finset.equivOfCardEq h2
  let f0 : α → α := fun p => if h : p ∈ A then (e1 ⟨p, h⟩ : α) else if h' : p ∈ A' then (e2 ⟨p, h'⟩ : α) else p
  have f0A : ∀ p (h : p ∈ A), f0 p = (e1 ⟨p, h⟩ : α) := fun p h => dite_eq_left h
  have f0A' : ∀ p (h : p ∈ A'), f0 p = (e2 ⟨p, h⟩ : α) := fun p h => by
    have hn : p ∉ A := Finset.disjoint_right.1 hA h
    show (if h : p ∈ A then (e1 ⟨p, h⟩ : α) else if h' : p ∈ A' then (e2 ⟨p, h'⟩ : α) else p) = _
    rw [dite_eq_right hn, dite_eq_left h]
  have hinj : Set.InjOn f0 (↑(A ∪ A') : Set α) := by
    intro p hp q hq hpq
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hp) with a | a <;>
      rcases Finset.mem_union.1 (Finset.mem_coe.1 hq) with b | b
    · rw [f0A p a, f0A q b] at hpq
      exact congrArg Subtype.val (e1.injective (Subtype.ext hpq))
    · rw [f0A p a, f0A' q b] at hpq
      exact absurd (hpq ▸ (e1 ⟨p, a⟩).2) (Finset.disjoint_right.1 hS (e2 ⟨q, b⟩).2)
    · rw [f0A' p a, f0A q b] at hpq
      exact absurd (hpq ▸ (e1 ⟨q, b⟩).2) (Finset.disjoint_right.1 hS (e2 ⟨p, a⟩).2)
    · rw [f0A' p a, f0A' q b] at hpq
      exact congrArg Subtype.val (e2.injective (Subtype.ext hpq))
  obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq (α := α) (t := (Finset.univ : Finset α))
    (by rw [Finset.card_univ]) (s := A ∪ A') (f := f0) (Finset.subset_univ _) hinj
  let σ : Equiv.Perm α := g.trans (Equiv.subtypeUnivEquiv (fun x => Finset.mem_univ x))
  have σval : ∀ p, σ p = (g p : α) := fun p => rfl
  refine ⟨σ, ?_, ?_⟩
  · refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hy
      rw [σval, hg p (Finset.mem_union_left _ hp), f0A p hp]
      exact (e1 ⟨p, hp⟩).2
    · rw [Finset.card_image_of_injective _ σ.injective, h1]
  · refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hy
      rw [σval, hg p (Finset.mem_union_right _ hp), f0A' p hp]
      exact (e2 ⟨p, hp⟩).2
    · rw [Finset.card_image_of_injective _ σ.injective, h2]

lemma fibre_count (r d : ℕ) (i j : Fin r) (hij : i ≠ j) (u : Fin (r * d) → Fin r)
    (hu : ∀ s, ((Finset.univ : Finset (Fin (r * d))).filter (fun p => u p = s)).card = d)
    (Bset Fb : Finset (Fin (r * d) → Fin r))
    (hB : ∀ w, w ∈ Bset ↔ ∀ s, ((Finset.univ : Finset (Fin (r * d))).filter (fun p => w p = s)).card = d)
    (hFb : ∀ w ∈ Fb, w ∈ Bset ∧
      ((Finset.univ : Finset (Fin (r * d))).filter (fun p => w p = i) = Finset.univ.filter (fun p => u p = i)) ∧
      ((Finset.univ : Finset (Fin (r * d))).filter (fun p => w p = j) = Finset.univ.filter (fun p => u p = j))) :
    Fb.card * (Nat.choose (r * d) d * Nat.choose (r * d - d) d) ≤ Bset.card := by
  classical
  let cl : (Fin (r * d) → Fin r) → Fin r → Finset (Fin (r * d)) := fun w s => Finset.univ.filter (fun p => w p = s)
  let PP : Finset (Σ _ : Finset (Fin (r * d)), Finset (Fin (r * d))) :=
    ((Finset.univ : Finset (Fin (r * d))).powersetCard d).sigma (fun S => (Finset.univ \ S).powersetCard d)
  have hPP : PP.card = Nat.choose (r * d) d * Nat.choose (r * d - d) d := by
    rw [Finset.card_sigma]
    have hc : ∀ S ∈ (Finset.univ : Finset (Fin (r * d))).powersetCard d,
        ((Finset.univ \ S).powersetCard d).card = Nat.choose (r * d - d) d := by
      intro S hS
      rw [Finset.card_powersetCard, Finset.card_univ_sdiff, Fintype.card_fin, (Finset.mem_powersetCard.1 hS).2]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
  let Fib : (Σ _ : Finset (Fin (r * d)), Finset (Fin (r * d))) → Finset (Fin (r * d) → Fin r) :=
    fun pr => Bset.filter (fun w => cl w i = pr.1 ∧ cl w j = pr.2)
  have hbig : ∀ pr ∈ PP, Fb.card ≤ (Fib pr).card := by
    intro pr hpr
    obtain ⟨hS, hS'⟩ := Finset.mem_sigma.1 hpr
    obtain ⟨-, hSc⟩ := Finset.mem_powersetCard.1 hS
    obtain ⟨hS'sub, hS'c⟩ := Finset.mem_powersetCard.1 hS'
    have hdisj : Disjoint pr.1 pr.2 := Finset.disjoint_right.2 (fun x hx => (Finset.mem_sdiff.1 (hS'sub hx)).2)
    have hAA : Disjoint (cl u i) (cl u j) := Finset.disjoint_left.2 (fun x hx hx' =>
      hij ((Finset.mem_filter.1 hx).2.symm.trans (Finset.mem_filter.1 hx').2))
    obtain ⟨σ, hσ1, hσ2⟩ := perm2 (cl u i) (cl u j) pr.1 pr.2 ((hu i).trans hSc.symm) ((hu j).trans hS'c.symm)
      hAA hdisj
    have hcl : ∀ (w : Fin (r * d) → Fin r) (s : Fin r), cl (fun p => w (σ.symm p)) s = (cl w s).image σ := by
      intro w s
      ext p
      rw [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨-, h⟩
        exact ⟨σ.symm p, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, σ.apply_symm_apply p⟩
      · rintro ⟨x, hx, rfl⟩
        refine ⟨Finset.mem_univ _, ?_⟩
        show w (σ.symm (σ x)) = s
        rw [σ.symm_apply_apply]
        exact (Finset.mem_filter.1 hx).2
    refine Finset.card_le_card_of_injOn (fun w => fun p => w (σ.symm p)) ?_ ?_
    · intro w hw
      obtain ⟨hwB, hwi, hwj⟩ := hFb w hw
      refine Finset.mem_filter.2 ⟨(hB _).2 (fun s => ?_), ?_, ?_⟩
      · have h3 := hcl w s
        have h4 : (cl (fun p => w (σ.symm p)) s).card = d := by
          rw [h3, Finset.card_image_of_injective _ σ.injective]
          exact (hB w).1 hwB s
        exact h4
      · have h3 := hcl w i
        have h4 : cl w i = cl u i := hwi
        rw [h3, h4]
        exact hσ1
      · have h3 := hcl w j
        have h4 : cl w j = cl u j := hwj
        rw [h3, h4]
        exact hσ2
    · intro w _ w' _ h
      funext p
      have h3 := congrFun h (σ p)
      simpa using h3
  have hinj : (PP.sigma Fib).card ≤ Bset.card := by
    refine Finset.card_le_card_of_injOn (fun x => x.2) ?_ ?_
    · intro x hx
      exact (Finset.mem_filter.1 (Finset.mem_sigma.1 hx).2).1
    · rintro ⟨⟨S, S'⟩, w⟩ hx ⟨⟨R, R'⟩, w'⟩ hy h
      have hww : w = w' := h
      subst hww
      obtain ⟨a1, a2⟩ := (Finset.mem_filter.1 (Finset.mem_sigma.1 hx).2).2
      obtain ⟨b1, b2⟩ := (Finset.mem_filter.1 (Finset.mem_sigma.1 hy).2).2
      have c1 : S = R := a1.symm.trans b1
      have c2 : S' = R' := a2.symm.trans b2
      subst c1
      subst c2
      rfl
  rw [Finset.card_sigma] at hinj
  calc Fb.card * (Nat.choose (r * d) d * Nat.choose (r * d - d) d)
      = ∑ _pr ∈ PP, Fb.card := by rw [Finset.sum_const, smul_eq_mul, hPP, Nat.mul_comm]
    _ ≤ ∑ pr ∈ PP, (Fib pr).card := Finset.sum_le_sum hbig
    _ ≤ Bset.card := hinj

lemma greedy {ω κ : Type} [DecidableEq ω] (Bset : Finset ω) (P2 : Finset κ) (agree : κ → ω → ω → Prop) (T : ℕ)
    (hrefl : ∀ p u, agree p u u) (hsymm : ∀ p u w, agree p u w → agree p w u) (hne : P2.Nonempty)
    (hB : Bset.Nonempty)
    (hf : ∀ u ∈ Bset, ∀ p ∈ P2, ∀ Fb : Finset ω, (∀ w ∈ Fb, w ∈ Bset ∧ agree p u w) → Fb.card * T ≤ Bset.card) :
    ∀ m : ℕ, (m - 1) * P2.card < T →
      ∃ S : Finset ω, S ⊆ Bset ∧ S.card = m ∧ ∀ u ∈ S, ∀ w ∈ S, u ≠ w → ∀ p ∈ P2, ¬ agree p u w := by
  classical
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨∅, Finset.empty_subset _, rfl, fun u hu => absurd hu (Finset.notMem_empty u)⟩
  | succ m ih =>
    intro hm
    have hm' : m * P2.card < T := by
      rw [Nat.add_sub_cancel] at hm
      exact hm
    obtain ⟨S, hSB, hSc, hgood⟩ := ih (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.sub_le m 1)) hm')
    let bad : Finset ω := S.biUnion (fun u => P2.biUnion (fun p => Bset.filter (fun w => agree p u w)))
    have hbad : bad.card * T ≤ (m * P2.card) * Bset.card := by
      have h1 : bad.card ≤ ∑ u ∈ S, ∑ p ∈ P2, (Bset.filter (fun w => agree p u w)).card :=
        Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun u _ => Finset.card_biUnion_le))
      calc bad.card * T ≤ (∑ u ∈ S, ∑ p ∈ P2, (Bset.filter (fun w => agree p u w)).card) * T :=
            Nat.mul_le_mul_right _ h1
        _ = ∑ u ∈ S, ∑ p ∈ P2, (Bset.filter (fun w => agree p u w)).card * T := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl (fun u _ => Finset.sum_mul _ _ _)
        _ ≤ ∑ _u ∈ S, ∑ _p ∈ P2, Bset.card := Finset.sum_le_sum (fun u hu => Finset.sum_le_sum (fun p hp =>
            hf u (hSB hu) p hp _ (fun w hw => ⟨(Finset.mem_filter.1 hw).1, (Finset.mem_filter.1 hw).2⟩)))
        _ = (m * P2.card) * Bset.card := by
            simp only [Finset.sum_const, smul_eq_mul, hSc]
            ring
    have hlt : bad.card < Bset.card := by
      have hBpos : 0 < Bset.card := Finset.card_pos.2 hB
      by_contra hge
      have hge' : Bset.card ≤ bad.card := Nat.le_of_not_lt hge
      have h2 : Bset.card * T ≤ bad.card * T := Nat.mul_le_mul_right _ hge'
      have h3 : (m * P2.card) * Bset.card < T * Bset.card := Nat.mul_lt_mul_of_pos_right hm' hBpos
      have h4 : Bset.card * T = T * Bset.card := Nat.mul_comm _ _
      omega
    obtain ⟨w, hwB, hwbad⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hnot : ∀ u ∈ S, ∀ p ∈ P2, ¬ agree p u w := fun u hu p hp ha =>
      hwbad (Finset.mem_biUnion.2 ⟨u, hu, Finset.mem_biUnion.2 ⟨p, hp, Finset.mem_filter.2 ⟨hwB, ha⟩⟩⟩)
    have hwS : w ∉ S := by
      intro hw
      obtain ⟨p, hp⟩ := hne
      exact hnot w hw p hp (hrefl p w)
    refine ⟨insert w S, Finset.insert_subset hwB hSB, by rw [Finset.card_insert_of_notMem hwS, hSc], ?_⟩
    intro u hu v hv huv p hp
    rcases Finset.mem_insert.1 hu with hu' | hu' <;> rcases Finset.mem_insert.1 hv with hv' | hv'
    · exact absurd (hu'.trans hv'.symm) huv
    · rw [hu']
      exact fun ha => hnot v hv' p hp (hsymm p _ _ ha)
    · rw [hv']
      exact hnot u hu' p hp
    · exact hgood u hu' v hv' huv p hp

lemma three_det {α : Type} (r : ℕ) (hr3 : r = 3) (u w : α → Fin r) (p : Finset (Fin r)) (hp : p.card = 2)
    (h : ∀ s ∈ p, ∀ x, u x = s ↔ w x = s) : u = w := by
  subst hr3
  funext x
  by_cases hx : u x ∈ p
  · exact ((h _ hx x).1 rfl).symm
  · have hx' : w x ∉ p := fun hw => hx (by
      rw [(h _ hw x).2 rfl]
      exact hw)
    by_contra hne
    have hc : (insert (u x) (insert (w x) p)).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hx', hp]
      intro hmem
      rcases Finset.mem_insert.1 hmem with q | q
      · exact hne q
      · exact hx q
    have hle := Finset.card_le_univ (insert (u x) (insert (w x) p))
    rw [hc, Fintype.card_fin] at hle
    exact absurd hle (by decide)

lemma words_sep {α : Type} [Fintype α] (r d : ℕ) (u w : α → Fin r) (i j : Fin r) (hij : i ≠ j)
    (hu : ∀ s, ((Finset.univ : Finset α).filter (fun p => u p = s)).card = d)
    (hw : ∀ s, ((Finset.univ : Finset α).filter (fun p => w p = s)).card = d)
    (hne : ¬ ((∀ x, u x = i ↔ w x = i) ∧ (∀ x, u x = j ↔ w x = j))) :
    (∃ p, ¬ ((u p = i ∧ ¬ w p = i) ↔ (u p = j ∧ ¬ w p = j))) ∧
    (∃ p, ¬ ((w p = i ∧ ¬ u p = i) ↔ (w p = j ∧ ¬ u p = j))) ∧
    (∃ p, ¬ ((u p = i ∨ w p = j) ↔ (u p = j ∨ w p = i))) := by
  have key : ∀ (a b : α → Fin r) (s : Fin r),
      ((Finset.univ : Finset α).filter (fun p => a p = s)).card = d →
      ((Finset.univ : Finset α).filter (fun p => b p = s)).card = d →
      (∀ x, a x = s → b x = s) → ∀ x, a x = s ↔ b x = s := by
    intro a b s ha hb hsub x
    have hsubset : (Finset.univ : Finset α).filter (fun p => a p = s) ⊆ Finset.univ.filter (fun p => b p = s) :=
      fun y hy => Finset.mem_filter.2 ⟨Finset.mem_univ _, hsub y (Finset.mem_filter.1 hy).2⟩
    have heq := Finset.eq_of_subset_of_card_le hsubset (by rw [ha, hb])
    constructor
    · exact hsub x
    · intro hbx
      have hm : x ∈ (Finset.univ : Finset α).filter (fun p => b p = s) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hbx⟩
      rw [← heq] at hm
      exact (Finset.mem_filter.1 hm).2
  refine ⟨?_, ?_, ?_⟩
  · by_contra hno
    have h : ∀ p, ((u p = i ∧ ¬ w p = i) ↔ (u p = j ∧ ¬ w p = j)) := fun p => by_contra (fun hp => hno ⟨p, hp⟩)
    have hi : ∀ x, u x = i → w x = i := fun x hx => by_contra (fun hn => hij (hx.symm.trans ((h x).1 ⟨hx, hn⟩).1))
    have hj : ∀ x, u x = j → w x = j := fun x hx => by_contra (fun hn => hij (((h x).2 ⟨hx, hn⟩).1.symm.trans hx))
    exact hne ⟨key u w i (hu i) (hw i) hi, key u w j (hu j) (hw j) hj⟩
  · by_contra hno
    have h : ∀ p, ((w p = i ∧ ¬ u p = i) ↔ (w p = j ∧ ¬ u p = j)) := fun p => by_contra (fun hp => hno ⟨p, hp⟩)
    have hi : ∀ x, w x = i → u x = i := fun x hx => by_contra (fun hn => hij (hx.symm.trans ((h x).1 ⟨hx, hn⟩).1))
    have hj : ∀ x, w x = j → u x = j := fun x hx => by_contra (fun hn => hij (((h x).2 ⟨hx, hn⟩).1.symm.trans hx))
    exact hne ⟨fun x => (key w u i (hw i) (hu i) hi x).symm, fun x => (key w u j (hw j) (hu j) hj x).symm⟩
  · by_contra hno
    have h : ∀ p, ((u p = i ∨ w p = j) ↔ (u p = j ∨ w p = i)) := fun p => by_contra (fun hp => hno ⟨p, hp⟩)
    have hi : ∀ x, u x = i → w x = i := fun x hx => by
      rcases (h x).1 (Or.inl hx) with q | q
      · exact absurd (hx.symm.trans q) hij
      · exact q
    have hj : ∀ x, u x = j → w x = j := fun x hx => by
      rcases (h x).2 (Or.inl hx) with q | q
      · exact absurd (q.symm.trans hx) hij
      · exact q
    exact hne ⟨key u w i (hu i) (hw i) hi, key u w j (hu j) (hw j) hj⟩

lemma r57943 :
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
    ∀ m d : Nat, colorable m →
      let patterns := Nat.choose (r*d) d * Nat.choose ((r-1)*d) d
      ((m-1) * Nat.choose r 2 < patterns ∨ (r = 3 ∧ m ≤ patterns)) →
      ∃ C : Finset (Finset (Fin N)), C.card ≤ r*d + 2*r ∧ keeps N F (liftRows ∪ C) := by
  intro n N E F π hEne hFne connected hE hF key hkey keeps A hkA liftRows fiber r hr hfib hfull colorable m d hcolm
    patterns hcond
  obtain ⟨color, hcol⟩ := hcolm
  let Bset : Finset (Fin (r * d) → Fin r) := Finset.univ.filter (fun w =>
    ∀ s, ((Finset.univ : Finset (Fin (r * d))).filter (fun p => w p = s)).card = d)
  have hBmem : ∀ w, w ∈ Bset ↔ ∀ s, ((Finset.univ : Finset (Fin (r * d))).filter (fun p => w p = s)).card = d :=
    fun w => ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩
  obtain ⟨w0, hw0⟩ := PEqualNP.Outside.L_meta_127720.balanced_exists r d
  let P2 : Finset (Finset (Fin r)) := (Finset.univ : Finset (Fin r)).powersetCard 2
  have hP2c : P2.card = Nat.choose r 2 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hP2ne : P2.Nonempty := Finset.card_pos.1 (by
    rw [hP2c]
    exact Nat.choose_pos hr)
  let agree : Finset (Fin r) → (Fin (r * d) → Fin r) → (Fin (r * d) → Fin r) → Prop :=
    fun p u w => ∀ s ∈ p, ∀ x, u x = s ↔ w x = s
  have hT : patterns = Nat.choose (r * d) d * Nat.choose (r * d - d) d := by
    show Nat.choose (r * d) d * Nat.choose ((r - 1) * d) d = _
    rw [Nat.sub_one_mul]
  have hf : ∀ u ∈ Bset, ∀ p ∈ P2, ∀ Fb : Finset (Fin (r * d) → Fin r),
      (∀ w ∈ Fb, w ∈ Bset ∧ agree p u w) → Fb.card * patterns ≤ Bset.card := by
    intro u hu p hp Fb hFb
    obtain ⟨-, hpc⟩ := Finset.mem_powersetCard.1 hp
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 hpc
    rw [hT]
    refine PEqualNP.Outside.L_meta_127720.fibre_count r d i j hij u ((hBmem u).1 hu) Bset Fb hBmem (fun w hw => ?_)
    obtain ⟨hwB, hag⟩ := hFb w hw
    refine ⟨hwB, ?_, ?_⟩
    · ext x
      rw [Finset.mem_filter, Finset.mem_filter]
      exact and_congr Iff.rfl (hag i (Finset.mem_insert_self _ _) x).symm
    · ext x
      rw [Finset.mem_filter, Finset.mem_filter]
      exact and_congr Iff.rfl (hag j (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) x).symm
  have fam : ∃ S : Finset (Fin (r * d) → Fin r), S ⊆ Bset ∧ S.card = m ∧
      ∀ u ∈ S, ∀ w ∈ S, u ≠ w → ∀ p ∈ P2, ¬ agree p u w := by
    rcases hcond with h1 | ⟨h3, hm⟩
    · exact PEqualNP.Outside.L_meta_127720.greedy Bset P2 agree patterns (fun p u s _ x => Iff.rfl)
        (fun p u w h s hs x => (h s hs x).symm) hP2ne ⟨w0, (hBmem w0).2 hw0⟩ hf m (by
          rw [hP2c]
          exact h1)
    · have hN : patterns ≤ Bset.card := by
        obtain ⟨p, hp⟩ := hP2ne
        have h4 := hf w0 ((hBmem w0).2 hw0) p hp {w0} (fun w hw => by
          rw [Finset.mem_singleton.1 hw]
          exact ⟨(hBmem w0).2 hw0, fun s _ x => Iff.rfl⟩)
        rwa [Finset.card_singleton, Nat.one_mul] at h4
      obtain ⟨S, hSB, hSc⟩ := Finset.exists_subset_card_eq (hm.trans hN)
      exact ⟨S, hSB, hSc, fun u _ w _ huw p hp hag =>
        huw (PEqualNP.Outside.L_meta_127720.three_det r h3 u w p (Finset.mem_powersetCard.1 hp).2 hag)⟩
  obtain ⟨S, hSB, hSm, hgood⟩ := fam
  have eS : {w // w ∈ S} ≃ Fin m := S.equivFinOfCardEq hSm
  let word : Fin m → Fin (r * d) → Fin r := fun c => (eS.symm c : Fin (r * d) → Fin r)
  have hwordB : ∀ c s, ((Finset.univ : Finset (Fin (r * d))).filter (fun p => word c p = s)).card = d :=
    fun c => (hBmem _).1 (hSB (eS.symm c).2)
  have hwordne : ∀ c c', c ≠ c' → ∀ p ∈ P2, ¬ agree p (word c) (word c') := fun c c' hcc p hp =>
    hgood _ (eS.symm c).2 _ (eS.symm c').2 (fun h => hcc (eS.symm.injective (Subtype.ext h))) p hp
  have eq : ∀ x, {v // v ∈ fiber x} ≃ Fin r := fun x => (fiber x).equivFinOfCardEq (hfib x)
  let t : Fin n → Fin r → Fin N := fun x i => ((eq x).symm i : Fin N)
  have ht : ∀ x i, π (t x i) = x := fun x i =>
    PEqualNP.Outside.L_meta_127720.filt3 (fun v => π v = x) _ _ _ ((eq x).symm i).2
  have hinj : ∀ x, Function.Injective (t x) := fun x i j h => (eq x).symm.injective (Subtype.ext h)
  have fib : ∀ x u, π u = x → ∃ a, u = t x a := by
    intro x u hu
    have hm : u ∈ fiber x := PEqualNP.Outside.L_meta_127720.filtI (fun v => π v = x) _ _ u (Finset.mem_univ _) hu
    refine ⟨eq x ⟨u, hm⟩, ?_⟩
    show u = (((eq x).symm (eq x ⟨u, hm⟩) : {v // v ∈ fiber x}) : Fin N)
    rw [Equiv.symm_apply_apply]
  let singletonRow : Fin r → Finset (Fin N) := fun i => (Finset.univ : Finset (Fin n)).image (fun x => t x i)
  let singles : Finset (Finset (Fin N)) := (Finset.univ : Finset (Fin r)).image singletonRow
  let anchors : Finset (Finset (Fin N)) := singles ∪ singles.image (fun z => Finset.univ \ z)
  let z : Fin (r * d) → Finset (Fin N) := fun p =>
    (Finset.univ : Finset (Fin n)).image (fun x => t x (word (color x) p))
  let B : Finset (Finset (Fin N)) := (Finset.univ : Finset (Fin (r * d))).image z
  have tk : ∀ x a x' a', t x' a' = t x a → x' = x ∧ a' = a := by
    intro x a x' a' h
    have hxx : x' = x := by
      rw [← ht x' a', ← ht x a, h]
    subst hxx
    exact ⟨rfl, hinj x' h⟩
  have mS : ∀ (k : Fin r) (x : Fin n) (a : Fin r), t x a ∈ singletonRow k ↔ a = k := by
    intro k x a
    constructor
    · intro h
      obtain ⟨x', -, hx'⟩ := Finset.mem_image.1 h
      exact ((tk x a x' k hx').2).symm
    · rintro rfl
      exact Finset.mem_image.2 ⟨x, Finset.mem_univ _, rfl⟩
  have mC : ∀ (k : Fin r) (x : Fin n) (a : Fin r), t x a ∈ Finset.univ \ singletonRow k ↔ a ≠ k := by
    intro k x a
    rw [Finset.mem_sdiff, mS k x a]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  have mZ : ∀ (x : Fin n) (a : Fin r) (p : Fin (r * d)), t x a ∈ z p ↔ word (color x) p = a := by
    intro x a p
    constructor
    · intro h
      obtain ⟨x', -, hx'⟩ := Finset.mem_image.1 h
      obtain ⟨hxx, ha⟩ := tk x a x' _ hx'
      rw [← ha, hxx]
    · intro h
      exact Finset.mem_image.2 ⟨x, Finset.mem_univ _, by rw [h]⟩
  have aS : ∀ k : Fin r, singletonRow k ∈ anchors := fun k =>
    Finset.mem_union_left _ (Finset.mem_image.2 ⟨k, Finset.mem_univ _, rfl⟩)
  have aC : ∀ k : Fin r, Finset.univ \ singletonRow k ∈ anchors := fun k =>
    Finset.mem_union_right _ (Finset.mem_image.2 ⟨singletonRow k, Finset.mem_image.2 ⟨k, Finset.mem_univ _, rfl⟩, rfl⟩)
  have aAll : ∀ y ∈ anchors, (∃ k : Fin r, y = singletonRow k) ∨ (∃ k : Fin r, y = Finset.univ \ singletonRow k) := by
    intro y hy
    rcases Finset.mem_union.1 hy with h | h
    · obtain ⟨k, -, hk⟩ := Finset.mem_image.1 h
      exact Or.inl ⟨k, hk.symm⟩
    · obtain ⟨w, hw, hk⟩ := Finset.mem_image.1 h
      obtain ⟨k, -, hk'⟩ := Finset.mem_image.1 hw
      exact Or.inr ⟨k, by rw [← hk, ← hk']⟩
  have mu := fun e : Fin n × Fin n =>
    PEqualNP.Outside.L_meta_127720.multi B anchors r (fun a y => t e.1 a ∈ y) (fun b y => t e.2 b ∈ y)
      (fun k => ⟨singletonRow k, aS k, fun a => mS k e.1 a, fun b => mS k e.2 b⟩)
      (fun k => ⟨Finset.univ \ singletonRow k, aC k, fun a => mC k e.1 a, fun b => mC k e.2 b⟩)
      (fun y hy => by
        rcases aAll y hy with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact Or.inl ⟨k, fun a => mS k e.1 a, fun b => mS k e.2 b⟩
        · exact Or.inr ⟨k, fun a => mC k e.1 a, fun b => mC k e.2 b⟩)
  refine ⟨anchors ∪ B, ?_, ?_⟩
  · have c1 : singles.card ≤ r := Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin])
    have c2 : (singles.image (fun y => Finset.univ \ y)).card ≤ r := Finset.card_image_le.trans c1
    have c3 : anchors.card ≤ r + r := (Finset.card_union_le _ _).trans (Nat.add_le_add c1 c2)
    have c4 : B.card ≤ r * d := Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin])
    have c5 := Finset.card_union_le anchors B
    omega
  · refine (PEqualNP.Outside.L_meta_127720.pull n N E F π hEne hFne hE hF hkey A hkA (anchors ∪ B)).2 ?_
    refine (PEqualNP.Outside.L_meta_127720.full n N E F π hE.1 hF.1 hkey hfull (anchors ∪ B)).2 ⟨?_, ?_⟩
    · intro u v hπ hne
      obtain ⟨a, ha⟩ := fib (π v) u hπ
      obtain ⟨b, hb⟩ := fib (π v) v rfl
      refine ⟨singletonRow a, Finset.mem_union_left _ (aS a), ?_⟩
      generalize π v = x at ha hb
      subst ha
      subst hb
      rw [mS, mS]
      intro h
      exact hne (by rw [h.1 rfl])
    · intro e he u u' v v' hu hu' hv hv' hne
      obtain ⟨a, rfl⟩ := fib _ u hu
      obtain ⟨a', rfl⟩ := fib _ u' hu'
      obtain ⟨b, rfl⟩ := fib _ v hv
      obtain ⟨b', rfl⟩ := fib _ v' hv'
      refine (mu e).2 (fun i j hij => ?_) a a' b b' ?_
      · have hna : ¬ ((∀ x, word (color e.1) x = i ↔ word (color e.2) x = i) ∧
            (∀ x, word (color e.1) x = j ↔ word (color e.2) x = j)) := fun h =>
          hwordne _ _ (hcol e he) {i, j}
            (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt hij)⟩)
            (fun s hs x => by
              rcases Finset.mem_insert.1 hs with q | q
              · rw [q]
                exact h.1 x
              · rw [Finset.mem_singleton.1 q]
                exact h.2 x)
        obtain ⟨⟨p1, h1⟩, ⟨p2, h2⟩, ⟨p3, h3⟩⟩ := PEqualNP.Outside.L_meta_127720.words_sep r d (word (color e.1))
          (word (color e.2)) i j (ne_of_lt hij) (hwordB _) (hwordB _) hna
        have zB : ∀ p, z p ∈ B := fun p => Finset.mem_image.2 ⟨p, Finset.mem_univ _, rfl⟩
        refine ⟨⟨z p1, zB p1, fun hh => h1 ?_⟩, ⟨z p2, zB p2, fun hh => h2 ?_⟩, ⟨z p3, zB p3, fun hh => h3 ?_⟩⟩
        · exact (and_congr (mZ e.1 i p1) (not_congr (mZ e.2 i p1))).symm.trans
            (hh.trans (and_congr (mZ e.1 j p1) (not_congr (mZ e.2 j p1))))
        · exact (and_congr (mZ e.2 i p2) (not_congr (mZ e.1 i p2))).symm.trans
            (hh.trans (and_congr (mZ e.2 j p2) (not_congr (mZ e.1 j p2))))
        · exact (or_congr (mZ e.1 i p3) (mZ e.2 j p3)).symm.trans
            (hh.trans (or_congr (mZ e.1 j p3) (mZ e.2 i p3)))
      · exact hne.imp (fun h q => h (by rw [q])) (fun h q => h (by rw [q]))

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

lemma avg {α β : Type} [DecidableEq α] (fib : Finset α) (C : Finset β) (mem : α → β → Prop) (r W : ℕ)
    (hr : fib.card = r) (h2 : 2 ≤ r) (hW : ∀ u ≤ r, Nat.choose (r - u) 2 + 2 * u * (r - u) ≤ W) :
    ∃ a ∈ fib, ∃ b ∈ fib, a ≠ b ∧ ∀ s : β → ℕ,
      (∀ z ∈ C, (¬ mem a z → ¬ mem b z → s z = 1) ∧ (mem a z → mem b z → s z = 0) ∧
        (mem a z → ¬ mem b z → s z = 2) ∧ (¬ mem a z → mem b z → s z = 2)) →
      C.sum s ≤ C.card * W / Nat.choose r 2 := by
  classical
  let sc : α → α → β → ℕ := fun a b z =>
    if mem a z then (if mem b z then 0 else 2) else (if mem b z then 2 else 1)
  have step1 : ∀ z, fib.offDiag.sum (fun p => sc p.1 p.2 z) ≤ 2 * W := by
    intro z
    let Z1 := fib.filter (fun a => mem a z)
    let Z0 := fib.filter (fun a => ¬ mem a z)
    have hsplit : Z1.card + Z0.card = r := by
      rw [← hr]
      exact Finset.card_filter_add_card_filter_not (fun a => mem a z)
    have pw : ∀ p ∈ fib.offDiag, sc p.1 p.2 z ≤ (if p ∈ Z0.offDiag then 1 else 0) +
        (if p ∈ Z0 ×ˢ Z1 then 2 else 0) + (if p ∈ Z1 ×ˢ Z0 then 2 else 0) := by
      rintro ⟨a, b⟩ hp
      obtain ⟨ha, hb, hab⟩ := Finset.mem_offDiag.1 hp
      by_cases h1 : mem a z <;> by_cases h2 : mem b z <;>
        simp [sc, Z0, Z1, Finset.mem_offDiag, Finset.mem_product, Finset.mem_filter, h1, h2, ha, hb, hab]
    have hsum := Finset.sum_le_sum pw
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
    have b1 := ind_sum fib.offDiag Z0.offDiag 1
    have b2 := ind_sum fib.offDiag (Z0 ×ˢ Z1) 2
    have b3 := ind_sum fib.offDiag (Z1 ×ˢ Z0) 2
    rw [Finset.offDiag_card] at b1
    rw [Finset.card_product] at b2 b3
    have hu : Z1.card ≤ r := by omega
    have hw := hW Z1.card hu
    have hm : r - Z1.card = Z0.card := by omega
    rw [hm] at hw
    have tc := two_choose Z0.card
    have e1 : 2 * (2 * Z1.card * Z0.card) = 2 * (Z0.card * Z1.card) + 2 * (Z1.card * Z0.card) := by ring
    generalize Z0.card * Z0.card - Z0.card = t at b1 tc
    generalize 2 * Z1.card * Z0.card = w at hw e1
    omega
  have hD : 0 < Nat.choose r 2 := Nat.choose_pos h2
  have hP : 2 * Nat.choose r 2 = fib.offDiag.card := by
    rw [Finset.offDiag_card, hr]
    exact two_choose r
  have total : fib.offDiag.sum (fun p => C.sum (fun z => sc p.1 p.2 z)) ≤ C.card * (2 * W) := by
    rw [Finset.sum_comm]
    have := Finset.sum_le_card_nsmul C (fun z => fib.offDiag.sum (fun p => sc p.1 p.2 z)) (2 * W) (fun z _ => step1 z)
    rwa [smul_eq_mul] at this
  have ex : ∃ p ∈ fib.offDiag, C.sum (fun z => sc p.1 p.2 z) * Nat.choose r 2 ≤ C.card * W := by
    by_contra hno
    push Not at hno
    have h3 : fib.offDiag.sum (fun _ => C.card * W + 1) ≤
        fib.offDiag.sum (fun p => C.sum (fun z => sc p.1 p.2 z) * Nat.choose r 2) :=
      Finset.sum_le_sum (fun p hp => hno p hp)
    rw [Finset.sum_const, smul_eq_mul, ← Finset.sum_mul, ← hP] at h3
    have h4 := Nat.mul_le_mul_right (Nat.choose r 2) total
    have h5 : C.card * (2 * W) * Nat.choose r 2 = 2 * Nat.choose r 2 * (C.card * W) := by ring
    have h6 : 2 * Nat.choose r 2 * (C.card * W + 1) = 2 * Nat.choose r 2 * (C.card * W) + 2 * Nat.choose r 2 := by ring
    rw [h5] at h4
    rw [h6] at h3
    omega
  obtain ⟨⟨a, b⟩, hp, hle⟩ := ex
  obtain ⟨ha, hb, hab⟩ := Finset.mem_offDiag.1 hp
  refine ⟨a, ha, b, hb, hab, fun s hs => ?_⟩
  have heq : C.sum s = C.sum (fun z => sc a b z) := by
    refine Finset.sum_congr rfl (fun z hz => ?_)
    obtain ⟨s1, s2, s3, s4⟩ := hs z hz
    by_cases h1 : mem a z <;> by_cases h2 : mem b z
    · rw [s2 h1 h2]
      simp [sc, h1, h2]
    · rw [s3 h1 h2]
      simp [sc, h1, h2]
    · rw [s4 h1 h2]
      simp [sc, h1, h2]
    · rw [s1 h1 h2]
      simp [sc, h1, h2]
  rw [heq]
  exact (Nat.le_div_iff_mul_le hD).2 hle

lemma filt {α : Type} (p : α → Prop) (d : DecidablePred p) (s : Finset α) (a : α)
    (h : a ∈ @Finset.filter α p d s) : p a := (Finset.mem_filter.1 h).2

lemma pow_step (j : ℕ) : ∀ n : ℕ, j ^ (n + 1) + (n + 1) * j ^ n ≤ (j + 1) ^ (n + 1) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (j + 1) ^ (n + 1 + 1) = (j + 1) * (j + 1) ^ (n + 1) := by ring
    have h2 := Nat.mul_le_mul_left (j + 1) ih
    have h3 : (j + 1) * (j ^ (n + 1) + (n + 1) * j ^ n) =
        j ^ (n + 1 + 1) + (n + 1 + 1) * j ^ (n + 1) + (n + 1) * j ^ n := by ring
    rw [h1]
    rw [h3] at h2
    exact (Nat.le_add_right _ _).trans h2

lemma bern (K : ℕ) (hK : 1 ≤ K) : 2 * (K - 1) ^ K ≤ K ^ K := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hK
  have e : 1 + j - 1 = j := by omega
  have e2 : 1 + j = j + 1 := by omega
  rw [e, e2]
  have h := pow_step j j
  have h2 : j ^ (j + 1) ≤ (j + 1) * j ^ j := by
    have h3 : j ^ (j + 1) = j * j ^ j := by ring
    rw [h3]
    exact Nat.mul_le_mul_right _ (Nat.le_succ j)
  omega

lemma fact_bound : ∀ d : ℕ, 1 ≤ d →
    64 ^ d * (Nat.factorial d * Nat.factorial d * Nat.factorial (2 * d)) ≤ 6 * d * Nat.factorial (4 * d) := by
  intro d hd
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ d hd ih =>
    have e2 : 2 * (d + 1) = 2 * d + 1 + 1 := by ring
    have e4 : 4 * (d + 1) = 4 * d + 3 + 1 := by ring
    rw [e2, e4, Nat.factorial_succ d, Nat.factorial_succ (2 * d + 1), Nat.factorial_succ (2 * d),
      Nat.factorial_succ (4 * d + 3), Nat.factorial_succ (4 * d + 2), Nat.factorial_succ (4 * d + 1),
      Nat.factorial_succ (4 * d)]
    have poly : (d + 1) * (4 * d + 4) * (4 * d + 3) * (4 * d + 2) * (4 * d + 1) =
        64 * (d + 1) ^ 2 * (2 * d + 2) * (2 * d + 1) * d + 24 * (d + 1) ^ 2 * (2 * d + 1) := by ring
    have h1 := Nat.mul_le_mul_left (64 * (d + 1) ^ 2 * (2 * d + 2) * (2 * d + 1)) ih
    calc 64 ^ (d + 1) * ((d + 1) * Nat.factorial d * ((d + 1) * Nat.factorial d) *
          ((2 * d + 1 + 1) * ((2 * d + 1) * Nat.factorial (2 * d))))
        = 64 * (d + 1) ^ 2 * (2 * d + 2) * (2 * d + 1) *
            (64 ^ d * (Nat.factorial d * Nat.factorial d * Nat.factorial (2 * d))) := by ring
      _ ≤ 64 * (d + 1) ^ 2 * (2 * d + 2) * (2 * d + 1) * (6 * d * Nat.factorial (4 * d)) := h1
      _ = 6 * (64 * (d + 1) ^ 2 * (2 * d + 2) * (2 * d + 1) * d) * Nat.factorial (4 * d) := by ring
      _ ≤ 6 * ((d + 1) * (4 * d + 4) * (4 * d + 3) * (4 * d + 2) * (4 * d + 1)) * Nat.factorial (4 * d) := by
          rw [poly]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 (Nat.le_add_right _ _))
      _ = 6 * (d + 1) * ((4 * d + 3 + 1) * ((4 * d + 2 + 1) * ((4 * d + 1 + 1) * ((4 * d + 1) *
            Nat.factorial (4 * d))))) := by ring

lemma central4 (d m : ℕ) (hd : 0 < d) (h : 36 * d * m ≤ 2 ^ (6 * d)) :
    (m - 1) * Nat.choose 4 2 < Nat.choose (4 * d) d * Nat.choose ((4 - 1) * d) d := by
  have c42 : Nat.choose 4 2 = 6 := by decide
  have e3 : (4 - 1) * d = 3 * d := by omega
  rw [c42, e3]
  have f1 := Nat.choose_mul_factorial_mul_factorial (show d ≤ 4 * d by omega)
  have f2 := Nat.choose_mul_factorial_mul_factorial (show d ≤ 3 * d by omega)
  have e5 : 4 * d - d = 3 * d := by omega
  have e6 : 3 * d - d = 2 * d := by omega
  rw [e5] at f1
  rw [e6] at f2
  have fb := fact_bound d hd
  have hY : 0 < Nat.factorial d * Nat.factorial d * Nat.factorial (2 * d) :=
    Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)
  have hZ : Nat.factorial (4 * d) = Nat.choose (4 * d) d * Nat.choose (3 * d) d *
      (Nat.factorial d * Nat.factorial d * Nat.factorial (2 * d)) := by
    rw [← f1, ← f2]
    ring
  rw [hZ] at fb
  have h64 : (2 : ℕ) ^ (6 * d) = 64 ^ d := by
    rw [pow_mul]
    norm_num
  rw [h64] at h
  have h2 : 64 ^ d * (Nat.factorial d * Nat.factorial d * Nat.factorial (2 * d)) ≤
      6 * d * (Nat.choose (4 * d) d * Nat.choose (3 * d) d) *
        (Nat.factorial d * Nat.factorial d * Nat.factorial (2 * d)) := by
    calc _ ≤ _ := fb
      _ = _ := by ring
  have h3 : 64 ^ d ≤ 6 * d * (Nat.choose (4 * d) d * Nat.choose (3 * d) d) := Nat.le_of_mul_le_mul_right h2 hY
  have h4 : 6 * d * (6 * m) ≤ 6 * d * (Nat.choose (4 * d) d * Nat.choose (3 * d) d) := by
    calc 6 * d * (6 * m) = 36 * d * m := by ring
      _ ≤ 64 ^ d := h
      _ ≤ _ := h3
  have h5 : 6 * m ≤ Nat.choose (4 * d) d * Nat.choose (3 * d) d :=
    Nat.le_of_mul_le_mul_left h4 (by omega)
  have h6 : 0 < Nat.choose (4 * d) d * Nat.choose (3 * d) d :=
    Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
  omega

def cost (c : Bool × Bool) : ℕ := if c.1 && c.2 then 0 else if !c.1 && !c.2 then 1 else 2

def cube (c : Bool × Bool) : Finset (Bool × Bool) :=
  if c.1 && c.2 then Finset.univ else if !c.1 && !c.2 then {(false, false), (false, true)}
  else if c.2 then {(true, false)} else {(true, true)}

lemma cube_card : ∀ c : Bool × Bool, (cube c).card = 2 ^ (2 - cost c) := by decide

lemma cube_disj : ∀ c c' : Bool × Bool, c ≠ (true, true) → c' ≠ (true, true) → c ≠ c' →
    Disjoint (cube c) (cube c') := by decide

lemma cost_le : ∀ c : Bool × Bool, cost c ≤ 2 := by decide

lemma ptn_sep (a1 b1 a2 b2 : Prop) [Decidable a1] [Decidable b1] [Decidable a2] [Decidable b2]
    (h : ¬ ((a1 ∨ b2) ↔ (b1 ∨ a2))) :
    (decide a1, decide b1) ≠ (true, true) ∧ (decide a2, decide b2) ≠ (true, true) ∧
      (decide a1, decide b1) ≠ (decide a2, decide b2) := by
  by_cases g1 : a1 <;> by_cases g2 : b1 <;> by_cases g3 : a2 <;> by_cases g4 : b2 <;> simp_all

lemma cost_spec (pa pb : Prop) [Decidable pa] [Decidable pb] :
    (¬ pa → ¬ pb → cost (decide pa, decide pb) = 1) ∧ (pa → pb → cost (decide pa, decide pb) = 0) ∧
    (pa → ¬ pb → cost (decide pa, decide pb) = 2) ∧ (¬ pa → pb → cost (decide pa, decide pb) = 2) := by
  by_cases g1 : pa <;> by_cases g2 : pb <;> simp [cost, g1, g2]

def cubes {γ : Type} [Fintype γ] [DecidableEq γ] (e : ℕ) (P : γ → Bool × Bool) :
    Finset (γ ⊕ Fin e → Bool × Bool) :=
  Fintype.piFinset (fun j => Sum.elim (fun z => cube (P z)) (fun _ => Finset.univ) j)

lemma cubes_disj {γ : Type} [Fintype γ] [DecidableEq γ] (e : ℕ) (P P' : γ → Bool × Bool) (z : γ)
    (hd : Disjoint (cube (P z)) (cube (P' z))) : Disjoint (cubes e P) (cubes e P') :=
  Finset.disjoint_left.2 (fun _ hv hv' => Finset.disjoint_left.1 hd
    ((Fintype.mem_piFinset.1 hv) (Sum.inl z)) ((Fintype.mem_piFinset.1 hv') (Sum.inl z)))

lemma cubes_big {γ : Type} [Fintype γ] [DecidableEq γ] (q k : ℕ) (hγ : Fintype.card γ ≤ q)
    (P : γ → Bool × Bool) (hs : ∑ z, cost (P z) ≤ k) :
    2 ^ (2 * q - k) ≤ (cubes (q - Fintype.card γ) P).card := by
  have h1 : ∏ z : γ, (cube (P z)).card = 2 ^ (∑ z : γ, (2 - cost (P z))) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl (fun z _ => cube_card (P z))
  have h2 : ∏ _i : Fin (q - Fintype.card γ), (Finset.univ : Finset (Bool × Bool)).card =
      2 ^ (2 * (q - Fintype.card γ)) := by
    have hBB : Fintype.card (Bool × Bool) = 2 ^ 2 := by decide
    rw [Finset.prod_const, Finset.card_univ, Finset.card_univ, Fintype.card_fin, pow_mul, hBB]
  have h3 : ∑ z : γ, (2 - cost (P z)) + ∑ z : γ, cost (P z) = 2 * Fintype.card γ := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun z _ => Nat.sub_add_cancel (cost_le (P z))),
      Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_comm]
  have h4 : (cubes (q - Fintype.card γ) P).card =
      (∏ z : γ, (cube (P z)).card) * ∏ _i : Fin (q - Fintype.card γ), (Finset.univ : Finset (Bool × Bool)).card := by
    show (Fintype.piFinset _).card = _
    rw [Fintype.card_piFinset, Fintype.prod_sum_type]
    rfl
  rw [h4, h1, h2, ← pow_add]
  exact Nat.pow_le_pow_right (Nat.succ_pos 1) (by omega)

lemma cover_exists {γ : Type} [Fintype γ] [DecidableEq γ] (q k : ℕ) (hγ : Fintype.card γ ≤ q) :
    ∃ f : Fin ((2 * q + 1) * 2 ^ k) → (γ ⊕ Fin (q - Fintype.card γ) → Bool × Bool),
      ∀ P : γ → Bool × Bool, ∑ z, cost (P z) ≤ k → ∃ i, f i ∈ cubes (q - Fintype.card γ) P := by
  classical
  have hBB : Fintype.card (Bool × Bool) = 4 := by decide
  have hA : Fintype.card (γ ⊕ Fin (q - Fintype.card γ) → Bool × Bool) = 4 ^ q := by
    rw [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, hBB]
    congr 1
    omega
  have hApos : 0 < (4 : ℕ) ^ q := Nat.pow_pos (Nat.succ_pos 3)
  let Good : Finset (γ → Bool × Bool) := Finset.univ.filter (fun P => ∑ z, cost (P z) ≤ k)
  have hGood : Good.card ≤ 4 ^ q := by
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_univ, Fintype.card_fun, hBB]
    exact Nat.pow_le_pow_right (Nat.succ_pos 3) hγ
  let Bad : (γ → Bool × Bool) → Finset (Fin ((2 * q + 1) * 2 ^ k) → (γ ⊕ Fin (q - Fintype.card γ) → Bool × Bool)) :=
    fun P => Fintype.piFinset (fun _ => Finset.univ \ cubes (q - Fintype.card γ) P)
  have hBadc : ∀ P, (Bad P).card = (4 ^ q - (cubes (q - Fintype.card γ) P).card) ^ ((2 * q + 1) * 2 ^ k) := by
    intro P
    show (Fintype.piFinset _).card = _
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.card_univ_sdiff, hA]
  have hK : 1 ≤ 2 ^ k := Nat.pow_pos (Nat.succ_pos 1)
  have hbern : 2 * 4 ^ q * (2 ^ k - 1) ^ ((2 * q + 1) * 2 ^ k) ≤ (2 ^ k) ^ ((2 * q + 1) * 2 ^ k) := by
    have h1 := Nat.pow_le_pow_left (bern (2 ^ k) hK) (2 * q + 1)
    have e1 : (2 * (2 ^ k - 1) ^ 2 ^ k) ^ (2 * q + 1) = 2 * 4 ^ q * (2 ^ k - 1) ^ ((2 * q + 1) * 2 ^ k) := by
      have e0 : (2 : ℕ) ^ (2 * q + 1) = 2 * 4 ^ q := by
        have e4 : (4 : ℕ) = 2 ^ 2 := by norm_num
        rw [e4, ← pow_mul, pow_succ, Nat.mul_comm]
      rw [mul_pow, ← pow_mul, Nat.mul_comm (2 ^ k) (2 * q + 1), e0]
    have e2 : ((2 ^ k) ^ 2 ^ k) ^ (2 * q + 1) = (2 ^ k) ^ ((2 * q + 1) * 2 ^ k) := by
      rw [← pow_mul, Nat.mul_comm]
    rw [e1, e2] at h1
    exact h1
  have hterm : ∀ P ∈ Good, 2 * 4 ^ q * (Bad P).card ≤ (4 ^ q) ^ ((2 * q + 1) * 2 ^ k) := by
    intro P hP
    have hs : ∑ z, cost (P z) ≤ k := (Finset.mem_filter.1 hP).2
    have hb := cubes_big q k hγ P hs
    rw [hBadc]
    generalize (cubes (q - Fintype.card γ) P).card = b at hb ⊢
    have hbK : 4 ^ q ≤ b * 2 ^ k := by
      have h1 : (4 : ℕ) ^ q = 2 ^ (2 * q) := by
        rw [pow_mul]
        norm_num
      have h2 : (2 : ℕ) ^ (2 * q) ≤ 2 ^ (2 * q - k + k) := Nat.pow_le_pow_right (Nat.succ_pos 1) (by omega)
      rw [pow_add] at h2
      rw [h1]
      exact h2.trans (Nat.mul_le_mul_right _ hb)
    have h1 : (4 ^ q - b) * 2 ^ k ≤ 4 ^ q * (2 ^ k - 1) := by
      rw [Nat.sub_mul, Nat.mul_sub, Nat.mul_one]
      exact Nat.sub_le_sub_left hbK _
    have h2 := Nat.pow_le_pow_left h1 ((2 * q + 1) * 2 ^ k)
    rw [mul_pow, mul_pow] at h2
    have hKpos : 0 < (2 ^ k) ^ ((2 * q + 1) * 2 ^ k) := Nat.pow_pos (Nat.pow_pos (Nat.succ_pos 1))
    refine Nat.le_of_mul_le_mul_right ?_ hKpos
    calc 2 * 4 ^ q * (4 ^ q - b) ^ ((2 * q + 1) * 2 ^ k) * (2 ^ k) ^ ((2 * q + 1) * 2 ^ k)
        = 2 * 4 ^ q * ((4 ^ q - b) ^ ((2 * q + 1) * 2 ^ k) * (2 ^ k) ^ ((2 * q + 1) * 2 ^ k)) := by ring
      _ ≤ 2 * 4 ^ q * ((4 ^ q) ^ ((2 * q + 1) * 2 ^ k) * (2 ^ k - 1) ^ ((2 * q + 1) * 2 ^ k)) :=
          Nat.mul_le_mul_left _ h2
      _ = (4 ^ q) ^ ((2 * q + 1) * 2 ^ k) * (2 * 4 ^ q * (2 ^ k - 1) ^ ((2 * q + 1) * 2 ^ k)) := by ring
      _ ≤ (4 ^ q) ^ ((2 * q + 1) * 2 ^ k) * (2 ^ k) ^ ((2 * q + 1) * 2 ^ k) := Nat.mul_le_mul_left _ hbern
  have hsum : 2 * 4 ^ q * (Good.biUnion Bad).card ≤ 4 ^ q * (4 ^ q) ^ ((2 * q + 1) * 2 ^ k) := by
    calc 2 * 4 ^ q * (Good.biUnion Bad).card ≤ 2 * 4 ^ q * ∑ P ∈ Good, (Bad P).card :=
          Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ = ∑ P ∈ Good, 2 * 4 ^ q * (Bad P).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _P ∈ Good, (4 ^ q) ^ ((2 * q + 1) * 2 ^ k) := Finset.sum_le_sum hterm
      _ = Good.card * (4 ^ q) ^ ((2 * q + 1) * 2 ^ k) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 4 ^ q * (4 ^ q) ^ ((2 * q + 1) * 2 ^ k) := Nat.mul_le_mul_right _ hGood
  have hlt : (Good.biUnion Bad).card <
      (Finset.univ : Finset (Fin ((2 * q + 1) * 2 ^ k) → (γ ⊕ Fin (q - Fintype.card γ) → Bool × Bool))).card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hA]
    have h5 : 2 * (Good.biUnion Bad).card ≤ (4 ^ q) ^ ((2 * q + 1) * 2 ^ k) := by
      refine Nat.le_of_mul_le_mul_left ?_ hApos
      calc 4 ^ q * (2 * (Good.biUnion Bad).card) = 2 * 4 ^ q * (Good.biUnion Bad).card := by ring
        _ ≤ _ := hsum
    have h6 : 0 < (4 ^ q) ^ ((2 * q + 1) * 2 ^ k) := Nat.pow_pos hApos
    omega
  obtain ⟨f, -, hf⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨f, fun P hP => ?_⟩
  by_contra hno
  refine hf (Finset.mem_biUnion.2 ⟨P, Finset.mem_filter.2 ⟨Finset.mem_univ _, hP⟩, ?_⟩)
  exact Fintype.mem_piFinset.2 (fun i => Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun hi => hno ⟨i, hi⟩⟩)

lemma col_mono {n : ℕ} (E : Finset (Fin n × Fin n)) (c c' : ℕ) (h : c ≤ c')
    (hc : ∃ color : Fin n → Fin c, ∀ e ∈ E, color e.1 ≠ color e.2) :
    ∃ color : Fin n → Fin c', ∀ e ∈ E, color e.1 ≠ color e.2 := by
  obtain ⟨color, hcol⟩ := hc
  exact ⟨fun x => Fin.castLE h (color x), fun e he q => hcol e he (Fin.castLE_injective h q)⟩

lemma rate_term (s u : ℕ) (hu : u ≤ s) : 3 * (Nat.choose (s - u) 2 + 2 * u * (s - u)) ≤ 2 * s * s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hu
  rw [Nat.add_sub_cancel_left]
  have tc := two_choose m
  have hle := Nat.le_mul_self m
  have key : 4 * u * m ≤ 4 * u * u + m * m := by
    have h := sq_nonneg ((2 : ℤ) * u - m)
    zify
    nlinarith [h]
  have tc2 : 2 * Nat.choose m 2 + m = m * m := by omega
  nlinarith [key, tc2]

lemma rate (s q' : ℕ) (hs : 2 ≤ s) :
    q' * ((Finset.range (s + 1)).sup (fun u => Nat.choose (s - u) 2 + 2 * u * (s - u))) / Nat.choose s 2 ≤
      4 * s * q' / (3 * (s - 1)) := by
  have hW : (Finset.range (s + 1)).sup (fun u => Nat.choose (s - u) 2 + 2 * u * (s - u)) ≤ 2 * s * s / 3 :=
    Finset.sup_le (fun u hu => (Nat.le_div_iff_mul_le (Nat.succ_pos 2)).2 (by
      rw [Nat.mul_comm]
      exact rate_term s u (Nat.le_of_lt_succ (Finset.mem_range.1 hu))))
  have hW3 := Nat.div_mul_le_self (2 * s * s) 3
  generalize (Finset.range (s + 1)).sup (fun u => Nat.choose (s - u) 2 + 2 * u * (s - u)) = W at hW ⊢
  have hW' : W * 3 ≤ 2 * s * s := (Nat.mul_le_mul_right 3 hW).trans hW3
  have hD : 0 < Nat.choose s 2 := Nat.choose_pos hs
  have tc := two_choose s
  have hle := Nat.le_mul_self s
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hs
  have e1 : 2 + p - 1 = p + 1 := by omega
  rw [e1]
  have tc2 : 2 * Nat.choose (2 + p) 2 = (2 + p) * (p + 1) := by
    have e2 : (2 + p) * (2 + p) = (2 + p) * (p + 1) + (2 + p) := by ring
    omega
  refine (Nat.le_div_iff_mul_le (by omega)).2 ?_
  have h1 := Nat.div_mul_le_self (q' * W) (Nat.choose (2 + p) 2)
  generalize q' * W / Nat.choose (2 + p) 2 = k at h1 ⊢
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.mul_pos (Nat.succ_pos 1) hD)
  calc k * (3 * (p + 1)) * (2 * Nat.choose (2 + p) 2) = 6 * (p + 1) * (k * Nat.choose (2 + p) 2) := by ring
    _ ≤ 6 * (p + 1) * (q' * W) := Nat.mul_le_mul_left _ h1
    _ = 2 * (p + 1) * q' * (W * 3) := by ring
    _ ≤ 2 * (p + 1) * q' * (2 * (2 + p) * (2 + p)) := Nat.mul_le_mul_left _ hW'
    _ = 4 * (2 + p) * q' * ((2 + p) * (p + 1)) := by ring
    _ = 4 * (2 + p) * q' * (2 * Nat.choose (2 + p) 2) := by rw [tc2]

lemma tail_bound (k μ q' : ℕ) (hμ : k + 2 < 2 ^ (μ + 1)) (h : 4 * (q' + μ + 5) ≤ 3 * k) :
    (2 * q' + 1) * 2 ^ (4 * (k + 2) * q' / (3 * (k + 2 - 1))) < 2 ^ k := by
  have e1 : k + 2 - 1 = k + 1 := by omega
  rw [e1]
  obtain ⟨X, hX⟩ : ∃ X, k = μ + 2 + X := ⟨k - μ - 2, by omega⟩
  have he : 4 * (k + 2) * q' / (3 * (k + 1)) < X := by
    refine (Nat.div_lt_iff_lt_mul (by omega)).2 ?_
    have hint := Nat.mul_le_mul_left (k + 2) h
    subst hX
    nlinarith [hint]
  generalize 4 * (k + 2) * q' / (3 * (k + 1)) = e at he ⊢
  have hq : 2 * q' + 1 < 2 ^ (μ + 2) := by
    have e2 : (2 : ℕ) ^ (μ + 2) = 2 * 2 ^ (μ + 1) := by ring
    omega
  have h2e : 0 < 2 ^ e := Nat.pow_pos (Nat.succ_pos 1)
  calc (2 * q' + 1) * 2 ^ e < 2 ^ (μ + 2) * 2 ^ e := Nat.mul_lt_mul_of_pos_right hq h2e
    _ = 2 ^ (μ + 2 + e) := (pow_add 2 (μ + 2) e).symm
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (Nat.succ_pos 1) (by omega)

end PEqualNP.Outside.L_meta_127720

theorem PEqualNP.Outside.L_meta_127720 :
let physical := fun (r : Nat) (claim : (Nat → Prop) → (Nat → Prop) → Prop) =>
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
      (∀ x, (fiber x).card = r) →
      (∀ u v : Fin N, u < v → key (u,v) ∈ E → (u,v) ∈ F) →
      let colorable := fun (c : Nat) =>
        ∃ color : Fin n → Fin c, ∀ e ∈ E, color e.1 ≠ color e.2
      let fits := fun (q : Nat) =>
        ∃ C : Finset (Finset (Fin N)), C.card ≤ q ∧ keeps N F (liftRows ∪ C)
      claim colorable fits
∀ r q : Nat, 2 ≤ r →
  physical r (fun colorable fits => fits q →
    (∀ t s : Nat, t ≤ q → 2 ≤ s → (s-1)*2^t < r →
      colorable ((2*(q-t)+1)*2^(4*s*(q-t)/(3*(s-1))))) ∧
    (∀ k : Nat, 0 < k → k+2 ≤ r → ¬ colorable (2^k-1) →
      Nat.log2 r + 3*k/4 ≤ q + 2*Nat.log2 (k+2) + 5)) := by
  intro physical r q hr n N E F π hEne hFne connected hE hF key hkey keeps A hkA liftRows fiber hfib hfull colorable
    fits hfit
  obtain ⟨C, hCq, hk⟩ := hfit
  obtain ⟨VN, EdN⟩ := (PEqualNP.Outside.L_meta_127720.full n N E F π hE.1 hF.1 hkey hfull C).1
    ((PEqualNP.Outside.L_meta_127720.pull n N E F π hEne hFne hE hF hkey A hkA C).1 hk)
  have clause1 : ∀ t s : ℕ, t ≤ q → 2 ≤ s → (s - 1) * 2 ^ t < r →
      colorable ((2 * (q - t) + 1) * 2 ^ (4 * s * (q - t) / (3 * (s - 1)))) := by
    intro t s htq hs hsr
    obtain ⟨D, hDC, hDc⟩ := Finset.exists_subset_card_eq (Nat.min_le_right t C.card)
    have hDt : D.card ≤ t := by
      rw [hDc]
      exact Nat.min_le_left _ _
    let pat : Fin N → Finset (Finset (Fin N)) := fun u => D.filter (fun z => u ∈ z)
    have cls : ∀ x : Fin n, ∃ T : Finset (Fin N), T.card = s ∧ (∀ u ∈ T, π u = x) ∧
        ∀ u ∈ T, ∀ v ∈ T, ∀ z ∈ D, (u ∈ z ↔ v ∈ z) := by
      intro x
      have hy : ∃ y, s ≤ ((fiber x).filter (fun u => pat u = y)).card := by
        by_contra hno
        have hno' : ∀ y, ((fiber x).filter (fun u => pat u = y)).card < s := fun y =>
          Nat.lt_of_not_le (fun hle => hno ⟨y, hle⟩)
        have h1 : (fiber x).card ≤ (s - 1) * ((fiber x).image pat).card :=
          Finset.card_le_mul_card_image (fiber x) _ (fun a _ => Nat.le_sub_one_of_lt (hno' a))
        have h2 : ((fiber x).image pat).card ≤ 2 ^ D.card := by
          have hsub : (fiber x).image pat ⊆ D.powerset := by
            intro a ha
            obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 ha
            exact Finset.mem_powerset.2 (Finset.filter_subset _ _)
          exact (Finset.card_le_card hsub).trans (le_of_eq (Finset.card_powerset D))
        have h3 : (2 : ℕ) ^ D.card ≤ 2 ^ t := Nat.pow_le_pow_right (Nat.succ_pos 1) hDt
        have h4 := Nat.mul_le_mul_left (s - 1) (h2.trans h3)
        rw [hfib x] at h1
        exact absurd (h1.trans h4) (Nat.not_le.2 hsr)
      obtain ⟨y, hy⟩ := hy
      obtain ⟨T, hTs, hTc⟩ := Finset.exists_subset_card_eq hy
      refine ⟨T, hTc, fun u hu => ?_, fun u hu v hv z hz => ?_⟩
      · exact PEqualNP.Outside.L_meta_127720.filt (fun v => π v = x) _ _ u (Finset.mem_filter.1 (hTs hu)).1
      · have pu : pat u = y := (Finset.mem_filter.1 (hTs hu)).2
        have pv : pat v = y := (Finset.mem_filter.1 (hTs hv)).2
        have mu : u ∈ z ↔ z ∈ pat u :=
          ⟨fun h => Finset.mem_filter.2 ⟨hz, h⟩, fun h => (Finset.mem_filter.1 h).2⟩
        have mv : v ∈ z ↔ z ∈ pat v :=
          ⟨fun h => Finset.mem_filter.2 ⟨hz, h⟩, fun h => (Finset.mem_filter.1 h).2⟩
        rw [mu, mv, pu, pv]
    choose T hTc hTπ hTD using cls
    have hW : ∀ u ≤ s, Nat.choose (s - u) 2 + 2 * u * (s - u) ≤
        (Finset.range (s + 1)).sup (fun u => Nat.choose (s - u) 2 + 2 * u * (s - u)) := fun u hu =>
      Finset.le_sup (f := fun u => Nat.choose (s - u) 2 + 2 * u * (s - u)) (Finset.mem_range.2 (Nat.lt_succ_of_le hu))
    have ch : ∀ x : Fin n, ∃ a b : Fin N, a ∈ T x ∧ b ∈ T x ∧ a ≠ b ∧ ∀ sf : Finset (Fin N) → ℕ,
        (∀ z ∈ C \ D, (¬ a ∈ z → ¬ b ∈ z → sf z = 1) ∧ (a ∈ z → b ∈ z → sf z = 0) ∧
          (a ∈ z → ¬ b ∈ z → sf z = 2) ∧ (¬ a ∈ z → b ∈ z → sf z = 2)) →
        (C \ D).sum sf ≤ (C \ D).card *
          ((Finset.range (s + 1)).sup (fun u => Nat.choose (s - u) 2 + 2 * u * (s - u))) / Nat.choose s 2 := by
      intro x
      obtain ⟨a, ha, b, hb, hab, hs'⟩ := PEqualNP.Outside.L_meta_127720.avg (T x) (C \ D) (fun u z => u ∈ z) s _ (hTc x) hs hW
      exact ⟨a, b, ha, hb, hab, hs'⟩
    choose a b ha hb hab hsc using ch
    have hC'card : (C \ D).card ≤ q - t := by
      have h5 := Finset.card_sdiff_add_card_eq_card hDC
      have h6 : min t C.card ≤ t := Nat.min_le_left _ _
      have h7 : min t C.card = t ∨ min t C.card = C.card := by
        rcases Nat.le_total t C.card with h8 | h8
        · exact Or.inl (Nat.min_eq_left h8)
        · exact Or.inr (Nat.min_eq_right h8)
      omega
    have hγ : Fintype.card {z // z ∈ C \ D} ≤ q - t := by
      rw [Fintype.card_coe]
      exact hC'card
    let ptn : Fin n → {z // z ∈ C \ D} → Bool × Bool := fun x z => (decide (a x ∈ z.1), decide (b x ∈ z.1))
    have hscore : ∀ x, ∑ z : {z // z ∈ C \ D}, PEqualNP.Outside.L_meta_127720.cost (ptn x z) ≤
        (q - t) * ((Finset.range (s + 1)).sup (fun u => Nat.choose (s - u) 2 + 2 * u * (s - u))) / Nat.choose s 2 := by
      intro x
      have h1 := hsc x (fun z => PEqualNP.Outside.L_meta_127720.cost (decide (a x ∈ z), decide (b x ∈ z)))
        (fun z _ => PEqualNP.Outside.L_meta_127720.cost_spec (a x ∈ z) (b x ∈ z))
      have h2 : ∑ z : {z // z ∈ C \ D}, PEqualNP.Outside.L_meta_127720.cost (ptn x z) =
          (C \ D).sum (fun z => PEqualNP.Outside.L_meta_127720.cost (decide (a x ∈ z), decide (b x ∈ z))) :=
        Finset.sum_coe_sort (C \ D) (fun z => PEqualNP.Outside.L_meta_127720.cost (decide (a x ∈ z), decide (b x ∈ z)))
      rw [h2]
      exact h1.trans (Nat.div_le_div_right (Nat.mul_le_mul_right _ hC'card))
    have hedge : ∀ e ∈ E, ∃ z : {z // z ∈ C \ D},
        Disjoint (PEqualNP.Outside.L_meta_127720.cube (ptn e.1 z)) (PEqualNP.Outside.L_meta_127720.cube (ptn e.2 z)) := by
      intro e he
      obtain ⟨z, hz, h⟩ := (EdN e he (a e.1) (b e.1) (b e.2) (a e.2) (hTπ _ _ (ha _)) (hTπ _ _ (hb _))
        (hTπ _ _ (hb _)) (hTπ _ _ (ha _)) (Or.inl (hab _))).1
      have hzD : z ∉ D := fun hd =>
        h (or_congr (hTD e.1 _ (ha _) _ (hb _) z hd) (hTD e.2 _ (hb _) _ (ha _) z hd))
      obtain ⟨s1, s2, s3⟩ := PEqualNP.Outside.L_meta_127720.ptn_sep (a e.1 ∈ z) (b e.1 ∈ z) (a e.2 ∈ z) (b e.2 ∈ z) h
      exact ⟨⟨z, Finset.mem_sdiff.2 ⟨hz, hzD⟩⟩, PEqualNP.Outside.L_meta_127720.cube_disj _ _ s1 s2 s3⟩
    obtain ⟨f, hfc⟩ := PEqualNP.Outside.L_meta_127720.cover_exists (γ := {z // z ∈ C \ D}) (q - t)
      ((q - t) * ((Finset.range (s + 1)).sup (fun u => Nat.choose (s - u) 2 + 2 * u * (s - u))) / Nat.choose s 2) hγ
    have hidx : ∀ x, ∃ i, f i ∈ PEqualNP.Outside.L_meta_127720.cubes (q - t - Fintype.card {z // z ∈ C \ D}) (ptn x) :=
      fun x => hfc (ptn x) (hscore x)
    choose idx hidx using hidx
    refine PEqualNP.Outside.L_meta_127720.col_mono E _ _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos 1)
      (PEqualNP.Outside.L_meta_127720.rate s (q - t) hs))) ⟨idx, fun e he hc => ?_⟩
    obtain ⟨z, hd⟩ := hedge e he
    have h2 := hidx e.2
    rw [← hc] at h2
    exact Finset.disjoint_left.1 (PEqualNP.Outside.L_meta_127720.cubes_disj _ (ptn e.1) (ptn e.2) z hd) (hidx e.1) h2
  refine ⟨clause1, ?_⟩
  intro k hk hkr hncol
  by_contra hlt
  have h2μ : 2 ^ Nat.log2 (k + 2) ≤ k + 2 := Nat.log2_self_le (by omega)
  have hμ1 : k + 2 < 2 ^ (Nat.log2 (k + 2) + 1) := Nat.lt_log2_self
  have h2l : 2 ^ Nat.log2 r ≤ r := Nat.log2_self_le (by omega)
  have hl1 : r < 2 ^ (Nat.log2 r + 1) := Nat.lt_log2_self
  have hμl : Nat.log2 (k + 2) ≤ Nat.log2 r := by
    have h3 : 2 ^ Nat.log2 (k + 2) < 2 ^ (Nat.log2 r + 1) := lt_of_le_of_lt (h2μ.trans hkr) hl1
    have h4 := (Nat.pow_lt_pow_iff_right (Nat.lt_succ_self 1)).1 h3
    omega
  generalize Nat.log2 (k + 2) = μ at h2μ hμ1 hμl hlt
  generalize Nat.log2 r = l at h2l hl1 hμl hlt
  have hsr : (k + 2 - 1) * 2 ^ (l - μ - 1) < r := by
    have e1 : k + 2 - 1 = k + 1 := by omega
    rw [e1]
    rcases Nat.eq_or_lt_of_le hμl with heq | hlt'
    · have e2 : l - μ - 1 = 0 := by omega
      rw [e2, Nat.pow_zero, Nat.mul_one]
      omega
    · have e2 : μ + 1 + (l - μ - 1) = l := by omega
      have h5 : (k + 1) * 2 ^ (l - μ - 1) < 2 ^ (μ + 1) * 2 ^ (l - μ - 1) :=
        Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (Nat.succ_pos 1))
      rw [← pow_add, e2] at h5
      omega
  have h2k : 2 ≤ 2 ^ k := by
    have h6 : (2 : ℕ) ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (Nat.succ_pos 1) hk
    omega
  by_cases htq : l - μ - 1 ≤ q
  · have hc := clause1 (l - μ - 1) (k + 2) htq (by omega) hsr
    have hb := PEqualNP.Outside.L_meta_127720.tail_bound k μ (q - (l - μ - 1)) hμ1 (by omega)
    exact hncol (PEqualNP.Outside.L_meta_127720.col_mono E _ _ (Nat.le_sub_one_of_lt hb) hc)
  · have hsr' : (k + 2 - 1) * 2 ^ q < r :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos 1) (by omega))) hsr
    have hc := clause1 q (k + 2) (le_refl q) (by omega) hsr'
    refine hncol (PEqualNP.Outside.L_meta_127720.col_mono E _ _ ?_ hc)
    simp only [Nat.sub_self, Nat.mul_zero, Nat.zero_div, Nat.zero_add, Nat.pow_zero, Nat.mul_one]
    omega
