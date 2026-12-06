import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25605

variable {n m : Nat}
abbrev V (n : Nat) := Fin n
abbrev Slot (q : V n → Nat) := Σ v, Fin (q v + 2)
abbrev Node (m : Nat) (q : V n → Nat) := Fin m ⊕ Slot q

variable (l r : Fin m → V n) (q : V n → Nat) (B : V n → Nat → Prop)

def Adj : Node m q → Node m q → Prop
  | .inl _, .inl _ => False
  | .inl e, .inr ⟨v,a⟩ | .inr ⟨v,a⟩, .inl e =>
    (l e = v ∨ r e = v) ∧ (a.val < q v ∨ B v (q v + 2))
  | .inr ⟨v,a⟩, .inr ⟨w,b⟩ => v = w ∧ B v (q v) ∧
    ((a.val = q v ∧ b.val = q v + 1) ∨ (a.val = q v + 1 ∧ b.val = q v))

def Match (f : Node m q → Node m q) := ∀ x, f (f x) = x ∧ Adj l r q B x (f x)

def dest (s : Fin m → Bool) (e : Fin m) := if s e then l e else r e
def Fiber (s : Fin m → Bool) (v : V n) := {e : Fin m // dest l r s e = v}

noncomputable def num (s : Fin m → Bool) (v : V n) := Nat.card (Fiber l r s v)
def Good (s : Fin m → Bool) := ∀ v, (num l r s v = q v ∨ num l r s v = q v + 2) ∧
  B v (num l r s v)
abbrev Maps (s : Fin m → Bool) := ∀ v, Fiber l r s v ≃ Fin (num l r s v)
abbrev Data := Σ s : {s // Good l r q B s}, Maps l r s.val

variable {l r q B}

private theorem match_inj {f : Node m q → Node m q} (h : Match l r q B f) :
    Function.Injective f := fun x y eq => (h x).1.symm.trans ((congrArg f eq).trans (h y).1)

private theorem slot_eq {a b : Slot q} (hv : a.1 = b.1) (hi : a.2.val = b.2.val) :
    a = b := by
  rcases a with ⟨v,a⟩
  rcases b with ⟨w,b⟩
  dsimp at *
  subst w
  simpa using Fin.ext hi

private theorem match_eq {f g : Node m q → Node m q} (hf : Match l r q B f)
    (hg : Match l r q B g) (he : ∀ e, f (.inl e) = g (.inl e)) : f = g := by
  funext x
  cases x with
  | inl e => exact he e
  | inr a =>
    obtain ⟨fi,fa⟩ := hf (.inr a)
    obtain ⟨gi,ga⟩ := hg (.inr a)
    cases ef : f (.inr a) with
    | inl e =>
      rw [ef, he] at fi
      rw [← fi, (hg _).1]
    | inr b =>
      cases eg : g (.inr a) with
      | inl e =>
        rw [eg, ← he] at gi
        rw [← gi, (hf _).1] at ef
        exact ef.symm
      | inr c =>
        rw [ef] at fa
        rw [eg] at ga
        apply congrArg Sum.inr
        exact slot_eq (fa.1.symm.trans ga.1) (by
          rcases fa.2.2 with h | h <;> rcases ga.2.2 with k | k <;> omega)

variable (l r) in
def idx (s : Fin m → Bool) (g : Maps l r s) (e : Fin m) :=
  (g (dest l r s e) ⟨e,rfl⟩).val

private theorem idx_at {s : Fin m → Bool} (g : Maps l r s) (e : Fin m) {v : V n}
    (h : dest l r s e = v) : idx l r s g e = (g v ⟨e,h⟩).val := by
  subst v
  rfl

private theorem bound {s : Fin m → Bool} (h : Good l r q B s) (v : V n) :
    num l r s v ≤ q v + 2 := by rcases (h v).1 with a | a <;> omega

private def assigned {s : Fin m → Bool} (h : Good l r q B s) (g : Maps l r s)
    (e : Fin m) : Slot q :=
  ⟨dest l r s e, ⟨idx l r s g e, lt_of_lt_of_le (g _ ⟨e,rfl⟩).isLt (bound h _)⟩⟩

private def other (a : Slot q) : Slot q :=
  ⟨a.1, if a.2.val = q a.1 then ⟨q a.1 + 1, by omega⟩ else ⟨q a.1, by omega⟩⟩

private noncomputable def build {s : Fin m → Bool} (h : Good l r q B s) (g : Maps l r s) :
    Node m q → Node m q
  | .inl e => .inr (assigned h g e)
  | .inr ⟨v,a⟩ => if ha : a.val < num l r s v then .inl ((g v).symm ⟨a.val,ha⟩).val
    else .inr (other ⟨v,a⟩)

private theorem build_edge {s : Fin m → Bool} (h : Good l r q B s) (g : Maps l r s)
    (e : Fin m) : build h g (.inr (assigned h g e)) = .inl e := by
  simp [assigned, build, idx]
  exact congrArg Subtype.val ((g _).symm_apply_apply _)

private theorem assigned_back {s : Fin m → Bool} (h : Good l r q B s) (g : Maps l r s)
    (v : V n) (a : Fin (q v + 2)) (ha : a.val < num l r s v) :
    assigned h g ((g v).symm ⟨a.val,ha⟩).val = ⟨v,a⟩ := by
  let e := (g v).symm ⟨a.val,ha⟩
  apply slot_eq e.property
  exact (idx_at g e.val e.property).trans (congrArg Fin.val ((g v).apply_symm_apply _))

private theorem adj_assigned {s : Fin m → Bool} (h : Good l r q B s) (g : Maps l r s)
    (e : Fin m) : Adj l r q B (.inl e) (.inr (assigned h g e)) := by
  let v := dest l r s e
  change (l e = v ∨ r e = v) ∧ (idx l r s g e < q v ∨ B v (q v + 2))
  constructor
  · dsimp [v,dest]
    split <;> simp
  · obtain ⟨hh,hb⟩ := h v
    rcases hh with hh | hh
    · exact Or.inl (hh ▸ (g v ⟨e,rfl⟩).isLt)
    · exact Or.inr (hh ▸ hb)

private theorem build_match {s : Fin m → Bool} (h : Good l r q B s) (g : Maps l r s) :
    Match l r q B (build h g) := by
  intro x
  cases x with
  | inl e => exact ⟨build_edge h g e, adj_assigned h g e⟩
  | inr a =>
    obtain ⟨v,a⟩ := a
    by_cases ha : a.val < num l r s v
    · let e := ((g v).symm ⟨a.val,ha⟩).val
      have hb : build h g (.inr ⟨v,a⟩) = .inl e := by simp [build,ha,e]
      rw [hb]
      have he := assigned_back h g v a ha
      constructor
      · exact congrArg Sum.inr he
      · have hj := adj_assigned h g e
        rw [show assigned h g e = ⟨v,a⟩ from he] at hj
        exact hj
    · have aa := a.isLt
      have hc := (h v).1
      have hk : num l r s v = q v := by omega
      have hl := hk ▸ (h v).2
      have hx : a.val = q v ∨ a.val = q v + 1 := by omega
      rcases hx with ha' | ha'
      · simp [build,other,ha',hk,Adj,hl]
        exact Fin.ext ha'.symm
      · simp [build,other,ha',hk,Adj,hl]
        exact Fin.ext ha'.symm

private def low (q : V n → Nat) (v : V n) : Slot q := ⟨v, ⟨q v, by omega⟩⟩
private def high (q : V n → Nat) (v : V n) : Slot q := ⟨v, ⟨q v + 1, by omega⟩⟩

private def Used (f : Node m q → Node m q) (a : Slot q) := ∃ e, f (.inl e) = .inr a

private theorem used_iff {f : Node m q → Node m q} (hf : Match l r q B f) (a : Slot q) :
    Used f a ↔ ∃ e, f (.inr a) = .inl e := by
  constructor <;> rintro ⟨e,h⟩ <;> exact ⟨e, by rw [← h, (hf _).1]⟩

private theorem unused_cases {f : Node m q → Node m q} (hf : Match l r q B f)
    {a : Slot q} (hu : ¬ Used f a) :
    B a.1 (q a.1) ∧
    ((a.2.val = q a.1 ∧ f (.inr a) = .inr (high q a.1)) ∨
     (a.2.val = q a.1 + 1 ∧ f (.inr a) = .inr (low q a.1))) := by
  have hj := (hf (.inr a)).2
  cases hh : f (.inr a) with
  | inl e => exact (hu ((used_iff hf a).2 ⟨e,hh⟩)).elim
  | inr b =>
    rw [hh] at hj
    obtain ⟨hv,hB,hk⟩ := hj
    refine ⟨hB, ?_⟩
    rcases hk with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact Or.inl ⟨ha,congrArg Sum.inr (slot_eq hv.symm hb)⟩
    · exact Or.inr ⟨ha,congrArg Sum.inr (slot_eq hv.symm hb)⟩

private theorem local_size {f : Node m q → Node m q} (hf : Match l r q B f) (v : V n) :
    ∃ k, (k = q v ∨ k = q v + 2) ∧ B v k ∧
      ∀ a : Fin (q v + 2), Used f ⟨v,a⟩ ↔ a.val < k := by
  classical
  by_cases hu : Used f (high q v)
  · obtain ⟨e,he⟩ := hu
    have hj := (hf (.inl e)).2
    rw [he] at hj
    have hB : q v + 1 < q v ∨ B v (q v + 2) := hj.2
    refine ⟨q v + 2, Or.inr rfl, hB.resolve_left (by omega), fun a => ⟨fun _ => a.isLt, ?_⟩⟩
    intro _
    by_contra h
    rcases (unused_cases hf h).2 with ⟨_,hb⟩ | ⟨ha,_⟩
    · cases match_inj hf (he.trans hb.symm)
    · exact h ⟨e,he.trans (congrArg Sum.inr (slot_eq rfl ha.symm))⟩
  · obtain ⟨hB,hh⟩ := unused_cases hf hu
    have hl : f (.inr (high q v)) = .inr (low q v) := by
      rcases hh with ⟨hh,_⟩ | ⟨_,hh⟩
      · simp [high] at hh
      · exact hh
    refine ⟨q v,Or.inl rfl,hB,fun a => ⟨?_,?_⟩⟩
    · rintro ⟨e,he⟩
      have aa := a.isLt
      by_contra h
      have hh' : a.val = q v ∨ a.val = q v + 1 := by omega
      rcases hh' with h' | h'
      · have eq : (⟨v,a⟩ : Slot q) = low q v := slot_eq rfl h'
        rw [eq] at he
        cases match_inj hf (he.trans hl.symm)
      · exact hu ⟨e,he.trans (congrArg Sum.inr (slot_eq rfl h'))⟩
    · intro ha
      by_contra h
      obtain hh' := (unused_cases hf h).2
      dsimp only at hh'
      rcases hh' with ⟨hh',_⟩ | ⟨hh',_⟩ <;> omega

private theorem has_slot {f : Node m q → Node m q} (hf : Match l r q B f) (e : Fin m) :
    ∃ a, f (.inl e) = .inr a := by
  have hj := (hf (.inl e)).2
  cases he : f (.inl e) with
  | inl d => rw [he] at hj; exact False.elim hj
  | inr a => exact ⟨a,rfl⟩

private noncomputable def encode (d : Data l r q B) : {f // Match l r q B f} :=
  ⟨build d.1.property d.2,build_match d.1.property d.2⟩

private theorem encode_surj : Function.Surjective (@encode n m l r q B) := by
  classical
  rintro ⟨f,hf⟩
  choose a he using has_slot hf
  let s := fun e => decide (l e = (a e).1)
  have hd (e) : dest l r s e = (a e).1 := by
    have hj := (hf (.inl e)).2
    rw [he] at hj
    obtain hh | hh := hj.1
    · simp [dest,s,hh]
    · by_cases h : l e = (a e).1 <;> simp [dest,s,h,hh]
  have localMap (v : V n) : ∃ g : Fiber l r s v ≃ Fin (num l r s v),
      ((num l r s v = q v ∨ num l r s v = q v + 2) ∧ B v (num l r s v)) ∧
      ∀ e : Fiber l r s v, (g e).val = (a e.val).2.val := by
    obtain ⟨k,hk,hB,hu⟩ := local_size hf v
    have hv (e : Fiber l r s v) : (a e.val).1 = v := (hd _).symm.trans e.property
    have hlt (e : Fiber l r s v) : (a e.val).2.val < k := by
      let b : Fin (q v + 2) := ⟨(a e.val).2.val, by simpa only [hv e] using (a e.val).2.isLt⟩
      exact (hu b).1 ⟨e.val,(he _).trans (congrArg Sum.inr (slot_eq (hv e) rfl))⟩
    let t (e : Fiber l r s v) : Fin k := ⟨_, hlt e⟩
    have hinj : Function.Injective t := by
      intro x y h
      apply Subtype.ext
      apply Sum.inl.inj (β := Slot q)
      apply match_inj hf
      rw [he,he]
      exact congrArg Sum.inr (slot_eq ((hv x).trans (hv y).symm) (congrArg Fin.val h))
    have hon : Function.Surjective t := by
      intro i
      have hi := i.isLt
      let b : Fin (q v + 2) := ⟨i.val,by rcases hk with hh | hh <;> omega⟩
      obtain ⟨e,h⟩ := (hu b).2 hi
      have h' := Sum.inr.inj ((he e).symm.trans h)
      exact ⟨⟨e,(hd _).trans (congrArg Sigma.fst h')⟩, Fin.ext (congrArg (fun z : Slot q => z.2.val) h')⟩
    let g := Equiv.ofBijective t ⟨hinj,hon⟩
    have hn : num l r s v = k := (Nat.card_congr g).trans (Nat.card_fin k)
    exact ⟨g.trans (finCongr hn.symm), hn.symm ▸ ⟨hk,hB⟩, fun _ => rfl⟩
  choose g hg hval using localMap
  refine ⟨⟨⟨s,hg⟩,g⟩, Subtype.ext (match_eq (build_match hg g) hf ?_)⟩
  intro e
  change Sum.inr (assigned hg g e) = f (.inl e)
  rw [he]
  exact congrArg Sum.inr (slot_eq (hd _) (hval _ ⟨e,rfl⟩))

private theorem encode_inj (hlr : ∀ e, l e ≠ r e) : Function.Injective (@encode n m l r q B) := by
  rintro ⟨⟨s,hs⟩,g⟩ ⟨⟨t,ht⟩,j⟩ eq
  have he (e) : assigned hs g e = assigned ht j e :=
    Sum.inr.inj (congrFun (congrArg Subtype.val eq) (.inl e))
  have hst : s = t := by
    funext e
    have h : dest l r s e = dest l r t e := congrArg Sigma.fst (he e)
    cases hh : s e <;> cases hh' : t e <;> try rfl
    · exact ((hlr e) (by simpa [dest,hh,hh'] using h.symm)).elim
    · exact ((hlr e) (by simpa [dest,hh,hh'] using h)).elim
  subst t
  have hgj : g = j := by
    funext v
    apply Equiv.ext
    intro e
    apply Fin.ext
    have h := congrArg (fun a : Slot q => a.2.val) (he e.val)
    exact (idx_at g _ e.property).symm.trans (h.trans (idx_at j _ e.property))
  subst j
  rfl

variable (l r q B)

private theorem count_match (hlr : ∀ e, l e ≠ r e) :
    Nat.card {f // Match l r q B f} =
    ∑ s, @ite Nat (Good l r q B s) (Classical.propDecidable _) (∏ v, (num l r s v).factorial) 0 := by
  classical
  have hf (s : Fin m → Bool) (v : V n) : Finite (Fiber l r s v) :=
    inferInstanceAs (Finite {e : Fin m // dest l r s e = v})
  have hh (s : Fin m → Bool) (v : V n) :
      Nat.card (Fiber l r s v ≃ Fin (num l r s v)) = (num l r s v).factorial := by
    let _ := Fintype.ofFinite (Fiber l r s v)
    unfold num
    rw [Nat.card_eq_fintype_card, Fintype.card_equiv (Finite.equivFin (Fiber l r s v)), Nat.card_eq_fintype_card]
  rw [← Nat.card_congr (Equiv.ofBijective encode ⟨encode_inj hlr,encode_surj⟩)]
  rw [Nat.card_sigma, ← Finset.sum_filter, Finset.sum_subtype (Finset.univ.filter (Good l r q B)) (p := Good l r q B) (by simp)]
  apply Finset.sum_congr rfl
  intro s _
  exact (Nat.card_pi).trans (Finset.prod_congr rfl fun v _ => hh s.val v)

private def Arc (x y : Node m q) :=
  (∃ e v a, x = Sum.inl e ∧ y = Sum.inr ⟨v,a⟩ ∧ (l e = v ∨ r e = v) ∧
    (a.val < q v ∨ B v (q v + 2))) ∨
  (∃ (v : V n) (a b : Fin (q v + 2)), x = Sum.inr ⟨v,a⟩ ∧ y = Sum.inr ⟨v,b⟩ ∧
    a.val = q v ∧ b.val = q v + 1 ∧ B v (q v))

private theorem adj_iff (x y : Node m q) :
    Adj l r q B x y ↔ Arc l r q B x y ∨ Arc l r q B y x := by
  constructor
  · intro h
    rcases x with e | ⟨v,a⟩ <;> rcases y with d | ⟨w,b⟩
    · exact h.elim
    · exact Or.inl (Or.inl ⟨e,w,b,rfl,rfl,h⟩)
    · exact Or.inr (Or.inl ⟨d,v,a,rfl,rfl,h⟩)
    · obtain ⟨rfl,hB,hab⟩ := h
      rcases hab with ⟨ha,hb⟩ | ⟨ha,hb⟩
      · exact Or.inl (Or.inr ⟨v,a,b,rfl,rfl,ha,hb,hB⟩)
      · exact Or.inr (Or.inr ⟨v,b,a,rfl,rfl,hb,ha,hB⟩)
  · rintro ((⟨e,v,a,rfl,rfl,hi,hb⟩ | ⟨v,a,b,rfl,rfl,ha,hb,hB⟩) |
      (⟨e,v,a,rfl,rfl,hi,hb⟩ | ⟨v,a,b,rfl,rfl,ha,hb,hB⟩))
    · exact ⟨hi,hb⟩
    · exact ⟨rfl,hB,Or.inl ⟨ha,hb⟩⟩
    · exact ⟨hi,hb⟩
    · exact ⟨rfl,hB,Or.inr ⟨hb,ha⟩⟩

private theorem num_filter (s : Fin m → Bool) (v : V n) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    num l r s v = (Finset.univ.filter (fun e => if s e then l e = v else r e = v)).card := by
  classical
  change Nat.card {e // dest l r s e = v} = _
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  congr 1
  apply Finset.filter_congr
  intro e _
  cases h : s e <;> simp [dest,h]

end PEqualNP.Outside.L_lib_25605

theorem PEqualNP.Outside.L_lib_25605 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n m : Nat) (l r : Fin m → Fin n), (∀ e, l e ≠ r e) →
  let inc := fun v e => l e = v ∨ r e = v
  let deg := fun v => (Finset.univ.filter (inc v)).card
  (∀ v, deg v ≤ 3) →
  ∀ (p : Fin n → Fin 2) (L : Fin n → Fin 3 → Bool),
    let col := fun v (t : Nat) => Fin.ofNat 3 (2*t) - Fin.ofNat 3 (deg v)
    let slots := fun v => Fin ((p v).val+2)
    let N := Fin m ⊕ (Σ v : Fin n, slots v)
    let node := fun (v : Fin n) (a : slots v) => (Sum.inr ⟨v,a⟩ : N)
    let arc := fun (x y : N) =>
      (∃ e v a, x = Sum.inl e ∧ y = node v a ∧ inc v e ∧
        (a.val < (p v).val ∨ L v (col v ((p v).val+2)) = true)) ∨
      (∃ v a b, x = node v a ∧ y = node v b ∧ a.val = (p v).val ∧
        b.val = (p v).val+1 ∧ L v (col v (p v).val) = true)
    let pm := fun (mate : N → N) => ∀ x, mate (mate x) = x ∧
      (arc x (mate x) ∨ arc (mate x) x)
    let cnt := fun (s : Fin m → Bool) v =>
      (Finset.univ.filter (fun e => if s e then l e = v else r e = v)).card
    Nat.card {mate // pm mate} =
      ∑ s : Fin m → Bool, if ∀ v, cnt s v % 2 = (p v).val ∧ L v (col v (cnt s v)) = true
        then ∏ v : Fin n, (cnt s v).factorial else 0 := by
  classical
  intro n m l r hlr inc deg hdeg p L col slots N node arc pm cnt
  let q := fun v => (p v).val
  let B := fun v k => L v (col v k) = true
  have hm : pm = L_lib_25605.Match l r q B := by
    funext f
    apply propext
    simp only [L_lib_25605.Match,L_lib_25605.adj_iff]
    rfl
  have hc (s v) : L_lib_25605.num l r s v = cnt s v := L_lib_25605.num_filter l r s v
  have hd (s v) : cnt s v ≤ 3 := by
    apply le_trans _ (hdeg v)
    apply Finset.card_le_card
    intro e he
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at he ⊢
    change l e = v ∨ r e = v
    split at he
    · exact Or.inl he
    · exact Or.inr he
  rw [hm,L_lib_25605.count_match l r q B hlr]
  apply Finset.sum_congr (by ext e; simp)
  intro s _
  have hg : L_lib_25605.Good l r q B s ↔
      ∀ v, cnt s v % 2 = (p v).val ∧ L v (col v (cnt s v)) = true := by
    unfold L_lib_25605.Good
    simp only [hc]
    apply forall_congr'
    intro v
    apply and_congr_left
    intro _
    have hp := (p v).isLt
    have h := hd s v
    dsimp only [q]
    omega
  simp only [hg,hc]
  split <;> rfl
