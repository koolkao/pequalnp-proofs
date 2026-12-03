import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3349_aux

abbrev C := Fin 3

def bad {k : Nat} (L : Fin k → Finset C) (i : C) :=
  Finset.univ.filter (fun v => i ∉ L v)

def movable {k : Nat} (L : Fin k → Finset C) :=
  ∀ f : Fin k → C, Function.Surjective f → ∃ p : Equiv.Perm C, ∀ v, p (f v) ∈ L v

theorem move_of_graph {k : Nat} {L : Fin k → Finset C}
    (h : ∀ G : SimpleGraph (Fin k), (∃ f : Fin k → C, ∀ u v, G.Adj u v → f u ≠ f v) →
      ∃ g : Fin k → C, (∀ u v, G.Adj u v → g u ≠ g v) ∧ ∀ v, g v ∈ L v) :
    movable L := by
  classical
  intro f hf
  choose a ha using hf
  let G : SimpleGraph (Fin k) := ⟨fun u v => f u ≠ f v, ⟨fun _ _ => Ne.symm⟩, ⟨fun _ => not_ne_iff.mpr rfl⟩⟩
  obtain ⟨g, hg, hL⟩ := h G ⟨f, fun _ _ h' => h'⟩
  let q := fun i => g (a i)
  have hi : Function.Injective q := by
    intro i j eq
    by_contra hn
    exact hg _ _ (show f (a i) ≠ f (a j) by simpa only [ha] using hn) eq
  let p := Equiv.ofBijective q ⟨hi, Finite.injective_iff_surjective.mp hi⟩
  refine ⟨p, fun v => ?_⟩
  obtain ⟨i, he⟩ := p.surjective (g v)
  have eq : f v = i := by
    by_contra hn
    exact hg _ _ (show f v ≠ f (a i) by simpa only [ha] using hn) he.symm
  rw [eq,he]
  exact hL v

def block {α : Type} [DecidableEq α] (A B : Finset α) (v : α) : C :=
  if v ∈ A then 0 else if v ∈ B then 1 else 2

theorem block_onto {α : Type} [DecidableEq α] {A B : Finset α}
    (a : α) (ha : a ∈ A) (b : α) (hb : b ∉ A) (hb' : b ∈ B)
    (c : α) (hc : c ∉ A) (hc' : c ∉ B) : Function.Surjective (block A B) := by
  intro i
  fin_cases i
  · exact ⟨a, by simp [block, ha]⟩
  · exact ⟨b, by simp [block, hb, hb']⟩
  · exact ⟨c, by simp [block, hc, hc']⟩

theorem zero_bad {k : Nat} (hk : 5 ≤ k) {L : Fin k → Finset C} (h : movable L) :
    ∃ i, (bad L i).card = 0 := by
  classical
  by_contra! hn
  have ex (i : C) : ∃ v, i ∉ L v := by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero (hn i))
    exact ⟨v, (Finset.mem_filter.mp hv).2⟩
  choose v hv using ex
  let A : Finset (Fin k) := {v 0, v 1, v 2}
  have hA : A.card ≤ 3 := Finset.card_le_three
  have hc : 1 < Aᶜ.card := by rw [Finset.card_compl, Fintype.card_fin]; omega
  obtain ⟨b, hb, c, hc, hbc⟩ := Finset.one_lt_card.mp hc
  simp only [Finset.mem_compl] at hb hc
  have hall (i : C) : v i ∈ A := by fin_cases i <;> simp [A]
  obtain ⟨p, hp⟩ := h (block A {b}) (block_onto _ (hall 0) b hb (by simp) c hc (by simpa using hbc.symm))
  exact hv (p 0) (by simpa [block, hall] using hp (v (p 0)))

theorem max_bad {k : Nat} {L : Fin k → Finset C} (h : movable L) (i : C) :
    (bad L i).card ≤ 2 := by
  classical
  by_contra! hn
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hn
  obtain ⟨p, hp⟩ := h (block {a} {b}) (block_onto a (by simp) b (by simpa using hab.symm)
    (by simp) c (by simpa using hac.symm) (by simpa using hbc.symm))
  obtain ⟨j, hj⟩ := p.surjective i
  fin_cases j
  · change p 0 = i at hj
    exact (Finset.mem_filter.mp ha).2 (by simpa [block, hj] using hp a)
  · change p 1 = i at hj
    exact (Finset.mem_filter.mp hb).2 (by simpa [block, hab.symm, hj] using hp b)
  · change p 2 = i at hj
    exact (Finset.mem_filter.mp hc).2 (by simpa [block, hac.symm, hbc.symm, hj] using hp c)

theorem split_pairs {α : Type} [DecidableEq α] (a b x y : α) (hab : a ≠ b) (hxy : x ≠ y) :
    ∃ u v, ((u = x ∧ v = y) ∨ (u = y ∧ v = x)) ∧ b ∉ ({a,u} : Finset α) ∧ v ∉ ({a,u} : Finset α) := by
  by_cases h : b = x ∨ y = a
  · refine ⟨y,x,Or.inr ⟨rfl,rfl⟩, ?_, ?_⟩ <;> simp only [Finset.mem_insert, Finset.mem_singleton] <;> grind
  · refine ⟨x,y,Or.inl ⟨rfl,rfl⟩, ?_, ?_⟩ <;> simp only [Finset.mem_insert, Finset.mem_singleton] <;> grind

theorem mid_bad {k : Nat} (hk : 5 ≤ k) {L : Fin k → Finset C} (h : movable L) (i j : C) (hij : i ≠ j) :
    (bad L i).card ≤ 1 ∨ (bad L j).card ≤ 1 := by
  classical
  by_contra! hn
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hn.1
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hn.2
  obtain ⟨u,v, huv, hba, hva⟩ := split_pairs a b x y hab hxy
  have hu : u ∈ bad L j ∧ v ∈ bad L j := by rcases huv with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> tauto
  let A : Finset (Fin k) := {a,u}
  let B : Finset (Fin k) := {b,v}
  have hc : (A ∪ B).card < (Finset.univ : Finset (Fin k)).card := by
    have h₁ : A.card ≤ 2 := Finset.card_le_two
    have h₂ : B.card ≤ 2 := Finset.card_le_two
    have := Finset.card_union_le A B
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  simp only [Finset.mem_union, not_or] at hc
  obtain ⟨p,hp⟩ := h (block A B) (block_onto a (by simp [A]) b hba (by simp [B]) c hc.1 hc.2)
  have h0 : p 0 ≠ i ∧ p 0 ≠ j := by
    constructor
    · intro e
      exact (Finset.mem_filter.mp ha).2 (by simpa [block,A,e] using hp a)
    · intro e
      exact (Finset.mem_filter.mp hu.1).2 (by simpa [block,A,e] using hp u)
  have h1 : p 1 ≠ i ∧ p 1 ≠ j := by
    constructor
    · intro e
      exact (Finset.mem_filter.mp hb).2 (by simpa [block,show b ∉ A from hba,B,e] using hp b)
    · intro e
      exact (Finset.mem_filter.mp hu.2).2 (by simpa [block,show v ∉ A from hva,B,e] using hp v)
  have h01 : p 0 ≠ p 1 := p.injective.ne (by decide)
  exact (show ∀ a b x y : C, a ≠ b → x ≠ y → a ≠ x → a ≠ y → b ≠ x → b ≠ y → False by decide)
    _ _ _ _ h01 hij h0.1 h0.2 h1.1 h1.2

theorem perm_two : ∀ a b : C, a ≠ b → ∃ p : Equiv.Perm C, p 0 = a ∧ p 1 = b := by decide

theorem sorted_bad {k : Nat} (hk : 5 ≤ k) {L : Fin k → Finset C} (h : movable L) :
    ∃ p : Equiv.Perm C, ∀ i, (bad L (p i)).card ≤ i.val := by
  obtain ⟨a, ha⟩ := zero_bad hk h
  obtain ⟨b,c,hab,hac,hbc⟩ := (show ∀ a : C, ∃ b c : C, a ≠ b ∧ a ≠ c ∧ b ≠ c by decide) a
  have ex : ∃ z, a ≠ z ∧ (bad L z).card ≤ 1 := by
    rcases mid_bad hk h b c hbc with hb | hc
    · exact ⟨b,hab,hb⟩
    · exact ⟨c,hac,hc⟩
  obtain ⟨z,haz,hz⟩ := ex
  obtain ⟨p,hp,hp'⟩ := perm_two a z haz
  refine ⟨p, fun i => ?_⟩
  fin_cases i
  · change (bad L (p 0)).card ≤ 0
    rw [hp, ha]
  · change (bad L (p 1)).card ≤ 1
    rwa [hp']
  · exact max_bad h _

theorem perm_last : ∀ a b : C, a ≠ b → ∃ p : Equiv.Perm C, p 1 = a ∧ p 2 = b := by decide

theorem adapt {k : Nat} {L : Fin k → Finset C} (p : Equiv.Perm C)
    (hp : ∀ i, (bad L (p i)).card ≤ i.val) (f : Fin k → C) :
    ∃ q : Equiv.Perm C, ∀ v, q (f v) ∈ L v := by
  classical
  let B := fun i : C => (bad L (p i)).image f
  have bound (i : C) : (B i).card ≤ i.val := Finset.card_image_le.trans (hp i)
  have small : (B 2).card < (Finset.univ : Finset C).card := by
    have : (B 2).card ≤ 2 := bound 2
    simpa using Nat.lt_of_le_of_lt this (by decide : 2 < 3)
  obtain ⟨b, _, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card small
  have small' : (insert b (B 1)).card < (Finset.univ : Finset C).card := by
    have : (B 1).card ≤ 1 := bound 1
    have := Finset.card_insert_le b (B 1)
    change _ < 3
    omega
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card small'
  simp only [Finset.mem_insert, not_or] at ha
  obtain ⟨r,ra,rb⟩ := perm_last a b ha.1
  refine ⟨r.symm.trans p, fun v => ?_⟩
  change p (r.symm (f v)) ∈ L v
  by_contra hn
  let i := r.symm (f v)
  have hm : f v ∈ B i := Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩,rfl⟩
  have eq : r i = f v := r.apply_symm_apply _
  have cases := (show ∀ j : C, j = 0 ∨ j = 1 ∨ j = 2 by decide) i
  rcases cases with hi | hi | hi
  · rw [hi] at hm
    have h0 : (B 0).card ≤ 0 := bound 0
    exact (Nat.not_lt_of_ge h0) (Finset.card_pos.mpr ⟨_,hm⟩)
  · rw [hi,ra] at eq
    exact ha.2 (by simpa only [hi,eq] using hm)
  · rw [hi,rb] at eq
    exact hb (by simpa only [hi,eq] using hm)

end PEqualNP.Outside.L_lib_3349_aux

theorem PEqualNP.Outside.L_lib_3349 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ k : Nat, 5 ≤ k →
  let V := Fin k
  let C := Fin 3
  ∀ L : V → Finset C,
    let missed := fun i : C => ((Finset.univ : Finset V).filter (fun v => i ∉ L v)).card
    let proper := fun (G : SimpleGraph V) (f : V → C) =>
      ∀ u v, G.Adj u v → f u ≠ f v
    ( (∀ G : SimpleGraph V, (∃ f : V → C, proper G f) →
        ∃ g : V → C, proper G g ∧ ∀ v, g v ∈ L v) ↔
      ∃ p : Equiv.Perm C, ∀ i : C, missed (p i) ≤ i.val ) := by
  open PEqualNP.Outside.L_lib_3349_aux in
    classical
    intro k hk
    dsimp only
    intro L
    constructor
    · intro h
      obtain ⟨p,hp⟩ := sorted_bad hk (move_of_graph h)
      refine ⟨p,fun i => ?_⟩
      convert hp i using 1; congr 1; ext v; simp [bad]
    · rintro ⟨p,hp⟩ G ⟨f,hf⟩
      have hh (i : C) : (bad L (p i)).card ≤ i.val := by
        convert hp i using 1; congr 1; ext v; simp [bad]
      obtain ⟨q,hq⟩ := adapt p hh f
      exact ⟨fun v => q (f v),fun u v h => q.injective.ne (hf u v h),hq⟩
