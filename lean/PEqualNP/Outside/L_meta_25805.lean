import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_25805

open Classical

inductive T (ι : Type) : Type
  | leaf : ι → T ι
  | bin : (Bool → Bool → Bool) → T ι → T ι → T ι

namespace T
variable {ι : Type}

def eval (e : ι → Bool) : T ι → Bool
  | leaf i => e i
  | bin f a b => f (eval e a) (eval e b)

noncomputable def gates : T ι → Finset (T ι)
  | leaf _ => ∅
  | bin f a b => insert (bin f a b) (gates a ∪ gates b)

noncomputable def size (t : T ι) : ℕ := (gates t).card

noncomputable def leaves : T ι → Finset ι
  | leaf i => {i}
  | bin _ a b => leaves a ∪ leaves b

noncomputable def kids : T ι → Finset (T ι)
  | leaf _ => ∅
  | bin _ a b => {a, b}

def sz : T ι → ℕ
  | leaf _ => 1
  | bin _ a b => sz a + sz b + 1

noncomputable def rd (t x : T ι) : Finset (T ι) := (gates t).filter (fun g => x ∈ kids g)

def Norm (t : T ι) : Prop := ∀ f a b, bin f a b ∈ gates t → a ≠ b

theorem self_mem (f : Bool → Bool → Bool) (a b : T ι) : bin f a b ∈ gates (bin f a b) := by
  simp [gates]

theorem leaf_not_mem (t : T ι) (i : ι) : leaf i ∉ gates t := by
  induction t with
  | leaf j => simp [gates]
  | bin f a b iha ihb => simp [gates, iha, ihb]

theorem sz_le {g : T ι} : ∀ {t : T ι}, g ∈ gates t → sz g ≤ sz t := by
  intro t
  induction t with
  | leaf j => simp [gates]
  | bin f a b iha ihb =>
    intro h
    simp only [gates, Finset.mem_insert, Finset.mem_union] at h
    rcases h with h | h | h
    · rw [h]
    · have := iha h; simp only [sz]; omega
    · have := ihb h; simp only [sz]; omega

theorem gates_trans {g : T ι} : ∀ {t : T ι}, g ∈ gates t → gates g ⊆ gates t := by
  intro t
  induction t with
  | leaf j => simp [gates]
  | bin f a b iha ihb =>
    intro h
    simp only [gates, Finset.mem_insert, Finset.mem_union] at h
    rcases h with h | h | h
    · rw [h]
    · exact (iha h).trans (by simp only [gates]; intro x hx; simp [hx])
    · exact (ihb h).trans (by simp only [gates]; intro x hx; simp [hx])

theorem kid_gates {f : Bool → Bool → Bool} {a b t : T ι} (h : bin f a b ∈ gates t) :
    gates a ⊆ gates t ∧ gates b ⊆ gates t := by
  have := gates_trans h
  simp only [gates] at this
  constructor
  · intro x hx; exact this (by simp [hx])
  · intro x hx; exact this (by simp [hx])

theorem leaves_gate {g : T ι} : ∀ {t : T ι}, g ∈ gates t → leaves g ⊆ leaves t := by
  intro t
  induction t with
  | leaf j => simp [gates]
  | bin f a b iha ihb =>
    intro h
    simp only [gates, Finset.mem_insert, Finset.mem_union] at h
    rcases h with h | h | h
    · rw [h]
    · exact (iha h).trans (by simp only [leaves]; exact Finset.subset_union_left)
    · exact (ihb h).trans (by simp only [leaves]; exact Finset.subset_union_right)

theorem exists_parent {g : T ι} : ∀ {t : T ι}, g ∈ gates t → g ≠ t →
    ∃ p ∈ gates t, g ∈ kids p := by
  intro t
  induction t with
  | leaf j => simp [gates]
  | bin f a b iha ihb =>
    intro h hne
    simp only [gates, Finset.mem_insert, Finset.mem_union] at h
    rcases h with h | h | h
    · exact absurd h hne
    · by_cases hga : g = a
      · exact ⟨bin f a b, self_mem f a b, by simp [kids, hga]⟩
      · obtain ⟨p, hp, hk⟩ := iha h hga
        exact ⟨p, by simp [gates, hp], hk⟩
    · by_cases hgb : g = b
      · exact ⟨bin f a b, self_mem f a b, by simp [kids, hgb]⟩
      · obtain ⟨p, hp, hk⟩ := ihb h hgb
        exact ⟨p, by simp [gates, hp], hk⟩

theorem leaf_parent (i : ι) : ∀ t : T ι, i ∈ leaves t → t ≠ leaf i →
    ∃ p ∈ gates t, leaf i ∈ kids p := by
  intro t
  induction t with
  | leaf j =>
    intro h hne
    simp only [leaves, Finset.mem_singleton] at h
    exact absurd (by rw [h]) hne
  | bin f a b iha ihb =>
    intro h _
    simp only [leaves, Finset.mem_union] at h
    rcases h with h | h
    · by_cases hga : a = leaf i
      · exact ⟨bin f a b, self_mem f a b, by simp [kids, hga]⟩
      · obtain ⟨p, hp, hk⟩ := iha h hga
        exact ⟨p, by simp [gates, hp], hk⟩
    · by_cases hgb : b = leaf i
      · exact ⟨bin f a b, self_mem f a b, by simp [kids, hgb]⟩
      · obtain ⟨p, hp, hk⟩ := ihb h hgb
        exact ⟨p, by simp [gates, hp], hk⟩

theorem kids_card (g : T ι) : (kids g).card ≤ 2 := by
  cases g with
  | leaf j => simp [kids]
  | bin f a b => simp only [kids]; exact Finset.card_le_two

theorem leaves_le (t : T ι) : (leaves t).card ≤ size t + 1 := by
  let U : Finset (T ι) := gates t ∪ (leaves t).image leaf
  let S : Finset (T ι) := (gates t).biUnion kids
  have hdisj : Disjoint (gates t) ((leaves t).image leaf) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx'
    exact leaf_not_mem t i hx
  have hU : U.card = (gates t).card + (leaves t).card := by
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun i j h => by injection h)]
  have hsub : U.erase t ⊆ S := by
    intro x hx
    obtain ⟨hne, hxU⟩ := Finset.mem_erase.mp hx
    rcases Finset.mem_union.mp hxU with h | h
    · obtain ⟨p, hp, hc⟩ := exists_parent h hne
      exact Finset.mem_biUnion.mpr ⟨p, hp, hc⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨p, hp, hc⟩ := leaf_parent i t hi (fun h' => hne h'.symm)
      exact Finset.mem_biUnion.mpr ⟨p, hp, hc⟩
  have hS : S.card ≤ (gates t).card * 2 :=
    Finset.card_biUnion_le_card_mul _ _ _ (fun p _ => kids_card p)
  have h1 := Finset.card_le_card hsub
  have h2 : U.card - 1 ≤ (U.erase t).card := Finset.pred_card_le_card_erase
  unfold size
  omega

theorem eval_congr (t : T ι) (e e' : ι → Bool) (h : ∀ i ∈ leaves t, e i = e' i) :
    eval e t = eval e' t := by
  induction t with
  | leaf j => exact h j (by simp [leaves])
  | bin f a b iha ihb =>
    simp only [eval]
    rw [iha (fun i hi => h i (by simp [leaves, hi])), ihb (fun i hi => h i (by simp [leaves, hi]))]

def evalS (e : ι → Bool) : Bool ⊕ (Bool × T ι) → Bool
  | Sum.inl c => c
  | Sum.inr (s, t) => xor s (eval e t)

noncomputable def gatesS : Bool ⊕ (Bool × T ι) → Finset (T ι)
  | Sum.inl _ => ∅
  | Sum.inr (_, t) => gates t

noncomputable def leavesS : Bool ⊕ (Bool × T ι) → Finset ι
  | Sum.inl _ => ∅
  | Sum.inr (_, t) => leaves t

def NormS (σ : Bool ⊕ (Bool × T ι)) : Prop := ∀ f a b, bin f a b ∈ gatesS σ → a ≠ b

def isC : Bool ⊕ (Bool × T ι) → Prop
  | Sum.inl _ => True
  | Sum.inr _ => False

def und (d : T ι) : Bool ⊕ (Bool × T ι) → T ι
  | Sum.inl _ => d
  | Sum.inr (_, t) => t

noncomputable def una (u0 u1 : Bool) (t : T ι) : Bool ⊕ (Bool × T ι) :=
  if u0 = u1 then Sum.inl u0 else Sum.inr (u0, t)

theorem una_eval (e : ι → Bool) (u0 u1 : Bool) (t : T ι) :
    evalS e (una u0 u1 t) = if eval e t = true then u1 else u0 := by
  unfold una
  split_ifs with h1 h2 h2
  · simp [evalS, h1]
  · simp [evalS]
  · simp only [evalS, h2, Bool.xor_true]
    cases u0 <;> cases u1 <;> simp_all
  · simp only [evalS]
    have : eval e t = false := by simpa using h2
    simp [this]

theorem una_gates (u0 u1 : Bool) (t : T ι) : gatesS (una u0 u1 t) ⊆ gates t := by
  unfold una
  split_ifs <;> simp [gatesS]

theorem una_leaves (u0 u1 : Bool) (t : T ι) : leavesS (una u0 u1 t) ⊆ leaves t := by
  unfold una
  split_ifs <;> simp [leavesS]

noncomputable def mk (f : Bool → Bool → Bool) :
    Bool ⊕ (Bool × T ι) → Bool ⊕ (Bool × T ι) → Bool ⊕ (Bool × T ι)
  | Sum.inl a, Sum.inl b => Sum.inl (f a b)
  | Sum.inl a, Sum.inr (s, t) => una (f a s) (f a (!s)) t
  | Sum.inr (s, t), Sum.inl b => una (f s b) (f (!s) b) t
  | Sum.inr (s1, t1), Sum.inr (s2, t2) =>
      if t1 = t2 then una (f s1 s2) (f (!s1) (!s2)) t1
      else Sum.inr (false, bin (fun x y => f (xor s1 x) (xor s2 y)) t1 t2)

theorem mk_eval (e : ι → Bool) (f : Bool → Bool → Bool) (A B : Bool ⊕ (Bool × T ι)) :
    evalS e (mk f A B) = f (evalS e A) (evalS e B) := by
  rcases A with a | ⟨s1, t1⟩ <;> rcases B with b | ⟨s2, t2⟩
  · simp [mk, evalS]
  · simp only [mk]
    rw [una_eval]
    simp only [evalS]
    cases h : eval e t2 <;> simp
  · simp only [mk]
    rw [una_eval]
    simp only [evalS]
    cases h : eval e t1 <;> simp
  · simp only [mk]
    split_ifs with h
    · subst h
      rw [una_eval]
      simp only [evalS]
      cases h : eval e t1 <;> simp
    · simp [evalS, eval]

theorem mk_gates (f : Bool → Bool → Bool) (A B : Bool ⊕ (Bool × T ι)) :
    ∀ g ∈ gatesS (mk f A B), g ∈ gatesS A ∨ g ∈ gatesS B ∨
      (¬ isC A ∧ ¬ isC B ∧ und g A ≠ und g B ∧ (∃ f', g = bin f' (und g A) (und g B)) ∧
        mk f A B = Sum.inr (false, g)) := by
  intro g hg
  rcases A with a | ⟨s1, t1⟩ <;> rcases B with b | ⟨s2, t2⟩
  · simp [mk, gatesS] at hg
  · right; left
    exact una_gates _ _ _ hg
  · left
    exact una_gates _ _ _ hg
  · simp only [mk] at hg ⊢
    split_ifs at hg ⊢ with h
    · left; exact una_gates _ _ _ hg
    · simp only [gatesS, gates, Finset.mem_insert, Finset.mem_union] at hg
      rcases hg with hg | hg | hg
      · right; right
        refine ⟨by simp [isC], by simp [isC], by simpa [und] using h, ⟨_, by simpa [und] using hg⟩, by rw [hg]⟩
      · left; exact hg
      · right; left; exact hg

theorem mk_leaves (f : Bool → Bool → Bool) (A B : Bool ⊕ (Bool × T ι)) :
    leavesS (mk f A B) ⊆ leavesS A ∪ leavesS B := by
  rcases A with a | ⟨s1, t1⟩ <;> rcases B with b | ⟨s2, t2⟩
  · simp [mk, leavesS]
  · exact (una_leaves _ _ _).trans (by simp [leavesS])
  · exact (una_leaves _ _ _).trans (by simp [leavesS])
  · simp only [mk]
    split_ifs with h
    · exact (una_leaves _ _ _).trans (by simp [leavesS])
    · simp [leavesS, leaves]

noncomputable def sub (Z : Finset ι) : T ι → Bool ⊕ (Bool × T ι)
  | leaf i => if i ∈ Z then Sum.inl false else Sum.inr (false, leaf i)
  | bin f a b => mk f (sub Z a) (sub Z b)

end T

open Classical
open T
open PEqualNP.CircuitLowerBounds

noncomputable def gateS (W : List (Bool ⊕ (Bool × T ℕ))) (g : Gate) : Bool ⊕ (Bool × T ℕ) :=
  match g.inputs with
  | [] => Sum.inl (g.op.eval [])
  | [a] => mk (fun x _ => g.op.eval [x]) (W.getD a (Sum.inl false)) (Sum.inl false)
  | [a, b] => mk (fun x y => g.op.eval [x, y]) (W.getD a (Sum.inl false)) (W.getD b (Sum.inl false))
  | _ => Sum.inl false

noncomputable def wiresS (gs : List Gate) (W : List (Bool ⊕ (Bool × T ℕ))) :
    List (Bool ⊕ (Bool × T ℕ)) :=
  gs.foldl (fun w g => w ++ [gateS w g]) W

theorem getD_map_evalS (e : ℕ → Bool) (W : List (Bool ⊕ (Bool × T ℕ))) (i : ℕ) :
    (W.map (evalS e)).getD i false = evalS e (W.getD i (Sum.inl false)) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases W[i]? <;> simp [evalS]

theorem gateS_eval (e : ℕ → Bool) (W : List (Bool ⊕ (Bool × T ℕ))) (g : Gate)
    (hlen : g.inputs.length ≤ 2) :
    evalS e (gateS W g) = g.op.eval (g.inputs.map fun i => (W.map (evalS e)).getD i false) := by
  obtain ⟨op, ins⟩ := g
  simp only [getD_map_evalS]
  match ins, hlen with
  | [], _ => simp [gateS, evalS]
  | [a], _ =>
    simp only [gateS]
    rw [mk_eval]
    simp [evalS]
  | [a, b], _ =>
    simp only [gateS]
    rw [mk_eval]
    simp

theorem wiresS_eval (e : ℕ → Bool) (gs : List Gate) (hF : ∀ g ∈ gs, g.inputs.length ≤ 2) :
    ∀ W : List (Bool ⊕ (Bool × T ℕ)), (wiresS gs W).map (evalS e) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
        (W.map (evalS e)) := by
  induction gs with
  | nil => intro W; rfl
  | cons g gs ih =>
    intro W
    have h1 := hF g (by simp)
    have := ih (fun g' hg' => hF g' (by simp [hg'])) (W ++ [gateS W g])
    simp only [wiresS, List.foldl_cons] at this ⊢
    rw [this]
    simp [gateS_eval e W g h1]

def Cov (S : Finset (T ℕ)) (W : List (Bool ⊕ (Bool × T ℕ))) : Prop := ∀ σ ∈ W, gatesS σ ⊆ S

theorem cov_getD {S : Finset (T ℕ)} {W : List (Bool ⊕ (Bool × T ℕ))} (h : Cov S W) (a : ℕ) :
    gatesS (W.getD a (Sum.inl false)) ⊆ S := by
  rw [List.getD_eq_getElem?_getD]
  cases hq : W[a]? with
  | none => simp [gatesS]
  | some t => exact h t (List.mem_of_getElem? hq)

theorem gateS_gates {S : Finset (T ℕ)} {W : List (Bool ⊕ (Bool × T ℕ))} (h : Cov S W) (g : Gate) :
    ∃ S' : Finset (T ℕ), S'.card ≤ S.card + (if (g.inputs.length == 2) = true then 1 else 0) ∧
      S ⊆ S' ∧ gatesS (gateS W g) ⊆ S' := by
  obtain ⟨op, ins⟩ := g
  have h0 := cov_getD h
  match ins with
  | [] => exact ⟨S, by simp, subset_refl _, by simp [gateS, gatesS]⟩
  | [a] =>
    refine ⟨S, by simp, subset_refl _, ?_⟩
    intro x hx
    simp only [gateS] at hx
    rcases mk_gates _ _ _ x hx with h1 | h1 | ⟨-, h1, -⟩
    · exact h0 a h1
    · simp [gatesS] at h1
    · exact absurd trivial h1
  | [a, b] =>
    refine ⟨insert (und (leaf 0) (gateS W ⟨op, [a, b]⟩)) S, ?_, Finset.subset_insert _ _, ?_⟩
    · have := Finset.card_insert_le (und (leaf 0) (gateS W ⟨op, [a, b]⟩)) S
      simpa using this
    · intro x hx
      simp only [gateS] at hx ⊢
      rcases mk_gates _ _ _ x hx with h1 | h1 | ⟨-, -, -, -, h1⟩
      · exact Finset.mem_insert_of_mem (h0 a h1)
      · exact Finset.mem_insert_of_mem (h0 b h1)
      · rw [h1]
        simp [und]
  | _ :: _ :: _ :: _ => exact ⟨S, by simp, subset_refl _, by simp [gateS, gatesS]⟩

theorem wiresS_cov (gs : List Gate) : ∀ (W : List (Bool ⊕ (Bool × T ℕ))) (S : Finset (T ℕ)),
    Cov S W → ∃ S' : Finset (T ℕ),
      S'.card ≤ S.card + gs.countP (fun g => g.inputs.length == 2) ∧ Cov S' (wiresS gs W) := by
  induction gs with
  | nil => intro W S h; exact ⟨S, by simp, h⟩
  | cons g gs ih =>
    intro W S h
    obtain ⟨S1, hc1, hsub, hg⟩ := gateS_gates h g
    have hc : Cov S1 (W ++ [gateS W g]) := by
      intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · exact (h t ht).trans hsub
      · rw [List.mem_singleton.mp ht]; exact hg
    obtain ⟨S', hS', hcov⟩ := ih (W ++ [gateS W g]) _ hc
    refine ⟨S', ?_, hcov⟩
    rw [List.countP_cons]
    omega

theorem conv (m : ℕ) (C : Circuit) (hF : ∀ g ∈ C.gates, g.inputs.length ≤ 2) :
    ∃ σ : Bool ⊕ (Bool × T ℕ),
      (gatesS σ).card ≤ C.gates.countP (fun g => g.inputs.length == 2) ∧
      ∀ x : List Bool, x.length = m → evalS (fun i => x.getD i false) σ = C.eval x := by
  let W0 : List (Bool ⊕ (Bool × T ℕ)) := (List.range m).map (fun i => Sum.inr (false, leaf i))
  refine ⟨(wiresS C.gates W0).getD C.output (Sum.inl false), ?_, ?_⟩
  · obtain ⟨S, hS, hcov⟩ := wiresS_cov C.gates W0 ∅ (by
      intro t ht
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp ht
      simp [gatesS, gates])
    have := Finset.card_le_card (cov_getD hcov C.output)
    simp only [Finset.card_empty, zero_add] at hS
    exact this.trans hS
  · intro x hx
    have h0 : W0.map (evalS fun i => x.getD i false) = x := by
      apply List.ext_getElem
      · simp [W0, hx]
      · intro i h1 h2
        simp [W0, evalS, eval, h2]
    have := wiresS_eval (fun i => x.getD i false) C.gates hF W0
    rw [h0] at this
    unfold Circuit.eval Circuit.wires
    rw [← this, getD_map_evalS]

namespace T
variable {ι : Type}

noncomputable def subs : T ι → Finset (T ι)
  | leaf i => {leaf i}
  | bin f a b => insert (bin f a b) (subs a ∪ subs b)

theorem subs_self (t : T ι) : t ∈ subs t := by
  cases t <;> simp [subs]

theorem subs_sz {x : T ι} : ∀ {s : T ι}, x ∈ subs s → x = s ∨ sz x < sz s := by
  intro s
  induction s with
  | leaf j =>
    intro h
    left
    simpa [subs] using h
  | bin f a b iha ihb =>
    intro h
    simp only [subs, Finset.mem_insert, Finset.mem_union] at h
    rcases h with h | h | h
    · left
      exact h
    · right
      rcases iha h with h1 | h1
      · subst h1
        simp only [sz]
        omega
      · simp only [sz]
        omega
    · right
      rcases ihb h with h1 | h1
      · subst h1
        simp only [sz]
        omega
      · simp only [sz]
        omega

theorem subs_trans {x s : T ι} (hx : x ∈ subs s) : ∀ {u : T ι}, s ∈ subs u → x ∈ subs u := by
  intro u
  induction u with
  | leaf j =>
    intro h
    simp only [subs, Finset.mem_singleton] at h
    subst h
    exact hx
  | bin f a b iha ihb =>
    intro h
    simp only [subs, Finset.mem_insert, Finset.mem_union] at h
    rcases h with h | h | h
    · subst h
      exact hx
    · simp only [subs, Finset.mem_insert, Finset.mem_union]
      exact Or.inr (Or.inl (iha h))
    · simp only [subs, Finset.mem_insert, Finset.mem_union]
      exact Or.inr (Or.inr (ihb h))

theorem kid_subs {f : Bool → Bool → Bool} {a b s : T ι} (h : bin f a b ∈ subs s) :
    a ∈ subs s ∧ b ∈ subs s :=
  ⟨subs_trans (by simp [subs, subs_self]) h, subs_trans (by simp [subs, subs_self]) h⟩

theorem leaves_subs {x : T ι} : ∀ {s : T ι}, x ∈ subs s → leaves x ⊆ leaves s := by
  intro s
  induction s with
  | leaf j =>
    intro h
    simp only [subs, Finset.mem_singleton] at h
    subst h
    exact subset_refl _
  | bin f a b iha ihb =>
    intro h
    simp only [subs, Finset.mem_insert, Finset.mem_union] at h
    rcases h with h | h | h
    · subst h
      exact subset_refl _
    · exact (iha h).trans (by simp [leaves])
    · exact (ihb h).trans (by simp [leaves])

theorem leaf_subs (i : ι) : ∀ s : T ι, i ∈ leaves s → leaf i ∈ subs s := by
  intro s
  induction s with
  | leaf j =>
    intro h
    simp only [leaves, Finset.mem_singleton] at h
    subst h
    exact subs_self _
  | bin f a b iha ihb =>
    intro h
    simp only [leaves, Finset.mem_union] at h
    simp only [subs, Finset.mem_insert, Finset.mem_union]
    rcases h with h | h
    · exact Or.inr (Or.inl (iha h))
    · exact Or.inr (Or.inr (ihb h))

theorem parent {x : T ι} : ∀ {s : T ι}, x ∈ subs s → x ≠ s →
    ∃ f a b, bin f a b ∈ subs s ∧ (a = x ∨ b = x) := by
  intro s
  induction s with
  | leaf j =>
    intro h hne
    simp only [subs, Finset.mem_singleton] at h
    exact absurd h hne
  | bin f a b iha ihb =>
    intro h hne
    simp only [subs, Finset.mem_insert, Finset.mem_union] at h
    rcases h with h | h | h
    · exact absurd h hne
    · by_cases hxa : x = a
      · exact ⟨f, a, b, subs_self _, Or.inl hxa.symm⟩
      · obtain ⟨f', p, q, hg, hpq⟩ := iha h hxa
        exact ⟨f', p, q, by simp [subs, hg], hpq⟩
    · by_cases hxb : x = b
      · exact ⟨f, a, b, subs_self _, Or.inr hxb.symm⟩
      · obtain ⟨f', p, q, hg, hpq⟩ := ihb h hxb
        exact ⟨f', p, q, by simp [subs, hg], hpq⟩

theorem not_sub_left {f : Bool → Bool → Bool} {a b : T ι} : bin f a b ∉ subs a := by
  intro h
  rcases subs_sz h with q | q
  · have := congrArg sz q
    simp only [sz] at this
    omega
  · simp only [sz] at q
    omega

theorem not_sub_right {f : Bool → Bool → Bool} {a b : T ι} : bin f a b ∉ subs b := by
  intro h
  rcases subs_sz h with q | q
  · have := congrArg sz q
    simp only [sz] at this
    omega
  · simp only [sz] at q
    omega

noncomputable def isRd (x : T ι) : T ι → ℕ
  | leaf _ => 0
  | bin _ a b => (if a = x then 1 else 0) + (if b = x then 1 else 0)

noncomputable def rc (t x : T ι) : ℕ := ∑ g ∈ subs t, isRd x g

theorem isRd_pos {x : T ι} {f : Bool → Bool → Bool} {a b : T ι} (h : a = x ∨ b = x) :
    0 < isRd x (bin f a b) := by
  simp only [isRd]
  rcases h with h | h
  · subst h
    simp
  · subst h
    simp

theorem rc_uniq {t x g g' : T ι} (h1 : rc t x = 1) (hg : g ∈ subs t) (hg' : g' ∈ subs t)
    (h : 0 < isRd x g) (h' : 0 < isRd x g') : g = g' := by
  by_contra hne
  have e := Finset.add_sum_erase (subs t) (fun g => isRd x g) hg
  have h2 : isRd x g' ≤ ∑ y ∈ (subs t).erase g, isRd x y :=
    Finset.single_le_sum (f := fun y => isRd x y) (fun _ _ => Nat.zero_le _)
      (Finset.mem_erase.2 ⟨fun q => hne q.symm, hg'⟩)
  unfold rc at h1
  omega

theorem rc_pos {t x g : T ι} (hg : g ∈ subs t) (h : 0 < isRd x g) : 0 < rc t x :=
  lt_of_lt_of_le h (Finset.single_le_sum (f := fun y => isRd x y) (fun _ _ => Nat.zero_le _) hg)

def cd (isCode : ι → Prop) (x : T ι) : Prop := ∃ j ∈ leaves x, isCode j

noncomputable def own (t : T ι) (isRow isCode : ι → Prop) : T ι → Finset ι
  | leaf j => if isRow j then {j} else ∅
  | bin _ a b => if (cd isCode a ∧ cd isCode b) then ∅ else
      (if rc t a = 1 then own t isRow isCode a else ∅) ∪
        (if rc t b = 1 then own t isRow isCode b else ∅)

def Dom (t : T ι) (i0 : ι) (x : T ι) : Prop :=
  ∀ f a b, bin f a b ∈ subs t → ∀ a', (a' = a ∨ a' = b) → i0 ∈ leaves a' →
    x ∈ subs a' ∨ bin f a b ∈ subs x

theorem dom_step {t : T ι} {i0 : ι} {c x : T ι} (hx : x ∈ subs t) (hk : 0 < isRd c x)
    (hc1 : rc t c = 1) (hcx : c ∈ subs x) (hd : Dom t i0 c) : Dom t i0 x := by
  intro f a b hs a' ha' hi
  rcases hd f a b hs a' ha' hi with h | h
  · by_cases hca : c = a'
    · right
      have hrd : 0 < isRd c (bin f a b) := isRd_pos (by
        rcases ha' with q | q
        · exact Or.inl (q ▸ hca.symm)
        · exact Or.inr (q ▸ hca.symm))
      rw [rc_uniq hc1 hs hx hrd hk]
      exact subs_self _
    · left
      obtain ⟨f', p, q, hg, hpq⟩ := parent h hca
      have hat : a' ∈ subs t := by
        rcases ha' with q' | q'
        · rw [q']
          exact (kid_subs hs).1
        · rw [q']
          exact (kid_subs hs).2
      have hgt := subs_trans hg hat
      rw [← rc_uniq hc1 hgt hx (isRd_pos hpq) hk]
      exact hg
  · exact Or.inr (subs_trans h hcx)

theorem dom_own {t : T ι} {isRow isCode : ι → Prop} {i0 : ι} :
    ∀ x : T ι, x ∈ subs t → i0 ∈ own t isRow isCode x → Dom t i0 x := by
  intro x
  induction x with
  | leaf j =>
    intro _ hi
    simp only [own] at hi
    split_ifs at hi with hr
    · rw [Finset.mem_singleton] at hi
      subst hi
      intro f a b _ a' _ hl
      exact Or.inl (leaf_subs _ _ hl)
    · simp at hi
  | bin g c d ihc ihd =>
    intro hx hi
    simp only [own] at hi
    split_ifs at hi with hb h1 h2 h2
    · simp at hi
    · rcases Finset.mem_union.1 hi with h | h
      · exact dom_step hx (isRd_pos (Or.inl rfl)) h1 (by simp [subs, subs_self]) (ihc (kid_subs hx).1 h)
      · exact dom_step hx (isRd_pos (Or.inr rfl)) h2 (by simp [subs, subs_self]) (ihd (kid_subs hx).2 h)
    · rcases Finset.mem_union.1 hi with h | h
      · exact dom_step hx (isRd_pos (Or.inl rfl)) h1 (by simp [subs, subs_self]) (ihc (kid_subs hx).1 h)
      · simp at h
    · rcases Finset.mem_union.1 hi with h | h
      · simp at h
      · exact dom_step hx (isRd_pos (Or.inr rfl)) h2 (by simp [subs, subs_self]) (ihd (kid_subs hx).2 h)
    · simp at hi

noncomputable def evalO (τ : T ι) (v : Bool) (e : ι → Bool) : T ι → Bool
  | leaf j => if leaf j = τ then v else e j
  | bin f a b => if bin f a b = τ then v else f (evalO τ v e a) (evalO τ v e b)

theorem evalO_self (τ : T ι) (e : ι → Bool) : ∀ s : T ι, evalO τ (eval e τ) e s = eval e s := by
  intro s
  induction s with
  | leaf j =>
    simp only [evalO]
    split_ifs with h
    · rw [← h]
    · rfl
  | bin f a b iha ihb =>
    simp only [evalO]
    split_ifs with h
    · rw [← h]
    · rw [iha, ihb]
      rfl

theorem evalO_dom {t τ : T ι} {i0 : ι} (hd : Dom t i0 τ) (e1 e0 : ι → Bool)
    (he : ∀ j, j ≠ i0 → e1 j = e0 j) :
    ∀ s : T ι, s ∈ subs t → (τ ∈ subs s ∨ i0 ∉ leaves s) →
      eval e1 s = evalO τ (eval e1 τ) e0 s := by
  intro s
  induction s with
  | leaf j =>
    intro _ hp
    simp only [evalO]
    split_ifs with h
    · rw [← h]
    · simp only [eval]
      apply he
      rintro rfl
      rcases hp with hp | hp
      · simp only [subs, Finset.mem_singleton] at hp
        exact h hp.symm
      · simp [leaves] at hp
  | bin f a b iha ihb =>
    intro hs hp
    simp only [evalO]
    split_ifs with h
    · rw [← h]
    · have key : ∀ a', (a' = a ∨ a' = b) → (τ ∈ subs a' ∨ i0 ∉ leaves a') := by
        intro a' ha'
        by_cases hi : i0 ∈ leaves a'
        · rcases hd f a b hs a' ha' hi with h1 | h1
          · exact Or.inl h1
          · exfalso
            rcases hp with hp | hp
            · rcases subs_sz h1 with q | q
              · exact h q
              · rcases subs_sz hp with q' | q'
                · exact h q'.symm
                · omega
            · apply hp
              rcases ha' with q | q
              · subst q
                simp [leaves, hi]
              · subst q
                simp [leaves, hi]
        · exact Or.inr hi
      simp only [eval]
      rw [iha (kid_subs hs).1 (key a (Or.inl rfl)), ihb (kid_subs hs).2 (key b (Or.inr rfl))]

end T

namespace T
variable {ι : Type}

noncomputable def chf (t : T ι) (isCode : ι → Prop) (e : ι → Bool) : T ι → Bool → Bool
  | leaf j => fun v => if isCode j then v else e j
  | bin f a b => fun v =>
      if cd isCode a then
        (if cd isCode b then v
          else f (if rc t a = 1 then chf t isCode e a v else v) (eval e b))
      else
        (if cd isCode b then f (eval e a) (if rc t b = 1 then chf t isCode e b v else v)
          else f (eval e a) (eval e b))

noncomputable def bval (t : T ι) (isCode : ι → Prop) (e : ι → Bool) : T ι → Bool
  | leaf j => e j
  | bin f a b =>
      if cd isCode a then
        (if cd isCode b then eval e (bin f a b)
          else (if rc t a = 1 then bval t isCode e a else eval e a))
      else
        (if cd isCode b then (if rc t b = 1 then bval t isCode e b else eval e b)
          else false)

theorem chf_bval (t : T ι) (isCode : ι → Prop) (e : ι → Bool) :
    ∀ x : T ι, chf t isCode e x (bval t isCode e x) = eval e x := by
  intro x
  induction x with
  | leaf j =>
    simp only [chf, bval, eval]
    split_ifs <;> rfl
  | bin f a b iha ihb =>
    simp only [chf, bval]
    by_cases h1 : cd isCode a
    · by_cases h2 : cd isCode b
      · simp only [h1, h2, ite_true]
      · simp only [h1, h2, ite_true, ite_false]
        by_cases hr : rc t a = 1
        · simp only [hr, ite_true, iha, eval]
        · simp only [hr, ite_false, eval]
    · by_cases h2 : cd isCode b
      · simp only [h1, h2, ite_true, ite_false]
        by_cases hr : rc t b = 1
        · simp only [hr, ite_true, ihb, eval]
        · simp only [hr, ite_false, eval]
      · simp only [h1, h2, ite_false, eval]

theorem chf_congr (t : T ι) (isCode : ι → Prop) (e e' : ι → Bool) :
    ∀ x : T ι, (∀ j ∈ leaves x, ¬ isCode j → e j = e' j) →
      chf t isCode e x = chf t isCode e' x := by
  intro x
  induction x with
  | leaf j =>
    intro h
    funext v
    simp only [chf]
    split_ifs with hc
    · rfl
    · exact h j (by simp [leaves]) hc
  | bin f a b iha ihb =>
    intro h
    funext v
    have ha := iha (fun j hj => h j (by simp [leaves, hj]))
    have hb := ihb (fun j hj => h j (by simp [leaves, hj]))
    have ea : ¬ cd isCode a → eval e a = eval e' a := fun hc =>
      eval_congr a e e' (fun j hj => h j (by simp [leaves, hj]) (fun hcj => hc ⟨j, hj, hcj⟩))
    have eb : ¬ cd isCode b → eval e b = eval e' b := fun hc =>
      eval_congr b e e' (fun j hj => h j (by simp [leaves, hj]) (fun hcj => hc ⟨j, hj, hcj⟩))
    simp only [chf]
    by_cases h1 : cd isCode a
    · by_cases h2 : cd isCode b
      · simp only [h1, h2, ite_true]
      · simp only [h1, h2, ite_true, ite_false, ha, eb h2]
    · by_cases h2 : cd isCode b
      · simp only [h1, h2, ite_true, ite_false, hb, ea h1]
      · simp only [h1, h2, ite_false, ea h1, eb h2]

theorem sep_left {t : T ι} {i0 : ι} {f : Bool → Bool → Bool} {a b : T ι} (hx : bin f a b ∈ subs t)
    (hab : a ≠ b) (h1 : rc t b = 1) (hd : Dom t i0 b) : i0 ∉ leaves a := by
  intro hi
  rcases hd f a b hx a (Or.inl rfl) hi with h | h
  · obtain ⟨f', p, q, hg, hpq⟩ := parent h (fun q => hab q.symm)
    have hgt := subs_trans hg (kid_subs hx).1
    have := rc_uniq h1 hgt hx (isRd_pos hpq) (isRd_pos (Or.inr rfl))
    rw [this] at hg
    exact not_sub_left hg
  · exact not_sub_right h

theorem sep_right {t : T ι} {i0 : ι} {f : Bool → Bool → Bool} {a b : T ι} (hx : bin f a b ∈ subs t)
    (hab : a ≠ b) (h1 : rc t a = 1) (hd : Dom t i0 a) : i0 ∉ leaves b := by
  intro hi
  rcases hd f a b hx b (Or.inr rfl) hi with h | h
  · obtain ⟨f', p, q, hg, hpq⟩ := parent h hab
    have hgt := subs_trans hg (kid_subs hx).2
    have := rc_uniq h1 hgt hx (isRd_pos hpq) (isRd_pos (Or.inl rfl))
    rw [this] at hg
    exact not_sub_right hg
  · exact not_sub_left h

theorem chf_hot {t : T ι} {isRow isCode : ι → Prop} {i0 : ι} (hrc : ¬ isCode i0)
    (e1 e0 : ι → Bool) (he : ∀ j, j ≠ i0 → e1 j = e0 j) :
    ∀ x : T ι, x ∈ subs t → (i0 ∈ own t isRow isCode x ∨ i0 ∉ leaves x) →
      eval e1 x = chf t isCode e1 x (bval t isCode e0 x) := by
  have cong : ∀ z : T ι, i0 ∉ leaves z → eval e1 z = eval e0 z := fun z hz =>
    eval_congr z e1 e0 (fun j hj => he j (fun q => hz (q ▸ hj)))
  intro x
  induction x with
  | leaf j =>
    intro _ _
    simp only [eval, chf, bval]
    split_ifs with hc
    · exact he j (fun q => hrc (q ▸ hc))
    · rfl
  | bin f a b iha ihb =>
    intro hx hp
    have hka := (kid_subs hx).1
    have hkb := (kid_subs hx).2
    by_cases h1 : cd isCode a
    · by_cases h2 : cd isCode b
      · simp only [chf, bval, h1, h2, ite_true]
        have hn : i0 ∉ leaves (bin f a b) := by
          rcases hp with hp | hp
          · simp [own, h1, h2] at hp
          · exact hp
        exact cong _ hn
      · have hab : a ≠ b := fun q => h2 (q ▸ h1)
        have hcase : (i0 ∈ own t isRow isCode a ∧ rc t a = 1) ∨ i0 ∉ leaves a := by
          rcases hp with hp | hp
          · simp only [own, h2, and_false, ite_false, Finset.mem_union] at hp
            rcases hp with hp | hp
            · by_cases hr : rc t a = 1
              · simp only [hr, ite_true] at hp
                exact Or.inl ⟨hp, hr⟩
              · simp [hr] at hp
            · by_cases hr : rc t b = 1
              · simp only [hr, ite_true] at hp
                exact Or.inr (sep_left hx hab hr (dom_own b hkb hp))
              · simp [hr] at hp
          · exact Or.inr (fun q => hp (by simp [leaves, q]))
        simp only [chf, bval, h1, h2, ite_true, ite_false, eval]
        by_cases hr : rc t a = 1
        · simp only [hr, ite_true]
          rcases hcase with ⟨hq, _⟩ | hq
          · rw [← iha hka (Or.inl hq)]
          · rw [← iha hka (Or.inr hq)]
        · simp only [hr, ite_false]
          rcases hcase with ⟨_, hq⟩ | hq
          · exact absurd hq hr
          · rw [cong a hq]
    · by_cases h2 : cd isCode b
      · have hab : a ≠ b := fun q => h1 (q ▸ h2)
        have hcase : (i0 ∈ own t isRow isCode b ∧ rc t b = 1) ∨ i0 ∉ leaves b := by
          rcases hp with hp | hp
          · simp only [own, h1, false_and, ite_false, Finset.mem_union] at hp
            rcases hp with hp | hp
            · by_cases hr : rc t a = 1
              · simp only [hr, ite_true] at hp
                exact Or.inr (sep_right hx hab hr (dom_own a hka hp))
              · simp [hr] at hp
            · by_cases hr : rc t b = 1
              · simp only [hr, ite_true] at hp
                exact Or.inl ⟨hp, hr⟩
              · simp [hr] at hp
          · exact Or.inr (fun q => hp (by simp [leaves, q]))
        simp only [chf, bval, h1, h2, ite_true, ite_false, eval]
        by_cases hr : rc t b = 1
        · simp only [hr, ite_true]
          rcases hcase with ⟨hq, _⟩ | hq
          · rw [← ihb hkb (Or.inl hq)]
          · rw [← ihb hkb (Or.inr hq)]
        · simp only [hr, ite_false]
          rcases hcase with ⟨_, hq⟩ | hq
          · exact absurd hq hr
          · rw [cong b hq]
      · simp only [chf, h1, h2, ite_false, eval]

theorem pairBool : ∀ (c0f c0t cif cit cjf cjt : Bool),
    (∀ pf pt b : Bool,
      ¬ ((bif (bif b then cit else cif) then pt else pf) ≠ (bif (bif b then c0t else c0f) then pt else pf) ∧
        (bif (bif b then cjt else cjf) then pt else pf) ≠ (bif (bif b then c0t else c0f) then pt else pf))) ∨
    (∀ pf pt b : Bool,
      (bif (bif b then cit else cif) then pt else pf) ≠ (bif (bif b then c0t else c0f) then pt else pf) →
        (bif (bif b then cjt else cjf) then pt else pf) ≠ (bif (bif b then c0t else c0f) then pt else pf)) ∨
    (∀ pf pt b : Bool,
      (bif (bif b then cjt else cjf) then pt else pf) ≠ (bif (bif b then c0t else c0f) then pt else pf) →
        (bif (bif b then cit else cif) then pt else pf) ≠ (bif (bif b then c0t else c0f) then pt else pf)) := by
  intro c0f c0t cif cit cjf cjt
  cases c0f <;> cases c0t <;> cases cif <;> cases cit <;> cases cjf <;> cases cjt <;> decide

theorem evalO_bif (τ : T ι) (e : ι → Bool) (t : T ι) (χ : Bool → Bool) (b : Bool) :
    evalO τ (χ b) e t =
      bif (bif b then χ true else χ false) then evalO τ true e t else evalO τ false e t := by
  cases b
  · cases χ false <;> simp
  · cases χ true <;> simp

theorem pair_nest {Y : Type} {t τ : T ι} {isRow isCode : ι → Prop} (hτ : τ ∈ subs t)
    (e0 : Y → ι → Bool) (E : ι → Y → ι → Bool) (i j : ι)
    (hE2 : ∀ i y k, k ≠ i → E i y k = e0 y k)
    (hE1 : ∀ i y y' k, ¬ isCode k → E i y k = E i y' k)
    (h01 : ∀ y y' k, ¬ isCode k → e0 y k = e0 y' k)
    (hci : ¬ isCode i) (hcj : ¬ isCode j)
    (hi : i ∈ own t isRow isCode τ) (hj : j ∈ own t isRow isCode τ) :
    (∀ y, ¬ (eval (E i y) t ≠ eval (e0 y) t ∧ eval (E j y) t ≠ eval (e0 y) t)) ∨
    (∀ y, eval (E i y) t ≠ eval (e0 y) t → eval (E j y) t ≠ eval (e0 y) t) ∨
    (∀ y, eval (E j y) t ≠ eval (e0 y) t → eval (E i y) t ≠ eval (e0 y) t) := by
  by_cases hY : Nonempty Y
  · obtain ⟨y0⟩ := hY
    have key : ∀ (k : ι), ¬ isCode k → k ∈ own t isRow isCode τ → ∀ y,
        eval (E k y) t = evalO τ (chf t isCode (E k y0) τ (bval t isCode (e0 y) τ)) (e0 y) t := by
      intro k hck hk y
      rw [evalO_dom (dom_own τ hτ hk) (E k y) (e0 y) (hE2 k y) t (subs_self t) (Or.inl hτ),
        chf_hot hck (E k y) (e0 y) (hE2 k y) τ hτ (Or.inl hk),
        chf_congr t isCode (E k y) (E k y0) τ (fun q _ hq => hE1 k y y0 q hq)]
    have key0 : ∀ y, eval (e0 y) t =
        evalO τ (chf t isCode (e0 y0) τ (bval t isCode (e0 y) τ)) (e0 y) t := by
      intro y
      rw [← chf_congr t isCode (e0 y) (e0 y0) τ (fun q _ hq => h01 y y0 q hq), chf_bval, evalO_self]
    have pb := pairBool (chf t isCode (e0 y0) τ false) (chf t isCode (e0 y0) τ true)
      (chf t isCode (E i y0) τ false) (chf t isCode (E i y0) τ true)
      (chf t isCode (E j y0) τ false) (chf t isCode (E j y0) τ true)
    rcases pb with h | h | h
    · left
      intro y
      rw [key i hci hi y, key j hcj hj y, key0 y, evalO_bif, evalO_bif, evalO_bif]
      exact h _ _ _
    · right
      left
      intro y
      rw [key i hci hi y, key j hcj hj y, key0 y, evalO_bif, evalO_bif, evalO_bif]
      exact h _ _ _
    · right
      right
      intro y
      rw [key i hci hi y, key j hcj hj y, key0 y, evalO_bif, evalO_bif, evalO_bif]
      exact h _ _ _
  · left
    intro y
    exact absurd ⟨y⟩ hY

end T

namespace T
variable {ι : Type}

def isG : T ι → Prop
  | leaf _ => False
  | bin _ _ _ => True

def br (isCode : ι → Prop) : T ι → Prop
  | leaf _ => False
  | bin _ a b => cd isCode a ∧ cd isCode b

def cleaf (isCode : ι → Prop) : T ι → Prop
  | leaf j => isCode j
  | bin _ _ _ => False

noncomputable def cnt (X : Finset (T ι)) : T ι → ℕ
  | leaf _ => 0
  | bin _ a b => (if a ∈ X then 1 else 0) + (if b ∈ X then 1 else 0)

theorem swap (t : T ι) (X : Finset (T ι)) : ∑ x ∈ X, rc t x = ∑ g ∈ subs t, cnt X g := by
  unfold rc
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun g _ => ?_)
  cases g with
  | leaf j => simp [isRd, cnt]
  | bin f a b =>
    simp only [isRd, cnt]
    rw [Finset.sum_add_distrib]
    simp

noncomputable def lw (t : T ι) (isRow : ι → Prop) : T ι → ℕ
  | leaf i => if isRow i then (if rc t (leaf i) = 1 then 1 else 2) else 0
  | bin _ _ _ => 0

noncomputable def rho (t : T ι) (isCode : ι → Prop) : T ι → ℕ
  | leaf i => if isCode i then rc t (leaf i) else 0
  | bin f a b => rc t (bin f a b)

theorem rc_ge1 {t x : T ι} (hx : x ∈ subs t) (hne : x ≠ t) : 1 ≤ rc t x := by
  obtain ⟨f, a, b, hg, hab⟩ := parent hx hne
  exact rc_pos hg (isRd_pos hab)

theorem subs_gates {x : T ι} : ∀ {s : T ι}, x ∈ subs s → isG x → x ∈ gates s := by
  intro s
  induction s with
  | leaf j =>
    intro h hG
    simp only [subs, Finset.mem_singleton] at h
    subst h
    exact absurd hG (by simp [isG])
  | bin f a b iha ihb =>
    intro h hG
    simp only [subs, Finset.mem_insert, Finset.mem_union] at h
    simp only [gates, Finset.mem_insert, Finset.mem_union]
    rcases h with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (iha h hG))
    · exact Or.inr (Or.inr (ihb h hG))

theorem count_a (t : T ι) (isRow isCode : ι → Prop) (ht : isG t) (hRC : ∀ i, isRow i → ¬ isCode i) :
    ∑ x ∈ subs t, lw t isRow x + ∑ x ∈ subs t, rho t isCode x ≤ 2 * ((subs t).filter isG).card := by
  have h1 : ∑ x ∈ subs t, rc t x = 2 * ((subs t).filter isG).card := by
    rw [swap, Finset.card_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun g hg => ?_)
    cases g with
    | leaf j => simp [cnt, isG]
    | bin f a b => simp [cnt, isG, (kid_subs hg).1, (kid_subs hg).2]
  rw [← h1, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun x hx => ?_)
  cases x with
  | leaf i =>
    have hne : leaf i ≠ t := by
      intro q
      rw [← q] at ht
      exact ht
    have h2 := rc_ge1 hx hne
    by_cases hr : isRow i
    · have hc := hRC i hr
      simp only [lw, rho, hr, hc, ite_true, ite_false]
      split_ifs <;> omega
    · simp only [lw, rho, hr, ite_false]
      split_ifs <;> omega
  | bin f a b => simp [lw, rho]

theorem count_b (t : T ι) (isCode : ι → Prop) :
    ((subs t).filter isG).card + ((subs t).filter (br isCode)).card ≤ ∑ x ∈ subs t, rho t isCode x + 1 := by
  have hsw : ∑ x ∈ subs t, (if cd isCode x then rc t x else 0) =
      ∑ g ∈ subs t, cnt ((subs t).filter (cd isCode)) g := by
    rw [← swap, Finset.sum_filter]
  have p1 : ∀ x ∈ subs t, (if cd isCode x then rc t x else 0) +
      (if isG x ∧ ¬ cd isCode x ∧ x ≠ t then 1 else 0) ≤ rho t isCode x := by
    intro x hx
    cases x with
    | leaf i =>
      have hcd : cd isCode (leaf i) ↔ isCode i := by simp [cd, leaves]
      by_cases hc : isCode i
      · simp [rho, hcd, hc, isG]
      · simp [rho, hcd, hc, isG]
    | bin f a b =>
      by_cases hc : cd isCode (bin f a b)
      · simp [rho, hc]
      · by_cases ht : bin f a b = t
        · subst ht
          simp [rho, hc]
        · have := rc_ge1 hx ht
          simp [rho, hc, ht, isG]
          omega
  have p2 : ∀ g ∈ subs t, (if isG g then 1 else 0) + (if br isCode g then 1 else 0) ≤
      cnt ((subs t).filter (cd isCode)) g + (if isG g ∧ ¬ cd isCode g ∧ g ≠ t then 1 else 0) +
        (if g = t then 1 else 0) := by
    intro g hg
    cases g with
    | leaf i => simp [isG, br, cnt]
    | bin f a b =>
      have hka := (kid_subs hg).1
      have hkb := (kid_subs hg).2
      have hcd : cd isCode (bin f a b) ↔ cd isCode a ∨ cd isCode b := by
        simp only [cd, leaves, Finset.mem_union]
        constructor
        · rintro ⟨j, hj | hj, hc⟩
          · exact Or.inl ⟨j, hj, hc⟩
          · exact Or.inr ⟨j, hj, hc⟩
        · rintro (⟨j, hj, hc⟩ | ⟨j, hj, hc⟩)
          · exact ⟨j, Or.inl hj, hc⟩
          · exact ⟨j, Or.inr hj, hc⟩
      by_cases h1 : cd isCode a <;> by_cases h2 : cd isCode b <;> by_cases h3 : bin f a b = t <;>
        simp [isG, br, cnt, hcd, h1, h2, h3, hka, hkb]
  have hone : ∑ g ∈ subs t, (if g = t then 1 else 0) = 1 := by
    rw [Finset.sum_ite_eq']
    simp [subs_self]
  have s1 := Finset.sum_le_sum p1
  have s2 := Finset.sum_le_sum p2
  rw [Finset.sum_add_distrib] at s1
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, hone, ← hsw] at s2
  rw [Finset.card_filter, Finset.card_filter]
  omega

theorem count_c (t : T ι) (isCode : ι → Prop) :
    ((subs t).filter isG).card + ((subs t).filter (fun g => isG g ∧ 2 ≤ rc t g)).card +
      ((subs t).filter (cleaf isCode)).card ≤ ∑ x ∈ subs t, rho t isCode x + 1 := by
  have p : ∀ x ∈ subs t, (if isG x then 1 else 0) + (if isG x ∧ 2 ≤ rc t x then 1 else 0) +
      (if cleaf isCode x then 1 else 0) ≤ rho t isCode x + (if x = t then 1 else 0) := by
    intro x hx
    cases x with
    | leaf i =>
      by_cases hc : isCode i
      · by_cases ht : leaf i = t
        · simp [isG, cleaf, rho, hc, ht]
        · have := rc_ge1 hx ht
          simp [isG, cleaf, rho, hc, ht]
          omega
      · simp [isG, cleaf, rho, hc]
    | bin f a b =>
      have e1 : (if isG (bin f a b) then 1 else 0) = 1 := by simp [isG]
      have e3 : (if cleaf isCode (bin f a b) then 1 else 0) = 0 := by simp [cleaf]
      by_cases h2 : 2 ≤ rc t (bin f a b)
      · have e2 : (if isG (bin f a b) ∧ 2 ≤ rc t (bin f a b) then 1 else 0) = 1 := by simp [isG, h2]
        rw [e1, e2, e3]
        simp only [rho]
        omega
      · have e2 : (if isG (bin f a b) ∧ 2 ≤ rc t (bin f a b) then 1 else 0) = 0 := by simp [isG, h2]
        rw [e1, e2, e3]
        simp only [rho]
        by_cases ht : bin f a b = t
        · have e4 : (if bin f a b = t then 1 else 0) = 1 := by simp [ht]
          rw [e4]
          omega
        · have := rc_ge1 hx ht
          omega
  have hone : ∑ g ∈ subs t, (if g = t then 1 else 0) = 1 := by
    rw [Finset.sum_ite_eq']
    simp [subs_self]
  have s := Finset.sum_le_sum p
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, hone] at s
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter]
  exact s

noncomputable def slots (t : T ι) (isCode : ι → Prop) : Finset (T ι) :=
  insert t ((((subs t).filter (br isCode)).biUnion kids) ∪
    (subs t).filter (fun g => isG g ∧ 2 ≤ rc t g))

theorem slots_card (t : T ι) (isCode : ι → Prop) :
    (slots t isCode).card ≤ 1 + 2 * ((subs t).filter (br isCode)).card +
      ((subs t).filter (fun g => isG g ∧ 2 ≤ rc t g)).card := by
  unfold slots
  refine (Finset.card_insert_le _ _).trans ?_
  have h1 := Finset.card_union_le (((subs t).filter (br isCode)).biUnion kids)
    ((subs t).filter (fun g => isG g ∧ 2 ≤ rc t g))
  have h2 : (((subs t).filter (br isCode)).biUnion kids).card ≤
      ((subs t).filter (br isCode)).card * 2 :=
    Finset.card_biUnion_le_card_mul _ _ _ (fun p _ => kids_card p)
  omega

theorem cover {t : T ι} {isRow isCode : ι → Prop} {i : ι} (hr : isRow i) (h1 : rc t (leaf i) = 1) :
    ∀ x : T ι, x ∈ subs t → i ∈ leaves x →
      ∃ τ, (τ = x ∨ τ ∈ slots t isCode) ∧ τ ∈ subs t ∧ i ∈ own t isRow isCode τ := by
  intro x
  induction x with
  | leaf j =>
    intro hx hi
    simp only [leaves, Finset.mem_singleton] at hi
    subst hi
    exact ⟨leaf i, Or.inl rfl, hx, by simp [own, hr]⟩
  | bin f a b iha ihb =>
    intro hx hi
    have step : ∀ c : T ι, (c = a ∨ c = b) →
        (∃ τ, (τ = c ∨ τ ∈ slots t isCode) ∧ τ ∈ subs t ∧ i ∈ own t isRow isCode τ) →
        ∃ τ, (τ = bin f a b ∨ τ ∈ slots t isCode) ∧ τ ∈ subs t ∧ i ∈ own t isRow isCode τ := by
      rintro c hc ⟨τ, hτ, hsub, hown⟩
      rcases hτ with hτ | hτ
      · subst hτ
        by_cases hb : cd isCode a ∧ cd isCode b
        · refine ⟨τ, Or.inr ?_, hsub, hown⟩
          unfold slots
          refine Finset.mem_insert_of_mem (Finset.mem_union_left _ ?_)
          refine Finset.mem_biUnion.2 ⟨bin f a b, Finset.mem_filter.2 ⟨hx, hb⟩, ?_⟩
          rcases hc with q | q <;> simp [kids, q]
        · by_cases hr1 : rc t τ = 1
          · refine ⟨bin f a b, Or.inl rfl, hx, ?_⟩
            simp only [own, hb, ite_false, Finset.mem_union]
            rcases hc with q | q
            · left
              rw [← q]
              simp [hr1, hown]
            · right
              rw [← q]
              simp [hr1, hown]
          · refine ⟨τ, Or.inr ?_, hsub, hown⟩
            have hpos : 0 < rc t τ := rc_pos hx (isRd_pos (by
              rcases hc with q | q
              · exact Or.inl q.symm
              · exact Or.inr q.symm))
            have hG : isG τ := by
              cases τ with
              | leaf j =>
                simp only [own] at hown
                split_ifs at hown with hj
                · rw [Finset.mem_singleton] at hown
                  subst hown
                  exact absurd h1 hr1
                · simp at hown
              | bin _ _ _ => trivial
            unfold slots
            exact Finset.mem_insert_of_mem (Finset.mem_union_right _
              (Finset.mem_filter.2 ⟨hsub, hG, by omega⟩))
      · exact ⟨τ, Or.inr hτ, hsub, hown⟩
    simp only [leaves, Finset.mem_union] at hi
    rcases hi with hi | hi
    · exact step a (Or.inl rfl) (iha (kid_subs hx).1 hi)
    · exact step b (Or.inr rfl) (ihb (kid_subs hx).2 hi)

end T

def sg (b : Bool) : ℤ := if b = true then 1 else -1

theorem sg_sq (b : Bool) : sg b * sg b = 1 := by
  cases b <;> simp [sg]

theorem ip_count {m : ℕ} (f g : Fin m → Bool) :
    ∑ x : Fin m, sg (f x) * sg (g x) =
      (m : ℤ) - 2 * (((Finset.univ : Finset (Fin m)).filter (fun x => f x ≠ g x)).card : ℤ) := by
  have h1 : ∀ x : Fin m, sg (f x) * sg (g x) = 1 - 2 * (if f x ≠ g x then (1 : ℤ) else 0) := by
    intro x
    cases f x <;> cases g x <;> simp [sg]
  simp only [h1]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
  simp

theorem bessel {n m : ℕ} (F : Fin n → Fin m → Bool) (B : Fin m → Bool)
    (hF : ∀ u v : Fin n, u ≠ v → ∑ x : Fin m, sg (F u x) * sg (F v x) = 0) :
    ∑ i : Fin n, (∑ x : Fin m, sg (F i x) * sg (B x)) ^ 2 ≤ (m : ℤ) ^ 2 := by
  have hnn : 0 ≤ ∑ x : Fin m, ((m : ℤ) * sg (B x) -
      ∑ i : Fin n, (∑ z : Fin m, sg (F i z) * sg (B z)) * sg (F i x)) ^ 2 :=
    Finset.sum_nonneg (fun x _ => sq_nonneg _)
  generalize ha : (fun i : Fin n => ∑ z : Fin m, sg (F i z) * sg (B z)) = a at hnn
  have ha' : ∀ i : Fin n, ∑ z : Fin m, sg (F i z) * sg (B z) = a i := fun i => congrFun ha i
  simp only [ha'] at hnn ⊢
  have e1 : ∑ x : Fin m, ((m : ℤ) * sg (B x)) ^ 2 = (m : ℤ) ^ 3 := by
    have h : ∀ x : Fin m, ((m : ℤ) * sg (B x)) ^ 2 = (m : ℤ) ^ 2 := by
      intro x
      have := sg_sq (B x)
      rw [mul_pow, sq (sg (B x)), this, mul_one]
    simp only [h]
    simp
    ring
  have e2 : ∑ x : Fin m, ((m : ℤ) * sg (B x)) * (∑ i : Fin n, a i * sg (F i x)) =
      (m : ℤ) * ∑ i : Fin n, a i ^ 2 := by
    calc ∑ x : Fin m, ((m : ℤ) * sg (B x)) * (∑ i : Fin n, a i * sg (F i x))
        = ∑ x : Fin m, ∑ i : Fin n, (m : ℤ) * (a i * (sg (F i x) * sg (B x))) := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          ring
      _ = ∑ i : Fin n, ∑ x : Fin m, (m : ℤ) * (a i * (sg (F i x) * sg (B x))) := Finset.sum_comm
      _ = ∑ i : Fin n, (m : ℤ) * (a i * a i) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [← Finset.mul_sum, ← Finset.mul_sum, ha' i]
      _ = (m : ℤ) * ∑ i : Fin n, a i ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          ring
  have e3 : ∑ x : Fin m, (∑ i : Fin n, a i * sg (F i x)) ^ 2 = (m : ℤ) * ∑ i : Fin n, a i ^ 2 := by
    calc ∑ x : Fin m, (∑ i : Fin n, a i * sg (F i x)) ^ 2
        = ∑ x : Fin m, ∑ i : Fin n, ∑ j : Fin n, (a i * a j) * (sg (F i x) * sg (F j x)) := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [sq, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
          ring
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ x : Fin m, (a i * a j) * (sg (F i x) * sg (F j x)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.sum_comm]
      _ = ∑ i : Fin n, ∑ j : Fin n, (a i * a j) * (if i = j then (m : ℤ) else 0) := by
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
          rw [← Finset.mul_sum]
          congr 1
          split_ifs with h
          · subst h
            simp [sg_sq]
          · exact hF i j h
      _ = (m : ℤ) * ∑ i : Fin n, a i ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          simp
          ring
  have expand : ∑ x : Fin m, ((m : ℤ) * sg (B x) - ∑ i : Fin n, a i * sg (F i x)) ^ 2 =
      ∑ x : Fin m, ((m : ℤ) * sg (B x)) ^ 2 -
        2 * ∑ x : Fin m, ((m : ℤ) * sg (B x)) * (∑ i : Fin n, a i * sg (F i x)) +
        ∑ x : Fin m, (∑ i : Fin n, a i * sg (F i x)) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    ring
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · subst h0
    have hz : ∀ i : Fin n, a i = 0 := by
      intro i
      rw [← ha' i]
      simp
    simp [hz]
  · have hm : (0 : ℤ) < m := by exact_mod_cast hpos
    rw [expand, e1, e2, e3] at hnn
    nlinarith

theorem pair_bound {m : ℕ} (fi fj ti tj B : Fin m → Bool)
    (horth : ∑ x : Fin m, sg (fi x) * sg (fj x) = 0)
    (hn : (∀ x, ¬ (ti x ≠ B x ∧ tj x ≠ B x)) ∨ (∀ x, ti x ≠ B x → tj x ≠ B x) ∨
      (∀ x, tj x ≠ B x → ti x ≠ B x)) :
    (m : ℤ) ≤ |∑ x : Fin m, sg (fi x) * sg (B x)| + |∑ x : Fin m, sg (fj x) * sg (B x)| +
      4 * (∑ x : Fin m, (if ti x ≠ fi x then (1 : ℤ) else 0)) +
      4 * (∑ x : Fin m, (if tj x ≠ fj x then (1 : ℤ) else 0)) := by
  have hm : ∑ _x : Fin m, (1 : ℤ) = m := by simp
  have ha1 := le_abs_self (∑ x : Fin m, sg (fi x) * sg (B x))
  have ha2 := le_abs_self (∑ x : Fin m, sg (fj x) * sg (B x))
  have ha3 := neg_abs_le (∑ x : Fin m, sg (fi x) * sg (B x))
  have ha4 := neg_abs_le (∑ x : Fin m, sg (fj x) * sg (B x))
  rcases hn with h | h | h
  · have hp : ∀ x : Fin m, 1 - sg (fi x) * sg (B x) - sg (fj x) * sg (B x) + sg (fi x) * sg (fj x) ≤
        4 * (if ti x ≠ fi x then (1 : ℤ) else 0) + 4 * (if tj x ≠ fj x then (1 : ℤ) else 0) := by
      intro x
      have := h x
      revert this
      cases fi x <;> cases fj x <;> cases ti x <;> cases tj x <;> cases B x <;> simp [sg]
    have hs := Finset.sum_le_sum (fun x (_ : x ∈ (Finset.univ : Finset (Fin m))) => hp x)
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hm, horth] at hs
    linarith
  · have hp : ∀ x : Fin m, 1 - sg (fi x) * sg (B x) + sg (fj x) * sg (B x) - sg (fi x) * sg (fj x) ≤
        4 * (if ti x ≠ fi x then (1 : ℤ) else 0) + 4 * (if tj x ≠ fj x then (1 : ℤ) else 0) := by
      intro x
      have := h x
      revert this
      cases fi x <;> cases fj x <;> cases ti x <;> cases tj x <;> cases B x <;> simp [sg]
    have hs := Finset.sum_le_sum (fun x (_ : x ∈ (Finset.univ : Finset (Fin m))) => hp x)
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hm, horth] at hs
    linarith
  · have hp : ∀ x : Fin m, 1 + sg (fi x) * sg (B x) - sg (fj x) * sg (B x) - sg (fi x) * sg (fj x) ≤
        4 * (if ti x ≠ fi x then (1 : ℤ) else 0) + 4 * (if tj x ≠ fj x then (1 : ℤ) else 0) := by
      intro x
      have := h x
      revert this
      cases fi x <;> cases fj x <;> cases ti x <;> cases tj x <;> cases B x <;> simp [sg]
    have hs := Finset.sum_le_sum (fun x (_ : x ∈ (Finset.univ : Finset (Fin m))) => hp x)
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hm, horth] at hs
    linarith

theorem err_rows (n m : ℕ) (F T : Fin n → Fin m → Bool) :
    ((Finset.univ : Finset (Fin n × Fin m)).filter (fun z => T z.1 z.2 ≠ F z.1 z.2)).card =
      ∑ i : Fin n, ((Finset.univ : Finset (Fin m)).filter (fun x => T i x ≠ F i x)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun z : Fin n × Fin m => z.1)
    (t := (Finset.univ : Finset (Fin n))) (fun z _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  refine Finset.card_bij' (fun z _ => z.2) (fun x _ => (i, x)) ?_ ?_ ?_ ?_
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    obtain ⟨h1, h2⟩ := hz
    subst h2
    exact h1
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨hx, trivial⟩
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    obtain ⟨h1, h2⟩ := hz
    subst h2
    rfl
  · intro x hx
    rfl

theorem stepA (n m : ℕ) (F Tt : Fin n → Fin m → Bool) (B : Fin m → Bool)
    (hF : ∀ u v : Fin n, u ≠ v →
      2 * ((Finset.univ : Finset (Fin m)).filter (fun x => F u x ≠ F v x)).card = m)
    (Ls Us : Finset (Fin n)) (hLU : Disjoint Ls Us)
    (σ : Type) (slot : Fin n → σ) (Sl : Finset σ) (hslot : ∀ i ∈ Ls, slot i ∈ Sl)
    (hU : ∀ i ∈ Us, ∀ x, Tt i x = B x)
    (hpair : ∀ i ∈ Ls, ∀ j ∈ Ls, i ≠ j → slot i = slot j →
      ((∀ x, ¬ (Tt i x ≠ B x ∧ Tt j x ≠ B x)) ∨ (∀ x, Tt i x ≠ B x → Tt j x ≠ B x) ∨
        (∀ x, Tt j x ≠ B x → Tt i x ≠ B x))) :
    m * (Ls.card + 4 * Us.card) ≤ m * (Sl.card + 4) +
      16 * ((Finset.univ : Finset (Fin n × Fin m)).filter (fun z => Tt z.1 z.2 ≠ F z.1 z.2)).card := by
  classical
  have horth : ∀ u v : Fin n, u ≠ v → ∑ x : Fin m, sg (F u x) * sg (F v x) = 0 := by
    intro u v h
    rw [ip_count]
    have h2 : ((2 * ((Finset.univ : Finset (Fin m)).filter (fun x => F u x ≠ F v x)).card : ℕ) : ℤ) = m := by
      exact_mod_cast hF u v h
    push_cast at h2
    linarith
  generalize he : ((Finset.univ : Finset (Fin n × Fin m)).filter (fun z => Tt z.1 z.2 ≠ F z.1 z.2)).card = e
  have hm1 : ∑ _x : Fin m, (1 : ℤ) = m := by simp
  have hm0 : (0 : ℤ) ≤ m := Int.natCast_nonneg m
  obtain ⟨a, ha⟩ : ∃ a : Fin n → ℤ, ∀ i, a i = ∑ x : Fin m, sg (F i x) * sg (B x) := ⟨_, fun _ => rfl⟩
  obtain ⟨er, her⟩ : ∃ er : Fin n → ℤ, ∀ i, er i = ∑ x : Fin m, (if Tt i x ≠ F i x then (1 : ℤ) else 0) :=
    ⟨_, fun _ => rfl⟩
  have her0 : ∀ i, 0 ≤ er i := by
    intro i
    rw [her]
    exact Finset.sum_nonneg (fun x _ => by split_ifs <;> norm_num)
  have hbes : ∑ i : Fin n, a i ^ 2 ≤ (m : ℤ) ^ 2 := by
    have := bessel F B horth
    simpa only [← ha] using this
  have hetot : ∑ i : Fin n, er i = (e : ℤ) := by
    rw [← he, err_rows]
    push_cast
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [her, Finset.sum_boole]
  have hw0 : ∀ i, 0 ≤ 4 * a i ^ 2 + 16 * (m : ℤ) * er i := by
    intro i
    have := her0 i
    have := mul_nonneg hm0 (her0 i)
    nlinarith [sq_nonneg (a i)]
  have hwtot : ∑ i : Fin n, (4 * a i ^ 2 + 16 * (m : ℤ) * er i) ≤ 4 * (m : ℤ) ^ 2 + 16 * m * e := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hetot]
    linarith
  have hgood : ∀ i, (m : ℤ) ≤ 2 * (|a i| + 4 * er i) → (m : ℤ) ^ 2 ≤ 4 * a i ^ 2 + 16 * (m : ℤ) * er i := by
    intro i hg
    by_cases h8 : (m : ℤ) ≤ 8 * er i
    · have := mul_le_mul_of_nonneg_left h8 hm0
      nlinarith [sq_nonneg (a i)]
    · have h1 : 0 ≤ (m : ℤ) - 8 * er i := by linarith
      have h2 : (m : ℤ) - 8 * er i ≤ 2 * |a i| := by linarith
      have h3 := mul_self_le_mul_self h1 h2
      have h4 : |a i| * |a i| = a i * a i := abs_mul_abs_self _
      nlinarith [sq_nonneg (er i)]
  have hUw : ∀ i ∈ Us, 4 * (m : ℤ) ^ 2 ≤ 4 * a i ^ 2 + 16 * (m : ℤ) * er i := by
    intro i hi
    have hai : a i = m - 2 * er i := by
      rw [ha, her, Finset.mul_sum, ← hm1, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [hU i hi x]
      cases F i x <;> cases B x <;> simp [sg]
    rw [hai]
    nlinarith [sq_nonneg (er i)]
  have hbad : (Ls.filter (fun i => ¬ (m : ℤ) ≤ 2 * (|a i| + 4 * er i))).card ≤ Sl.card := by
    refine Finset.card_le_card_of_injOn slot ?_ ?_
    · intro i hi
      exact hslot i (Finset.mem_filter.1 hi).1
    · intro i hi j hj hij
      by_contra hne
      have hi' := Finset.mem_filter.1 (Finset.mem_coe.1 hi)
      have hj' := Finset.mem_filter.1 (Finset.mem_coe.1 hj)
      have hp := pair_bound (F i) (F j) (Tt i) (Tt j) B (horth i j hne) (hpair i hi'.1 j hj'.1 hne hij)
      rw [← ha i, ← ha j, ← her i, ← her j] at hp
      have b1 := hi'.2
      have b2 := hj'.2
      linarith
  obtain ⟨G, hg⟩ : ∃ G : Finset (Fin n), G = Ls.filter (fun i => (m : ℤ) ≤ 2 * (|a i| + 4 * er i)) :=
    ⟨_, rfl⟩
  have hsplit : Ls.card ≤ G.card + (Ls.filter (fun i => ¬ (m : ℤ) ≤ 2 * (|a i| + 4 * er i))).card := by
    refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
    intro i hi
    rw [hg, Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases hq : (m : ℤ) ≤ 2 * (|a i| + 4 * er i)
    · exact Or.inl ⟨hi, hq⟩
    · exact Or.inr ⟨hi, hq⟩
  have hGsub : G ⊆ Ls := by
    rw [hg]
    exact Finset.filter_subset _ _
  have hGgood : ∀ i ∈ G, (m : ℤ) ≤ 2 * (|a i| + 4 * er i) := by
    intro i hi
    rw [hg] at hi
    exact (Finset.mem_filter.1 hi).2
  have hdis : Disjoint G Us := Finset.disjoint_of_subset_left hGsub hLU
  have hsum : (m : ℤ) ^ 2 * G.card + 4 * (m : ℤ) ^ 2 * Us.card ≤ 4 * (m : ℤ) ^ 2 + 16 * m * e := by
    calc (m : ℤ) ^ 2 * G.card + 4 * (m : ℤ) ^ 2 * Us.card
        = ∑ _i ∈ G, (m : ℤ) ^ 2 + ∑ _i ∈ Us, 4 * (m : ℤ) ^ 2 := by
          rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
          ring
      _ ≤ ∑ i ∈ G, (4 * a i ^ 2 + 16 * (m : ℤ) * er i) + ∑ i ∈ Us, (4 * a i ^ 2 + 16 * (m : ℤ) * er i) :=
          (add_le_add (Finset.sum_le_sum (fun i hi => hgood i (hGgood i hi)))
            (Finset.sum_le_sum (fun i hi => hUw i hi)))
      _ = ∑ i ∈ G ∪ Us, (4 * a i ^ 2 + 16 * (m : ℤ) * er i) := (Finset.sum_union hdis).symm
      _ ≤ ∑ i : Fin n, (4 * a i ^ 2 + 16 * (m : ℤ) * er i) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hw0 i)
      _ ≤ 4 * (m : ℤ) ^ 2 + 16 * m * e := hwtot
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · subst h0
    simp
  · have hmp : (0 : ℤ) < m := by exact_mod_cast hpos
    have e1 : (m : ℤ) * ((m : ℤ) * G.card + 4 * m * Us.card) = (m : ℤ) ^ 2 * G.card + 4 * (m : ℤ) ^ 2 * Us.card := by
      ring
    have e2 : (m : ℤ) * (4 * m + 16 * e) = 4 * (m : ℤ) ^ 2 + 16 * m * e := by ring
    have h3 : (m : ℤ) * G.card + 4 * m * Us.card ≤ 4 * m + 16 * e := by
      refine le_of_mul_le_mul_left ?_ hmp
      rw [e1, e2]
      exact hsum
    have hN : m * G.card + 4 * m * Us.card ≤ 4 * m + 16 * e := by exact_mod_cast h3
    have hL : Ls.card ≤ G.card + Sl.card := by omega
    have hL2 := Nat.mul_le_mul_left m hL
    nlinarith

theorem err_sum (n m : ℕ) (F T : Fin n → Fin m → Bool) :
    ((Finset.univ : Finset (Fin n × Fin m)).filter (fun z => T z.1 z.2 ≠ F z.1 z.2)).card =
      ∑ x : Fin m, ((Finset.univ : Finset (Fin n)).filter (fun u => T u x ≠ F u x)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun z : Fin n × Fin m => z.2)
    (t := (Finset.univ : Finset (Fin m))) (fun z _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  refine Finset.card_bij' (fun z _ => z.1) (fun u _ => (u, x)) ?_ ?_ ?_ ?_
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    obtain ⟨h1, h2⟩ := hz
    subst h2
    exact h1
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact ⟨hu, trivial⟩
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    obtain ⟨h1, h2⟩ := hz
    subst h2
    rfl
  · intro u hu
    rfl

theorem clause3 (n m p : ℕ) (F T : Fin n → Fin m → Bool) (code : Fin m → Fin p → Bool)
    (S : Finset (Fin p))
    (h1 : ∀ x y : Fin m, (∀ i ∈ S, code x i = code y i) → ∀ u : Fin n, T u x = T u y)
    (δ : ℕ)
    (hδ : ∀ x y : Fin m, x ≠ y →
      δ ≤ ((Finset.univ : Finset (Fin n)).filter (fun u => F u x ≠ F u y)).card) :
    δ * m ≤ δ * 2 ^ S.card +
      2 * ((Finset.univ : Finset (Fin n × Fin m)).filter (fun z => T z.1 z.2 ≠ F z.1 z.2)).card := by
  classical
  rw [err_sum]
  set err : Fin m → ℕ := fun x => ((Finset.univ : Finset (Fin n)).filter (fun u => T u x ≠ F u x)).card
    with herr
  set Reps : Finset (Fin m) := Finset.univ.filter (fun x => ∀ y : Fin m,
    (∀ i ∈ S, code x i = code y i) → err x < err y ∨ (err x = err y ∧ x ≤ y)) with hReps
  have hcard : Reps.card ≤ 2 ^ S.card := by
    have h2 : Fintype.card (S → Bool) = 2 ^ S.card := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    rw [← h2, ← Finset.card_univ]
    refine Finset.card_le_card_of_injOn (fun x => fun i : S => code x i.1) (fun x _ => Finset.mem_univ _) ?_
    intro x hx y hy hxy
    have hx' := (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
    have hy' := (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).2
    have hk : ∀ i ∈ S, code x i = code y i := fun i hi => congrFun hxy ⟨i, hi⟩
    have a := hx' y hk
    have b := hy' x (fun i hi => (hk i hi).symm)
    rcases a with a | ⟨a1, a2⟩
    · rcases b with b | ⟨b1, b2⟩ <;> omega
    · rcases b with b | ⟨b1, b2⟩
      · omega
      · exact le_antisymm a2 b2
  have hpt : ∀ x : Fin m, x ∉ Reps → δ ≤ 2 * err x := by
    intro x hx
    have hx2 : ¬ ∀ y : Fin m, (∀ i ∈ S, code x i = code y i) →
        err x < err y ∨ (err x = err y ∧ x ≤ y) := by
      intro h
      exact hx (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    push Not at hx2
    obtain ⟨y, hk, hlt, himp⟩ := hx2
    have hne : x ≠ y := by
      intro hxy
      subst hxy
      exact absurd (himp rfl) (by simp)
    have hle : err y ≤ err x := by omega
    have hT := h1 x y hk
    have hsub : ((Finset.univ : Finset (Fin n)).filter (fun u => F u x ≠ F u y)) ⊆
        ((Finset.univ : Finset (Fin n)).filter (fun u => T u x ≠ F u x)) ∪
        ((Finset.univ : Finset (Fin n)).filter (fun u => T u y ≠ F u y)) := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hu ⊢
      by_contra hcon
      push Not at hcon
      exact hu (by rw [← hcon.1, ← hcon.2, hT u])
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hd := hδ x y hne
    have e1 : err x = ((Finset.univ : Finset (Fin n)).filter (fun u => T u x ≠ F u x)).card := rfl
    have e2 : err y = ((Finset.univ : Finset (Fin n)).filter (fun u => T u y ≠ F u y)).card := rfl
    omega
  have hsum : δ * (Finset.univ \ Reps).card ≤ ∑ x : Fin m, 2 * err x := by
    calc δ * (Finset.univ \ Reps).card = ∑ _x ∈ Finset.univ \ Reps, δ := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ Finset.univ \ Reps, 2 * err x :=
          Finset.sum_le_sum (fun x hx => hpt x (Finset.mem_sdiff.1 hx).2)
      _ ≤ ∑ x : Fin m, 2 * err x :=
          Finset.sum_le_sum_of_subset (Finset.sdiff_subset)
  have hm : (Finset.univ \ Reps).card + Reps.card = m := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  rw [← Finset.mul_sum] at hsum
  have h3 : δ * m = δ * (Finset.univ \ Reps).card + δ * Reps.card := by
    rw [← mul_add, hm]
  have h4 : δ * Reps.card ≤ δ * 2 ^ S.card := Nat.mul_le_mul_left _ hcard
  rw [h3, add_comm (δ * 2 ^ S.card)]
  exact Nat.add_le_add hsum h4

open T

def EU (n p : ℕ) (u : ℕ) (cw : Fin p → Bool) : ℕ → Bool :=
  fun j => if j < n then decide (j = u) else if h : j - n < p then cw ⟨j - n, h⟩ else false

def E0 (n p : ℕ) (cw : Fin p → Bool) : ℕ → Bool :=
  fun j => if j < n then false else if h : j - n < p then cw ⟨j - n, h⟩ else false

theorem env_eq (n p : ℕ) (u : Fin n) (cw : Fin p → Bool) (j : ℕ) :
    (List.ofFn (fun i : Fin n => decide (i = u)) ++ List.ofFn cw).getD j false = EU n p u.val cw j := by
  unfold EU
  simp only [List.getD_eq_getElem?_getD]
  by_cases hj : j < n
  · rw [List.getElem?_append_left (by simpa using hj), List.getElem?_ofFn]
    simp [hj, Fin.ext_iff]
  · rw [List.getElem?_append_right (by simpa using hj), List.getElem?_ofFn]
    simp only [List.length_ofFn]
    by_cases hq : j - n < p <;> simp [hj, hq]

theorem xor_ne (s a b : Bool) : (xor s a ≠ xor s b) ↔ a ≠ b := by
  cases s <;> cases a <;> cases b <;> simp

theorem core (n m p : ℕ) (F : Fin n → Fin m → Bool) (code : Fin m → Fin p → Bool)
    (C : PEqualNP.CircuitLowerBounds.Circuit)
    (hF : ∀ u v : Fin n, u ≠ v →
      2 * ((Finset.univ : Finset (Fin m)).filter (fun x => F u x ≠ F v x)).card = m)
    (hC : ∀ gate ∈ C.gates, gate.inputs.length ≤ 2) :
    ∃ S : Finset (Fin p),
      (∀ x y : Fin m, (∀ i ∈ S, code x i = code y i) → ∀ u : Fin n,
        C.eval (List.ofFn (fun i : Fin n => decide (i = u)) ++ List.ofFn (code x)) =
        C.eval (List.ofFn (fun i : Fin n => decide (i = u)) ++ List.ofFn (code y))) ∧
      m * (4 * n + S.card) ≤ m * (3 * C.gates.countP (fun gate => gate.inputs.length == 2) + 9) +
        16 * ((Finset.univ : Finset (Fin n × Fin m)).filter (fun z =>
          C.eval (List.ofFn (fun i : Fin n => decide (i = z.1)) ++ List.ofFn (code z.2)) ≠
            F z.1 z.2)).card := by
  classical
  obtain ⟨σ, hσc, hσe⟩ := conv (n + p) C hC
  generalize C.gates.countP (fun gate => gate.inputs.length == 2) = b at hσc ⊢
  have hT : ∀ (u : Fin n) (x : Fin m),
      C.eval (List.ofFn (fun i : Fin n => decide (i = u)) ++ List.ofFn (code x)) =
        evalS (EU n p u.val (code x)) σ := by
    intro u x
    rw [← hσe _ (by simp)]
    congr 1
    funext j
    exact env_eq n p u (code x) j
  obtain ⟨Tf, hTf⟩ : ∃ Tf : Fin n → Fin m → Bool, ∀ u x, Tf u x =
      C.eval (List.ofFn (fun i : Fin n => decide (i = u)) ++ List.ofFn (code x)) := ⟨_, fun _ _ => rfl⟩
  simp only [← hTf]
  have hT' : ∀ u x, Tf u x = evalS (EU n p u.val (code x)) σ := fun u x => (hTf u x).trans (hT u x)
  clear hT hTf hσe
  have hE2 : ∀ (i : ℕ) (y : Fin m) (k : ℕ), k ≠ i → EU n p i (code y) k = E0 n p (code y) k := by
    intro i y k hk
    unfold EU E0
    by_cases hkn : k < n <;> simp [hkn, hk]
  rcases σ with c | ⟨s, t⟩
  · refine ⟨∅, ?_, ?_⟩
    · intro x y _ u
      rw [hT', hT']
      rfl
    · have hA := stepA n m F Tf (fun _ => c) hF ∅ Finset.univ (Finset.disjoint_empty_left _) Unit
        (fun _ => ()) ∅ (by simp) (fun i _ x => by rw [hT']; rfl) (by simp)
      simp only [Finset.card_empty, Finset.card_univ, Fintype.card_fin, zero_add] at hA
      have h9 : m * 4 ≤ m * (3 * b + 9) := Nat.mul_le_mul_left _ (by omega)
      simp only [Finset.card_empty, add_zero]
      linarith
  · have hTt : ∀ u x, Tf u x = xor s (eval (EU n p u.val (code x)) t) := fun u x => by
      rw [hT']
      rfl
    have hbq : ((subs t).filter isG).card ≤ b :=
      (Finset.card_le_card (fun x hx =>
        subs_gates (Finset.mem_filter.1 hx).1 (Finset.mem_filter.1 hx).2)).trans hσc
    obtain ⟨S, hS⟩ : ∃ S : Finset (Fin p), S = Finset.univ.filter (fun j : Fin p => n + j.val ∈ leaves t) :=
      ⟨_, rfl⟩
    refine ⟨S, ?_, ?_⟩
    · intro x y hxy u
      rw [hTt, hTt]
      congr 1
      apply eval_congr
      intro k hk
      unfold EU
      by_cases hkn : k < n
      · simp [hkn]
      · by_cases hq : k - n < p
        · have hmem : (⟨k - n, hq⟩ : Fin p) ∈ S := by
            rw [hS]
            refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
            have : n + (k - n) = k := by omega
            simpa [this] using hk
          simp [hkn, hq, hxy _ hmem]
        · simp [hkn, hq]
    · obtain ⟨isRow, hRow⟩ : ∃ isRow : ℕ → Prop, ∀ j, isRow j ↔ j < n := ⟨_, fun _ => Iff.rfl⟩
      obtain ⟨isCode, hCode⟩ : ∃ isCode : ℕ → Prop, ∀ j, isCode j ↔ (n ≤ j ∧ j < n + p) :=
        ⟨_, fun _ => Iff.rfl⟩
      have hRC : ∀ i, isRow i → ¬ isCode i := by
        intro i hi hc
        have := (hRow i).1 hi
        have := (hCode i).1 hc
        omega
      have hE1 : ∀ (i : ℕ) (y y' : Fin m) (k : ℕ), ¬ isCode k →
          EU n p i (code y) k = EU n p i (code y') k := by
        intro i y y' k hk
        unfold EU
        by_cases hkn : k < n
        · simp [hkn]
        · have : ¬ (k - n < p) := by
            intro hq
            exact hk ((hCode k).2 ⟨by omega, by omega⟩)
          simp [hkn, this]
      have h01 : ∀ (y y' : Fin m) (k : ℕ), ¬ isCode k → E0 n p (code y) k = E0 n p (code y') k := by
        intro y y' k hk
        unfold E0
        by_cases hkn : k < n
        · simp [hkn]
        · have : ¬ (k - n < p) := by
            intro hq
            exact hk ((hCode k).2 ⟨by omega, by omega⟩)
          simp [hkn, this]
      obtain ⟨B, hB⟩ : ∃ B : Fin m → Bool, ∀ y, B y = xor s (eval (E0 n p (code y)) t) :=
        ⟨_, fun _ => rfl⟩
      have hTB : ∀ u x, (Tf u x ≠ B x) ↔
          (eval (EU n p u.val (code x)) t ≠ eval (E0 n p (code x)) t) := fun u x => by
        rw [hTt, hB]
        exact xor_ne _ _ _
      by_cases hG : isG t
      · obtain ⟨Ls, hLs⟩ : ∃ Ls : Finset (Fin n), Ls = Finset.univ.filter
            (fun u : Fin n => u.val ∈ leaves t ∧ rc t (leaf u.val) = 1) := ⟨_, rfl⟩
        obtain ⟨Us, hUs⟩ : ∃ Us : Finset (Fin n), Us = Finset.univ.filter
            (fun u : Fin n => u.val ∉ leaves t) := ⟨_, rfl⟩
        obtain ⟨Rs, hRs⟩ : ∃ Rs : Finset (Fin n), Rs = Finset.univ.filter
            (fun u : Fin n => u.val ∈ leaves t ∧ rc t (leaf u.val) ≠ 1) := ⟨_, rfl⟩
        have hn : n ≤ Ls.card + Us.card + Rs.card := by
          have hsub : (Finset.univ : Finset (Fin n)) ⊆ Ls ∪ Us ∪ Rs := by
            intro u _
            rw [hLs, hUs, hRs]
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases h1 : u.val ∈ leaves t <;> by_cases h2 : rc t (leaf u.val) = 1 <;> simp [h1, h2]
          have c1 := Finset.card_le_card hsub
          have c2 := Finset.card_union_le (Ls ∪ Us) Rs
          have c3 := Finset.card_union_le Ls Us
          rw [Finset.card_univ, Fintype.card_fin] at c1
          omega
        have hdisj : Disjoint Ls Us := by
          rw [Finset.disjoint_left]
          intro u h1 h2
          rw [hLs] at h1
          rw [hUs] at h2
          exact (Finset.mem_filter.1 h2).2 (Finset.mem_filter.1 h1).2.1
        have hdLR : Disjoint Ls Rs := by
          rw [Finset.disjoint_left]
          intro u h1 h2
          rw [hLs] at h1
          rw [hRs] at h2
          exact (Finset.mem_filter.1 h2).2.2 (Finset.mem_filter.1 h1).2.2
        have hcov : ∀ u : Fin n, u ∈ Ls → ∃ τ, τ ∈ slots t isCode ∧ τ ∈ subs t ∧
            u.val ∈ own t isRow isCode τ := by
          intro u hu
          rw [hLs] at hu
          obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hu
          obtain ⟨τ, q1, q2, q3⟩ := cover (isRow := isRow) (isCode := isCode)
            ((hRow _).2 u.isLt) h2 t (subs_self t) h1
          refine ⟨τ, ?_, q2, q3⟩
          rcases q1 with q | q
          · rw [q]
            unfold slots
            exact Finset.mem_insert_self _ _
          · exact q
        obtain ⟨slot, hslot⟩ : ∃ slot : Fin n → T ℕ, ∀ u ∈ Ls, slot u ∈ slots t isCode ∧
            slot u ∈ subs t ∧ u.val ∈ own t isRow isCode (slot u) := by
          refine ⟨fun u => if h : u ∈ Ls then Classical.choose (hcov u h) else t, ?_⟩
          intro u hu
          simp only [hu, dite_true]
          exact Classical.choose_spec (hcov u hu)
        have hU : ∀ i ∈ Us, ∀ x, Tf i x = B x := by
          intro i hi x
          rw [hUs] at hi
          have hni := (Finset.mem_filter.1 hi).2
          rw [hTt, hB]
          congr 1
          apply eval_congr
          intro k hk
          exact hE2 _ _ _ (fun q => hni (q ▸ hk))
        have hpair : ∀ i ∈ Ls, ∀ j ∈ Ls, i ≠ j → slot i = slot j →
            ((∀ x, ¬ (Tf i x ≠ B x ∧ Tf j x ≠ B x)) ∨ (∀ x, Tf i x ≠ B x → Tf j x ≠ B x) ∨
              (∀ x, Tf j x ≠ B x → Tf i x ≠ B x)) := by
          intro i hi j hj _ hs
          have hi' := hslot i hi
          have hj' := hslot j hj
          rw [← hs] at hj'
          have nci : ¬ isCode i.val := hRC _ ((hRow _).2 i.isLt)
          have ncj : ¬ isCode j.val := hRC _ ((hRow _).2 j.isLt)
          have := pair_nest (isRow := isRow) (isCode := isCode) hi'.2.1 (fun y => E0 n p (code y))
            (fun i y => EU n p i (code y)) i.val j.val hE2 hE1 h01 nci ncj hi'.2.2 hj'.2.2
          simp only [hTB]
          exact this
        have hA := stepA n m F Tf B hF Ls Us hdisj (T ℕ) slot (slots t isCode)
          (fun i hi => (hslot i hi).1) hU hpair
        have ca := count_a t isRow isCode hG hRC
        have cb := count_b t isCode
        have cc := count_c t isCode
        have sc := slots_card t isCode
        have hLw : Ls.card + 2 * Rs.card ≤ ∑ x ∈ subs t, lw t isRow x := by
          have e1 : ∑ u ∈ Ls, lw t isRow (leaf u.val) = Ls.card := by
            rw [Finset.card_eq_sum_ones]
            refine Finset.sum_congr rfl (fun u hu => ?_)
            rw [hLs] at hu
            have := (Finset.mem_filter.1 hu).2.2
            simp [lw, (hRow _).2 u.isLt, this]
          have e2 : ∑ u ∈ Rs, lw t isRow (leaf u.val) = 2 * Rs.card := by
            rw [Finset.card_eq_sum_ones, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun u hu => ?_)
            rw [hRs] at hu
            have := (Finset.mem_filter.1 hu).2.2
            simp [lw, (hRow _).2 u.isLt, this]
          have e3 := Finset.sum_union hdLR (f := fun u : Fin n => lw t isRow (leaf u.val))
          have e4 : ∑ x ∈ (Ls ∪ Rs).image (fun u : Fin n => (leaf u.val : T ℕ)), lw t isRow x =
              ∑ u ∈ Ls ∪ Rs, lw t isRow (leaf u.val) := by
            rw [Finset.sum_image]
            intro a _ b _ h
            injection h with h
            exact Fin.ext h
          have e5 : ∑ x ∈ (Ls ∪ Rs).image (fun u : Fin n => (leaf u.val : T ℕ)), lw t isRow x ≤
              ∑ x ∈ subs t, lw t isRow x := by
            refine Finset.sum_le_sum_of_subset ?_
            intro x hx
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
            apply leaf_subs
            rw [hLs, hRs] at hu
            rcases Finset.mem_union.1 hu with h | h
            · exact (Finset.mem_filter.1 h).2.1
            · exact (Finset.mem_filter.1 h).2.1
          omega
        have hP : S.card ≤ ((subs t).filter (cleaf isCode)).card := by
          refine Finset.card_le_card_of_injOn (fun j : Fin p => (leaf (n + j.val) : T ℕ)) ?_ ?_
          · intro j hj
            rw [hS] at hj
            refine Finset.mem_filter.2 ⟨leaf_subs _ _ (Finset.mem_filter.1 hj).2, ?_⟩
            exact (hCode _).2 ⟨by omega, by have := j.isLt; omega⟩
          · intro a _ b _ h
            simp only at h
            injection h with h
            exact Fin.ext (by omega)
        have hcount : 3 * Ls.card + 4 * Rs.card + S.card + (slots t isCode).card + 4 ≤ 3 * b + 9 := by
          omega
        have h3 := Nat.mul_le_mul_left m hcount
        have h4 := Nat.mul_le_mul_left m
          (show 4 * n + S.card ≤ 4 * (Ls.card + Us.card + Rs.card) + S.card by omega)
        nlinarith [hA, h3, h4]
      · cases t with
        | bin f a b => exact absurd trivial hG
        | leaf j0 =>
          obtain ⟨Us, hUs⟩ : ∃ Us : Finset (Fin n), Us = Finset.univ.filter
              (fun u : Fin n => u.val ≠ j0) := ⟨_, rfl⟩
          have hU : ∀ i ∈ Us, ∀ x, Tf i x = B x := by
            intro i hi x
            rw [hUs] at hi
            have hni := (Finset.mem_filter.1 hi).2
            rw [hTt, hB]
            simp only [eval]
            rw [hE2 _ _ _ (fun q => hni q.symm)]
          have hA := stepA n m F Tf B hF ∅ Us (Finset.disjoint_empty_left _) Unit
            (fun _ => ()) ∅ (by simp) hU (by simp)
          simp only [Finset.card_empty, zero_add] at hA
          have hn : n ≤ Us.card + 1 := by
            have hsub : (Finset.univ : Finset (Fin n)) ⊆
                Us ∪ Finset.univ.filter (fun u : Fin n => u.val = j0) := by
              intro u _
              rw [hUs]
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases h1 : u.val = j0 <;> simp [h1]
            have c1 := Finset.card_le_card hsub
            have c2 := Finset.card_union_le Us (Finset.univ.filter (fun u : Fin n => u.val = j0))
            have c3 : (Finset.univ.filter (fun u : Fin n => u.val = j0)).card ≤ 1 := by
              refine Finset.card_le_one.2 (fun a ha b hb => ?_)
              have h1 := (Finset.mem_filter.1 ha).2
              have h2 := (Finset.mem_filter.1 hb).2
              exact Fin.ext (by omega)
            rw [Finset.card_univ, Fintype.card_fin] at c1
            omega
          have hS1 : S.card ≤ 1 := by
            refine Finset.card_le_one.2 (fun a ha b hb => ?_)
            rw [hS] at ha hb
            have h1 := (Finset.mem_filter.1 ha).2
            have h2 := (Finset.mem_filter.1 hb).2
            simp only [leaves, Finset.mem_singleton] at h1 h2
            exact Fin.ext (by omega)
          have h3 := Nat.mul_le_mul_left m (show 4 * n + S.card ≤ 4 * Us.card + 5 by omega)
          have h4 := Nat.mul_le_mul_left m (show 4 + 5 ≤ 3 * b + 9 by omega)
          nlinarith [hA, h3, h4]

end PEqualNP.Outside.L_meta_25805

theorem PEqualNP.Outside.L_meta_25805 :
∀ (n m p : ℕ) (F : Fin n → Fin m → Bool) (code : Fin m → Fin p → Bool)
    (C : PEqualNP.CircuitLowerBounds.Circuit), 4 ≤ n → 0 < m →
    (∀ u v : Fin n, u ≠ v →
      2*((Finset.univ : Finset (Fin m)).filter (fun x => F u x ≠ F v x)).card = m) →
    (∀ gate ∈ C.gates, gate.inputs.length ≤ 2) →
    let T := fun (u : Fin n) (x : Fin m) =>
      C.eval (List.ofFn (fun i : Fin n => decide (i = u)) ++ List.ofFn (code x))
    let e := ((Finset.univ : Finset (Fin n × Fin m)).filter (fun z => T z.1 z.2 ≠ F z.1 z.2)).card
    let b := C.gates.countP (fun gate => gate.inputs.length == 2)
    16*e ≤ n*m →
    ∃ S : Finset (Fin p),
      (∀ x y : Fin m, (∀ i ∈ S, code x i = code y i) → ∀ u : Fin n, T u x = T u y) ∧
      m*(4*n+S.card) ≤ m*(3*b+12)+32*e ∧
      ∀ δ : ℕ, 0 < δ →
        (∀ x y : Fin m, x ≠ y →
          δ ≤ ((Finset.univ : Finset (Fin n)).filter (fun u => F u x ≠ F u y)).card) →
        δ*m ≤ δ*2^S.card+2*e := by
  intro n m p F code C _ _ hF hC T e b _
  obtain ⟨S, h1, h2⟩ := PEqualNP.Outside.L_meta_25805.core n m p F code C hF hC
  refine ⟨S, h1, ?_, ?_⟩
  · have h3 : m * (3 * b + 9) ≤ m * (3 * b + 12) := Nat.mul_le_mul_left _ (by omega)
    have h2' : m * (4 * n + S.card) ≤ m * (3 * b + 9) + 16 * e := h2
    linarith
  · intro δ _ hcol
    exact PEqualNP.Outside.L_meta_25805.clause3 n m p F T code S h1 δ hcol
