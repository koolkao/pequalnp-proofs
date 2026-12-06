import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2006_aux

variable {k : Nat} [DecidableEq (Fin k)] [DecidableEq (Finset (Fin k))]

def agree (x y u v : Finset (Fin k)) : Prop := ∀ i,
  ((i ∈ x ↔ i ∈ u) ∧ (i ∈ y ↔ i ∈ v)) ∨ ((i ∈ x ↔ i ∈ v) ∧ (i ∈ y ↔ i ∈ u))

omit [DecidableEq (Finset (Fin k))] in
theorem unions {x y u v : Finset (Fin k)} : agree x y u v ↔ x ∩ y = u ∩ v ∧ x ∪ y = u ∪ v := by
  simp only [agree, Finset.ext_iff, Finset.mem_inter, Finset.mem_union]
  constructor
  · intro h
    constructor <;> intro i <;> specialize h i <;> tauto
  · rintro ⟨h,h'⟩ i
    specialize h i
    specialize h' i
    tauto

theorem marginals {x y u v : Finset (Fin k)} (hxy : x ≠ y) (huv : u ≠ v) :
    agree x y u v ↔ ∀ i : Fin k,
      (({x,y} : Finset _).filter (fun w => i ∈ w)).card =
      (({u,v} : Finset _).filter (fun w => i ∈ w)).card := by
  classical
  unfold agree
  apply forall_congr'
  intro i
  by_cases hx : i ∈ x <;> by_cases hy : i ∈ y <;> by_cases hu : i ∈ u <;> by_cases hv : i ∈ v <;>
    simp [Finset.filter_insert,Finset.filter_singleton, *]

omit [DecidableEq (Finset (Fin k))] in
theorem restricts {x y u v : Finset (Fin k)} (h : agree x y u v) (s : Finset (Fin k)) :
    agree (x ∩ s) (y ∩ s) (u ∩ s) (v ∩ s) := by
  intro i
  specialize h i
  simp only [Finset.mem_inter]
  tauto

omit [DecidableEq (Finset (Fin k))] in
theorem residual {x y u v : Finset (Fin k)} (h : agree x y u v) (hxu : x = u) : y = v := by
  subst u
  ext i
  specialize h i
  tauto

omit [DecidableEq (Fin k)] [DecidableEq (Finset (Fin k))] in
theorem switch {x y u v : Finset (Fin k)} (h : agree x y u v) : agree x y v u := by
  intro i
  exact (h i).symm

theorem distincts {x y u v : Finset (Fin k)} (h : agree x y u v)
    (hn : ({x,y} : Finset _) ≠ {u,v}) :
    x ≠ u ∧ x ≠ v ∧ y ≠ u ∧ y ≠ v ∧ x ≠ y ∧ u ≠ v := by
  have f : x ≠ u := by
    intro e
    exact hn (by rw [residual h e,e])
  have g : x ≠ v := by
    intro e
    exact hn (by rw [residual (switch h) e,e,Finset.pair_comm])
  have hh : y ≠ u := by
    intro e
    apply g
    ext i
    have m := h i
    rw [e] at m
    tauto
  have ll : y ≠ v := by
    intro e
    apply f
    ext i
    have m := h i
    rw [e] at m
    tauto
  refine ⟨f,g,hh,ll,?_,?_⟩
  · intro e
    apply f
    ext i
    have m := h i
    rw [← e] at m
    tauto
  · intro e
    apply f
    ext i
    have m := h i
    rw [← e] at m
    tauto

theorem witness {x y u v : Finset (Fin k)} (h : agree x y u v)
    (hn : ({x,y} : Finset _) ≠ {u,v}) :
    ∃ i j : Fin k, i ≠ j ∧ ¬ (i ∈ x ↔ i ∈ u) ∧ ¬ (j ∈ x ↔ j ∈ v) := by
  obtain ⟨f,g,_⟩ := distincts h hn
  simp only [ne_eq, Finset.ext_iff] at f g
  push Not at f g
  obtain ⟨i,hi⟩ := f
  obtain ⟨j,hj⟩ := g
  exact ⟨i,j,by rintro rfl; have m := h i; tauto, by tauto, by tauto⟩

noncomputable def cost (P : Finset (Finset (Fin k))) (s x y u v : Finset (Fin k)) : Nat :=
  (P.filter (fun a => ¬ ((x ∩ s = a ∨ y ∩ s = a) ↔ (u ∩ s = a ∨ v ∩ s = a)))).card

theorem cost_eq {x y u v s : Finset (Fin k)} (P : Finset (Finset (Fin k))) (h : agree x y u v)
    (hn : ({x ∩ s,y ∩ s} : Finset _) ≠ {u ∩ s,v ∩ s}) :
    cost P s x y u v = (P ∩ {x ∩ s,y ∩ s,u ∩ s,v ∩ s}).card := by
  obtain ⟨_,_,_,_,_,_⟩ := distincts (restricts h s) hn
  unfold cost
  congr 1
  ext a
  simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_insert,Finset.mem_singleton]
  grind

theorem cost_zero {x y u v s : Finset (Fin k)} (P : Finset (Finset (Fin k)))
    (he : ({x ∩ s,y ∩ s} : Finset _) = {u ∩ s,v ∩ s}) : cost P s x y u v = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro a _
  have m := Finset.ext_iff.mp he a
  simp only [Finset.mem_insert, Finset.mem_singleton] at m
  grind

theorem solve (t : Nat) (B : Finset (Finset (Fin k))) (P : Finset (Fin k) → Finset (Finset (Fin k)))
    (uniqueB : ∀ i j : Fin k, i ≠ j → ∃! s, s ∈ B ∧ i ∈ s ∧ j ∈ s) :
    (∀ x y u v, x ≠ y → u ≠ v → ({x,y} : Finset _) ≠ {u,v} → agree x y u v →
      t ≤ ∑ s ∈ B, cost (P s) s x y u v) ↔
      ∀ s ∈ B, ∀ x ∈ s.powerset, ∀ y ∈ s.powerset, ∀ u ∈ s.powerset, ∀ v ∈ s.powerset,
        x ≠ y → u ≠ v → ({x,y} : Finset _) ≠ {u,v} → x ∩ y = u ∩ v → x ∪ y = u ∪ v →
        t ≤ ((P s) ∩ {x,y,u,v}).card := by
  classical
  constructor
  · intro global s hs x hx y hy u hu v hv hxy huv hn hcap hcup
    have ha := unions.mpr ⟨hcap,hcup⟩
    have bound := global x y u v hxy huv hn ha
    have xsub := Finset.mem_powerset.mp hx
    have ysub := Finset.mem_powerset.mp hy
    have usub := Finset.mem_powerset.mp hu
    have vsub := Finset.mem_powerset.mp hv
    have zeroOther (b) (hb : b ∈ B) (hbs : b ≠ s) : cost (P b) b x y u v = 0 := by
      apply cost_zero
      by_contra h
      obtain ⟨i,j,ne,di,dj⟩ := witness (restricts ha b) h
      simp only [Finset.mem_inter] at di dj
      have ib : i ∈ b := by tauto
      have jb : j ∈ b := by tauto
      have is : i ∈ s := by by_cases H : i ∈ x; exact xsub H; exact usub (by tauto)
      have js : j ∈ s := by by_cases H : j ∈ x; exact xsub H; exact vsub (by tauto)
      exact hbs ((uniqueB i j ne).unique ⟨hb,ib,jb⟩ ⟨hs,is,js⟩)
    rw [Finset.sum_eq_single s (fun b hb hbs => zeroOther b hb hbs) (by simp [hs])] at bound
    have xx := Finset.inter_eq_left.mpr xsub
    have yy := Finset.inter_eq_left.mpr ysub
    have uu := Finset.inter_eq_left.mpr usub
    have vv := Finset.inter_eq_left.mpr vsub
    have eqs := cost_eq (P s) ha (s := s) (by simpa [xx,yy,uu,vv] using hn)
    rw [eqs] at bound
    simpa [xx,yy,uu,vv] using bound
  · intro localBound x y u v _ _ hn ha
    obtain ⟨i,j,ne,di,dj⟩ := witness ha hn
    obtain ⟨s,⟨hs,his,hjs⟩,_⟩ := uniqueB i j ne
    have bad : ({x ∩ s,y ∩ s} : Finset _) ≠ {u ∩ s,v ∩ s} := by
      intro he
      have hmem : x ∩ s ∈ ({u ∩ s,v ∩ s} : Finset _) := by rw [← he]; simp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
      rcases hmem with h|h
      · exact di (by simpa [his] using Finset.ext_iff.mp h i)
      · exact dj (by simpa [hjs] using Finset.ext_iff.mp h j)
    obtain ⟨_,_,_,_,xy,uv⟩ := distincts (restricts ha s) bad
    obtain ⟨cap,cup⟩ := unions.mp (restricts ha s)
    have lb := localBound s hs _ (Finset.mem_powerset.mpr Finset.inter_subset_right)
      _ (Finset.mem_powerset.mpr Finset.inter_subset_right) _ (Finset.mem_powerset.mpr Finset.inter_subset_right)
      _ (Finset.mem_powerset.mpr Finset.inter_subset_right) xy uv bad cap cup
    rw [← cost_eq (P s) ha bad] at lb
    exact lb.trans (Finset.single_le_sum (fun b _ => Nat.zero_le (cost (P b) b x y u v)) hs)

end PEqualNP.Outside.L_lib_2006_aux

theorem PEqualNP.Outside.L_lib_2006 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (k t : Nat),
  let W := Finset (Fin k)
  ∀ (B : Finset W) (P : W → Finset W),
    (∀ i j : Fin k, i ≠ j → ∃! s : W, s ∈ B ∧ i ∈ s ∧ j ∈ s) →
    (∀ s ∈ B, ∀ a ∈ P s, a ⊆ s) →
    let dist := fun (R T : Finset W) => B.sum (fun s =>
      ((P s).filter (fun a => ¬ ((∃ x ∈ R, x ∩ s = a) ↔
                                 ∃ y ∈ T, y ∩ s = a))).card)
    let marg := fun (R : Finset W) (i : Fin k) => (R.filter (fun x => i ∈ x)).card
    (∀ R T : Finset W, R.card = 2 → T.card = 2 → R ≠ T →
      (∀ i, marg R i = marg T i) → t ≤ dist R T) ↔
      ∀ s ∈ B, ∀ x ∈ s.powerset, ∀ y ∈ s.powerset,
        ∀ u ∈ s.powerset, ∀ v ∈ s.powerset, x ≠ y → u ≠ v →
          ({x,y} : Finset W) ≠ {u,v} → x ∩ y = u ∩ v → x ∪ y = u ∪ v →
          t ≤ ((P s) ∩ {x,y,u,v}).card := by
  classical
  intro k t W B P uniqueB _ dist marg
  let : DecidableEq (Fin k) := fun a b => Classical.propDecidable (a = b)
  let : DecidableEq W := fun a b => Classical.propDecidable (a = b)
  have main := PEqualNP.Outside.L_lib_2006_aux.solve t B P uniqueB
  refine Iff.trans ?_ main
  have mg (R : Finset W) (i : Fin k) : marg R i = (R.filter (fun w => i ∈ w)).card := by
    dsimp only [marg]
    congr 1
    ext w
    simp
  constructor
  · intro h x y u v xy uv ne ha
    have hm := (PEqualNP.Outside.L_lib_2006_aux.marginals xy uv).mp ha
    have b := h {x,y} {u,v} (by simp [xy]) (by simp [uv]) ne (by simpa only [mg] using hm)
    simpa [dist,PEqualNP.Outside.L_lib_2006_aux.cost] using b
  · intro h R T hR hT ne hm
    obtain ⟨x,y,xy,rfl⟩ := Finset.card_eq_two.mp hR
    obtain ⟨u,v,uv,rfl⟩ := Finset.card_eq_two.mp hT
    simp only [mg] at hm
    have b := h x y u v xy uv ne ((PEqualNP.Outside.L_lib_2006_aux.marginals xy uv).mpr hm)
    simpa [dist,PEqualNP.Outside.L_lib_2006_aux.cost] using b
