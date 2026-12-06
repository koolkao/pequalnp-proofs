import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2045_aux

variable {m a n : ℕ}

def fiber (f : Fin n → Fin m) (i : Fin m) := Finset.univ.filter (fun j => f j = i)

def erased (t : Fin n → Option (Fin a)) := Finset.univ.filter (fun j => (t j).isNone)

def errors (f : Fin n → Fin m) (x : Fin m → Fin a) (t : Fin n → Option (Fin a)) :=
  Finset.univ.filter (fun j => (t j).isSome ∧ t j ≠ some (x (f j)))

theorem overlap (f : Fin n → Fin m) (i : Fin m) (x y : Fin m → Fin a)
    (heq : ∀ l, l ≠ i → x l = y l) (b c z : ℕ) (h : (fiber f i).card ≤ b+c+z) :
    ∃ t, (erased t).card ≤ z ∧ (errors f x t).card ≤ b ∧ (errors f y t).card ≤ c := by
  let F := fiber f i
  obtain ⟨P,hP,p⟩ := Finset.exists_subset_card_eq (s := F) (min_le_right z F.card)
  obtain ⟨Q,hQ,q⟩ := Finset.exists_subset_card_eq (s := F \ P) (min_le_right b (F \ P).card)
  let t (j : Fin n) := if j ∈ P then none else if j ∈ Q then some (y (f j)) else some (x (f j))
  refine ⟨t,?_,?_,?_⟩
  · have H : erased t ⊆ P := by
      intro j hj
      by_contra hn
      by_cases hq : j ∈ Q <;> simp [erased,t,hn,hq] at hj
    have := Finset.card_le_card H
    omega
  · have H : errors f x t ⊆ Q := by
      intro j hj
      by_contra hn
      by_cases hp : j ∈ P <;> simp [errors,t,hn,hp] at hj
    have := Finset.card_le_card H
    omega
  · have H : errors f y t ⊆ (F \ P) \ Q := by
      intro j hj
      by_cases hp : j ∈ P
      · simp [errors,t,hp] at hj
      by_cases hq : j ∈ Q
      · simp [errors,t,hp,hq] at hj
      have hn : x (f j) ≠ y (f j) := by simpa [errors,t,hp,hq] using hj
      have eq : f j = i := by by_contra ne; exact hn (heq _ ne)
      simpa [F,fiber,hp,hq] using eq
    have hh := Finset.card_le_card H
    rw [Finset.card_sdiff_of_subset hQ, Finset.card_sdiff_of_subset hP, q,
      Finset.card_sdiff_of_subset hP,p] at hh
    change F.card ≤ _ at h
    omega

theorem coverage (f : Fin n → Fin m) (i : Fin m) (x y : Fin m → Fin a)
    (ne : x i ≠ y i) (t : Fin n → Option (Fin a)) :
    (fiber f i).card ≤ (erased t).card + (errors f x t).card + (errors f y t).card := by
  have sub : fiber f i ⊆ erased t ∪ errors f x t ∪ errors f y t := by
    intro j hj
    have eq : f j = i := (Finset.mem_filter.mp hj).2
    cases hv : t j with
    | none => simp [erased,hv]
    | some v =>
      by_cases h : v = x i
      · have H : v ≠ y i := h ▸ ne
        simp [errors,hv,eq,H]
      · simp [errors,hv,eq,h]
  have h₁ := Finset.card_le_card sub
  have h₂ := Finset.card_union_le (erased t ∪ errors f x t) (errors f y t)
  have h₃ := Finset.card_union_le (erased t) (errors f x t)
  omega

theorem schedule (hm : 0 < m) (w : Fin m → ℕ) (h : ∑ i, w i ≤ n) :
    ∃ f : Fin n → Fin m, ∀ i, w i ≤ (fiber f i).card := by
  classical
  let G := (i : Fin m) × Fin (w i)
  have hcard : Fintype.card G ≤ n := by simpa [G, Fintype.card_sigma] using h
  let emb : G ↪ Fin n := (Fintype.equivFin G).toEmbedding.trans (Fin.castLEEmb hcard)
  let f (j : Fin n) := if H : ∃ x, emb x = j then (Classical.choose H).1 else ⟨0,hm⟩
  have fe (x : G) : f (emb x) = x.1 := by
    dsimp only [f]
    split
    next h => exact congrArg Sigma.fst (emb.injective (Classical.choose_spec h))
    next h => exact (h ⟨x,rfl⟩).elim
  refine ⟨f,fun i => ?_⟩
  have H := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin (w i))))
    (t := fiber f i) (fun j => emb ⟨i,j⟩) (by
      intro j _
      simp [fiber, fe (⟨i,j⟩ : G)]) (by
      intro j _ l _ eq
      exact eq_of_heq (Sigma.mk.inj (emb.injective eq)).2)
  simpa using H


theorem recover (hm : 0 < m) (top runner : Fin m → Fin a) (past : (Fin m → Fin a) → ℕ)
    (gap : Fin m → ℕ) (e z : ℕ) (hne : ∀ i, top i ≠ runner i) (ht : past top ≤ e)
    (hmin : ∀ x, past top ≤ past x)
    (halt : ∀ x i, x i ≠ top i → past top + gap i ≤ past x)
    (hup : ∀ i, past (Function.update top i (runner i)) = past top + gap i) :
    (∃ (f : Fin n → Fin m) (g : (Fin n → Option (Fin a)) → (Fin m → Fin a)),
      ∀ x t, (erased t).card ≤ z → past x + (errors f x t).card ≤ e → g t = x) ↔
    ∑ i, (if gap i ≤ e-past top then 2*(e-past top)+z+1-gap i else 0) ≤ n := by
  classical
  let E := e-past top
  let w (i : Fin m) := if gap i ≤ E then 2*E+z+1-gap i else 0
  change _ ↔ ∑ i, w i ≤ n
  constructor
  · rintro ⟨f,g,hg⟩
    have site (i) : w i ≤ (fiber f i).card := by
      by_cases hi : gap i ≤ E
      · dsimp only [w]
        simp only [hi, ↓reduceIte]
        by_contra! fail
        let y := Function.update top i (runner i)
        have hfi : (fiber f i).card ≤ E+(E-gap i)+z := by omega
        obtain ⟨t,hz,hx,hy⟩ := overlap f i top y (by
          intro j hj
          simp [y,hj]) E (E-gap i) z hfi
        have h₁ : g t = top := hg top t hz (by dsimp [E] at hx; omega)
        have h₂ : g t = y := hg y t hz (by
          have H : past y = past top + gap i := hup i
          dsimp [E] at hi hy
          omega)
        exact hne i (by simpa [y] using congrFun (h₁.symm.trans h₂) i)
      · simp [w,hi]
    calc
      ∑ i, w i ≤ ∑ i, (fiber f i).card := Finset.sum_le_sum fun i _ => site i
      _ = n := by simp [fiber, Finset.sum_card_fiberwise_eq_card_filter]
  · intro budget
    obtain ⟨f,hf⟩ := schedule hm w budget
    let ok (t : Fin n → Option (Fin a)) (x : Fin m → Fin a) :=
      (erased t).card ≤ z ∧ past x + (errors f x t).card ≤ e
    have uniq (t) (x y) (hx : ok t x) (hy : ok t y) : x = y := by
      funext i
      by_contra ne
      have cover := coverage f i x y ne t
      obtain ⟨hz,X⟩ := hx
      obtain ⟨_,Y⟩ := hy
      have h₁ := hmin x
      have h₂ := hmin y
      have H : past top + gap i ≤ past x ∨ past top + gap i ≤ past y := by
        by_cases h : x i = top i
        · exact Or.inr (halt y i (fun eq => ne (h.trans eq.symm)))
        · exact Or.inl (halt x i h)
      have small : gap i ≤ E := by dsimp [E]; omega
      have cost := hf i
      simp only [w, small, ↓reduceIte] at cost
      dsimp [E] at cost
      omega
    let g (t : Fin n → Option (Fin a)) := if H : ∃ x, ok t x then Classical.choose H else top
    refine ⟨f,g,fun x t hz hx => ?_⟩
    have H : ∃ x, ok t x := ⟨x,hz,hx⟩
    dsimp only [g]
    simp only [H, ↓reduceDIte]
    exact uniq _ _ _ (Classical.choose_spec H) ⟨hz,hx⟩

end PEqualNP.Outside.L_lib_2045_aux

theorem PEqualNP.Outside.L_lib_2045 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ m a n e z : Nat, 0 < m → 2 ≤ a →
let I := Fin m
let V := Fin a
let Word := I → V
let Seen := Fin n → Option V
∀ (c : I → V → Nat) (top runner : Word),
(∀ i, top i ≠ runner i ∧ (∀ v, c i v ≤ c i (top i)) ∧
  ∀ v, v ≠ top i → c i v ≤ c i (runner i)) →
let past := fun x : Word => Finset.univ.sum (fun i : I => Finset.univ.sum (c i) - c i (x i))
past top ≤ e →
let E := e-past top
let gap := fun i => c i (top i)-c i (runner i)
(∃ (f : Fin n → I) (g : Seen → Word), ∀ x t,
  ((Finset.univ : Finset (Fin n)).filter (fun j => (t j).isNone)).card ≤ z →
  past x + ((Finset.univ : Finset (Fin n)).filter (fun j => (t j).isSome ∧ t j ≠ some (x (f j)))).card ≤ e →
  g t = x) ↔
Finset.univ.sum (fun i : I => if gap i ≤ E then 2*E+z+1-gap i else 0) ≤ n := by
  dsimp only
  intro m a n e z hm ha c top runner hc
  let total (i : Fin m) := ∑ v, c i v
  let past (x : Fin m → Fin a) := ∑ i, (total i - c i (x i))
  let gap (i : Fin m) := c i (top i) - c i (runner i)
  intro ht
  have hi (i) (v) : c i v ≤ total i :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (c i j)) (Finset.mem_univ v)
  have decomp (x) : past x = past top + ∑ i, (c i (top i) - c i (x i)) := by
    dsimp only [past]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have := hi i (top i)
    have := (hc i).2.1 (x i)
    omega
  have hmin (x) : past top ≤ past x := by rw [decomp x]; omega
  have halt (x) (i) (ne : x i ≠ top i) : past top + gap i ≤ past x := by
    rw [decomp x]
    have H := Finset.single_le_sum (s := Finset.univ)
      (f := fun j => c j (top j)-c j (x j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have := (hc i).2.2 _ ne
    dsimp [gap]
    omega
  have hup (i) : past (Function.update top i (runner i)) = past top + gap i := by
    rw [decomp, Finset.sum_eq_single i]
    · simp [gap]
    · intro j _ hji
      simp [Function.update_of_ne hji]
    · simp
  convert! PEqualNP.Outside.L_lib_2045_aux.recover (n := n) hm top runner past gap e z (fun i => (hc i).1) ht hmin halt hup using 1 <;> congr! <;> ext <;> simp [PEqualNP.Outside.L_lib_2045_aux.erased, PEqualNP.Outside.L_lib_2045_aux.errors]
