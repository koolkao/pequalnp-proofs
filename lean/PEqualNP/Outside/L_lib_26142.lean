import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26142

private def cls : List (List ℕ) := [[0, 3], [2, 5], [4, 7], [6, 9], [10, 13], [12, 15], [14, 17], [16, 19], [20, 23], [22, 25], [24, 27], [26, 29], [0, 10, 20], [8, 19, 21], [1, 18, 29], [9, 11, 28]]

private abbrev R := Fin 16
private abbrev V := Fin 15
private def len (r : R) := (cls.getD r.val []).length
private def lit (r : R) (p : ℕ) := (cls.getD r.val []).getD p 0
private def var (r : R) (p : ℕ) := lit r p / 2
private def sign (r : R) (p : ℕ) := lit r p % 2 == 1
private def Good (r : R) (a : ℕ → Bool) :=
  ∃ p : ℕ, p < len r ∧ ∃ q : ℕ, q < len r ∧ (a p != sign r p) ≠ (a q != sign r q)

private theorem valid : ∀ r : R, (len r = 2 ∨ len r = 3) ∧
    ∀ p : ℕ, p < len r → var r p < 15 ∧ ∀ q : ℕ, q < p → var r q ≠ var r p := by
  unfold len var lit cls
  decide

private theorem occurs : ∀ v : ℕ, v < 15 → ∃ i : ℕ, i < cls.length ∧
    ∃ p : ℕ, p < (cls.getD i []).length ∧ (cls.getD i []).getD p 0 / 2 = v := by
  unfold cls
  decide

private def repair (i : R) : ℕ := ([32766, 32764, 32760, 32752, 32735, 32671, 32543, 32287, 31743, 29695, 25599, 17407, 32767, 32736, 31775, 31744] : List ℕ).getD i.val 0

private theorem repairs : ∀ i j : R, j ≠ i → Good j (fun p => (repair i).testBit (var j p)) := by
  unfold Good repair var len sign lit cls
  decide


private abbrev K := Fin 3
private abbrev T := Fin 4
private def bin (k : K) (j : T) : R := ⟨4 * k.val + j.val, by omega⟩
private def term (r : T) : R := ⟨12 + r.val, by omega⟩
private def pol (r : T) (k : K) := sign (term r) k.val
private def side (r : T) (k : K) := decide (var (term r) k.val % 5 = 4)

private theorem bg : ∀ k j (a : ℕ → Bool), Good (bin k j) a ↔ a 0 = a 1 := by
  have cfg : ∀ k j, len (bin k j) = 2 ∧ sign (bin k j) 0 = false ∧ sign (bin k j) 1 = true := by decide
  intro k j a
  obtain ⟨hl,h0,h1⟩ := cfg k j
  constructor
  · rintro ⟨p,hp,q,hq,hn⟩
    rw [hl] at hp hq
    interval_cases p <;> interval_cases q <;> simp_all
  · intro e
    exact ⟨0, by omega, 1, by omega, by simp [h0,h1,e]⟩

private theorem tg (r : T) (a : ℕ → Bool) :
    Good (term r) a ↔ ∃ p q : K, (a p.val != pol r p) ≠ (a q.val != pol r q) := by
  have hl : ∀ s, len (term s) = 3 := by decide
  constructor
  · rintro ⟨p,hp,q,hq,hn⟩
    exact ⟨⟨p,by rwa [hl] at hp⟩,⟨q,by rwa [hl] at hq⟩,hn⟩
  · rintro ⟨p,q,h⟩
    exact ⟨p.val,by rw [hl]; exact p.isLt,q.val,by rw [hl]; exact q.isLt,h⟩

private theorem mismatch : ∀ a : K → Bool, ∃ r : T, ∀ p q : K,
    (a p != pol r p) = (a q != pol r q) := by decide

private theorem safeSide : ∀ r s : T, s ≠ r → ∀ a : K → Bool,
    (∀ k, side s k ≠ side r k → a k = pol r k) →
    ∃ p q : K, (a p != pol s p) ≠ (a q != pol s q) := by decide

private theorem splitRow (r : R) : (∃ k j, r = bin k j) ∨ ∃ s, r = term s := by
  revert r
  decide

private theorem bvar : ∀ k j, var (bin k j) 0 = 5*k.val+j.val ∧
    var (bin k j) 1 = 5*k.val+j.val+1 := by decide

private theorem tvar : ∀ r k, var (term r) k.val = 5*k.val + (if side r k then 4 else 0) := by decide

private theorem impossible (A : ℕ → Bool) (h : ∀ i : R, Good i (fun p => A (var i p))) : False := by
  have chain (k : K) (j : T) : A (5*k.val+j.val) = A (5*k.val+j.val+1) := by
    simpa only [(bvar k j).1,(bvar k j).2] using (bg k j _).1 (h _)
  have eq (k : K) : A (5*k.val) = A (5*k.val+4) :=
    (chain k 0).trans ((chain k 1).trans ((chain k 2).trans (chain k 3)))
  obtain ⟨r,hr⟩ := mismatch (fun k => A (5*k.val))
  obtain ⟨p,q,hpq⟩ := (tg r _).1 (h _)
  have e (k : K) : A (var (term r) k.val) = A (5*k.val) := by
    rw [tvar]
    split
    · exact (eq k).symm
    · rfl
  apply hpq
  simp only [e]
  exact hr p q
private theorem transfer {r : R} {a b : ℕ → Bool}
    (e : ∀ p, p < len r → a p = b p) (h : Good r a) : Good r b := by
  obtain ⟨p,hp,q,hq,hn⟩ := h
  exact ⟨p,hp,q,hq,by rwa [← e p hp, ← e q hq]⟩

private def Has {N : ℕ} (g : Fin N → R) (u : Fin N → ℕ → Fin N) (i x : Fin N) :=
  ∃ p, p < len (g i) ∧ u i p = x

private theorem merge {N : ℕ} (F : Finset (Fin N)) (l r : Fin N → Fin N)
    (ty : Fin N → K × Bool) (agree : ∀ i ∈ F, ty (l i) = ty (r i)) :
    ∃ z : Fin N → Fin N, (∀ x, ty (z x) = ty x) ∧
      (∀ i ∈ F, z (l i) = z (r i)) ∧
      (∀ A : Fin N → Bool, (∀ i ∈ F, A (l i) = A (r i)) → ∀ x, A (z x) = A x) ∧
      N ≤ (Finset.univ.image z).card + F.card := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    exact ⟨id,fun _ => rfl,by simp,fun _ _ _ => rfl,by simp⟩
  | @insert i F hi ih =>
    obtain ⟨z,ht,he,hA,hc⟩ := ih (fun j hj => agree j (Finset.mem_insert_of_mem hj))
    let b := z (r i)
    let a := z (l i)
    let m (x : Fin N) := if x = b then a else x
    refine ⟨m ∘ z,?_,?_,?_,?_⟩
    · intro x
      have hab : ty a = ty b := (ht _).trans ((agree _ (Finset.mem_insert_self ..)).trans (ht _).symm)
      simp only [Function.comp_apply,m]
      split <;> grind
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · change (if a = b then a else a) = (if b = b then a else b)
        simp
      · exact congrArg m (he j h)
    · intro A h x
      have hh := hA A (fun j hj => h j (Finset.mem_insert_of_mem hj))
      have hab : A a = A b := (hh _).trans ((h _ (Finset.mem_insert_self ..)).trans (hh _).symm)
      simp only [Function.comp_apply,m]
      split <;> grind
    · have sub : Finset.univ.image z ⊆ insert b (Finset.univ.image (m ∘ z)) := by
        intro x hx
        obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
        by_cases e : z y = b
        · exact Finset.mem_insert.mpr (Or.inl e)
        · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨y,Finset.mem_univ _,by simp [m,e]⟩)
      have h := (Finset.card_le_card sub).trans (Finset.card_insert_le ..)
      rw [Finset.card_insert_of_notMem hi]
      omega

private theorem other (k : K) : ∃ l : K, l ≠ k := by revert k; decide

private theorem four {N : ℕ} (s : Finset (Fin N)) (a : K → Fin N) (u : Fin N → K → Fin N)
    (slot : Fin N → K) (ha : ∀ k, slot (a k) = k) (hu : ∀ i ∈ s, ∀ k, slot (u i k) = k)
    (forced : ∀ D : Fin N → Bool, (∀ k, D (a k) = false) →
      ∃ i ∈ s, ∀ p q, D (u i p) = D (u i q))
    (np : ∀ i ∈ s, ¬ ∀ k, u i k = a k) (small : s.card ≤ 4) :
    s.card = 4 ∧ ∃ w : K → Fin N, ∀ i ∈ s, ∀ k, u i k = a k ∨ u i k = w k := by
  classical
  let free (x : Fin N) := decide (x ≠ a (slot x))
  have fa (k) : free (a k) = false := by simp [free,ha]
  have fu (i) (hi : i ∈ s) (k) : free (u i k) = decide (u i k ≠ a k) := by simp [free,hu i hi]
  obtain ⟨b,hb,mono⟩ := forced free fa
  have fb (k) : u b k ≠ a k := by
    intro h
    apply np b hb
    intro l
    have hh := mono l k
    simpa [fu b hb,h,fa] using hh
  have single (k : K) : ∃ i ∈ s, u i k ≠ a k ∧ ∀ l, l ≠ k → u i l = a l := by
    let D (x : Fin N) := free x && decide (slot x ≠ k)
    obtain ⟨i,hi,hm⟩ := forced D (by simp [D,fa])
    have hpin (l) (hl : l ≠ k) : u i l = a l := by
      simpa [D,fu i hi,hu i hi,hl] using hm l k
    refine ⟨i,hi,fun e => np i hi (fun l => ?_),hpin⟩
    by_cases h : l = k
    · simpa [h] using e
    · exact hpin l h
  choose j hj hn hp using single
  have inj : Function.Injective j := by
    intro k l h
    by_contra ne
    exact hn k (h ▸ hp l k ne)
  have bj (k) : b ≠ j k := by
    intro e
    obtain ⟨l,hl⟩ := other k
    exact fb l (e ▸ hp k l hl)
  let bag := insert b (Finset.univ.image j)
  have card : bag.card = 4 := by
    have nb : b ∉ Finset.univ.image j := by simpa using fun k => (bj k).symm
    simp [bag,nb,Finset.card_image_of_injective _ inj]
  have sub : bag ⊆ s := Finset.insert_subset hb (Finset.image_subset_iff.mpr (fun k _ => hj k))
  have eq : bag = s := Finset.eq_of_subset_of_card_le sub (by omega)
  have cover (i) (hi : i ∈ s) : i = b ∨ ∃ k, i = j k := by
    rw [← eq] at hi
    simpa [bag,eq_comm] using hi
  have same (k : K) : u (j k) k = u b k := by
    let D (x : Fin N) := free x && decide (x ≠ u b k)
    obtain ⟨i,hi,hm⟩ := forced D (by simp [D,fa])
    rcases cover i hi with rfl | ⟨l,rfl⟩
    · obtain ⟨l,hl⟩ := other k
      have ne : u i l ≠ u i k := fun e => hl (by simpa [hu i hi] using congrArg slot e)
      simpa [D,fu i hi,fb,ne] using hm l k
    · obtain ⟨p,hp'⟩ := other l
      have e : u (j l) l = u b k := by
        simpa [D,fu _ (hj l),hn,hp l p hp',fa] using hm l p
      have elk : l = k := by simpa only [hu _ (hj l),hu _ hb] using congrArg slot e
      cases elk
      exact e
  refine ⟨eq ▸ card, u b, ?_⟩
  intro i hi k
  rcases cover i hi with rfl | ⟨l,rfl⟩
  · exact Or.inr rfl
  · by_cases e : k = l
    · subst k
      exact Or.inr (same l)
    · exact Or.inl (hp l k e)

private theorem termInj : Function.Injective term := by
  intro r s h
  apply Fin.ext
  simpa [term] using congrArg Fin.val h

private theorem binInj {k l : K} {j t : T} (h : bin k j = bin l t) : k = l ∧ j = t := by
  have e := congrArg Fin.val h
  change 4*k.val+j.val=4*l.val+t.val at e
  exact ⟨Fin.ext (by omega),Fin.ext (by omega)⟩

private theorem apart (k j r) : bin k j ≠ term r := by
  intro h
  have e := congrArg Fin.val h
  change 4*k.val+j.val=12+r.val at e
  omega

private theorem forceCore {N : ℕ} (g : Fin N → R) (u : Fin N → ℕ → Fin N)
    (ts : T → Finset (Fin N)) (mt : ∀ i r, i ∈ ts r ↔ g i = term r)
    (F : Finset (Fin N)) (cut : K → T) (special : K → Fin N)
    (hr : ∀ k, g (special k) = bin k (cut k))
    (ord : ∀ i ∈ F, ∃ k j, g i = bin k j ∧ j ≠ cut k)
    (classify : ∀ i, i ∈ F ∨ (∃ k, i = special k) ∨ ∃ r, i ∈ ts r)
    (z : Fin N → Fin N) (ze : ∀ i ∈ F, z (u i 0) = z (u i 1))
    (anc : K → Bool → Fin N) (a0 : ∀ k, anc k false = z (u (special k) 0))
    (a1 : ∀ k, anc k true = z (u (special k) 1))
    (U : Fin N → K → Fin N) (uz : ∀ i k, U i k = z (u i k.val))
    (ty : Fin N → K × Bool) (ta : ∀ k b, ty (anc k b) = (k,b))
    (tu : ∀ i r, i ∈ ts r → ∀ k, ty (U i k) = (k,side r k))
    (bad : ∀ A : Fin N → Bool, ¬ ∀ i, Good (g i) (A ∘ u i))
    (r : T) (D : Fin N → Bool) (hd : ∀ k, D (anc k (side r k)) = false) :
    ∃ i ∈ ts r, ∀ p q, D (U i p) = D (U i q) := by
  have bg' (i k j) (e : g i = bin k j) (A : Fin N → Bool) :
      Good (g i) (A ∘ u i) ↔ A (u i 0) = A (u i 1) := by
    rw [e]
    exact bg k j _
  have tg' (i r) (hi : i ∈ ts r) (A : Fin N → Bool) :
      Good (g i) (A ∘ u i) ↔ ∃ p q : K, (A (u i p.val) != pol r p) ≠ (A (u i q.val) != pol r q) := by
    rw [(mt i r).mp hi]
    exact tg r _
  by_contra! hn
  let val (x : Fin N) := pol r (ty x).1 ^^ (if (ty x).2 = side r (ty x).1 then D x else false)
  let A (x : Fin N) := val (z x)
  apply bad A
  intro i
  rcases classify i with hi | ⟨k,rfl⟩ | ⟨s,hi⟩
  · obtain ⟨k,j,e,_⟩ := ord i hi
    exact (bg' i k j e A).2 (congrArg val (ze i hi))
  · apply (bg' _ k (cut k) (hr _) A).2
    change val (z (u (special k) 0)) = val (z (u (special k) 1))
    rw [← a0,← a1]
    have hh := hd k
    cases h : side r k <;> rw [h] at hh <;> simp [val,ta,h,hh]
  · apply (tg' i s hi A).2
    have av (k : K) : A (u i k.val) =
        (pol r k ^^ (if side s k = side r k then D (U i k) else false)) := by
      change val (z (u i k.val)) = _
      rw [← uz i k]
      simp [val,tu i s hi]
    by_cases e : s = r
    · subst s
      obtain ⟨p,q,ne⟩ := hn i hi
      refine ⟨p,q,?_⟩
      have xor (b c : Bool) : ((b ^^ c) != b) = c := by cases b <;> cases c <;> decide
      simpa only [av,ite_true,xor] using ne
    · apply safeSide r s e (fun k => A (u i k.val))
      intro k h
      simp [av,h]

private theorem capacityCore {N : ℕ} (g : Fin N → R) (u : Fin N → ℕ → Fin N)
    (ts : T → Finset (Fin N)) (mt : ∀ i r, i ∈ ts r ↔ g i = term r)
    (F : Finset (Fin N)) (cut : K → T) (special : K → Fin N)
    (hr : ∀ k, g (special k) = bin k (cut k))
    (ord : ∀ i ∈ F, ∃ k j, g i = bin k j ∧ j ≠ cut k)
    (classify : ∀ i, i ∈ F ∨ (∃ k, i = special k) ∨ ∃ r, i ∈ ts r)
    (z : Fin N → Fin N) (ze : ∀ i ∈ F, z (u i 0) = z (u i 1))
    (anc : K → Bool → Fin N) (a0 : ∀ k, anc k false = z (u (special k) 0))
    (a1 : ∀ k, anc k true = z (u (special k) 1))
    (U : Fin N → K → Fin N) (uz : ∀ i k, U i k = z (u i k.val))
    (bad : ∀ A : Fin N → Bool, ¬ ∀ i, Good (g i) (A ∘ u i))
    (minl : ∀ i, ∃ A : Fin N → Bool, ∀ j, j ≠ i → Good (g j) (A ∘ u j))
    (allx : ∀ x, ∃ i, Has g u i x)
    (zc : N ≤ (Finset.univ.image z).card + F.card)
    (D : Finset (Fin N)) (ha : ∀ k b, anc k b ∈ D)
    (hu : ∀ r i, i ∈ ts r → ∀ k, U i k ∈ D) : N ≤ F.card + D.card := by
  have bg' (i k j) (e : g i = bin k j) (A : Fin N → Bool) :
      Good (g i) (A ∘ u i) ↔ A (u i 0) = A (u i 1) := by
    rw [e]
    exact bg k j _
  suffices sub : Finset.univ.image z ⊆ D by have := Finset.card_le_card sub; omega
  intro y hy
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hy
  by_contra hn
  obtain ⟨i,p,hp,hx⟩ := allx x
  have spec (k) (p : ℕ) (hp : p < len (g (special k))) : z (u (special k) p) ∈ D := by
    have blen : ∀ k j, len (bin k j) = 2 := by decide
    rw [show g (special k) = _ from hr _,blen] at hp
    interval_cases p
    · exact a0 k ▸ ha k false
    · exact a1 k ▸ ha k true
  have termmem (r i) (hi : i ∈ ts r) (p) (hp : p < len (g i)) : z (u i p) ∈ D := by
    have tlen : ∀ r, len (term r) = 3 := by decide
    rw [(mt i r).mp hi,tlen] at hp
    exact uz i ⟨p,hp⟩ ▸ hu r i hi ⟨p,hp⟩
  have fi : i ∈ F := by
    rcases classify i with h | ⟨k,he⟩ | ⟨r,h⟩
    · exact h
    · subst i
      exact False.elim (hn (hx ▸ spec k p hp))
    · exact False.elim (hn (hx ▸ termmem r i h p hp))
  obtain ⟨k,j,eg,_⟩ := ord i fi
  have blen : ∀ k j, len (bin k j) = 2 := by decide
  rw [eg,blen] at hp
  have hit : z (u i 0) = z x := by
    interval_cases p
    · exact congrArg z hx
    · exact (ze i fi).trans (congrArg z hx)
  obtain ⟨A,hA⟩ := minl i
  let C (v : Fin N) := if z v = z x then false else A v
  apply bad C
  intro t
  by_cases h : t ∈ F
  · obtain ⟨a,b,e,_⟩ := ord t h
    apply (bg' t a b e C).2
    simp only [C,ze t h]
    split
    · rfl
    · rename_i off
      have ne : t ≠ i := fun he => off (he ▸ (ze i fi).symm.trans hit)
      exact (bg' t a b e A).1 (hA t ne)
  · apply transfer _ (hA t (fun he => h (he ▸ fi)))
    intro q hq
    have ins : z (u t q) ∈ D := by
      rcases classify t with ht | ⟨a,rfl⟩ | ⟨r,ht⟩
      · exact False.elim (h ht)
      · exact spec a q hq
      · exact termmem r t ht q hq
    have ne : z (u t q) ≠ z x := fun e => hn (e ▸ ins)
    simp [C,ne]

private theorem finishCore {N : ℕ} (g : Fin N → R) (u : Fin N → ℕ → Fin N)
    (ts : T → Finset (Fin N)) (mt : ∀ i r, i ∈ ts r ↔ g i = term r)
    (F : Finset (Fin N)) (cut : K → T) (special : K → Fin N)
    (hr : ∀ k, g (special k) = bin k (cut k))
    (ord : ∀ i ∈ F, ∃ k j, g i = bin k j ∧ j ≠ cut k)
    (z : Fin N → Fin N)
    (za : ∀ A : Fin N → Bool, (∀ i ∈ F, A (u i 0) = A (u i 1)) → ∀ x, A (z x) = A x)
    (anc : K → Bool → Fin N) (a0 : ∀ k, anc k false = z (u (special k) 0))
    (a1 : ∀ k, anc k true = z (u (special k) 1))
    (U : Fin N → K → Fin N) (uz : ∀ i k, U i k = z (u i k.val))
    (ty : Fin N → K × Bool) (ta : ∀ k b, ty (anc k b) = (k,b))
    (tu : ∀ i r, i ∈ ts r → ∀ k, ty (U i k) = (k,side r k))
    (minl : ∀ i, ∃ A : Fin N → Bool, ∀ j, j ≠ i → Good (g j) (A ∘ u j))
    (B : Finset (Fin N)) (count : F.card + 3 + B.card = N)
    (sumB : B.card = ∑ r, (ts r).card) (pos : ∀ r, 1 ≤ (ts r).card)
    (sizes : ∀ r, (ts r).card ≤ 4 ∧ ((ts r).card = 4 → B.card = 7 ∧ ∀ s, s ≠ r → (ts s).card = 1))
    (forced : ∀ r (D : Fin N → Bool), (∀ k, D (anc k (side r k)) = false) →
      ∃ i ∈ ts r, ∀ p q, D (U i p) = D (U i q))
    (cap : ∀ D : Finset (Fin N), (∀ k b, anc k b ∈ D) → (∀ r i, i ∈ ts r → ∀ k, U i k ∈ D) →
      N ≤ F.card + D.card) : False := by
  classical
  have bg' (i k j) (e : g i = bin k j) (A : Fin N → Bool) :
      Good (g i) (A ∘ u i) ↔ A (u i 0) = A (u i 1) := by
    rw [e]
    exact bg k j _
  have tg' (i r) (hi : i ∈ ts r) (A : Fin N → Bool) :
      Good (g i) (A ∘ u i) ↔ ∃ p q : K, (A (u i p.val) != pol r p) ≠ (A (u i q.val) != pol r q) := by
    rw [(mt i r).mp hi]
    exact tg r _
  let Pin (r : T) (i : Fin N) := ∀ k, U i k = anc k (side r k)
  have alt (r : T) : (∃ i ∈ ts r, Pin r i) ∨
      ((ts r).card = 4 ∧ ∃ w : K → Fin N, ∀ i ∈ ts r, ∀ k, U i k = anc k (side r k) ∨ U i k = w k) := by
    by_cases pin : ∃ i ∈ ts r, Pin r i
    · exact Or.inl pin
    · push Not at pin
      exact Or.inr (four (ts r) (fun k => anc k (side r k)) U (fun x => (ty x).1)
        (fun k => congrArg Prod.fst (ta k _)) (fun i hi k => congrArg Prod.fst (tu i r hi k))
        (forced r) pin (sizes r).1)
  let anchors := Finset.univ.image (fun x : K × Bool => anc x.1 x.2)
  have ma (k b) : anc k b ∈ anchors := Finset.mem_image.mpr ⟨(k,b),Finset.mem_univ _,rfl⟩
  have ac : anchors.card ≤ 6 := by
    exact Finset.card_image_le.trans (by decide)
  have capacity (D : Finset (Fin N)) (ha : anchors ⊆ D)
      (hu : ∀ r i, i ∈ ts r → ∀ k, U i k ∈ D) : N ≤ F.card + D.card := by
    exact cap D (fun k b => ha (ma k b)) hu
  by_cases pins : ∀ r, ∃ i ∈ ts r, Pin r i
  · choose t ht hp using pins
    have uniqueT (r i) (hi : i ∈ ts r) : i = t r := by
      by_contra ne
      obtain ⟨A,hh⟩ := minl i
      have gi := (mt i r).mp hi
      have outside (v) (k j) (e : g v = bin k j) : v ≠ i :=
        fun he => apart k j r (e.symm.trans (he ▸ gi))
      have az : ∀ x, A (z x) = A x := za A (by
        intro v hv
        obtain ⟨k,j,e,_⟩ := ord v hv
        exact (bg' v k j e A).1 (hh v (outside v k j e)))
      have equal (k : K) : A (anc k false) = A (anc k true) := by
        rw [a0,a1]
        rw [az,az]
        exact (bg' _ k _ (hr k) A).1 (hh _ (outside _ k _ (hr k)))
      obtain ⟨s,hs⟩ := mismatch (fun k => A (anc k false))
      have diff : t s ≠ i := by
        intro e
        have es := termInj (((mt _ s).mp (ht s)).symm.trans ((congrArg g e).trans gi))
        exact ne (es ▸ e.symm)
      obtain ⟨p,q,hpq⟩ := (tg' (t s) s (ht s) A).1 (hh _ diff)
      have val (k : K) : A (u (t s) k.val) = A (anc k false) := by
        rw [← az (u (t s) k.val)]
        rw [← uz]
        rw [hp s k]
        cases side s k
        · rfl
        · exact (equal k).symm
      exact hpq (by rw [val,val]; exact hs p q)
    have hc := capacity anchors (fun _ h => h) (by
      intro r i hi k
      rw [uniqueT r i hi,hp r k]
      exact ma ..)
    have h0 := pos 0
    have h1 := pos 1
    have h2 := pos 2
    have h3 := pos 3
    simp only [Fin.sum_univ_four] at sumB
    omega
  · push Not at pins
    obtain ⟨r,np⟩ := pins
    rcases alt r with ⟨i,hi,h⟩ | ⟨sz,w,hw⟩
    · exact np i hi h
    · obtain ⟨b7,rest⟩ := (sizes r).2 sz
      let D := anchors ∪ Finset.univ.image w
      have hcap := capacity D (Finset.subset_union_left) (by
        intro s i hi k
        by_cases he : s = r
        · subst s
          rcases hw i hi k with e | e
          · exact Finset.mem_union_left _ (e ▸ ma ..)
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,e.symm⟩)
        · rcases alt s with ⟨v,hv,pin⟩ | ⟨hs,_⟩
          · have eq := Finset.card_le_one.mp (Nat.le_of_eq (rest s he)) i hi v hv
            exact Finset.mem_union_left _ (eq ▸ pin k ▸ ma ..)
          · have := rest s he
            omega)
      have cd : D.card ≤ anchors.card + (Finset.univ.image w).card := Finset.card_union_le ..
      have cw : (Finset.univ.image w).card ≤ 3 := Finset.card_image_le.trans (by decide)
      omega

private theorem fourSizes (v : T → ℕ) (b : ℕ) (sumB : b = ∑ r, v r) (bsmall : b ≤ 7) (pos : ∀ r, 1 ≤ v r) (r : T) : v r ≤ 4 ∧ (v r = 4 →
      b = 7 ∧ ∀ s, s ≠ r → v s = 1) := by
    have h0 := pos 0
    have h1 := pos 1
    have h2 := pos 2
    have h3 := pos 3
    simp only [Fin.sum_univ_four] at sumB
    have en : ∀ x : T, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
    constructor
    · rcases en r with h|h|h|h <;> rw [h] <;> omega
    · intro he
      constructor
      · rcases en r with h|h|h|h <;> rw [h] at he <;> omega
      · intro s hs
        rcases en r with h|h|h|h <;> subst r <;> rcases en s with h|h|h|h <;> subst s <;> first | exact False.elim (hs rfl) | omega

set_option maxHeartbeats 600000 in
private theorem obstruction {N : ℕ} (g : Fin N → R) (u : Fin N → ℕ → Fin N) (lab : Fin N → V)
    (hl : ∀ i p, p < len (g i) → (lab (u i p)).val = var (g i) p)
    (allx : ∀ x, ∃ i, Has g u i x)
    (bad : ∀ A : Fin N → Bool, ¬ ∀ i, Good (g i) (A ∘ u i))
    (minl : ∀ i, ∃ A : Fin N → Bool, ∀ j, j ≠ i → Good (g j) (A ∘ u j))
    (bound : N ≤ 19) : False := by
  classical
  have sur : Function.Surjective g := by
    intro r
    by_contra! h
    exact bad (fun x => (repair r).testBit (lab x).val) (fun i =>
      transfer (fun p hp => by simp [hl i p hp]) (repairs r (g i) (h i)))
  choose rep hr using sur
  have inj : Function.Injective rep := fun x y h => (hr x).symm.trans ((congrArg g h).trans (hr y))
  let S := Finset.univ.image rep
  have cardS : S.card = 16 := by simp [S,Finset.card_image_of_injective _ inj]
  have exc : Sᶜ.card ≤ 3 := by rw [Finset.card_compl,cardS,Fintype.card_fin]; omega
  have cuts (k : K) : ∃ j : T, ∀ i, g i = bin k j → i = rep (bin k j) := by
    by_contra! hn
    choose a h1 h2 using hn
    have ai : Function.Injective a := fun p q h => (binInj ((h1 p).symm.trans ((congrArg g h).trans (h1 q)))).2
    have sub : Finset.univ.image a ⊆ Sᶜ := by
      intro i hi
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
      apply Finset.mem_compl.mpr
      rintro h
      obtain ⟨s,_,he⟩ := Finset.mem_image.mp h
      have e := (hr s).symm.trans ((congrArg g he).trans (h1 j))
      exact h2 j (e ▸ he.symm)
    have h := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ ai] at h
    change 4 ≤ Sᶜ.card at h
    omega
  choose cut unique using cuts
  let special (k) := rep (bin k (cut k))
  let Z := Finset.univ.image special
  have cardZ : Z.card = 3 := by
    have hinj : Function.Injective special := fun _ _ h => (binInj (inj h)).1
    simp [Z,Finset.card_image_of_injective _ hinj]
  let ts (r : T) := Finset.univ.filter (fun i => g i = term r)
  have mt (i r) : i ∈ ts r ↔ g i = term r := by simp [ts]
  let B := Finset.univ.biUnion ts
  have mb (i) : i ∈ B ↔ ∃ r, g i = term r := by simp [B,ts]
  have dis : Disjoint Z B := by
    apply Finset.disjoint_left.mpr
    intro i hi hb
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨r,he⟩ := (mb _).mp hb
    exact apart k _ r ((hr _).symm.trans he)
  let F := (Z ∪ B)ᶜ
  have count : F.card + 3 + B.card = N := by
    have h := Finset.card_compl_add_card (Z ∪ B)
    rwa [Finset.card_union_of_disjoint dis,cardZ,Fintype.card_fin,← Nat.add_assoc] at h
  have bsmall : B.card ≤ 7 := by
    let v (j : Fin 12) : R := ⟨j.val,by omega⟩
    have hsub : Finset.univ.image (rep ∘ v) ⊆ Bᶜ := by
      intro x hx
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
      apply Finset.mem_compl.mpr
      rintro hh
      obtain ⟨r,e⟩ := (mb _).mp hh
      simp only [Function.comp_apply,hr] at e
      have he := congrArg Fin.val e
      change j.val = 12+r.val at he
      omega
    have hi : Function.Injective v := fun _ _ he => Fin.ext (congrArg (fun t : R => t.val) he)
    have h := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (inj.comp hi), Finset.card_compl,Fintype.card_fin] at h
    change 12 ≤ N - B.card at h
    omega
  have sumB : B.card = ∑ r, (ts r).card := by
    apply Finset.card_biUnion
    intro r _ s _ ne
    exact Finset.disjoint_left.mpr (fun i hi hj => ne (termInj (((mt i r).mp hi).symm.trans ((mt i s).mp hj))))
  have pos (r : T) : 1 ≤ (ts r).card := Finset.card_pos.mpr ⟨rep (term r),(mt ..).mpr (hr _)⟩
  have sizes := fourSizes (fun r => (ts r).card) B.card sumB bsmall pos
  have ord (i) (hi : i ∈ F) : ∃ k j, g i = bin k j ∧ j ≠ cut k := by
    have h := Finset.mem_compl.mp hi
    rcases splitRow (g i) with ⟨k,j,e⟩ | ⟨r,e⟩
    · refine ⟨k,j,e,?_⟩
      rintro rfl
      exact h (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,(unique k i e).symm⟩))
    · exact False.elim (h (Finset.mem_union_right _ ((mb i).mpr ⟨r,e⟩)))
  let grp (x : Fin N) : K := ⟨(lab x).val / 5,by have := (lab x).isLt; omega⟩
  let ty (x : Fin N) := (grp x,decide ((cut (grp x)).val < (lab x).val % 5))
  have bl (i k j) (e : g i = bin k j) : (lab (u i 0)).val = 5*k.val+j.val ∧
      (lab (u i 1)).val = 5*k.val+j.val+1 := by
    have le : ∀ k j, len (bin k j) = 2 := by decide
    exact ⟨(hl i 0 (by rw [e,le]; decide)).trans (e ▸ (bvar k j).1),
      (hl i 1 (by rw [e,le]; decide)).trans (e ▸ (bvar k j).2)⟩
  have types (i k j) (e : g i = bin k j) :
      ty (u i 0) = (k,decide ((cut k).val < j.val)) ∧
      ty (u i 1) = (k,decide ((cut k).val < j.val + 1)) := by
    obtain ⟨l,r⟩ := bl i k j e
    have gl : grp (u i 0) = k := Fin.ext (by change (lab _).val / 5 = _; rw [l]; omega)
    have gr : grp (u i 1) = k := Fin.ext (by change (lab _).val / 5 = _; rw [r]; omega)
    have el : (5*k.val+j.val) % 5 = j.val := by omega
    have er : (5*k.val+j.val+1) % 5 = j.val+1 := by omega
    simp [ty,gl,gr,l,r,el,er]
  have agree (i) (hi : i ∈ F) : ty (u i 0) = ty (u i 1) := by
    obtain ⟨k,j,e,ne⟩ := ord i hi
    obtain ⟨h0,h1⟩ := types i k j e
    rw [h0,h1]
    have hn : j.val ≠ (cut k).val := fun eq => ne (Fin.ext eq)
    have hiff : (cut k).val < j.val ↔ (cut k).val < j.val + 1 := by omega
    simp only [hiff]
  obtain ⟨z,zt,ze,za,zc⟩ := merge F (fun i => u i 0) (fun i => u i 1) ty agree
  let anc (k : K) (b : Bool) := z (u (special k) (if b then 1 else 0))
  have ta (k b) : ty (anc k b) = (k,b) := by
    obtain ⟨h0,h1⟩ := types (special k) k (cut k) (hr _)
    cases b <;> simp [anc,zt,h0,h1]
  let U (i : Fin N) (k : K) := z (u i k.val)
  have tu (i r) (hi : i ∈ ts r) (k : K) : ty (U i k) = (k,side r k) := by
    have eg := (mt i r).mp hi
    have le : ∀ r, len (term r) = 3 := by decide
    have h := hl i k.val (by rw [eg,le]; exact k.isLt)
    rw [eg,tvar] at h
    have eg' : grp (u i k.val) = k := Fin.ext (by
      change (lab _).val / 5 = _
      rw [h]
      split <;> omega)
    change ty (z (u i k.val)) = _
    rw [zt]
    change (grp _,decide ((cut (grp _)).val < (lab _).val % 5)) = _
    rw [eg',h]
    cases side r k <;> simp only [Bool.false_eq_true,reduceIte,ite_true]
    · simp
    · have e : (5*k.val + 4) % 5 = 4 := by omega
      simp [e,(cut k).isLt]
  have classify (i : Fin N) : i ∈ F ∨ (∃ k, i = special k) ∨ ∃ r, i ∈ ts r := by
    by_cases h : i ∈ Z ∪ B
    · rcases Finset.mem_union.mp h with h | h
      · obtain ⟨k,_,e⟩ := Finset.mem_image.mp h
        exact Or.inr (Or.inl ⟨k,e.symm⟩)
      · obtain ⟨r,e⟩ := (mb i).mp h
        exact Or.inr (Or.inr ⟨r,(mt i r).mpr e⟩)
    · exact Or.inl (Finset.mem_compl.mpr h)
  apply finishCore g u ts mt F cut special (fun _ => hr _) ord z za anc (fun _ => rfl) (fun _ => rfl)
    U (fun _ _ => rfl) ty ta tu minl B count sumB pos sizes
  · exact forceCore g u ts mt F cut special (fun _ => hr _) ord classify z ze anc (fun _ => rfl)
      (fun _ => rfl) U (fun _ _ => rfl) ty ta tu bad
  · exact capacityCore g u ts mt F cut special (fun _ => hr _) ord classify z ze anc (fun _ => rfl)
      (fun _ => rfl) U (fun _ _ => rfl) bad minl allx zc

private def raw (F : List (List ℕ)) (A : ℕ → Bool) (i : ℕ) :=
  ∃ p : ℕ, p < (F.getD i []).length ∧ ∃ q : ℕ, q < (F.getD i []).length ∧
    (A ((F.getD i []).getD p 0 / 2) != ((F.getD i []).getD p 0 % 2 == 1)) ≠
    (A ((F.getD i []).getD q 0 / 2) != ((F.getD i []).getD q 0 % 2 == 1))

private def img (f : ℕ → ℕ) (l : ℕ) := 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2

private theorem imgVar (f : ℕ → ℕ) (l : ℕ) : img f l / 2 = f (l / 2) / 2 := by
  unfold img
  omega

private theorem imgSign (f : ℕ → ℕ) (l : ℕ) :
    (img f l % 2 == 1) = ((f (l / 2) % 2 == 1) != (l % 2 == 1)) := by
  unfold img
  have h : f (l / 2) % 2 = 0 ∨ f (l / 2) % 2 = 1 := by omega
  have h' : l % 2 = 0 ∨ l % 2 = 1 := by omega
  rcases h with h | h <;> rcases h' with h' | h' <;> simp [Nat.add_mod, h, h']

private theorem noFold (C : List (List ℕ)) (f : ℕ → ℕ)
    (bounds : ∀ i, i < C.length → ∀ p, p < (C.getD i []).length →
      (C.getD i []).getD p 0 / 2 < C.length)
    (used : ∀ v, v < C.length → ∃ i, i < C.length ∧ ∃ p, p < (C.getD i []).length ∧
      (C.getD i []).getD p 0 / 2 = v)
    (bad : ¬ ∃ A, ∀ i, i < C.length → raw C A i)
    (minl : ∀ i, i < C.length → ∃ A, ∀ j, j < C.length → j ≠ i → raw C A j)
    (mapped : ∀ i, i < C.length → ∃ j, j < cls.length ∧
      (C.getD i []).map (img f) = cls.getD j [])
    (size : C.length ≤ 19) : False := by
  classical
  let I := Fin C.length
  have hm (i : I) : ∃ r : R, (C.getD i.val []).map (img f) = cls.getD r.val [] := by
    obtain ⟨j,hj,e⟩ := mapped _ i.isLt
    exact ⟨⟨j,hj⟩,e⟩
  choose g hg using hm
  let code (i : I) (p : ℕ) := (C.getD i.val []).getD p 0
  have lens (i : I) : (C.getD i.val []).length = len (g i) := by
    simpa only [List.length_map, len] using congrArg List.length (hg i)
  have codes (i : I) (p : ℕ) (hp : p < len (g i)) : img f (code i p) = lit (g i) p := by
    have ha : p < (C.getD i.val []).length := (lens i).symm ▸ hp
    have hb : p < (cls.getD (g i).val []).length := hp
    have e := congrArg (fun l : List ℕ => l[p]?) (hg i)
    change ((C.getD i.val []).map (img f))[p]? = (cls.getD (g i).val [])[p]? at e
    rw [List.getElem?_map, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb] at e
    have atP (L : List ℕ) (h : p < L.length) : L.getD p 0 = L[p] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
      rfl
    unfold code lit
    rw [atP _ ha, atP _ hb]
    exact Option.some.inj e
  let u (i : I) (p : ℕ) : I := if h : code i p / 2 < C.length then ⟨_,h⟩ else i
  have uv (i : I) (p : ℕ) (hp : p < len (g i)) : (u i p).val = code i p / 2 := by
    have h := bounds _ i.isLt p ((lens i).symm ▸ hp)
    exact dite_eq_left h |> congrArg Fin.val
  have occ (x : I) : ∃ i, Has g u i x := by
    obtain ⟨j,hj,p,hp,he⟩ := used _ x.isLt
    let i : I := ⟨j,hj⟩
    have h : p < len (g i) := (lens i) ▸ hp
    exact ⟨i,p,h,Fin.ext ((uv i p h).trans he)⟩
  have labVar (i : I) (p : ℕ) (hp : p < len (g i)) :
      f (u i p).val / 2 = var (g i) p := by
    rw [uv i p hp, ← imgVar, var, codes i p hp]
  let lab (x : I) : V := ⟨f x.val / 2, by
    obtain ⟨i,p,hp,he⟩ := occ x
    rw [← he, labVar i p hp]
    exact ((valid _).2 p hp).1⟩
  have equivGood (i : I) (A : I → Bool) (B : ℕ → Bool)
      (eq : ∀ x : I, A x = (B x.val != (f x.val % 2 == 1))) :
      raw C B i.val ↔ Good (g i) (A ∘ u i) := by
    have val (p : ℕ) (hp : p < len (g i)) :
        ((A ∘ u i) p != sign (g i) p) = (B (code i p / 2) != (code i p % 2 == 1)) := by
      simp only [Function.comp_apply, eq, uv i p hp, sign, ← codes i p hp, imgSign]
      generalize B (code i p / 2) = b
      generalize (f (code i p / 2) % 2 == 1) = c
      generalize (code i p % 2 == 1) = d
      cases b <;> cases c <;> cases d <;> decide
    unfold raw Good
    rw [lens i]
    constructor <;> rintro ⟨p,hp,q,hq,hn⟩
    · exact ⟨p,hp,q,hq,by rwa [val p hp, val q hq]⟩
    · exact ⟨p,hp,q,hq,by rwa [val p hp, val q hq] at hn⟩
  apply obstruction g u lab labVar occ _ _ size
  · intro A h
    let B (n : ℕ) := if hn : n < C.length then A ⟨n,hn⟩ != (f n % 2 == 1) else false
    have eq (x : I) : A x = (B x.val != (f x.val % 2 == 1)) := by simp [B,x.isLt]
    exact bad ⟨B,fun j hj => (equivGood ⟨j,hj⟩ A B eq).2 (h ⟨j,hj⟩)⟩
  · intro i
    obtain ⟨B,h⟩ := minl _ i.isLt
    let A (x : I) := B x.val != (f x.val % 2 == 1)
    exact ⟨A,fun j hj => (equivGood j A B (fun _ => rfl)).1 (h _ j.isLt (fun he => hj (Fin.ext he)))⟩

end PEqualNP.Outside.L_lib_26142

theorem PEqualNP.Outside.L_lib_26142 : ∃ (Cl : List (List ℕ)) (n : ℕ),
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  let minl : List (List ℕ) → Prop := fun F =>
    ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
  let img : (ℕ → ℕ) → ℕ → ℕ := fun f l => 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2
  let onto : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f =>
    ∀ c : ℕ, c < Cp.length → ∃ d : ℕ, d < F.length ∧ (Cp.getD c []).map (img f) = F.getD d []
  let sq : List (List ℕ) → Prop := fun F =>
    (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
    (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)
  let fold : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f => sq Cp ∧ bad Cp ∧ minl Cp ∧ onto Cp F f
  n ≤ 20 ∧
  (∀ c : ℕ, c < Cl.length → (((Cl.getD c []).length = 2 ∨ (Cl.getD c []).length = 3) ∧
     (∀ p : ℕ, p < (Cl.getD c []).length → ((Cl.getD c []).getD p 0 / 2 < n ∧
        (∀ q : ℕ, q < p → (Cl.getD c []).getD q 0 / 2 ≠ (Cl.getD c []).getD p 0 / 2))))) ∧
  (∀ v : ℕ, v < n → ∃ c : ℕ, c < Cl.length ∧ ∃ p : ℕ, p < (Cl.getD c []).length ∧ (Cl.getD c []).getD p 0 / 2 = v) ∧
  bad Cl ∧ minl Cl ∧ Cl.length = n + 1 ∧
  ¬ ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ Cl.length + 3 := by
  refine ⟨PEqualNP.Outside.L_lib_26142.cls,15,?_⟩
  dsimp only
  refine ⟨by decide,?_,PEqualNP.Outside.L_lib_26142.occurs,?_,?_,rfl,?_⟩
  · intro i hi
    exact PEqualNP.Outside.L_lib_26142.valid ⟨i,hi⟩
  · rintro ⟨A,h⟩
    exact PEqualNP.Outside.L_lib_26142.impossible A (fun i => h i.val i.isLt)
  · intro i hi
    let r : PEqualNP.Outside.L_lib_26142.R := ⟨i,hi⟩
    exact ⟨(PEqualNP.Outside.L_lib_26142.repair r).testBit,fun j hj hji =>
      PEqualNP.Outside.L_lib_26142.repairs r ⟨j,hj⟩ (fun he => hji (congrArg Fin.val he))⟩
  · rintro ⟨C,f,⟨⟨hb,hu⟩,bad,minl,onto⟩,size⟩
    exact PEqualNP.Outside.L_lib_26142.noFold C f hb hu bad minl onto size
