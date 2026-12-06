import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171475

open MetaComplexity

private def count {m : ℕ} (label : Fin m → ℕ) (i : ℕ) : DMFormula m → ℕ
  | .lit j _ => if i = label j then 1 else 0
  | .and p q | .or p q => count label i p + count label i q

private theorem count_sum {m : ℕ} (label : Fin m → ℕ) (n : ℕ) (p : DMFormula m) :
    ∑ i ∈ Finset.range n, count label i p ≤ p.leaves := by
  induction p with
  | lit j b =>
    simp only [count, DMFormula.leaves, Finset.sum_ite_eq']
    split <;> omega
  | and p q hp hq | or p q hp hq =>
    simpa only [count, DMFormula.leaves, Finset.sum_add_distrib] using Nat.add_le_add hp hq

private def covered {α : Type} (A : Finset (α → Bool)) (f : α → Bool) : Prop :=
  f ∈ A ∨ ∃ b : Bool, f = fun _ => b

private noncomputable def merged {α : Type} (op : Bool → Bool → Bool)
    (A B : Finset (α → Bool)) : Finset (α → Bool) := by
  classical
  exact A ∪ B ∪ (A ×ˢ B).image (fun p x => op (p.1 x) (p.2 x))

private theorem merged_card {α : Type} (op : Bool → Bool → Bool) (A B : Finset (α → Bool)) :
    (merged op A B).card + 1 ≤ (A.card + 1) * (B.card + 1) := by
  classical
  unfold merged
  have h := Finset.card_union_le (A ∪ B) ((A ×ˢ B).image (fun p x => op (p.1 x) (p.2 x)))
  have g := Finset.card_image_le (s := A ×ˢ B) (f := fun p x => op (p.1 x) (p.2 x))
  rw [Finset.card_product] at g
  have k := Finset.card_union_le A B
  nlinarith

private theorem covered_merge {α : Type} {A B : Finset (α → Bool)} {f g : α → Bool}
    (hf : covered A f) (hg : covered B g) (k : Bool) :
    let op := if k then Bool.and else Bool.or
    covered (merged op A B) (fun x => op (f x) (g x)) := by
  classical
  dsimp only
  rcases hf with hf | ⟨a,rfl⟩ <;> rcases hg with hg | ⟨b,rfl⟩
  · left
    unfold merged
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨(f,g), Finset.mem_product.mpr ⟨hf,hg⟩,rfl⟩
  · cases k <;> cases b <;> simp [covered, merged, hf]
  · cases k <;> cases a <;> simp [covered, merged, hg]
  · right
    exact ⟨_,rfl⟩

private def assigned {m : ℕ} {α : Type} (label : Fin m → ℕ) (i : ℕ)
    (v : Fin m → α → Bool) (w : Fin m → Bool) (x : α) (j : Fin m) : Bool :=
  if i = label j then v j x else w j

private theorem family {m : ℕ} {α : Type} (label : Fin m → ℕ) (i : ℕ)
    (v : Fin m → α → Bool) (p : DMFormula m) :
    ∃ A : Finset (α → Bool), A.card + 1 ≤ 2 ^ count label i p ∧
    ∀ w, covered A (fun x => p.eval (assigned label i v w x)) := by
  classical
  induction p with
  | lit j b =>
    by_cases h : i = label j
    · refine ⟨{fun x => if b then v j x else !v j x}, by simp [count,h], ?_⟩
      intro w
      left
      simp [DMFormula.eval,assigned,h]
    · refine ⟨∅, by simp [count,h], ?_⟩
      intro w
      right
      exact ⟨if b then w j else !w j, by simp [DMFormula.eval,assigned,h]⟩
  | and p q hp hq | or p q hp hq =>
    obtain ⟨A,hA,hp⟩ := hp
    obtain ⟨B,hB,hq⟩ := hq
    first
    | refine ⟨merged Bool.and A B, ?_, fun w => covered_merge (hp w) (hq w) true⟩
    | refine ⟨merged Bool.or A B, ?_, fun w => covered_merge (hp w) (hq w) false⟩
    rw [count,pow_add]
    exact (merged_card _ _ _).trans (Nat.mul_le_mul hA hB)

private def num (n : ℕ) := n * (n - 1) / 2

private theorem num_step (j : ℕ) : num (j+1) = num j + j := by
  simp only [num, ← Nat.choose_two_right, Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]

private theorem num_mono {i j : ℕ} (h : i ≤ j) : num i ≤ num j := by
  simpa only [num, ← Nat.choose_two_right] using Nat.choose_le_choose 2 h

private theorem index_lt {a b n : ℕ} (hab : a < b) (hbn : b < n) : num b + a < num n := by
  have h := num_mono (show b+1 ≤ n from hbn)
  rw [num_step] at h
  omega

private abbrev Pair := {p : ℕ × ℕ // p.1 < p.2}

private def index (p : Pair) := num p.val.2 + p.val.1

private theorem index_inj : Function.Injective index := by
  rintro ⟨⟨a,b⟩,hab⟩ ⟨⟨c,d⟩,hcd⟩ h
  change num b + a = num d + c at h
  change a < b at hab
  change c < d at hcd
  have hd : b = d := by
    rcases lt_trichotomy b d with hlt | heq | hgt
    · have := index_lt hab hlt
      omega
    · exact heq
    · have := index_lt hcd hgt
      omega
  subst d
  have : a = c := by omega
  subst c
  rfl

private noncomputable def decode (j : ℕ) : ℕ × ℕ := by
  classical
  exact if h : ∃ p, index p = j then h.choose.val else (0,0)

private theorem decode_pair {a b : ℕ} (h : a < b) : decode (num b + a) = (a,b) := by
  let p : Pair := ⟨(a,b),h⟩
  have hx : ∃ q, index q = num b + a := ⟨p,rfl⟩
  rw [decode, dite_eq_left hx]
  exact congrArg Subtype.val (index_inj (show index hx.choose = index p from hx.choose_spec))

private def triangle (n : ℕ) (R : ℕ → ℕ → Prop) : Prop :=
  ∃ S : Finset (Fin n), S.card = 3 ∧ ∀ a ∈ S, ∀ b ∈ S, (a : ℕ) < b → R a b

private theorem sorted_triangle {n : ℕ} {R : ℕ → ℕ → Prop} :
    triangle n R ↔ ∃ a b c : ℕ, a < b ∧ b < c ∧ c < n ∧ R a b ∧ R a c ∧ R b c := by
  constructor
  · rintro ⟨S,hS,h⟩
    let f := S.orderEmbOfFin hS
    have h01 : f 0 < f 1 := f.strictMono (by decide)
    have h12 : f 1 < f 2 := f.strictMono (by decide)
    have hm (j : Fin 3) : f j ∈ S := S.orderEmbOfFin_mem hS j
    exact ⟨f 0,f 1,f 2,h01,h12,(f 2).isLt,h _ (hm 0) _ (hm 1) h01,
      h _ (hm 0) _ (hm 2) (h01.trans h12),h _ (hm 1) _ (hm 2) h12⟩
  · rintro ⟨a,b,c,hab,hbc,hcn,hrab,hrac,hrbc⟩
    let u : Fin n := ⟨a, by omega⟩
    let v : Fin n := ⟨b, by omega⟩
    let w : Fin n := ⟨c,hcn⟩
    have huv : u < v := hab
    have hvw : v < w := hbc
    refine ⟨{u,v,w}, Finset.card_eq_three.mpr ⟨u,v,w,huv.ne,(huv.trans hvw).ne,hvw.ne,rfl⟩, ?_⟩
    intro x hx y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      dsimp [u,v,w] <;> intro h <;> first | assumption | omega

private def region (n i t : ℕ) : Finset (ℕ × ℕ) :=
  Finset.Ico (i+1) t ×ˢ Finset.Ico t n

private def answerFn (M : Finset (ℕ × ℕ)) (z : Finset ℕ) : Bool :=
  decide (∃ e ∈ M, e.1 ∈ z ∧ e.2 ∈ z)

private theorem triangle_region {n i t : ℕ} {M : Finset (ℕ × ℕ)}
    (hM : M ⊆ region n i t) (z : Finset ℕ) :
    triangle n (fun a b => if i = a then b ∈ z else (a,b) ∈ M) ↔
      ∃ e ∈ M, e.1 ∈ z ∧ e.2 ∈ z := by
  have bounds {a b : ℕ} (h : (a,b) ∈ M) : (i+1 ≤ a ∧ a < t) ∧ (t ≤ b ∧ b < n) := by
    simpa only [region, Finset.mem_product, Finset.mem_Ico] using hM h
  rw [sorted_triangle]
  constructor
  · rintro ⟨a,b,c,hab,hbc,hcn,hab',hac',hbc'⟩
    by_cases ha : i = a
    · subst a
      have hb : i ≠ b := hab.ne
      simp [hb] at hab' hac' hbc'
      exact ⟨(b,c),hbc',hab',hac'⟩
    · rw [ite_eq_right ha] at hab'
      obtain ⟨⟨hia,_⟩,htb,_⟩ := bounds hab'
      rw [ite_eq_right (show i ≠ b by omega)] at hbc'
      have := (bounds hbc').1.2
      omega
  · rintro ⟨⟨a,b⟩,hm,ha,hb⟩
    obtain ⟨⟨hia,hat⟩,htb,hbn⟩ := bounds hm
    refine ⟨i,a,b,by omega,by omega,hbn,?_,?_,?_⟩
    · simpa using ha
    · simpa using hb
    · simpa only [ite_eq_right (show i ≠ a by omega)] using hm

private noncomputable def label {n : ℕ} (j : Fin (num n)) : ℕ := (decode j).1

private noncomputable def query {n : ℕ} (j : Fin (num n)) (z : Finset ℕ) : Bool :=
  decide ((decode j).2 ∈ z)

private noncomputable def fixed {n : ℕ} (M : Finset (ℕ × ℕ)) (j : Fin (num n)) : Bool :=
  decide (decode j ∈ M)

private theorem read_pair {n i a b : ℕ} (M : Finset (ℕ × ℕ)) (z : Finset ℕ)
    (hab : a < b) (hbn : b < n) :
    (List.ofFn (assigned (@label n) i query (fixed M) z)).getD (num b + a) false = true ↔
    (if i = a then b ∈ z else (a,b) ∈ M) := by
  have h := index_lt hab hbn
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left h, Option.getD_some,
    assigned,label,query,fixed,decode_pair hab]
  split <;> simp

private def detects (n : ℕ) (x : Fin (num n) → Bool) : Bool :=
  decide (∃ S : Finset (Fin n), S.card = 3 ∧ ∀ a ∈ S, ∀ b ∈ S, (a : ℕ) < b →
    (List.ofFn x).getD (num b + a) false = true)

private theorem eval_region {n i t : ℕ} {p : DMFormula (num n)}
    (hp : ∀ x, p.eval x = detects n x) {M : Finset (ℕ × ℕ)} (hM : M ⊆ region n i t) :
    (fun z => p.eval (assigned label i query (fixed M) z)) = answerFn M := by
  funext z
  rw [hp]
  apply Bool.eq_iff_iff.mpr
  simp only [detects,answerFn,decide_eq_true_eq]
  rw [← triangle_region hM]
  constructor
  · rintro ⟨S,hs,h⟩
    exact ⟨S,hs,fun a ha b hb hab => (read_pair M z hab b.isLt).mp (h a ha b hb hab)⟩
  · rintro ⟨S,hs,h⟩
    exact ⟨S,hs,fun a ha b hb hab => (read_pair M z hab b.isLt).mpr (h a ha b hb hab)⟩

private theorem query_pair {n i t a b : ℕ} {M : Finset (ℕ × ℕ)} (hM : M ⊆ region n i t)
    (hab : a < b) : answerFn M {a,b} = true ↔ (a,b) ∈ M := by
  simp only [answerFn,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨u,v⟩,he,hu,hv⟩
    have h := hM he
    simp only [region,Finset.mem_product,Finset.mem_Ico] at h
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> first | exact he | omega
  · exact fun h => ⟨(a,b),h,by simp,by simp⟩

private theorem block_bound {n i t : ℕ} {p : DMFormula (num n)}
    (hp : ∀ x, p.eval x = detects n x) : (region n i t).card ≤ count label i p := by
  classical
  obtain ⟨A,hA,hcovers⟩ := family label i query p
  let B := insert (fun _ : Finset ℕ => false) A
  have hsize : (region n i t).powerset.card ≤ B.card := by
    apply Finset.card_le_card_of_injOn answerFn
    · intro M hm
      have hM := Finset.mem_powerset.mp hm
      have hf := hcovers (fixed M)
      rw [eval_region hp hM] at hf
      rcases hf with hf | ⟨b,hb⟩
      · exact Finset.mem_insert_of_mem hf
      · have he := congrFun hb ∅
        have hb' : b = false := by simpa [answerFn] using he.symm
        rw [hb'] at hb
        exact Finset.mem_insert.mpr (Or.inl hb)
    · intro M hm N hn he
      have hM := Finset.mem_powerset.mp hm
      have hN := Finset.mem_powerset.mp hn
      apply Finset.ext
      rintro ⟨a,b⟩
      by_cases hg : (a,b) ∈ region n i t
      · simp only [region,Finset.mem_product,Finset.mem_Ico] at hg
        have hab : a < b := by omega
        rw [← query_pair hM hab, ← query_pair hN hab, he]
      · exact iff_of_false (fun h => hg (hM h)) (fun h => hg (hN h))
  rw [Finset.card_powerset] at hsize
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (hsize.trans ((Finset.card_insert_le _ _).trans hA))

private theorem square_bound (d : ℕ) : d^2 / 4 ≤ d / 2 * (d - d / 2) := by
  generalize hk : d/2 = k
  have he : d = k+k ∨ d = k+k+1 := by omega
  rcases he with h | h
  · rw [show d-k = k by omega,h]
    ring_nf
    omega
  · rw [show d-k = k+1 by omega,h]
    ring_nf
    omega

private theorem total_bound {n : ℕ} (p : DMFormula (num n))
    (hp : ∀ x, p.eval x = detects n x) :
    ∑ i ∈ Finset.range n, (n - 1 - i)^2 / 4 ≤ p.leaves := by
  apply le_trans _ (count_sum label n p)
  apply Finset.sum_le_sum
  intro i hi
  have hin := Finset.mem_range.mp hi
  let k := (n - 1 - i) / 2
  have hb := block_bound (i := i) (t := i+1+k) hp
  simp only [region,Finset.card_product,Nat.card_Ico] at hb
  rw [show i+1+k-(i+1) = k by omega,
      show n-(i+1+k) = n-1-i-k by omega] at hb
  exact (square_bound _).trans hb

end PEqualNP.Outside.L_meta_171475

theorem PEqualNP.Outside.L_meta_171475 : ∀ (n s : ℕ), PEqualNP.MetaComplexity.HasLeafSize (n * (n - 1) / 2) (fun x : Fin (n * (n - 1) / 2) → Bool => decide (∃ S : Finset (Fin n), S.card = 3 ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) s →
  ∑ i ∈ Finset.range n, (n - 1 - i) ^ 2 / 4 ≤ s := by
  intro n s h
  obtain ⟨p,hs,hp⟩ := h
  exact (PEqualNP.Outside.L_meta_171475.total_bound p hp).trans hs
