import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_863

open Finset PEqualNP.CircuitLowerBounds
noncomputable section Core

private theorem idx_lt {i j n : ℕ} (h : i < j) (hn : j < n) :
    j.choose 2 + i < n.choose 2 := by
  have ht : (j+1).choose 2 = j + j.choose 2 := by
    simpa using Nat.choose_succ_succ j 1
  have : (j+1).choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 hn
  omega

private theorem idx_unique {i j k l : ℕ} (h : i < j) (h' : k < l)
    (he : j.choose 2 + i = l.choose 2 + k) : i = k ∧ j = l := by
  rcases lt_trichotomy j l with hj | rfl | hl
  · have := idx_lt h hj
    omega
  · omega
  · have := idx_lt h' hl
    omega

private theorem choose_colors {n : ℕ} {V K : Type} [Fintype K]
    (e : Fin n ≃ V) (col : V → K) (R : V → V → Prop)
    (hsym : ∀ u v, R u v → R v u) (hc : ∀ u v, R u v → col u ≠ col v) :
    (∃ S : Finset (Fin n), S.card = Fintype.card K ∧
      ∀ i ∈ S, ∀ j ∈ S, i.val < j.val → R (e i) (e j)) ↔
    ∃ f : K → V, (∀ k, col (f k) = k) ∧ ∀ k l, k ≠ l → R (f k) (f l) := by
  classical
  constructor
  · rintro ⟨S,hS,h⟩
    let g (i : S) := col (e i.val)
    have hr (i j : S) (hne : i ≠ j) : R (e i.val) (e j.val) := by
      rcases lt_trichotomy i.val.val j.val.val with hij | hij | hij
      · exact h i i.property j j.property hij
      · exact (hne (Subtype.ext (Fin.ext hij))).elim
      · exact hsym _ _ (h j j.property i i.property hij)
    have hg : Function.Injective g := by
      intro i j hij
      by_contra hn
      exact hc _ _ (hr i j hn) hij
    have hb := (Fintype.bijective_iff_injective_and_card g).mpr
      ⟨hg, (Fintype.card_coe S).trans hS⟩
    choose s hs using hb.surjective
    refine ⟨fun k => e (s k).val, hs, fun k l hkl => hr _ _ ?_⟩
    intro he
    exact hkl ((hs k).symm.trans ((congrArg g he).trans (hs l)))
  · rintro ⟨f,hf,hR⟩
    let g (k : K) := e.symm (f k)
    have hleft (k : K) : col (e (g k)) = k := by simp [g, hf]
    have hginj : Function.Injective g := (show Function.LeftInverse (fun i => col (e i)) g from hleft).injective
    refine ⟨Finset.univ.image g, by simp [Finset.card_image_of_injective _ hginj], ?_⟩
    intro i hi j hj hij
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hj
    have hkl : k ≠ l := by rintro rfl; exact (Nat.lt_irrefl _) hij
    simpa [g] using hR k l hkl

def tri (n : ℕ) := n*(n-1)/2

theorem tri_succ (n : ℕ) : tri (n+1) = tri n+n := by
  cases n with
  | zero => decide
  | succ n =>
    change ((n+1+1)*(n+1))/2 = ((n+1)*n)/2+(n+1)
    have he : (n+1+1)*(n+1) = (n+1)*n+2*(n+1) := by ring
    rw [he]
    omega

theorem tri_mono {a b : ℕ} (hab : a ≤ b) : tri a ≤ tri b := by
  exact Nat.div_le_div_right (Nat.mul_le_mul hab (Nat.sub_le_sub_right hab 1))

theorem row_lt {i j b : ℕ} (hij : i < j) (hjb : j < b) :
    tri j + i < tri b := by
  have hh := tri_mono (show j+1 ≤ b from hjb)
  rw [tri_succ] at hh
  omega

def cliqueN (v k : ℕ) (E : ℕ → Bool) :=
  ∃ S : Finset ℕ, S ⊆ range v ∧ S.card = k ∧
    ∀ i ∈ S, ∀ j ∈ S, i < j → E (tri j+i) = true

theorem cliqueRead {v k} (E : ℕ → Bool) :
    cliqueN v k E ↔ ∃ S : Finset (Fin v), S.card = k ∧
      ∀ i ∈ S, ∀ j ∈ S, i.val < j.val → E (tri j.val+i.val) = true := by
  constructor
  · rintro ⟨s,hs,hc,h⟩
    let t := s.preimage (Fin.val : Fin v → ℕ) Fin.val_injective.injOn
    have ht : t.map Fin.valEmbedding = s := by
      ext i
      constructor
      · intro hi
        obtain ⟨a,ha,rfl⟩ := mem_map.mp hi
        exact mem_preimage.mp ha
      · intro hi
        exact mem_map.mpr ⟨⟨i,mem_range.mp (hs hi)⟩,mem_preimage.mpr hi,rfl⟩
    refine ⟨t,by rw [← ht,card_map] at hc; exact hc,?_⟩
    intro i hi j hj hij
    exact h _ (mem_preimage.mp hi) _ (mem_preimage.mp hj) hij
  · rintro ⟨s,hc,h⟩
    refine ⟨s.map Fin.valEmbedding,?_,by simpa,?_⟩
    · intro i hi
      obtain ⟨a,_,rfl⟩ := mem_map.mp hi
      exact mem_range.mpr a.isLt
    · intro i hi j hj hij
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hi
      obtain ⟨b,hb,rfl⟩ := mem_map.mp hj
      exact h _ ha _ hb hij

def padBit (v u : ℕ) (E : ℕ → Bool) (p : ℕ) : Bool :=
  if p < tri v then E p else decide (p < tri (v+u))

theorem padded {v u n k : ℕ} (hk : 2 ≤ k) (hn : v+u ≤ n) (E : ℕ → Bool) :
    cliqueN n (k+u) (padBit v u E) ↔ cliqueN v k E := by
  classical
  have lower (i j : ℕ) (hij : i < j) (hj : j < v) :
      padBit v u E (tri j+i) = E (tri j+i) := by simp [padBit,row_lt hij hj]
  have high (i j : ℕ) (hj : v+u ≤ j) : padBit v u E (tri j+i) = false := by
    have h₁ := tri_mono hj
    have h₂ := tri_mono (show v ≤ v+u by omega)
    simp [padBit, show ¬tri j+i < tri v by omega, show ¬tri j+i < tri (v+u) by omega]
  constructor
  · rintro ⟨S,_,hc,hh⟩
    have hall (z) (hz : z ∈ S) : z < v+u := by
      by_contra! hbad
      obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (show 1 < S.card by omega)
      have bad (i) (hi : i ∈ S) : i = z := by
        rcases lt_trichotomy i z with hl | he | hl
        · have h := hh i hi z hz hl
          rw [high _ _ hbad] at h
          contradiction
        · exact he
        · have h := hh z hz i hi hl
          rw [high _ _ (by omega)] at h
          contradiction
      exact hab ((bad a ha).trans (bad b hb).symm)
    let A := S.filter (· < v)
    have hle : k ≤ A.card := by
      have ht : S.filter (fun i => ¬i < v) ⊆ Ico v (v+u) := by
        intro i hi
        obtain ⟨hs,hn⟩ := mem_filter.mp hi
        exact mem_Ico.mpr ⟨by omega,hall _ hs⟩
      have h := card_le_card ht
      rw [Nat.card_Ico] at h
      have h2 := card_filter_add_card_filter_not (s := S) (fun i => i < v)
      dsimp [A]; omega
    obtain ⟨T,hT,ht⟩ := exists_subset_card_eq hle
    refine ⟨T,fun _ hi => mem_range.mpr (mem_filter.mp (hT hi)).2,ht,?_⟩
    intro i hi j hj hij
    obtain ⟨hi',_⟩ := mem_filter.mp (hT hi)
    obtain ⟨hj',hjv⟩ := mem_filter.mp (hT hj)
    exact (lower i j hij hjv) ▸ hh i hi' j hj' hij
  · rintro ⟨S,hS,hc,hh⟩
    let T := Ico v (v+u)
    have hd : Disjoint S T := disjoint_left.mpr (by
      intro i hi hT
      have := mem_range.mp (hS hi)
      have := (mem_Ico.mp hT).1
      omega)
    have hlt (i) (hi : i ∈ S ∪ T) : i < v+u := by
      rcases mem_union.mp hi with hi | hi
      · have := mem_range.mp (hS hi); omega
      · exact (mem_Ico.mp hi).2
    refine ⟨S ∪ T,fun i hi => mem_range.mpr (by have := hlt i hi; omega),?_,?_⟩
    · rw [card_union_of_disjoint hd,hc,Nat.card_Ico]; omega
    · intro i hi j hj hij
      by_cases h : j < v
      · have hin (u) (hu : u ∈ S ∪ T) (hl : u < v) : u ∈ S := by
          rcases mem_union.mp hu with hu | hu
          · exact hu
          · have := (mem_Ico.mp hu).1; omega
        exact (lower i j hij h).symm ▸ hh _ (hin _ hi (by omega)) _ (hin _ hj h) hij
      · have h₁ := tri_mono (show v ≤ j by omega)
        simp [padBit, show ¬tri j+i < tri v by omega, row_lt hij (hlt j hj)]

def padWord (n v u : ℕ) (w : List Bool) : List Bool :=
  List.ofFn fun p : Fin (n.choose 2) => padBit v u (fun q => w.getD q false) p

theorem padLen (n v u : ℕ) (w : List Bool) : (padWord n v u w).length = n.choose 2 := by
  simp [padWord]

theorem padRead {n v u p : ℕ} (w : List Bool) (hp : p < n.choose 2) :
    (padWord n v u w).getD p false = padBit v u (fun q => w.getD q false) p := by
  simp [padWord,List.getD,hp]

theorem padSpec {n v u k : ℕ} (hk : 2 ≤ k) (hn : v+u ≤ n) (w : List Bool) :
    (∃ S : Finset (Fin n), S.card = k+u ∧ ∀ i ∈ S, ∀ j ∈ S, i.val < j.val →
       (padWord n v u w).getD (tri j.val+i.val) false = true) ↔
    ∃ S : Finset (Fin v), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, i.val < j.val →
       w.getD (tri j.val+i.val) false = true := by
  rw [← cliqueRead (v := v) (k := k) (fun q => w.getD q false), ← padded hk hn, cliqueRead]
  have eqv (i j : Fin n) (h : i.val < j.val) := padRead (v := v) (u := u) w
    (show tri j.val+i.val < n.choose 2 by simpa only [Nat.choose_two_right,tri] using row_lt h j.isLt)
  constructor <;> rintro ⟨S,hs,he⟩ <;> refine ⟨S,hs,?_⟩ <;> intro i hi j hj hij
  · exact (eqv i j hij).symm.trans (he i hi j hj hij)
  · exact (eqv i j hij).trans (he i hi j hj hij)

def run {α : Type} (f : Gate → (ℕ → α) → α) (d : α) (gs : List Gate) (x : List α) :=
  gs.foldl (fun z g => z ++ [f g (fun i => z.getD i d)]) x

theorem run_len {α : Type} (f : Gate → (ℕ → α) → α) (d : α) (gs : List Gate) (x : List α) :
    (run f d gs x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp [run]
  | cons g gs ih => change (run _ _ gs _).length = _; rw [ih]; simp; omega

theorem run_input {α : Type} (f : Gate → (ℕ → α) → α) (d : α) (gs : List Gate)
    (x : List α) (i : ℕ) (hi : i < x.length) : (run f d gs x).getD i d = x.getD i d := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    change (run _ _ gs _).getD i d = _
    rw [ih _ (by simp; omega),List.getD_append _ _ _ _ hi]

theorem run_gate {α : Type} (f : Gate → (ℕ → α) → α) (d : α) (gs : List Gate)
    (x : List α) (k : ℕ) (g : Gate) (hg : gs[k]? = some g) :
    (run f d gs x).getD (x.length+k) d =
      f g (fun i => if i < x.length+k then (run f d gs x).getD i d else d) := by
  obtain ⟨hk,he⟩ := List.getElem?_eq_some_iff.mp hg
  let a := gs.take k
  let b := gs.drop (k+1)
  have hgs : gs = a ++ g :: b := by
    conv_lhs => rw [← List.take_append_drop k gs]
    rw [List.drop_eq_getElem_cons hk,he]
  let z := run f d a x
  have hz : z.length = x.length+k := by simp [z,run_len,a,Nat.le_of_lt hk]
  let v := f g (fun i => z.getD i d)
  have hr : run f d gs x = run f d b (z ++ [v]) := by
    rw [hgs]; simp [run,List.foldl_append,z,v]
  have h1 (i : ℕ) (hi : i ≤ x.length+k) :
      (run f d gs x).getD i d = (z ++ [v]).getD i d := by
    rw [hr,run_input _ _ _ _ _ (by simp [hz]; omega)]
  rw [h1 _ le_rfl,List.getD_append_right _ _ _ _ (by omega),hz,Nat.sub_self]
  change f g _ = _
  congr 1
  funext i
  split_ifs with h
  · rw [h1 _ h.le,List.getD_append _ _ _ _ (by omega)]
  · exact List.getD_eq_default _ _ (by omega)

abbrev Atom (B : Type) := Bool ⊕ (B × Bool × Bool)
abbrev Input (B : Type) := B → Bool → Bool

def av {B : Type} (x : Input B) : Atom B → Bool
  | .inl c => c
  | .inr (j,s,c) => x j s == c

def negA {B : Type} : Atom B → Atom B
  | .inl c => .inl (!c)
  | .inr (j,s,c) => .inr (j,s,!c)

theorem av_neg {B : Type} (x : Input B) (a : Atom B) : av x (negA a) = !av x a := by
  rcases a with c | ⟨j,s,c⟩
  · rfl
  · cases h : x j s <;> cases c <;> simp [av,negA,h]

abbrev Clq (n k : ℕ) (w : List Bool) := ∃ S : Finset (Fin n), S.card = k ∧
  ∀ i ∈ S, ∀ j ∈ S, i.val < j.val → w.getD (tri j.val+i.val) false = true

def Enc {B : Type} (n k : ℕ) (P : Input B → Prop) :=
  ∃ a : ℕ → Atom B, ∀ x, Clq n k (List.ofFn (fun p : Fin (n.choose 2) => av x (a p))) ↔ P x

def packA {B : Type} {v : ℕ} (R : Fin v → Fin v → Atom B) (p : ℕ) : Atom B := by
  classical
  let Q := fun z : Fin v × Fin v => z.1 < z.2 ∧ z.2.val.choose 2 + z.1.val = p
  exact if h : ∃ z, Q z then R h.choose.1 h.choose.2 else .inl false

theorem packA_at {B : Type} {v : ℕ} (R : Fin v → Fin v → Atom B)
    (i j : Fin v) (h : i < j) : packA R (tri j+i) = R i j := by
  classical
  have hh : ∃ z : Fin v × Fin v, z.1 < z.2 ∧ z.2.val.choose 2 + z.1.val = tri j+i :=
    ⟨(i,j),h,by rw [Nat.choose_two_right]; rfl⟩
  simp only [packA,dite_eq_left hh]
  obtain ⟨ha,hb⟩ := idx_unique hh.choose_spec.1 h (hh.choose_spec.2.trans (by rw [Nat.choose_two_right]; rfl))
  rw [Fin.ext ha, Fin.ext hb]

theorem encodeGraph {B V K : Type} [Fintype V] [Fintype K] (col : V → K)
    (R : V → V → Atom B) (sym : ∀ u v, R u v = R v u)
    (dif : ∀ x u v, av x (R u v) = true → col u ≠ col v)
    {n k : ℕ} (hk : Fintype.card K ≤ k) (hK : 2 ≤ Fintype.card K)
    (hn : Fintype.card V + (k - Fintype.card K) ≤ n) :
    Enc n k (fun x => ∃ f : K → V, (∀ i, col (f i) = i) ∧
      ∀ i j, i ≠ j → av x (R (f i) (f j)) = true) := by
  classical
  let v := Fintype.card V
  let u := k - Fintype.card K
  let e := (Fintype.equivFin V).symm
  let A := packA (fun i j => R (e i) (e j))
  let A' := fun p => if p < tri v then A p else Sum.inl (decide (p < tri (v+u)))
  refine ⟨A',fun x => ?_⟩
  let w := List.ofFn (fun p : Fin (v.choose 2) => av x (A p))
  have hp : (List.ofFn (fun p : Fin (n.choose 2) => av x (A' p))) = padWord n v u w := by
    unfold padWord
    congr 1
    funext p
    by_cases h : p.val < tri v
    · have h' : p.val < v.choose 2 := by simpa [tri,Nat.choose_two_right] using h
      simp [A',padBit,h,w,List.getD,h']
    · simp [A',padBit,h,av]
  rw [hp,show k = Fintype.card K + u by dsimp [u]; omega]
  apply (padSpec hK hn w).trans
  apply Iff.trans _ (choose_colors e col (fun i j => av x (R i j) = true)
    (fun i j h => (sym i j) ▸ h) (dif x))
  apply exists_congr
  intro S
  apply and_congr_right
  intro _
  have aux (i j : Fin v) (h : i.val < j.val) :
      w.getD (tri j+i) false = av x (R (e i) (e j)) := by
    have hb := idx_lt h j.isLt
    rw [Nat.choose_two_right] at hb
    simp [w,List.getD,show tri j+i < v.choose 2 from hb,A,packA_at _ _ _ h]
  constructor <;> intro H i hi j hj hij
  · exact (aux i j hij).symm.trans (H i hi j hj hij)
  · exact (aux i j hij).trans (H i hi j hj hij)

theorem csp {B K : Type} [Fintype K] [DecidableEq K] {D : K → Type} [∀ i, Fintype (D i)]
    (R : ∀ i, D i → ∀ j, D j → Atom B) (sym : ∀ i a j b, R i a j b = R j b i a)
    {n k : ℕ} (hk : Fintype.card K ≤ k) (hK : 2 ≤ Fintype.card K)
    (hn : Fintype.card (Sigma D) + (k-Fintype.card K) ≤ n) :
    Enc n k (fun x => ∃ f : ∀ i, D i, ∀ i j, i ≠ j → av x (R i (f i) j (f j)) = true) := by
  classical
  let E := fun a b : Sigma D => if a.1 = b.1 then Sum.inl false else R a.1 a.2 b.1 b.2
  obtain ⟨A,hA⟩ := encodeGraph Sigma.fst E (fun a b => by simp only [E,@eq_comm _ a.1 b.1,sym a.1 a.2 b.1 b.2])
    (fun x a b h he => by simp [E,he,av] at h) hk hK hn
  refine ⟨A,fun x => (hA x).trans ?_⟩
  constructor
  · rintro ⟨f,hf,h⟩
    let a := fun i => (hf i) ▸ (f i).2
    refine ⟨a,fun i j hij => ?_⟩
    have he (i) : (⟨i,a i⟩ : Sigma D) = f i := by
      apply Sigma.ext (hf i).symm
      simp [a]
    have hh := h i j hij
    rw [← he i,← he j] at hh
    simpa [E,hij] using hh
  · rintro ⟨f,h⟩
    exact ⟨fun i => ⟨i,f i⟩,fun _ => rfl,fun i j hij => by simpa [E,hij] using h i j hij⟩

abbrev Box (I J : Type) := I × J × J
abbrev Want {I J : Type} (x : Input (Box I J)) :=
  ∀ i, ∃ a b, x (i,a,b) false = x (i,a,b) true

def leftR {I J : Type} [DecidableEq I] [DecidableEq J] (i : I) :
    Option Bool → J × Bool → Option Bool → J × Bool → Atom (Box I J)
  | some s, a, none, b => .inr ((i,a.1,b.1),s,a.2)
  | none, b, some s, a => .inr ((i,a.1,b.1),s,a.2)
  | some _, a, some _, b => .inl (decide (a = b))
  | none, _, none, _ => .inl true

def posR {I J : Type} [DecidableEq I] [DecidableEq J] (i : I × Option Bool) (a : J × Bool)
    (j : I × Option Bool) (b : J × Bool) : Atom (Box I J) :=
  if i.1 = j.1 then leftR i.1 i.2 a j.2 b else .inl true

theorem posEnc {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {n k : ℕ} (hk : Fintype.card I * 3 ≤ k) (hK : 2 ≤ Fintype.card I * 3)
    (hn : Fintype.card I * 3 * (Fintype.card J * 2) + (k-Fintype.card I*3) ≤ n) :
    Enc n k (@Want I J) := by
  classical
  have sym (i : I × Option Bool) (a : J × Bool) (j : I × Option Bool) (b : J × Bool) :
      posR i a j b = posR j b i a := by
    rcases i with ⟨i,s⟩
    rcases j with ⟨j,t⟩
    by_cases h : i = j
    · subst j
      cases s <;> cases t <;> simp [posR,leftR,eq_comm]
    · simp [posR,h,Ne.symm h]
  obtain ⟨A,hA⟩ := csp (D := fun _ : I × Option Bool => J × Bool) posR sym
    (by simpa using hk) (by simpa using hK) (by simpa using hn)
  refine ⟨A,fun x => (hA x).trans ?_⟩
  constructor
  · rintro ⟨f,h⟩ i
    have h₁ := h (i,some false) (i,none) (by simp)
    have h₂ := h (i,some true) (i,none) (by simp)
    have h₃ := h (i,some false) (i,some true) (by simp)
    simp [posR,leftR,av] at h₁ h₂ h₃
    rw [← h₃] at h₂
    exact ⟨_,_,h₁.trans h₂.symm⟩
  · intro h
    choose a b hab using h
    let f (i : I × Option Bool) : J × Bool :=
      (if i.2.isSome then a i.1 else b i.1,x (i.1,a i.1,b i.1) false)
    refine ⟨f,?_⟩
    rintro ⟨i,s⟩ ⟨j,t⟩ _
    by_cases hij : i = j
    · subst j
      cases s with
      | none => cases t with
                | none => simp [posR,leftR,av]
                | some t => cases t <;> simp [posR,leftR,av,f,hab]
      | some s => cases t with
                  | none => cases s <;> simp [posR,leftR,av,f,hab]
                  | some t => simp [posR,leftR,av,f]
    · simp [posR,hij,av]

abbrev Dom (I J : Type) : Bool ⊕ (J × J) → Type := Sum.elim (fun _ => I) (fun _ => Bool)

def sameA {I B : Type} [DecidableEq I] (a b : I) : Atom B := .inl (decide (a = b))

def negR {I J : Type} [DecidableEq I] :
    ∀ i, Dom I J i → ∀ j, Dom I J j → Atom (Box I J)
  | .inl _, a, .inl _, b => sameA (I := I) a b
  | .inl s, a, .inr j, b => .inr ((a,j),s,if s then !b else b)
  | .inr j, b, .inl s, a => .inr ((a,j),s,if s then !b else b)
  | .inr _, _, .inr _, _ => .inl true

theorem negEnc {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {n k : ℕ} (hk : 2 + Fintype.card J * Fintype.card J ≤ k)
    (hn : (2 * Fintype.card I + Fintype.card J * Fintype.card J * 2) +
      (k-(2+Fintype.card J*Fintype.card J)) ≤ n) :
    Enc n k (fun x : Input (Box I J) => ¬ Want x) := by
  classical
  let instDom (i : Bool ⊕ J × J) : Fintype (Dom I J i) := by cases i <;> dsimp [Dom] <;> infer_instance
  have hc : Fintype.card (Sigma (Dom I J)) = 2*Fintype.card I + (Fintype.card J*Fintype.card J)*2 := by
    rw [Fintype.card_sigma,Fintype.sum_sum_type]
    simp [Dom, Nat.mul_comm, Nat.mul_two]
  obtain ⟨A,hA⟩ := csp (D := Dom I J) negR (fun i a j b => by
    cases i <;> cases j <;> simp [negR,sameA]
    exact eq_comm) (by simpa using hk)
    (by simp) (by simpa [hc] using hn)
  refine ⟨A,fun x => (hA x).trans ?_⟩
  constructor
  · rintro ⟨f,h⟩ hw
    have he := h (.inl false) (.inl true) (by simp)
    simp [negR,sameA,av] at he
    obtain ⟨a,b,hh⟩ := hw (f (.inl false))
    have h₁ := h (.inl false) (.inr (a,b)) (by simp)
    have h₂ := h (.inl true) (.inr (a,b)) (by simp)
    simp [negR,av] at h₁ h₂
    have he₁ : x (f (.inl false),a,b) false = (f (.inr (a,b)) : Bool) := beq_iff_eq.mp h₁
    rw [← he,← hh,he₁] at h₂
    change (f (.inr (a,b)) : Bool) = !(f (.inr (a,b)) : Bool) at h₂
    exact (show ∀ b : Bool, b ≠ !b by decide) _ h₂
  · intro hw
    simp only [Want,not_forall,not_exists] at hw
    obtain ⟨i,hi⟩ := hw
    let f : ∀ j, Dom I J j := fun j => match j with
      | .inl _ => i
      | .inr z => x (i,z) false
    have he (j : J × J) : x (i,j) true = !(x (i,j) false) := by
      have h := hi j.1 j.2
      cases h₁ : x (i,j) false <;> cases h₂ : x (i,j) true <;> simp_all
    refine ⟨f,fun j l _ => ?_⟩
    cases j with
    | inl s => cases l with
               | inl t => simp [negR,sameA,av,f]
               | inr z => cases s <;> simp [negR,av,f,he]
    | inr z => cases l with
               | inl s => cases s <;> simp [negR,av,f,he]
               | inr w => rfl

abbrev Clause (B : Type) := Finset (Atom B)
abbrev Term (B : Type) := Finset (Clause B)
abbrev Form (B : Type) := Finset (Term B)

def cv {B : Type} (x : Input B) (c : Clause B) := ∃ a ∈ c, av x a = true
def tv {B : Type} (x : Input B) (u : Term B) := ∀ c ∈ u, cv x c
def fv {B : Type} (x : Input B) (f : Form B) := ∃ u ∈ f, tv x u

abbrev Seed (B : Type) := B → Bool × Bool

def planted {B : Type} [DecidableEq B] (z : Seed B) (T : Finset B) : Input B :=
  fun j s => if s = (z j).1 ∨ j ∈ T then (z j).2 else !(z j).2

theorem plant_eq {B : Type} [DecidableEq B] (z : Seed B) (T : Finset B) (j : B) :
    planted z T j false = planted z T j true ↔ j ∈ T := by
  rcases h : z j with ⟨s,b⟩
  cases s <;> cases b <;> by_cases ht : j ∈ T <;> simp [planted,h,ht]

def support {B : Type} [DecidableEq B] (c : Clause B) : Finset B :=
  c.biUnion (fun a => match a with | .inl _ => ∅ | .inr (j,_,_) => {j})

theorem in_support {B : Type} [DecidableEq B] {j : B} {c : Clause B} :
    j ∈ support c ↔ ∃ s b, Sum.inr (j,s,b) ∈ c := by
  constructor
  · rintro h
    obtain ⟨a,ha,hh⟩ := mem_biUnion.mp h
    rcases a with a | ⟨l,s,b⟩
    · simp at hh
    · simp only [mem_singleton] at hh
      exact hh ▸ ⟨s,b,ha⟩
  · rintro ⟨s,b,ha⟩
    exact mem_biUnion.mpr ⟨_,ha,mem_singleton_self _⟩

def immortal {B : Type} [DecidableEq B] (z : Seed B) (c : Clause B) :=
  ∀ T, cv (planted z T) c

theorem thin {B : Type} [Fintype B] [DecidableEq B] (cs : Finset (Clause B)) (t : ℕ)
    (hs : cs.card < 2^t) :
    ∃ z : Seed B, ∀ c ∈ cs, (support c).card ≤ 4*t ∨ immortal z c := by
  classical
  let bad (c : Clause B) := (univ : Finset (Seed B)).filter
    (fun z => 4*t < (support c).card ∧ ¬ immortal z c)
  have estimate (c : Clause B) : (bad c).card * 2^t ≤ 4^(Fintype.card B) := by
    by_cases hw : 4*t < (support c).card
    · obtain ⟨U,hU,hu⟩ := exists_subset_card_eq hw.le
      have sel (j : U) := in_support.mp (hU j.2)
      choose s b hh using sel
      let opts (j : B) : Finset (Bool × Bool) :=
        if h : j ∈ U then univ.erase (s ⟨j,h⟩,b ⟨j,h⟩) else univ
      have hsub : bad c ⊆ Fintype.piFinset opts := by
        intro z hz
        apply Fintype.mem_piFinset.mpr
        intro j
        by_cases hj : j ∈ U
        · simp only [opts,hj,↓reduceDIte,mem_erase,mem_univ,and_true]
          intro he
          apply (mem_filter.mp hz).2.2
          intro T
          exact ⟨_,hh ⟨j,hj⟩,by simp [av,planted,he]⟩
        · simp [opts,hj]
      have cardOpts (j : B) : (opts j).card = if j ∈ U then 3 else 4 := by
        by_cases h : j ∈ U <;> simp [opts,h]
      have hcount := card_le_card hsub
      rw [Fintype.card_piFinset] at hcount
      simp only [cardOpts,prod_ite] at hcount
      have he : (univ.filter (fun j => j ∉ U)) = Uᶜ := by ext; simp
      simp [he,card_compl,hu] at hcount
      have hle : U.card ≤ Fintype.card B := card_le_univ _
      have ha := Nat.pow_le_pow_left (show 3^4 * 2 ≤ 4^4 by decide) t
      rw [mul_pow,← pow_mul,← pow_mul] at ha
      calc
        _ ≤ (3^(4*t) * 4^(Fintype.card B-4*t))*2^t := Nat.mul_le_mul_right _ hcount
        _ = (3^(4*t)*2^t)*4^(Fintype.card B-4*t) := by ring
        _ ≤ 4^(4*t)*4^(Fintype.card B-4*t) := Nat.mul_le_mul_right _ ha
        _ = _ := by rw [← pow_add]; congr 1; omega
    · simp [bad,hw]
  by_contra! h
  have sub : (univ : Finset (Seed B)) ⊆ cs.biUnion bad := by
    intro z _
    obtain ⟨c,hc,hw,hf⟩ := h z
    exact mem_biUnion.mpr ⟨c,hc,mem_filter.mpr ⟨mem_univ _,hw,hf⟩⟩
  have hh := Nat.mul_le_mul_right (2^t) ((card_le_card sub).trans card_biUnion_le)
  rw [sum_mul] at hh
  have hh' := hh.trans (sum_le_sum (fun c _ => estimate c))
  simp [Seed] at hh'
  have := Nat.mul_lt_mul_of_pos_right hs (show 0 < 4^Fintype.card B by positivity)
  nlinarith only [this,hh']

def hit {B : Type} [DecidableEq B] (b : ℕ) (P : Finset B → Prop) := ∀ T, ¬ P T →
  ∃ A : Finset B, A.card ≤ b ∧ ∀ S, T ⊆ S → P S → ∃ v ∈ A, v ∈ S ∧ v ∉ T

theorem count_hit {B : Type} [Fintype B] [DecidableEq B] {b k : ℕ} {P : Finset B → Prop} [DecidablePred P] (H : hit b P)
    (hs : ∀ T, P T → k ≤ T.card) :
    ((univ.powersetCard k).filter P).card ≤ b^k := by
  classical
  let F := fun T : Finset B => (univ.powersetCard k).filter (fun S => T ⊆ S ∧ P S)
  have aux (d : ℕ) (T : Finset B) (hd : T.card + d = k) : (F T).card ≤ b^d := by
    induction d generalizing T with
    | zero =>
      simp only [pow_zero]
      apply card_le_one.mpr
      intro a ha c hc
      obtain ⟨hma, hTa, _⟩ := mem_filter.mp ha
      obtain ⟨hmc, hTc, _⟩ := mem_filter.mp hc
      exact (eq_of_subset_of_card_le hTa (by have := (mem_powersetCard.mp hma).2; omega)).symm.trans
        (eq_of_subset_of_card_le hTc (by have := (mem_powersetCard.mp hmc).2; omega))
    | succ d ih =>
      obtain ⟨A,ha,hA⟩ := H T (fun hh => by have := hs T hh; omega)
      let B := A \ T
      have hsub : F T ⊆ B.biUnion (fun v => F (insert v T)) := by
        intro S hS
        obtain ⟨hm,hT,hP⟩ := mem_filter.mp hS
        obtain ⟨v,hv,hvS,hvT⟩ := hA S hT hP
        exact mem_biUnion.mpr ⟨v,mem_sdiff.mpr ⟨hv,hvT⟩,mem_filter.mpr
          ⟨hm,insert_subset hvS hT,hP⟩⟩
      calc
        _ ≤ _ := card_le_card hsub
        _ ≤ _ := card_biUnion_le
        _ ≤ ∑ _v ∈ B, b^d := sum_le_sum fun v hv => ih (insert v T) (by
          rw [card_insert_of_notMem (mem_sdiff.mp hv).2]; omega)
        _ ≤ b ^ (d+1) := by
          simpa [pow_succ,Nat.mul_comm] using Nat.mul_le_mul_right (b^d)
            ((card_le_card (sdiff_subset (t := T))).trans ha)
  simpa [F] using aux k ∅ (by simp)

theorem biBound {α β : Type} [DecidableEq β] (S : Finset α) (f : α → Finset β)
    {m : ℕ} (h : ∀ a ∈ S, (f a).card ≤ m) : (S.biUnion f).card ≤ S.card*m := by
  calc
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _a ∈ S, m := sum_le_sum h
    _ = _ := by simp

theorem hard {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {t : ℕ} (ht : Fintype.card I = t) (hj : 8*t ≤ Fintype.card J * Fintype.card J)
    (f : Form (Box I J)) (hf : ∀ x, fv x f ↔ Want x)
    (hs : f.card < 2^t) (hc : (f.biUnion id).card < 2^t) (ht' : 0 < t) : False := by
  classical
  obtain ⟨z,hz⟩ := thin _ _ hc
  let P (u : Term (Box I J)) (T : Finset (Box I J)) := tv (planted z T) u
  have cert (u) (hu : u ∈ f) {T} (hp : P u T) : t ≤ T.card := by
    have h := (hf _).mp ⟨_,hu,hp⟩
    have sub : (univ : Finset I) ⊆ T.image Prod.fst := by
      intro i _
      obtain ⟨a,b,hab⟩ := h i
      exact mem_image.mpr ⟨_,(plant_eq _ _ _).mp hab,rfl⟩
    simpa [ht] using (card_le_card sub).trans card_image_le
  have hitU (u) (hu : u ∈ f) : hit (4*t) (P u) := by
    intro T ht₁
    change ¬∀ c ∈ u, cv (planted z T) c at ht₁
    push Not at ht₁
    obtain ⟨c,hcu,hcT⟩ := ht₁
    have hw := (hz c (mem_biUnion.mpr ⟨u,hu,hcu⟩)).resolve_right (fun h => hcT (h T))
    refine ⟨support c,hw,?_⟩
    intro S hTS hS
    obtain ⟨a,ha,htS⟩ := hS c hcu
    rcases a with b | ⟨j,s,b⟩
    · exact (hcT ⟨_,ha,htS⟩).elim
    · refine ⟨j,in_support.mpr ⟨s,b,ha⟩,?_⟩
      by_contra! he
      have hj' : j ∈ S ↔ j ∈ T := ⟨he,fun h => hTS h⟩
      exact hcT ⟨_,ha,by simpa only [av,planted,hj'] using htS⟩
  let graph (g : I → J × J) := univ.image (fun i => (i,g i))
  have memG (g : I → J × J) (i : I) : (i,g i) ∈ graph g := mem_image_of_mem _ (mem_univ i)
  have inj : Function.Injective graph := by
    intro g l he
    funext i
    obtain ⟨k,_,hh⟩ := mem_image.mp (he ▸ memG g i : (i,g i) ∈ graph l)
    exact (congrArg Prod.snd hh).symm.trans (congrArg l (congrArg Prod.fst hh))
  let fam (u : Term (Box I J)) := (univ.powersetCard t).filter (P u)
  have sub : univ.image graph ⊆ f.biUnion fam := by
    intro S hS
    obtain ⟨g,_,rfl⟩ := mem_image.mp hS
    have hw : Want (planted z (graph g)) := fun i =>
      ⟨(g i).1,(g i).2,(plant_eq _ _ _).mpr (memG _ _)⟩
    obtain ⟨u,hu,hh⟩ := (hf _).mpr hw
    refine mem_biUnion.mpr ⟨u,hu,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,hh⟩⟩
    simp [graph,card_image_of_injective _ (show Function.Injective (fun i => (i,g i)) from
      fun _ _ h => congrArg Prod.fst h),ht]
  have hcard := (card_le_card sub).trans (biBound _ _ (fun u hu => count_hit (hitU u hu) (fun _ => cert u hu)))
  simp only [card_image_of_injective _ inj,card_univ,Fintype.card_fun,Fintype.card_prod,ht] at hcard
  have hlt := Nat.mul_lt_mul_of_pos_right hs (show 0 < (4*t)^t by positivity)
  rw [← mul_pow] at hlt
  have ha : 2*(4*t) ≤ Fintype.card J*Fintype.card J := by omega
  exact (Nat.not_lt_of_ge ((Nat.pow_le_pow_left ha t).trans hcard)) hlt

def Simple {B : Type} (p : Input B → Prop) := ∃ a, ∀ x, av x a = true ↔ p x

def Conj {B : Type} (m : ℕ) (p : Input B → Prop) :=
  ∃ u : Term B, u.card ≤ m ∧ ∀ x, tv x u ↔ p x

def Normal {B : Type} (l m : ℕ) (p : Input B → Prop) :=
  ∃ f : Form B, f.card ≤ l ∧ (∀ u ∈ f, u.card ≤ m) ∧ ∀ x, fv x f ↔ p x

def layer (p : ℕ → α → Prop) (v : Bool) (S : Finset ℕ) (x : α) :=
  if v then ∃ i ∈ S, p i x else ∀ i ∈ S, p i x

theorem simpleConj {B : Type} {p : Input B → Prop} (h : Simple p) {m : ℕ} (hm : 1 ≤ m) :
    Conj m p := by
  classical
  obtain ⟨a,ha⟩ := h
  exact ⟨{{a}},by simpa using hm,by simpa only [tv,cv,mem_singleton,forall_eq,exists_eq_left] using ha⟩

theorem conjNormal {B : Type} {p : Input B → Prop} {m l : ℕ} (h : Conj m p) (hl : 1 ≤ l) :
    Normal l m p := by
  classical
  obtain ⟨u,hu,he⟩ := h
  exact ⟨{u},by simpa using hl,by simpa using hu,by simpa [fv] using he⟩

theorem collect1 {B : Type} {p : ℕ → Input B → Prop} {q : Input B → Prop}
    {v : Bool} {S : Finset ℕ} {m : ℕ} (hm : 1 ≤ m) (hs : S.card ≤ m)
    (hp : ∀ i ∈ S, Simple (p i)) (hq : ∀ x, q x ↔ layer p v S x) : Conj m q := by
  classical
  let a (i : ℕ) := if h : i ∈ S then (hp i h).choose else Sum.inl false
  have ha (i) (hi : i ∈ S) (x) : av x (a i) = true ↔ p i x := by
    simpa [a,hi] using (hp i hi).choose_spec x
  cases v
  · refine ⟨S.image (fun i => {a i}),card_image_le.trans hs,fun x => Iff.trans ?_ (hq x).symm⟩
    simp only [tv,cv,layer,Bool.false_eq_true,ite_false,forall_mem_image,mem_singleton,exists_eq_left]
    exact (forall_congr' fun i => forall_congr' (fun hi : i ∈ S => ha i hi x))
  · refine ⟨{S.image a},by simpa using hm,fun x => Iff.trans ?_ (hq x).symm⟩
    simp only [tv,cv,layer,ite_true,mem_singleton,forall_eq,exists_mem_image]
    exact exists_congr fun i => and_congr_right (fun hi : i ∈ S => ha i hi x)

theorem collect2 {B : Type} {p : ℕ → Input B → Prop} {q : Input B → Prop}
    {v : Bool} {S : Finset ℕ} {m : ℕ} (hm : 1 ≤ m) (hs : S.card ≤ m)
    (hp : ∀ i ∈ S, Conj m (p i)) (hq : ∀ x, q x ↔ layer p v S x) : Normal m (m*m) q := by
  classical
  let u (i : ℕ) := if h : i ∈ S then (hp i h).choose else ∅
  have hc (i) (hi : i ∈ S) : (u i).card ≤ m := by simpa [u,hi] using (hp i hi).choose_spec.1
  have hu (i) (hi : i ∈ S) (x) : tv x (u i) ↔ p i x := by
    simpa [u,hi] using (hp i hi).choose_spec.2 x
  cases v
  · apply conjNormal _ hm
    refine ⟨S.biUnion u,(biBound S u hc).trans (Nat.mul_le_mul_right _ hs),fun x => Iff.trans ?_ (hq x).symm⟩
    constructor
    · intro h i hi
      exact (hu i hi x).mp (fun c hc => h c (mem_biUnion.mpr ⟨i,hi,hc⟩))
    · intro h c hc
      obtain ⟨i,hi,hc⟩ := mem_biUnion.mp hc
      exact (hu i hi x).mpr (h i hi) c hc
  · refine ⟨S.image u,card_image_le.trans hs,?_,fun x => Iff.trans ?_ (hq x).symm⟩
    · intro a ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      exact (hc i hi).trans (Nat.le_mul_of_pos_left _ hm)
    · simpa [fv,layer] using (exists_congr fun i => exists_congr (fun hi : i ∈ S => hu i hi x))

theorem collect3 {B : Type} {p : ℕ → Input B → Prop} {q : Input B → Prop}
    {S : Finset ℕ} {m : ℕ} (hs : S.card ≤ m) (hp : ∀ i ∈ S, Normal m (m*m) (p i))
    (hq : ∀ x, q x ↔ layer p true S x) : Normal (m*m) (m*m) q := by
  classical
  let f (i : ℕ) := if h : i ∈ S then (hp i h).choose else ∅
  have hc (i) (hi : i ∈ S) : (f i).card ≤ m := by simpa [f,hi] using (hp i hi).choose_spec.1
  have hu (i) (hi : i ∈ S) (x) : fv x (f i) ↔ p i x := by
    simpa [f,hi] using (hp i hi).choose_spec.2.2 x
  refine ⟨S.biUnion f,(biBound S f hc).trans (Nat.mul_le_mul_right _ hs),?_,fun x => Iff.trans ?_ (hq x).symm⟩
  · intro u h
    obtain ⟨i,hi,hu⟩ := mem_biUnion.mp h
    exact (hp i hi).choose_spec.2.1 u (by simpa [f,hi] using hu)
  · constructor
    · rintro ⟨u,hu',hv⟩
      obtain ⟨i,hi,hu'⟩ := mem_biUnion.mp hu'
      exact ⟨i,hi,(hu i hi x).mp ⟨u,hu',hv⟩⟩
    · rintro ⟨i,hi,hp'⟩
      obtain ⟨u,hm,hv⟩ := (hu i hi x).mpr hp'
      exact ⟨u,mem_biUnion.mpr ⟨i,hi,hm⟩,hv⟩

theorem normalForm {B : Type} (p : ℕ → Input B → Prop) (d : ℕ → ℕ) (o m : ℕ)
    (hm : 1 ≤ m) (hd : d o ≤ 3)
    (rule : ∀ j, Simple (p j) ∨ ∃ S v, S.card ≤ m ∧ 0 < d j ∧
      (∀ i ∈ S, d i < d j) ∧ (j = o → v = true) ∧ ∀ x, p j x ↔ layer p v S x) :
    Normal (m*m) (m*m) (p o) := by
  have h₀ (i) (hi : d i = 0) : Simple (p i) := by
    rcases rule i with h | ⟨_,_,_,hp,_⟩
    · exact h
    · omega
  have h₁ (i) (hi : d i ≤ 1) : Conj m (p i) := by
    rcases rule i with h | ⟨S,v,hs,_,hlt,_,hh⟩
    · exact simpleConj h hm
    · exact collect1 hm hs (fun j hj => h₀ j (by have := hlt j hj; omega)) hh
  have hmm : 1 ≤ m*m := Nat.mul_pos hm hm
  have h₂ (i) (hi : d i ≤ 2) : Normal m (m*m) (p i) := by
    rcases rule i with h | ⟨S,v,hs,_,hlt,_,hh⟩
    · exact conjNormal (simpleConj h hmm) hm
    · exact collect2 hm hs (fun j hj => h₁ j (by have := hlt j hj; omega)) hh
  rcases rule o with h | ⟨S,v,hs,_,hlt,hv,hh⟩
  · exact conjNormal (simpleConj h hmm) hmm
  · rw [hv rfl] at hh
    exact collect3 hs (fun j hj => h₂ j (by have := hlt j hj; omega)) hh

def phase (C : Circuit) (N : ℕ) : Bool :=
  match C.gates[C.output-N]? with
  | some g => match g.op with | .and => false | _ => true
  | none => true

def gateJoin (op : GateOp) (b : Bool) :=
  match op with | .and => !b | _ => b

theorem gateLayer {op : GateOp} (hop : op = .and ∨ op = .or) (b : Bool) (l : List ℕ)
    (f : ℕ → ℕ) (w : ℕ → Bool) :
    op.eval (l.map (fun i => w (f i))) = b ↔
    layer (fun i (_ : Unit) => w i = b) (gateJoin op b) (l.map f).toFinset () := by
  rcases hop with rfl | rfl <;> cases b <;>
    simp [layer,gateJoin,GateOp.eval,List.all_eq_false,List.any_eq_false]

theorem leFold (l : List ℕ) {j : ℕ} (hj : j ∈ l) : j ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hj
  | cons a l ih =>
    rcases List.mem_cons.mp hj with rfl | h
    · exact Nat.le_max_left _ _
    · exact (ih h).trans (Nat.le_max_right _ _)

theorem circuitForm {B : Type} (C : Circuit) (N : ℕ) (src : List (Atom B)) (hlen : src.length = N)
    (ops : ∀ g ∈ C.gates, g.op = .and ∨ g.op = .or) (depth : C.depth N ≤ 3) :
    let m := N+C.size+1
    Normal (m*m) (m*m) (fun x => C.eval (src.map (av x)) = phase C N) := by
  classical
  let b := phase C N
  let bad := N+C.size
  let W (i : ℕ) (x : Input B) := (C.wires (src.map (av x))).getD i false
  let D (i : ℕ) := (C.depths N).getD i 0
  let wf := fun (g : Gate) (y : ℕ → Bool) => g.op.eval (g.inputs.map y)
  let df := fun (g : Gate) (y : ℕ → ℕ) => (g.inputs.map y).foldr max 0 + 1
  have lx (x : Input B) : (src.map (av x)).length = N := by simpa using hlen
  have hlW (x : Input B) : (C.wires (src.map (av x))).length = bad := by
    change (run wf false _ _).length = _
    rw [run_len,lx]; rfl
  have hlD : (C.depths N).length = bad := by
    change (run df 0 _ _).length = _
    rw [run_len,List.length_replicate]; rfl
  have wb (x : Input B) : W bad x = false := List.getD_eq_default _ _ (hlW x).le
  have db : D bad = 0 := List.getD_eq_default _ _ hlD.le
  apply normalForm (fun i x => W i x = b) D C.output (bad+1) (by omega) depth
  intro k
  by_cases hk : k < N
  · left
    let a := src.getD k (.inl false)
    have ha (x : Input B) : W k x = av x a := by
      change (run wf false _ _).getD _ _ = _
      rw [run_input _ _ _ _ _ (by rwa [lx])]
      exact List.getD_map src (.inl false) (av x)
    cases hb : b
    · exact ⟨negA a,fun x => by simp [av_neg,ha]⟩
    · exact ⟨a,fun x => by simp [ha]⟩
  by_cases hv : k < bad
  · right
    let j := k-N
    have hj : j < C.gates.length := by change k < N+C.gates.length at hv; dsimp [j]; omega
    let g := C.gates[j]
    have hg : C.gates[j]? = some g := List.getElem?_eq_getElem hj
    have hk' : N+j = k := by dsimp [j]; omega
    let ref := fun i => if i < k then i else bad
    let S := (g.inputs.map ref).toFinset
    have hS : S ⊆ range (bad+1) := by
      intro i hi
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
      simp only [mem_range,ref]
      split <;> omega
    have heD : D k = (g.inputs.map (fun i => D (ref i))).foldr max 0 + 1 := by
      have h := run_gate df 0 C.gates (List.replicate N 0) j g hg
      rw [List.length_replicate,hk'] at h
      change (run df 0 _ _).getD k 0 = _
      rw [h]
      change (g.inputs.map _).foldr max 0 + 1 = _
      congr 3
      funext i
      by_cases hi : i < k
      · simp only [ref,hi,↓reduceIte]; rfl
      · simp only [ref,hi,↓reduceIte,db]
    refine ⟨S,gateJoin g.op b,(card_le_card hS).trans (by simp),by omega,?_,?_,?_⟩
    · intro i hi
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
      rw [heD]
      exact Nat.lt_succ_of_le (leFold _ (List.mem_map_of_mem ha))
    · intro he
      change gateJoin g.op (phase C N) = true
      rw [phase,← he,show k-N = j by rfl,hg]
      rcases ops g (List.mem_of_getElem? hg) with h | h <;> simp [h,gateJoin]
    · intro x
      have h := run_gate wf false C.gates (src.map (av x)) j g hg
      rw [lx,hk'] at h
      have heW : W k x = g.op.eval (g.inputs.map (fun i => W (ref i) x)) := by
        change (run wf false _ _).getD k false = _
        rw [h]
        change g.op.eval (g.inputs.map _) = _
        congr 2
        funext i
        by_cases hi : i < k
        · simp [ref,hi,W]; rfl
        · simp [ref,hi,wb]
      rw [heW]
      exact gateLayer (ops g (List.mem_of_getElem? hg)) b _ ref (fun i => W i x)
  · left
    have h (x : Input B) : W k x = false := List.getD_eq_default _ _ (by rw [hlW]; omega)
    exact ⟨.inl (!b),fun x => by cases hb : b <;> simp [av,h]⟩

theorem flipSpec (b : Bool) (P : Prop) (h : b = true ↔ ¬P) : b = false ↔ P := by
  classical
  cases b <;> simp_all

theorem combine {n k t : ℕ} {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (hp : Enc n k (@Want I J)) (hn : Enc n k (fun x : Input (Box I J) => ¬ Want x))
    (ht : Fintype.card I = t) (hJ : 8*t ≤ Fintype.card J*Fintype.card J) (ht' : 0 < t)
    (C : Circuit) (ops : ∀ g ∈ C.gates, g.op = .and ∨ g.op = .or)
    (depth : C.depth (2*n.choose 2) ≤ 3)
    (spec : ∀ x : List Bool, x.length = n.choose 2 →
      (C.eval (x ++ x.map (fun b => !b)) = true ↔ Clq n k x)) :
    2^t ≤ (2*n.choose 2+C.size+1)^4 := by
  classical
  let N := 2*n.choose 2
  let m := N+C.size+1
  have enc : Enc n k (fun x : Input (Box I J) => if phase C N then Want x else ¬Want x) := by
    cases phase C N <;> assumption
  obtain ⟨A,hA⟩ := enc
  let src := List.ofFn (fun p : Fin (n.choose 2) => A p)
  have hs : (src ++ src.map negA).length = N := by simp [src,N,two_mul]
  obtain ⟨f,hf,hu,he⟩ := circuitForm C N _ hs ops depth
  have hv (x : Input (Box I J)) : fv x f ↔ Want x := by
    rw [he x]
    let w := List.ofFn (fun p : Fin (n.choose 2) => av x (A p))
    have h : (src ++ src.map negA).map (av x) = w ++ w.map (!·) := by
      simp only [List.map_append,src,List.map_ofFn,w,Function.comp_def,av_neg]
    change C.eval ((src ++ src.map negA).map (av x)) = phase C N ↔ Want x
    rw [h]
    have hs' := (spec w (by simp [w])).trans (hA x)
    change _ ↔ (if phase C N then Want x else ¬Want x) at hs'
    cases hb : phase C N
    · exact flipSpec _ _ (by simpa only [hb,Bool.false_eq_true,ite_false] using hs')
    · simpa only [hb,ite_true] using hs'
  by_contra! hl
  have hb : m*m*(m*m) < 2^t := by simpa [m,N,pow_succ,Nat.mul_assoc] using hl
  have hm : 1 ≤ m*m := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  exact hard ht hJ f hv (lt_of_le_of_lt (hf.trans (Nat.le_mul_of_pos_left _ hm)) hb)
    (lt_of_le_of_lt ((biBound f id hu).trans (Nat.mul_le_mul_right _ hf)) hb) ht'

theorem radius (n : ℕ) (hn : 128*((2^40)+1)^3 ≤ n) :
    ∃ r : ℕ, 2^40 ≤ r ∧ 128*r^3 ≤ n ∧ n ≤ 1024*r^3 := by
  have ex : ∃ j : ℕ, n < 128*(j+1)^3 := ⟨n,by nlinarith [Nat.zero_le (n^3),Nat.zero_le (n^2)]⟩
  let r := Nat.find ex
  have h := Nat.find_spec ex
  change n < 128*(r+1)^3 at h
  have hr : 2^40 ≤ r := by
    by_contra! ht
    have he := Nat.pow_le_pow_left (show r+1 ≤ 2^40+1 by omega) 3
    omega
  refine ⟨r,hr,?_,?_⟩
  · have hh := Nat.find_min ex (m := r-1) (show r-1 < r by omega)
    simpa [show r-1+1 = r by omega] using Nat.le_of_not_gt hh
  · nlinarith [Nat.pow_le_pow_left (show r+1 ≤ 2*r by omega) 3]

theorem numeric {r n s : ℕ} (hr : 2^40 ≤ r) (hn : n ≤ 1024*r^3)
    (hb : 2^(r*r) ≤ (2*n.choose 2+s+1)^4) :
    (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ)/2 + 1/14)) ≤ (s : ℝ) := by
  let l := r*r/16
  have hl : 20+6*r ≤ l := by
    have : 512*r ≤ r*r := Nat.mul_le_mul_right _ (by omega : 512 ≤ r)
    dsimp [l]; omega
  have hx : (n : ℝ)^((1 : ℝ)/2 + 1/14) ≤ (l : ℝ) := by
    have hr' : (2:ℝ)^40 ≤ r := by exact_mod_cast hr
    have hn' : (n:ℝ) ≤ 1024*(r:ℝ)^3 := by exact_mod_cast hn
    have hlin : r*r ≤ 32*l := by dsimp [l]; omega
    have hlin' : (r:ℝ)^2 ≤ 32*l := by exact_mod_cast (by simpa [pow_two] using hlin : r^2 ≤ 32*l)
    have hc : (1024:ℝ)^4 * 32^7 ≤ (r:ℝ)^2 := by
      calc
        _ ≤ ((2:ℝ)^40)^2 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by positivity) hr' 2
    have h1 := mul_le_mul_of_nonneg_right hc (show 0 ≤ (r:ℝ)^12 by positivity)
    have h2 := pow_le_pow_left₀ (by positivity) hlin' 7
    have h3 := pow_le_pow_left₀ (by positivity) hn' 4
    have h4 : (n:ℝ)^4 ≤ (l:ℝ)^7 := by
      nlinarith only [h1,h2,h3]
    calc
      _ = ((n:ℝ)^4)^((1:ℝ)/7) := by
        rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ ((l:ℝ)^7)^((1:ℝ)/7) := Real.rpow_le_rpow (by positivity) h4 (by norm_num)
      _ = _ := by rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)]; norm_num
  have hpow (a : ℕ) : a ≤ 2^a := by
    induction a with
    | zero => decide
    | succ a ih => rw [pow_succ]; have := Nat.two_pow_pos a; omega
  have hN : 2*n.choose 2 ≤ 2^l := by
    have hc : 2*n.choose 2 ≤ n^2 := by
      rw [Nat.choose_two_right,pow_two]
      have hh := Nat.mul_le_mul_left n (Nat.sub_le n 1)
      omega
    apply hc.trans
    calc
      n^2 ≤ (1024*(2^r)^3)^2 := Nat.pow_le_pow_left (hn.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hpow r) 3))) 2
      _ = 2^(20+6*r) := by rw [mul_pow,← pow_mul,← pow_mul,pow_add]; congr 1; ring
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hl
  have hsize : 2^l ≤ s := by
    by_contra! hh
    have hsum : 2*n.choose 2+s+1 ≤ 2^(l+1) := by rw [pow_succ]; omega
    have hsmall : (l+1)*4 < r*r := by dsimp [l]; omega
    have hbad := hb.trans (Nat.pow_le_pow_left hsum 4)
    rw [← pow_mul] at hbad
    exact (Nat.not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1 < 2) hsmall)) hbad
  calc
    _ ≤ (2:ℝ)^(l:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hx
    _ = (2:ℝ)^l := Real.rpow_natCast _ _
    _ ≤ _ := by exact_mod_cast hsize

theorem finish {r n : ℕ} (hr : 2^40 ≤ r) (hl : 128*r^3 ≤ n) (hn : n ≤ 1024*r^3)
    (C : Circuit) (ops : ∀ g ∈ C.gates, g.op = .and ∨ g.op = .or)
    (depth : C.depth (2*n.choose 2) ≤ 3)
    (spec : ∀ x : List Bool, x.length = n.choose 2 →
      (C.eval (x ++ x.map (fun b => !b)) = true ↔ Clq n ((n+1)/2) x)) :
    (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ)/2 + 1/14)) ≤ (C.size : ℝ) := by
  have hr1 : 1 ≤ r := by omega
  have ht : 0 < r*r := Nat.mul_pos hr1 hr1
  have hrr : r*r ≤ r^3 := by nlinarith [Nat.mul_le_mul_left (r*r) hr1]
  apply numeric hr hn
  apply combine (I := Fin (r*r)) (J := Fin (4*r)) _ _ (Fintype.card_fin _)
    (by simp only [Fintype.card_fin]; nlinarith) ht C ops depth spec
  · apply posEnc <;> simp only [Fintype.card_fin] <;> ring_nf <;> ring_nf at hrr ht <;> omega
  · apply negEnc <;> simp only [Fintype.card_fin] <;> ring_nf <;> ring_nf at hrr ht <;> omega

end Core
end PEqualNP.Outside.L_clb_863

theorem PEqualNP.Outside.L_clb_863 : ∃ e : ℝ, 0 < e ∧ ∃ n0 : ℕ, ∀ (n : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), n0 ≤ n →
  (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) →
  C.depth (2 * n.choose 2) ≤ 3 →
  (∀ x : List Bool, x.length = n.choose 2 →
    (C.eval (x ++ x.map (fun b => !b)) = true ↔
      ∃ S : Finset (Fin n), S.card = ((n + 1) / 2) ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
        x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) →
  (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 2 + e)) ≤ (C.size : ℝ) := by
  refine ⟨1/14,by norm_num,128*((2^40)+1)^3,?_⟩
  intro n C hn ops depth spec
  obtain ⟨r,hr,hl,hu⟩ := PEqualNP.Outside.L_clb_863.radius n hn
  exact PEqualNP.Outside.L_clb_863.finish hr hl hu C ops depth spec
