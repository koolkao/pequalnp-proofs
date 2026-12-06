import PEqualNP.Defs
namespace PEqualNP.Outside.L_clb_869

namespace Gadget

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

private noncomputable def pack {n : ℕ} (R : Fin n → Fin n → Prop) : List Bool := by
  classical
  exact List.ofFn fun p : Fin (n.choose 2) =>
    decide (∃ i j : Fin n, i < j ∧ j.val.choose 2 + i.val = p.val ∧ R i j)

private theorem read_pack {n : ℕ} (R : Fin n → Fin n → Prop) (i j : Fin n) (h : i < j) :
    (pack R).getD (j.val.choose 2 + i.val) false = true ↔ R i j := by
  classical
  have hb := idx_lt (show i.val < j.val from h) j.isLt
  simp only [pack, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hb,
    Option.getD_some, decide_eq_true_eq]
  constructor
  · rintro ⟨k,l,hkl,he,hr⟩
    obtain ⟨hk,hl⟩ := idx_unique hkl h he
    simpa [Fin.ext hk, Fin.ext hl] using hr
  · exact fun hr => ⟨i,j,h,rfl,hr⟩

private theorem local_pack {n : ℕ} {X Y : Type} (R : X → Y → Fin n → Fin n → Prop)
    (H : ∀ i j, (∀ x x' y, R x y i j ↔ R x' y i j) ∨
      (∀ x y y', R x y i j ↔ R x y' i j)) (p : ℕ) :
    (∀ x x' y, (pack (R x y)).getD p false = (pack (R x' y)).getD p false) ∨
    (∀ x y y', (pack (R x y)).getD p false = (pack (R x y')).getD p false) := by
  classical
  by_cases hp : ∃ i j : Fin n, i < j ∧ j.val.choose 2 + i.val = p
  · obtain ⟨i,j,h,rfl⟩ := hp
    rcases H i j with hl | hr
    · left
      intro x x' y
      exact Bool.eq_iff_iff.mpr ((read_pack _ i j h).trans ((hl _ _ _).trans (read_pack _ i j h).symm))
    · right
      intro x y y'
      exact Bool.eq_iff_iff.mpr ((read_pack _ i j h).trans ((hr _ _ _).trans (read_pack _ i j h).symm))
  · have hz (x y) : (pack (R x y)).getD p false = false := by
      by_cases hb : p < n.choose 2
      · have hn : ¬ ∃ i j : Fin n, i < j ∧ j.val.choose 2 + i.val = p ∧ R x y i j :=
          fun ⟨i,j,h,he,_⟩ => hp ⟨i,j,h,he⟩
        simp [pack, List.getD_eq_getElem?_getD, hb, hn]
      · apply List.getD_eq_default
        simpa [pack] using Nat.le_of_not_gt hb
    left
    exact fun x x' y => (hz x y).trans (hz x' y).symm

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

abbrev Cube (b : ℕ) := Fin b → Bool
private abbrev V (b : ℕ) := (Unit ⊕ Fin b) ⊕ (Fin b × Bool)
private abbrev K (b : ℕ) := Bool ⊕ Fin b
private def col {b} : V b → K b
  | .inl (.inl _) => .inl false
  | .inl (.inr _) => .inl true
  | .inr (i,_) => .inr i
private def rule {b} (x : Cube b) (y : Bool × Cube b) : V b → V b → Prop
  | .inl (.inl _), .inr (i,t) => x i = t
  | .inl (.inr j), .inr (i,t) => if y.1 then y.2 i = t else i = j → y.2 i ≠ t
  | _, _ => True
private def edge {b} (x : Cube b) (y : Bool × Cube b) (u v : V b) :=
  col u ≠ col v ∧ rule x y u v ∧ rule x y v u
private theorem localEdge {b} (u v : V b) :
    (∀ x x' y, edge x y u v ↔ edge x' y u v) ∨
    (∀ x y y', edge x y u v ↔ edge x y' u v) := by
  rcases u with (_|_) | ⟨_,_⟩ <;> rcases v with (_|_) | ⟨_,_⟩ <;>
    first | left; intros; rfl | right; intros; rfl

private def pick {b} (j : Fin b) (x : Cube b) : K b → V b
  | .inl false => .inl (.inl ())
  | .inl true => .inl (.inr j)
  | .inr i => .inr (i,x i)
private theorem pickC {b} (j : Fin b) (x : Cube b) (k : K b) : col (pick j x k) = k := by
  rcases k with (_|_) | _ <;> rfl

private theorem choiceSpec {b} (hb : 0 < b) (x : Cube b) (y : Bool × Cube b) :
    (∃ f : K b → V b, (∀ k, col (f k) = k) ∧ ∀ k l, k ≠ l → edge x y (f k) (f l)) ↔
    (if y.1 then x = y.2 else x ≠ y.2) := by
  constructor
  · rintro ⟨f,hf,he⟩
    have ha : f (.inl false) = .inl (.inl ()) := by
      have h := hf (.inl false)
      rcases e : f (.inl false) with (_|_) | ⟨_,_⟩ <;> simp_all [col]
    have hs : ∃ j, f (.inl true) = .inl (.inr j) := by
      have h := hf (.inl true)
      rcases e : f (.inl true) with (_|j) | ⟨_,_⟩ <;> simp_all [col]
    obtain ⟨j,hj⟩ := hs
    have bit (i : Fin b) : f (.inr i) = .inr (i,x i) := by
      have h := hf (.inr i)
      have r := (he (.inl false) (.inr i) (by simp)).2.1
      rw [ha] at r
      rcases e : f (.inr i) with (_|_) | ⟨s,t⟩ <;> simp_all [col,rule]
    have test (i : Fin b) := (he (.inl true) (.inr i) (by simp)).2.1
    simp only [hj,bit,rule] at test
    split <;> rename_i h
    · exact funext fun i => (by simpa [h] using test i : y.2 i = x i).symm
    · intro e
      exact (by simpa [h] using test j : y.2 j ≠ x j) (congrFun e.symm j)
  · intro h
    have hs : ∃ j : Fin b, ∀ i, if y.1 then y.2 i = x i else i = j → y.2 i ≠ x i := by
      split at h <;> rename_i hy
      · exact ⟨⟨0,hb⟩,fun i => by simp [hy,h]⟩
      · have hn : ∃ i, y.2 i ≠ x i := by
          by_contra! hn
          exact h (funext fun i => (hn i).symm)
        obtain ⟨j,hj⟩ := hn
        exact ⟨j,fun i => by simp [hy]; rintro rfl; exact hj⟩
    obtain ⟨j,hj⟩ := hs
    have hr (k l : K b) : rule x y (pick j x k) (pick j x l) := by
      rcases k with (_|_) | _ <;> rcases l with (_|_) | i <;> first | trivial | exact hj i
    exact ⟨pick j x,pickC j x,fun k l hkl => ⟨by simpa only [pickC] using hkl,hr k l,hr l k⟩⟩

private noncomputable def num (b : ℕ) : Fin (1+3*b) ≃ V b :=
  Fintype.equivOfCardEq (by simp [V]; omega)

noncomputable def graph {b} (x : Cube b) (y : Bool × Cube b) :=
  pack (fun i j => edge x y (num b i) (num b j))

theorem graph_local {b} (p : ℕ) :
    (∀ x x' y, (graph (b := b) x y).getD p false = (graph x' y).getD p false) ∨
    (∀ x y y', (graph (b := b) x y).getD p false = (graph x y').getD p false) :=
  local_pack _ (fun i j => localEdge (num b i) (num b j)) p

theorem graph_spec {b} (hb : 0 < b) (x : Cube b) (y : Bool × Cube b) :
    (∃ S : Finset (Fin (1+3*b)), S.card = b+2 ∧ ∀ i ∈ S, ∀ j ∈ S, i.val < j.val →
      (graph x y).getD (j.val*(j.val-1)/2+i.val) false = true) ↔
    (if y.1 then x = y.2 else x ≠ y.2) := by
  have h := choose_colors (num b) col (edge x y)
    (fun _ _ he => ⟨he.1.symm,he.2.2,he.2.1⟩) (fun _ _ he => he.1)
  have hc : Fintype.card (K b) = b+2 := by simp [K,Nat.add_comm]
  rw [hc] at h
  rw [← choiceSpec hb, ← h]
  apply exists_congr
  intro S
  apply and_congr_right
  intro _
  simp only [graph, ← Nat.choose_two_right]
  constructor <;> intro H i hi j hj hij
  · exact (read_pack _ i j hij).mp (H i hi j hj hij)
  · exact (read_pack _ i j hij).mpr (H i hi j hj hij)

end Gadget
open Finset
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

namespace Model
open PEqualNP.CircuitLowerBounds

variable {X Y : Type}

def Side (f : X → Y → Bool) : Prop :=
  (∃ a : X → Bool, ∀ x y, f x y = a x) ∨ (∃ b : Y → Bool, ∀ x y, f x y = b y)

def Rows (s : ℕ) (f : X → Y → Bool) : Prop :=
  ∃ a : X → Fin (s+1), ∃ v : Fin (s+1) → Y → Bool, ∀ x y, f x y = v (a x) y

def vote (a : List (X → Y → Bool)) (x : X) (y : Y) :=
  (a.map fun f => f x y).count true

theorem sideRows {s : ℕ} (hs : 0 < s) {f : X → Y → Bool} (h : Side f) : Rows s f := by
  rcases h with ⟨a,ha⟩ | ⟨b,hb⟩
  · refine ⟨fun x => ⟨(a x).toNat,?_⟩,fun j _ => decide (j.val = 1),?_⟩
    · cases a x <;> simp; omega
    · intro x y
      rw [ha]
      change a x = decide ((a x).toNat = 1)
      cases a x <;> rfl
  · exact ⟨fun _ => 0, fun _ => b, hb⟩

theorem splitVotes (l : List (X → Y → Bool)) (h : ∀ a ∈ l, Side a) :
    ∃ a : X → ℕ, ∃ b : Y → ℕ, (∀ x, a x ≤ l.length) ∧ ∀ x y, vote l x y = a x+b y := by
  induction l with
  | nil => exact ⟨fun _ => 0, fun _ => 0, fun _ => by rfl, fun _ _ => rfl⟩
  | cons f l ih =>
    obtain ⟨a,b,ha,hv⟩ := ih (fun q hq => h q (by simp [hq]))
    rcases h f (by simp) with ⟨w,hw⟩ | ⟨w,hw⟩
    · refine ⟨fun x => a x + (w x).toNat,b,?_,?_⟩
      · intro x
        have := ha x
        cases he : w x <;> simp [he] <;> omega
      · intro x y
        have hv' := hv x y
        simp only [vote] at *
        cases hw' : w x <;> simp [hw,hw',hv']; omega
    · refine ⟨a,fun y => b y + (w y).toNat,fun x => (ha x).trans (by simp),?_⟩
      intro x y
      have hv' := hv x y
      simp only [vote] at *
      cases hw' : w y <;> simp [hw,hw',hv']; omega

theorem leMax (l : List ℕ) (i : ℕ) (h : i ∈ l) : i ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.mp h with rfl | ht
    · exact le_max_left ..
    · exact (ih ht).trans (le_max_right ..)

def basis (o : GateOp) : Prop := o = .and ∨ o = .or ∨ o = .not ∨ o = .mod 6

def cnt {I : Type} (l : List I) (w : I → Bool) := (l.map w).count true

theorem norm (g : Gate) (hg : basis g.op) :
    ∃ l : List ℕ, (∀ i ∈ l, i ∈ g.inputs) ∧ ∃ t : Bool → Bool, ∃ a : Bool, ∃ k : ℕ,
      (k = 0 ∨ k = 6) ∧ ∀ w : ℕ → Bool,
      g.op.eval (g.inputs.map w) = a ↔ cnt l (fun i => t (w i)) % k = 0 := by
  obtain ⟨op,is⟩ := g
  rcases hg with h|h|h|h <;> dsimp at h <;> subst op
  · refine ⟨is,fun _ h => h,Bool.not,true,0,Or.inl rfl,?_⟩
    intro w
    simp [GateOp.eval,cnt,List.all_eq_true,List.count_eq_zero]
  · refine ⟨is,fun _ h => h,id,false,0,Or.inl rfl,?_⟩
    intro w
    simp [GateOp.eval,cnt,List.any_eq_false,List.count_eq_zero]
  · refine ⟨is.take 1,fun _ h => List.mem_of_mem_take h,id,true,0,Or.inl rfl,?_⟩
    intro w
    cases is with
    | nil => simp [GateOp.eval,cnt]
    | cons i l => cases h : w i <;> simp [GateOp.eval,cnt,h]
  · exact ⟨is,fun _ h => h,id,true,6,Or.inr rfl,fun _ => decide_eq_true_iff⟩

theorem mapSide (t : Bool → Bool) {f : X → Y → Bool} (h : Side f) :
    Side (fun x y => t (f x y)) := by
  rcases h with ⟨a,ha⟩|⟨b,hb⟩
  · exact Or.inl ⟨fun x => t (a x),fun x y => congrArg t (ha x y)⟩
  · exact Or.inr ⟨fun y => t (b y),fun x y => congrArg t (hb x y)⟩

theorem mapRows (t : Bool → Bool) {f : X → Y → Bool} (h : Rows 5 f) :
    Rows 5 (fun x y => t (f x y)) := by
  obtain ⟨a,v,hv⟩ := h
  exact ⟨a,fun i y => t (v i y),fun x y => congrArg t (hv x y)⟩

theorem boolTest {u a : Bool} {p : Prop} [Decidable p] (h : u = a ↔ p) :
    u = if p then a else !a := by cases u <;> cases a <;> simp_all

def Top (s : ℕ) (f : X → Y → Bool) : Prop :=
  ∃ l : List (Fin (s+1)), ∃ F : Fin (s+1) → X → Y → Bool, (∀ i, Rows 5 (F i)) ∧
    ∃ a : Bool, ∃ k : ℕ, 0 < k ∧ k ≤ s+6 ∧ ∀ x y,
    f x y = a ↔ cnt l (fun i => F i x y) % k = 0

def Good (s d : ℕ) (f : X → Y → Bool) : Prop :=
  (d = 0 → Side f) ∧ (d ≤ 1 → Rows 5 f) ∧ (d ≤ 2 → Top s f)

theorem sideGood {s d : ℕ} {f : X → Y → Bool} (h : Side f) : Good s d f := by
  have hr := sideRows (s := 5) (by decide) h
  refine ⟨fun _ => h,fun _ => hr,fun _ => ⟨[0],fun _ => f,fun _ => hr,false,6,by decide,by omega,?_⟩⟩
  intro x y
  cases he : f x y <;> simp [cnt,he]

theorem gateGood {s : ℕ} (g : Gate) (hg : basis g.op)
    (w : ℕ → X → Y → Bool) (d : ℕ → ℕ) (H : ∀ i, Good s (d i) (w i))
    (hzero : ∀ i, s ≤ i → w i = w s) :
    Good s ((g.inputs.map d).foldr max 0 + 1)
      (fun x y => g.op.eval (g.inputs.map fun i => w i x y)) := by
  classical
  obtain ⟨l,hl,t,a,k,hk,he⟩ := norm g hg
  have hd (i) (hi : i ∈ l) := leMax _ (d i) (List.mem_map_of_mem (f := d) (hl _ hi))
  refine ⟨by omega,?_,?_⟩
  · intro h
    let L := l.map fun i x y => t (w i x y)
    have hs (f) (hf : f ∈ L) : Side f := by
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hf
      exact mapSide t ((H i).1 (by have := hd i hi; omega))
    obtain ⟨A,B,_,hAB⟩ := splitVotes L hs
    have test (x y) : g.op.eval (g.inputs.map fun i => w i x y) = a ↔ (A x+B y)%k = 0 := by
      rw [← hAB]
      simpa [vote,cnt,L,Function.comp_def] using he (fun i => w i x y)
    rcases hk with rfl|rfl
    · refine ⟨fun x => if A x = 0 then 0 else 1,fun j y => if j.val = 0 ∧ B y = 0 then a else !a,?_⟩
      intro x y
      dsimp only
      rw [boolTest (test x y)]
      by_cases hx : A x = 0 <;> simp [hx]
    · refine ⟨fun x => ⟨A x % 6,by omega⟩,fun j y => if (j.val+B y)%6 = 0 then a else !a,?_⟩
      intro x y
      dsimp only
      rw [boolTest (test x y), Nat.mod_add_mod]
  · intro h
    let ix (i : ℕ) : Fin (s+1) := ⟨min i s,by omega⟩
    have hw (i) : w i = w (ix i).val := by
      by_cases hi : i ≤ s
      · simp [ix,hi]
      · simpa [ix,Nat.min_eq_right (by omega : s ≤ i)] using hzero i (by omega)
    let F (j : Fin (s+1)) : X → Y → Bool :=
      if j ∈ l.map ix then fun x y => t (w j.val x y) else fun _ _ => false
    have hf (i) (hi : i ∈ l) : F (ix i) = fun x y => t (w i x y) := by
      simp only [F, List.mem_map_of_mem (f := ix) hi, ite_true, ← hw i]
    have hr (j) : Rows 5 (F j) := by
      unfold F
      split
      · rename_i hj
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
        rw [← hw i]
        exact mapRows t ((H i).2.1 (by have := hd i hi; omega))
      · exact sideRows (by decide) (Or.inl ⟨fun _ => false,fun _ _ => rfl⟩)
    let L := l.map ix
    have test (x y) : g.op.eval (g.inputs.map fun i => w i x y) = a ↔
        cnt L (fun i => F i x y) % k = 0 := by
      rw [he]
      have hm : L.map (fun i => F i x y) = l.map (fun i => t (w i x y)) := by
        rw [List.map_map]
        exact List.map_congr_left (fun i hi => congrFun (congrFun (hf i hi) x) y)
      simp [cnt,hm]
    rcases hk with rfl|rfl
    · refine ⟨L.dedup,F,hr,a,s+2,by omega,by omega,?_⟩
      intro x y
      rw [test]
      have h1 := List.count_le_length (a := true) (l := L.dedup.map (fun i => F i x y))
      have h2 := (List.nodup_dedup L).length_le_card
      simp only [List.length_map,Fintype.card_fin] at h1 h2
      simp only [cnt, Nat.mod_zero, Nat.mod_eq_of_lt (by omega : (L.dedup.map (fun i => F i x y)).count true < s+2),
        List.count_eq_zero,List.mem_map,List.mem_dedup]
    · exact ⟨L,F,hr,a,6,by decide,by omega,test⟩

def stepW (w : List Bool) (g : Gate) :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def stepD (d : List ℕ) (g : Gate) :=
  d ++ [(g.inputs.map fun i => d.getD i 0).foldr max 0 + 1]

theorem runGood {s : ℕ} (gs : List Gate)
    (hg : ∀ g ∈ gs, basis g.op)
    (W : X → Y → List Bool) (d : List ℕ) (hl : ∀ x y, (W x y).length = d.length)
    (hlen : d.length + gs.length ≤ s) (hw : ∀ i, Good s (d.getD i 0) (fun x y => (W x y).getD i false)) (i : ℕ) :
    Good s ((gs.foldl stepD d).getD i 0)
      (fun x y => (gs.foldl stepW (W x y)).getD i false) := by
  induction gs generalizing d W with
  | nil => exact hw i
  | cons g gs ih =>
    apply ih (fun a ha => hg a (List.mem_cons_of_mem _ ha))
      (fun x y => stepW (W x y) g) (stepD d g) (by simp [stepD,stepW,hl])
    · simp only [stepD,List.length_append,List.length_cons,List.length_nil] at *
      omega
    intro j
    by_cases hj : j < d.length
    · have hew (x y) := List.getD_append (W x y)
          [g.op.eval (g.inputs.map fun q => (W x y).getD q false)] false j (by rw [hl]; exact hj)
      simpa only [stepD,stepW,hew,List.getD_append _ _ _ _ hj] using hw j
    · have hew (x y) := List.getD_append_right (W x y)
          [g.op.eval (g.inputs.map fun q => (W x y).getD q false)] false j (by rw [hl]; omega)
      simp only [stepD,stepW,hew,hl,List.getD_append_right _ _ _ _ (Nat.le_of_not_gt hj)]
      cases j-d.length with
      | zero =>
        apply gateGood g (hg g (by simp)) (fun q x y => (W x y).getD q false) (fun q => d.getD q 0) hw
        intro q hq
        funext x y
        rw [List.getD_eq_default _ _ (by rw [hl]; omega : (W x y).length ≤ q),
          List.getD_eq_default _ _ (by rw [hl]; omega : (W x y).length ≤ s)]
      | succ q => exact sideGood (Or.inl ⟨fun _ => false, fun _ _ => rfl⟩)

theorem circuitTop {N : ℕ} (C : Circuit) (hg : ∀ g ∈ C.gates, basis g.op)
    (hd : C.depth N ≤ 2) (W : X → Y → List Bool) (hl : ∀ x y, (W x y).length = N)
    (hw : ∀ i, Side (fun x y => (W x y).getD i false)) :
    Top (N+C.size) (fun x y => C.eval (W x y)) := by
  exact (runGood C.gates hg W (List.replicate N 0) (by simp [hl]) (by simp [Circuit.size])
    (fun i => sideGood (hw i)) C.output).2.2 hd

private theorem countCast {I : Type} (k : ℕ) (l : List I) (w : I → Bool) :
    (cnt l w : ZMod k) = (l.map fun i => ((w i).toNat : ZMod k)).sum := by
  induction l with
  | nil => simp [cnt]
  | cons j l ih => cases h : w j <;> simp [cnt] at ih <;> simp [cnt,h,ih,add_comm]

private theorem swapSum {R I T : Type} [AddCommMonoid R] (S : Finset T) (l : List I)
    (f : I → T → R) :
    (∑ x ∈ S, (l.map fun i => f i x).sum) = (l.map fun i => ∑ x ∈ S, f i x).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp [Finset.sum_add_distrib,ih]

theorem bound {X : Type} [Fintype X] {s : ℕ} {f : X → (Bool × X) → Bool}
    (hr : Top s f) (hf : ∀ x y, f x y = true ↔ (if y.1 then x = y.2 else x ≠ y.2)) :
    Fintype.card X ≤ (s+6)*(6*(s+1)) := by
  classical
  obtain ⟨l,F,hF,a,k,hkp,hks,H⟩ := hr
  have : NeZero k := ⟨by omega⟩
  choose code V hV using hF
  let bit (i : Fin (s+1)) (j : Fin 6) (y : X) : ZMod k := ((V i j (!a,y)).toNat : ZMod k)
  let score (x y : X) : ZMod k := (l.map fun i => bit i (code i x) y).sum
  have hz (x y) : score x y = 0 ↔ x ≠ y := by
    have he : score x y = (cnt l (fun i => F i x (!a,y)) : ZMod k) := by
      rw [countCast]
      simp [score,bit,hV]
    rw [he,ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero,← H]
    have h := hf x (!a,y)
    cases a with
    | false =>
      cases e : f x (true,y) <;> simp [e] at h ⊢ <;> tauto
    | true => simpa using h
  let enc (S : Finset X) (i : Fin (s+1)) (j : Fin 6) : ZMod k :=
    ∑ x ∈ S, if code i x = j then 1 else 0
  have decode (S : Finset X) (i : Fin (s+1)) (y : X) :
      (∑ j, enc S i j * bit i j y) = ∑ x ∈ S, bit i (code i x) y := by
    simp only [enc,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    simp [ite_mul]
  have hinj : Function.Injective enc := by
    intro S T eqv
    have hw (i) (y) : (∑ x ∈ S, bit i (code i x) y) = ∑ x ∈ T, bit i (code i x) y := by
      rw [← decode, ← decode,eqv]
    have sums (y) : (∑ x ∈ S, score x y) = ∑ x ∈ T, score x y := by
      simp only [score,swapSum,hw]
    have diag (x y) : score x y = if x = y then score y y else 0 := by
      by_cases h : x = y <;> simp [h,hz]
    ext y
    have e := sums y
    have single (U : Finset X) : (∑ x ∈ U, score x y) = if y ∈ U then score y y else 0 := by
      calc
        _ = ∑ x ∈ U, if x = y then score y y else 0 := Finset.sum_congr rfl (fun x _ => diag x y)
        _ = _ := Finset.sum_ite_eq' ..
    rw [single,single] at e
    have hy : score y y ≠ 0 := fun h => (hz y y).mp h rfl
    by_cases hs : y ∈ S <;> by_cases ht : y ∈ T <;> simp [hs,ht] at e ⊢ <;> exact (hy (by first | exact e | exact e.symm)).elim
  have hcard := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_finset,Fintype.card_fun,Fintype.card_fin,ZMod.card] at hcard
  apply (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp
  calc
    2 ^ Fintype.card X ≤ (k ^ 6) ^ (s+1) := hcard
    _ = k ^ (6*(s+1)) := (pow_mul ..).symm
    _ ≤ (2 ^ (s+6)) ^ (6*(s+1)) :=
      Nat.pow_le_pow_left (hks.trans (Nat.lt_two_pow_self.le)) _
    _ = _ := (pow_mul ..).symm

end Model
open PEqualNP.CircuitLowerBounds
open Model
def padWord (n v u : ℕ) (w : List Bool) : List Bool :=
  List.ofFn fun p : Fin (n.choose 2) => padBit v u (fun q => w.getD q false) p

theorem padLen (n v u : ℕ) (w : List Bool) : (padWord n v u w).length = n.choose 2 := by
  simp [padWord]

theorem padRead {n v u p : ℕ} (w : List Bool) (hp : p < n.choose 2) :
    (padWord n v u w).getD p false = padBit v u (fun q => w.getD q false) p := by
  simp [padWord,List.getD,hp]

theorem padSide {n v u : ℕ} {X Y : Type} (w : X → Y → List Bool)
    (hs : ∀ p, Side (fun x y => (w x y).getD p false)) (p : ℕ) :
    Side (fun x y => (padWord n v u (w x y)).getD p false) := by
  by_cases h : p < n.choose 2
  · simp only [padRead _ h,padBit]
    by_cases hv : p < tri v
    · simpa only [hv, ↓reduceIte] using hs p
    · simp only [hv, ↓reduceIte]
      exact Or.inl ⟨fun _ => _, fun _ _ => rfl⟩
  · have eqv (x y) := List.getD_eq_default (padWord n v u (w x y)) false
        (show (padWord n v u (w x y)).length ≤ p by rw [padLen]; omega)
    exact Or.inl ⟨fun _ => false, eqv⟩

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

private theorem growth (e : ℕ) (he : 0 < e) (n : ℕ) (hn : (16*e)*(16*e) ≤ n) :
    n ^ e < 2 ^ (n/8) := by
  let q := 16*e
  let t := n/q
  have hq : 0 < q := by dsimp [q]; omega
  have ht : q ≤ t := (Nat.le_div_iff_mul_le hq).mpr hn
  have hn' : n < (t+1)*q := (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self t)
  have hpow : n < (2^t)*(2^t) := calc
    n < (t+1)*q := hn'
    _ ≤ (2^t)*(2^t) := Nat.mul_le_mul (Nat.lt_two_pow_self) (ht.trans Nat.lt_two_pow_self.le)
  have hdiv : 2*t*e ≤ n/8 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 8)).mpr
    calc
      2*t*e*8 = t*q := by dsimp [q]; ring
      _ ≤ n := Nat.div_mul_le_self ..
  calc
    n^e < ((2^t)*(2^t))^e := Nat.pow_lt_pow_left hpow (by omega)
    _ = 2^(2*t*e) := by rw [pow_mul, two_mul, pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hdiv

theorem result (c : ℕ) : ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → ∀ C : Circuit,
    (∀ g ∈ C.gates, basis g.op) → C.depth (n.choose 2) ≤ 2 →
    (∀ x : List Bool, x.length = n.choose 2 → (C.eval x = true ↔
      ∃ S : Finset (Fin n), S.card = ((n+1)/2) ∧ ∀ i ∈ S, ∀ j ∈ S, i.val < j.val →
        x.getD (tri j.val+i.val) false = true)) → n^c < C.size := by
  let d := c+2
  let e := 2*d+1
  refine ⟨max 144 ((16*e)*(16*e)),?_⟩
  intro n hn C hg hd hc
  have hn1 : 144 ≤ n := (le_max_left ..).trans hn
  have hexp := growth e (by dsimp [e]; omega) n ((le_max_right ..).trans hn)
  let b := n/8
  let v := 1+3*b
  let u := (n+1)/2 - (b+2)
  have hb : 0 < b := by dsimp [b]; omega
  have hbase : v+u ≤ n := by dsimp [v,u,b]; omega
  have hsize : b+2+u = (n+1)/2 := by dsimp [u,b]; omega
  let W (x : Gadget.Cube b) (y : Bool × Gadget.Cube b) := padWord n v u (Gadget.graph x y)
  have hl (x y) : (W x y).length = n.choose 2 := padLen ..
  have hs (p) : Side (fun x y => (W x y).getD p false) := by
    apply padSide
    intro q
    rcases Gadget.graph_local (b := b) q with hy|hx
    · exact Or.inr ⟨fun y => (Gadget.graph (fun _ => false) y).getD q false,fun x y => hy x _ y⟩
    · exact Or.inl ⟨fun x => (Gadget.graph x (true,fun _ => false)).getD q false,fun x y => hx x y _⟩
  have hf (x y) : C.eval (W x y) = true ↔ (if y.1 then x = y.2 else x ≠ y.2) := by
    rw [hc _ (hl x y),← hsize]
    exact (padSpec (k := b+2) (by omega) hbase (Gadget.graph x y)).trans (Gadget.graph_spec hb x y)
  have bound := Model.bound (circuitTop C hg hd W hl hs) hf
  simp only [Gadget.Cube,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at bound
  by_contra! h
  let s := n.choose 2 + C.size
  have hs' : s ≤ 2*n^d := by
    have h1 := (Nat.choose_le_pow n 2).trans (Nat.pow_le_pow_right (by omega : 0 < n) (by dsimp [d]; omega : 2 ≤ d))
    have h2 := h.trans (Nat.pow_le_pow_right (by omega : 0 < n) (by dsimp [d]; omega : c ≤ d))
    dsimp [s]; omega
  have hp : 0 < n^d := pow_pos (by omega) _
  have hpoly : (s+6)*(6*(s+1)) ≤ n^e := calc
    _ ≤ (8*n^d)*(6*(3*n^d)) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left 6 (by omega))
    _ = 144*(n^d)^2 := by ring
    _ ≤ n*(n^d)^2 := Nat.mul_le_mul_right _ hn1
    _ = n^e := by rw [show e = d*2+1 by dsimp [e]; omega, pow_succ n (d*2), pow_mul]; ac_rfl
  exact (Nat.not_lt_of_le (bound.trans hpoly)) hexp

end PEqualNP.Outside.L_clb_869

theorem PEqualNP.Outside.L_clb_869 : ∀ c : ℕ, ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.mod 6) →
  C.depth (n.choose 2) ≤ 2 →
  (∀ x : List Bool, x.length = n.choose 2 →
    (C.eval x = true ↔
      ∃ S : Finset (Fin n), S.card = ((n + 1) / 2) ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
        x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) →
  n ^ c < C.size := by
  exact PEqualNP.Outside.L_clb_869.result
