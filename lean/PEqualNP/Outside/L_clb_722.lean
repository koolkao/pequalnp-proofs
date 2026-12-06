import PEqualNP.Defs
namespace PEqualNP.Outside.L_clb_722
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

open PEqualNP.CircuitLowerBounds
def route {m : ℕ} (p : List (Fin m ⊕ Bool)) (len i : ℕ) : ℕ :=
  if h : i < p.length then
    match p[i] with
    | .inl j => j.val
    | .inr true => m
    | .inr false => m+1+len
  else m+1+(i-p.length)

def reroute (f : ℕ → ℕ) (g : Gate) : Gate := ⟨g.op,g.inputs.map f⟩

def restrictCircuit {m : ℕ} (M : Circuit) (p : List (Fin m ⊕ Bool)) : Circuit :=
  let f := route p M.size
  ⟨⟨GateOp.and,[]⟩ :: M.gates.map (reroute f), f M.output⟩

theorem restrictSize {m : ℕ} (M : Circuit) (p : List (Fin m ⊕ Bool)) :
    (restrictCircuit M p).size = M.size+1 := by simp [restrictCircuit,Circuit.size]

theorem restrictMono {m : ℕ} {M : Circuit} (hm : PEqualNP.MetaComplexity.Monotone2 M)
    (p : List (Fin m ⊕ Bool)) : PEqualNP.MetaComplexity.Monotone2 (restrictCircuit M p) := by
  intro g hg
  rcases List.mem_cons.mp hg with h | h
  · subst g
    simp
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
    simpa [reroute] using hm u hu

theorem routeRead {m : ℕ} (p : List (Fin m ⊕ Bool)) (x : Fin m → Bool)
    (tail : List Bool) {len : ℕ} (hl : tail.length ≤ len) (i : ℕ) :
    (((List.ofFn x ++ [true]) ++ tail).getD (route p len i) false) =
      ((p.map (fun s => s.elim x id)) ++ tail).getD i false := by
  by_cases hi : i < p.length
  · rw [List.getD_append (p.map (fun s => s.elim x id)) tail false i (by simpa using hi)]
    have hv : (p.map (fun s => s.elim x id)).getD i false = p[i].elim x id := by
      simp [List.getD,hi]
    rw [hv]
    unfold route
    simp only [hi, dite_true]
    cases he : p[i] with
    | inl j =>
      rw [List.getD_append _ _ _ _ (by simp),
        List.getD_append _ _ _ _ (by simp)]
      simp [List.getD,j.isLt]
    | inr b =>
      cases b with
      | false =>
        apply List.getD_eq_default
        simp
        omega
      | true => rw [List.getD_append _ _ _ _ (by simp)]; simp
  · unfold route
    simp only [hi, dite_false]
    rw [List.getD_append_right _ _ _ _ (by simp),
      List.getD_append_right _ _ _ _ (by simpa using Nat.le_of_not_gt hi)]
    simp

def appendGate (w : List Bool) (g : Gate) :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem routeFold {m : ℕ} (p : List (Fin m ⊕ Bool)) (x : Fin m → Bool) (len : ℕ)
    (gs : List Gate) (tail : List Bool) (hl : tail.length+gs.length ≤ len) (o : ℕ) :
    ((gs.map (reroute (route p len))).foldl appendGate ((List.ofFn x ++ [true]) ++ tail)).getD
      (route p len o) false =
    (gs.foldl appendGate ((p.map (fun s => s.elim x id)) ++ tail)).getD o false := by
  induction gs generalizing tail with
  | nil => exact routeRead p x tail (by simpa using hl) o
  | cons g gs ih =>
    let w := (p.map (fun s => s.elim x id)) ++ tail
    let b := g.op.eval (g.inputs.map fun i => w.getD i false)
    have hm : ((reroute (route p len) g).inputs.map
        fun i => ((List.ofFn x ++ [true]) ++ tail).getD i false) =
        g.inputs.map (fun i => w.getD i false) := by
      simp only [reroute, List.map_map]
      apply congrArg (fun f : ℕ → Bool => g.inputs.map f)
      funext i
      exact routeRead p x tail (by simp at hl; omega) i
    simp only [List.map_cons,List.foldl_cons,appendGate]
    rw [hm]
    exact (by simpa only [List.append_assoc,w,b,reroute] using ih (tail ++ [b]) (by simp at hl ⊢; omega))

theorem restrictEval {m : ℕ} (M : Circuit) (p : List (Fin m ⊕ Bool)) (x : Fin m → Bool) :
    (restrictCircuit M p).eval (List.ofFn x) = M.eval (p.map (fun s => s.elim x id)) := by
  have hh := routeFold p x M.size M.gates [] (by simp [Circuit.size]) M.output
  simp only [List.append_nil] at hh
  exact hh

def bits {m : ℕ} (x : Fin m → Bool) : Finset ℕ :=
  (univ.filter fun e => x e = true).map Fin.valEmbedding

theorem inBits {m : ℕ} (x : Fin m → Bool) (i : ℕ) :
    i ∈ bits x ↔ (List.ofFn x).getD i false = true := by
  by_cases h : i < m
  · have H : (List.ofFn x).getD i false = x ⟨i,h⟩ := by simp [List.getD,h]
    rw [H]
    constructor
    · intro hi
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
      exact (mem_filter.mp hj).2
    · intro hi
      exact mem_map.mpr ⟨⟨i,h⟩,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩
  · rw [List.getD_eq_default _ _ (by simp; omega)]
    simp only [Bool.false_eq_true,iff_false]
    rintro hi
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    exact h j.isLt

theorem bits_lt {m i : ℕ} {x : Fin m → Bool} (hi : i ∈ bits x) : i < m := by
  obtain ⟨j,_,rfl⟩ := mem_map.mp hi
  exact j.isLt

def cliqueN (v k : ℕ) (E : Finset ℕ) :=
  ∃ S : Finset ℕ, S ⊆ range v ∧ S.card = k ∧
    ∀ i ∈ S, ∀ j ∈ S, i < j → tri j+i ∈ E

theorem cliqueRead {v k} (x : Fin (tri v) → Bool) :
    cliqueN v k (bits x) ↔ ∃ S : Finset (Fin v), S.card = k ∧
      ∀ i ∈ S, ∀ j ∈ S, i.val < j.val → (List.ofFn x).getD (tri j.val+i.val) false = true := by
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
    exact (inBits ..).mp (h _ (mem_preimage.mp hi) _ (mem_preimage.mp hj) hij)
  · rintro ⟨s,hc,h⟩
    refine ⟨s.map Fin.valEmbedding,?_,by simpa,?_⟩
    · intro i hi
      obtain ⟨a,_,rfl⟩ := mem_map.mp hi
      exact mem_range.mpr a.isLt
    · intro i hi j hj hij
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hi
      obtain ⟨b,hb,rfl⟩ := mem_map.mp hj
      exact (inBits ..).mpr (h _ ha _ hb hij)

theorem decodeAux {v e : ℕ} (h : e < tri v) : ∃ i j : ℕ, i < j ∧ j < v ∧ tri j+i = e := by
  induction v with
  | zero => simp [tri] at h
  | succ v ih =>
    by_cases hh : e < tri v
    · obtain ⟨i,j,h1,h2,h3⟩ := ih hh
      exact ⟨i,j,h1,by omega,h3⟩
    · rw [tri_succ] at h
      exact ⟨e-tri v,v,by omega,by omega,by omega⟩

theorem pairUniq {i j u w : ℕ} (h : i < j) (h' : u < w) (he : tri j+i = tri w+u) :
    i = u ∧ j = w := by
  rcases lt_trichotomy j w with hl | rfl | hl
  · have := row_lt h hl; omega
  · omega
  · have := row_lt h' hl; omega

theorem pool (v : ℕ) (hv : 32 ≤ v) (d : ℕ) (hd : d ≤ tri (50*v)) :
    ∃ P : Finset ℕ, P.card = d ∧ (∀ e ∈ P, e < tri (64*v)) ∧
    ∀ i j : ℕ, i < j → tri j+i ∈ P → 8*v ≤ i ∧ i+32 ≤ j := by
  classical
  have hx (e : Fin (tri (50*v))) := decodeAux e.isLt
  choose i j hij hj he using hx
  let f (e : Fin (tri (50*v))) := tri (j e+8*v+32)+(i e+8*v)
  have hf : Function.Injective f := by
    intro a b hab
    obtain ⟨h1,h2⟩ := pairUniq (i := i a+8*v) (j := j a+8*v+32)
      (u := i b+8*v) (w := j b+8*v+32) (by have := hij a; omega) (by have := hij b; omega) hab
    apply Fin.ext
    rw [← he a,← he b,show i a = i b by omega,show j a = j b by omega]
  let S := univ.image f
  have hs : S.card = tri (50*v) := by simp [S,card_image_of_injective _ hf]
  obtain ⟨P,hP,hc⟩ := exists_subset_card_eq (s := S) (hd.trans_eq hs.symm)
  refine ⟨P,hc,?_,?_⟩
  · intro e h
    obtain ⟨a,_,rfl⟩ := mem_image.mp (hP h)
    exact row_lt (by have := hij a; omega) (by have := hj a; omega)
  · intro a b hab hp
    obtain ⟨z,_,hz⟩ := mem_image.mp (hP hp)
    obtain ⟨h1,h2⟩ := pairUniq hab (i := a) (u := i z+8*v) (w := j z+8*v+32)
      (by have := hij z; omega) hz.symm
    have := hij z
    omega

def joined (v a : ℕ) := Ico (tri v) (tri (v+a))

theorem padded {v a k : ℕ} (hv : 32 ≤ v) (hak : a+k = 4*v)
    {E P : Finset ℕ} (hE : ∀ i ∈ E, i < tri v)
    (hP : ∀ i j : ℕ, i < j → tri j+i ∈ P → 8*v ≤ i ∧ i+32 ≤ j) :
    cliqueN (64*v) (4*v) (E ∪ joined v a ∪ P) ↔ cliqueN v k E := by
  classical
  have lower (i j : ℕ) (hij : i < j) (hj : j < v) :
      tri j+i ∈ E ∪ joined v a ∪ P ↔ tri j+i ∈ E := by
    have hl := row_lt hij hj
    simp only [mem_union,joined,mem_Ico]
    constructor
    · rintro ((h|h)|h)
      · exact h
      · omega
      · have := hP _ _ hij h; omega
    · tauto
  constructor
  · rintro ⟨S,hS,hc,hh⟩
    have hall : ∀ i ∈ S, i < v+a := by
      by_contra! hbad
      obtain ⟨z,hz,hz'⟩ := hbad
      have high : ∀ i ∈ S, v+a ≤ i := by
        intro i hi
        by_contra! hlow
        have hiz : i < z := by omega
        have h := hh i hi z hz hiz
        have h1 := tri_mono hz'
        have h2 := tri_mono (show v ≤ v+a by omega)
        rcases mem_union.mp h with h | h
        · rcases mem_union.mp h with h | h
          · have := hE _ h; omega
          · have := (mem_Ico.mp h).2; omega
        · have := hP _ _ hiz h; omega
      have gap (i j : ℕ) (hi : i ∈ S) (hj : j ∈ S) (hij : i < j) : i+32 ≤ j := by
        have h := hh i hi j hj hij
        have h1 := tri_mono (high j hj)
        have h2 := tri_mono (show v ≤ v+a by omega)
        rcases mem_union.mp h with h | h
        · rcases mem_union.mp h with h | h
          · have := hE _ h; omega
          · have := (mem_Ico.mp h).2; omega
        · exact (hP _ _ hij h).2
      have hle := card_le_card_of_injOn (s := S) (t := range (2*v)) (fun i => i/32)
        (by intro i hi; have := mem_range.mp (hS hi); apply mem_range.mpr; change i/32 < 2*v; omega)
        (by intro i hi j hj he; change i/32 = j/32 at he
            rcases lt_trichotomy i j with h | h | h
            · have := gap i j hi hj h; omega
            · exact h
            · have := gap j i hj hi h; omega)
      rw [card_range] at hle
      omega
    let A := S.filter (· < v)
    have hle : k ≤ A.card := by
      have ht : S.filter (fun i => ¬i < v) ⊆ Ico v (v+a) := by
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
    exact (lower i j hij hjv).mp (hh i hi' j hj' hij)
  · rintro ⟨S,hS,hc,hh⟩
    let T := Ico v (v+a)
    have hd : Disjoint S T := disjoint_left.mpr (by
      intro i hi hT
      have := mem_range.mp (hS hi)
      have := (mem_Ico.mp hT).1
      omega)
    have hlt (i) (hi : i ∈ S ∪ T) : i < v+a := by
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
        exact (lower i j hij h).mpr (hh _ (hin _ hi (by omega)) _ (hin _ hj h) hij)
      · apply mem_union_left _ (mem_union_right _ _)
        exact mem_Ico.mpr ⟨by have := tri_mono (show v ≤ j by omega); omega,row_lt hij (hlt j hj)⟩

theorem triBounds (v : ℕ) (hv : 32 ≤ v) :
    tri (5*v) + tri v ≤ tri (64*v)/2 ∧ tri (64*v)/2 ≤ tri (50*v) := by
  unfold tri
  have h (a : ℕ) (ha : 0 < a) : a*(a-1)+a = a*a := by
    have he : a-1+1 = a := by omega
    calc
      _ = a*(a-1+1) := by ring
      _ = _ := by rw [he]
  have h₁ := h (5*v) (by omega)
  have h₂ := h v (by omega)
  have h₃ := h (64*v) (by omega)
  have h₄ := h (50*v) (by omega)
  have hp : v ≤ v*v := by nlinarith
  simp only [Nat.div_div_eq_div_mul] 
  constructor
  · apply (Nat.le_div_iff_mul_le (by decide)).mpr
    have h5 := Nat.div_mul_le_self (5*v*(5*v-1)) 2
    have h6 := Nat.div_mul_le_self (v*(v-1)) 2
    nlinarith only [h₁,h₂,h₃,h5,h6,hp]
  · have h5 := Nat.div_mul_le_self (64*v*(64*v-1)) (2*2)
    have h6 := Nat.mod_add_div (50*v*(50*v-1)) 2
    have h7 := Nat.mod_lt (50*v*(50*v-1)) (by decide : 0 < 2)
    nlinarith only [h₃,h₄,h5,h6,h7,hp,hv]

def raw (v k l : ℕ) (x : Fin (tri v) → Bool) : Prop :=
  if (univ.filter (fun e => x e = true)).card < l then False
  else if l < (univ.filter (fun e => x e = true)).card then True
  else ∃ S : Finset (Fin v), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, i.val < j.val →
    (List.ofFn x).getD (tri j.val+i.val) false = true

def level (w l : ℕ) (p : Prop) : Prop :=
  if w < l then False else if l < w then True else p

theorem rawLevel {v k l : ℕ} (x : Fin (tri v) → Bool) :
    raw v k l x ↔ level (bits x).card l (cliqueN v k (bits x)) := by
  rw [cliqueRead]
  simp only [raw,level,bits,card_map]

def tag {m n : ℕ} (K : Finset ℕ) (e : Fin n) : Fin m ⊕ Bool :=
  if h : e.val < m then .inl ⟨e.val,h⟩ else .inr (decide (e.val ∈ K))

theorem bitMap {m n : ℕ} (x : Fin m → Bool) (K : Finset ℕ) (hm : m ≤ n)
    (hK : ∀ i ∈ K, m ≤ i ∧ i < n) :
    bits (fun e : Fin n => (tag K e).elim x id) = bits x ∪ K := by
  ext i
  by_cases hn : i < n
  · rw [inBits]
    have hr (f : Fin n → Bool) : (List.ofFn f).getD i false = f ⟨i,hn⟩ := by simp [List.getD,hn]
    rw [hr,mem_union,inBits]
    by_cases h : i < m
    · have hnot : i ∉ K := fun hi => (Nat.not_le_of_lt h) (hK _ hi).1
      simp [tag,h,hnot,List.getD]
    · rw [List.getD_eq_default _ _ (by simp; omega)]
      simp [tag,h]
  · have h1 : i ∉ bits (fun e : Fin n => (tag K e).elim x id) := fun hi => hn (bits_lt hi)
    have h2 : i ∉ bits x := fun hi => hn ((bits_lt hi).trans_le hm)
    have h3 : i ∉ K := fun hi => hn (hK i hi).2
    simp [h1,h2,h3]

theorem clamp {v k : ℕ} (E : Finset ℕ) :
    cliqueN v (min k (v+1)) E ↔ cliqueN v k E := by
  by_cases h : k ≤ v+1
  · rw [min_eq_left h]
  rw [min_eq_right (by omega : v+1 ≤ k)]
  have hn (b : ℕ) (hb : v < b) : ¬cliqueN v b E := by
    rintro ⟨s,hs,hc,_⟩
    have := card_le_card hs
    rw [card_range] at this
    omega
  simp [hn _ (by omega : v < v+1),hn _ (by omega : v < k)]

theorem reduce (v k l : ℕ) (hv : 32 ≤ v) (hl : l ≤ tri v) :
    ∃ p : Fin (tri (64*v)) → Fin (tri v) ⊕ Bool, ∀ x,
      raw (64*v) (64*v/16) (tri (64*v)/2) (fun e => (p e).elim x id) ↔ raw v k l x := by
  let k' := min k (v+1)
  let a := 4*v-k'
  have hk : k' ≤ v+1 := min_le_right .. 
  have ha : a+k' = 4*v := by dsimp [a]; omega
  let J := joined v a
  let L := tri (64*v)/2
  have hJ : J.card ≤ tri (5*v) := by
    change (Ico _ _).card ≤ _
    rw [Nat.card_Ico]
    have := tri_mono (show v+a ≤ 5*v by omega)
    omega
  have hL : J.card + l ≤ L := by
    have := (triBounds v hv).1
    dsimp [L]; omega
  obtain ⟨P,hPc,hPu,hP⟩ := pool v hv (L-(J.card+l))
    (Nat.le_trans (Nat.sub_le ..) (triBounds v hv).2)
  have lo (e : ℕ) (he : e ∈ P) : tri (v+a) ≤ e := by
    obtain ⟨i,j,hij,_,heq⟩ := decodeAux (hPu e he)
    have hp := hP i j hij (heq ▸ he)
    have := tri_mono (show v+a ≤ j by omega)
    omega
  have hdis : Disjoint J P := disjoint_left.mpr (by
    intro e he hp
    exact (Nat.not_le_of_lt (mem_Ico.mp he).2) (lo e hp))
  let K := J ∪ P
  have hK (i : ℕ) (hi : i ∈ K) : tri v ≤ i ∧ i < tri (64*v) := by
    have h1 := tri_mono (show v ≤ v+a by omega)
    have h2 := tri_mono (show v+a ≤ 64*v by omega)
    rcases mem_union.mp hi with hi | hi
    · obtain ⟨h3,h4⟩ := mem_Ico.mp hi
      omega
    · have := lo i hi; exact ⟨by omega,hPu i hi⟩
  have hcard : K.card+l = L := by
    dsimp only [K]
    rw [card_union_of_disjoint hdis,hPc]
    omega
  refine ⟨tag K,?_⟩
  intro x
  rw [rawLevel,rawLevel,bitMap _ _ (tri_mono (by omega)) hK]
  have hD : Disjoint (bits x) K := disjoint_left.mpr (by
    intro e he hk
    exact (Nat.not_le_of_lt (bits_lt he)) (hK e hk).1)
  rw [card_union_of_disjoint hD]
  have hC : cliqueN (64*v) (64*v/16) (bits x ∪ K) ↔ cliqueN v k (bits x) := by
    rw [show 64*v/16 = 4*v by omega,show bits x ∪ K = bits x ∪ joined v a ∪ P by
      exact (union_assoc ..).symm]
    exact (padded hv ha (fun _ he => bits_lt he) hP).trans (clamp _)
  simp only [level,hC,show ((bits x).card+K.card < tri (64*v)/2) ↔ (bits x).card < l by
    change (_ < L) ↔ _; omega,show (tri (64*v)/2 < (bits x).card+K.card) ↔ l < (bits x).card by
    change (L < _) ↔ _; omega]

def hard (k l : ℕ → ℕ) := ∀ c v0 : ℕ, ∃ v : ℕ, v0 ≤ v ∧
  ∀ C : Circuit, PEqualNP.MetaComplexity.Monotone2 C →
    (∀ x, C.eval (List.ofFn x) = true ↔ raw v (k v) (l v) x) → v^c < C.size

theorem finish (k l : ℕ → ℕ) (h : hard k l) :
    hard (fun v => v/16) (fun v => tri v/2) := by
  intro c v0
  obtain ⟨v,hv,hH⟩ := h (2*c+1) (max 64 v0)
  have hv' : 64 ≤ v := (le_max_left ..).trans hv
  have hv0 : v0 ≤ v := (le_max_right ..).trans hv
  have hl : l v ≤ tri v := by
    by_contra! hn
    let F : Circuit := ⟨[],tri v⟩
    have hF := hH F (by intro g hg; simp [F] at hg) (by
      intro x
      have hx : (univ.filter (fun e => x e = true)).card ≤ tri v := by
        exact (card_filter_le ..).trans_eq (by simp)
      have hlt := hx.trans_lt hn
      simp [raw,hlt,F,Circuit.eval,Circuit.wires])
    change v^(2*c+1) < 0 at hF
    omega
  obtain ⟨p,hp⟩ := reduce v (k v) (l v) (by omega) hl
  refine ⟨64*v,by omega,?_⟩
  intro C hm hC
  have hD := hH (restrictCircuit C (List.ofFn p)) (restrictMono hm _) (by
    intro x
    rw [restrictEval,List.map_ofFn]
    exact (hC _).trans (hp x))
  rw [restrictSize] at hD
  have hpow : (64*v)^c ≤ v^(2*c) := by
    rw [pow_mul,pow_two]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_right v hv') c
  have hpos : 0 < v^(2*c) := pow_pos (by omega) _
  rw [pow_succ] at hD
  nlinarith only [hpow,hpos,hv',hD,Nat.mul_le_mul_left (v^(2*c)) hv']

end PEqualNP.Outside.L_clb_722

theorem PEqualNP.Outside.L_clb_722 : ∀ (k l : ℕ → ℕ),
  (∀ c v0 : ℕ, ∃ v : ℕ, v0 ≤ v ∧
    ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C →
      (∀ x : Fin (v * (v - 1) / 2) → Bool, (C.eval (List.ofFn x) = true ↔ (if (Finset.univ.filter (fun e : Fin (v * (v - 1) / 2) => x e = true)).card < l v then False else if l v < (Finset.univ.filter (fun e : Fin (v * (v - 1) / 2) => x e = true)).card then True else (∃ S : Finset (Fin v), S.card = k v ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)))) →
      v ^ c < C.size) →
  ∀ c v0 : ℕ, ∃ v : ℕ, v0 ≤ v ∧
    ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C →
      (∀ x : Fin (v * (v - 1) / 2) → Bool, (C.eval (List.ofFn x) = true ↔ (if (Finset.univ.filter (fun e : Fin (v * (v - 1) / 2) => x e = true)).card < v * (v - 1) / 2 / 2 then False else if v * (v - 1) / 2 / 2 < (Finset.univ.filter (fun e : Fin (v * (v - 1) / 2) => x e = true)).card then True else (∃ S : Finset (Fin v), S.card = v / 16 ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)))) →
      v ^ c < C.size := by
  exact PEqualNP.Outside.L_clb_722.finish
