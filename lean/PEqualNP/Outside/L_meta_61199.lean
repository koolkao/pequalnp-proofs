import PEqualNP.Defs
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace PEqualNP.Outside.L_meta_61199_aux
section

abbrev F := ZMod 3

abbrev Cube (n : ℕ) := Fin n → Bool

def cut {n : ℕ} (f : Cube (n+1) → F) (b : Bool) (t : Cube n) : F :=
  f (Fin.cons b t)

def Low : (n : ℕ) → ℕ → (Cube n → F) → Prop
  | 0, _, _ => True
  | n+1, d, f => (∀ b, Low n d (cut f b)) ∧
      (if d = 0 then cut f true = cut f false
       else Low n (d-1) (cut f true - cut f false))

theorem low_const (n d : ℕ) (v : F) : Low n d (fun _ => v) := by
  induction n generalizing d v with
  | zero => trivial
  | succ n ih =>
    constructor
    · exact fun _ => ih d v
    · split
      · rfl
      · convert ih (d-1) 0 using 1
        ext t
        simp [cut]

theorem low_add {n d : ℕ} {f g : Cube n → F} (hf : Low n d f)
    (hg : Low n d g) : Low n d (f + g) := by
  induction n generalizing d with
  | zero => trivial
  | succ n ih =>
    obtain ⟨hf, hf'⟩ := hf
    obtain ⟨hg, hg'⟩ := hg
    constructor
    · exact fun b => ih (hf b) (hg b)
    · by_cases hd : d = 0
      · simp only [hd] at hf' hg' ⊢
        change cut f true + cut g true = cut f false + cut g false
        rw [hf', hg']
      · simp only [ite_eq_right hd] at hf' hg' ⊢
        convert ih hf' hg' using 1
        ext t
        simp [cut]
        ring

theorem low_mono {n d e : ℕ} {f : Cube n → F} (h : Low n d f) (he : d ≤ e) :
    Low n e f := by
  induction n generalizing d e with
  | zero => trivial
  | succ n ih =>
    obtain ⟨h,h'⟩ := h
    constructor
    · exact fun b => ih (h b) he
    · by_cases hd : d = 0
      · simp only [ite_eq_left hd] at h'
        split
        · exact h'
        · rw [h', sub_self]
          exact low_const _ _ 0
      · have he' : e ≠ 0 := by omega
        simp only [ite_eq_right hd, ite_eq_right he'] at h' ⊢
        exact ih h' (by omega)

theorem low_mul {n d e : ℕ} {f g : Cube n → F} (hf : Low n d f)
    (hg : Low n e g) : Low n (d+e) (f*g) := by
  induction n generalizing d e with
  | zero => trivial
  | succ n ih =>
    obtain ⟨hf,hf'⟩ := hf
    obtain ⟨hg,hg'⟩ := hg
    constructor
    · exact fun b => ih (hf b) (hg b)
    · by_cases hd : d = 0 <;> by_cases he : e = 0
      · simp only [hd, he, zero_add] at hf' hg' ⊢
        change cut f true * cut g true = cut f false * cut g false
        rw [hf',hg']
      · have hh : d+e ≠ 0 := by omega
        simp only [ite_eq_left hd, ite_eq_right he, ite_eq_right hh] at hf' hg' ⊢
        have eqn : cut (f*g) true - cut (f*g) false =
            cut f false * (cut g true - cut g false) := by
          change cut f true * cut g true - cut f false * cut g false = _
          rw [hf', mul_sub]
        rw [eqn, show d+e-1 = d+(e-1) by omega]
        exact ih (hf false) hg'
      · have hh : d+e ≠ 0 := by omega
        simp only [ite_eq_right hd, ite_eq_left he, ite_eq_right hh] at hf' hg' ⊢
        have eqn : cut (f*g) true - cut (f*g) false =
            (cut f true - cut f false) * cut g false := by
          change cut f true * cut g true - cut f false * cut g false = _
          rw [hg', sub_mul]
        rw [eqn, show d+e-1 = (d-1)+e by omega]
        exact ih hf' (hg false)
      · have hh : d+e ≠ 0 := by omega
        simp only [ite_eq_right hd, ite_eq_right he, ite_eq_right hh] at hf' hg' ⊢
        have eqn : cut (f*g) true - cut (f*g) false =
            (cut f true - cut f false)*cut g true +
            cut f false*(cut g true - cut g false) := by
          change cut f true * cut g true - cut f false * cut g false = _
          ring
        rw [eqn]
        apply low_add
        · rw [show d+e-1 = (d-1)+e by omega]
          exact ih hf' (hg true)
        · rw [show d+e-1 = d+(e-1) by omega]
          exact ih (hf false) hg'

def weight {n : ℕ} (f : Cube n → F) : ℕ :=
  (Finset.univ.filter (fun z => f z ≠ 0)).card

theorem weight_split {n : ℕ} (f : Cube (n+1) → F) :
    weight f = weight (cut f true) + weight (cut f false) := by
  classical
  let e := (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).symm
  unfold weight
  have h := Finset.card_map e.toEmbedding (s := Finset.univ.filter (fun t => f t ≠ 0))
  rw [← h]
  rw [show (Finset.univ.filter (fun t => f t ≠ 0)).map e.toEmbedding =
      (({true} : Finset Bool) ×ˢ (Finset.univ.filter (fun t => cut f true t ≠ 0))) ∪
      (({false} : Finset Bool) ×ˢ (Finset.univ.filter (fun t => cut f false t ≠ 0))) by
    ext ⟨b,t⟩
    cases b <;> simp only [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_product, Finset.mem_singleton] <;> simp [e, cut]]
  rw [Finset.card_union_of_disjoint]
  · simp
  · exact Finset.disjoint_left.mpr (by simp +contextual)

theorem weight_bound {n d : ℕ} {f : Cube n → F} (hf : Low n d f)
    (hne : ∃ z, f z ≠ 0) : 2^(n-d) ≤ weight f := by
  classical
  have pos {m : ℕ} {g : Cube m → F} (hh : ∃ z, g z ≠ 0) : 1 ≤ weight g :=
    Finset.card_pos.mpr (by simpa [Finset.Nonempty] using hh)
  induction n generalizing d with
  | zero => simpa using pos hne
  | succ n ih =>
    obtain ⟨hf,hf'⟩ := hf
    by_cases hd : n < d
    · simpa [Nat.sub_eq_zero_of_le (show n+1 ≤ d by omega)] using pos hne
    rw [weight_split]
    by_cases ht : ∃ z, cut f true z ≠ 0
    · by_cases hs : ∃ z, cut f false z ≠ 0
      · have h1 := ih (hf true) ht
        have h2 := ih (hf false) hs
        rw [show n+1-d = (n-d)+1 by omega, pow_succ]
        omega
      · have hz : cut f false = 0 := funext (by simpa using hs)
        have dd : d ≠ 0 := by
          intro hh
          rw [ite_eq_left hh, hz] at hf'
          simp [hf'] at ht
        rw [ite_eq_right dd, hz, sub_zero] at hf'
        have h1 := ih hf' ht
        rw [show n+1-d = n-(d-1) by omega]
        omega
    · have hz : cut f true = 0 := funext (by simpa using ht)
      have hs : ∃ z, cut f false z ≠ 0 := by
        obtain ⟨z,hz'⟩ := hne
        refine ⟨Fin.tail z, ?_⟩
        cases hb : z 0
        · simpa [cut, ← hb] using hz'
        · have ht' := congrFun hz (Fin.tail z)
          simp [cut, ← hb] at ht'
          contradiction
      have dd : d ≠ 0 := by
        intro hh
        rw [ite_eq_left hh, hz] at hf'
        simp [← hf'] at hs
      rw [ite_eq_right dd, hz, zero_sub] at hf'
      have h1 := ih hf' (by simpa using hs)
      have hw : weight (-cut f false) = weight (cut f false) := by simp [weight]
      rw [hw] at h1
      rw [show n+1-d = n-(d-1) by omega]
      omega

theorem low_tail {n d : ℕ} {f : Cube n → F} (hf : Low n d f) :
    Low (n+1) d (fun z => f (Fin.tail z)) := by
  have he (b : Bool) : cut (fun z => f (Fin.tail z)) b = f := by
    ext t
    simp [cut, Fin.tail_cons]
  constructor
  · intro b
    rw [he]
    exact hf
  · rw [he, he]
    split
    · rfl
    · rw [sub_self]
      exact low_const _ _ 0

theorem low_head {n : ℕ} (f : Bool → F) :
    Low (n+1) 1 (fun z => f (z 0)) := by
  have he (b : Bool) : cut (fun z : Cube (n+1) => f (z 0)) b = fun _ => f b := by
    ext t
    simp [cut]
  constructor
  · intro b
    rw [he]
    exact low_const _ _ _
  · simp only [one_ne_zero, ite_false, he]
    exact low_const _ _ _

theorem low_sub {n d : ℕ} {f g : Cube n → F} (hf : Low n d f) (hg : Low n d g) :
    Low n d (f-g) := by
  have h := low_mul (low_const n 0 (-1)) hg
  rw [zero_add] at h
  convert low_add hf h using 1
  ext z
  simp [sub_eq_add_neg]

theorem low_prod {α : Type} {n : ℕ} (s : Finset α) (f : α → Cube n → F)
    (hf : ∀ i ∈ s, Low n 1 (f i)) :
    Low n s.card (fun z => ∏ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using low_const n 0 1
  | @insert a s ha ih =>
    simp only [Finset.card_insert_of_notMem ha, Finset.prod_insert ha]
    rw [Nat.add_comm]
    exact low_mul (hf a (by simp)) (ih (fun i hi => hf i (by simp [hi])))

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem cross_walk {G : SimpleGraph V} {S : Finset V} {a b : V} (w : G.Walk a b)
    (ha : a ∈ S) (hb : b ∉ S) :
    ∃ p ∈ S, ∃ q ∉ S, G.Adj p q := by
  induction w with
  | nil => contradiction
  | @cons a v b edge w ih =>
    by_cases hv : v ∈ S
    · exact ih hv hb
    · exact ⟨a,ha,v,hv,edge⟩

noncomputable def charged (G : SimpleGraph V) (R : Finset V) : Finset (Sym2 V) := by
  classical
  exact G.edgeFinset.filter (fun e => ¬ ∃ a ∈ R, ∃ b ∈ R, e = s(a,b))

theorem neg_distinct : ∀ d : F, d ≠ 0 → -d ≠ d := by decide

set_option maxHeartbeats 900000 in
theorem layout (G : SimpleGraph V) (R : Finset V) (w : V → F)
    (hw : ∀ a b, G.Adj a b → w a ≠ w b)
    (hr : ∀ v, ∃ r ∈ R, G.Reachable r v)
    (n : ℕ) (hn : R.card+n ≤ Fintype.card V) :
    ∃ (S : Finset V) (E : Finset (Sym2 V)) (y : Cube n → V → F),
      R ⊆ S ∧ S.card = R.card+n ∧ E ⊆ charged G R ∧ E.card = n ∧
      (∀ a b, s(a,b) ∈ E → a ∈ S ∧ b ∈ S ∧ ∀ z, y z a ≠ y z b) ∧
      (∀ v, Low n 1 (fun z => y z v)) ∧
      (∀ z r, r ∈ R → y z r = w r) ∧
      (∀ z t, (∀ v ∈ S, y z v = y t v) → z = t) ∧
      y (fun _ => false) = w := by
  classical
  induction n with
  | zero =>
    refine ⟨R,∅,fun _ => w, Finset.Subset.rfl, by simp, by simp, by simp, ?_,
      fun v => low_const _ _ _, fun _ _ _ => rfl, fun _ _ _ => Subsingleton.elim _ _, rfl⟩
    simp
  | succ n ih =>
    obtain ⟨S,E,y,hR,hS,hE,he,hgood,hlow,hroot,hinj,hbase⟩ := ih (by omega)
    obtain ⟨v,hv⟩ : ∃ v, v ∉ S := by
      by_contra! hh
      have hs : S = Finset.univ := Finset.eq_univ_of_forall hh
      simp [hs] at hS
      omega
    obtain ⟨r,hrR,⟨path⟩⟩ := hr v
    obtain ⟨a,ha,b,hb,hab⟩ := cross_walk path (hR hrR) hv
    let δ := w b - w a
    have hd : δ ≠ 0 := sub_ne_zero.mpr (hw _ _ hab).symm
    let step := fun q : Bool => if q then -δ else δ
    have hs0 (q : Bool) : step q ≠ 0 := by cases q <;> simpa [step] using hd
    have hs1 : Function.Injective step := by
      have hh := neg_distinct δ hd
      intro i j hij
      cases i <;> cases j
      · rfl
      · exact False.elim (hh hij.symm)
      · exact False.elim (hh hij)
      · rfl
    let Y := fun (z : Cube (n+1)) (v : V) =>
      if v = b then y (Fin.tail z) a + step (z 0) else y (Fin.tail z) v
    have hold (z : Cube (n+1)) {v : V} (hv : v ∈ S) :
        Y z v = y (Fin.tail z) v := by
      simp [Y, ne_of_mem_of_not_mem hv hb]
    have hnew (z : Cube (n+1)) : Y z b = y (Fin.tail z) a + step (z 0) := by simp [Y]
    have hnE : s(a,b) ∉ E := fun h => hb (hgood a b h).2.1
    refine ⟨insert b S, insert s(a,b) E, Y, fun i hi => Finset.mem_insert_of_mem (hR hi),
      by simp [hb,hS,Nat.add_assoc], ?_, by simp [hnE,he], ?_, ?_, ?_, ?_, ?_⟩
    · apply Finset.insert_subset _ hE
      simp only [charged, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet, hab, true_and]
      rintro ⟨u,hu,v,hv,heq⟩
      rcases Sym2.eq_iff.mp heq with ⟨_,rfl⟩ | ⟨_,rfl⟩
      · exact hb (hR hv)
      · exact hb (hR hu)
    · intro u v hh
      rcases Finset.mem_insert.mp hh with heq | he'
      · rcases Sym2.eq_iff.mp heq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · refine ⟨by simp [ha],by simp,fun z => ?_⟩
          rw [hold z ha,hnew]
          simpa using hs0 (z 0)
        · refine ⟨by simp,by simp [ha],fun z => Ne.symm ?_⟩
          rw [hold z ha,hnew]
          simpa using hs0 (z 0)
      · obtain ⟨hu,hv,hh⟩ := hgood u v he'
        exact ⟨Finset.mem_insert_of_mem hu,Finset.mem_insert_of_mem hv,
          fun z => by rw [hold z hu,hold z hv]; exact hh _⟩
    · intro v
      by_cases hp : v = b
      · simpa [Y,hp,Pi.add_def] using low_add (low_tail (hlow a)) (low_head step)
      · simpa [Y,hp] using low_tail (hlow v)
    · intro z r hr
      rw [hold z (hR hr), hroot _ _ hr]
    · intro z t heq
      have ht : Fin.tail z = Fin.tail t := hinj _ _ (fun v hv => by
        simpa only [hold z hv, hold t hv] using heq v (Finset.mem_insert_of_mem hv))
      have hh := heq b (Finset.mem_insert_self ..)
      rw [hnew,hnew,ht] at hh
      have h0 := hs1 (add_left_cancel hh)
      rw [← Fin.cons_self_tail z, ← Fin.cons_self_tail t, ht, h0]
    · funext v
      change (if v = b then y (fun _ => false) a + step false else y (fun _ => false) v) = w v
      rw [hbase]
      split
      · subst v
        simp [step,δ]
      · rfl

omit [Fintype V] [DecidableEq V] in
theorem rep_exists (e : Sym2 V) : ∃ p : V × V, s(p.1,p.2) = e :=
  Sym2.inductionOn e (fun a b => ⟨(a,b),rfl⟩)

noncomputable def ends (e : Sym2 V) : V × V := (rep_exists e).choose

omit [Fintype V] [DecidableEq V] in
theorem ends_eq (e : Sym2 V) : s((ends e).1,(ends e).2) = e :=
  (rep_exists e).choose_spec

omit [Fintype V] [DecidableEq V] in
theorem ends_ne (e : Sym2 V) (f : V → F) {a b : V} (hh : e = s(a,b)) :
    f (ends e).1 ≠ f (ends e).2 ↔ f a ≠ f b := by
  rcases Sym2.eq_iff.mp ((ends_eq e).trans hh) with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · rw [h1,h2]
  · rw [h1,h2,ne_comm]

noncomputable def exts (G : SimpleGraph V) (R : Finset V) (w : V → F)
    (D : Finset (V × F)) : Finset (V → F) := by
  classical
  exact Finset.univ.filter (fun t => (∀ a b, G.Adj a b → t a ≠ t b) ∧
    (∀ a ∈ R, t a = w a) ∧ ∀ p ∈ D, t p.1 ≠ p.2)

theorem rooted (G : SimpleGraph V) (R : Finset V) (w : V → F) (D : Finset (V × F))
    (hw : ∀ a b, G.Adj a b → w a ≠ w b) (hD : ∀ p ∈ D, w p.1 ≠ p.2)
    (hr : ∀ v, ∃ r ∈ R, G.Reachable r v) :
    2^(2*(Fintype.card V-R.card)-((charged G R).card+D.card)) ≤
      (exts G R w D).card := by
  classical
  let n := Fintype.card V - R.card
  obtain ⟨S,E,y,_,_,hE,he,hgood,hlow,hroot,hinj,hbase⟩ := layout G R w hw hr n
    (by dsimp [n]; have := Finset.card_le_univ R; omega)
  let B := charged G R \ E
  let p := fun z => ∏ e ∈ B, (y z (ends e).1 - y z (ends e).2)
  let q := fun z => ∏ i ∈ D, (y z i.1 - i.2)
  have hp : Low n B.card p := low_prod B _ (fun e _ => low_sub (hlow _) (hlow _))
  have hq : Low n D.card q := low_prod D _ (fun i _ => low_sub (hlow _) (low_const _ _ _))
  have hne : ∃ z, (p*q) z ≠ 0 := by
    refine ⟨fun _ => false,mul_ne_zero ?_ ?_⟩
    · apply Finset.prod_ne_zero_iff.mpr
      intro e he'
      rw [hbase]
      apply sub_ne_zero.mpr
      apply hw
      have hmem := (Finset.mem_sdiff.mp he').1
      have hmem' := (Finset.mem_filter.mp (show e ∈ charged G R from hmem)).1
      rwa [← SimpleGraph.mem_edgeSet, ends_eq, ← SimpleGraph.mem_edgeFinset]
    · apply Finset.prod_ne_zero_iff.mpr
      intro i hi
      rw [hbase]
      exact sub_ne_zero.mpr (hD i hi)
  have hbound := weight_bound (low_mul hp hq) hne
  have hc : B.card = (charged G R).card - n := by
    rw [← he]
    exact Finset.card_sdiff_of_subset hE
  have hle := Finset.card_le_card hE
  rw [he] at hle
  have hexp : 2*n-((charged G R).card+D.card) = n-(B.card+D.card) := by omega
  change 2^(2*n-_) ≤ _
  rw [hexp]
  apply hbound.trans
  apply Finset.card_le_card_of_injOn y
  · intro z hz
    have hh := (Finset.mem_filter.mp hz).2
    have hpq := mul_ne_zero_iff.mp hh
    have hp' := Finset.prod_ne_zero_iff.mp (show p z ≠ 0 from hpq.1)
    have hq' := Finset.prod_ne_zero_iff.mp (show q z ≠ 0 from hpq.2)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,hroot z,fun i hi => sub_ne_zero.mp (hq' _ hi)⟩
    intro a b hab
    by_cases h : s(a,b) ∈ E
    · exact (hgood a b h).2.2 z
    by_cases hch : s(a,b) ∈ charged G R
    · exact (ends_ne _ _ rfl).mp (sub_ne_zero.mp (hp' _ (Finset.mem_sdiff.mpr ⟨hch,h⟩)))
    · have hh : ∃ a' ∈ R, ∃ b' ∈ R, s(a,b) = s(a',b') := by
        by_contra hh
        exact hch (Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hab,hh⟩)
      obtain ⟨a',ha,b',hb,eq⟩ := hh
      rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · simpa only [hroot z _ ha,hroot z _ hb] using hw _ _ hab
      · simpa only [hroot z _ hb,hroot z _ ha] using hw _ _ hab
  · intro z _ t _ hh
    exact hinj _ _ (fun v _ => congrFun hh v)

abbrev Vec (n : ℕ) := Fin n → F

def sl {n : ℕ} (f : Vec (n+1) → F) (a : F) (z : Vec n) := f (Fin.cons a z)

def Aff : (n : ℕ) → (Vec n → F) → Prop
  | 0, _ => True
  | n+1, f => (∀ a, Aff n (sl f a)) ∧ ∃ k : F, ∀ a z, sl f a z = sl f 0 z + a*k

theorem aff_const (n : ℕ) (c : F) : Aff n (fun _ => c) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨fun _ => ih,0,fun _ _ => by simp [sl]⟩

theorem aff_coord {n : ℕ} (i : Fin n) : Aff n (fun z => z i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      refine ⟨fun a => ?_,1,fun _ _ => by simp [sl]⟩
      exact aff_const n a
    | succ i =>
      refine ⟨fun a => ?_,0,fun _ _ => by simp [sl]⟩
      exact ih i

theorem aff_add {n : ℕ} {f g : Vec n → F} (hf : Aff n f) (hg : Aff n g) :
    Aff n (f+g) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    obtain ⟨hf,k,hk⟩ := hf
    obtain ⟨hg,l,hl⟩ := hg
    refine ⟨fun a => ih (hf a) (hg a),k+l,?_⟩
    intro a z
    change sl f a z + sl g a z = sl f 0 z + sl g 0 z + _
    rw [hk a,hl a]; ring

theorem aff_sub {n : ℕ} {f g : Vec n → F} (hf : Aff n f) (hg : Aff n g) :
    Aff n (f-g) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    obtain ⟨hf,k,hk⟩ := hf
    obtain ⟨hg,l,hl⟩ := hg
    refine ⟨fun a => ih (hf a) (hg a),k-l,?_⟩
    intro a z
    change sl f a z - sl g a z = sl f 0 z - sl g 0 z + _
    rw [hk a,hl a]; ring

def Reg : (n : ℕ) → ℤ → (Vec n → F) → Prop
  | 0, d, f => 0 ≤ d ∨ f = 0
  | n+1, d, f =>
    (∀ a, Reg n d (sl f a)) ∧
    (∀ a b, Reg n (d-1) (sl f a - sl f b)) ∧
    Reg n (d-2) (sl f 0 + sl f 1 + sl f 2)

theorem reg_zero (n : ℕ) (d : ℤ) : Reg n d 0 := by
  induction n generalizing d with
  | zero => exact Or.inr rfl
  | succ n ih =>
    have hh (a : F) : sl (0 : Vec (n+1) → F) a = 0 := rfl
    exact ⟨fun _ => ih d,fun _ _ => by simp only [hh,sub_self]; exact ih _,by
      simp only [hh,zero_add]; exact ih _⟩

theorem reg_neg {n : ℕ} {d : ℤ} {f : Vec n → F} (hr : Reg n d f) (hd : d < 0) :
    f = 0 := by
  induction n with
  | zero => exact hr.resolve_left (by omega)
  | succ n ih =>
    funext z
    have hh := congrFun (ih (hr.1 (z 0))) (Fin.tail z)
    simpa [sl] using hh

theorem reg_const (n : ℕ) (c : F) : Reg n 0 (fun _ => c) := by
  induction n with
  | zero => exact Or.inl le_rfl
  | succ n ih =>
    have hh (a : F) : sl (fun _ : Vec (n+1) => c) a = fun _ => c := rfl
    refine ⟨fun _ => ih,fun _ _ => by rw [hh,hh,sub_self]; exact reg_zero ..,?_⟩
    have he := (show ∀ a : F, a+a+a=0 by decide) c
    convert reg_zero n (0-2) using 1
    ext z
    exact he

theorem reg_add {n : ℕ} {d : ℤ} {f g : Vec n → F} (hf : Reg n d f) (hg : Reg n d g) :
    Reg n d (f+g) := by
  induction n generalizing d with
  | zero =>
    by_cases hd : d < 0
    · rw [reg_neg hf hd,reg_neg hg hd,zero_add]; exact reg_zero ..
    · exact Or.inl (by omega)
  | succ n ih =>
    refine ⟨fun a => ih (hf.1 a) (hg.1 a),fun a b => ?_,?_⟩
    · convert ih (hf.2.1 a b) (hg.2.1 a b) using 1
      ext z; simp [sl]; ring
    · convert ih hf.2.2 hg.2.2 using 1
      ext z; simp [sl]; ring

theorem reg_scale {n : ℕ} {d : ℤ} {f : Vec n → F} (hf : Reg n d f) (c : F) :
    Reg n d (fun z => f z * c) := by
  induction n generalizing d with
  | zero =>
    by_cases hd : d < 0
    · rw [reg_neg hf hd]; simp only [Pi.zero_apply,zero_mul]; exact reg_zero 0 d
    · exact Or.inl (by omega)
  | succ n ih =>
    refine ⟨fun a => ih (hf.1 a),fun a b => ?_,?_⟩
    · convert ih (hf.2.1 a b) using 1
      ext z; simp [sl]; ring
    · convert ih hf.2.2 using 1
      ext z; simp [sl]; ring

theorem reg_mul {n : ℕ} {d : ℤ} {f g : Vec n → F} (hf : Reg n d f) (hg : Aff n g) :
    Reg n (d+1) (f*g) := by
  induction n generalizing d with
  | zero =>
    by_cases hd : d < 0
    · rw [reg_neg hf hd,zero_mul]; exact reg_zero ..
    · exact Or.inl (by omega)
  | succ n ih =>
    obtain ⟨hg,k,hk⟩ := hg
    refine ⟨fun a => ih (hf.1 a) (hg a),fun a b => ?_,?_⟩
    · rw [show d+1-1=d by omega]
      have h := ih (hf.2.1 a b) (hg a)
      rw [show d-1+1=d by omega] at h
      convert reg_add h (reg_scale (hf.1 b) ((a-b)*k)) using 1
      ext z
      change sl f a z * sl g a z - sl f b z * sl g b z =
        (sl f a z - sl f b z) * sl g a z + sl f b z * ((a-b)*k)
      rw [hk a,hk b]; ring
    · rw [show d+1-2=d-1 by omega]
      have h := ih hf.2.2 (hg 0)
      rw [show d-2+1=d-1 by omega] at h
      convert reg_add h (reg_scale (hf.2.1 1 2) k) using 1
      ext z
      change sl f 0 z * sl g 0 z + sl f 1 z * sl g 1 z + sl f 2 z * sl g 2 z =
        (sl f 0 z + sl f 1 z + sl f 2 z)*sl g 0 z + (sl f 1 z - sl f 2 z)*k
      rw [hk 1,hk 2,show (2 : F) = -1 by decide]
      ring

theorem reg_prod {α : Type} {n : ℕ} (s : Finset α) (f : α → Vec n → F)
    (hf : ∀ i ∈ s, Aff n (f i)) :
    Reg n s.card (fun z => ∏ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using reg_const n 1
  | @insert a s ha ih =>
    simp only [Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one,Finset.prod_insert ha]
    simpa only [Pi.mul_def,mul_comm] using reg_mul
      (ih (fun i hi => hf i (by simp [hi]))) (hf a (by simp))

noncomputable def support {n : ℕ} (S : Fin n → Finset F) (f : Vec n → F) : Finset (Vec n) := by
  classical
  exact (Fintype.piFinset S).filter (fun z => f z ≠ 0)

theorem mem_support {n : ℕ} {S : Fin n → Finset F} {f : Vec n → F} {z : Vec n} :
    z ∈ support S f ↔ (∀ i, z i ∈ S i) ∧ f z ≠ 0 := by
  classical
  simp [support,Fintype.mem_piFinset]

theorem certificate {n : ℕ} (S : Fin n → Finset F) (f : Vec n → F) (d : ℤ)
    (hr : Reg n d f) (hp : (support S f).Nonempty) :
    ∃ a r : ℕ, a ≤ (∑ i, if (S i).card = 3 then 1 else 0) ∧
      ((∑ i, ((S i).card-1) : ℕ) : ℤ) ≤ d+2*(a : ℤ)+r ∧
      3^a*2^r ≤ (support S f).card := by
  classical
  induction n generalizing d with
  | zero =>
    have hd : 0 ≤ d := by
      by_contra! hh
      obtain ⟨z,hz⟩ := hp
      exact (mem_support.mp hz).2 (congrFun (reg_neg hr hh) z)
    exact ⟨0,0,by simp,by simpa using hd,by simpa using Finset.card_pos.mpr hp⟩
  | succ n ih =>
    let U := fun i : Fin n => S i.succ
    let B := fun a => support U (sl f a)
    let Q := (S 0).filter (fun a => (B a).Nonempty)
    have hQ : Q.Nonempty := by
      obtain ⟨z,hz⟩ := hp
      obtain ⟨hs,hf⟩ := mem_support.mp hz
      refine ⟨z 0,Finset.mem_filter.mpr ⟨hs 0,Fin.tail z,mem_support.mpr ⟨fun i => hs i.succ,?_⟩⟩⟩
      simpa [sl] using hf
    obtain ⟨x,hx,hmin⟩ := Finset.exists_min_image Q (fun a => (B a).card) hQ
    have hx' := Finset.mem_filter.mp hx
    have hsub : Q ⊆ S 0 := Finset.filter_subset ..
    have hc := Finset.card_le_card hsub
    have hc3 : (S 0).card ≤ 3 := by simpa using Finset.card_le_univ (S 0)
    have hc1 := Finset.card_pos.mpr hQ
    let e := (S 0).card-Q.card
    have he : e ≤ 2 := by dsimp [e]; omega
    have hdead {a} (ha : a ∈ S 0) (hd : a ∉ Q) {z} (hz : ∀ i, z i ∈ U i) :
        sl f a z = 0 := by
      by_contra hh
      exact hd (Finset.mem_filter.mpr ⟨ha,z,mem_support.mpr ⟨hz,hh⟩⟩)
    have hred : ∃ g, Reg n (d-e) g ∧ support U g = B x := by
      have hEq {g : Vec n → F} (hg : ∀ z, (∀ i, z i ∈ U i) → g z = sl f x z) :
          support U g = B x := by
        ext z
        change z ∈ support U g ↔ z ∈ support U (sl f x)
        rw [mem_support,mem_support]
        exact and_congr_right (fun hz => by rw [hg z hz])
      interval_cases e' : e
      · exact ⟨sl f x,by simpa [e'] using hr.1 x,rfl⟩
      · have hd : ((S 0) \ Q).Nonempty := by
          apply Finset.card_pos.mp
          rw [Finset.card_sdiff_of_subset hsub]
          exact (show 0 < e by omega)
        obtain ⟨y,hy⟩ := hd
        obtain ⟨hy1,hy2⟩ := Finset.mem_sdiff.mp hy
        refine ⟨sl f x - sl f y,by simpa [e'] using hr.2.1 x y,hEq ?_⟩
        intro z hz
        simp [hdead hy1 hy2 hz]
      · have hsz : (S 0).card = 3 := by dsimp [e] at e'; omega
        have hs : S 0 = Finset.univ :=
          Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [hsz])
        have hq : Q = {x} := Finset.eq_of_subset_of_card_le
          (s := {x}) (t := Q) (Finset.singleton_subset_iff.mpr hx)
          (by simp; dsimp [e] at e'; omega) |>.symm
        refine ⟨sl f 0 + sl f 1 + sl f 2,by simpa [e'] using hr.2.2,hEq ?_⟩
        intro z hz
        have hv (a : F) : sl f a z = if a=x then sl f x z else 0 := by
          split
          · rename_i eq; rw [eq]
          · apply hdead (by simp [hs]) (by simpa [hq] using ‹a ≠ x›) hz
        change sl f 0 z + sl f 1 z + sl f 2 z = _
        rw [hv 0,hv 1,hv 2]
        have ident : ∀ (x t : F), (if 0=x then t else 0) + (if 1=x then t else 0) +
            (if 2=x then t else 0) = t := by decide
        exact ident _ _
    obtain ⟨g,hg,heq⟩ := hred
    obtain ⟨a,r,ha,hbudget,hweight⟩ := ih U g _ hg (heq.symm ▸ hx'.2)
    rw [heq] at hweight
    have htotal : Q.card * (B x).card ≤ (support S f).card := by
      calc
        _ = ∑ _i ∈ Q, (B x).card := by simp
        _ ≤ ∑ i ∈ Q, (B i).card := Finset.sum_le_sum hmin
        _ = (Q.sigma B).card := (Finset.card_sigma ..).symm
        _ ≤ _ := by
          apply Finset.card_le_card_of_injOn (fun z => Fin.cons z.1 z.2)
          · rintro ⟨b,z⟩ hz
            obtain ⟨hb,hz⟩ := Finset.mem_sigma.mp hz
            obtain ⟨hz,hf⟩ := mem_support.mp hz
            apply mem_support.mpr
            exact ⟨Fin.forall_fin_succ.mpr ⟨hsub hb,hz⟩,hf⟩
          · rintro ⟨b,z⟩ _ ⟨c,t⟩ _ hh
            have hh' := (Fin.consEquiv (fun _ : Fin (n+1) => F)).injective
              (a₁ := (b,z)) (a₂ := (c,t))
            obtain ⟨rfl,rfl⟩ := Prod.mk.inj (hh' hh)
            rfl
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    change ∃ a' r' : ℕ, a' ≤ (if (S 0).card = 3 then 1 else 0) +
        (∑ i, if (U i).card=3 then 1 else 0) ∧
      (((S 0).card-1 + ∑ i, ((U i).card-1) : ℕ) : ℤ) ≤ d+2*(a' : ℤ)+r' ∧ _
    have hmul := (Nat.mul_le_mul_left Q.card hweight).trans htotal
    dsimp [e] at hbudget
    have hcases : Q.card = 1 ∨ Q.card = 2 ∨ Q.card = 3 := by omega
    rcases hcases with hh | hh | hh
    · exact ⟨a,r,by omega,by omega,by simpa [hh] using hmul⟩
    · exact ⟨a,r+1,by omega,by omega,by simpa [hh,pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hmul⟩
    · have hs : (S 0).card = 3 := by omega
      exact ⟨a+1,r,by rw [ite_eq_left hs]; omega,by omega,by simpa [hh,pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hmul⟩


theorem remaining : ∀ u v t s : F, u ≠ v → t ≠ u → t ≠ v → s ≠ u → s ≠ v → t = s := by
  change ∀ u v t s : Fin 3, u ≠ v → t ≠ u → t ≠ v → s ≠ u → s ≠ v → t = s
  decide

open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V]

theorem three_root (G : SimpleGraph V) (R : Finset V) (w : V → F)
    (hw : ∀ a b, G.Adj a b → w a ≠ w b) :
    3^(2*(Fintype.card V-R.card)-(charged G R).card) ≤ (exts G R w ∅).card^2 := by
  classical
  let N := Fintype.card {v // v ∉ R}
  let e := Fintype.equivFin {v // v ∉ R}
  let Y := fun (z : Vec N) v => if hv : v ∈ R then w v else z (e ⟨v,hv⟩)
  have ha (v : V) : Aff N (fun z => Y z v) := by
    by_cases hv : v ∈ R
    · simpa only [Y,dite_eq_left hv] using aff_const N (w v)
    · simpa only [Y,dite_eq_right hv] using aff_coord (e ⟨v,hv⟩)
  let E := charged G R
  let p := fun z => ∏ i ∈ E, (Y z (ends i).1 - Y z (ends i).2)
  have hr : Reg N E.card p := reg_prod E _ (fun i _ => aff_sub (ha _) (ha _))
  let S := fun _ : Fin N => (Finset.univ : Finset F)
  let z₀ := fun i => w (e.symm i).val
  have hy (v : V) : Y z₀ v = w v := by
    by_cases hv : v ∈ R <;> simp [Y,z₀,hv]
  have hne : (support S p).Nonempty := by
    refine ⟨z₀,mem_support.mpr ⟨fun _ => Finset.mem_univ _,Finset.prod_ne_zero_iff.mpr ?_⟩⟩
    intro i hi
    rw [hy,hy]
    apply sub_ne_zero.mpr
    apply hw
    rw [← SimpleGraph.mem_edgeSet,ends_eq]
    exact SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp hi).1
  obtain ⟨a,r,_,hb,hwgt⟩ := certificate S p E.card hr hne
  have hN : N = Fintype.card V-R.card := by
    rw [show N = Fintype.card {v // ¬v ∈ R} from rfl,Fintype.card_subtype_compl]
    simp
  have hd : 2*(Fintype.card V-R.card)-E.card ≤ 2*a+r := by
    simp [S] at hb
    omega
  have hcount : (support S p).card ≤ (exts G R w ∅).card := by
    apply Finset.card_le_card_of_injOn Y
    · intro z hz
      have hh := Finset.prod_ne_zero_iff.mp (mem_support.mp hz).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,fun v hv => by simp [Y,hv],by simp⟩
      intro a b hab
      by_cases hm : s(a,b) ∈ E
      · exact (ends_ne _ _ rfl).mp (sub_ne_zero.mp (hh _ hm))
      · have hx : ∃ a' ∈ R, ∃ b' ∈ R, s(a,b) = s(a',b') := by
          by_contra hx
          exact hm (Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hab,hx⟩)
        obtain ⟨a',ha,b',hb,he⟩ := hx
        rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simpa [Y,ha,hb] using hw _ _ hab
    · intro z _ t _ hh
      funext i
      have := congrFun hh (e.symm i).val
      simpa [Y,(e.symm i).property] using this
  calc
    _ ≤ 3^(2*a+r) := Nat.pow_le_pow_right (by decide) hd
    _ ≤ (3^a*2^r)^2 := by
      rw [pow_add,mul_comm 2 a,pow_mul,mul_pow,show (2^r : ℕ)^2=(2^2)^r by rw [← pow_mul,← pow_mul,Nat.mul_comm]]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ ≤ _ := Nat.pow_le_pow_left (hwgt.trans hcount) _

theorem edge_bounds (G : SimpleGraph V) (a b : V) (he : G.Adj a b) (w : V → F)
    (hw : ∀ i j, G.Adj i j → w i ≠ w j) :
    let d := 2*Fintype.card V-(G.edgeFinset.card+3)
    3^d ≤ (exts G {a,b} w ∅).card^2 ∧
    (G.Connected → 2^d ≤ (exts G {a,b} w ∅).card) := by
  classical
  let R : Finset V := {a,b}
  have hab := he.ne
  have hc : R.card = 2 := by simp [R,hab]
  have hcm := Finset.card_le_univ R
  have hE : charged G R ⊆ G.edgeFinset.erase s(a,b) := by
    intro e hm
    obtain ⟨hg,hp⟩ := Finset.mem_filter.mp hm
    exact Finset.mem_erase.mpr ⟨fun hh => hp ⟨a,by simp [R],b,by simp [R],hh⟩,hg⟩
  have hle := Finset.card_le_card hE
  have hi : s(a,b) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr he
  rw [Finset.card_erase_of_mem hi] at hle
  have hm := Finset.card_pos.mpr ⟨_,hi⟩
  have hpow : 2*Fintype.card V-(G.edgeFinset.card+3) ≤
      2*(Fintype.card V-R.card)-(charged G R).card := by omega
  refine ⟨(Nat.pow_le_pow_right (by decide) hpow).trans (three_root G R w hw),fun hG => ?_⟩
  exact (Nat.pow_le_pow_right (by decide) hpow).trans (by
    simpa using rooted G R w ∅ hw (by simp) (fun v => ⟨a,by simp [R],hG.preconnected a v⟩))

def proper (G : SimpleGraph V) (w : V → F) := ∀ i j, G.Adj i j → w i ≠ w j

noncomputable def fiber {I : Type} (G : SimpleGraph V) (pin : I → V) (x : I → F) :=
  Finset.univ.filter (fun w => proper G w ∧ ∀ i, w (pin i) = x i)

def orb {I : Type} (x y : I → F) := ∃ π : Equiv.Perm F, ∀ i, y i = π (x i)

theorem mem_fiber {I : Type} {G : SimpleGraph V} {pin : I → V} {x : I → F} {w : V → F} :
    w ∈ fiber G pin x ↔ proper G w ∧ ∀ i, w (pin i) = x i := by simp [fiber]

theorem perm_unique : ∀ (π σ : Equiv.Perm F) (a b : F), a ≠ b →
    π a = σ a → π b = σ b → π = σ := by
  intro π σ a b hab ha hb
  ext c
  by_cases h : c=a
  · simpa [h] using ha
  by_cases h' : c=b
  · simpa [h'] using hb
  exact remaining (π a) (π b) _ _ (π.injective.ne hab) (π.injective.ne h) (π.injective.ne h')
    (ha ▸ σ.injective.ne h) (hb ▸ σ.injective.ne h')

theorem norm_bound {I : Type} (G : SimpleGraph V) (pin : I → V) (x : I → F)
    (hr : ∀ t, proper G t → orb x (t ∘ pin)) (a b : V) (w : V → F) (hne : w a ≠ w b) :
    (exts G {a,b} w ∅).card ≤ (fiber G pin x).card := by
  classical
  let S := exts G {a,b} w ∅
  have prop {t : V → F} (ht : t ∈ S) : proper G t := (Finset.mem_filter.mp ht).2.1
  let π := fun t : V → F => if hp : proper G t then (hr t hp).choose else Equiv.refl F
  have hπ {t : V → F} (ht : t ∈ S) (i : I) : t (pin i) = π t (x i) := by
    simpa [π,prop ht] using (hr t (prop ht)).choose_spec i
  let norm := fun (t : V → F) (v : V) => (π t).symm (t v)
  apply Finset.card_le_card_of_injOn norm
  · intro t ht
    exact mem_fiber.mpr ⟨fun i j hij => (π t).symm.injective.ne (prop ht i j hij),
      fun i => by simp [norm,hπ ht i]⟩
  · intro t ht u hu heq
    have ht' := (Finset.mem_filter.mp ht).2.2.1
    have hu' := (Finset.mem_filter.mp hu).2.2.1
    have he (v : V) (hv : v ∈ ({a,b} : Finset V)) :
        (π t).symm (w v) = (π u).symm (w v) := by
      simpa only [norm,ht' v hv,hu' v hv] using congrFun heq v
    have hperm := perm_unique _ _ _ _ hne (he a (by simp)) (he b (by simp))
    funext v
    apply (π u).symm.injective
    simpa only [norm,hperm] using congrFun heq v

omit [Fintype V] [DecidableEq V] in
theorem all_pins {I : Type} (G : SimpleGraph V) (pin : I → V) (x : I → F)
    (hr : ∀ t, proper G t → orb x (t ∘ pin)) (w : V → F) (hw : proper G w)
    (hx : ∀ i, w (pin i) = x i) (i j : I) :
    pin j ∈ (G.connectedComponentMk (pin i)).supp := by
  classical
  let K := G.connectedComponentMk (pin i)
  have hi : pin i ∈ K.supp := (K.mem_supp_iff _).mpr rfl
  by_contra hj
  have hh (z : F) : z = x j ↔ x i = x j := by
    let π := Equiv.swap (x i) z
    let t := fun v => if v ∈ K.supp then π (w v) else w v
    have hp : proper G t := by
      intro v s hadj
      have he := K.mem_supp_congr_adj hadj
      by_cases hv : v ∈ K.supp
      · simpa only [t,ite_eq_left hv,ite_eq_left (he.mp hv)] using π.injective.ne (hw v s hadj)
      · simpa only [t,ite_eq_right hv,ite_eq_right (mt he.mpr hv)] using hw v s hadj
    obtain ⟨σ,hσ⟩ := hr t hp
    have h1 : z = σ (x i) := by simpa only [Function.comp_apply,t,ite_eq_left hi,hx,π,Equiv.swap_apply_left] using hσ i
    have h2 : x j = σ (x j) := by simpa only [Function.comp_apply,t,ite_eq_right (show pin j ∉ K.supp from hj),hx] using hσ j
    calc
      z = x j ↔ σ (x i) = σ (x j) := by rw [← h1,← h2]
      _ ↔ _ := σ.injective.eq_iff
  have hEq := (hh (x j)).mp rfl
  have hbad := (hh (x j+1)).mpr hEq
  simp at hbad

omit [Fintype V] [DecidableEq V] in
theorem comp_lift (G : SimpleGraph V) (K : G.ConnectedComponent) (w : V → F)
    (hw : proper G w) (t : K → F) (ht : proper K.toSimpleGraph t) :
    proper G (fun v => if hv : v ∈ K.supp then t ⟨v,hv⟩ else w v) := by
  intro a b hab
  have hh := K.mem_supp_congr_adj hab
  by_cases ha : a ∈ K.supp
  · simpa only [dite_eq_left ha,dite_eq_left (hh.mp ha)] using
      ht ⟨a,ha⟩ ⟨b,hh.mp ha⟩ hab
  · simpa only [dite_eq_right ha,dite_eq_right (mt hh.mpr ha)] using hw a b hab

omit [DecidableEq V] in
theorem degree_comp (G : SimpleGraph V) (K : G.ConnectedComponent) (v : K) :
    K.toSimpleGraph.degree v ≤ G.degree v.val := by
  classical
  apply Finset.card_le_card_of_injOn Subtype.val
  · intro u hu
    exact (G.mem_neighborFinset _ _).mpr ((K.toSimpleGraph.mem_neighborFinset _ _).mp hu)
  · exact Subtype.val_injective.injOn

theorem edge_budget {I : Type} [Fintype I] (G : SimpleGraph V) (pin : I → V)
    (hi : Function.Injective pin) (hd : ∀ v, G.degree v ≤ 4) (hp : ∀ i, G.degree (pin i) ≤ 2) :
    G.edgeFinset.card + Fintype.card I ≤ 2*Fintype.card V := by
  classical
  let P := Finset.univ.image pin
  have hc : P.card = Fintype.card I := by simp [P,Finset.card_image_of_injective _ hi]
  have hs (v : V) : G.degree v + (if v ∈ P then 2 else 0) ≤ 4 := by
    by_cases hv : v ∈ P
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
      have := hp i
      simp [hv]; omega
    · simpa [hv] using hd v
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun v _ => hs v)
  simp [Finset.sum_add_distrib,G.sum_degrees_eq_twice_card_edges,hc] at hh
  omega

omit [Fintype V] in
theorem edge_of_connected (G : SimpleGraph V) (hg : G.Connected) (a b : V) (hab : a ≠ b) :
    ∃ v w, G.Adj v w := by
  obtain ⟨p⟩ := hg.preconnected a b
  obtain ⟨v,_,w,_,he⟩ := cross_walk p (S := {a}) (by simp) (by simpa using hab.symm)
  exact ⟨v,w,he⟩

theorem rigid_bounds {I : Type} [Fintype I] (G : SimpleGraph V) (pin : I → V)
    (hi : Function.Injective pin) (x : I → F) (i j : I) (hij : i ≠ j)
    (hr : ∀ t, proper G t → orb x (t ∘ pin)) (w : V → F) (hw : proper G w)
    (hx : ∀ i, w (pin i) = x i) :
    let d := 2*Fintype.card V-(G.edgeFinset.card+3)
    3^d ≤ (fiber G pin x).card^2 ∧ (G.Connected → 2^d ≤ (fiber G pin x).card) ∧
      ((∀ v, G.degree v ≤ 4) → (∀ i, G.degree (pin i) ≤ 2) →
        2^(Fintype.card I-3) ≤ (fiber G pin x).card) := by
  classical
  let K := G.connectedComponentMk (pin i)
  have hK (j : I) : pin j ∈ K.supp := all_pins G pin x hr w hw hx i j
  let q := fun j : I => (⟨pin j,hK j⟩ : K)
  have hq : Function.Injective q := fun _ _ hh => hi (congrArg Subtype.val hh)
  obtain ⟨a,b,he⟩ := edge_of_connected K.toSimpleGraph K.connected_toSimpleGraph (q i) (q j) (hq.ne hij)
  have he' : G.Adj a.val b.val := he
  obtain ⟨h1,h2⟩ := edge_bounds G _ _ he' w hw
  have hn := norm_bound G pin x hr _ _ w (hw _ _ he')
  refine ⟨h1.trans (Nat.pow_le_pow_left hn _),fun hG => (h2 hG).trans hn,?_⟩
  intro hd hp
  let wK := fun v : K => w v.val
  have hwK : proper K.toSimpleGraph wK := fun _ _ h => hw _ _ h
  let lift := fun (t : K → F) (v : V) => if hv : v ∈ K.supp then t ⟨v,hv⟩ else w v
  have hpin (t : K → F) (j : I) : lift t (pin j) = t (q j) := by simp only [lift,dite_eq_left (hK j),q]
  have hrK (t : K → F) (ht : proper K.toSimpleGraph t) : orb x (t ∘ q) := by
    obtain ⟨π,hπ⟩ := hr (lift t) (comp_lift G K w hw t ht)
    exact ⟨π,fun j => by simpa only [Function.comp_apply,hpin] using hπ j⟩
  have hconn := (edge_bounds K.toSimpleGraph _ _ he wK hwK).2 K.connected_toSimpleGraph
  have hnK := norm_bound K.toSimpleGraph q x hrK _ _ wK (hwK _ _ he)
  have hsize := edge_budget K.toSimpleGraph q hq
    (fun v => (degree_comp G K v).trans (hd _))
    (fun j => (degree_comp G K (q j)).trans (hp j))
  refine (Nat.pow_le_pow_right (by decide) (show Fintype.card I - 3 ≤
    2*Fintype.card K - (K.toSimpleGraph.edgeFinset.card+3) by omega)).trans
    (hconn.trans (hnK.trans ?_))
  apply Finset.card_le_card_of_injOn lift
  · intro t ht
    obtain ⟨hp,hq'⟩ := mem_fiber.mp ht
    exact mem_fiber.mpr ⟨comp_lift G K w hw t hp,fun j => (hpin t j).trans (hq' j)⟩
  · intro t _ u _ eq
    funext v
    simpa only [lift,dite_eq_left (show v.val ∈ K.supp from v.property)] using congrFun eq v.val

end

abbrev linked (i j : Fin 4) := i ≠ j ∧ (2 ≤ i.val ∨ 2 ≤ j.val)

def expand {U : Type} (G : SimpleGraph U) (r : U) : SimpleGraph (U ⊕ Fin 4) where
  Adj a b := match a,b with
    | .inl v,.inl w => G.Adj v w
    | .inl v,.inr j => v=r ∧ 2 ≤ j.val
    | .inr j,.inl v => v=r ∧ 2 ≤ j.val
    | .inr i,.inr j => linked i j
  symm := ⟨by
    rintro (v | i) (w | j) hh
    · exact hh.symm
    · exact hh
    · exact hh
    · exact ⟨hh.1.symm,hh.2.symm⟩⟩
  loopless := ⟨by
    rintro (v | i)
    · exact G.loopless.irrefl v
    · exact fun h => h.1 rfl⟩

def paint (c : Fin 3) (s : Bool) (i : Fin 4) : Fin 3 :=
  if i.val < 2 then c else if decide (i=2) = s then c+1 else c+2

def pattern (c : Fin 3) (t : Fin 4 → Fin 3) :=
  (∀ j, 2 ≤ j.val → c ≠ t j) ∧ ∀ i j, linked i j → t i ≠ t j

theorem pattern_iff : ∀ (c : Fin 3) (t : Fin 4 → Fin 3),
    pattern c t ↔ ∃ s : Bool, t = paint c s := by
  intro c t
  have he (v u : Fin 4 → Fin 3) : v = u ↔ ∀ i, v i = u i := funext_iff
  simp_rw [he]
  dsimp [pattern,linked]
  revert t c
  decide +kernel

theorem paint_inj : ∀ c : Fin 3, Function.Injective (paint c) := by
  intro c i j hh
  have h := congrFun hh 2
  fin_cases c <;> cases i <;> cases j <;> simp_all [paint]

theorem gadget_deg : ∀ i : Fin 4, (if 2 ≤ i.val then 1 else 0) +
      (Finset.univ.filter (fun j => linked i j)).card = if i.val < 2 then 2 else 4 := by
  decide

open scoped Classical

theorem proper_expand {U : Type} (G : SimpleGraph U) (r : U) (t : U ⊕ Fin 4 → F) :
    proper (expand G r) t ↔ proper G (t ∘ Sum.inl) ∧ pattern (t (.inl r)) (t ∘ Sum.inr) := by
  constructor
  · intro ht
    exact ⟨fun a b h => ht (.inl a) (.inl b) h,fun j hj => ht (.inl r) (.inr j) ⟨rfl,hj⟩,
      fun i j h => ht (.inr i) (.inr j) h⟩
  · rintro ⟨ht,hp,hq⟩ (v | i) (w | j) hh
    · exact ht v w hh
    · obtain ⟨rfl,hh⟩ := hh
      exact hp _ hh
    · obtain ⟨rfl,hh⟩ := hh
      exact (hp _ hh).symm
    · exact hq _ _ hh

theorem expand_deg_left {U : Type} [Fintype U] (G : SimpleGraph U) (r v : U) :
    (expand G r).degree (.inl v) = G.degree v + if v=r then 2 else 0 := by
  classical
  have hh : (expand G r).neighborFinset (.inl v) =
      (G.neighborFinset v).disjSum (if v=r then ({2,3} : Finset (Fin 4)) else ∅) := by
    ext a
    rw [SimpleGraph.mem_neighborFinset]
    cases a with
    | inl a => simp [SimpleGraph.mem_neighborFinset,expand]
    | inr j =>
      by_cases hv : v=r <;> fin_cases j <;>
        simp [SimpleGraph.mem_neighborFinset,expand,hv]
  change ((expand G r).neighborFinset (.inl v)).card = _
  rw [hh,Finset.card_disjSum]
  split <;> simp

theorem expand_deg_right {U : Type} [Fintype U] (G : SimpleGraph U) (r : U) (j : Fin 4) :
    (expand G r).degree (.inr j) = if j.val < 2 then 2 else 4 := by
  classical
  have hh : (expand G r).neighborFinset (.inr j) =
      (if 2 ≤ j.val then ({r} : Finset U) else ∅).disjSum (Finset.univ.filter (fun i => linked j i)) := by
    ext a
    rw [SimpleGraph.mem_neighborFinset]
    cases a with
    | inl a => by_cases hj : 2 ≤ j.val <;> simp [expand,hj]
    | inr i => simp [expand]
  change ((expand G r).neighborFinset (.inr j)).card = _
  rw [hh,Finset.card_disjSum]
  split <;> rename_i hj <;> simpa [hj] using gadget_deg j

noncomputable def partials {U I : Type} [Fintype U] (G : SimpleGraph U) (S : Finset I)
    (p : I → U) (y : I → F) :=
  Finset.univ.filter (fun t => proper G t ∧ ∀ i ∈ S, t (p i) = y i)

theorem mem_partials {U I : Type} [Fintype U] {G : SimpleGraph U} {S : Finset I}
    {p : I → U} {y : I → F} {t : U → F} :
    t ∈ partials G S p y ↔ proper G t ∧ ∀ i ∈ S, t (p i) = y i := by simp [partials]

def movePin {U I : Type} [DecidableEq I] (p : I → U) (i j v : I) : U ⊕ Fin 4 :=
  if v=i then .inr 1 else if v=j then .inr 0 else .inl (p v)

theorem expand_count {U I : Type} [Fintype U] [DecidableEq I] (G : SimpleGraph U)
    (S : Finset I) (p : I → U) (i j : I) (hi : i ∉ S) (hj : j ∈ S) (y : I → F) :
    (partials (expand G (p j)) (insert i S) (movePin p i j) y).card =
      if y i = y j then 2*(partials G S p y).card else 0 := by
  classical
  have hij := ne_of_mem_of_not_mem hj hi
  let old := partials G S p y
  let newS := partials (expand G (p j)) (insert i S) (movePin p i j) y
  let create := fun (q : (U → F) × Bool) =>
    Sum.elim q.1 (fun l => (show F from paint (q.1 (p j)) q.2 l))
  have hshape {t : U ⊕ Fin 4 → F} (ht : t ∈ newS) :
      ∃ s : Bool, t = create (t ∘ Sum.inl,s) := by
    obtain ⟨s,hs⟩ := (pattern_iff _ _).mp ((proper_expand ..).mp (mem_partials.mp ht).1).2
    exact ⟨s,funext (fun v => by cases v with
      | inl v => rfl
      | inr l => exact congrFun hs l)⟩
  have hroot {t : U ⊕ Fin 4 → F} (ht : t ∈ newS) :
      t (.inl (p j)) = y j ∧ y i = y j := by
    obtain ⟨s,hs⟩ := hshape ht
    have hj' := (mem_partials.mp ht).2 j (Finset.mem_insert_of_mem hj)
    have hi' := (mem_partials.mp ht).2 i (Finset.mem_insert_self ..)
    rw [hs] at hj' hi'
    simp [create,movePin,hij,paint] at hj' hi'
    exact ⟨hj',hi'.symm.trans hj'⟩
  split
  next he =>
    change newS.card = 2*old.card
    have hh : (old ×ˢ (Finset.univ : Finset Bool)).card = newS.card := by
      apply Finset.card_bij (fun q _ => create q)
      · rintro ⟨t,s⟩ ht
        obtain ⟨ht,hp⟩ := mem_partials.mp (Finset.mem_product.mp ht).1
        apply mem_partials.mpr
        refine ⟨(proper_expand ..).mpr ⟨ht,(pattern_iff ..).mpr ⟨s,rfl⟩⟩,?_⟩
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · rw [show movePin p v j v = .inr 1 by simp [movePin],he]
          exact hp j hj
        · have hvi := ne_of_mem_of_not_mem hv hi
          by_cases hvj : v=j
          · subst v
            rw [show movePin p i j j = .inr 0 by simp [movePin,hij]]
            exact hp j hj
          · rw [show movePin p i j v = .inl (p v) by simp [movePin,hvi,hvj]]
            exact hp v hv
      · rintro ⟨t,s⟩ _ ⟨v,q⟩ _ eq
        have hh : t=v := funext (fun i => congrFun eq (.inl i))
        subst v
        have heq : paint (t (p j)) s = paint (t (p j)) q := funext (fun i => congrFun eq (.inr i))
        rw [paint_inj _ heq]
      · intro t ht
        obtain ⟨s,hs⟩ := hshape ht
        refine ⟨(t ∘ Sum.inl,s),Finset.mem_product.mpr ⟨?_,Finset.mem_univ _⟩,hs.symm⟩
        apply mem_partials.mpr
        refine ⟨((proper_expand ..).mp (mem_partials.mp ht).1).1,?_⟩
        intro v hv
        by_cases hvj : v=j
        · subst v; exact (hroot ht).1
        · simpa [movePin,ne_of_mem_of_not_mem hv hi,hvj] using
            (mem_partials.mp ht).2 v (Finset.mem_insert_of_mem hv)
    simpa [Nat.mul_comm] using hh.symm
  next he =>
    apply Finset.card_eq_zero.mpr
    exact Finset.eq_empty_iff_forall_notMem.mpr (fun t ht => he (hroot ht).2)

theorem same_degree {U : Type} (G : SimpleGraph U) {v w : U}
    [f : Fintype (G.neighborSet v)] [g : Fintype (G.neighborSet w)] (h : v=w) :
    G.degree v = G.degree w := by subst w; congr!

def agrees {I : Type} (S : Finset I) (x y : I → F) :=
  ∃ π : Equiv.Perm F, ∀ i ∈ S, y i = π (x i)

def built {I : Type} (S : Finset I) (x : I → F) : Prop :=
  ∃ (U : Type) (ft : Fintype U), letI := ft
    ∃ (G : SimpleGraph U) (p : I → U),
      Fintype.card U = 4*(S.card-3)+3 ∧ Set.InjOn p ↑S ∧
      (∀ v, G.degree v ≤ 4) ∧ (∀ i ∈ S, G.degree (p i) = 2) ∧
      ∀ y, (partials G S p y).card = if agrees S x y then 2^(S.card-3) else 0

theorem grow {I : Type} [DecidableEq I] (x : I → F) (S : Finset I) (hs : 3 ≤ S.card)
    (i j : I) (hi : i ∉ S) (hj : j ∈ S) (heq : x i = x j) (h : built S x) :
    built (insert i S) x := by
  classical
  obtain ⟨U,ft,G,p,hN,hinj,hd,hp,hcount⟩ := h
  let _ := ft
  have hc := Finset.card_insert_of_notMem hi
  have hij := ne_of_mem_of_not_mem hj hi
  refine ⟨U ⊕ Fin 4,inferInstance,expand G (p j),movePin p i j,?_,?_,?_,?_,?_⟩
  · simp [hN,hc]; omega
  · intro v hv w hw eq
    change v ∈ insert i S at hv
    change w ∈ insert i S at hw
    by_cases hvi : v=i <;> by_cases hwi : w=i <;> by_cases hvj : v=j <;>
        by_cases hwj : w=j <;> simp_all only [movePin,ite_false,ite_eq_left,
        Sum.inr.injEq,Sum.inl.injEq,reduceCtorEq,Finset.mem_insert,or_false,false_or,
        Fin.isValue] <;> first | contradiction | exact hinj hv hw eq
  · rintro (v | v)
    · rw [expand_deg_left]; split
      · rename_i he; rw [he,hp j hj]
      · simpa using hd v
    · rw [expand_deg_right]; split <;> decide
  · intro v hv
    rcases Finset.mem_insert.mp hv with eq | hv
    · subst v
      exact (same_degree _ (show movePin p i j i = .inr 1 by simp [movePin])).trans (expand_deg_right G (p j) 1)
    · have hvi := ne_of_mem_of_not_mem hv hi
      by_cases hvj : v=j
      · subst v
        exact (same_degree _ (show movePin p i j j = .inr 0 by simp [movePin,hij])).trans (expand_deg_right G (p j) 0)
      · have hn : p v ≠ p j := fun eq => hvj (hinj hv hj eq)
        apply (same_degree _ (show movePin p i j v = .inl (p v) by simp [movePin,hvi,hvj])).trans
        exact (expand_deg_left G (p j) (p v)).trans (by simp [hn,hp v hv])
  · intro y
    have hh : agrees (insert i S) x y ↔ y i = y j ∧ agrees S x y := by
      constructor
      · rintro ⟨π,hπ⟩
        exact ⟨by rw [hπ i (by simp),hπ j (by simp [hj]),heq],
          π,fun v hv => hπ v (Finset.mem_insert_of_mem hv)⟩
      · rintro ⟨hy,π,hπ⟩
        refine ⟨π,fun v hv => ?_⟩
        rcases Finset.mem_insert.mp hv with rfl | hv
        · rw [hy,heq,hπ _ hj]
        · exact hπ v hv
    rw [expand_count _ _ _ _ _ hi hj,hcount]
    by_cases hy : y i = y j <;> by_cases ha : agrees S x y <;>
      simp [hh,hy,ha,hc,show S.card+1-3=(S.card-3)+1 by omega,pow_succ,Nat.mul_comm]

theorem build_all {I : Type} [Fintype I] [DecidableEq I] (x : I → F) (hx : Function.Surjective x) :
    built Finset.univ x := by
  classical
  choose f hf using hx
  have hf' : Function.Injective f := fun a b eq => by simpa only [hf] using congrArg x eq
  let R := Finset.univ.image f
  have hR : R.card = 3 := by simp [R,Finset.card_image_of_injective _ hf']
  have hmem (c : F) : f c ∈ R := Finset.mem_image.mpr ⟨c,Finset.mem_univ _,rfl⟩
  have hbase : built R x := by
    have hd (c : F) : (⊤ : SimpleGraph F).degree c = 2 := by
      have hh : (⊤ : SimpleGraph F).neighborFinset c = Finset.univ.erase c := by
        ext v
        rw [SimpleGraph.mem_neighborFinset]
        simp [ne_comm]
      change ((⊤ : SimpleGraph F).neighborFinset c).card = _
      rw [hh,Finset.card_erase_of_mem (Finset.mem_univ _)]
      decide
    refine ⟨F,inferInstance,⊤,x,by simp [hR],?_,?_,?_,?_⟩
    · intro a ha b hb eq
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hb
      simp only [hf] at eq
      rw [eq]
    · intro v
      convert (hd v).le.trans (show 2 ≤ 4 by decide) using 2
    · intro i _
      convert hd (x i) using 2
    · intro y
      by_cases hy : agrees R x y
      · obtain ⟨π,hπ⟩ := hy
        have hh : partials ⊤ R x y = {(π : F → F)} := by
          ext t
          rw [mem_partials,Finset.mem_singleton]
          constructor
          · rintro ⟨_,hp⟩
            funext c
            simpa only [hf] using (hp _ (hmem c)).trans (hπ _ (hmem c))
          · rintro rfl
            exact ⟨fun _ _ he => π.injective.ne he,fun v hv => (hπ v hv).symm⟩
        simp [hh,show agrees R x y from ⟨π,hπ⟩,hR]
      · rw [ite_eq_right hy]
        apply Finset.card_eq_zero.mpr
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro t ht
        obtain ⟨ht,hp⟩ := mem_partials.mp ht
        have hin : Function.Injective t := fun a b he => by
          by_contra hn
          exact ht a b hn he
        exact hy ⟨Equiv.ofBijective t (Finite.injective_iff_bijective.mp hin),fun v hv => (hp v hv).symm⟩
  have hall (s : Finset I) : built (R ∪ s) x := by
    induction s using Finset.induction_on with
    | empty => simpa using hbase
    | @insert v s hv ih =>
      rw [Finset.union_insert]
      by_cases h : v ∈ R ∪ s
      · simpa [Finset.insert_eq_of_mem h] using ih
      · apply grow x _ (by have := Finset.card_le_card (Finset.subset_union_left (s₂ := s) (s₁ := R)); omega)
          v (f (x v)) h (Finset.mem_union_left _ (hmem _)) (hf _).symm ih
  simpa using hall Finset.univ

theorem reindex {U : Type} [Fintype U] {n : ℕ} (p : Fin n → U) (hp : Function.Injective p) :
    ∃ (h : ℕ) (e : (Fin n ⊕ Fin h) ≃ U), n+h = Fintype.card U ∧ ∀ i, e (.inl i) = p i := by
  classical
  let K := {v : U // v ∉ Set.range p}
  let e := (Equiv.sumCongr (Equiv.ofInjective p hp) (Fintype.equivFin K).symm).trans
    (Equiv.sumCompl (fun v => v ∈ Set.range p))
  exact ⟨Fintype.card K,e,by simpa using Fintype.card_congr e,fun _ => rfl⟩

theorem realize {n : ℕ} (hn : 3 ≤ n) (x : Fin n → F) (hx : Function.Surjective x) :
    ∃ h : ℕ, ∃ T : SimpleGraph (Fin n ⊕ Fin h), h = 3*(n-3) ∧
      (∀ v, T.degree v ≤ 4) ∧ (∀ i : Fin n, T.degree (Sum.inl i) = 2) ∧
      ∀ y, (fiber T Sum.inl y).card = if orb x y then 2^(n-3) else 0 := by
  classical
  obtain ⟨U,ft,G,p,hN,hp,hd,hdp,hf⟩ := build_all x hx
  let _ := ft
  obtain ⟨h,e,hc,he⟩ := reindex p (fun a b eq => hp (Finset.mem_univ a) (Finset.mem_univ b) eq)
  let T := SimpleGraph.comap e G
  have hdeg (v) : T.degree v = G.degree (e v) := ((SimpleGraph.Iso.comap e G).degree_eq v).symm
  simp only [Finset.card_univ,Fintype.card_fin] at hN hf
  refine ⟨h,T,by omega,fun v => (hdeg v).le.trans (hd _),
    fun i => (hdeg (.inl i)).trans ((same_degree G (he i)).trans (hdp i (Finset.mem_univ _))),?_⟩
  intro y
  have hset : (fiber T Sum.inl y).card = (partials G Finset.univ p y).card := by
    apply Finset.card_bij (fun t _ => t ∘ e.symm)
    · intro t ht
      obtain ⟨ht,hp⟩ := mem_fiber.mp ht
      refine mem_partials.mpr ⟨fun a b hab => ht _ _ ?_,fun i _ => ?_⟩
      · change G.Adj (e (e.symm a)) (e (e.symm b))
        simpa using hab
      · simpa [Function.comp_def,← he i] using hp i
    · intro t _ u _ hh
      funext v
      simpa using congrFun hh (e v)
    · intro t ht
      obtain ⟨ht,hp⟩ := mem_partials.mp ht
      exact ⟨t ∘ e,mem_fiber.mpr ⟨fun a b hab => ht _ _ hab,fun i => by
        simpa [Function.comp_def,he] using hp i (Finset.mem_univ i)⟩,by ext; simp⟩
  rw [hset,hf]
  by_cases hy : orb x y
  · have ha : agrees Finset.univ x y := ⟨hy.choose,fun i _ => hy.choose_spec i⟩
    rw [ite_eq_left ha,ite_eq_left hy]
  · have ha : ¬agrees Finset.univ x y := fun hh => hy ⟨hh.choose,fun i => hh.choose_spec i (Finset.mem_univ _)⟩
    rw [ite_eq_right ha,ite_eq_right hy]

theorem weaken_three (d s : ℕ) (h : 3^d ≤ s^2) : 4^d ≤ s^3 := by
  suffices hh : (4^d)^2 ≤ (s^3)^2 by
    by_contra! hn
    exact (not_le_of_gt (Nat.mul_self_lt_mul_self hn)) (by simpa only [pow_two] using hh)
  calc
    (4^d)^2 = (4^2)^d := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
    _ ≤ (3^3)^d := Nat.pow_le_pow_left (by decide) _
    _ = (3^d)^3 := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
    _ ≤ (s^2)^3 := Nat.pow_le_pow_left h _
    _ = (s^3)^2 := by ring

theorem weaken_two (d s : ℕ) (h : 2^d ≤ s) : 4^d ≤ s^3 := by
  have hpos : 0 < s := (show 0 < 2^d by positivity).trans_le h
  calc
    _ = (2^d)^2 := by rw [← pow_mul,Nat.mul_comm,pow_mul]; rfl
    _ ≤ s^2 := Nat.pow_le_pow_left h _
    _ ≤ _ := Nat.pow_le_pow_right hpos (by decide)

theorem prior :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : ℕ, 3 ≤ n →
  let I := Fin n
  let C := Fin 3
  ∀ x : I → C, Function.Surjective x →
    let orbit := fun y : I → C => ∃ π : Equiv.Perm C, ∀ i, y i = π (x i)
    let count := fun (h : ℕ) (T : SimpleGraph (I ⊕ Fin h)) (y : I → C) =>
      ((Finset.univ : Finset ((I ⊕ Fin h) → C)).filter (fun t =>
        (∀ v w, T.Adj v w → t v ≠ t w) ∧ ∀ i, t (Sum.inl i) = y i)).card
    ∀ (h : ℕ) (T : SimpleGraph (I ⊕ Fin h)), (∀ y, 0 < count h T y ↔ orbit y) →
      let d := 2*(n+h)-(T.edgeFinset.card+3)
      3^d ≤ (count h T x)^2 ∧ (T.Connected → 2^d ≤ count h T x) ∧
      ((∀ v, T.degree v ≤ 4) → (∀ i : I, T.degree (Sum.inl i) ≤ 2) →
        2^(n-3) ≤ count h T x) := by
  classical
  intro n hn
  dsimp only
  intro x _ h T hr
  have hn0 : 0 < n := by omega
  have hn1 : 1 < n := by omega
  let _ : ∀ P : Prop, Decidable P := Classical.propDecidable
  let pin := fun i : Fin n => (Sum.inl i : Fin n ⊕ Fin h)
  let count := fun y : Fin n → Fin 3 =>
    ((Finset.univ : Finset ((Fin n ⊕ Fin h) → Fin 3)).filter (fun t =>
      (∀ v w, T.Adj v w → t v ≠ t w) ∧ ∀ i, t (Sum.inl i) = y i)).card
  have heq (y : Fin n → Fin 3) :
      (PEqualNP.Outside.L_meta_61199_aux.fiber T pin y).card = count y := by
    apply congrArg Finset.card
    apply Finset.ext
    intro (t : (Fin n ⊕ Fin h) → Fin 3)
    refine PEqualNP.Outside.L_meta_61199_aux.mem_fiber.trans ?_
    constructor
    · intro ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ t,ht⟩
    · intro ht
      exact (Finset.mem_filter.mp ht).2
  have hsame (y : Fin n → Fin 3) : 0 < count y ↔ PEqualNP.Outside.L_meta_61199_aux.orb x y := by
    convert hr y using 2; congr!
  have hpos := (hsame x).mpr ⟨Equiv.refl _,fun _ => rfl⟩
  rw [← heq] at hpos
  obtain ⟨w,hw⟩ := Finset.card_pos.mp hpos
  obtain ⟨hw,hx⟩ := PEqualNP.Outside.L_meta_61199_aux.mem_fiber.mp hw
  have hh := PEqualNP.Outside.L_meta_61199_aux.rigid_bounds T pin Sum.inl_injective x
    ⟨0,hn0⟩ ⟨1,hn1⟩ (by intro eq; have := congrArg Fin.val eq; contradiction)
    (fun t ht => (hsame _).mp (by
      exact (Finset.card_pos.mpr ⟨t,PEqualNP.Outside.L_meta_61199_aux.mem_fiber.mpr ⟨ht,fun _ => rfl⟩⟩).trans_le (heq (t ∘ pin)).le))
    w hw hx
  dsimp only at hh
  rw [heq] at hh
  simp only [Fintype.card_sum,Fintype.card_fin] at hh
  convert hh using 1; congr!

end PEqualNP.Outside.L_meta_61199_aux

theorem PEqualNP.Outside.L_meta_61199 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : ℕ, 3 ≤ n →
  let I := Fin n
  let C := Fin 3
  ∀ x : I → C, Function.Surjective x →
    let orbit := fun y : I → C => ∃ π : Equiv.Perm C, ∀ i, y i = π (x i)
    let count := fun (h : ℕ) (T : SimpleGraph (I ⊕ Fin h)) (y : I → C) =>
      ((Finset.univ : Finset ((I ⊕ Fin h) → C)).filter (fun t =>
        (∀ v w, T.Adj v w → t v ≠ t w) ∧ ∀ i, t (Sum.inl i) = y i)).card
    (∀ (h : ℕ) (T : SimpleGraph (I ⊕ Fin h)), (∀ y, 0 < count h T y ↔ orbit y) →
      4^(2*(n+h)-(T.edgeFinset.card+3)) ≤ (count h T x)^3 ∧
      ((∀ v, T.degree v ≤ 4) → (∀ i : I, T.degree (Sum.inl i) ≤ 2) →
        4^(n-3) ≤ (count h T x)^3)) ∧
    ∃ h : ℕ, ∃ T : SimpleGraph (I ⊕ Fin h), h = 3*(n-3) ∧
      (∀ v, T.degree v ≤ 4) ∧ (∀ i : I, T.degree (Sum.inl i) = 2) ∧
      ∀ y, count h T y = if orbit y then 2^(n-3) else 0 := by
  classical
  intro n hn
  dsimp only
  intro x hx
  constructor
  · intro h T hr
    obtain ⟨ha,_,hc⟩ := PEqualNP.Outside.L_meta_61199_aux.prior n hn x hx h T hr
    exact ⟨PEqualNP.Outside.L_meta_61199_aux.weaken_three _ _ ha,
      fun hd hp => PEqualNP.Outside.L_meta_61199_aux.weaken_two _ _ (hc hd hp)⟩
  · obtain ⟨h,T,he,hd,hp,hf⟩ := PEqualNP.Outside.L_meta_61199_aux.realize hn x hx
    refine ⟨h,T,he,?_,?_,?_⟩
    · intro v
      exact (PEqualNP.Outside.L_meta_61199_aux.same_degree T (Eq.refl v)).le.trans (hd v)
    · intro i
      exact (PEqualNP.Outside.L_meta_61199_aux.same_degree T (Eq.refl (Sum.inl i))).trans (hp i)
    intro y
    have hfmem (t : (Fin n ⊕ Fin h) → Fin 3) :=
      (PEqualNP.Outside.L_meta_61199_aux.mem_fiber (G := T) (pin := Sum.inl) (x := y) (w := t)).symm
    let _ : ∀ P : Prop, Decidable P := Classical.propDecidable
    refine Eq.trans ?_ ((hf y).trans ?_)
    · apply congrArg Finset.card
      apply Finset.ext
      intro (t : (Fin n ⊕ Fin h) → Fin 3)
      refine Iff.trans ?_ (hfmem t)
      exact ⟨fun ht => (Finset.mem_filter.mp ht).2,fun ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩⟩
    · congr!
