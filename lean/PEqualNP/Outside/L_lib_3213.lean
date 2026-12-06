import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3213_aux

open PEqualNP.ProofComplexity PEqualNP.Search

abbrev Hole (w : Nat) := Fin w → Bool
abbrev P (w : Nat) := Fin (2^w+1)
abbrev X (w : Nat) := P w × Fin w → Bool
def side (w : Nat) (v : P w × Fin w) := decide (2*v.2.val < w)
def sb (w : Nat) (j : Fin w) := decide (2*j.val < w)
abbrev Bits (w : Nat) (s : Bool) := {j : Fin w // sb w j = s}
abbrev Half (w : Nat) (s : Bool) := Bits w s → Bool
def half {w} (s : Bool) (h : Hole w) : Half w s := fun b => h b.val
def mask {w} (s : Bool) (v : Half w s) : Hole w :=
  fun b => if hb : sb w b = s then v ⟨b,hb⟩ else false
def join {w} (a : Half w true) (b : Half w false) : Hole w :=
  fun j => if h : sb w j = true then a ⟨j,h⟩ else b ⟨j,Bool.eq_false_iff.mpr h⟩
def readH {w} (z : X w) (i : P w) : Hole w := fun j => z (i,j)

theorem halfJoin {w} (a : Half w true) (b : Half w false) :
    half true (join a b) = a ∧ half false (join a b) = b := by
  constructor <;> funext j
  · simp [half,join,j.property]
  · simp [half,join,j.property]

theorem injectHalves {w} {a b : Hole w} (ht : half true a = half true b) (hf : half false a = half false b) : a = b := by
  funext j
  cases h : sb w j
  · exact congrFun hf ⟨j,h⟩
  · exact congrFun ht ⟨j,h⟩

def clash {w} (i j : P w) (h : Hole w) : PEqualNP.ProofComplexity.Clause (P w × Fin w) :=
  Finset.univ.image (fun b : Fin w => ((i,b),!h b)) ∪ Finset.univ.image (fun b : Fin w => ((j,b),!h b))

theorem clash_iff {w} (i j : P w) (h : Hole w) (x : X w) :
    ¬ PEqualNP.ProofComplexity.ClauseSat x (clash i j h) ↔ readH x i = h ∧ readH x j = h := by
  unfold PEqualNP.ProofComplexity.ClauseSat clash
  simp only [Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and,not_exists,not_and]
  constructor
  · intro H
    constructor <;> funext b
    · have he := H ((i,b),!h b) (Or.inl ⟨b,rfl⟩)
      change x (i,b) = h b
      simpa using he
    · have he := H ((j,b),!h b) (Or.inr ⟨b,rfl⟩)
      change x (j,b) = h b
      simpa using he
  · rintro ⟨h₁,h₂⟩ _ (⟨b,rfl⟩|⟨b,rfl⟩)
    · change readH x i b ≠ !h b
      rw [h₁]
      simp
    · change readH x j b ≠ !h b
      rw [h₂]
      simp

theorem pullDag {U V : Type} (t : U → Bool) (s : V → Bool) (G : (U → Bool) → (V → Bool))
    (F : Set (PEqualNP.ProofComplexity.Clause V)) (F' : Set (PEqualNP.ProofComplexity.Clause U))
    (mixes : ∀ x y, G (mix t x y) = mix s (G x) (G y))
    (sink : ∀ C ∈ F, ∃ D ∈ F', ∀ x, ¬ PEqualNP.ProofComplexity.ClauseSat (G x) C → ¬ PEqualNP.ProofComplexity.ClauseSat x D)
    {nodes} (hn : IsRectDag s F nodes) :
    IsRectDag t F' (nodes.map (fun R => G ⁻¹' R)) := by
  have rect {R} (hr : IsRect s R) : IsRect t (G ⁻¹' R) := by
    intro x hx y hy
    change G (mix t x y) ∈ R
    rw [mixes]
    exact hr _ hx _ hy
  induction hn with
  | nil => exact .nil
  | sink hn hr hc ih =>
    obtain ⟨C,hC,hb⟩ := hc
    obtain ⟨D,hD,hd⟩ := sink C hC
    exact .sink ih (rect hr) ⟨D,hD,fun x hx => hd _ (hb _ hx)⟩
  | split hn hr ha hb hs ih =>
    exact .split ih (rect hr) (List.mem_map_of_mem ha) (List.mem_map_of_mem hb) (fun _ hx => hs hx)

abbrev Extra {l w : Nat} (enc : Hole l ↪ Hole w) := {h : Hole w // h ∉ Set.range enc}

def liftX {l w : Nat} (enc : Hole l ↪ Hole w) (idx : P w ≃ P l ⊕ Extra enc) (x : X l) : X w :=
  fun (i,j) => match idx i with
    | .inl a => enc (readH x a) j
    | .inr h => h.val j

theorem liftRead {l w} (enc : Hole l ↪ Hole w) (idx : P w ≃ P l ⊕ Extra enc) (x : X l) (i : P w) :
    readH (liftX enc idx x) i = (idx i).elim (fun a => enc (readH x a)) Subtype.val := by
  funext j
  cases h : idx i <;> simp [liftX,readH,h]

theorem liftSink {l w} (enc : Hole l ↪ Hole w) (idx : P w ≃ P l ⊕ Extra enc)
    (C : PEqualNP.ProofComplexity.Clause (P w × Fin w)) (hC : C ∈ BPHP (2^w+1) w) :
    ∃ D ∈ BPHP (2^l+1) l, ∀ x, ¬ PEqualNP.ProofComplexity.ClauseSat (liftX enc idx x) C →
      ¬ PEqualNP.ProofComplexity.ClauseSat x D := by
  obtain ⟨i,j,h,hij,rfl⟩ := hC
  change ∃ D ∈ _, ∀ x, ¬ PEqualNP.ProofComplexity.ClauseSat (liftX enc idx x) (clash i j h) → _
  by_cases ex : ∃ x, readH (liftX enc idx x) i = h ∧ readH (liftX enc idx x) j = h
  · obtain ⟨x,hi,hj⟩ := ex
    rw [liftRead] at hi hj
    cases ei : idx i with
    | inl a =>
      cases ej : idx j with
      | inl b =>
        have hab : a ≠ b := fun he => hij (idx.injective (ei.trans (he ▸ ej.symm)))
        refine ⟨clash a b (readH x a),⟨a,b,_,hab,rfl⟩,?_⟩
        intro y hy
        obtain ⟨hy₁,hy₂⟩ := (clash_iff _ _ _ _).mp hy
        rw [liftRead, ei] at hy₁
        rw [liftRead, ej] at hy₂
        rw [ei] at hi
        exact (clash_iff _ _ _ _).mpr ⟨enc.injective (hy₁.trans hi.symm),enc.injective (hy₂.trans hi.symm)⟩
      | inr b =>
        rw [ei] at hi
        rw [ej] at hj
        exact (b.property ⟨_,hi.trans hj.symm⟩).elim
    | inr a =>
      rw [ei] at hi
      cases ej : idx j with
      | inl b =>
        rw [ej] at hj
        exact (a.property ⟨_,hj.trans hi.symm⟩).elim
      | inr b =>
        rw [ej] at hj
        exact (hij (idx.injective (ei.trans ((congrArg Sum.inr (Subtype.ext (hi.trans hj.symm))).trans ej.symm)))).elim
  · let a : P l := ⟨0,Nat.zero_lt_succ _⟩
    let b : P l := ⟨1,by have := Nat.two_pow_pos l; omega⟩
    refine ⟨clash a b (fun _ => false),⟨a,b,_,by simp [a,b],rfl⟩,?_⟩
    exact fun x hx => (ex ⟨x,(clash_iff _ _ _ _).mp hx⟩).elim

theorem transcript {I D H : Type} [DecidableEq I] {q : Nat} (m : D → H) (ask : Fin q → (Fin q → H) → I)
    (dep : ∀ j u v, (∀ a, a < j → u a = v a) → ask j u = ask j v)
    (inv : Finset I → (I → D) → Prop) (init : ∃ f, inv ∅ f) [Nonempty H]
    (step : ∀ S f i, S.card < q → inv S f →
      ∃ g, inv (insert i S) g ∧ ∀ a ∈ S, g a = f a) :
    ∃ S : Finset I, ∃ f : I → D, ∃ u : Fin q → H, S.card ≤ q ∧ inv S f ∧
      ∀ j, ask j u ∈ S ∧ u j = m (f (ask j u)) := by
  classical
  have aux (n : Nat) (hn : n ≤ q) : ∃ S : Finset I, ∃ f : I → D, ∃ u : Fin q → H, S.card ≤ n ∧ inv S f ∧
      ∀ j : Fin q, j.val < n → ask j u ∈ S ∧ u j = m (f (ask j u)) := by
    induction n with
    | zero =>
      obtain ⟨f,hf⟩ := init
      exact ⟨∅,f,fun _ => Classical.choice inferInstance,by simp,hf,by simp⟩
    | succ n ih =>
      obtain ⟨S,f,u,hs,hi,hu⟩ := ih (by omega)
      let j : Fin q := ⟨n,by omega⟩
      let i := ask j u
      obtain ⟨g,hg,ag⟩ := step S f i (by omega) hi
      let v := Function.update u j (m (g i))
      have hev (b : Fin q) (hb : b ≤ j) : ask b v = ask b u := by
        apply dep
        intro a ha
        exact Function.update_of_ne (ne_of_lt (lt_of_lt_of_le ha hb)) _ _
      refine ⟨insert i S,g,v,(Finset.card_insert_le _ _).trans (by omega),hg,?_⟩
      intro b hb
      by_cases h : b = j
      · subst b
        rw [hev j le_rfl]
        exact ⟨Finset.mem_insert_self _ _, Function.update_self _ _ _⟩
      · have bl : b < j := by apply Fin.lt_def.mpr; change b.val < n; have := Fin.val_ne_of_ne h; dsimp [j] at this; omega
        obtain ⟨ha,hb⟩ := hu b bl
        rw [hev b bl.le,show v b = u b from Function.update_of_ne h _ _, ag _ ha]
        exact ⟨Finset.mem_insert_of_mem ha,hb⟩
  obtain ⟨S,f,u,hs,hi,hu⟩ := aux q le_rfl
  exact ⟨S,f,u,hs,hi,fun j => hu j j.isLt⟩

theorem fresh {I D : Type} [Fintype D] (q : Nat) (hq : q ≤ Fintype.card D) (S : Finset I) (f : I → D)
    (i : I) (hs : S.card < q) (hi : Set.InjOn f S) :
    ∃ g : I → D, Set.InjOn g (insert i (S : Set I)) ∧ ∀ j ∈ S, g j = f j := by
  classical
  by_cases hh : i ∈ S
  · exact ⟨f,by simpa [hh] using hi,fun _ _ => rfl⟩
  have ne : S.image f ≠ Finset.univ := by
    intro he
    have h := Finset.card_image_le (s := S) (f := f)
    rw [he,Finset.card_univ] at h
    omega
  obtain ⟨z,hz⟩ : ∃ z, z ∉ S.image f := by
    by_contra! hn
    exact ne (Finset.eq_univ_of_forall hn)
  have ag (j : I) (hj : j ∈ S) : Function.update f i z j = f j :=
    Function.update_of_ne (show j ≠ i from fun e => hh (e ▸ hj)) _ _
  refine ⟨Function.update f i z,(Set.injOn_insert hh).mpr ⟨?_,?_⟩,ag⟩
  · intro a ha b hb he
    exact hi ha hb (by simpa only [ag _ ha,ag _ hb] using he)
  · rintro ⟨j,hj,he⟩
    rw [ag _ hj,Function.update_self] at he
    exact hz (Finset.mem_image.mpr ⟨j,hj,he⟩)

def forces {w} (bit : Bool → X w → Bool) (s : Bool) (S : Finset (P w)) (f : P w → Half w s) (v : Bool) :=
  ∀ z, (∀ i ∈ S, half s (readH z i) = f i) → bit s z = v

theorem certificate {w q} (bit : Bool → X w → Bool) (s : Bool) (ask : Fin q → (Fin q → Hole w) → P w)
    (out : (Fin q → Hole w) → Bool) (dep : ∀ j u v, (∀ a, a < j → u a = v a) → ask j u = ask j v)
    (correct : ∀ z u, (∀ j, u j = mask s (half s (readH z (ask j u)))) → bit s z = out u)
    (inv : Finset (P w) → (P w → Half w s) → Prop) (init : ∃ f, inv ∅ f)
    (step : ∀ S f i, S.card < q → inv S f → ∃ g, inv (insert i S) g ∧ ∀ a ∈ S, g a = f a) :
    ∃ S f v, S.card ≤ q ∧ inv S f ∧ forces bit s S f v := by
  obtain ⟨S,f,u,hs,hf,hu⟩ := transcript (mask s) ask dep inv init step
  refine ⟨S,f,out u,hs,hf,fun z hz => correct z u (fun j => ?_)⟩
  rw [hz _ (hu j).1]
  exact (hu j).2

theorem certs {w q} (bit : Bool → X w → Bool) (ask : Bool → Fin q → (Fin q → Hole w) → P w)
    (out : Bool → (Fin q → Hole w) → Bool)
    (dep : ∀ s j u v, (∀ a, a < j → u a = v a) → ask s j u = ask s j v)
    (correct : ∀ s z u, (∀ j, u j = mask s (half s (readH z (ask s j u)))) → bit s z = out s u)
    (cap : ∀ s, q ≤ Fintype.card (Half w s)) (ex : ∃ z, bit true z ≠ bit false z) :
    ∃ v A B f g, A.card ≤ q ∧ B.card ≤ q ∧ forces bit true A f v ∧ forces bit false B g (!v) ∧
      (Set.InjOn f A ∨ Set.InjOn g B) := by
  classical
  have good (s) : ∃ (S : Finset (P w)), ∃ f v, S.card ≤ q ∧ Set.InjOn f S ∧ forces bit s S f v := by
    apply certificate bit s (ask s) (out s) (dep s) (correct s) (fun S f => Set.InjOn f S)
    · exact ⟨fun _ _ => false,by simp⟩
    · intro S f i hs hi
      simpa only [Finset.coe_insert] using fresh q (cap s) S f i hs hi
  have known (s) (z : X w) : ∃ S f, S.card ≤ q ∧ forces bit s S f (bit s z) := by
    let f := fun i => half s (readH z i)
    obtain ⟨S,g,v,hs,he,hf⟩ := certificate bit s (ask s) (out s) (dep s) (correct s)
      (fun _ g => g = f) ⟨f,rfl⟩ (fun S g i _ h => ⟨g,h,fun _ _ => rfl⟩)
    subst g
    exact ⟨S,f,hs,(hf z (fun _ _ => rfl)) ▸ hf⟩
  obtain ⟨A,f,v,ha,hi,hf⟩ := good true
  obtain ⟨B,g,b,hb,hj,hg⟩ := good false
  by_cases he : b = !v
  · exact ⟨v,A,B,f,g,ha,hb,hf,he ▸ hg,Or.inl hi⟩
  obtain ⟨z,hz⟩ := ex
  by_cases h : bit false z = !v
  · obtain ⟨D,g',hd,hg'⟩ := known false z
    exact ⟨v,A,D,f,g',ha,hd,hf,h ▸ hg',Or.inl hi⟩
  · obtain ⟨D,f',hd,hf'⟩ := known true z
    have lem : ∀ b v x y : Bool, b ≠ !v → y ≠ !v → x ≠ y → b = !x := by decide
    have hh := lem b v (bit true z) (bit false z) he h hz
    exact ⟨_,D,B,f',g,hd,hb,hf',hh ▸ hg,Or.inr hj⟩

def len (w : Nat) (s : Bool) := if s then (w+1)/2 else w/2

def coords (w : Nat) (s : Bool) : Bits w s ≃ Fin (len w s) := by
  cases s
  · refine ⟨fun i => ⟨i.val.val-(w+1)/2,?_⟩, fun i => ⟨⟨i.val+(w+1)/2,?_⟩,?_⟩,?_,?_⟩
    · have := i.val.isLt
      have hi := i.property
      simp [sb] at hi
      dsimp [len]
      omega
    · have := i.isLt
      dsimp [len] at this
      omega
    · simp [sb]
      omega
    · intro i
      apply Subtype.ext
      apply Fin.ext
      have hi := i.property
      simp [sb] at hi
      dsimp
      omega
    · intro i
      apply Fin.ext
      simp
  · refine ⟨fun i => ⟨i.val.val,?_⟩,fun i => ⟨⟨i.val,?_⟩,?_⟩,?_,?_⟩
    · have := i.property
      simp [sb] at this
      dsimp [len]
      omega
    · have := i.isLt
      dsimp [len] at this
      omega
    · have := i.isLt
      dsimp [len] at this
      simp [sb]
      omega
    · intro i
      rfl
    · intro i
      rfl

theorem sizeHalf (w : Nat) (s : Bool) : Fintype.card (Half w s) = 2^(len w s) := by
  simp only [Half, Fintype.card_fun, Fintype.card_bool, Fintype.card_congr (coords w s), Fintype.card_fin]

theorem room (l q : Nat) (hq : q ≤ 2^(l/2)) (s : Bool) :
    q ≤ Fintype.card (Half l s) ∧ Fintype.card (Half (l+2) s) = 2*Fintype.card (Half l s) := by
  rw [sizeHalf,sizeHalf]
  have h₁ : l/2 ≤ len l s := by cases s <;> dsimp [len] <;> omega
  have h₂ : len (l+2) s = len l s + 1 := by cases s <;> dsimp [len] <;> omega
  exact ⟨hq.trans (Nat.pow_le_pow_right (by decide) h₁),by rw [h₂,pow_succ,Nat.mul_comm]⟩

theorem avoid {I A B : Type} [Fintype A] [Fintype B] (S : Finset I) (f : I → B)
    (h : Fintype.card A + S.card ≤ Fintype.card B) :
    ∃ e : A ↪ B, ∀ a i, i ∈ S → e a ≠ f i := by
  classical
  let D := (S.image f)ᶜ
  have hd : Fintype.card A ≤ Fintype.card ↥D := by
    have := Finset.card_image_le (s := S) (f := f)
    rw [Fintype.card_coe,show D = (S.image f)ᶜ from rfl,Finset.card_compl]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hd
  refine ⟨e.trans (Function.Embedding.subtype _),fun a i hi he => ?_⟩
  change (e a).val = f i at he
  exact (Finset.mem_compl.mp (e a).property) (he.symm ▸ Finset.mem_image_of_mem _ hi)

theorem extendInj {I D : Type} [Fintype D] (S U : Finset I) (hs : S ⊆ U) (f : I → D)
    (hf : Set.InjOn f S) (h : U.card ≤ Fintype.card D) :
    ∃ g : I → D, Set.InjOn g U ∧ ∀ i ∈ S, g i = f i := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (by simpa using h : Fintype.card ↥U ≤ Fintype.card D)
  let v (i : ↥S) := e ⟨i.val,hs i.property⟩
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair v (fun i : ↥S => f i.val)
    (fun i j he => Subtype.ext (congrArg (fun x : ↥U => x.val) (e.injective he))) (fun i j he => Subtype.ext (hf i.property j.property he))
  let g := fun i => if hi : i ∈ U then σ (e ⟨i,hi⟩) else f i
  refine ⟨g,?_,?_⟩
  · intro i hi j hj he
    change i ∈ U at hi
    change j ∈ U at hj
    simp only [g,dite_eq_left hi,dite_eq_left hj] at he
    exact congrArg Subtype.val (e.injective (σ.injective he))
  · intro i hi
    simpa [g,hs hi,v] using hσ ⟨i,hi⟩

def combine {l w} (e : Half l true ↪ Half w true) (d : Half l false ↪ Half w false) : Hole l ↪ Hole w where
  toFun h := join (e (half true h)) (d (half false h))
  inj' := by
    intro a b he
    apply injectHalves
    · apply e.injective
      simpa only [(halfJoin ..).1] using congrArg (half true) he
    · apply d.injective
      simpa only [(halfJoin ..).2] using congrArg (half false) he

theorem joinAgree {w} (a a' : Half w true) (b b' : Half w false) (j : Fin w) :
    (sb w j = true → a = a') → (sb w j = false → b = b') → join a b j = join a' b' j := by
  intro ha hb
  cases h : sb w j <;> simp_all [join]

theorem mixes {l w} (e : Half l true ↪ Half w true) (d : Half l false ↪ Half w false)
    (idx : P w ≃ P l ⊕ Extra (combine e d)) (x y : X l) :
    liftX (combine e d) idx (mix (side l) x y) = mix (side w) (liftX (combine e d) idx x) (liftX (combine e d) idx y) := by
  funext v
  obtain ⟨i,j⟩ := v
  cases hi : idx i with
  | inr h => simp [liftX,mix,hi]
  | inl a =>
    have ht : half true (readH (mix (side l) x y) a) = half true (readH x a) := by
      funext b
      have hh := b.property
      simp only [half,readH,mix,show side l (a,b.val) = sb l b.val from rfl,hh,ite_true]
    have hf : half false (readH (mix (side l) x y) a) = half false (readH y a) := by
      funext b
      have hh := b.property
      simp [half,readH,mix,side,sb] at hh ⊢
      simp [hh]
    simp only [liftX,mix]
    rw [hi]
    change join _ _ j = if sb w j then join _ _ j else join _ _ j
    cases h : sb w j <;> simp [join,h,ht,hf]

theorem indexing {l w} (enc : Hole l ↪ Hole w) (U : Finset (P w)) (fixed : ↥U ↪ Extra enc) :
    ∃ idx : P w ≃ P l ⊕ Extra enc, ∀ i : ↥U, idx i.val = Sum.inr (fixed i) := by
  classical
  have hle := Fintype.card_le_of_embedding enc
  have he : Fintype.card (P w) = Fintype.card (P l ⊕ Extra enc) := by
    simp only [P,Extra,Fintype.card_fin,Fintype.card_sum,Fintype.card_subtype_compl,
      Fintype.card_range enc, Hole,Fintype.card_fun,Fintype.card_bool] at *
    omega
  let eq := Fintype.equivOfCardEq he
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (fun i : ↥U => eq i.val) (fun i : ↥U => Sum.inr (fixed i) : ↥U → P l ⊕ Extra enc)
    (eq.injective.comp Subtype.val_injective) (Sum.inr_injective.comp fixed.injective)
  exact ⟨eq.trans σ,hσ⟩

theorem packHalves {l q w} (cap : ∀ s, q ≤ Fintype.card (Half l s) ∧
    Fintype.card (Half w s) = 2*Fintype.card (Half l s))
    (A B : Finset (P w)) (f : P w → Half w true) (g : P w → Half w false)
    (ha : A.card ≤ q) (hb : B.card ≤ q) (good : Set.InjOn f A ∨ Set.InjOn g B) :
    ∃ G : X l → X w, (∀ x y, G (mix (side l) x y) = mix (side w) (G x) (G y)) ∧
      (∀ C ∈ BPHP (2^w+1) w, ∃ D ∈ BPHP (2^l+1) l, ∀ x, ¬ PEqualNP.ProofComplexity.ClauseSat (G x) C → ¬ PEqualNP.ProofComplexity.ClauseSat x D) ∧
      ∀ x, (∀ i ∈ A, half true (readH (G x) i) = f i) ∧ (∀ i ∈ B, half false (readH (G x) i) = g i) := by
  classical
  let U := A ∪ B
  have hu : U.card ≤ 2*q := (Finset.card_union_le _ _).trans (by omega)
  obtain ⟨e,ea⟩ := avoid (A := Half l true) A f (by have := cap true; omega)
  obtain ⟨d,db⟩ := avoid (A := Half l false) B g (by have := cap false; omega)
  let enc := combine e d
  have hfg : ∃ (f' : P w → Half w true) (g' : P w → Half w false), (∀ i ∈ A, f' i = f i) ∧ (∀ i ∈ B, g' i = g i) ∧
      Set.InjOn (fun i => join (f' i) (g' i)) U := by
    rcases good with h|h
    · obtain ⟨f',hi,hh⟩ := extendInj A U Finset.subset_union_left f h (by have := cap true; omega)
      refine ⟨f',g,hh,fun _ _ => rfl,fun _ hx _ hy he => hi hx hy ?_⟩
      simpa only [(halfJoin ..).1] using congrArg (half true) he
    · obtain ⟨g',hi,hh⟩ := extendInj B U Finset.subset_union_right g h (by have := cap false; omega)
      refine ⟨f,g',fun _ _ => rfl,hh,fun _ hx _ hy he => hi hx hy ?_⟩
      simpa only [(halfJoin ..).2] using congrArg (half false) he
  obtain ⟨f',g',hf,hg,hj⟩ := hfg
  have hext (i : ↥U) : join (f' i) (g' i) ∉ Set.range enc := by
    rintro ⟨z,he⟩
    change join (e (half true z)) (d (half false z)) = _ at he
    rcases Finset.mem_union.mp i.property with h|h
    · exact ea _ _ h (by simpa only [(halfJoin ..).1,hf _ h] using congrArg (half true) he)
    · exact db _ _ h (by simpa only [(halfJoin ..).2,hg _ h] using congrArg (half false) he)
  let fixed : ↥U ↪ Extra enc := ⟨fun i => ⟨_,hext i⟩,fun i j he => Subtype.ext (hj i.property j.property (congrArg Subtype.val he))⟩
  obtain ⟨idx,hidx⟩ := indexing enc U fixed
  refine ⟨liftX enc idx,mixes e d idx,liftSink enc idx,fun x => ?_⟩
  have H (i : P w) (hi : i ∈ U) : readH (liftX enc idx x) i = join (f' i) (g' i) := by
    rw [liftRead,hidx ⟨i,hi⟩]
    rfl
  constructor
  · intro i hi
    rw [H _ (Finset.mem_union_left _ hi),(halfJoin ..).1,hf _ hi]
  · intro i hi
    rw [H _ (Finset.mem_union_right _ hi),(halfJoin ..).2,hg _ hi]

theorem result (l q : Nat) (hq : q ≤ 2^(l/2)) (bit : Bool → X (l+2) → Bool)
    (ask : Bool → Fin q → (Fin q → Hole (l+2)) → P (l+2)) (out : Bool → (Fin q → Hole (l+2)) → Bool)
    (dep : ∀ s j u v, (∀ a, a < j → u a = v a) → ask s j u = ask s j v)
    (correct : ∀ s z u, (∀ j, u j = mask s (half s (readH z (ask s j u)))) → bit s z = out s u)
    (ex : ∃ z, bit true z ≠ bit false z) :
    ∃ v : Bool, (∃ z, bit true z = v ∧ bit false z = !v) ∧
      ∀ nodes : List (Set (X (l+2))), IsRectDag (side (l+2)) (BPHP (2^(l+2)+1) (l+2)) nodes →
        (∃ R ∈ nodes, ∀ z, bit true z = v → bit false z = !v → z ∈ R) →
        ∃ small : List (Set (X l)), small.length ≤ nodes.length ∧
          IsRectDagFor (side l) (BPHP (2^l+1) l) small := by
  obtain ⟨v,A,B,f,g,ha,hb,hf,hg,hi⟩ := certs bit ask out dep correct (fun s => by have := room l q hq s; omega) ex
  obtain ⟨G,hm,hc,hp⟩ := packHalves (room l q hq) A B f g ha hb hi
  have hit (x) : bit true (G x) = v ∧ bit false (G x) = !v := ⟨hf _ (hp x).1,hg _ (hp x).2⟩
  refine ⟨v,⟨G (fun _ => false),hit _⟩,fun nodes hn ⟨R,hR,allR⟩ => ?_⟩
  refine ⟨nodes.map (fun R => G ⁻¹' R),by simp,pullDag _ _ G _ _ hm hc hn,?_⟩
  have hr : G ⁻¹' R = Set.univ := Set.eq_univ_of_forall (fun x => allR _ (hit x).1 (hit x).2)
  exact List.mem_map.mpr ⟨R,hR,hr⟩

end PEqualNP.Outside.L_lib_3213_aux

theorem PEqualNP.Outside.L_lib_3213 :
∀ l q : ℕ,
  let w := l+2
  let P := Fin (2^w+1)
  let V := P × Fin w
  let W := Fin (2^l+1) × Fin l
  let X := V → Bool
  let H := Fin w → Bool
  let side := fun v : V => decide (2*v.2.val < w)
  let inner := fun v : W => decide (2*v.2.val < l)
  let view := fun (s : Bool) (z : X) (i : P) (b : Fin w) =>
    if side (i,b) = s then z (i,b) else false
  q ≤ 2^(l/2) →
  ∀ (bit : Bool → X → Bool) (ask : Bool → Fin q → (Fin q → H) → P)
    (out : Bool → (Fin q → H) → Bool),
    (∀ s j u v, (∀ a, a < j → u a = v a) → ask s j u = ask s j v) →
    (∀ s z u, (∀ j, u j = view s z (ask s j u)) → bit s z = out s u) →
    (∃ z, bit true z ≠ bit false z) →
    ∃ value : Bool,
      (∃ z, bit true z = value ∧ bit false z = !value) ∧
      ∀ nodes : List (Set X),
        PEqualNP.Search.IsRectDag side (PEqualNP.ProofComplexity.BPHP (2^w+1) w) nodes →
        (∃ R ∈ nodes, ∀ z, bit true z = value → bit false z = !value → z ∈ R) →
        ∃ small : List (Set (W → Bool)), small.length ≤ nodes.length ∧
          PEqualNP.Search.IsRectDagFor inner (PEqualNP.ProofComplexity.BPHP (2^l+1) l) small := by
  dsimp only
  intro l q hq bit ask out dep correct ex
  apply L_lib_3213_aux.result l q hq bit ask out dep _ ex
  intro s z u hu
  apply correct s z u
  intro j
  rw [hu]
  funext b
  unfold L_lib_3213_aux.mask L_lib_3213_aux.half L_lib_3213_aux.readH L_lib_3213_aux.sb
  split <;> simp_all
