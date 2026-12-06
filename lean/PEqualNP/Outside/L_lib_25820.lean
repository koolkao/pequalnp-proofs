import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25820

open Function

private abbrev Pos (l : List ℕ) := Fin l.length

private def good {P : Type} (b : P → Bool) := ∃ p q, b p ≠ b q

private def bit (n : ℕ) := n % 2 == 1

private def valB (b : Bool) (n : ℕ) := b != bit n

private def cert {D : Type} (L : D → List ℕ) (A : ℕ → Bool) (k : ℕ) :=
  ∃ (I V : Type) (_ : Fintype I) (_ : Fintype V) (d : I → D)
    (u : (i : I) → Pos (L (d i)) → ℕ ⊕ V) (f : V → ℕ) (b : I → Bool),
    (∀ i p, (u i p).elim id f = (L (d i))[p.val] / 2) ∧
    (∀ i p x, u i p = Sum.inl x → k ≤ x) ∧
    (∀ B : V → Bool, ∃ i, ∀ p, valB ((u i p).elim A B) (L (d i))[p.val] = b i) ∧
    (∀ i, ∃ g : {j : I // j ≠ i} → V, Injective g ∧
      ∀ j, ∃ p, u j.val p = Sum.inr (g j))

private def liftVar {V W : Type} (h : V → W) (z : W) (k : ℕ) : ℕ ⊕ V → ℕ ⊕ W
  | .inl x => if x = k then .inr z else .inl x
  | .inr v => .inr (h v)

private theorem lift_orig {V W : Type} (h : V → W) (z : W) (k : ℕ)
    (f : V → ℕ) (F : W → ℕ) (hz : F z = k) (hh : ∀ v, F (h v) = f v)
    (s : ℕ ⊕ V) : (liftVar h z k s).elim id F = s.elim id f := by
  cases s with
  | inl x => by_cases e : x = k <;> simp [liftVar, e, hz]
  | inr v => simp [liftVar, hh]

private theorem lift_bound {V W : Type} (h : V → W) (z : W) (k : ℕ)
    (s : ℕ ⊕ V) (hs : ∀ x, s = .inl x → k ≤ x)
    (x : ℕ) (e : liftVar h z k s = .inl x) : k + 1 ≤ x := by
  cases s with
  | inr v => simp [liftVar] at e
  | inl y =>
    specialize hs y rfl
    by_cases a : y = k <;> simp [liftVar, a] at e
    omega

private theorem lift_bit {V W : Type} (h : V → W) (z : W) (k : ℕ)
    (A : ℕ → Bool) (B : W → Bool) (s : ℕ ⊕ V) :
    (liftVar h z k s).elim A B = s.elim (update A k (B z)) (B ∘ h) := by
  cases s with
  | inr v => rfl
  | inl x => by_cases e : x = k <;> simp [liftVar, update, e]

private theorem pass {D : Type} {L : D → List ℕ} {A : ℕ → Bool} {k : ℕ}
    {a : Bool} {I V : Type} [Fintype I] [Fintype V] {d : I → D}
    {u : (i : I) → Pos (L (d i)) → ℕ ⊕ V} {f : V → ℕ} {b : I → Bool}
    (ho : ∀ i p, (u i p).elim id f = (L (d i))[p.val] / 2)
    (hk : ∀ i p x, u i p = Sum.inl x → k ≤ x)
    (hb : ∀ B : V → Bool, ∃ i, ∀ p, valB ((u i p).elim (update A k a) B) (L (d i))[p.val] = b i)
    (hm : ∀ i, ∃ g : {j : I // j ≠ i} → V, Injective g ∧ ∀ j, ∃ p, u j.val p = Sum.inr (g j))
    (ha : ¬ ∃ i p, u i p = Sum.inl k) : cert L A (k+1) := by
  refine ⟨I,V, inferInstance, inferInstance,d,u,f,b,ho,?_,?_,hm⟩
  · intro i p x hx
    have := hk i p x hx
    have : x ≠ k := fun e => ha ⟨i,p,e ▸ hx⟩
    omega
  · intro B
    obtain ⟨i, hi⟩ := hb B
    refine ⟨i, fun p => ?_⟩
    specialize hi p
    cases e : u i p with
    | inr v => simpa [e] using hi
    | inl x =>
      have hx : x ≠ k := fun eq => ha ⟨i,p,eq ▸ e⟩
      simpa [e, update_of_ne hx] using hi

private theorem match_side {I J V W : Type}
    {P : I → Type} {Q : J → Type}
    (u : (i : I) → P i → ℕ ⊕ V) (v : (j : J) → Q j → ℕ ⊕ W)
    (k : ℕ) (i : I) (j : J) (p : Q j) (hp : v j p = .inl k)
    (g : {l : I // l ≠ i} → V) (hg : Injective g)
    (gu : ∀ l, ∃ r, u l.val r = .inr (g l))
    (t : {l : J // l ≠ j} → W) (ht : Injective t)
    (tv : ∀ l, ∃ r, v l.val r = .inr (t l))
    {Z : Type} (a : V → Z) (b : W → Z) (z : Z)
    (ai : Injective a) (bi : Injective b) (ab : ∀ x y, a x ≠ b y)
    (az : ∀ x, a x ≠ z) (bz : ∀ y, b y ≠ z) :
    ∃ (g' : {l : I // l ≠ i} → Z) (t' : J → Z),
      Injective g' ∧ Injective t' ∧ (∀ x y, g' x ≠ t' y) ∧
      (∀ l, ∃ r, liftVar a z k (u l.val r) = .inr (g' l)) ∧
      (∀ l, ∃ r, liftVar b z k (v l r) = .inr (t' l)) := by
  classical
  let T (l : J) := if h : l = j then z else b (t ⟨l,h⟩)
  refine ⟨a ∘ g, T, ai.comp hg, ?_, ?_, ?_, ?_⟩
  · intro x y e
    by_cases hx : x = j <;> by_cases hy : y = j
    · exact hx.trans hy.symm
    · exact False.elim (bz _ (by simpa [T,hx,hy] using e.symm))
    · exact False.elim (bz _ (by simpa [T,hx,hy] using e))
    · exact congrArg Subtype.val (ht (bi (by simpa [T,hx,hy] using e)))
  · intro x y
    by_cases hy : y = j <;> simp [T, hy, az, ab]
  · intro l
    obtain ⟨r,hr⟩ := gu l
    exact ⟨r, by simp [hr,liftVar]⟩
  · intro l
    by_cases h : l = j
    · subst l
      exact ⟨p, by simp [hp,liftVar,T]⟩
    · obtain ⟨r,hr⟩ := tv ⟨l,h⟩
      exact ⟨r, by simp [T,h,hr,liftVar]⟩

private theorem merge_match {I J Z : Type} {s : I ⊕ J}
    (R : I ⊕ J → Z → Prop)
    (a : (i : I) → Sum.inl i ≠ s → Z) (b : (j : J) → Sum.inr j ≠ s → Z)
    (ha : ∀ i h, R (.inl i) (a i h)) (hb : ∀ j h, R (.inr j) (b j h))
    (ai : ∀ i h l h', a i h = a l h' → i = l)
    (bi : ∀ j h l h', b j h = b l h' → j = l)
    (ab : ∀ i h j h', a i h ≠ b j h') :
    ∃ g : {l // l ≠ s} → Z, Injective g ∧ ∀ l, R l.val (g l) := by
  let g : {l // l ≠ s} → Z
    | ⟨.inl i,h⟩ => a i h
    | ⟨.inr j,h⟩ => b j h
  refine ⟨g, ?_, ?_⟩
  · rintro ⟨x,h⟩ ⟨y,h'⟩ e
    apply Subtype.ext
    cases x <;> cases y
    · exact congrArg Sum.inl (ai _ _ _ _ e)
    · exact False.elim (ab _ _ _ _ e)
    · exact False.elim (ab _ _ _ _ e.symm)
    · exact congrArg Sum.inr (bi _ _ _ _ e)
  · rintro ⟨x,h⟩
    cases x
    · exact ha _ h
    · exact hb _ h

private theorem combine {D : Type} {L : D → List ℕ} {A : ℕ → Bool} {k : ℕ}
    (c₀ : cert L (update A k false) k) (c₁ : cert L (update A k true) k) :
    cert L A (k+1) := by
  classical
  obtain ⟨I,V,ii,iv,d,u,f,b,ho,hk,hb,hm⟩ := c₀
  obtain ⟨J,W,ij,iw,e,v,g,c,jo,jk,jb,jm⟩ := c₁
  by_cases h₀ : ∃ i p, u i p = .inl k
  swap
  · exact pass ho hk hb hm h₀
  by_cases h₁ : ∃ j p, v j p = .inl k
  swap
  · exact pass jo jk jb jm h₁
  obtain ⟨i₀,p₀,ep₀⟩ := h₀
  obtain ⟨j₁,p₁,ep₁⟩ := h₁
  let Z := Option (V ⊕ W)
  let a : V → Z := fun x => some (.inl x)
  let a' : W → Z := fun x => some (.inr x)
  let F : Z → ℕ := Option.elim' k (Sum.elim f g)
  let D' := Sum.elim d e
  let U : (s : I ⊕ J) → Pos (L (D' s)) → ℕ ⊕ Z
    | .inl i, p => liftVar a none k (u i p)
    | .inr j, p => liftVar a' none k (v j p)
  refine ⟨I ⊕ J,Z,inferInstance,inferInstance,D',U,F,Sum.elim b c,?_,?_,?_,?_⟩
  · intro s p
    cases s with
    | inl i => exact (lift_orig a none k f F rfl (fun _ => rfl) _).trans (ho i p)
    | inr j => exact (lift_orig a' none k g F rfl (fun _ => rfl) _).trans (jo j p)
  · intro s p x h
    cases s with
    | inl i => exact lift_bound a none k _ (hk i p) x h
    | inr j => exact lift_bound a' none k _ (jk j p) x h
  · intro B
    cases h : B none with
    | false =>
      obtain ⟨i,hi⟩ := hb (B ∘ a)
      exact ⟨.inl i, fun p => by
        change valB ((liftVar a none k (u i p)).elim A B) _ = b i
        rw [lift_bit, h]
        exact hi p⟩
    | true =>
      obtain ⟨j,hj⟩ := jb (B ∘ a')
      exact ⟨.inr j, fun p => by
        change valB ((liftVar a' none k (v j p)).elim A B) _ = c j
        rw [lift_bit, h]
        exact hj p⟩
  · have ai : Injective a := Option.some_injective _ |>.comp Sum.inl_injective
    have bi : Injective a' := Option.some_injective _ |>.comp Sum.inr_injective
    intro s
    let R (l : I ⊕ J) (z : Z) := ∃ p, U l p = .inr z
    cases s with
    | inl i =>
      obtain ⟨t,ht,tu⟩ := hm i
      obtain ⟨w,hw,wv⟩ := jm j₁
      obtain ⟨t',w',ti,wi,tw,tu',wv'⟩ := match_side u v k i j₁ p₁ ep₁ t ht tu w hw wv
        a a' none ai bi (by intro x y h; cases h) (by simp [a]) (by simp [a'])
      exact merge_match R (fun l h => t' ⟨l,fun eq => h (congrArg Sum.inl eq)⟩)
        (fun l _ => w' l) (fun l h => tu' ⟨l,fun eq => h (congrArg Sum.inl eq)⟩) (fun l _ => wv' l)
        (fun _ _ _ _ eq => congrArg Subtype.val (ti eq)) (fun _ _ _ _ eq => wi eq)
        (fun _ _ _ _ => tw _ _)
    | inr j =>
      obtain ⟨t,ht,tu⟩ := hm i₀
      obtain ⟨w,hw,wv⟩ := jm j
      obtain ⟨w',t',wi,ti,wt,wv',tu'⟩ := match_side v u k j i₀ p₀ ep₀ w hw wv t ht tu
        a' a none bi ai (by intro x y h; cases h) (by simp [a']) (by simp [a])
      exact merge_match R (fun l _ => t' l)
        (fun l h => w' ⟨l,fun eq => h (congrArg Sum.inr eq)⟩)
        (fun l _ => tu' l) (fun l h => wv' ⟨l,fun eq => h (congrArg Sum.inr eq)⟩)
        (fun _ _ _ _ eq => ti eq) (fun _ _ _ _ eq => congrArg Subtype.val (wi eq))
        (fun _ _ _ _ => Ne.symm (wt _ _))

private theorem build {D : Type} (L : D → List ℕ) (nonem : ∀ d, 0 < (L d).length)
    (k : ℕ) (A : ℕ → Bool)
    (bad : ∀ B : ℕ → Bool, (∀ x, k ≤ x → B x = A x) →
      ∃ d, ¬good (fun p : Pos (L d) => valB (B ((L d)[p.val] / 2)) (L d)[p.val])) :
    cert L A k := by
  classical
  induction k generalizing A with
  | zero =>
    obtain ⟨d,hd⟩ := bad A (by simp)
    let p₀ : Pos (L d) := ⟨0,nonem d⟩
    refine ⟨Unit,Empty,inferInstance,inferInstance,fun _ => d,
      fun _ p => .inl ((L d)[p.val] / 2),Empty.elim,
      fun _ => valB (A ((L d)[p₀.val] / 2)) (L d)[p₀.val],by simp,by simp,?_,?_⟩
    · intro B
      exact ⟨(),fun p => by_contra fun h => hd ⟨p,p₀,h⟩⟩
    · intro i
      have hh (j : {j : Unit // j ≠ i}) : False := j.prop (Subsingleton.elim _ _)
      exact ⟨fun j => (hh j).elim, fun {j} => (hh j).elim, fun j => (hh j).elim⟩
  | succ k ih =>
    have step (b : Bool) : cert L (update A k b) k := by
      apply ih
      intro B hB
      apply bad B
      intro x hx
      exact (hB x (by omega)).trans (update_of_ne (by omega : x ≠ k) _ _)
    exact combine (step false) (step true)

private theorem sum_mixed {P : Type} [Fintype P] (t : P → ℚ)
    (zero : ∑ p, t p = 0) (p : P) (hp : t p ≠ 0) :
    (∃ q, 0 < t q) ∧ (∃ q, t q < 0) := by
  constructor
  · by_contra! h
    have := Finset.sum_neg' (s := Finset.univ) (fun i _ => h i)
      ⟨p,Finset.mem_univ _,lt_of_le_of_ne (h p) hp⟩
    linarith
  · by_contra! h
    have := Finset.sum_pos' (s := Finset.univ) (fun i _ => h i)
      ⟨p,Finset.mem_univ _,lt_of_le_of_ne (h p) hp.symm⟩
    linarith

private theorem sign_bit (x : ℚ) (s a : Bool) :
    (0 < (if s then -1 else 1 : ℚ) * x →
      ((if x = 0 then a else decide (0 < x)) != s) = true) ∧
    ((if s then -1 else 1 : ℚ) * x < 0 →
      ((if x = 0 then a else decide (0 < x)) != s) = false) := by
  cases s <;> rcases lt_trichotomy x 0 with h | h | h <;>
    simp [ne_of_lt, ne_of_gt, not_lt_of_ge, le_of_lt, *]

private theorem upper {I V : Type} [Fintype I] [Fintype V]
    {P : I → Type} [∀ i, Fintype (P i)] (u : (i : I) → P i → V)
    (s : (i : I) → P i → Bool) (used : ∀ v, ∃ i p, u i p = v)
    (bad : ¬ ∃ A : V → Bool, ∀ i, good (fun p => A (u i p) != s i p))
    (mic : ∀ i : I, ∃ A : V → Bool, ∀ j, j ≠ i → good (fun p => A (u j p) != s j p)) :
    Fintype.card V ≤ Fintype.card I := by
  classical
  let w (i : I) (p : P i) : ℚ := if s i p then -1 else 1
  let M : (V → ℚ) →ₗ[ℚ] (I → ℚ) :=
    { toFun := fun x i => ∑ p, w i p * x (u i p)
      map_add' := by intro x y; ext i; simp [mul_add,Finset.sum_add_distrib]
      map_smul' := by
        intro r x
        ext i
        simp [Finset.mul_sum,mul_left_comm] }
  by_contra hn
  have h : ¬ Injective M := by
    intro hi
    exact hn (by simpa only [Module.finrank_pi] using M.finrank_le_finrank_of_injective hi)
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot'] at h
  push Not at h
  obtain ⟨x,hx,hne⟩ := h
  have someX : ∃ v, x v ≠ 0 := by
    by_contra! e
    exact hne (funext e)
  obtain ⟨v,nv⟩ := someX
  obtain ⟨i,p,ep⟩ := used v
  obtain ⟨A,hA⟩ := mic i
  let B (z : V) := if x z = 0 then A z else decide (0 < x z)
  apply bad
  refine ⟨B,fun j => ?_⟩
  by_cases hit : ∃ q, x (u j q) ≠ 0
  · obtain ⟨q,hq⟩ := hit
    have wn : w j q ≠ 0 := by simp [w]; split <;> norm_num
    obtain ⟨⟨r,hr⟩,⟨t,ht⟩⟩ := sum_mixed (fun r => w j r * x (u j r))
      (congrFun hx j) q (mul_ne_zero wn hq)
    have h₁ : (B (u j r) != s j r) = true := (sign_bit _ _ _).1 hr
    have h₂ : (B (u j t) != s j t) = false := (sign_bit _ _ _).2 ht
    exact ⟨r,t,by simpa only [h₁,h₂] using (by decide : true ≠ false)⟩
  · push Not at hit
    have ji : j ≠ i := by rintro rfl; exact nv (ep ▸ hit p)
    obtain ⟨r,t,rt⟩ := hA j ji
    exact ⟨r,t,by simpa only [B,hit,ite_true] using rt⟩

private def result {D : Type} (L : D → List ℕ) :=
  ∃ (I V : Type) (fi : Fintype I) (fv : Fintype V) (d : I → D)
    (u : (i : I) → Pos (L (d i)) → V) (f : V → ℕ),
    Fintype.card V = Fintype.card I ∧
    (∀ i p, f (u i p) = (L (d i))[p.val] / 2) ∧
    (∀ v, ∃ i p, u i p = v) ∧
    (¬ ∃ A : V → Bool, ∀ i, good (fun p => valB (A (u i p)) (L (d i))[p.val])) ∧
    (∀ i : I, ∃ A : V → Bool, ∀ j, j ≠ i → good (fun p => valB (A (u j p)) (L (d j))[p.val]))

private theorem flip_val (x : Bool) (n : ℕ) : valB (!x) n = !valB x n := by
  cases x <;> cases h : bit n <;> simp [valB,h]

private theorem trim {D I V : Type} [Fintype I] [Fintype V]
    (L : D → List ℕ) (nonem : ∀ d, 0 < (L d).length)
    (d : I → D) (u : (i : I) → Pos (L (d i)) → V) (f : V → ℕ) (b : I → Bool)
    (ho : ∀ i p, f (u i p) = (L (d i))[p.val] / 2)
    (hb : ∀ B : V → Bool, ∃ i, ∀ p, valB (B (u i p)) (L (d i))[p.val] = b i)
    (hm : ∀ i, ∃ g : {j : I // j ≠ i} → V, Injective g ∧ ∀ j, ∃ p, u j.val p = g j) :
    result L := by
  classical
  let bits (A : V → Bool) (i : I) (p : Pos (L (d i))) := valB (A (u i p)) (L (d i))[p.val]
  let sat (S : Finset I) := ∃ A : V → Bool, ∀ i ∈ S, good (bits A i)
  have eraseBad (i : I) : ¬sat (Finset.univ.erase i) := by
    rintro ⟨A,hA⟩
    let p₀ : Pos (L (d i)) := ⟨0,nonem _⟩
    have impossible (B : V → Bool) (hB : ∀ j, j ≠ i → good (bits B j))
        (hp : bits B i p₀ ≠ b i) : False := by
      obtain ⟨j,hj⟩ := hb B
      by_cases e : j = i
      · subst j
        exact hp (hj p₀)
      · obtain ⟨r,t,h⟩ := hB j e
        exact h ((hj r).trans (hj t).symm)
    have other (j : I) (ne : j ≠ i) := hA j (Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩)
    by_cases eq : bits A i p₀ = b i
    · apply impossible (fun v => !(A v))
      · intro j hj
        obtain ⟨r,t,ne⟩ := other j hj
        exact ⟨r,t,by simpa only [bits,flip_val] using (fun e => ne (Bool.not_inj e))⟩
      · change valB (!(A _)) _ ≠ b i
        rw [flip_val, ← eq]
        exact Bool.not_ne_self _
    · exact impossible A other eq
  obtain ⟨i₀,_⟩ := hb (fun _ => false)
  let T := Finset.univ.erase i₀
  obtain ⟨S,hS,hmin⟩ := (Set.toFinite {S : Finset I | S ⊆ T ∧ ¬sat S}).exists_minimal
    ⟨T,Finset.Subset.rfl,eraseBad i₀⟩
  change S ⊆ T ∧ ¬sat S at hS
  have mic (i : S) : sat (S.erase i.val) := by
    by_contra h
    have hle := hmin (y := S.erase i.val) ⟨(Finset.erase_subset _ _).trans hS.1,h⟩
      (Finset.erase_subset _ _)
    exact Finset.notMem_erase _ _ (hle i.prop)
  let W := {v : V // ∃ (i : S) (p : Pos (L (d i.val))), u i.val p = v}
  let U (i : S) (p : Pos (L (d i.val))) : W := ⟨u i.val p, i,p,rfl⟩
  have hu (w : W) : ∃ i p, U i p = w := by
    obtain ⟨i,p,h⟩ := w.prop
    exact ⟨i,p,Subtype.ext h⟩
  have bad : ¬∃ A : W → Bool, ∀ i : S, good (fun p => valB (A (U i p)) (L (d i.val))[p.val]) := by
    rintro ⟨A,hA⟩
    apply hS.2
    let B (v : V) := if h : ∃ (i : S) (p : Pos (L (d i.val))), u i.val p = v then A ⟨v,h⟩ else false
    refine ⟨B,fun i hi => ?_⟩
    have hh (p : Pos (L (d i))) : B (u i p) = A (U ⟨i,hi⟩ p) :=
      dite_eq_left ⟨⟨i,hi⟩,p,rfl⟩
    simpa only [bits,hh] using hA ⟨i,hi⟩
  have mini (i : S) : ∃ A : W → Bool, ∀ j : S, j ≠ i →
      good (fun p => valB (A (U j p)) (L (d j.val))[p.val]) := by
    obtain ⟨A,hA⟩ := mic i
    exact ⟨fun w => A w.val, fun j ne => hA j.val (Finset.mem_erase.mpr
      ⟨fun e => ne (Subtype.ext e),j.prop⟩)⟩
  obtain ⟨g,hg,hit⟩ := hm i₀
  let inc (i : S) : {j : I // j ≠ i₀} := ⟨i.val,(Finset.mem_erase.mp (hS.1 i.prop)).1⟩
  let G (i : S) : W := ⟨g (inc i), i,hit (inc i)⟩
  have low := Fintype.card_le_of_injective G (fun i j e =>
    Subtype.ext (congrArg (fun z : {j : I // j ≠ i₀} => z.val) (hg (congrArg Subtype.val e))))
  have hi := upper U (fun i p => bit (L (d i.val))[p.val]) hu bad mini
  exact ⟨S,W,inferInstance,inferInstance,fun i => d i.val,U,fun w => f w.val,
    Nat.le_antisymm hi low,fun i p => ho i.val p,hu,bad,mini⟩

private theorem obtain_result {D : Type} [Fintype D] (L : D → List ℕ)
    (nonem : ∀ d, 0 < (L d).length)
    (bad : ¬∃ B : ℕ → Bool, ∀ d, good (fun p : Pos (L d) => valB (B ((L d)[p.val] / 2)) (L d)[p.val])) :
    result L := by
  classical
  let k := (Finset.univ : Finset D).sup (fun d => (Finset.univ : Finset (Pos (L d))).sup
    (fun p => (L d)[p.val] / 2)) + 1
  have bound (d : D) (p : Pos (L d)) : (L d)[p.val] / 2 < k := by
    apply Nat.lt_succ_of_le
    let m (j : D) := (Finset.univ : Finset (Pos (L j))).sup (fun q => (L j)[q.val] / 2)
    exact (Finset.le_sup (f := fun q : Pos (L d) => (L d)[q.val] / 2) (Finset.mem_univ p)).trans
      (Finset.le_sup (f := m) (Finset.mem_univ d))
  obtain ⟨I,V,fi,fv,d,u,f,b,ho,hk,hb,hm⟩ := build L nonem k (fun _ => false) (by
    intro B _
    by_contra! h
    exact bad ⟨B,h⟩)
  have hv (i : I) (p : Pos (L (d i))) : ∃ v, u i p = .inr v := by
    cases h : u i p with
    | inr v => exact ⟨v,rfl⟩
    | inl x =>
      have hh := ho i p
      rw [h] at hh
      exact False.elim ((Nat.not_le_of_lt (bound (d i) p)) ((show x = _ from hh) ▸ hk i p x h))
  let U i p := (hv i p).choose
  have hU i p : u i p = .inr (U i p) := (hv i p).choose_spec
  apply trim L nonem d U f b
  · intro i p
    simpa only [hU,Sum.elim_inr] using ho i p
  · intro B
    obtain ⟨i,hi⟩ := hb B
    exact ⟨i,fun p => by simpa only [hU,Sum.elim_inr] using hi p⟩
  · intro i
    obtain ⟨g,hg,h⟩ := hm i
    refine ⟨g,hg,fun j => ?_⟩
    obtain ⟨p,hp⟩ := h j
    exact ⟨p,Sum.inr.inj ((hU _ _).symm.trans hp)⟩

private def satRow (r : List ℕ) (A : ℕ → Bool) :=
  ∃ p : ℕ, p < r.length ∧ ∃ q : ℕ, q < r.length ∧
    valB (A (r.getD p 0 / 2)) (r.getD p 0) ≠ valB (A (r.getD q 0 / 2)) (r.getD q 0)

private theorem satRow_iff (r : List ℕ) (A : ℕ → Bool) :
    satRow r A ↔ good (fun p : Pos r => valB (A (r[p.val] / 2)) r[p.val]) := by
  constructor
  · rintro ⟨p,hp,q,hq,h⟩
    exact ⟨⟨p,hp⟩,⟨q,hq⟩,by simpa only [List.getD_eq_getElem _ _ hp,List.getD_eq_getElem _ _ hq] using h⟩
  · rintro ⟨p,q,h⟩
    exact ⟨p.val,p.isLt,q.val,q.isLt,by simpa only [List.getD_eq_getElem _ _ p.isLt,List.getD_eq_getElem _ _ q.isLt] using h⟩

private theorem getFn {X : Type} {n : ℕ} (g : Fin n → X) (x : X) (p : Fin n) :
    (List.ofFn g).getD p.val x = g p := by
  rw [List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn]

private theorem satFn {n : ℕ} (g : Fin n → ℕ) (A : ℕ → Bool) :
    satRow (List.ofFn g) A ↔ good (fun p => valB (A (g p / 2)) (g p)) := by
  constructor
  · rintro ⟨p,hp,q,hq,h⟩
    let r : Fin n := ⟨p,by simpa using hp⟩
    let t : Fin n := ⟨q,by simpa using hq⟩
    exact ⟨r,t,by simpa only [← getFn g 0 r,← getFn g 0 t] using h⟩
  · rintro ⟨r,t,h⟩
    exact ⟨r.val,by simp,t.val,by simp,by simpa only [getFn] using h⟩

private def witness (Cl : List (List ℕ)) :=
  ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ),
      (∀ c : ℕ, c < Cp.length → ∀ p : ℕ, p < (Cp.getD c []).length → (Cp.getD c []).getD p 0 / 2 < Cp.length) ∧
      (∀ v : ℕ, v < Cp.length → ∃ c : ℕ, c < Cp.length ∧ ∃ p : ℕ, p < (Cp.getD c []).length ∧ (Cp.getD c []).getD p 0 / 2 = v) ∧
      (¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < Cp.length → satRow (Cp.getD c []) A) ∧
      (∀ c : ℕ, c < Cp.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < Cp.length → d ≠ c → satRow (Cp.getD d []) A) ∧
      (∀ c : ℕ, c < Cp.length → ∃ d : ℕ, d < Cl.length ∧ (Cp.getD c []).length = (Cl.getD d []).length ∧
         ∀ p : ℕ, p < (Cl.getD d []).length →
           2 * (f ((Cp.getD c []).getD p 0 / 2) / 2) + (f ((Cp.getD c []).getD p 0 / 2) % 2 + (Cp.getD c []).getD p 0 % 2) % 2 =
             (Cl.getD d []).getD p 0)

private def extendN {T : Type} {n : ℕ} (f : Fin n → T) (fallback : T) (x : ℕ) :=
  if h : x < n then f ⟨x,h⟩ else fallback

private theorem extendN_fin {T : Type} {n : ℕ} (f : Fin n → T) (fallback : T) (i : Fin n) :
    extendN f fallback i.val = f i := by simp [extendN,i.isLt]

private theorem pack (Cl : List (List ℕ))
    (res : result (fun d : Fin Cl.length => Cl.getD d.val [])) : witness Cl := by
  classical
  let L (d : Fin Cl.length) := Cl.getD d.val []
  obtain ⟨I,V,fi,fv,d,u,f,card,ho,hu,bad,mini⟩ := res
  let n := Fintype.card I
  let E := Fintype.equivFin I
  let H : V ≃ Fin n := Fintype.equivFinOfCardEq card
  let old (i : I) (p : Pos (L (d i))) := (L (d i))[p.val]
  let code (i : I) (p : Pos (L (d i))) := 2 * (H (u i p)).val + old i p % 2
  let row (i : I) := List.ofFn (code i)
  let C := List.ofFn (fun t : Fin n => row (E.symm t))
  have clen : C.length = n := List.length_ofFn
  have getC (t : Fin n) : C.getD t.val [] = row (E.symm t) := getFn _ _ _
  have len (i : I) : (row i).length = (L (d i)).length := List.length_ofFn
  have entry (i : I) (p : Pos (L (d i))) : (row i).getD p.val 0 = code i p := getFn _ _ _
  have var (i : I) (p : Pos (L (d i))) : code i p / 2 = (H (u i p)).val := by dsimp [code]; omega
  have parity (i : I) (p : Pos (L (d i))) : code i p % 2 = old i p % 2 := by dsimp [code]; omega
  have eqsat (i : I) (A : ℕ → Bool) : satRow (row i) A ↔
      good (fun p => valB (A (H (u i p)).val) (old i p)) := by
    rw [satFn]
    simp only [valB,bit,var,parity]
    rfl
  let F := extendN (fun t : Fin n => 2 * f (H.symm t)) 0
  have hF (v : V) : F (H v).val = 2 * f v := by simp only [F,extendN_fin,H.symm_apply_apply]
  refine ⟨C,F,?_,?_,?_,?_,?_⟩
  · intro c hc
    let t : Fin n := ⟨c,clen ▸ hc⟩
    rw [getC t]
    intro p hp
    let q : Pos (L (d (E.symm t))) := ⟨p,len _ ▸ hp⟩
    rw [entry _ q,var,clen]
    exact (H _).isLt
  · intro v hv
    let t : Fin n := ⟨v,clen ▸ hv⟩
    obtain ⟨i,p,h⟩ := hu (H.symm t)
    refine ⟨(E i).val,clen.symm ▸ (E i).isLt,?_⟩
    rw [getC,E.symm_apply_apply]
    exact ⟨p.val,by rw [len]; exact p.isLt,by rw [entry _ p,var,h,H.apply_symm_apply]⟩
  · rintro ⟨A,hA⟩
    apply bad
    refine ⟨fun v => A (H v).val,fun i => (eqsat i A).mp ?_⟩
    simpa only [getC,E.symm_apply_apply] using hA (E i).val (clen.symm ▸ (E i).isLt)
  · intro c hc
    let t : Fin n := ⟨c,clen ▸ hc⟩
    obtain ⟨B,hB⟩ := mini (E.symm t)
    let A := extendN (fun s : Fin n => B (H.symm s)) false
    refine ⟨A,?_⟩
    intro j hj hne
    let s : Fin n := ⟨j,clen ▸ hj⟩
    rw [getC s]
    apply (eqsat _ A).mpr
    have ne : E.symm s ≠ E.symm t := fun h => hne (congrArg Fin.val (E.symm.injective h))
    simpa only [A,extendN_fin,H.symm_apply_apply] using hB _ ne
  · intro c hc
    let t : Fin n := ⟨c,clen ▸ hc⟩
    let i := E.symm t
    rw [getC t]
    refine ⟨(d i).val,(d i).isLt,len i,?_⟩
    intro p hp
    let q : Pos (L (d i)) := ⟨p,hp⟩
    rw [entry i q,var,hF,parity]
    have hh : f (u i q) = old i q / 2 := ho i q
    have hh' : (Cl.getD (d i).val []).getD p 0 = old i q := List.getD_eq_getElem _ _ hp
    rw [hh',hh]
    omega

private theorem pullbit (A : ℕ → Bool) (x m : ℕ) :
    let z := 2 * (m / 2) + (m % 2 + x % 2) % 2
    valB (valB (A (m / 2)) m) x = valB (A (z / 2)) z := by
  dsimp only
  have hv : (2 * (m / 2) + (m % 2 + x % 2) % 2) / 2 = m / 2 := by omega
  have hs : (2 * (m / 2) + (m % 2 + x % 2) % 2) % 2 = (m % 2 + x % 2) % 2 := by omega
  simp only [valB,bit,hv,hs]
  rcases (by omega : m % 2 = 0 ∨ m % 2 = 1) with h | h <;>
    rcases (by omega : x % 2 = 0 ∨ x % 2 = 1) with e | e <;> cases A (m / 2) <;> simp [h,e]

private theorem pull (Cl : List (List ℕ)) (w : witness Cl) :
    ¬ ∃ A : ℕ → Bool, ∀ c, c < Cl.length → satRow (Cl.getD c []) A := by
  obtain ⟨C,f,_,_,bad,_,mapC⟩ := w
  rintro ⟨A,hA⟩
  apply bad
  let B (v : ℕ) := valB (A (f v / 2)) (f v)
  refine ⟨B,?_⟩
  intro c hc
  obtain ⟨d,hd,len,h⟩ := mapC c hc
  obtain ⟨p,hp,q,hq,ne⟩ := hA d hd
  have eq (r : ℕ) (hr : r < (Cl.getD d []).length) :
      valB (B ((C.getD c []).getD r 0 / 2)) ((C.getD c []).getD r 0) =
      valB (A ((Cl.getD d []).getD r 0 / 2)) ((Cl.getD d []).getD r 0) := by
    rw [← h r hr]
    exact pullbit A _ _
  exact ⟨p,len.symm ▸ hp,q,len.symm ▸ hq,by rwa [eq p hp,eq q hq]⟩

end PEqualNP.Outside.L_lib_25820

theorem PEqualNP.Outside.L_lib_25820 : ∀ (Cl : List (List ℕ)),
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  (∀ c : ℕ, c < Cl.length → 0 < (Cl.getD c []).length) →
  ((¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < Cl.length → naeL Cl A c) ↔
   (∃ (Cp : List (List ℕ)) (f : ℕ → ℕ),
      (∀ c : ℕ, c < Cp.length → ∀ p : ℕ, p < (Cp.getD c []).length → (Cp.getD c []).getD p 0 / 2 < Cp.length) ∧
      (∀ v : ℕ, v < Cp.length → ∃ c : ℕ, c < Cp.length ∧ ∃ p : ℕ, p < (Cp.getD c []).length ∧ (Cp.getD c []).getD p 0 / 2 = v) ∧
      (¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < Cp.length → naeL Cp A c) ∧
      (∀ c : ℕ, c < Cp.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < Cp.length → d ≠ c → naeL Cp A d) ∧
      (∀ c : ℕ, c < Cp.length → ∃ d : ℕ, d < Cl.length ∧ (Cp.getD c []).length = (Cl.getD d []).length ∧
         ∀ p : ℕ, p < (Cl.getD d []).length →
           2 * (f ((Cp.getD c []).getD p 0 / 2) / 2) + (f ((Cp.getD c []).getD p 0 / 2) % 2 + (Cp.getD c []).getD p 0 % 2) % 2 =
             (Cl.getD d []).getD p 0))) := by
  intro Cl
  dsimp only
  intro nonem
  change (¬ ∃ A : ℕ → Bool, ∀ c, c < Cl.length → L_lib_25820.satRow (Cl.getD c []) A) ↔ L_lib_25820.witness Cl
  constructor
  · intro h
    apply L_lib_25820.pack
    apply L_lib_25820.obtain_result (fun d : Fin Cl.length => Cl.getD d.val []) (fun d => nonem d.val d.isLt)
    rintro ⟨B,hB⟩
    exact h ⟨B,fun c hc => (L_lib_25820.satRow_iff _ _).mpr (hB ⟨c,hc⟩)⟩
  · exact L_lib_25820.pull Cl
