import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25509

def Line (n : ℕ) := (Fin n → Fin n → Bool) ×
  {p : Fin n → Fin n // ∀ u, p (p u) = p u}

variable {n : ℕ}

def tab (z : Line n) := z.1
def part (z : Line n) := z.2.val

def edge (z : Line n) (a b : Fin n) : Line n :=
  (fun u v => if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then true else tab z u v, z.2)

def merge (z : Line n) (a b : Fin n) : Line n :=
  (tab z, ⟨fun u => if part z u = part z b then part z a else part z u, by
    have hi : ∀ u, part z (part z u) = part z u := z.2.property
    intro u
    by_cases h : part z u = part z b <;> simp [h, hi]⟩)

def Base (z : Line n) : Prop :=
  ∃ f : Fin 4 → Fin n, ∀ x y, x ≠ y →
    ∃ u v, part z u = f x ∧ part z v = f y ∧ tab z u v = true

def Reason (F : ℕ → Line n) (i : ℕ) (z : Line n) : Prop :=
  Base z ∨ ∃ j k, j < i ∧ k < i ∧ ∃ a b, F j = edge z a b ∧ F k = merge z a b

def Der (N : ℕ) (z : Line n) : Prop :=
  ∃ l : ℕ, ∃ F : ℕ → Line n, 0 < l ∧ l ≤ N ∧ F (l-1) = z ∧
    ∀ i, i < l → Reason F i (F i)

theorem mono {z : Line n} {N M : ℕ} (h : Der N z) (hle : N ≤ M) : Der M z := by
  obtain ⟨l,F,hp,hb,he,hv⟩ := h
  exact ⟨l,F,hp,hb.trans hle,he,hv⟩

theorem singleton {z : Line n} (h : Base z) : Der 1 z :=
  ⟨1,fun _ => z,by decide,le_rfl,rfl,fun _ _ => Or.inl h⟩

theorem relocate {F K : ℕ → Line n} {i m : ℕ} {z : Line n}
    (e : ℕ → ℕ) (he : ∀ j, j < i → e j < m ∧ K (e j) = F j)
    (h : Reason F i z) : Reason K m z := by
  rcases h with hb | ⟨j,k,hj,hk,a,b,h₁,h₂⟩
  · exact Or.inl hb
  · exact Or.inr ⟨e j,e k,(he j hj).1,(he k hk).1,a,b,
      (he j hj).2.trans h₁,(he k hk).2.trans h₂⟩

theorem splitDer {z : Line n} {a b : Fin n} {M N : ℕ}
    (h₁ : Der M (edge z a b)) (h₂ : Der N (merge z a b)) : Der (M+N+1) z := by
  obtain ⟨l,F,hl,hlM,hF,vF⟩ := h₁
  obtain ⟨s,G,hs,hsN,hG,vG⟩ := h₂
  let K : ℕ → Line n := fun i =>
    if i < l then F i else if i < l+s then G (i-l) else z
  have leftEq (i) (hi : i < l) : K i = F i := by simp [K, hi]
  have rightEq (i) (hi : i < s) : K (l+i) = G i := by
    simp [K, Nat.not_lt.mpr (Nat.le_add_right l i), hi]
  have lastEq : K (l+s) = z := by simp [K, Nat.not_lt.mpr (Nat.le_add_right l s)]
  refine ⟨l+s+1,K,by omega,by omega,by simpa using lastEq,?_⟩
  intro i hi
  by_cases hleft : i < l
  · rw [leftEq i hleft]
    exact relocate id (fun j hj => ⟨hj,leftEq j (hj.trans hleft)⟩) (vF i hleft)
  by_cases hright : i < l+s
  · have he : i = l+(i-l) := by omega
    have hlt : i-l < s := by omega
    have hk : K i = G (i-l) := (congrArg K he).trans (rightEq (i-l) hlt)
    rw [hk]
    apply relocate (fun j => l+j) _ (vG _ hlt)
    intro j hj
    exact ⟨by omega,rightEq j (hj.trans hlt)⟩
  · have hi' : i = l+s := by omega
    subst i
    rw [lastEq]
    exact Or.inr ⟨l-1,l+(s-1),by omega,by omega,a,b,
      (leftEq _ (by omega)).trans hF,(rightEq _ (by omega)).trans hG⟩

def Ext (A : Fin n → Fin n → Bool) (z : Line n) : Prop :=
  ∀ u v, A u v = true → tab z u v = true

theorem keeps (z : Line n) (a b u v : Fin n) (h : tab z u v = true) :
    tab (edge z a b) u v = true := by simp [edge,tab] at h ⊢; simp [h]

def Both (z : Line n) (u v : Fin n) : Prop := tab z u v = true ∧ tab z v u = true

theorem bothNew (z : Line n) (a x : Fin n) : Both (edge z a x) x a := by
  simp [Both,edge,tab]

def Clique {t : ℕ} (z : Line n) (r : Fin t → Fin n) : Prop :=
  ∀ i j, i ≠ j → tab z (r i) (r j) = true

def Assigned {t : ℕ} (S : Finset (Fin n)) (z : Line n) (r : Fin t → Fin n) : Prop :=
  ∀ u, u ∉ S → ∃ i, part z u = part z (r i)

theorem cliqueCons {t : ℕ} {z : Line n} {r : Fin t → Fin n} {x : Fin n}
    (h : Clique z r) (hx : ∀ i, Both z x (r i)) : Clique z (Fin.cases x r) := by
  intro i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
  · intro hn; exact (hn rfl).elim
  · intro _; exact (hx j').1
  · intro _; exact (hx i').2
  · intro hn; exact h i' j' (fun e => hn (congrArg Fin.succ e))

theorem baseFour {z : Line n} {r : Fin 4 → Fin n} (h : Clique z r) : Base z := by
  exact ⟨fun i => part z (r i),fun i j hij => ⟨r i,r j,rfl,rfl,h i j hij⟩⟩

theorem leaf {A : Fin n → Fin n → Bool}
    (bad : ¬ ∃ col : Fin n → Fin 3, ∀ u v, A u v = true → col u ≠ col v)
    {t : ℕ} (ht : t ≤ 3) {r : Fin t → Fin n} {z : Line n}
    (hz : Ext A z) (ha : Assigned ∅ z r) : Base z := by
  classical
  have cover (u : Fin n) := ha u (by simp)
  let idx (u : Fin n) := Classical.choose (cover u)
  have same (u : Fin n) : part z u = part z (r (idx u)) := Classical.choose_spec (cover u)
  by_contra hn
  apply bad
  refine ⟨fun u => Fin.castLE ht (idx u),?_⟩
  intro u v huv he
  have hij : idx u = idx v := Fin.ext (congrArg (fun q : Fin 3 => q.val) he)
  have hp : part z u = part z v := (same u).trans ((congrArg (fun i => part z (r i)) hij).trans (same v).symm)
  exact hn ⟨fun _ => part z u,fun _ _ _ => ⟨u,v,rfl,hp.symm,hz u v huv⟩⟩

theorem mergePair (q : Line n) (a x : Fin n) :
    part (merge q a x) x = part (merge q a x) a := by
  by_cases h : part q a = part q x <;> simp [merge, part] at h ⊢ <;> simp [h]

theorem mergeEq (q : Line n) (a x u v : Fin n) (h : part q u = part q v) :
    part (merge q a x) u = part (merge q a x) v := by
  change (if part q u = part q x then part q a else part q u) =
    (if part q v = part q x then part q a else part q v)
  rw [h]

theorem grow {A : Fin n → Fin n → Bool}
    (bad : ¬ ∃ col : Fin n → Fin 3, ∀ u v, A u v = true → col u ≠ col v)
    (S : Finset (Fin n)) :
    ∀ {t : ℕ} (r : Fin t → Fin n) (z : Line n), t ≤ 3 →
      Ext A z → Clique z r → Assigned S z r → Der (3^(S.card+1)-2) z := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro t r z ht hz _ ha
    simpa using singleton (leaf bad ht hz ha)
  | @insert x S hx ih =>
    intro t r z ht hz hc ha
    let B := 3^(S.card+1)-2
    let L := if t = 3 then 1 else B
    have joined (q : Line n) (hq : Ext A q) (cq : Clique q r)
        (aq : Assigned (insert x S) q r) (i : Fin t) : Der B (merge q (r i) x) := by
      apply ih r (merge q (r i) x) ht hq cq
      intro u hu
      by_cases e : u = x
      · subst u
        exact ⟨i,mergePair q (r i) x⟩
      · obtain ⟨k,hk⟩ := aq u (by simp [e,hu])
        exact ⟨k,mergeEq q (r i) x u (r k) hk⟩
    have finish (q : Line n) (hq : Ext A q) (cq : Clique q r)
        (aq : Assigned (insert x S) q r) (allJoined : ∀ i, Both q x (r i)) :
        Der L q := by
      have cl := cliqueCons cq allJoined
      by_cases e : t = 3
      · subst t
        simpa [L] using singleton (baseFour cl)
      · have hlt : t+1 ≤ 3 := by omega
        have cover : Assigned S q (Fin.cases x r) := by
          intro u hu
          by_cases ex : u = x
          · subst u
            exact ⟨0,rfl⟩
          · obtain ⟨i,hi⟩ := aq u (by simp [ex,hu])
            exact ⟨i.succ,hi⟩
        simpa [L,e,B] using ih (Fin.cases x r) q hlt hq cl cover
    have walk (j : ℕ) : j ≤ t → ∀ q : Line n, Ext A q → Clique q r →
        Assigned (insert x S) q r → (∀ i : Fin t, j ≤ i.val → Both q x (r i)) →
        Der (j*(B+1)+L) q := by
      induction j with
      | zero =>
        intro _ q hq cq aq htail
        simpa using finish q hq cq aq (fun i => htail i (Nat.zero_le _))
      | succ j inner =>
        intro hj q hq cq aq htail
        let k : Fin t := ⟨j,by omega⟩
        let q' := edge q (r k) x
        have eh : Ext A q' := fun u v h => keeps q _ _ u v (hq u v h)
        have ec : Clique q' r := fun i h ne => keeps q _ _ _ _ (cq i h ne)
        have tail' (i : Fin t) (hi : j ≤ i.val) : Both q' x (r i) := by
          by_cases h : i.val = j
          · have e : i = k := Fin.ext h
            subst i
            exact bothNew q (r k) x
          · obtain ⟨h₁,h₂⟩ := htail i (by omega)
            exact ⟨keeps q _ _ _ _ h₁,keeps q _ _ _ _ h₂⟩
        have d₁ := inner (by omega) q' eh ec aq tail'
        have d₂ := joined q hq cq aq k
        exact mono (splitDer d₁ d₂) (by rw [Nat.succ_mul]; omega)
    have d := walk t le_rfl z hz hc ha (fun i h => (Nat.not_le_of_gt i.isLt h).elim)
    apply mono d
    rw [Finset.card_insert_of_notMem hx, pow_succ (3 : ℕ) (S.card+1)]
    have hb : 3 ≤ 3^(S.card+1) := by
      rw [pow_succ]
      have : 0 < (3 : ℕ)^S.card := pow_pos (by decide) _
      omega
    by_cases e : t = 3
    · simp only [L,e,↓reduceIte,B]
      omega
    · have small : t ≤ 2 := by omega
      have hmul := Nat.mul_le_mul_right (B+1) small
      simp only [L,e,↓reduceIte]
      dsimp only [B] at *
      omega

theorem start (n : ℕ) (A : Fin n → Fin n → Bool)
    (bad : ¬ ∃ col : Fin n → Fin 3, ∀ u v, A u v = true → col u ≠ col v) :
    Der (3^n) (⟨A,⟨id,fun _ => rfl⟩⟩ : Line n) := by
  classical
  cases n with
  | zero => exact (bad ⟨fun u => u.elim0,fun u => u.elim0⟩).elim
  | succ m =>
    let z : Line (m+1) := ⟨A,⟨id,fun _ => rfl⟩⟩
    let x : Fin (m+1) := 0
    let S := Finset.univ.erase x
    let r : Fin 1 → Fin (m+1) := fun _ => x
    have hc : Clique z r := fun i j h => (h (Subsingleton.elim i j)).elim
    have ha : Assigned S z r := by
      intro u hu
      have he : u = x := by simpa [S] using hu
      exact ⟨0,congrArg (part z) he⟩
    have d := grow bad S r z (by decide) (fun _ _ h => h) hc ha
    have card : S.card = m := by simp [S,Finset.card_erase_of_mem]
    exact mono d (by rw [card]; exact Nat.sub_le _ _)

end PEqualNP.Outside.L_lib_25509

theorem PEqualNP.Outside.L_lib_25509 : ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
  (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
  (¬ ∃ col : Fin n → Fin 3, ∀ u v, adj u v = true → col u ≠ col v) →
  ∃ (len : ℕ) (D : ℕ → Fin n → Fin n → Bool) (p : ℕ → Fin n → Fin n),
    0 < len ∧ len ≤ 3 ^ n ∧ (∀ (i : ℕ) (u : Fin n), p i (p i u) = p i u) ∧
    D (len - 1) = adj ∧ p (len - 1) = (fun u => u) ∧
    (∀ i, i < len →
      ((∃ f : Fin 4 → Fin n, ∀ x y, x ≠ y → ∃ u v : Fin n, p i u = f x ∧ p i v = f y ∧ D i u v = true) ∨
        (∃ i1 i2 : ℕ, i1 < i ∧ i2 < i ∧ ∃ a b : Fin n,
          p i1 = p i ∧
          D i1 = (fun u v => if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then true else D i u v) ∧
          D i2 = D i ∧
          p i2 = (fun u => if p i u = p i b then p i a else p i u)))) := by
  intro n adj _ _ bad
  obtain ⟨l,F,hp,hb,he,hv⟩ := L_lib_25509.start n adj bad
  refine ⟨l,fun i => L_lib_25509.tab (F i),fun i => L_lib_25509.part (F i),
    hp,hb,fun i => (F i).2.property,congrArg L_lib_25509.tab he,
    congrArg L_lib_25509.part he,?_⟩
  intro i hi
  rcases hv i hi with h | ⟨j,k,hj,hk,a,b,h₁,h₂⟩
  · exact Or.inl h
  · have hp₁ := congrArg L_lib_25509.part h₁
    have hd₂ := congrArg L_lib_25509.tab h₂
    exact Or.inr ⟨j,k,hj,hk,a,b,hp₁,
      congrArg L_lib_25509.tab h₁,hd₂,
      congrArg L_lib_25509.part h₂⟩
