import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2960_aux

abbrev Edge (v : ℕ) := {p : Fin v × Fin v // p.1 < p.2}

theorem isolate {m k v : ℕ} (hk : 2 ≤ k) (hm : k+2 ≤ m)
    (E : Finset (Edge v)) (L : Edge v → Finset (Fin m))
    (hc : ∀ p ∈ E, (L p).card = 2)
    (hin : ∀ p ∈ E, ∀ q ∈ E, L p = L q → p = q)
    (hcol : ∀ S : Finset (Fin m), S.card = k → ∃ bit : Fin v → Bool,
      ∀ p ∈ E, (bit p.val.1 = bit p.val.2 ↔ L p ⊆ S))
    (a b : Fin m) (hab : a ≠ b)
    (K := E.filter (fun p => a ∉ L p ∧ b ∉ L p))
    (hK : K = E.filter (fun p => a ∉ L p ∧ b ∉ L p) := by rfl)
    (p : Edge v) (hp : p ∈ K) :
    ∃ f : Fin v → ZMod 2, ∀ q ∈ K,
      f q.val.1 + f q.val.2 = if q = p then 1 else 0 := by
  classical
  subst K
  obtain ⟨hpE, hap, hbp⟩ := Finset.mem_filter.mp hp
  obtain ⟨i,j,hij,hl⟩ := Finset.card_eq_two.mp (hc p hpE)
  simp [hl] at hap hbp
  let U : Finset (Fin m) := {a,b,i,j}
  have hU : U.card ≤ 4 := by
    simp [U, Finset.card_insert_of_notMem, hab, hap.1, hap.2, hbp.1, hbp.2, hij]
  obtain ⟨T,hT,hcT⟩ := Finset.exists_subset_card_eq (s := Uᶜ) (n := k-2) (by
    rw [Finset.card_compl, Fintype.card_fin]; omega)
  have hn (x : Fin m) (hx : x ∈ U) : x ∉ T := fun h => Finset.mem_compl.mp (hT h) hx
  have prepare (x y : Fin m) (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y) :
      ∃ f : Fin v → ZMod 2, ∀ q ∈ E, f q.val.1 + f q.val.2 =
        if L q ⊆ insert x (insert y T) then 0 else 1 := by
    obtain ⟨c,hc'⟩ := hcol (insert x (insert y T)) (by
      simp [Finset.card_insert_of_notMem, hxy, hn x hx, hn y hy, hcT]; omega)
    refine ⟨fun z => if c z then 1 else 0, ?_⟩
    intro q hq
    simp only [← hc' q hq]
    cases c q.val.1 <;> cases c q.val.2 <;> decide
  obtain ⟨f,hf⟩ := prepare i j (by simp [U]) (by simp [U]) hij
  obtain ⟨g,hg⟩ := prepare i b (by simp [U]) (by simp [U]) (Ne.symm hbp.1)
  obtain ⟨h,hh⟩ := prepare a j (by simp [U]) (by simp [U]) hap.2
  obtain ⟨u,hu⟩ := prepare a b (by simp [U]) (by simp [U]) hab
  refine ⟨fun z => f z + g z + h z + u z, ?_⟩
  intro q hq
  obtain ⟨hqE,ha,hb⟩ := Finset.mem_filter.mp hq
  have drop (A : Finset (Fin m)) (x : Fin m) (hx : x ∉ L q) :
      L q ⊆ insert x A ↔ L q ⊆ A := by
    simp only [Finset.subset_iff, Finset.mem_insert]
    grind
  have switch (A : Finset (Fin m)) : insert i (insert b A) = insert b (insert i A) :=
    Finset.insert_comm ..
  dsimp only
  rw [show f q.val.1 + g q.val.1 + h q.val.1 + u q.val.1 +
    (f q.val.2 + g q.val.2 + h q.val.2 + u q.val.2) =
    (f q.val.1 + f q.val.2) + (g q.val.1 + g q.val.2) +
    (h q.val.1 + h q.val.2) + (u q.val.1 + u q.val.2) by abel]
  rw [hf q hqE, hg q hqE, hh q hqE, hu q hqE, switch]
  simp only [drop _ b hb, drop _ a ha]
  by_cases hqi : i ∈ L q
  · by_cases hqj : j ∈ L q
    · have eq : L p = L q := Finset.eq_of_subset_of_card_le (by simp [hl, Finset.insert_subset_iff,hqi,hqj])
          (by rw [hc q hqE,hc p hpE])
      have he := hin p hpE q hqE eq
      subst q
      have it := hn i (by simp [U])
      have jt := hn j (by simp [U])
      simp [hl,Finset.insert_subset_iff,hij,hij.symm,it,jt]; decide
    · rw [Finset.insert_comm i j]
      simp only [drop _ j hqj,
        ite_eq_right (show q ≠ p from fun e => hqj (by simp [e,hl]))]
      split <;> split <;> decide
  · simp only [drop _ i hqi, ite_eq_right (show q ≠ p from fun e => hqi (by simp [e,hl]))]
    split <;> split <;> decide

theorem rankBound {v : ℕ} (K : Finset (Edge v))
    (hK : ∀ p ∈ K, ∃ f : Fin v → ZMod 2, ∀ q ∈ K,
      f q.val.1 + f q.val.2 = if q = p then 1 else 0) : K.card ≤ v-1 := by
  classical
  by_cases he : K.Nonempty
  · obtain ⟨p,hp⟩ := he
    choose f hf using fun i : K => hK i.val i.property
    let vec : Option K → Fin v → ZMod 2 := fun o => o.elim (fun _ => 1) f
    have lin : LinearIndependent (ZMod 2) vec := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have ev (z : Fin v) : c none + ∑ i : K, c (some i) * f i z = 0 := by
        have hz := congrFun hc z
        simpa [Fintype.sum_option,Finset.sum_apply,Pi.smul_apply,vec,smul_eq_mul] using hz
      have cs (j : K) : c (some j) = 0 := by
        have hpair (i : K) : c (some i) * f i j.val.val.1 + c (some i) * f i j.val.val.2 =
            if j = i then c (some i) else 0 := by
          rw [← mul_add,hf i _ j.property]
          by_cases e : j = i
          · simp [e]
          · simp [e, show j.val ≠ i.val from fun h => e (Subtype.ext h)]
        have eq := congrArg₂ (· + ·) (ev j.val.val.1) (ev j.val.val.2)
        rw [add_add_add_comm, ← Finset.sum_add_distrib] at eq
        simpa [hpair, CharTwo.add_self_eq_zero] using eq
      intro i
      cases i with
      | none => simpa [cs] using ev p.val.1
      | some j => exact cs j
    have hb := lin.fintype_card_le_finrank
    simp at hb
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp he]

def inc {v : ℕ} (p : Edge v) (z : Fin v) := p.val.1 = z ∨ p.val.2 = z

def other {v : ℕ} (p : Edge v) (z : Fin v) := if p.val.1 = z then p.val.2 else p.val.1

theorem atEnds {v : ℕ} (p : Edge v) (z : Fin v) (hz : inc p z) :
    (z = p.val.1 ∧ other p z = p.val.2) ∨ (z = p.val.2 ∧ other p z = p.val.1) := by
  have h := ne_of_lt p.property
  rcases hz with e | e <;> subst z <;> simp_all [other]

theorem third (a b c d : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) : c = d := by omega

theorem names {m k v : ℕ} (hk : 4 ≤ k) (hm : k < m)
    (E : Finset (Edge v)) (L : Edge v → Finset (Fin m)) (ban : Fin v → Fin 3)
    (hc : ∀ p ∈ E, (L p).card = 2 ∧ ban p.val.1 ≠ ban p.val.2)
    (hin : ∀ p ∈ E, ∀ q ∈ E, L p = L q → p = q)
    (hcol : ∀ S : Finset (Fin m), S.card = k → ∃ col : Fin v → Fin 3,
      (∀ z, col z ≠ ban z) ∧ ∀ p ∈ E, (col p.val.1 = col p.val.2 ↔ L p ⊆ S)) :
    ∃ (side : Fin v → Bool) (name : Fin v → Fin m), ∀ p ∈ E,
      side p.val.1 ≠ side p.val.2 ∧
      (2 ≤ (E.filter (fun q => q.val.1 = p.val.1 ∨ q.val.2 = p.val.1)).card →
       2 ≤ (E.filter (fun q => q.val.1 = p.val.2 ∨ q.val.2 = p.val.2)).card →
        L p = {name p.val.1, name p.val.2}) := by
  classical
  have size (p q : Edge v) (hp : p ∈ E) (hq : q ∈ E) : (L p ∪ L q).card ≤ k := by
    have h := Finset.card_union_le (L p) (L q)
    rw [(hc p hp).1,(hc q hq).1] at h
    omega
  have adj (p : Edge v) (hp : p ∈ E) (z : Fin v) (hz : inc p z) : ban z ≠ ban (other p z) := by
    have h := (hc p hp).2
    rcases atEnds p z hz with ⟨e,f⟩ | ⟨e,f⟩ <;> rw [f,e] <;> first | exact h | exact Ne.symm h
  have same (c : Fin v → Fin 3) (p : Edge v) (z : Fin v) (hz : inc p z)
      (h : c p.val.1 = c p.val.2) : c z = c (other p z) := by
    rcases atEnds p z hz with ⟨e,f⟩ | ⟨e,f⟩ <;> rw [f,e] <;> first | exact h | exact h.symm
  have localEq (z : Fin v) (p q : Edge v) (hp : p ∈ E) (hq : q ∈ E)
      (hpz : inc p z) (hqz : inc q z) : ban (other p z) = ban (other q z) := by
    obtain ⟨S,hS,hkS⟩ := Finset.exists_superset_card_eq (size p q hp hq) (by simp; omega)
    obtain ⟨c,hb,he⟩ := hcol S hkS
    have ep := same c p z hpz ((he p hp).2 (Finset.Subset.trans Finset.subset_union_left hS))
    have eq := same c q z hqz ((he q hq).2 (Finset.Subset.trans Finset.subset_union_right hS))
    exact third (c z) (ban z) _ _ (hb z) (ep ▸ hb _) (eq ▸ hb _) (adj p hp z hpz) (adj q hq z hqz)
  let nb := fun z => if h : ∃ p ∈ E, inc p z then ban (other h.choose z) else 0
  have value (z : Fin v) (p : Edge v) (hp : p ∈ E) (hz : inc p z) : nb z = ban (other p z) := by
    have ex : ∃ q ∈ E, inc q z := ⟨p,hp,hz⟩
    simp only [nb,dite_eq_left ex]
    exact localEq z _ _ ex.choose_spec.1 hp ex.choose_spec.2 hz
  have left (p : Edge v) (hp : p ∈ E) : nb p.val.1 = ban p.val.2 := by
    simpa [other] using value _ p hp (Or.inl rfl)
  have right (p : Edge v) (hp : p ∈ E) : nb p.val.2 = ban p.val.1 := by
    simpa [other,ne_of_lt p.property] using value _ p hp (Or.inr rfl)
  let allHave := fun (z : Fin v) (x : Fin m) => ∀ q ∈ E, inc q z → x ∈ L q
  have cover (p : Edge v) (hp : p ∈ E) (x : Fin m) (hx : x ∈ L p) :
      allHave p.val.1 x ∨ allHave p.val.2 x := by
    by_contra! h
    obtain ⟨h1,h2⟩ := h
    simp only [allHave,not_forall] at h1 h2
    obtain ⟨q,hq,hqz,hxq⟩ := h1
    obtain ⟨r,hr,hrz,hxr⟩ := h2
    have hsub : L q ∪ L r ⊆ (Finset.univ.erase x) := by
      intro t ht
      rw [Finset.mem_erase]
      exact ⟨fun e => (by simp [e,hxq,hxr] at ht),Finset.mem_univ _⟩
    obtain ⟨S,hS,hsX,hkS⟩ := Finset.exists_subsuperset_card_eq hsub (size q r hq hr) (by simp; omega)
    obtain ⟨c,hb,he⟩ := hcol S hkS
    have active (t : Edge v) (ht : t ∈ E) (z : Fin v) (hz : inc t z) (hs : L t ⊆ S) :
        c z ≠ nb z := by
      rw [value z t ht hz,same c t z hz ((he t ht).2 hs)]
      exact hb _
    have hq' := active q hq _ hqz (Finset.Subset.trans Finset.subset_union_left hS)
    have hr' := active r hr _ hrz (Finset.Subset.trans Finset.subset_union_right hS)
    rw [left p hp] at hq'
    rw [right p hp] at hr'
    have ee := third (ban p.val.1) (ban p.val.2) (c p.val.1) (c p.val.2)
      (hc p hp).2 (Ne.symm (hb _)) (Ne.symm hr') (Ne.symm hq') (Ne.symm (hb _))
    exact (Finset.mem_erase.mp (hsX ((he p hp).1 ee hx))).1 rfl
  let name := fun z => if h : ∃ x, allHave z x then h.choose else (⟨0,by omega⟩ : Fin m)
  have unique (z : Fin v) (hz : 2 ≤ (E.filter fun q => q.val.1 = z ∨ q.val.2 = z).card)
      (x : Fin m) (hx : allHave z x) : x = name z := by
    have ex : ∃ y, allHave z y := ⟨x,hx⟩
    simp only [name,dite_eq_left ex]
    by_contra hn
    obtain ⟨p,hp,q,hq,hpq⟩ := Finset.one_lt_card.mp hz
    obtain ⟨hp,hpz⟩ := Finset.mem_filter.mp hp
    obtain ⟨hq,hqz⟩ := Finset.mem_filter.mp hq
    have eq (t : Edge v) (ht : t ∈ E) (hz' : inc t z) : ({x,ex.choose} : Finset _) = L t :=
      Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff,hx t ht hz',ex.choose_spec t ht hz'])
        (by simp [(hc t ht).1,hn])
    exact hpq (hin p hp q hq ((eq p hp hpz).symm.trans (eq q hq hqz)))
  refine ⟨fun z => decide (ban z < nb z),name,fun p hp => ⟨?_,?_⟩⟩
  · simp only [left p hp,right p hp]
    rcases lt_or_gt_of_ne (hc p hp).2 with h | h <;> simp [h,not_lt.mpr h.le]
  · intro hd he
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases cover p hp x hx with h | h
      · exact Finset.mem_insert.mpr (Or.inl (unique _ hd x h))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (unique _ he x h)))
    · rw [(hc p hp).1]
      have := Finset.card_insert_le (name p.val.1) {name p.val.2}
      simpa using this

def pair {m : ℕ} (i : Edge m) : Finset (Fin m) := {i.val.1,i.val.2}

theorem pairSize {m : ℕ} (i : Edge m) : (pair i).card = 2 := by simp [pair,ne_of_lt i.property]

theorem pairInj {m : ℕ} : Function.Injective (@pair m) := by
  intro i j h
  have ha : i.val.1 ∈ pair j := h ▸ (by simp [pair] : i.val.1 ∈ pair i)
  have hb : i.val.2 ∈ pair j := h ▸ (by simp [pair] : i.val.2 ∈ pair i)
  simp only [pair,Finset.mem_insert,Finset.mem_singleton] at ha hb
  apply Subtype.ext
  apply Prod.ext <;> have hi := i.property <;> have hj := j.property <;> omega

theorem realizePair {m : ℕ} {i j : Fin m} (h : i ≠ j) :
    ∃ e : Edge m, pair e = {i,j} := by
  rcases lt_or_gt_of_ne h with h | h
  · exact ⟨⟨(i,j),h⟩,rfl⟩
  · exact ⟨⟨(j,i),h⟩,Finset.pair_comm ..⟩

theorem countPairs {m : ℕ} (T : Finset (Fin m)) :
    (Finset.univ.filter (fun i : Edge m => pair i ⊆ T)).card = T.card.choose 2 := by
  classical
  rw [← Finset.card_powersetCard, ← Finset.card_image_of_injective _ pairInj]
  congr 1
  ext s
  simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_powersetCard]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨hi,pairSize i⟩
  · rintro ⟨hs,hc⟩
    obtain ⟨i,j,hn,e⟩ := Finset.card_eq_two.mp hc
    obtain ⟨p,hp⟩ := realizePair hn
    exact ⟨p,hp.trans e.symm ▸ hs,hp.trans e.symm⟩

theorem contained {m : ℕ} (S T : Finset (Fin m)) (hs : 2 ≤ S.card)
    (h : ∀ e : Edge m, pair e ⊆ S → pair e ⊆ T) : S ⊆ T := by
  intro x hx
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp hs
  obtain ⟨y,hy,hxy⟩ : ∃ y ∈ S, x ≠ y := by
    by_cases e : x = a
    · exact ⟨b,hb,e ▸ hab⟩
    · exact ⟨a,ha,e⟩
  obtain ⟨p,hp⟩ := realizePair hxy
  exact h p (by simp [hp,Finset.insert_subset_iff,hx,hy]) (by simp [hp])

theorem exactColors {m k v : ℕ} (hk : 2 ≤ k)
    (site : Edge m → Finset (Edge v)) (ok : (Fin v → Fin 3) → Prop)
    (sound : ∀ X : Finset (Edge m),
      (∃ c : Fin v → Fin 3, ok c ∧ ∀ i, i ∉ X → ∀ p ∈ site i, c p.val.1 ≠ c p.val.2) →
      ∃ T : Finset (Fin m), T.card = k ∧ ∀ i : Edge m, i.val.1 ∈ T → i.val.2 ∈ T → i ∈ X)
    (S : Finset (Fin m)) (hS : S.card = k) (c : Fin v → Fin 3) (hc : ok c)
    (hw : ∀ i : Edge m, ¬ (i.val.1 ∈ S ∧ i.val.2 ∈ S) → ∀ p ∈ site i, c p.val.1 ≠ c p.val.2) :
    ∀ i : Edge m, (∃ p ∈ site i, c p.val.1 = c p.val.2) ↔ pair i ⊆ S := by
  classical
  let X := Finset.univ.filter (fun i => ∃ p ∈ site i, c p.val.1 = c p.val.2)
  have mem (i : Edge m) : i ∈ X ↔ ∃ p ∈ site i, c p.val.1 = c p.val.2 := by simp [X]
  obtain ⟨T,hT,ht⟩ := sound X ⟨c,hc,fun i hi p hp ep => hi ((mem i).2 ⟨p,hp,ep⟩)⟩
  have sub (i : Edge m) (hi : i ∈ X) : pair i ⊆ S := by
    obtain ⟨p,hp,he⟩ := (mem i).1 hi
    by_contra h
    apply hw i (by simpa [pair,Finset.insert_subset_iff] using h) p hp he
  have le : T ⊆ S := contained T S (by omega) (by
    intro e he
    exact sub e (ht e (he (by simp [pair])) (he (by simp [pair]))))
  have eq := Finset.eq_of_subset_of_card_le le (by omega)
  subst T
  intro i
  exact ⟨fun h => sub i ((mem i).2 h),fun h => (mem i).1 (ht i (h (by simp [pair])) (h (by simp [pair])))⟩

theorem leafBound {v : ℕ} (D : Finset (Edge v)) :
    (D.filter (fun p => (D.filter (fun q => q.val.1 = p.val.1 ∨ q.val.2 = p.val.1)).card ≤ 1 ∨
      (D.filter (fun q => q.val.1 = p.val.2 ∨ q.val.2 = p.val.2)).card ≤ 1)).card ≤ v := by
  classical
  let deg := fun z : Fin v => (D.filter fun q => q.val.1 = z ∨ q.val.2 = z).card
  let F := D.filter fun p => deg p.val.1 ≤ 1 ∨ deg p.val.2 ≤ 1
  let tip := fun p : F => if deg p.val.val.1 ≤ 1 then p.val.val.1 else p.val.val.2
  have low (p : F) : deg (tip p) ≤ 1 := by
    have h := (Finset.mem_filter.mp p.property).2
    dsimp [tip]
    split <;> tauto
  have inc' (p : F) : p.val ∈ D.filter (fun q => q.val.1 = tip p ∨ q.val.2 = tip p) := by
    refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp p.property).1,?_⟩
    dsimp [tip]
    split <;> simp
  have inj : Function.Injective tip := by
    intro p q e
    apply Subtype.ext
    exact Finset.card_le_one.mp (low p) _ (inc' p) _ (e ▸ inc' q)
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective tip inj

theorem smallSide {v : ℕ} (s : Fin v → Bool) :
    ∃ b : Bool, (Finset.univ.filter (fun z => s z = b)).card ≤ v/2 := by
  classical
  let T := Finset.univ.filter (fun z => s z = true)
  by_cases h : T.card ≤ v/2
  · exact ⟨true,h⟩
  · refine ⟨false,?_⟩
    have e : Finset.univ.filter (fun z => s z = false) = Tᶜ := by ext z; simp [T]
    rw [e,Finset.card_compl,Fintype.card_fin]
    omega

theorem encode (a x y : Fin 3) (hx : x ≠ a) (hy : y ≠ a) :
    (decide (x = a+1) = decide (y = a+1)) ↔ x = y := by
  revert a x y
  decide

end PEqualNP.Outside.L_lib_2960_aux

theorem PEqualNP.Outside.L_lib_2960 :
∀ m k v : ℕ, 4 ≤ k → k+2 ≤ m →
  let K := {ij : Fin m × Fin m // ij.1 < ij.2}
  let P := {ab : Fin v × Fin v // ab.1 < ab.2}
  ∀ (site : K → Finset P) (ok : (Fin v → Fin 3) → Prop),
    (∀ i j : K, i ≠ j → Disjoint (site i) (site j)) →
    (∀ X : Finset K,
      (∃ col : Fin v → Fin 3, ok col ∧ ∀ i : K, i ∉ X →
        ∀ p ∈ site i, col p.val.1 ≠ col p.val.2) ↔
      ∃ S : Finset (Fin m), S.card = k ∧
        ∀ i : K, i.val.1 ∈ S → i.val.2 ∈ S → i ∈ X) →
    ∀ (B : Finset (Fin v)) (forbidden : Fin v → Fin 3),
    (∀ S : Finset (Fin m), S.card = k → ∃ col : Fin v → Fin 3,
      ok col ∧ (∀ z ∉ B, col z ≠ forbidden z) ∧
      ∀ i : K, ¬ (i.val.1 ∈ S ∧ i.val.2 ∈ S) →
        ∀ p ∈ site i, col p.val.1 ≠ col p.val.2) →
    let repeated := (Finset.univ : Finset K).filter (fun i => 2 ≤ (site i).card)
    let exposed := (Finset.univ : Finset K).filter (fun i => (site i).card = 1 ∧
      ∃ p ∈ site i, p.val.1 ∈ B ∨ p.val.2 ∈ B)
    (m-v/2-2).choose 2 ≤ repeated.card + exposed.card + 2*v := by
  classical
  intro m k v hk hm K P site ok hd hs B ban hw repeated exposed
  let pair := @L_lib_2960_aux.pair m
  have witness (S : Finset (Fin m)) (hS : S.card = k) :
      ∃ c : Fin v → Fin 3, (∀ z, c z ≠ ban z) ∧
        ∀ i : K, ∀ p : P, site i = {p} → p.val.1 ∉ B → p.val.2 ∉ B →
          (c p.val.1 = c p.val.2 ↔ pair i ⊆ S) := by
    obtain ⟨c,hc,hb,he⟩ := hw S hS
    have eq := L_lib_2960_aux.exactColors (by omega : 2 ≤ k) site ok (fun X => (hs X).1) S hS c hc he
    refine ⟨fun z => if z ∈ B then ban z + 1 else c z, ?_, ?_⟩
    · intro z
      dsimp only
      split
      · generalize ban z = a
        revert a
        decide
      · exact hb z ‹_›
    · intro i p h hp hq
      simpa [h,hp,hq] using eq i
  have nonempty (i : K) : (site i).Nonempty := by
    obtain ⟨S,hS,hkS⟩ := Finset.exists_superset_card_eq (s := pair i)
      (show (pair i).card ≤ k by rw [L_lib_2960_aux.pairSize]; omega) (by simp; omega)
    obtain ⟨c,hc,_,he⟩ := hw S hkS
    obtain ⟨p,hp,_⟩ := (L_lib_2960_aux.exactColors (by omega : 2 ≤ k) site ok (fun X => (hs X).1) S hkS c hc he i).2 hS
    exact ⟨p,hp⟩
  let a : Fin m := ⟨0,by omega⟩
  let b : Fin m := ⟨1,by omega⟩
  have hab : a < b := by change 0 < 1; decide
  let key := fun p : P => if h : ∃ i : K, site i = {p} then h.choose else (⟨(a,b),hab⟩ : K)
  have keyEq (i : K) (p : P) (hp : site i = {p}) : key p = i := by
    have ex : ∃ j : K, site j = {p} := ⟨i,hp⟩
    simp only [key,dite_eq_left ex]
    by_contra hn
    exact Finset.disjoint_left.mp (hd _ _ hn) (by simp [ex.choose_spec] : p ∈ site ex.choose) (by simp [hp])
  let C := Finset.univ.filter (fun p : P => site (key p) = {p} ∧ p.val.1 ∉ B ∧ p.val.2 ∉ B)
  let A := C.filter (fun p => ban p.val.1 = ban p.val.2)
  let D := C.filter (fun p => ban p.val.1 ≠ ban p.val.2)
  let L := fun p => pair (key p)
  have clean (p : P) (hp : p ∈ C) := (Finset.mem_filter.mp hp).2
  have inj (p : P) (hp : p ∈ C) (q : P) (hq : q ∈ C) (eq : L p = L q) : p = q := by
    have e := L_lib_2960_aux.pairInj eq
    have h := (clean p hp).1
    rw [e,(clean q hq).1] at h
    simpa using h.symm
  have col (S : Finset (Fin m)) (hS : S.card = k) :
      ∃ c : Fin v → Fin 3, (∀ z, c z ≠ ban z) ∧ ∀ p ∈ C, (c p.val.1 = c p.val.2 ↔ L p ⊆ S) := by
    obtain ⟨c,hb,hc⟩ := witness S hS
    exact ⟨c,hb,fun p hp => hc _ _ (clean p hp).1 (clean p hp).2.1 (clean p hp).2.2⟩
  obtain ⟨side,name,hname⟩ := L_lib_2960_aux.names hk (by omega : k < m) D L ban
    (fun p hp => ⟨L_lib_2960_aux.pairSize _,(Finset.mem_filter.mp hp).2⟩)
    (fun p hp q hq => inj p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1) (by
      intro S hS
      obtain ⟨c,hb,hc⟩ := col S hS
      exact ⟨c,hb,fun p hp => hc p (Finset.mem_filter.mp hp).1⟩)
  let G := A.filter (fun p => a ∉ L p ∧ b ∉ L p)
  have hG : G.card ≤ v-1 := by
    apply L_lib_2960_aux.rankBound
    apply L_lib_2960_aux.isolate (by omega : 2 ≤ k) hm A L (fun p _ => L_lib_2960_aux.pairSize _)
      (fun p hp q hq => inj p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1) _ a b hab.ne G rfl
    intro S hS
    obtain ⟨c,hb,hc⟩ := col S hS
    refine ⟨fun z => decide (c z = ban z + 1),fun p hp => ?_⟩
    obtain ⟨hpC,he⟩ := Finset.mem_filter.mp hp
    dsimp only
    rw [he]
    exact (L_lib_2960_aux.encode _ _ _ (he ▸ hb _) (hb _)).trans (hc p hpC)
  let deg := fun z : Fin v => (D.filter fun q => q.val.1 = z ∨ q.val.2 = z).card
  let F := D.filter fun p => deg p.val.1 ≤ 1 ∨ deg p.val.2 ≤ 1
  have hF : F.card ≤ v := L_lib_2960_aux.leafBound D
  obtain ⟨s,hsmall⟩ := L_lib_2960_aux.smallSide side
  let N := (Finset.univ.filter (fun z => side z = s)).image name
  have hN : N.card ≤ v/2 := Finset.card_image_le.trans hsmall
  let T := (insert a (insert b N))ᶜ
  have hT : m-v/2-2 ≤ T.card := by
    dsimp [T]
    rw [Finset.card_compl,Fintype.card_fin]
    have := Finset.card_insert_le a (insert b N)
    have := Finset.card_insert_le b N
    omega
  let inputs := Finset.univ.filter (fun i : K => pair i ⊆ T)
  have sub : inputs ⊆ ((repeated ∪ exposed) ∪ G.image key) ∪ F.image key := by
    intro i hi
    have it : pair i ⊆ T := (Finset.mem_filter.mp hi).2
    by_cases hr : 2 ≤ (site i).card
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩)))
    have pos := (nonempty i).card_pos
    have one : (site i).card = 1 := by omega
    obtain ⟨p,hp⟩ := Finset.card_eq_one.mp one
    have eq := keyEq i p hp
    by_cases bad : p.val.1 ∈ B ∨ p.val.2 ∈ B
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,one,p,by simp [hp],bad⟩)))
    have pc : p ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [eq]; exact ⟨hp,not_or.mp bad⟩⟩
    have lt' : L p ⊆ T := by simpa only [L,eq] using it
    have avoid (x : Fin m) (hx : x ∈ L p) : x ≠ a ∧ x ≠ b ∧ x ∉ N := by
      simpa [T,not_or] using lt' hx
    by_cases same : ban p.val.1 = ban p.val.2
    · have pg : p ∈ G := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨pc,same⟩,
          fun h => (avoid a h).1 rfl,fun h => (avoid b h).2.1 rfl⟩
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p,pg,eq⟩))
    have pd : p ∈ D := Finset.mem_filter.mpr ⟨pc,same⟩
    have pf : p ∈ F := by
      apply Finset.mem_filter.mpr
      refine ⟨pd,?_⟩
      by_contra! heavy
      obtain ⟨hsd,hnm⟩ := hname p pd
      have hn := hnm (by exact heavy.1) (by exact heavy.2)
      have hit (z : Fin v) (hz : side z = s) (hmem : name z ∈ L p) : False :=
        (avoid _ hmem).2.2 (Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩,rfl⟩)
      have split : side p.val.1 = s ∨ side p.val.2 = s := by
        revert hsd
        generalize side p.val.1 = x
        generalize side p.val.2 = y
        cases x <;> cases y <;> cases s <;> decide
      rcases split with h | h
      · exact hit _ h (by simp [hn])
      · exact hit _ h (by simp [hn])
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p,pf,eq⟩)
  have count := L_lib_2960_aux.countPairs T
  change inputs.card = _ at count
  have e₁ := Finset.card_le_card sub
  have e₂ := Finset.card_union_le ((repeated ∪ exposed) ∪ G.image key) (F.image key)
  have e₃ := Finset.card_union_le (repeated ∪ exposed) (G.image key)
  have e₄ := Finset.card_union_le repeated exposed
  have e₅ : (G.image key).card ≤ G.card := Finset.card_image_le
  have e₆ : (F.image key).card ≤ F.card := Finset.card_image_le
  have := Nat.choose_le_choose 2 hT
  omega
