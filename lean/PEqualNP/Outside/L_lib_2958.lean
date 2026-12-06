import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2958_aux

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

theorem oddDegree {v : ℕ} (F : Finset (Edge v)) (p : Edge v) (hp : p ∈ F)
    (f : Fin v → ZMod 2)
    (hf : ∀ q ∈ F, f q.val.1 + f q.val.2 = if q = p then 1 else 0) :
    ∃ z : Fin v, ((F.filter (fun q => q.val.1 = z ∨ q.val.2 = z)).card % 2) = 1 := by
  classical
  by_contra! h
  have h0 (z : Fin v) : ((F.filter (fun q => q.val.1 = z ∨ q.val.2 = z)).card : ZMod 2) = 0 := by
    apply (ZMod.natCast_eq_zero_iff ..).2
    specialize h z
    omega
  have hsum (q : Edge v) : (∑ z : Fin v, if q.val.1 = z ∨ q.val.2 = z then f z else 0) =
      f q.val.1 + f q.val.2 := by
    have ht (z : Fin v) : (if q.val.1 = z ∨ q.val.2 = z then f z else 0) =
        (if q.val.1 = z then f z else 0) + (if q.val.2 = z then f z else 0) := by
      have hn := ne_of_lt q.property
      split_ifs <;> simp_all
    simp [ht,Finset.sum_add_distrib]
  have h1 : (∑ q ∈ F, (f q.val.1 + f q.val.2)) = 1 := by
    calc
      _ = ∑ q ∈ F, (if q = p then 1 else 0) := Finset.sum_congr rfl hf
      _ = _ := by simp [hp]
  simp_rw [← hsum] at h1
  rw [Finset.sum_comm] at h1
  have hvan (z : Fin v) : (∑ q ∈ F, if q.val.1 = z ∨ q.val.2 = z then f z else 0) = 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, h0, zero_mul]
  simp [hvan] at h1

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

theorem ordered {m : ℕ} (S : Finset (Fin m)) :
    (∑ a : Fin m, ∑ b : Fin m, if a ≠ b ∧ a ∈ S ∧ b ∈ S then 1 else 0) =
      S.card * (S.card-1) := by
  classical
  have row (a : Fin m) : (∑ b : Fin m, if a ≠ b ∧ a ∈ S ∧ b ∈ S then 1 else 0) =
      if a ∈ S then S.card - 1 else 0 := by
    by_cases ha : a ∈ S
    · have eq : Finset.univ.filter (fun b => a ≠ b ∧ a ∈ S ∧ b ∈ S) = S.erase a := by
        ext b
        simp [ha, ne_comm]
      rw [← Finset.card_filter,eq,Finset.card_erase_of_mem ha,ite_eq_left ha]
    · simp [ha]
  simp_rw [row]
  rw [← Finset.sum_filter]
  simp

end PEqualNP.Outside.L_lib_2958_aux

theorem PEqualNP.Outside.L_lib_2958 :
∀ m k v : ℕ, 2 ≤ k → k+2 ≤ m →
  let P := {ab : Fin v × Fin v // ab.1 < ab.2}
  ∀ (E : Finset P) (L : P → Finset (Fin m)),
    (∀ p ∈ E, (L p).card = 2) →
    (∀ p ∈ E, ∀ q ∈ E, L p = L q → p = q) →
    (∀ S : Finset (Fin m), S.card = k → ∃ bit : Fin v → Bool,
      ∀ p ∈ E, (bit p.val.1 = bit p.val.2 ↔ L p ⊆ S)) →
    (∀ a b : Fin m, a ≠ b →
      let kept := E.filter (fun p => a ∉ L p ∧ b ∉ L p)
      ∀ F ⊆ kept, F.Nonempty → ∃ z : Fin v,
        ((F.filter (fun p => p.val.1 = z ∨ p.val.2 = z)).card % 2) = 1) ∧
    (m-2)*(m-3)*E.card ≤ m*(m-1)*(v-1) := by
  classical
  intro m k v hk hm P E L hc hin hcol
  let K := fun a b : Fin m => E.filter (fun p => a ∉ L p ∧ b ∉ L p)
  have iso (a b : Fin m) (hab : a ≠ b) := L_lib_2958_aux.isolate hk hm E L hc hin hcol a b hab (K a b) rfl
  constructor
  · intro a b hab kept F hF hn
    obtain ⟨p,hp⟩ := hn
    obtain ⟨f,hf⟩ := iso a b hab p (hF hp)
    exact L_lib_2958_aux.oddDegree F p hp f fun q hq => hf q (hF hq)
  · let w := fun (p : P) (a b : Fin m) => if a ≠ b ∧ a ∈ (L p)ᶜ ∧ b ∈ (L p)ᶜ then 1 else 0
    have per (p : P) (hp : p ∈ E) : (∑ a, ∑ b, w p a b) = (m-2)*(m-3) := by
      rw [L_lib_2958_aux.ordered (L p)ᶜ,Finset.card_compl,hc p hp,Fintype.card_fin]
      rfl
    have bound (a b : Fin m) : (∑ p ∈ E, w p a b) ≤
        (if a ≠ b ∧ a ∈ (Finset.univ : Finset (Fin m)) ∧ b ∈ Finset.univ then 1 else 0) * (v-1) := by
      by_cases hab : a = b
      · simp [w,hab]
      · simpa [w,hab,K] using L_lib_2958_aux.rankBound (K a b) (iso a b hab)
    calc
      _ = ∑ p ∈ E, ∑ a, ∑ b, w p a b := by
        rw [Finset.sum_congr rfl per,Finset.sum_const]; simp [mul_comm]
      _ = ∑ a, ∑ b, ∑ p ∈ E, w p a b := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ ≤ _ := Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => bound a b
      _ = _ := by
        simp_rw [← Finset.sum_mul]
        rw [L_lib_2958_aux.ordered]
        simp
