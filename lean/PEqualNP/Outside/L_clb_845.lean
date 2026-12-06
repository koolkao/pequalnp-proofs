import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_845

open Finset SimpleGraph
open scoped Classical

private def Good {V : Type} (G : SimpleGraph V) (r : ℕ) :=
  ∃ c : V → Fin r, ∀ ⦃u v⦄, G.Adj u v → c u ≠ c v

private def covered {V : Type} {r : ℕ} (c : V → Fin r) (S : Finset V) :=
  ∀ i, ∃ v ∈ S, c v = i

private noncomputable def holes {V : Type} (D : Finset (Sym2 V)) (S : Finset V) :=
  D.filter fun e => ∀ v ∈ e, v ∈ S

private theorem peel {V : Type} {r : ℕ} (c : V → Fin r) (D : Finset (Sym2 V))
    (S : Finset V) (hc : covered c S)
    (hb : ∀ T ⊆ S, covered c T →
      ∃ u ∈ T, ∃ v ∈ T, c u ≠ c v ∧ s(u,v) ∈ D) :
    ∃ i j, i ≠ j ∧ (S.filter (fun w => c w = i ∨ c w = j)).card ≤
      (holes D S).card + 1 := by
  classical
  obtain ⟨u, hu, v, hv, huv, hd⟩ := hb S Subset.rfl hc
  have step (a b : V) (ha : a ∈ S) (hb' : b ∈ S) (hab : s(a,b) ∈ D)
      (hk : covered c (S.erase a)) :
      ∃ i j, i ≠ j ∧ (S.filter (fun w => c w = i ∨ c w = j)).card ≤
        (holes D S).card + 1 := by
    obtain ⟨i,j,hij,h⟩ := peel c D (S.erase a) hk
      (fun T hT => hb T (hT.trans (erase_subset ..)))
    refine ⟨i,j,hij,?_⟩
    have hs : holes D (S.erase a) ⊆ holes D S := fun e he => by
      simp only [holes, mem_filter] at he ⊢
      exact ⟨he.1, fun w hw => mem_of_mem_erase (he.2 w hw)⟩
    have lt := card_lt_card ((ssubset_iff_of_subset hs).2
      (show ∃ e ∈ holes D S, e ∉ holes D (S.erase a) from
        ⟨s(a,b), by simpa [holes, Sym2.mem_iff] using And.intro hab (And.intro ha hb'),
          fun he => notMem_erase a S ((mem_filter.mp he).2 a (Sym2.mem_mk_left ..))⟩))
    rw [filter_erase] at h
    by_cases hm : a ∈ S.filter (fun w => c w = i ∨ c w = j)
    · rw [card_erase_of_mem hm] at h
      omega
    · rw [erase_eq_of_notMem hm] at h
      omega
  by_cases h : covered c (S.erase u)
  · exact step u v hu hv hd h
  by_cases k : covered c (S.erase v)
  · exact step v u hv hu (by rwa [Sym2.eq_swap]) k
  have only_one (a : V) (hn : ¬covered c (S.erase a)) :
      ∀ w ∈ S, c w = c a → w = a := by
    intro w hw he
    by_contra hne
    apply hn
    intro i
    obtain ⟨t,ht,htc⟩ := hc i
    by_cases ht' : t = a
    · exact ⟨w, mem_erase.mpr ⟨hne,hw⟩, he.trans (ht' ▸ htc)⟩
    · exact ⟨t, mem_erase.mpr ⟨ht',ht⟩, htc⟩
  refine ⟨c u,c v,huv,?_⟩
  have hsub : S.filter (fun w => c w = c u ∨ c w = c v) ⊆ {u,v} := by
    intro w hw
    obtain ⟨hw, hh | hh⟩ := mem_filter.mp hw
    · simp [only_one u h w hw hh]
    · simp [only_one v k w hw hh]
  have he : s(u,v) ∈ holes D S := by
    simpa [holes, Sym2.mem_iff] using And.intro hd (And.intro hu hv)
  have := card_pos.mpr ⟨_,he⟩
  have := (card_le_card hsub).trans card_le_two
  omega
termination_by S.card
decreasing_by exact card_erase_lt_of_mem ha

private theorem twice_pairs (k : ℕ) : 2 * k.choose 2 + k = k*k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith

private theorem tangent (k q : ℕ) :
    q*k + q.choose 2 ≤ k.choose 2 + q*q := by
  have h := twice_pairs k
  have h' := twice_pairs q
  rcases le_or_gt k q with hle | hgt
  · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hle
    subst q
    nlinarith only [h,h',Nat.zero_le (d*d),Nat.zero_le d]
  · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hgt
    rw [hd] at h ⊢
    nlinarith only [h,h',Nat.zero_le (d*d),Nat.zero_le d]

private theorem balance {n r : ℕ} (hr : 0 < r) (k : Fin r → ℕ)
    (hs : ∑ a, k a = n+1) :
    n % r * ((n / r + 1).choose 2) + (r - n % r) * ((n / r).choose 2) + n/r ≤
      ∑ a, (k a).choose 2 := by
  let q := n/r
  let s := n%r
  have h := sum_le_sum (s := (univ : Finset (Fin r))) (fun a _ => tangent (k a) q)
  simp only [sum_add_distrib, ← mul_sum, hs, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h
  have he : n = s+r*q := (Nat.mod_add_div ..).symm
  have hd : r - s + s = r := Nat.sub_add_cancel (Nat.mod_lt n hr).le
  have hq : (q+1).choose 2 = q + q.choose 2 := by simp [Nat.choose_succ_succ]
  change s * ((q+1).choose 2) + (r-s) * (q.choose 2) + q ≤ _
  rw [hq]
  rw [he] at h
  nlinarith only [h, congrArg (fun a => a * q.choose 2) hd]

private noncomputable def pairs {V : Type} (S : Finset V) :=
  S.offDiag.image Sym2.mk.uncurry

private theorem card_pairs {V : Type} (S : Finset V) :
    (pairs S).card = S.card.choose 2 := Sym2.card_image_offDiag S

private theorem mem_pairs {V : Type} {S : Finset V} {u v : V} :
    s(u,v) ∈ pairs S ↔ u ∈ S ∧ v ∈ S ∧ u ≠ v := by
  classical
  simp only [pairs, mem_image, Prod.exists, mem_offDiag, Function.uncurry_apply_pair,
    Sym2.eq_iff]
  grind


private noncomputable def gaps {V : Type} [Fintype V] {r : ℕ}
    (G : SimpleGraph V) (c : V → Fin r) :=
  ((⊤ : SimpleGraph (Fin r)).comap c).edgeFinset \ G.edgeFinset

private theorem mem_gaps {V : Type} [Fintype V] {r : ℕ}
    {G : SimpleGraph V} {c : V → Fin r} {u v : V} :
    s(u,v) ∈ gaps G c ↔ c u ≠ c v ∧ ¬G.Adj u v := by
  simp [gaps, mem_edgeFinset, mem_edgeSet]

private theorem find_pair {V : Type} [Fintype V] {r : ℕ}
    {G : SimpleGraph V} (hf : G.CliqueFree (r+1)) (x : V)
    (c : V → Fin r) (T : Finset V) (hT : ∀ v ∈ T, G.Adj x v)
    (hc : covered c T) : ∃ u ∈ T, ∃ v ∈ T, c u ≠ c v ∧ s(u,v) ∈ gaps G c := by
  classical
  by_contra! h
  choose f hft hfc using hc
  have hinj : Function.Injective f := fun a b hab => by simpa [hfc] using congrArg c hab
  let K := univ.image f
  have hm (w) (hw : w ∈ K) : w ∈ T := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hw
    exact hft i
  have hx : x ∉ K := fun hx => G.irrefl (hT x (hm x hx))
  apply hf (insert x K)
  constructor
  · rw [coe_insert, isClique_insert]
    refine ⟨?_,fun w hw _ => hT w (hm w hw)⟩
    intro u hu v hv hne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    have hij : c (f i) ≠ c (f j) := by
      rw [hfc,hfc]
      exact fun e => hne (congrArg f e)
    exact of_not_not (fun ha => h _ (hft i) _ (hft j) hij (mem_gaps.mpr ⟨hij,ha⟩))
  · simp [card_insert_of_notMem hx,K,card_image_of_injective _ hinj]

private def base (n r : ℕ) :=
  n.choose 2 - n%r*((n/r+1).choose 2) - (r-n%r)*((n/r).choose 2)

private theorem packing {V : Type} [Fintype V] {r : ℕ} (G : SimpleGraph V)
    (x : V) (c : V → Fin r)
    (hp : ∀ u ≠ x, ∀ v ≠ x, G.Adj u v → c u ≠ c v)
    (S W : Finset V) (hs : ∀ v, v ∈ S ↔ G.Adj x v)
    (hw : ∀ v, v ∈ W ↔ v ≠ x)
    (i j : Fin r) (hij : i ≠ j)
    (hh : (S.filter (fun v => c v = i ∨ c v = j)).card ≤ (holes (gaps G c) S).card+1) :
    G.edgeFinset.card + (∑ a, ((W.filter fun v => c v = a).card.choose 2)) +
      (W.filter fun v => c v = i).card + (W.filter fun v => c v = j).card ≤
      (Fintype.card V).choose 2 + 1 := by
  classical
  let F (a : Fin r) := W.filter fun v => c v = a
  let A := univ.biUnion fun a => pairs (F a)
  let H := holes (gaps G c) S
  let L := (W.filter fun v => c v = i ∨ c v = j).filter fun v => v ∉ S
  let B := L.image fun v => s(x,v)
  have hA {u v : V} : s(u,v) ∈ A ↔
      u ≠ x ∧ v ≠ x ∧ c u = c v ∧ u ≠ v := by
    simp only [A,F,mem_biUnion, mem_univ, true_and,mem_pairs,mem_filter,hw]
    grind
  have hH {u v : V} : s(u,v) ∈ H ↔ c u ≠ c v ∧ ¬G.Adj u v ∧ G.Adj x u ∧ G.Adj x v := by
    simp [H,holes,mem_gaps,Sym2.mem_iff,hs,and_assoc]
  have hB {u v : V} : s(u,v) ∈ B →
      (u = x ∧ ¬G.Adj x v ∧ v ≠ x) ∨ (v = x ∧ ¬G.Adj x u ∧ u ≠ x) := by
    simp only [B,L,mem_image,mem_filter,hw,hs,Sym2.eq_iff]
    grind
  have dA : Disjoint G.edgeFinset A := by
    apply Finset.disjoint_left.mpr
    intro e
    induction e using Sym2.ind with
    | _ u v =>
      intro he ha
      obtain ⟨hu,hv,hc,_⟩ := hA.mp ha
      exact hp u hu v hv (G.mem_edgeSet.mp (mem_edgeFinset.mp he)) hc
  have dH : Disjoint (G.edgeFinset ∪ A) H := by
    apply Finset.disjoint_left.mpr
    intro e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [mem_union,mem_edgeFinset,mem_edgeSet,hA,hH]
      tauto
  have dB : Disjoint (G.edgeFinset ∪ A ∪ H) B := by
    apply Finset.disjoint_left.mpr
    intro e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [mem_union,mem_edgeFinset,mem_edgeSet,hA,hH]
      intro he hb
      rcases hB hb with ⟨rfl,h,_⟩ | ⟨rfl,h,_⟩ <;> simp_all [adj_comm]
  have sub : G.edgeFinset ∪ A ∪ H ∪ B ⊆ (⊤ : SimpleGraph V).edgeFinset := by
    intro e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [mem_union,hA,hH,mem_edgeFinset,mem_edgeSet,top_adj]
      intro he
      rcases he with (((he | he) | he) | he)
      · exact he.ne
      · exact he.2.2.2
      · exact fun eq => he.1 (congrArg c eq)
      · rcases hB he with ⟨rfl,_,h⟩ | ⟨rfl,_,h⟩
        · exact h.symm
        · exact h
  have total := card_le_card sub
  rw [card_union_of_disjoint dB,card_union_of_disjoint dH,card_union_of_disjoint dA,
    card_edgeFinset_top_eq_card_choose_two] at total
  have ca : A.card = ∑ a, (F a).card.choose 2 := by
    dsimp [A]
    rw [card_biUnion]
    · simp only [card_pairs]
    · intro a _ b _ hab
      apply Finset.disjoint_left.mpr
      intro e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [mem_pairs,F,mem_filter]
        grind
  have cb : B.card = L.card := card_image_of_injective _ (fun _ _ he => Sym2.congr_right.mp he)
  have cf : (F i).card + (F j).card = (W.filter fun v => c v = i ∨ c v = j).card := by
    rw [← card_union_of_disjoint, ← filter_or]
    apply Finset.disjoint_left.mpr
    simp only [F,mem_filter]
    grind
  have split := card_filter_add_card_filter_not (s := W.filter fun v => c v = i ∨ c v = j)
    (fun v => v ∈ S)
  have incl : ((W.filter fun v => c v = i ∨ c v = j).filter fun v => v ∈ S) ⊆
      S.filter fun v => c v = i ∨ c v = j := by
    intro v hv
    simp only [mem_filter] at *
    tauto
  change _ + L.card = _ at split
  change _ ≤ H.card+1 at hh
  change _ + (∑ a, (F a).card.choose 2) + (F i).card + (F j).card ≤ _
  rw [ca,cb] at total
  have := card_le_card incl
  omega

private theorem local_bound {V : Type} [Fintype V] {r : ℕ} (hr : 0 < r)
    (G : SimpleGraph V) (hf : G.CliqueFree (r+1)) (ng : ¬Good G r) (x : V)
    (c : V → Fin r) (hp : ∀ u ≠ x, ∀ v ≠ x, G.Adj u v → c u ≠ c v) :
    G.edgeFinset.card + Fintype.card V/r ≤ base (Fintype.card V) r + 1 := by
  classical
  let S := G.neighborFinset x
  let W := (univ : Finset V).erase x
  have hs (v) : v ∈ S ↔ G.Adj x v := mem_neighborFinset _ _ _
  have hw (v) : v ∈ W ↔ v ≠ x := by simp [W]
  have hc : covered c S := by
    intro i
    by_contra! h
    apply ng
    refine ⟨fun u => if u = x then i else c u,?_⟩
    intro u v huv
    by_cases hu : u = x
    · subst u
      simpa [huv.ne.symm] using (h v ((hs v).mpr huv)).symm
    by_cases hv : v = x
    · subst v
      simpa [hu] using h u ((hs u).mpr huv.symm)
    simpa [hu,hv] using hp u hu v hv huv
  obtain ⟨i,j,hij,h⟩ := peel c (gaps G c) S hc
    (fun T hT => find_pair hf x c T (fun v hv => (hs v).mp (hT hv)))
  have pack := packing G x c hp S W hs hw i j hij h
  let k (a : Fin r) := (W.filter fun v => c v = a).card
  let sizes (a : Fin r) := k a + (if a = i then 1 else 0) + (if a = j then 1 else 0)
  have hk : ∑ a, k a = W.card := by
    simpa [k] using sum_card_fiberwise_eq_card_filter W univ c
  have hW : W.card + 1 = Fintype.card V := by
    simpa [W] using card_erase_add_one (mem_univ x)
  have hsum : ∑ a, sizes a = Fintype.card V + 1 := by
    simp [sizes,sum_add_distrib,hk,← hW]
  have hval (a : Fin r) : (sizes a).choose 2 = (k a).choose 2 +
      (if a = i then k i else 0) + (if a = j then k j else 0) := by
    by_cases hai : a = i
    · subst a
      simp [sizes,hij,Nat.choose_succ_succ]
      omega
    by_cases haj : a = j
    · subst a
      simp [sizes,hai,Nat.choose_succ_succ]
      omega
    simp [sizes,hai,haj]
  have b := balance hr sizes hsum
  simp_rw [hval] at b
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true] at b
  change G.edgeFinset.card + (∑ a, (k a).choose 2) + k i + k j ≤ _ at pack
  unfold base
  omega

private theorem clone_bad {V : Type} [Fintype V] {r : ℕ} (hr : 0 < r)
    {G : SimpleGraph V} (hf : G.CliqueFree (r+1)) (ng : ¬Good G r)
    (hd : base (Fintype.card V) r + 1 < G.edgeFinset.card + Fintype.card V / r)
    (s t : V) : ¬Good (G.replaceVertex s t) r := by
  rintro ⟨c,hc⟩
  exact hd.not_ge (local_bound hr G hf ng t c (fun u hu v hv huv =>
    hc ((G.adj_replaceVertex_iff_of_ne s hu hv).mpr huv)))

private theorem good_trans {V : Type} [Fintype V] {G : SimpleGraph V} {r : ℕ}
    (hf : G.CliqueFree (r+1))
    (ht : ∀ ⦃u v w⦄, ¬G.Adj u v → ¬G.Adj v w → ¬G.Adj u w) : Good G r := by
  classical
  obtain ⟨K,hK⟩ := G.exists_isNClique_cliqueNum
  have hk : K.card ≤ r := by
    by_contra! h
    exact (hf.mono h K) ⟨hK.isClique,rfl⟩
  have rep (v : V) : ∃ a : K, ¬G.Adj v a := by
    by_contra! h
    have hnot : v ∉ K := fun hv => G.irrefl (h ⟨v,hv⟩)
    have hc : G.IsClique ((insert v K : Finset V) : Set V) := by
      rw [coe_insert,isClique_insert]
      exact ⟨hK.isClique,fun w hw _ => h ⟨w,hw⟩⟩
    have hle := hc.card_le_cliqueNum
    rw [card_insert_of_notMem hnot,hK.card_eq] at hle
    omega
  choose f h using rep
  let g := Fintype.equivFin K
  have hle : Fintype.card K ≤ r := by simpa using hk
  refine ⟨fun v => (g (f v)).castLE hle,?_⟩
  intro u v huv heq
  have he : f u = f v := g.injective (Fin.ext (congrArg (fun t : Fin r => t.val) heq))
  exact ht (h u) (by rw [he,adj_comm]; exact h v) huv

private noncomputable def ec {V : Type} [Fintype V] (G : SimpleGraph V) := G.edgeFinset.card

private theorem ec_eq {V : Type} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] :
    ec G = G.edgeFinset.card := by
  unfold ec
  congr 2
  exact Subsingleton.elim ..

private theorem degree_eq_aux {V : Type} (G : SimpleGraph V) (v : V)
    (i j : Fintype (G.neighborSet v)) : @SimpleGraph.degree _ G v i = @SimpleGraph.degree _ G v j := by
  rw [Subsingleton.elim i j]

private theorem transfer {V : Type} [Fintype V] {r : ℕ} (hr : 0 < r)
    (G : SimpleGraph V) (hf : G.CliqueFree (r+1))
    (hd : base (Fintype.card V) r + 1 < G.edgeFinset.card + Fintype.card V/r) :
    Good G r := by
  classical
  by_contra ng
  let pool := (univ : Finset (SimpleGraph V)).filter fun H => H.CliqueFree (r+1) ∧ ¬Good H r
  have mem (H : SimpleGraph V) : H ∈ pool ↔ H.CliqueFree (r+1) ∧ ¬Good H r := by
    simp [pool]
  have hG := (mem G).mpr ⟨hf,ng⟩
  obtain ⟨J,hJ,hm⟩ := pool.exists_max_image ec ⟨_,hG⟩
  have dense : base (Fintype.card V) r + 1 < ec J + Fintype.card V/r :=
    lt_of_lt_of_le hd (Nat.add_le_add_right (hm G hG) _)
  have deg_le (H : SimpleGraph V) (hh : H ∈ pool) (he : ec H = ec J)
      {u v : V} (hn : ¬H.Adj u v) : H.degree u ≤ H.degree v := by
    have ⟨hcf,hng⟩ := (mem H).mp hh
    have hc := clone_bad hr hcf hng (by rw [← ec_eq H,he]; exact dense) u v
    have bound := hm _ ((mem _).mpr ⟨hcf.replaceVertex u v,hc⟩)
    rw [ec_eq (H.replaceVertex u v),H.card_edgeFinset_replaceVertex_of_not_adj hn,← ec_eq H,he] at bound
    omega
  have deg_eq (H : SimpleGraph V) (hh : H ∈ pool) (he : ec H = ec J)
      {u v : V} (hn : ¬H.Adj u v) : H.degree u = H.degree v :=
    le_antisymm (deg_le H hh he hn) (deg_le H hh he (fun h => hn h.symm))
  obtain ⟨hcf,hng⟩ := (mem J).mp hJ
  apply hng
  apply good_trans hcf
  intro t s u hts hsu htu
  have hst : ¬J.Adj s t := fun a => hts a.symm
  have ds := deg_eq J hJ rfl hst
  have du := deg_eq J hJ rfl hsu
  have nst : s ≠ t := fun e => hsu (e ▸ htu)
  have nut : u ≠ t := htu.ne.symm
  let H := J.replaceVertex s t
  have hH : H ∈ pool := (mem H).mpr
    ⟨hcf.replaceVertex s t,clone_bad hr hcf hng dense s t⟩
  have ce : ec H = ec J := by
    rw [ec_eq (J.replaceVertex s t),J.card_edgeFinset_replaceVertex_of_not_adj hst,ds,
      Nat.add_sub_cancel,← ec_eq J]
  have hsu' : ¬H.Adj s u := fun h => hsu ((J.adj_replaceVertex_iff_of_ne s nst nut).mp h)
  have de := deg_eq H hH ce hsu'
  have de' : H.degree s = H.degree u :=
    (degree_eq_aux H s _ _).trans (de.trans (degree_eq_aux H u _ _))
  have eq_s : H.neighborFinset s = J.neighborFinset s := by
    ext w
    simp only [mem_neighborFinset]
    by_cases e : w = t
    · subst w
      simp [H,hst,not_adj_replaceVertex_same]
    · exact J.adj_replaceVertex_iff_of_ne s nst e
  have eq_u : H.neighborFinset u = (J.neighborFinset u).erase t := by
    ext w
    simp only [mem_neighborFinset,mem_erase]
    by_cases e : w = t
    · subst w
      simp only [ne_self_iff_false,false_and,iff_false]
      exact fun h => hsu ((J.adj_replaceVertex_iff_of_ne_right s nut).mp h.symm)
    · simp [e,H,J.adj_replaceVertex_iff_of_ne s nut e]
  have d0 : H.degree s = J.degree s := congrArg card eq_s
  have d1 : H.degree u + 1 = J.degree u := by
    change (H.neighborFinset u).card + 1 = _
    rw [eq_u,card_erase_add_one ((mem_neighborFinset ..).mpr htu.symm)]
    rfl
  omega

private theorem locate {n b : ℕ} (h : b < n.choose 2) :
    ∃ i j : Fin n, i < j ∧ j.val.choose 2 + i.val = b := by
  induction n with
  | zero => simp at h
  | succ n ih =>
    by_cases h' : b < n.choose 2
    · obtain ⟨i,j,hij,he⟩ := ih h'
      exact ⟨i.castSucc,j.castSucc,hij,he⟩
    · rw [Nat.choose_succ_succ,Nat.choose_one_right] at h
      change b < n + n.choose 2 at h
      have hi : b - n.choose 2 < n := by omega
      exact ⟨⟨b-n.choose 2,by omega⟩,⟨n,by omega⟩, hi,by dsimp; omega⟩

private def readBit {n : ℕ} (z : Fin (n*(n-1)/2) → Bool) (i j : Fin n) :=
  (List.ofFn z).getD (j.val*(j.val-1)/2+i.val) false = true

private def decoded {n : ℕ} (z : Fin (n*(n-1)/2) → Bool) : SimpleGraph (Fin n) where
  Adj i j := (i < j ∧ readBit z i j) ∨ (j < i ∧ readBit z j i)
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun _ h => by simp at h⟩

private theorem edge_bits {n : ℕ} (z : Fin (n*(n-1)/2) → Bool) :
    (univ.filter (fun b => z b = true)).card ≤ ec (decoded z) := by
  classical
  have ex (b : Fin (n*(n-1)/2)) : ∃ i j : Fin n, i < j ∧ j.val.choose 2 + i.val = b.val := by
    apply locate
    simp [Nat.choose_two_right]
  choose i j hij he using ex
  rw [ec_eq (decoded z)]
  apply card_le_card_of_injOn (fun b => s(i b,j b))
  · intro b hb
    apply mem_edgeFinset.mpr
    apply (decoded z).mem_edgeSet.mpr
    refine Or.inl ⟨hij b,?_⟩
    have hb' := (mem_filter.mp hb).2
    have e := he b
    rw [Nat.choose_two_right] at e
    simpa [readBit,e,List.getD_eq_getElem?_getD,b.isLt] using hb'
  · intro a _ b _ eq
    rw [Sym2.eq_iff] at eq
    rcases eq with ⟨hi,hj⟩ | ⟨hi,hj⟩
    · exact Fin.ext (by rw [← he a,← he b,hi,hj])
    · exact False.elim ((hij b).asymm (hi ▸ hj ▸ hij a))

private theorem solve {n r : ℕ} (hr : 0 < r)
    (z : Fin (n*(n-1)/2) → Bool)
    (hf : ¬∃ K : Finset (Fin n), K.card = r+1 ∧
      ∀ i ∈ K, ∀ j ∈ K, i.val < j.val → readBit z i j)
    (hd : base n r + 1 < (univ.filter (fun b => z b = true)).card + n/r) :
    ∃ col : Fin n → Fin r, ∀ i j, i.val < j.val → readBit z i j → col i ≠ col j := by
  let G := decoded z
  have hcf : G.CliqueFree (r+1) := by
    intro K hK
    apply hf
    refine ⟨K,hK.card_eq,?_⟩
    intro i hi j hj hij
    have h := hK.isClique hi hj (Fin.ne_of_lt hij)
    change (_ ∧ _) ∨ (_ ∧ _) at h
    exact h.elim And.right (fun h' => False.elim ((Fin.lt_def.mpr hij).asymm h'.1))
  have hbound : base (Fintype.card (Fin n)) r + 1 <
      G.edgeFinset.card + Fintype.card (Fin n)/r := by
    rw [Fintype.card_fin,← ec_eq]
    exact lt_of_lt_of_le hd (Nat.add_le_add_right (edge_bits z) _)
  obtain ⟨col,hcol⟩ := transfer hr G hcf hbound
  exact ⟨col,fun i j h e => hcol (show G.Adj i j from Or.inl ⟨h,e⟩)⟩

open CircuitLowerBounds

private def run (gs : List Gate) (w : List Bool) :=
  gs.foldl (fun s g => s ++ [g.op.eval (g.inputs.map (fun j => s.getD j false))]) w


private def legal (t : Bool) (op : GateOp) :=
  op = .and ∨ op = .or ∨ t = true ∧ op = .not
private def ok (t : Bool) (gs : List Gate) :=
  ∀ g ∈ gs, legal t g.op ∧ g.inputs.length ≤ 2
private lemma okAppend {t gs hs} (h : ok t gs) (h' : ok t hs) : ok t (gs++hs) := by
  intro g hg
  rcases List.mem_append.mp hg with hg|hg
  · exact h g hg
  · exact h' g hg

private theorem runAppend (gs hs : List Gate) (w : List Bool) :
    run (gs ++ hs) w = run hs (run gs w) := by simp [run]

private theorem runLength (gs : List Gate) (w : List Bool) :
    (run gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [run]
  | cons g gs ih =>
    change (run gs (w ++ [_])).length = _
    rw [ih]
    simp
    omega

private theorem runOld (gs : List Gate) (w : List Bool) {j : ℕ} (hj : j < w.length) :
    (run gs w).getD j false = w.getD j false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (run gs (w ++ [_])).getD j false = _
    rw [ih (w ++ [_]) (by simp; omega)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

private def Grows (t : Bool) (c d : List Gate) (k : ℕ) :=
  ∃ r, d = c ++ r ∧ ok t r ∧ r.length ≤ k
private lemma idle {t : Bool} (c : List Gate) (k : ℕ) : Grows t c c k :=
  ⟨[], by simp, by simp [ok], by simp⟩
private lemma compose {t c d e k l m} (h : Grows t c d k) (h' : Grows t d e l)
    (hle : k+l ≤ m) : Grows t c e m := by
  obtain ⟨t,rfl,ht,hk⟩ := h
  obtain ⟨s,rfl,hs,hl⟩ := h'
  exact ⟨t++s, by simp, okAppend ht hs, by simp; omega⟩
private lemma batch {t : Bool} {α : Type} [DecidableEq α] (s : Finset α) (c : List Gate) (k : ℕ)
    (P : List Gate → α → Prop)
    (liftP : ∀ {a b l i}, P a i → Grows t a b l → P b i)
    (one : ∀ i ∈ s, ∀ d l, Grows t c d l → ∃ e, Grows t d e k ∧ P e i) :
    ∃ e, Grows t c e (s.card*k) ∧ ∀ i ∈ s, P e i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨c,idle c _,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨d,hd,hp⟩ := ih (fun i hi => one i (Finset.mem_insert_of_mem hi))
    obtain ⟨e,he,hq⟩ := one a (Finset.mem_insert_self ..) d _ hd
    refine ⟨e,compose hd he (by simp [ha,Nat.add_mul]),?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact hq
    · exact liftP (hp i hi) he
private lemma appRead {α} (s : List α) (d b : α) (j : ℕ) :
    (s++[b]).getD j d = if j=s.length then b else s.getD j d := by
  by_cases hj : j < s.length
  · rw [List.getD_append _ _ _ _ hj]; simp [Nat.ne_of_lt hj]
  · have h := Nat.le_of_not_gt hj
    by_cases h' : j = s.length
    · simp [h',List.getD_eq_getElem?_getD]
    · have hl : (s++[b]).length ≤ j := by simp; omega
      simp [h',List.getD_eq_getElem?_getD,List.getElem?_eq_none h,List.getElem?_eq_none hl]
private def Read {α : Type} {m : ℕ} (I : α → Fin m → Bool) (c : List Gate) (f : α → Bool) :=
  ∃ j, ∀ x, (run c (List.ofFn (I x))).getD j false = f x
private lemma Read.lift {α m t c d k} {I : α → Fin m → Bool} {f} (h : Read I c f)
    (hd : Grows t c d k) : Read I d f := by
  obtain ⟨j,hj⟩ := h
  obtain ⟨r,rfl,_,_⟩ := hd
  by_cases hlt : j < m+c.length
  · exact ⟨j,fun x => by rw [runAppend,runOld _ _ (by simpa [runLength] using hlt),hj]⟩
  · refine ⟨m+(c++r).length,fun x => ?_⟩
    rw [← hj,List.getD_eq_default _ _ (by simp [runLength]),
      List.getD_eq_default _ _ (by simp [runLength]; omega)]
private lemma zeroRead {α m} (I : α → Fin m → Bool) (c : List Gate) : Read I c (fun _ => false) :=
  ⟨m+c.length,fun x => List.getD_eq_default _ _ (by simp [runLength])⟩
private lemma emit {α m t} (I : α → Fin m → Bool) (c : List Gate) (g : Gate)
    (hg : legal t g.op ∧ g.inputs.length ≤ 2) (f : α → Bool)
    (hf : ∀ x, g.op.eval (g.inputs.map fun j => (run c (List.ofFn (I x))).getD j false) = f x) :
    ∃ d, Grows t c d 1 ∧ Read I d f := by
  refine ⟨c++[g],⟨[g],rfl,by simpa [ok] using hg,by simp⟩,m+c.length,fun x => ?_⟩
  rw [runAppend]
  change ((_ ++ [_]) : List Bool).getD _ false = _
  rw [appRead]
  simpa [runLength] using hf x
private lemma trueGate {α m t} (I : α → Fin m → Bool) (c : List Gate) :
    ∃ d, Grows t c d 1 ∧ Read I d (fun _ => true) :=
  emit I c ⟨.and,[]⟩ ⟨Or.inl rfl,by simp⟩ _ (fun _ => rfl)
private lemma andGate {α m t c} {I : α → Fin m → Bool} {f g}
    (hf : Read I c f) (hg : Read I c g) :
    ∃ d, Grows t c d 1 ∧ Read I d (fun x => f x && g x) := by
  obtain ⟨j,hj⟩ := hf
  obtain ⟨k,hk⟩ := hg
  exact emit I c ⟨.and,[j,k]⟩ ⟨Or.inl rfl,by simp⟩ _ (fun x => by
    simp only [List.map_cons,List.map_nil,GateOp.eval,List.all_cons,id_eq,List.all_nil,Bool.and_true,hj,hk])
private lemma orGate {α m t c} {I : α → Fin m → Bool} {f g}
    (hf : Read I c f) (hg : Read I c g) :
    ∃ d, Grows t c d 1 ∧ Read I d (fun x => f x || g x) := by
  obtain ⟨j,hj⟩ := hf
  obtain ⟨k,hk⟩ := hg
  exact emit I c ⟨.or,[j,k]⟩ ⟨Or.inr (Or.inl rfl),by simp⟩ _ (fun x => by
    simp only [List.map_cons,List.map_nil,GateOp.eval,List.any_cons,id_eq,List.any_nil,Bool.or_false,hj,hk])

-- Each wire for a predicate carries its negation on the original edge bits.
private abbrev Z (n : ℕ) := Fin (n*(n-1)/2) → Bool
private noncomputable def bit {n} (P : Z n → Prop) (x : Z n) := decide (¬ P x)
private def Make {n} (d : ℕ) (P : Z n → Prop) :=
  ∀ g : List Gate, ∃ h, Grows false g h ((n+2)^d) ∧ Read id h (bit P)

private theorem changeP {n d} {P Q : Z n → Prop} (h : Make d P)
    (e : ∀ x, P x ↔ Q x) : Make d Q := by
  rwa [show Q = P from funext fun x => propext (e x).symm]

private theorem makeConst {n} (p : Prop) : Make 0 (fun _ : Z n => p) := by
  classical
  intro g
  by_cases hp : p
  · exact ⟨g,idle _ _,by unfold bit; simpa [hp] using zeroRead (@id (Z n)) g⟩
  · unfold bit; simpa [hp] using trueGate (t := false) (@id (Z n)) g

private theorem costTwo (n a b : ℕ) :
    (n+2)^a + (n+2)^b + 1 ≤ (n+2)^(a+b+2) := by
  have ha : 1 ≤ (n+2)^a := by change 0 < _; positivity
  have hb : 1 ≤ (n+2)^b := by change 0 < _; positivity
  rw [pow_add,pow_add]
  nlinarith only [Nat.mul_le_mul_left ((n+2)^a) hb, Nat.mul_le_mul_right ((n+2)^b) ha,
    Nat.mul_le_mul_left ((n+2)^a*(n+2)^b) (show 2^2 ≤ (n+2)^2 from Nat.pow_le_pow_left (by omega) 2),ha]

private theorem makeAnd {n a b} {P Q : Z n → Prop} (h : Make a P) (k : Make b Q) :
    Make (a+b+2) (fun x => P x ∧ Q x) := by
  intro g
  obtain ⟨u,hu,hp⟩ := h g
  obtain ⟨v,hv,hq⟩ := k u
  obtain ⟨w,hw,ho⟩ := orGate (t := false) (hp.lift hv) hq
  refine ⟨w,compose (compose hu hv (le_refl _)) hw (costTwo ..),?_⟩
  convert ho using 1
  funext x
  by_cases p : P x <;> simp [bit,p]

private theorem makeOr {n a b} {P Q : Z n → Prop} (h : Make a P) (k : Make b Q) :
    Make (a+b+2) (fun x => P x ∨ Q x) := by
  intro g
  obtain ⟨u,hu,hp⟩ := h g
  obtain ⟨v,hv,hq⟩ := k u
  obtain ⟨w,hw,ho⟩ := andGate (t := false) (hp.lift hv) hq
  refine ⟨w,compose (compose hu hv (le_refl _)) hw (costTwo ..),?_⟩
  convert ho using 1
  funext x
  by_cases p : P x <;> simp [bit,p]

private def enough {α : Type} {n} (s : Finset α) (f : α → Z n → Prop) (k : ℕ) (x : Z n) :=
  k ≤ (s.filter fun i => f i x).card

private theorem tabulate {α : Type} {n} (s : Finset α) (f : α → Z n → Prop) (b : ℕ)
    (c : List Gate) (one : Read id c (fun _ : Z n => true))
    (bits : ∀ i ∈ s, Read id c (bit (f i))) :
    ∃ d, Grows false c d (s.card * (2*b)) ∧
      ∀ j ≤ b, Read id d (bit (enough s f j)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨c,idle c _,?_⟩
    intro j _
    cases j with
    | zero => unfold bit enough; simpa using zeroRead (@id (Z n)) c
    | succ j => unfold bit enough; simpa using one
  | @insert i s hi ih =>
    obtain ⟨a,ha,prev⟩ := ih (fun t ht => bits t (mem_insert_of_mem ht))
    obtain ⟨d,hd,outs⟩ := batch (t := false) (Finset.range b) a 2
      (fun d j => Read id d (bit (enough (insert i s) f (j+1)))) (fun h he => h.lift he)
      (fun j hj d _ hd => by
        have hj' := Finset.mem_range.mp hj
        obtain ⟨p,hp,hv⟩ := orGate (t := false) (((bits i (mem_insert_self ..)).lift ha).lift hd)
          ((prev j (by omega)).lift hd)
        obtain ⟨q,hq,h⟩ := andGate (t := false) (((prev (j+1) (by omega)).lift hd).lift hp) hv
        refine ⟨q,compose hp hq (by decide),?_⟩
        convert h using 1
        funext x
        apply Bool.eq_iff_iff.mpr
        by_cases hx : f i x <;> simp [bit,enough,filter_insert,hi,hx]; omega)
    refine ⟨d,compose ha hd (by simp [hi,Nat.add_mul]; omega),?_⟩
    intro j hj
    cases j with
    | zero => unfold bit enough; simpa using zeroRead (@id (Z n)) d
    | succ j => exact outs j (Finset.mem_range.mpr hj)

private theorem makeCount {α : Type} {n a b} (s : Finset α) (f : α → Z n → Prop)
    (hs : s.card ≤ (n+2)^b) (hf : ∀ i ∈ s, Make a (f i)) (k : ℕ) :
    Make (a+b+b+3) (enough s f k) := by
  classical
  intro g
  obtain ⟨v,hv,one⟩ := trueGate (t := false) (@id (Z n)) g
  by_cases hk : k ≤ s.card
  · obtain ⟨w,hw,bits⟩ := batch (t := false) s v ((n+2)^a)
      (fun d i => Read id d (bit (f i))) (fun h he => h.lift he)
      (fun i hi d _ _ => hf i hi d)
    obtain ⟨u,hu,out⟩ := tabulate s f k w (one.lift hw) bits
    refine ⟨u,compose (compose hv hw (le_refl _)) hu ?_,out k le_rfl⟩
    have h1 : 1 ≤ (n+2)^a := by change 0 < _; positivity
    have h2 : 1 ≤ (n+2)^b := by change 0 < _; positivity
    have h3 : s.card * (n+2)^a ≤ (n+2)^b * (n+2)^a := Nat.mul_le_mul_right _ hs
    have h4 := Nat.mul_le_mul hs (hk.trans hs)
    have h5 := Nat.mul_le_mul_left ((n+2)^a*(n+2)^b) h2
    have h6 := Nat.mul_le_mul_right ((n+2)^b*(n+2)^b) h1
    simp only [pow_add]
    have h7 := Nat.mul_le_mul_left ((n+2)^a*(n+2)^b*(n+2)^b)
      (show 4 ≤ (n+2)^3 from (by decide : 4 ≤ 2^3).trans (Nat.pow_le_pow_left (by omega) 3))
    nlinarith only [h1,h2,h3,h4,h5,h6,h7,Nat.mul_pos (by omega : 0 < (n+2)^a) (by omega : 0 < (n+2)^b)]
  · refine ⟨v,compose (idle g 0) hv (by change 0 < _; positivity),?_⟩
    convert one using 1
    funext x
    have := card_filter_le s (fun i => f i x)
    simp [bit,enough,show ¬ k ≤ (s.filter fun i => f i x).card by omega]

private theorem makeAll {α : Type} {n a b} (s : Finset α) (f : α → Z n → Prop)
    (hs : s.card ≤ (n+2)^b) (hf : ∀ i ∈ s, Make a (f i)) :
    Make (a+b+b+3) (fun x => ∀ i ∈ s, f i x) := by
  apply changeP (makeCount s f hs hf s.card)
  intro x
  simp [enough,show s.card ≤ (s.filter fun i => f i x).card ↔
    (s.filter fun i => f i x).card = s.card from ⟨fun h => le_antisymm (card_filter_le ..) h,fun h => h.ge⟩,
    card_filter_eq_iff]

private theorem makeEx {α : Type} {n a b} (s : Finset α) (f : α → Z n → Prop)
    (hs : s.card ≤ (n+2)^b) (hf : ∀ i ∈ s, Make a (f i)) :
    Make (a+b+b+3) (fun x => ∃ i ∈ s, f i x) := by
  apply changeP (makeCount s f hs hf 1)
  intro x
  simp [enough,Nat.succ_le_iff,card_pos,Finset.Nonempty,mem_filter]


-- Compare the missing-edge bits paired by swapping two vertices.
-- Put the smaller bit on the side incident to the first vertex.
private def moved {α : Type} (A D : α → Prop) (t : α → α) (e : α) :=
  A e ∧ ¬A (t e) ∧ D e ∧ ¬D (t e)

private noncomputable def shuf {α : Type} (A D : α → Prop) (t : α → α) (e : α) :=
  if moved A D t e ∨ moved A D t (t e) then t e else e

private def packed {α : Type} (A D : α → Prop) (t : α → α) (e : α) :=
  if A e then D e ∧ (A (t e) ∨ D (t e)) else D e ∨ (A (t e) ∧ D (t e))

private theorem packedCard {α : Type} [Fintype α] (A D : α → Prop) (t : α → α)
    (ht : Function.Involutive t) :
    (univ.filter (packed A D t)).card = (univ.filter D).card := by
  classical
  have inv (e) : shuf A D t (shuf A D t e) = e := by
    unfold shuf
    by_cases h : moved A D t e ∨ moved A D t (t e)
    · simp only [ite_eq_left h,ht e]
      rw [ite_eq_left h.symm]
    · simp [h]
  have hv (e) : packed A D t (shuf A D t e) ↔ D e := by
    unfold shuf packed moved
    by_cases h : A e <;> by_cases k : A (t e) <;> by_cases l : D e <;>
      by_cases m : D (t e) <;> simp [ht e,h,k,l,m]
  symm
  apply card_bij' (fun e _ => shuf A D t e) (fun e _ => shuf A D t e)
  · simpa only [mem_filter,mem_univ,true_and,hv] using (fun e (he : D e) => he)
  · intro e he
    simpa only [mem_filter,mem_univ,true_and,← hv (shuf A D t e),inv] using he
  · exact fun e _ => inv e
  · exact fun e _ => inv e

private abbrev Edge (n : ℕ) := Sym2 (Fin n)
private def twist {n} (v w : Fin n) : Edge n → Edge n := Sym2.map (Equiv.swap v w)
private theorem twistInv {n} (v w : Fin n) : Function.Involutive (twist v w) := by
  intro e
  induction e using Sym2.ind with
  | _ i j => change s(Equiv.swap v w (Equiv.swap v w i),Equiv.swap v w (Equiv.swap v w j)) = _
             simp

private noncomputable def absent {n} (z : Z n) := (decoded z)ᶜ.edgeFinset
private noncomputable def pool {n} (v : Fin n) (b : Bool) :=
  (univ : Finset (Edge n)).filter fun e => decide (v ∈ e) = b

private noncomputable def score {n} (D : Finset (Edge n)) (v w : Fin n) (b : Bool) :=
  ((pool v b).filter (packed (fun e => v ∈ e) (· ∈ D) (twist v w))).card

private theorem sumScore {n} (D : Finset (Edge n)) (v w : Fin n) :
    score D v w true + score D v w false = D.card := by
  classical
  let P := packed (fun e => v ∈ e) (· ∈ D) (twist v w)
  have h := card_filter_add_card_filter_not (s := univ.filter P) (fun e => v ∈ e)
  have hc := packedCard (fun e => v ∈ e) (· ∈ D) _ (twistInv v w)
  simp only [filter_mem_eq_inter,univ_inter] at hc
  convert h.trans hc using 1; simp [score,pool,P,filter_filter,and_comm]

private def quota (n r : ℕ) :=
  n%r*((n/r+1).choose 2) + (r-n%r)*((n/r).choose 2)

private def sameCert {n} (r p : ℕ) (D : Finset (Edge n)) (v w : Fin n) :=
  v = w ∨ quota n r + n/r - 1 - p ≤ score D v w true

private def diffCert {n} (p : ℕ) (D : Finset (Edge n)) (v w : Fin n) :=
  v ≠ w ∧ p ≤ score D v w false

private theorem incompatible {n r p} {D : Finset (Edge n)}
    (hd : D.card + 1 < quota n r + n/r) {v w : Fin n}
    (h : sameCert r p D v w) (k : diffCert p D v w) : False := by
  obtain h | h := h
  · exact k.1 h
  have := sumScore D v w
  have := k.2
  omega

private noncomputable def part {n r} (c : Fin n → Fin r) (a : Fin r) :=
  univ.filter fun x => c x = a

private noncomputable def skeleton {n r} (c : Fin n → Fin r) :=
  univ.biUnion fun a => pairs (part c a)

private theorem memSk {n r} (c : Fin n → Fin r) (i j : Fin n) :
    s(i,j) ∈ skeleton c ↔ c i = c j ∧ i ≠ j := by
  simp [skeleton,mem_pairs,part]
  grind

private theorem skCard {n r} (c : Fin n → Fin r) :
    (skeleton c).card = ∑ a, (part c a).card.choose 2 := by
  classical
  unfold skeleton
  rw [card_biUnion]
  · simp only [card_pairs]
  · intro a _ b _ hab
    apply Finset.disjoint_left.mpr
    intro e
    induction e using Sym2.ind with
    | _ i j => simp only [mem_pairs,part,mem_filter,mem_univ,true_and]; grind

-- Adding one vertex to a color class costs one missing edge per class member.
private theorem partPrice {n r} (hr : 0 < r) (c : Fin n → Fin r) (a : Fin r) :
    quota n r + n/r ≤ (skeleton c).card + (part c a).card := by
  classical
  let k (i : Fin r) := (part c i).card
  have hs : ∑ i, k i = n := by
    have h := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin n))) (t := univ)
      (f := c) (by simp [Set.MapsTo])
    simpa [k,part] using h.symm
  have h := balance (n := n) hr (fun i => k i + if i = a then 1 else 0) (by simp [sum_add_distrib,hs])
  have eq (i : Fin r) : (k i + if i = a then 1 else 0).choose 2 =
      (k i).choose 2 + if i = a then k a else 0 := by
    by_cases he : i = a
    · subst i
      simp only [ite_true,Nat.choose_succ_succ,Nat.choose_one_right]
      exact Nat.add_comm _ _
    · simp [he]
  simpa only [eq,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,quota,skCard,k] using h

private theorem monotScore {n} {D F : Finset (Edge n)} (h : F ⊆ D) (v w : Fin n) (b) :
    score F v w b ≤ score D v w b := by
  apply card_le_card
  intro e he
  simp only [mem_filter,packed] at he ⊢
  by_cases hv : v ∈ e <;> simp only [hv,ite_true,ite_false] at he ⊢ <;> grind

private theorem skScoreSame {n r} (c : Fin n → Fin r) {v w : Fin n} (h : c v = c w) :
    score (skeleton c) v w true + 1 = (part c (c v)).card := by
  classical
  let t := Equiv.swap v w
  have hc (i) : c (t i) = c i := by simp only [t,Equiv.swap_apply_def]; split_ifs <;> grind
  have keep (e : Edge n) : twist v w e ∈ skeleton c ↔ e ∈ skeleton c := by
    induction e using Sym2.ind with
    | _ i j =>
      change s(t i,t j) ∈ _ ↔ _
      simp only [memSk,hc,ne_eq,t.injective.eq_iff]
  let A := (part c (c v)).erase v
  have eq : ((pool v true).filter (packed (fun e => v ∈ e) (· ∈ skeleton c) (twist v w))) =
      A.image (fun i => s(v,i)) := by
    ext e
    induction e using Sym2.ind with
    | _ i j =>
      simp only [mem_filter,pool,mem_univ,true_and,decide_eq_true_eq,packed,keep,memSk,
        Sym2.mem_iff,mem_image,A,mem_erase,part,Sym2.eq_iff]
      split <;> grind
  unfold score
  rw [eq,card_image_of_injective _ (fun _ _ he => Sym2.congr_right.mp he)]
  exact card_erase_add_one (by simp [part] : v ∈ part c (c v))

private theorem skScoreDiff {n r} (c : Fin n → Fin r) {v w : Fin n} (h : c v ≠ c w) :
    score (skeleton c) v w true = 0 := by
  classical
  have hvw : v ≠ w := fun e => h (congrArg c e)
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro e
  induction e using Sym2.ind with
  | _ i j =>
    simp only [mem_filter,pool,mem_univ,true_and,decide_eq_true_eq,packed,Sym2.mem_iff]
    rintro ⟨hv,hh⟩
    rw [ite_eq_left hv] at hh
    have he := (memSk c i j).mp hh.1
    have hh' := hh.2
    change v ∈ s(Equiv.swap v w i,Equiv.swap v w j) ∨
      s(Equiv.swap v w i,Equiv.swap v w j) ∈ skeleton c at hh'
    simp only [Sym2.mem_iff,memSk,Equiv.swap_apply_def] at hh'
    rcases hv with rfl | rfl <;> split_ifs at hh' <;> grind

private def lead {n} (p : ℕ) (D : Finset (Edge n)) (i : Fin n) :=
  ∀ j : Fin n, j < i → diffCert p D i j

private def later {n} (r p : ℕ) (D : Finset (Edge n)) (i : Fin n) :=
  ∃ j : Fin n, j < i ∧ sameCert r p D i j

-- Each vertex needs a representative. At most r representatives can qualify,
-- and a pair assigned the same representative must have a missing edge.
private def checkPart {n} (r p : ℕ) (D : Finset (Edge n)) :=
  n-r ≤ (univ.filter (later r p D)).card ∧
    (∀ v, ∃ i, lead p D i ∧ sameCert r p D v i) ∧
    ∀ (v w i : Fin n), v = w ∨ s(v,w) ∈ D ∨ diffCert p D v i ∨ diffCert p D w i

private theorem certComplete {n r} (hr : 0 < r) (c : Fin n → Fin r) {D : Finset (Edge n)}
    (hc : skeleton c ⊆ D) : checkPart r (skeleton c).card D := by
  classical
  let p := (skeleton c).card
  have yes {v w : Fin n} (he : c v = c w) : sameCert r p D v w := by
    apply Or.inr
    have h1 := partPrice hr c (c v)
    have h2 := skScoreSame c he
    have h3 := monotScore hc v w true
    dsimp [p]
    omega
  have no {v w : Fin n} (he : c v ≠ c w) : diffCert p D v w := by
    refine ⟨fun h => he (congrArg c h),?_⟩
    have h := sumScore (skeleton c) v w
    rw [skScoreDiff c he,zero_add] at h
    exact h.ge.trans (monotScore hc v w false)
  refine ⟨?_,?_,?_⟩
  · let R := univ.filter fun i => ¬later r p D i
    have cardR : R.card ≤ r := by
      rw [← Fintype.card_fin r,← card_univ]
      apply card_le_card_of_injOn c (by simp [Set.MapsTo])
      intro i hi j hj he
      by_contra hn
      rcases lt_or_gt_of_ne hn with hl | hl
      · exact (mem_filter.mp hj).2 ⟨i,hl,yes he.symm⟩
      · exact (mem_filter.mp hi).2 ⟨j,hl,yes he⟩
    have h := card_filter_add_card_filter_not (s := univ) (later r p D)
    change _ + R.card = _ at h
    rw [card_univ,Fintype.card_fin] at h
    change n-r ≤ (univ.filter (later r p D)).card
    omega
  · intro v
    let F := part c (c v)
    have hv : v ∈ F := by simp [F,part]
    let i := F.min' ⟨v,hv⟩
    have hi : i ∈ F := min'_mem ..
    have he : c i = c v := (mem_filter.mp hi).2
    refine ⟨i,fun j hj => no (fun h => ?_),yes he.symm⟩
    have hjF : j ∈ F := by simp [F,part,← h,he]
    exact (not_le_of_gt hj) (min'_le F j hjF)
  · intro v w i
    by_cases hv : c v = c i
    · by_cases hw : c w = c i
      · by_cases he : v = w
        · exact Or.inl he
        · exact Or.inr (Or.inl (hc ((memSk ..).mpr ⟨hv.trans hw.symm,he⟩)))
      · exact Or.inr (Or.inr (Or.inr (no hw)))
    · exact Or.inr (Or.inr (Or.inl (no hv)))

private theorem certSound {n r p} {D : Finset (Edge n)}
    (hd : D.card + 1 < quota n r + n/r) (h : checkPart r p D)
    (K : Finset (Fin n)) (hk : K.card = r+1) :
    ∃ v ∈ K, ∃ w ∈ K, v ≠ w ∧ s(v,w) ∈ D := by
  classical
  let R := univ.filter (lead p D)
  have sub : R ⊆ univ.filter (fun i => ¬later r p D i) := by
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rintro ⟨j,hj,hs⟩
    exact incompatible hd hs ((mem_filter.mp hi).2 j hj)
  have hc := card_filter_add_card_filter_not (s := univ) (later r p D)
  rw [card_univ,Fintype.card_fin] at hc
  have h1 := h.1
  have h2 := card_le_card sub
  choose f hf hs using h.2.1
  obtain ⟨v,hv,w,hw,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (show R.card < K.card by omega) (f := f) (fun i _ => mem_filter.mpr ⟨mem_univ _,hf i⟩)
  refine ⟨v,hv,w,hw,hne,?_⟩
  rcases h.2.2 v w (f v) with eq | hit | d | d
  · exact (hne eq).elim
  · exact hit
  · exact (incompatible hd (hs v) d).elim
  · rw [he] at d
    exact (incompatible hd (hs w) d).elim

private theorem symBound (n : ℕ) : Fintype.card (Edge n) < (n+2)^2 := by
  rw [Sym2.card,Fintype.card_fin,Nat.choose_two_right]
  have h := Nat.div_le_self ((n+1)*n) 2
  simp only [Nat.add_sub_cancel]
  nlinarith

private theorem absentBudget {n r} (z : Z n)
    (hd : base n r + 1 < (univ.filter (fun b => z b = true)).card + n/r) :
    (absent z).card + 1 < quota n r + n/r := by
  classical
  let G := decoded z
  have sub : G.edgeFinset ∪ absent z ⊆ (⊤ : SimpleGraph (Fin n)).edgeFinset := by
    intro e he
    rcases mem_union.mp he with ha | ha
    · exact edgeFinset_mono (show G ≤ ⊤ from le_top) ha
    · exact edgeFinset_mono (show Gᶜ ≤ ⊤ from le_top) ha
  have dis : Disjoint G.edgeFinset (absent z) := by
    apply Finset.disjoint_left.mpr
    intro e
    induction e using Sym2.ind with
    | _ i j => simp [absent,G,mem_edgeFinset,mem_edgeSet]; tauto
  have h := card_le_card sub
  rw [card_union_of_disjoint dis,card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin] at h
  have hh := edge_bits z
  rw [ec_eq] at hh
  change _ ≤ G.edgeFinset.card at hh
  unfold base at hd
  unfold quota
  omega

private theorem skSub {n r} (z : Z n) (c : Fin n → Fin r)
    (hc : ∀ i j : Fin n, i.val < j.val → readBit z i j → c i ≠ c j) :
    skeleton c ⊆ absent z := by
  intro e
  induction e using Sym2.ind with
  | _ i j =>
    intro he
    obtain ⟨eq,ne⟩ := (memSk ..).mp he
    apply mem_edgeFinset.mpr
    apply (decoded z)ᶜ.mem_edgeSet.mpr
    refine ⟨ne,?_⟩
    rintro (⟨hl,h⟩ | ⟨hl,h⟩)
    · exact hc i j hl h eq
    · exact hc j i hl h eq.symm

private def test {n} (r : ℕ) (z : Z n) :=
  ∃ p ∈ range ((n+2)^2), checkPart r p (absent z)

private theorem testSpec {n r} (hr : 0 < r) (z : Z n)
    (hd : base n r + 1 < (univ.filter (fun b => z b = true)).card + n/r) :
    ¬test r z ↔ ∃ K : Finset (Fin n), K.card = r+1 ∧
      ∀ i ∈ K, ∀ j ∈ K, i.val < j.val → readBit z i j := by
  classical
  constructor
  · intro h
    by_contra hn
    obtain ⟨c,hc⟩ := solve hr z hn hd
    exact h ⟨_,mem_range.mpr ((card_le_univ _).trans_lt (symBound n)),certComplete hr c (skSub z c hc)⟩
  · rintro ⟨K,hk,hk'⟩ ⟨p,_,hp⟩
    obtain ⟨v,hv,w,hw,hn,hm⟩ := certSound (absentBudget z hd) hp K hk
    have ha := (decoded z)ᶜ.mem_edgeSet.mp (mem_edgeFinset.mp hm)
    apply ha.2
    rcases lt_or_gt_of_ne hn with hl | hl
    · exact Or.inl ⟨hl,hk' v hv w hw hl⟩
    · exact Or.inr ⟨hl,hk' w hw v hv hl⟩

private theorem widen {n a b} {P : Z n → Prop} (h : Make a P) (hab : a ≤ b) : Make b P := by
  intro g
  obtain ⟨u,hu,hv⟩ := h g
  refine ⟨u,compose hu (idle u 0) ?_,hv⟩
  simpa using Nat.pow_le_pow_right (by omega : 0 < n+2) hab

private theorem makeRead {n} (i j : Fin n) : Make 0 (fun z => ¬readBit z i j) := by
  classical
  let b := j.val*(j.val-1)/2+i.val
  by_cases hb : b < n*(n-1)/2
  · intro g
    refine ⟨g,idle g _,b,fun x => ?_⟩
    rw [runOld _ _ (by simpa using hb)]
    apply Bool.eq_iff_iff.mpr
    simp only [bit,decide_eq_true_eq,not_not,id_eq]
    rfl
  · apply changeP (makeConst True)
    intro x
    have h : (List.ofFn x).length ≤ b := by simp; omega
    change True ↔ ¬ (List.ofFn x).getD b false = true
    rw [List.getD_eq_default _ _ h]
    simp

private theorem makeMissing {n} (e : Edge n) : Make 0 (fun z => e ∈ absent z) := by
  induction e using Sym2.ind with
  | _ i j =>
    rcases lt_trichotomy i j with hl | rfl | hl
    · apply changeP (makeRead i j)
      intro x
      unfold absent
      rw [mem_edgeFinset,(decoded x)ᶜ.mem_edgeSet]
      change _ ↔ i ≠ j ∧ ¬((i < j ∧ _) ∨ (j < i ∧ _))
      simp [hl,hl.ne,hl.asymm]
    · apply changeP (makeConst False)
      intro x
      simp [absent]
    · apply changeP (makeRead j i)
      intro x
      unfold absent
      rw [mem_edgeFinset,(decoded x)ᶜ.mem_edgeSet]
      change _ ↔ i ≠ j ∧ ¬((i < j ∧ _) ∨ (j < i ∧ _))
      simp [hl,hl.ne',hl.asymm]

private theorem makePacked {n} (v w : Fin n) (e : Edge n) :
    Make 2 (fun z => packed (fun t => v ∈ t) (· ∈ absent z) (twist v w) e) := by
  by_cases h : v ∈ e <;> by_cases h' : v ∈ twist v w e
  · simpa [packed,h,h'] using widen (makeMissing e) (by decide : 0 ≤ 2)
  · simpa [packed,h,h'] using makeAnd (makeMissing e) (makeMissing (twist v w e))
  · simpa [packed,h,h'] using makeOr (makeMissing e) (makeMissing (twist v w e))
  · simpa [packed,h,h'] using widen (makeMissing e) (by decide : 0 ≤ 2)

private theorem makeScore {n} (v w : Fin n) (b : Bool) (k : ℕ) :
    Make 9 (fun z => k ≤ score (absent z) v w b) :=
  makeCount (a := 2) (b := 2) (pool v b) _ ((card_le_univ _).trans (symBound n).le)
    (fun e _ => makePacked v w e) k

private theorem makeSame {n} (r p : ℕ) (v w : Fin n) :
    Make 11 (fun z => sameCert r p (absent z) v w) :=
  makeOr (makeConst (v = w)) (makeScore v w true _)

private theorem makeDiff {n} (p : ℕ) (v w : Fin n) :
    Make 11 (fun z => diffCert p (absent z) v w) :=
  makeAnd (makeConst (v ≠ w)) (makeScore v w false _)

private theorem makeEvery {n a} (P : Fin n → Z n → Prop) (h : ∀ i, Make a (P i)) :
    Make (a+5) (fun z => ∀ i, P i z) := by
  simpa using makeAll (b := 1) univ P (by simp) (fun i _ => h i)

private theorem makeSome {n a} (P : Fin n → Z n → Prop) (h : ∀ i, Make a (P i)) :
    Make (a+5) (fun z => ∃ i, P i z) := by
  simpa using makeEx (b := 1) univ P (by simp) (fun i _ => h i)

private theorem makeLead {n} (p : ℕ) (v : Fin n) : Make 16 (fun z => lead p (absent z) v) := by
  let S := univ.filter (fun i : Fin n => i < v)
  have hs : S.card ≤ (n+2)^1 := (card_le_univ _).trans (by simp)
  simpa [S,lead] using makeAll S _ hs (fun i _ => makeDiff p v i)

private theorem makeLater {n} (r p : ℕ) (v : Fin n) : Make 16 (fun z => later r p (absent z) v) := by
  let S := univ.filter (fun i : Fin n => i < v)
  have hs : S.card ≤ (n+2)^1 := (card_le_univ _).trans (by simp)
  simpa [S,later] using makeEx S _ hs (fun i _ => makeSame r p v i)

private theorem makeCheck {n} (r p : ℕ) : Make 110 (fun z : Z n => checkPart r p (absent z)) := by
  have countC := makeCount (a := 16) (b := 1) (n := n) univ _ (by simp)
    (fun i _ => makeLater r p i) (n-r)
  have covers := makeEvery (n := n) _ (fun v =>
    makeSome _ (fun i => makeAnd (makeLead p i) (makeSame r p v i)))
  have edges := makeEvery (n := n) _ (fun v => makeEvery _ (fun w => makeEvery _ (fun i =>
    makeOr (makeConst (v = w)) (makeOr (makeMissing s(v,w))
      (makeOr (makeDiff p v i) (makeDiff p w i))))))
  exact widen (makeAnd countC (makeAnd covers edges)) (by decide)

private theorem makeTest {n} (r : ℕ) : Make 117 (fun z : Z n => test r z) :=
  makeEx (a := 110) (b := 2) (range ((n+2)^2)) _ (by simp) (fun p _ => makeCheck r p)

private theorem result {n r} (hr : 0 < r) :
    ∃ M : Circuit, PEqualNP.MetaComplexity.Monotone2 M ∧ M.size ≤ (n+2)^117 ∧
      ∀ z : Z n, base n r + 1 < (univ.filter (fun b => z b = true)).card + n/r →
      (M.eval (List.ofFn z) = true ↔ ∃ K : Finset (Fin n), K.card = r+1 ∧
        ∀ i ∈ K, ∀ j ∈ K, i.val < j.val → readBit z i j) := by
  obtain ⟨g,⟨s,hs,hok,hlen⟩,i,hi⟩ := makeTest (n := n) r []
  simp only [List.nil_append] at hs
  subst s
  refine ⟨⟨g,i⟩,?_,hlen,fun z hz => ?_⟩
  · intro u hu
    obtain ⟨h,hh⟩ := hok u hu
    exact ⟨by simpa [legal] using h,hh⟩
  · change (run g (List.ofFn z)).getD i false = true ↔ _
    have he : (run g (List.ofFn z)).getD i false = bit (test r) z := hi z
    rw [he]
    simpa only [bit,decide_eq_true_eq] using testSpec hr z hz

end PEqualNP.Outside.L_clb_845

theorem PEqualNP.Outside.L_clb_845 : ∃ c : ℕ, ∀ N r : ℕ, 1 ≤ r → 2 * r + 1 ≤ N →
  ∃ M : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 M ∧
    M.size ≤ (N + 2) ^ c ∧
    ∀ z : Fin (N * (N - 1) / 2) → Bool,
      N * (N - 1) / 2 - (N % r) * ((N / r + 1) * (N / r) / 2)
          - (r - N % r) * ((N / r) * (N / r - 1) / 2) + 1 <
        (Finset.univ.filter (fun b : Fin (N * (N - 1) / 2) => z b = true)).card + N / r →
      (M.eval (List.ofFn z) = true ↔
        ∃ K : Finset (Fin N), K.card = r + 1 ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) →
          (List.ofFn z).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) := by
  refine ⟨117, fun N r hr _ => ?_⟩
  obtain ⟨M, hm, hs, hv⟩ := L_clb_845.result (n := N) (r := r) hr
  refine ⟨M, hm, hs, fun z hd => hv z ?_⟩
  simpa only [L_clb_845.base, Nat.choose_two_right, Nat.add_sub_cancel] using hd
