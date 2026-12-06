import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2744_aux

variable {A V P : Type} [DecidableEq A] [DecidableEq V] [DecidableEq P]

def atV (v j : V) : Int := if v = j then 1 else 0

def mass {I : Type} (S : Finset I) (f : I → V) (j : V) := ∑ i ∈ S, atV (f i) j

theorem mass_card {I : Type} (S : Finset I) (f : I → V) (j : V) :
    mass S f j = ((S.filter (fun i => f i = j)).card : Int) := by
  simp [mass, atV, Finset.sum_boole]

def net (D : Finset A) (s t : A → V) (j : V) := ∑ e ∈ D, (atV (s e) j - atV (t e) j)

omit [DecidableEq P] in
theorem route (s t : A → V) (port : P → V) (L R : Finset P) (D : Finset A) (u : V)
    (hbal : ∀ v, net D s t v = atV u v + mass L port v - mass R port v) :
    ∃ j ∈ R, ∃ H ⊆ D, ∀ v, net H s t v = atV u v - atV (port j) v := by
  classical
  by_cases hit : ∃ j ∈ R, port j = u
  · obtain ⟨j,hj,rfl⟩ := hit
    exact ⟨j,hj,∅,Finset.empty_subset _, by simp [net]⟩
  have emptyR : R.filter (fun j => port j = u) = ∅ := by
    apply Finset.filter_false_of_mem
    intro i hi h
    exact hit ⟨i,hi,h⟩
  have pos : 0 < net D s t u := by
    rw [hbal, mass_card, mass_card, emptyR]
    simp [atV]
    omega
  have hex : ∃ e ∈ D, s e = u := by
    by_contra! hn
    have h₁ : D.filter (fun e => s e = u) = ∅ := Finset.filter_false_of_mem hn
    change 0 < ∑ e ∈ D, (atV (s e) u - atV (t e) u) at pos
    rw [Finset.sum_sub_distrib] at pos
    change 0 < mass D s u - mass D t u at pos
    rw [mass_card, mass_card, h₁] at pos
    simp at pos
    omega
  obtain ⟨e,he,hs⟩ := hex
  have hdel (v : V) : net (D.erase e) s t v + (atV (s e) v - atV (t e) v) = net D s t v :=
    Finset.sum_erase_add _ _ he
  have hnew (v : V) : net (D.erase e) s t v = atV (t e) v + mass L port v - mass R port v := by
    have := hdel v
    rw [hs,hbal] at this
    omega
  obtain ⟨j,hj,H,hH,hv⟩ := route s t port L R (D.erase e) (t e) hnew
  have hnot : e ∉ H := fun h => Finset.notMem_erase _ _ (hH h)
  refine ⟨j,hj,insert e H,Finset.insert_subset he (hH.trans (Finset.erase_subset _ _)),?_⟩
  intro v
  simp only [net, Finset.sum_insert hnot]
  have := hv v
  unfold net at this
  rw [this, hs]
  abel
termination_by D.card
decreasing_by exact Finset.card_erase_lt_of_mem he

theorem pair (s t : A → V) (port : P → V) (D : Finset A) (L R : Finset P) (hd : Disjoint L R)
    (hbal : ∀ v, net D s t v = mass L port v - mass R port v)
    (hc : L.card = R.card) :
    ∃ (π : Equiv.Perm P) (H : P → Finset A), L.image π = R ∧
      (∀ i, i ∉ L → i ∉ R → π i = i) ∧
      (∀ i ∈ L, H i ⊆ D ∧ ∀ v, net (H i) s t v = atV (port i) v - atV (port (π i)) v) ∧
      ∀ i ∈ L, ∀ j ∈ L, i ≠ j → Disjoint (H i) (H j) := by
  classical
  by_cases hn : L.Nonempty
  · obtain ⟨i,hi⟩ := hn
    have hrem (v : V) : mass (L.erase i) port v + atV (port i) v = mass L port v :=
      Finset.sum_erase_add _ _ hi
    obtain ⟨j,hj,U,hU,hpath⟩ := route s t port (L.erase i) R D (port i) (fun v => by
      rw [hbal, ← hrem v]; abel)
    have herr (v : V) : mass (R.erase j) port v + atV (port j) v = mass R port v :=
      Finset.sum_erase_add _ _ hj
    have hb (v : V) : net (D \ U) s t v = mass (L.erase i) port v - mass (R.erase j) port v := by
      have hw : net (D \ U) s t v + net U s t v = net D s t v := Finset.sum_sdiff hU
      rw [hpath, hbal, ← hrem v, ← herr v] at hw
      omega
    have hd' := hd.mono (Finset.erase_subset i L) (Finset.erase_subset j R)
    have hc' : (L.erase i).card = (R.erase j).card := by
      rw [Finset.card_erase_of_mem hi,Finset.card_erase_of_mem hj,hc]
    obtain ⟨π,H,hπ,hfix,hH,hD⟩ := pair s t port (D \ U) (L.erase i) (R.erase j) hd' hb hc'
    have ij : i ≠ j := fun h => Finset.disjoint_left.mp hd hi (h ▸ hj)
    have fj : π j = j := hfix j (fun h => Finset.disjoint_left.mp hd (Finset.mem_erase.mp h).2 hj) (by simp)
    let π' := (Equiv.swap i j).trans π
    let H' := fun x => if x = i then U else H x
    have ei : π' i = j := by simp [π',fj]
    have eo (x : P) (hx : x ≠ i) (hy : x ≠ j) : π' x = π x := by simp [π',Equiv.swap_apply_of_ne_of_ne hx hy]
    have eL (x : P) (hx : x ∈ L) (hne : x ≠ i) : π' x = π x := eo x hne (fun h => Finset.disjoint_left.mp hd hx (h ▸ hj))
    refine ⟨π',H',?_,?_,?_,?_⟩
    · have he : (L.erase i).image π' = (L.erase i).image π :=
        Finset.image_congr (fun x hx => eL x (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hx).1)
      calc
        L.image π' = (insert i (L.erase i)).image π' := by rw [Finset.insert_erase hi]
        _ = R := by rw [Finset.image_insert,he,hπ,ei,Finset.insert_erase hj]
    · intro x hx hy
      rw [eo x (fun h => hx (h ▸ hi)) (fun h => hy (h ▸ hj))]
      exact hfix x (fun h => hx (Finset.mem_erase.mp h).2) (fun h => hy (Finset.mem_erase.mp h).2)
    · intro x hx
      by_cases eq : x = i
      · subst x
        simpa [H',ei] using And.intro hU hpath
      · have hh := hH x (Finset.mem_erase.mpr ⟨eq,hx⟩)
        simpa [H',eq,eL x hx eq] using And.intro (hh.1.trans Finset.sdiff_subset) hh.2
    · intro x hx y hy hxy
      have dis (z : P) (hz : z ∈ L) (hne : z ≠ i) : Disjoint U (H z) := by
        apply Finset.disjoint_left.mpr
        intro e he he'
        exact (Finset.mem_sdiff.mp ((hH z (Finset.mem_erase.mpr ⟨hne,hz⟩)).1 he')).2 he
      by_cases ex : x = i
      · subst x
        simpa [H',Ne.symm hxy] using dis y hy hxy.symm
      by_cases ey : y = i
      · subst y
        simpa [H',ex] using (dis x hx ex).symm
      simpa [H',ex,ey] using hD x (Finset.mem_erase.mpr ⟨ex,hx⟩) y (Finset.mem_erase.mpr ⟨ey,hy⟩) hxy
  · have hl := Finset.not_nonempty_iff_eq_empty.mp hn
    have hr : R = ∅ := Finset.card_eq_zero.mp (by simpa [hl] using hc.symm)
    exact ⟨Equiv.refl _,fun _ => ∅,by simp [hl,hr],by simp,by simp [hl],by simp [hl]⟩
termination_by L.card
decreasing_by exact Finset.card_erase_lt_of_mem hi

def diff (F G : Finset A) := (F \ G) ∪ (G \ F)

def changeW (F : Finset A) (w : A → Int) (e : A) := if e ∈ F then -w e else w e

theorem delta [Fintype A] (F U : Finset A) (w : A → Int) :
    ∑ e ∈ diff F U, w e = (∑ e ∈ F, w e) + ∑ e ∈ U, changeW F w e := by
  rw [← Finset.sum_ite_mem_eq (diff F U) w, ← Finset.sum_ite_mem_eq F w,
    ← Finset.sum_ite_mem_eq U (changeW F w), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : e ∈ F <;> by_cases u : e ∈ U <;> simp [diff,changeW,h,u]

theorem difference [Fintype A] (F G : Finset A) (w : A → Int) :
    ∑ e ∈ diff F G, changeW F w e = (∑ e ∈ G, w e) - ∑ e ∈ F, w e := by
  rw [← Finset.sum_ite_mem_eq (diff F G) (changeW F w), ← Finset.sum_ite_mem_eq G w,
    ← Finset.sum_ite_mem_eq F w, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : e ∈ F <;> by_cases u : e ∈ G <;> simp [diff,changeW,h,u]

theorem diff_sums [Fintype A] (F G : Finset A) (w : A → Int) :
    (∑ e ∈ F \ G, w e) - ∑ e ∈ G \ F, w e = (∑ e ∈ F, w e) - ∑ e ∈ G, w e := by
  rw [← Finset.sum_ite_mem_eq (F \ G) w, ← Finset.sum_ite_mem_eq (G \ F) w,
    ← Finset.sum_ite_mem_eq F w, ← Finset.sum_ite_mem_eq G w]
  simp only [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : e ∈ F <;> by_cases u : e ∈ G <;> simp [h,u]

omit [DecidableEq P] in
theorem total_mass [Fintype V] (S : Finset P) (port : P → V) : ∑ v, mass S port v = (S.card : Int) := by
  classical
  unfold mass
  rw [Finset.sum_comm]
  simp [atV]

omit [DecidableEq A] in
theorem total_net [Fintype V] (D : Finset A) (s t : A → V) : ∑ v, net D s t v = 0 := by
  unfold net
  rw [Finset.sum_comm]
  simp [Finset.sum_sub_distrib,atV]

def revS (F : Finset A) (s t : A → V) (e : A) := if e ∈ F then t e else s e

theorem dir (F : Finset A) (s t : A → V) (e : A) (v : V) :
    atV (revS F s t e) v - atV (revS F t s e) v =
      changeW F (fun e => atV (s e) v - atV (t e) v) e := by
  by_cases h : e ∈ F <;> simp [revS, changeW,h]

theorem diff_net [Fintype A] (F G : Finset A) (s t : A → V) (v : V) :
    net (diff F G) (revS F s t) (revS F t s) v = net G s t v - net F s t v := by
  simpa only [net,dir] using difference F G (fun e => atV (s e) v - atV (t e) v)

theorem swap_sum (S T X Y : Finset P) (hx : X ⊆ S \ T) (hy : Y ⊆ T \ S) (w : P → Int) :
    ∑ e ∈ (S \ X) ∪ Y, w e = (∑ e ∈ S, w e) + (∑ e ∈ Y, w e) - ∑ e ∈ X, w e := by
  have hd : Disjoint (S \ X) Y := Finset.disjoint_left.mpr (fun _ h h' =>
    (Finset.mem_sdiff.mp (hy h')).2 (Finset.mem_sdiff.mp h).1)
  have hsub : X ⊆ S := hx.trans Finset.sdiff_subset
  have := Finset.sum_sdiff (f := w) hsub
  rw [Finset.sum_union hd]
  omega

theorem switched [Fintype A] (F G U : Finset A) (hu : U ⊆ diff F G) (w : A → Int) :
    (∑ e ∈ diff F U, w e) = (∑ e ∈ F, w e) + ∑ e ∈ U, changeW F w e ∧
    (∑ e ∈ diff G U, w e) = (∑ e ∈ G, w e) - ∑ e ∈ U, changeW F w e := by
  refine ⟨delta _ _ _, ?_⟩
  rw [delta,sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro e he
  have h := hu he
  by_cases hf : e ∈ F <;> by_cases hg : e ∈ G <;> simp_all [diff,changeW]

def flow (F : Finset A) (S : Finset P) (s t : A → V) (port : P → V) (b : V → Int) :=
  ∀ j, net F s t j + mass S port j = b j

theorem main [Fintype A] [Fintype V] (s t : A → V) (port : P → V) (b : V → Int)
    (w : A → Int) (price : P → Int) (F G : Finset A) (S T : Finset P)
    [Fintype P] (hf : flow F S s t port b) (hg : flow G T s t port b) :
    ∃ (π : Equiv.Perm P) (δ : P → Int), (S \ T).image π = T \ S ∧
    ∀ X ⊆ S \ T, let Y := X.image π
      ∃ F' G', flow F' ((S \ X) ∪ Y) s t port b ∧ flow G' ((T \ Y) ∪ X) s t port b ∧
      F' ∪ G' = F ∪ G ∧ F' ∩ G' = F ∩ G ∧
      (∑ e ∈ F', w e) + (∑ i ∈ (S \ X) ∪ Y, price i) =
        ((∑ e ∈ F, w e) + ∑ i ∈ S, price i) + ∑ i ∈ X, δ i ∧
      (∑ e ∈ G', w e) + (∑ i ∈ (T \ Y) ∪ X, price i) =
        ((∑ e ∈ G, w e) + ∑ i ∈ T, price i) - ∑ i ∈ X, δ i := by
  classical
  let D := diff F G
  let L := S \ T
  let R := T \ S
  let s' := revS F s t
  let t' := revS F t s
  have hb (v : V) : net D s' t' v = mass L port v - mass R port v := by
    rw [diff_net]
    have h := diff_sums S T (fun i => atV (port i) v)
    change mass L port v - mass R port v = mass S port v - mass T port v at h
    have := hf v
    have := hg v
    omega
  have hc : L.card = R.card := by
    have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hb i)
    rw [total_net,Finset.sum_sub_distrib,total_mass,total_mass] at h
    omega
  have hd : Disjoint L R := Finset.disjoint_left.mpr (fun _ h h' => (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp h').1)
  obtain ⟨π,H,hπ,_,hH,hdis⟩ := pair s' t' port D L R hd hb hc
  refine ⟨π,fun i => (∑ e ∈ H i, changeW F w e) + price (π i) - price i,hπ,?_⟩
  intro X hX
  dsimp only
  let Y := X.image π
  let U := X.biUnion H
  have hY : Y ⊆ R := hπ ▸ Finset.image_subset_image hX
  have hU : U ⊆ D := by
    intro e he
    obtain ⟨i,hi,he⟩ := Finset.mem_biUnion.mp he
    exact (hH i (hX hi)).1 he
  have hsum (w' : A → Int) : ∑ e ∈ U, w' e = ∑ i ∈ X, ∑ e ∈ H i,w' e :=
    Finset.sum_biUnion (fun i hi j hj hij => hdis i (hX hi) j (hX hj) hij)
  have himg (g : P → Int) : ∑ j ∈ Y, g j = ∑ i ∈ X,g (π i) := Finset.sum_image π.injective.injOn
  have hnet (v : V) : net U s' t' v = mass X port v - mass Y port v := by
    rw [net,hsum]
    change (∑ i ∈ X, net (H i) s' t' v) = _
    rw [Finset.sum_congr rfl (fun i hi => (hH i (hX hi)).2 v)]
    simp only [mass, himg, Finset.sum_sub_distrib]
  refine ⟨diff F U,diff G U,?_,?_,?_,?_,?_,?_⟩
  · intro v
    have h := (switched F G U hU (fun e => atV (s e) v - atV (t e) v)).1
    have hm := swap_sum S T X Y hX hY (fun i => atV (port i) v)
    have hn := hnet v
    simp only [s',t',net,dir] at hn
    have hh := hf v
    unfold net mass at *
    dsimp only [Y] at hm hn ⊢
    omega
  · intro v
    have h := (switched F G U hU (fun e => atV (s e) v - atV (t e) v)).2
    have hm := swap_sum T S Y X hY hX (fun i => atV (port i) v)
    have hn := hnet v
    simp only [s',t',net,dir] at hn
    have hh := hg v
    unfold net mass at *
    dsimp only [Y] at hm hn ⊢
    omega
  · ext e
    have hh : e ∈ U → e ∈ diff F G := fun h => hU h
    simp only [diff,Finset.mem_union,Finset.mem_sdiff] at *
    tauto
  · ext e
    have hh : e ∈ U → e ∈ diff F G := fun h => hU h
    simp only [diff,Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff] at *
    tauto
  · have h := (switched F G U hU w).1
    have h' := swap_sum S T X Y hX hY price
    rw [hsum] at h
    rw [himg] at h'
    dsimp only [Y] at h'
    simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib]
    omega
  · have h := (switched F G U hU w).2
    have h' := swap_sum T S Y X hY hX price
    rw [hsum] at h
    rw [himg] at h'
    dsimp only [Y] at h'
    simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib]
    omega

omit [DecidableEq A] [DecidableEq P] in
theorem flow_eq (F : Finset A) (S : Finset P) (s t : A → V) (port : P → V) (b : V → Int) :
    flow F S s t port b ↔ ∀ j,
      ((F.filter (fun e => s e = j)).card : Int) + ((S.filter (fun i => port i = j)).card : Int) =
        ((F.filter (fun e => t e = j)).card : Int) + b j := by
  have h (j : V) : net F s t j = mass F s j - mass F t j := Finset.sum_sub_distrib _ _
  simp only [flow,h,mass_card]
  exact forall_congr' (fun _ => by omega)

theorem concrete :
∀ (p v a : Nat), let P := Fin p
  ∀ (tail head : Fin a → Fin v) (port : P → Fin v) (supply : Fin v → Int) (w : Fin a → Int) (price : P → Int),
    let flow := fun (F : Finset (Fin a)) (T : Finset P) =>
      ∀ j : Fin v,
        ((F.filter (fun e => tail e = j)).card : Int) + ((T.filter (fun i => port i = j)).card : Int) =
        ((F.filter (fun e => head e = j)).card : Int) + supply j
    let cost := fun (F : Finset (Fin a)) (T : Finset P) => (∑ e ∈ F, w e) + ∑ i ∈ T, price i
    ∀ (F G : Finset (Fin a)) (S T : Finset P), flow F S → flow G T →
      ∃ (π : Equiv.Perm P) (δ : P → Int), (S \ T).image π = T \ S ∧
        ∀ X : Finset P, X ⊆ S \ T →
          let Y := X.image π
          let S' := (S \ X) ∪ Y
          let T' := (T \ Y) ∪ X
          ∃ F' G' : Finset (Fin a), flow F' S' ∧ flow G' T' ∧
            F' ∪ G' = F ∪ G ∧ F' ∩ G' = F ∩ G ∧
            cost F' S' = cost F S + ∑ i ∈ X, δ i ∧
            cost G' T' = cost G T - ∑ i ∈ X, δ i := by
  dsimp only
  intro p v a s t port b w price F G S T hf hg
  simpa only [flow_eq] using main s t port b w price F G S T ((flow_eq ..).mpr hf) ((flow_eq ..).mpr hg)

end PEqualNP.Outside.L_lib_2744_aux

theorem PEqualNP.Outside.L_lib_2744 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (p v a : Nat), let P := Fin p
  ∀ (tail head : Fin a → Fin v) (port : P → Fin v) (supply : Fin v → Int) (w : Fin a → Int) (price : P → Int),
    let flow := fun (F : Finset (Fin a)) (T : Finset P) =>
      ∀ j : Fin v,
        ((F.filter (fun e => tail e = j)).card : Int) + ((T.filter (fun i => port i = j)).card : Int) =
        ((F.filter (fun e => head e = j)).card : Int) + supply j
    let cost := fun (F : Finset (Fin a)) (T : Finset P) => (∑ e ∈ F, w e) + ∑ i ∈ T, price i
    ∀ (F G : Finset (Fin a)) (S T : Finset P), flow F S → flow G T →
      ∃ (π : Equiv.Perm P) (δ : P → Int), (S \ T).image π = T \ S ∧
        ∀ X : Finset P, X ⊆ S \ T →
          let Y := X.image π
          let S' := (S \ X) ∪ Y
          let T' := (T \ Y) ∪ X
          ∃ F' G' : Finset (Fin a), flow F' S' ∧ flow G' T' ∧
            F' ∪ G' = F ∪ G ∧ F' ∩ G' = F ∩ G ∧
            cost F' S' = cost F S + ∑ i ∈ X, δ i ∧
            cost G' T' = cost G T - ∑ i ∈ X, δ i := by
  dsimp only
  intro p v a s t port b w price F G S T
  convert! PEqualNP.Outside.L_lib_2744_aux.concrete p v a s t port b w price F G S T using 0
  congr!
