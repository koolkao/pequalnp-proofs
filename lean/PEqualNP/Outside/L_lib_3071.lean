import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3071_aux

abbrev V (n : Nat) := Fin n
abbrev S (n : Nat) := Finset (V n) × Finset (V n)

def rank {n} (x : S n) := x.1.card + x.2.card
def bag {n} (x : S n) := (x.1 \ x.2).card
def dist {n} (a b : Finset (V n)) := (a \ b).card + (b \ a).card
def step {n} (x y : S n) := dist x.1 y.1 + dist x.2 y.2 = 1
def clear {n} (adj : V n → V n → Prop) (x : S n) :=
  ∀ v ∈ x.2, ∀ w, adj v w → w ∈ x.1
def valid {n} (adj : V n → V n → Prop) (x : S n) := x.2 ⊆ x.1 ∧ clear adj x
def cut {n} (adj : V n → V n → Prop) (r : Nat) :=
  ∀ x : S n, valid adj x → x.2.Nonempty → x.1 ≠ Finset.univ → r ≤ bag x
def g (n r q : Nat) := if q ≤ r then q else if 2*n-q ≤ r then 2*n-q else r+(q+r)%2
def pre {n} (pos : V n ≃ V n) (q : Nat) := Finset.univ.filter fun v => (pos v).val < q
noncomputable def bd {n} (adj : V n → V n → Prop) (I : Finset (V n)) := by
  classical
  exact I.filter (fun v => ∃ w ∉ I, adj v w)
def layout {n} (adj : V n → V n → Prop) (r : Nat) :=
  ∃ pos : V n ≃ V n, ∀ q, (bd adj (pre pos q)).card ≤ r

theorem rank_le {n} (x : S n) : rank x ≤ 2*n := by
  have h := Finset.card_le_univ x.1
  have h' := Finset.card_le_univ x.2
  simp only [Fintype.card_fin] at *
  unfold rank
  omega

theorem rank_zero {n} {x : S n} (h : rank x = 0) : x = (∅,∅) := by
  simp [rank] at h
  exact Prod.ext h.1 h.2

theorem rank_top {n} {x : S n} (h : rank x = 2*n) : x = (Finset.univ,Finset.univ) := by
  have h1 := Finset.card_le_univ x.1
  have h2 := Finset.card_le_univ x.2
  simp only [Fintype.card_fin] at *
  unfold rank at h
  apply Prod.ext <;> apply Finset.eq_univ_of_card <;> simp only [Fintype.card_fin] <;> omega

theorem g_step {n r q} (_hr : 0 < r) (h : r < n) (hq : q < 2*n) :
    (g n r (q+1) = g n r q+1 ∧ g n r q ≤ r) ∨
    (g n r q = g n r (q+1)+1 ∧ (r < g n r q ∨ q+g n r q = 2*n)) := by
  unfold g
  split_ifs <;> omega

theorem g_small {n r q} (hr : 0 < r) (h : r < n) (hq : 1 < q) (hu : q < 2*n) :
    (2 ≤ g n r q ∧ 0 < g n r (q-1)) ∨ (0 < g n r q ∧ 2 ≤ g n r (q-1)) := by
  unfold g
  split_ifs <;> omega

theorem g_bound {n r} {adj : V n → V n → Prop} (hr : r < n) (hc : cut adj r) {x : S n}
    (hv : valid adj x) : g n r (rank x) ≤ bag x := by
  have hb : bag x = x.1.card - x.2.card := Finset.card_sdiff_of_subset hv.1
  have hcard := Finset.card_le_card hv.1
  have hu := Finset.card_le_univ x.1
  simp only [Fintype.card_fin] at hu
  by_cases he : x.2 = ∅
  · simp [rank,hb,he,g]
    split_ifs <;> omega
  by_cases ht : x.1 = Finset.univ
  · simp [rank,hb,ht,g]
    split_ifs <;> omega
  have hh := hc x hv (Finset.nonempty_iff_ne_empty.mpr he) ht
  unfold g rank
  split_ifs <;> omega

theorem dist_zero {n} {a b : Finset (V n)} (h : dist a b = 0) : a=b := by
  simp [dist] at h
  exact Finset.Subset.antisymm h.1 h.2

theorem dist_one {n} {a b : Finset (V n)} (h : dist a b = 1) :
    (∃ v ∉ a, b = insert v a) ∨ (∃ v ∉ b, a = insert v b) := by
  unfold dist at h
  have aux (a b : Finset (V n)) (e : (a \ b).card=0) (f : (b \ a).card=1) :
      ∃ v ∉ a, b = insert v a := by
    have sub : a ⊆ b := by simpa using e
    obtain ⟨v,hv⟩ := Finset.card_eq_one.mp f
    have hh : v ∈ b \ a := hv ▸ Finset.mem_singleton_self v
    refine ⟨v,(Finset.mem_sdiff.mp hh).2,?_⟩
    rw [← Finset.singleton_union,← hv,Finset.sdiff_union_of_subset sub]
  by_cases he : (a \ b).card=0
  · exact Or.inl (aux _ _ he (by omega))
  · exact Or.inr (aux _ _ (by omega) (by omega))

def grows {n} (x y : S n) :=
  (∃ v ∉ x.1, y.1 = insert v x.1 ∧ y.2 = x.2) ∨
  (∃ v ∉ x.2, y.2 = insert v x.2 ∧ y.1 = x.1)

theorem step_grows {n} {x y : S n} (hh : step x y) : grows x y ∨ grows y x := by
  unfold step at hh
  by_cases h1 : dist x.1 y.1 = 1
  · have he := dist_zero (show dist x.2 y.2 = 0 by omega)
    rcases dist_one h1 with ⟨v,hv,hi⟩ | ⟨v,hv,hi⟩
    · exact Or.inl (Or.inl ⟨v,hv,hi,he.symm⟩)
    · exact Or.inr (Or.inl ⟨v,hv,hi,he⟩)
  · have he := dist_zero (show dist x.1 y.1 = 0 by omega)
    rcases dist_one (show dist x.2 y.2 = 1 by omega) with ⟨v,hv,hi⟩ | ⟨v,hv,hi⟩
    · exact Or.inl (Or.inr ⟨v,hv,hi,he.symm⟩)
    · exact Or.inr (Or.inr ⟨v,hv,hi,he⟩)

theorem grows_rank {n} {x y : S n} (hh : grows x y) : rank y = rank x+1 := by
  rcases hh with ⟨v,hv,hi,he⟩ | ⟨v,hv,hi,he⟩ <;> simp [rank,hi,he,hv] <;> omega

theorem grows_step {n} {x y : S n} (hh : grows x y) : step x y := by
  rcases hh with ⟨v,hv,hi,he⟩ | ⟨v,hv,hi,he⟩ <;> simp [step,dist,hi,he,hv]

def walk {n} (adj : V n → V n → Prop) (k : Nat) (P : Nat → S n) :=
  P 0 = (∅,∅) ∧ P k = (Finset.univ,Finset.univ) ∧
  (∀ t ≤ k, valid adj (P t)) ∧ ∀ t < k, step (P t) (P (t+1))

def cost {n} (p : Nat → Nat) (k : Nat) (P : Nat → S n) :=
  (Finset.range (k+1)).sum fun t => p (bag (P t))
def base (n r : Nat) (p : Nat → Nat) (q : Nat) :=
  (Finset.range (q+1)).sum fun t => p (g n r t)

theorem mem_pre {n q} {pos : V n ≃ V n} {v : V n} : v ∈ pre pos q ↔ (pos v).val < q := by
  simp [pre]

theorem pre_top {n q} (pos : V n ≃ V n) (h : n ≤ q) : pre pos q = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro v
  exact mem_pre.mpr (lt_of_lt_of_le (pos v).isLt h)

theorem pre_next {n q} (pos : V n ≃ V n) (h : q < n) :
    pre pos (q+1) = insert (pos.symm ⟨q,h⟩) (pre pos q) := by
  ext v
  simp only [mem_pre,Finset.mem_insert]
  have he : v = pos.symm ⟨q,h⟩ ↔ (pos v).val = q := by
    rw [← pos.apply_eq_iff_eq, pos.apply_symm_apply, Fin.ext_iff]
  rw [he]
  omega

theorem bd_bag {n} {adj : V n → V n → Prop} {x : S n} (hv : valid adj x) :
    bd adj x.1 ⊆ x.1 \ x.2 := by
  classical
  intro v hh
  obtain ⟨hi,w,hw,ha⟩ := Finset.mem_filter.mp hh
  exact Finset.mem_sdiff.mpr ⟨hi,fun hf => hw (hv.2 v hf w ha)⟩

def hist {n} (adj : V n → V n → Prop) (r : Nat) (I : Finset (V n)) :=
  ∃ pos : V n ≃ V n, pre pos I.card = I ∧ ∀ q < I.card, (bd adj (pre pos q)).card ≤ r

theorem hist_empty {n} (adj : V n → V n → Prop) (r : Nat) : hist adj r ∅ := by
  refine ⟨Equiv.refl _, ?_, ?_⟩ <;> simp [pre]

theorem hist_insert {n r} {adj : V n → V n → Prop} {I : Finset (V n)} {v}
    (hI : hist adj r I) (hv : v ∉ I) (hb : (bd adj I).card ≤ r) : hist adj r (insert v I) := by
  classical
  obtain ⟨p,hp,hb'⟩ := hI
  have hv' : I.card ≤ (p v).val := by
    rw [← hp,mem_pre] at hv
    omega
  let j : Fin n := ⟨I.card,lt_of_le_of_lt hv' (p v).isLt⟩
  let e := p.trans (Equiv.swap (p v) j)
  have he (q : Nat) (hq : q ≤ I.card) : pre e q = pre p q := by
    ext w
    simp only [mem_pre]
    change ((Equiv.swap (p v) j) (p w)).val < q ↔ _
    by_cases h : p w = p v
    · rw [h, Equiv.swap_apply_left]
      change I.card < q ↔ _
      omega
    by_cases h' : p w = j
    · rw [h',Equiv.swap_apply_right]
      change _ ↔ I.card < q
      omega
    rw [Equiv.swap_apply_of_ne_of_ne h h']
  have ev : e v = j := Equiv.swap_apply_left ..
  refine ⟨e,?_,?_⟩
  · rw [Finset.card_insert_of_notMem hv,pre_next (q := I.card) e j.isLt,he I.card le_rfl,hp]
    have hij : e.symm j = v := e.symm_apply_eq.mpr ev.symm
    rw [show (⟨I.card,j.isLt⟩ : Fin n) = j by rfl,hij]
  · intro q hq
    rw [Finset.card_insert_of_notMem hv] at hq
    rw [he _ (by omega)]
    by_cases h : q = I.card
    · simpa [h,hp] using hb
    · exact hb' q (by omega)

theorem hist_top {n r} {adj : V n → V n → Prop} (hI : hist adj r Finset.univ) : layout adj r := by
  obtain ⟨p,_,hh⟩ := hI
  refine ⟨p,fun q => ?_⟩
  by_cases hq : q < n
  · exact hh q (by simpa using hq)
  · rw [pre_top p (by omega)]
    simp [bd]

theorem base_next {n r p} (q : Nat) :
    base n r p (q+1) = base n r p q + p (g n r (q+1)) := by
  exact Finset.sum_range_succ ..

theorem penalty {n r q} (hr : 0 < r) (hn : r < n) (hq : q < 2*n)
    {p : Nat → Nat} (hp : StrictMono p) :
    p 0 + p 1 ≤ p (g n r q) + p (g n r (q+1)) ∧
    (p 0 + p 1 = p (g n r q) + p (g n r (q+1)) → q=0 ∨ q+1=2*n) := by
  rcases g_step hr hn hq with ⟨he,_⟩ | ⟨he,_⟩
  all_goals
    constructor
    · first
      | rw [he]; exact Nat.add_le_add (hp.monotone (Nat.zero_le _)) (hp.monotone (by omega))
      | rw [he,Nat.add_comm (p (_+1))]; exact Nat.add_le_add (hp.monotone (Nat.zero_le _)) (hp.monotone (by omega))
    · intro hh
      by_contra! hf
      have small := g_small hr hn (q := q+1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at small
      rcases small with ⟨a,b⟩ | ⟨a,b⟩
      · have := hp.monotone a
        have := hp b
        have := hp (by decide : 1 < 2)
        omega
      · have := hp a
        have := hp.monotone b
        have := hp (by decide : 1 < 2)
        omega

theorem up_hist {n r} {adj : V n → V n → Prop} (hr : 0 < r) (hn : r < n)
    {x y : S n} (hg : grows x y) (hx : valid adj x) (hy : valid adj y)
    (bx : bag x = g n r (rank x)) (by' : bag y = g n r (rank y))
    (hh : hist adj r x.1) : hist adj r y.1 := by
  have rk := grows_rank hg
  rcases hg with ⟨v,hv,iy,fy⟩ | ⟨v,hv,fy,iy⟩
  · rw [iy]
    apply hist_insert hh hv
    have h1 := Finset.card_le_card (bd_bag hx)
    change _ ≤ bag x at h1
    have gr := g_step hr hn (q := rank x) (by have := rank_le y; omega)
    have hci := Finset.card_le_card hx.1
    have hbx : bag x = x.1.card-x.2.card := Finset.card_sdiff_of_subset hx.1
    have hby : bag y = x.1.card+1-x.2.card := by
      rw [bag,Finset.card_sdiff_of_subset hy.1,iy,fy,Finset.card_insert_of_notMem hv]
    rw [rk] at by'
    rcases gr with h | h <;> omega
  · rwa [iy]

theorem necessary {n r} {adj : V n → V n → Prop} (hr : 0 < r) (hn : r < n) (hc : cut adj r)
    {p : Nat → Nat} (hp : StrictMono p) {P : Nat → S n} {k} (hw : walk adj k P) :
    ∀ t ≤ k, ∃ j, t = rank (P t) + 2*j ∧
      base n r p (rank (P t)) + j*(p 0+p 1) ≤ cost p t P ∧
      (base n r p (rank (P t)) + j*(p 0+p 1) = cost p t P →
        layout adj r ∨ (bag (P t) = g n r (rank (P t)) ∧ hist adj r (P t).1)) := by
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨0,?_,?_,?_⟩ <;> simp [hw.1,rank,base,cost,bag,g,hist_empty]
  | succ t ih =>
    intro ht
    obtain ⟨j,tj,bnd,eq⟩ := ih (by omega)
    have hx := hw.2.2.1 t (by omega)
    have hy := hw.2.2.1 (t+1) ht
    have gy := g_bound hn hc hy
    have py := hp.monotone gy
    have pc : cost p (t+1) P = cost p t P + p (bag (P (t+1))) := Finset.sum_range_succ ..
    rcases step_grows (hw.2.2.2 t (by omega)) with up | down
    · have dr := grows_rank up
      have db : base n r p (rank (P (t+1))) = base n r p (rank (P t)) + p (g n r (rank (P (t+1)))) := by
        rw [dr,base_next]
      refine ⟨j,by omega,by omega,fun he => ?_⟩
      have tight : bag (P (t+1)) = g n r (rank (P (t+1))) := hp.injective (by omega)
      rcases eq (by omega) with hl | ⟨bx,hh⟩
      · exact Or.inl hl
      · exact Or.inr ⟨tight,up_hist hr hn up hx hy bx tight hh⟩
    · have dr := grows_rank down
      have db : base n r p (rank (P t)) = base n r p (rank (P (t+1))) + p (g n r (rank (P t))) := by
        rw [dr,base_next]
      have pen := penalty hr hn (q := rank (P (t+1))) (by have := rank_le (P t); omega) hp
      rw [← dr] at pen
      have more : (j+1)*(p 0+p 1) = j*(p 0+p 1) + (p 0+p 1) := Nat.succ_mul ..
      refine ⟨j+1,by omega,by omega,fun he => ?_⟩
      rcases pen.2 (by omega) with h0 | htop
      · rw [rank_zero h0]
        exact Or.inr ⟨by simp [bag,g,rank],hist_empty ..⟩
      · rcases eq (by omega) with hl | ⟨_,hi⟩
        · exact Or.inl hl
        · rw [rank_top htop] at hi
          exact Or.inl (hist_top hi)

def onPath {n} (adj : V n → V n → Prop) (r : Nat) (pos : V n ≃ V n) (q : Nat) (x : S n) :=
  valid adj x ∧ rank x = q ∧ bag x = g n r q ∧ pre pos x.1.card = x.1

theorem extend_path {n r q} {adj : V n → V n → Prop} {pos : V n ≃ V n}
    (hr : 0 < r) (hn : r < n) (hq : q < 2*n)
    (hl : ∀ q, (bd adj (pre pos q)).card ≤ r) {x : S n} (hx : onPath adj r pos q x) :
    ∃ y : S n, grows x y ∧ onPath adj r pos (q+1) y := by
  classical
  obtain ⟨hv,rk,hb,hp⟩ := hx
  have hsub := Finset.card_le_card hv.1
  have hbx : bag x = x.1.card-x.2.card := Finset.card_sdiff_of_subset hv.1
  have ht : x.1.card+x.2.card=q := rk
  rcases g_step hr hn hq with ⟨inc,_⟩ | ⟨dec,drop⟩
  · have gmax : g n r (q+1) ≤ 2*n-(q+1) := by
      unfold g
      split_ifs <;> omega
    have hroom : x.1.card < n := by omega
    let j : Fin n := ⟨x.1.card,hroom⟩
    let v := pos.symm j
    have hf : v ∉ x.1 := by
      rw [← hp,mem_pre]
      simp [v,j]
    let y : S n := (insert v x.1,x.2)
    have hg : grows x y := Or.inl ⟨v,hf,rfl,rfl⟩
    have hs : y.2 ⊆ y.1 := hv.1.trans (Finset.subset_insert ..)
    have hc : clear adj y := fun a ha b hab => Finset.mem_insert_of_mem (hv.2 a ha b hab)
    have cy : y.1.card = x.1.card+1 := Finset.card_insert_of_notMem hf
    refine ⟨y,hg,⟨hs,hc⟩,(grows_rank hg).trans (congrArg (·+1) rk),?_,?_⟩
    · rw [bag,Finset.card_sdiff_of_subset hs,cy]
      change _ - x.2.card = _
      omega
    · rw [cy,pre_next pos hroom,hp]
  · have hbl : (bd adj x.1).card < (x.1 \ x.2).card := by
      change _ < bag x
      rcases drop with large | full
      · have hh := hl x.1.card
        rw [hp] at hh
        omega
      · have hu : x.1 = Finset.univ := Finset.eq_univ_of_card _ (by simp only [Fintype.card_fin]; omega)
        have he : bd adj x.1 = ∅ := by simp [hu,bd]
        rw [he,Finset.card_empty]
        omega
    have hns : ¬ x.1 \ x.2 ⊆ bd adj x.1 := fun h => (Nat.not_le_of_lt hbl) (Finset.card_le_card h)
    obtain ⟨v,hm,hnv⟩ := Finset.not_subset.mp hns
    obtain ⟨hi,hf⟩ := Finset.mem_sdiff.mp hm
    let y : S n := (x.1,insert v x.2)
    have hg : grows x y := Or.inr ⟨v,hf,rfl,rfl⟩
    have hs : y.2 ⊆ y.1 := Finset.insert_subset hi hv.1
    have hc : clear adj y := by
      intro a ha b hab
      rcases Finset.mem_insert.mp ha with rfl | old
      · by_contra hnb
        exact hnv (Finset.mem_filter.mpr ⟨hi,b,hnb,hab⟩)
      · exact hv.2 a old b hab
    refine ⟨y,hg,⟨hs,hc⟩,(grows_rank hg).trans (congrArg (·+1) rk),?_,hp⟩
    change (x.1 \ insert v x.2).card = _
    rw [Finset.card_sdiff_of_subset hs,Finset.card_insert_of_notMem hf]
    change x.1.card - (x.2.card+1) = _
    omega

theorem forward {n r} {adj : V n → V n → Prop} (hr : 0 < r) (hn : r < n)
    (hl : layout adj r) (p : Nat → Nat) :
    ∃ P : Nat → S n, walk adj (2*n) P ∧ cost p (2*n) P = base n r p (2*n) := by
  classical
  obtain ⟨pos,hl⟩ := hl
  let next (q : Nat) (x : S n) := if h : ∃ y : S n, grows x y ∧ onPath adj r pos (q+1) y
    then h.choose else x
  let P := Nat.rec (motive := fun _ => S n) (∅,∅) next
  have init : P 0 = (∅,∅) := rfl
  have succ (q) : P (q+1) = next q (P q) := rfl
  have next_ok (q) (hq : q < 2*n) (hx : onPath adj r pos q (P q)) :
      grows (P q) (P (q+1)) ∧ onPath adj r pos (q+1) (P (q+1)) := by
    have hh := extend_path hr hn hq hl hx
    rw [succ q]
    dsimp only [next]
    split
    · exact hh.choose_spec
    · contradiction
  have good (q) (hq : q ≤ 2*n) : onPath adj r pos q (P q) := by
    induction q with
    | zero => simp [init,onPath,valid,clear,bag,rank,g,pre]
    | succ q ih => exact (next_ok q (by omega) (ih (by omega))).2
  refine ⟨P,⟨init,rank_top (good _ le_rfl).2.1,fun q hq => (good q hq).1,
    fun q hq => grows_step (next_ok q hq (good q (by omega))).1⟩,?_⟩
  apply Finset.sum_congr rfl
  intro q hq
  exact congrArg p (good q (by simpa using hq)).2.2.1

theorem pad {n k} {adj : V n → V n → Prop} (hn : 0 < n)
    {P : Nat → S n} (hw : walk adj k P) (p : Nat → Nat) :
    ∃ Q : Nat → S n, walk adj (k+2) Q ∧ cost p (k+2) Q = cost p k P + (p 0 + p 1) := by
  let v : Fin n := ⟨0,hn⟩
  let Q : Nat → S n
    | 0 => (∅,∅)
    | 1 => ({v},∅)
    | t+2 => P t
  refine ⟨Q,⟨rfl,hw.2.1,?_,?_⟩,?_⟩
  · rintro (_|(_|t)) ht
    · simp [Q,valid,clear]
    · simp [Q,valid,clear]
    · exact hw.2.2.1 _ (by omega)
  · rintro (_|(_|t)) ht
    · simp [Q,step,dist]
    · simp [Q,hw.1,step,dist]
    · exact hw.2.2.2 _ (by omega)
  · unfold cost
    rw [show k+2+1=2+(k+1) by omega,Finset.sum_range_add]
    have he (i) : Q (2+i) = P i := by rw [Nat.add_comm]
    have hb : (Finset.range 2).sum (fun i => p (bag (Q i))) = p 0+p 1 := by
      simp [Finset.sum_range_succ,Q,bag]
    simp only [hb,he]
    omega

theorem criterion {n r} {adj : V n → V n → Prop} (hr : 0 < r) (hn : r < n)
    (hc : cut adj r) {p : Nat → Nat} (hp : StrictMono p) (j : Nat) :
    layout adj r ↔ ∃ P, walk adj (2*(n+j)) P ∧
      cost p (2*(n+j)) P = base n r p (2*n) + j*(p 0+p 1) := by
  constructor
  · intro hl
    induction j with
    | zero => simpa using forward hr hn hl p
    | succ j ih =>
      obtain ⟨P,hw,he⟩ := ih
      obtain ⟨Q,hq,hc'⟩ := pad (by omega) hw p
      refine ⟨Q,?_,?_⟩
      · convert hq using 1
      · rw [show 2*(n+(j+1)) = 2*(n+j)+2 by omega,hc',he,Nat.succ_mul j (p 0+p 1)]
        omega
  · rintro ⟨P,hw,he⟩
    obtain ⟨j',hj,_,hh⟩ := necessary hr hn hc hp hw _ le_rfl
    have ht := hw.2.1
    have dr : rank (P (2*(n+j))) = 2*n := by rw [ht]; simp [rank]; omega
    rw [dr] at hj hh
    have eqj : j' = j := by omega
    subst j'
    rcases hh he.symm with hl | ⟨_,hi⟩
    · exact hl
    · rw [ht] at hi
      exact hist_top hi

end PEqualNP.Outside.L_lib_3071_aux

theorem PEqualNP.Outside.L_lib_3071 :
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ n r : Nat,
  let V := Fin n
  let U := (Finset.univ : Finset V)
  ∀ E : Finset (V × V),
    let adj := fun (v w : V) => (v,w) ∈ E ∨ (w,v) ∈ E
    let clear := fun (I F : Finset V) => ∀ v ∈ F, ∀ w : V, adj v w → w ∈ I
    let cut := ∀ I F : Finset V, F ⊆ I → F.Nonempty → I ≠ U → clear I F →
      r ≤ (I \ F).card
    let dist := fun (S T : Finset V) => (S \ T).card + (T \ S).card
    let valid := fun (I F : Finset V) => F ⊆ I ∧ clear I F
    let walk := fun (k : Nat) (P : Nat → Finset V × Finset V) =>
      P 0 = (∅, ∅) ∧ P k = (U, U) ∧
      (∀ t : Nat, t ≤ k → valid (P t).1 (P t).2) ∧
      ∀ t : Nat, t < k →
        dist (P t).1 (P (t+1)).1 + dist (P t).2 (P (t+1)).2 = 1
    let bag := fun (S : Finset V × Finset V) => (S.1 \ S.2).card
    let g := fun (q : Nat) => if q ≤ r then q else if 2*n-q ≤ r then 2*n-q
      else r + (q+r) % 2
    let cost := fun (p : Nat → Nat) (k : Nat) (P : Nat → Finset V × Finset V) =>
      (Finset.range (k+1)).sum (fun t => p (bag (P t)))
    let base := fun (p : Nat → Nat) => (Finset.range (2*n+1)).sum (fun q => p (g q))
    let layout := ∃ pos : V ≃ V, ∀ q : Nat,
      (U.filter (fun v => (pos v).val < q ∧
        ∃ w : V, q ≤ (pos w).val ∧ adj v w)).card ≤ r
    (∀ e ∈ E, e.1 < e.2) → 0 < r → r < n → cut →
    ∀ (p : Nat → Nat), StrictMono p → ∀ j : Nat,
      (layout ↔ ∃ P : Nat → Finset V × Finset V, walk (2*(n+j)) P ∧
        cost p (2*(n+j)) P = base p + j*(p 0 + p 1)) := by
  intro n r
  dsimp only
  intro E _ hr hn hc p hp j
  let adj (v w : Fin n) := (v,w) ∈ E ∨ (w,v) ∈ E
  have cut' : L_lib_3071_aux.cut adj r := by
    intro x hx hF hI
    unfold L_lib_3071_aux.bag
    convert! hc x.1 x.2 hx.1 hF hI hx.2 using 1
    congr!
  convert! L_lib_3071_aux.criterion hr hn cut' hp j using 1
  · simp only [L_lib_3071_aux.layout,L_lib_3071_aux.bd,L_lib_3071_aux.pre,Finset.filter_filter,Finset.mem_filter,Finset.mem_univ,true_and,not_lt,adj]
    congr!
  · simp only [L_lib_3071_aux.walk,L_lib_3071_aux.valid,L_lib_3071_aux.clear,L_lib_3071_aux.step,L_lib_3071_aux.dist,L_lib_3071_aux.cost,L_lib_3071_aux.base,L_lib_3071_aux.g,L_lib_3071_aux.bag,adj]
    congr!
