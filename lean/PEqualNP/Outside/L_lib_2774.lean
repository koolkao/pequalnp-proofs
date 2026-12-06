import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2774_aux

variable {A V P : Type} [DecidableEq A] [DecidableEq V] [DecidableEq P]

def atV (v j : V) : Int := if v = j then 1 else 0

def mass {I : Type} (S : Finset I) (f : I → V) (j : V) := ∑ i ∈ S, atV (f i) j

theorem mass_card {I : Type} (S : Finset I) (f : I → V) (j : V) :
    mass S f j = ((S.filter (fun i => f i = j)).card : Int) := by
  simp [mass, atV, Finset.sum_boole]

def net (D : Finset A) (s t : A → V) (j : V) := ∑ e ∈ D, (atV (s e) j - atV (t e) j)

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

def revS (F : Finset A) (s t : A → V) := fun e => if e ∈ F then t e else s e

theorem dir (F : Finset A) (s t : A → V) (e : A) (v : V) :
    atV (revS F s t e) v - atV (revS F t s e) v =
      changeW F (fun e => atV (s e) v - atV (t e) v) e := by
  by_cases h : e ∈ F <;> simp [revS, changeW,h]

theorem diff_net [Fintype A] (F G : Finset A) (s t : A → V) (v : V) :
    net (diff F G) (revS F s t) (revS F t s) v = net G s t v - net F s t v := by
  simpa only [net,dir] using difference F G (fun e => atV (s e) v - atV (t e) v)


def walk (s t : A → V) (u : V) : List A → V → Prop
  | [], v => u = v
  | e :: l, v => s e = u ∧ walk s t (t e) l v

def simple (s : A → V) (l : List A) (z : V) := (l.map s ++ [z]).Nodup

def weight (w : A → Int) (l : List A) := (l.map w).sum

theorem toSet (w : A → Int) (l : List A) (hl : l.Nodup) :
    ∑ e ∈ l.toFinset, w e = weight w l := by
  induction l with
  | nil => simp [weight]
  | cons e l ih =>
    obtain ⟨he,hn⟩ := List.nodup_cons.mp hl
    simp [weight,Finset.sum_insert (show e ∉ l.toFinset by simpa using he), ih hn, weight] 

omit [DecidableEq A] in
theorem ends (s t : A → V) (l : List A) (u z : V) (h : walk s t u l z) (v : V) :
    weight (fun e => atV (s e) v - atV (t e) v) l = atV u v - atV z v := by
  induction l generalizing u with
  | nil => cases h; simp [weight]
  | cons e l ih =>
    obtain ⟨hh,ht⟩ := h
    change _ + weight _ l = _
    rw [ih _ ht]
    dsimp only
    rw [hh]
    abel

omit [DecidableEq A] in
theorem extend_walk (s t : A → V) (q : A → Int)
    (hn : ∀ u l, walk s t u l u → (l.map s).Nodup → 0 ≤ weight q l)
    (u : V) (l : List A) (e : A) (hw : walk s t u l (s e)) (hs : simple s l (s e)) :
    ∃ k, walk s t u k (t e) ∧ simple s k (t e) ∧ k.map s ⊆ l.map s ++ [s e] ∧
      weight q k ≤ weight q l + q e := by
  have app (x : V) (l : List A) (h : walk s t x l (s e)) : walk s t x (l ++ [e]) (t e) := by
    induction l generalizing x with
    | nil => exact ⟨h.symm,rfl⟩
    | cons d l ih => exact ⟨h.1,ih _ h.2⟩
  induction l generalizing u with
  | nil =>
    change u = s e at hw
    subst u
    by_cases eq : s e = t e
    · have h := hn (s e) [e] ⟨rfl,eq.symm⟩ (by simp)
      exact ⟨[],eq,by simp [simple],by simp,by simpa [weight] using h⟩
    · exact ⟨[e],⟨rfl,rfl⟩,by simp [simple,eq],by simp,by simp [weight]⟩
  | cons d l ih =>
    obtain ⟨rfl,hh⟩ := hw
    change (s d :: (l.map s ++ [s e])).Nodup at hs
    obtain ⟨hne,hrest⟩ := List.nodup_cons.mp hs
    by_cases hz : s d = t e
    · have hc := app (s d) (d::l) ⟨rfl,hh⟩
      rw [← hz] at hc
      have h := hn _ _ hc (by simpa using List.nodup_cons.mpr ⟨hne,hrest⟩)
      exact ⟨[],hz,by simp [simple],by simp,by simpa [weight,add_assoc] using h⟩
    obtain ⟨k,hk,sk,hsub,hq⟩ := ih _ hh hrest
    refine ⟨d::k,⟨rfl,hk⟩,?_,?_,?_⟩
    · apply List.nodup_cons.mpr
      refine ⟨?_,sk⟩
      change s d ∉ k.map s ++ [t e]
      simpa only [List.mem_append,List.mem_singleton] using
        (show ¬ (s d ∈ k.map s ∨ s d = t e) from fun h => h.elim (fun h' => hne (hsub h')) hz)
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hsub h)
    · change q d + weight q k ≤ q d + weight q l + q e
      omega

theorem distances [Fintype A] (s t : A → V) (q : A → Int)
    (hn : ∀ u l, walk s t u l u → (l.map s).Nodup → 0 ≤ weight q l) :
    ∃ u : V → Int, ∀ e, u (t e) ≤ u (s e) + q e := by
  classical
  let sets (z : V) := Finset.univ.filter (fun D : Finset A => ∃ x l, walk s t x l z ∧ simple s l z ∧ l.toFinset = D)
  let c (D : Finset A) := ∑ e ∈ D, q e
  have ne (z : V) : (sets z).Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _,z,[],rfl,by simp [simple],rfl⟩⟩
  have spec (z : V) := Finset.exists_min_image (sets z) c (ne z)
  choose best hb hm using spec
  refine ⟨fun z => c (best z),?_⟩
  intro e
  obtain ⟨x,l,hw,hs,hl⟩ := (Finset.mem_filter.mp (hb (s e))).2
  obtain ⟨k,hk,sk,_,hc⟩ := extend_walk s t q hn x l e hw hs
  have hmem : k.toFinset ∈ sets (t e) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,k,hk,sk,rfl⟩
  have hbest := hm (t e) _ hmem
  have hn_l : l.Nodup := (List.Nodup.of_append_left hs).of_map _
  have hn_k : k.Nodup := (List.Nodup.of_append_left sk).of_map _
  change c _ ≤ c _ + _
  change c _ ≤ ∑ a ∈ k.toFinset,q a at hbest
  rw [toSet q k hn_k] at hbest
  rw [← hl]
  exact hbest.trans (by simpa [c,toSet q l hn_l] using hc)

omit [DecidableEq A] in
theorem telescope [Fintype V] (D : Finset A) (s t : A → V) (u : V → Int)
    (hn : ∀ v, net D s t v = 0) : ∑ e ∈ D, (u (s e) - u (t e)) = 0 := by
  have h : ∑ v, u v * net D s t v = 0 := by simp [hn]
  unfold net at h
  simp only [Finset.mul_sum] at h
  rw [Finset.sum_comm] at h
  simpa [atV,mul_sub,Finset.sum_sub_distrib,mul_ite] using h

def cost (F : Finset A) (w : A → Int) := ∑ e ∈ F, w e

def active (s t : A → V) (w : A → Int) (B : Finset A) (e : A) :=
  ∃ F, net F s t = net B s t ∧ cost F w = cost B w ∧ e ∈ diff B F

theorem flip_net [Fintype A] (B D : Finset A) (s t : A → V) (v : V) :
    net (diff B D) s t v = net B s t v + net D (revS B s t) (revS B t s) v := by
  simpa only [net,dir] using delta B D (fun e => atV (s e) v - atV (t e) v)

theorem invol (B D : Finset A) : diff B (diff B D) = D := by
  ext e
  simp only [diff,Finset.mem_union,Finset.mem_sdiff]
  tauto

theorem main {v a : Nat} (s t : Fin a → Fin v) (w : Fin a → Int) (B : Finset (Fin a))
    (opt : ∀ F, net F s t = net B s t → cost B w ≤ cost F w) :
    ∃ u : Fin v → Int,
      (∀ e, let slack := (v : Int) * changeW B w e + u (revS B s t e) - u (revS B t s e)
            0 ≤ slack ∧ (slack = 0 ↔ active s t w B e)) ∧
      ∀ F, (net F s t = net B s t ∧ cost F w = cost B w) ↔
        (∀ e ∈ diff B F, active s t w B e) ∧ net (diff B F) (revS B s t) (revS B t s) = 0 := by
  classical
  let s' := revS B s t
  let t' := revS B t s
  let p := changeW B w
  let act := active s t w B
  let fee (e : Fin a) : Int := if act e then 0 else 1
  let q (e : Fin a) := (v : Int) * p e - fee e
  have cyc (x : Fin v) (l : List (Fin a)) (hl : walk s' t' x l x) (hn : (l.map s').Nodup) :
      0 ≤ weight q l := by
    let D := l.toFinset
    have hnd := hn.of_map s'
    have hz (z : Fin v) : net D s' t' z = 0 := by
      rw [net,toSet _ _ hnd,ends _ _ _ _ _ hl,sub_self]
    have hf : net (diff B D) s t = net B s t := by
      funext z
      rw [flip_net]
      change _ + net D s' t' z = _
      rw [hz,add_zero]
    have hc := opt _ hf
    have hw : cost (diff B D) w = cost B w + ∑ e ∈ D,p e := delta B D w
    have hcard : D.card ≤ v := by
      have hh := Finset.card_le_univ (l.map s').toFinset
      simpa [D,List.toFinset_card_of_nodup hnd,List.toFinset_card_of_nodup hn] using hh
    have htotal : weight q l = (v : Int)*(∑ e ∈ D,p e) - ∑ e ∈ D,fee e := by
      rw [← toSet q l hnd]
      simp only [D,q,Finset.sum_sub_distrib,Finset.mul_sum]
    rw [htotal]
    by_cases hzero : (∑ e ∈ D,p e) = 0
    · have hf' : cost (diff B D) w = cost B w := by omega
      have hh (e) (he : e ∈ D) : act e := ⟨diff B D,hf,hf',by rwa [invol]⟩
      have hfee : (∑ e ∈ D, fee e) = 0 := Finset.sum_eq_zero (fun e he => by simp [fee, hh e he])
      rw [hzero,hfee,mul_zero,sub_zero]
    · have hpos : 1 ≤ ∑ e ∈ D,p e := by omega
      have hle : (∑ e ∈ D,fee e) ≤ ∑ _e ∈ D, (1 : Int) :=
        Finset.sum_le_sum (fun e _ => by dsimp [fee]; split <;> omega)
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hle
      have hm := mul_le_mul_of_nonneg_left hpos (show (0 : Int) ≤ v by omega)
      omega
  obtain ⟨u,hu⟩ := distances s' t' q cyc
  let slack (e : Fin a) := (v : Int)*p e + u (s' e) - u (t' e)
  have lower (e : Fin a) : fee e ≤ slack e := by
    have := hu e
    dsimp [q,slack] at *
    omega
  have nonneg (e : Fin a) : 0 ≤ slack e := by
    have := lower e
    dsimp only [fee] at this
    split at this <;> omega
  have hnet (F : Finset (Fin a)) : net (diff B F) s' t' = 0 ↔ net F s t = net B s t := by
    constructor <;> intro h <;> funext z
    · have he := congrFun h z
      change net (diff B F) s' t' z = 0 at he
      rw [diff_net] at he
      omega
    · change net (diff B F) s' t' z = 0
      rw [diff_net, h, sub_self]
  have hs (F : Finset (Fin a)) (hf : net F s t = net B s t) :
      (∑ e ∈ diff B F,slack e) = (v : Int)*(cost F w - cost B w) := by
    have hn := (hnet F).mpr hf
    have ht := telescope (diff B F) s' t' u (fun z => congrFun hn z)
    have he := difference B F w
    change (∑ e ∈ diff B F,p e) = cost F w - cost B w at he
    simp only [slack,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,he]
    rw [Finset.sum_sub_distrib] at ht
    omega
  have zero (e : Fin a) : slack e = 0 ↔ act e := by
    constructor
    · intro h
      by_contra hh
      have h' := lower e
      simp [fee,hh,h] at h'
    · rintro ⟨F,hf,hc,he⟩
      have hh := hs F hf
      rw [hc,sub_self,mul_zero] at hh
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => nonneg i)).mp hh e he
  refine ⟨u,fun e => ⟨nonneg e,zero e⟩,?_⟩
  intro F
  constructor
  · rintro ⟨hf,hc⟩
    exact ⟨fun e he => ⟨F,hf,hc,he⟩,(hnet F).mpr hf⟩
  · rintro ⟨ha,hn⟩
    have hf := (hnet F).mp hn
    refine ⟨hf,?_⟩
    have hh := hs F hf
    rw [Finset.sum_eq_zero (fun e he => (zero e).mpr (ha e he))] at hh
    rcases mul_eq_zero.mp hh.symm with hv | hw
    · have he (e : Fin a) := (s e).isLt
      have hF : F = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun e _ => by have := he e; omega)
      have hB : B = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun e _ => by have := he e; omega)
      rw [hF,hB]
    · omega

omit [DecidableEq A] in
theorem net_eq (s t : A → V) (F : Finset A) : net F s t = (fun j => ((F.filter (fun e => s e = j)).card : Int) - ((F.filter (fun e => t e = j)).card : Int)) := by
  funext j
  change (∑ e ∈ F, (atV (s e) j - atV (t e) j)) = _
  rw [Finset.sum_sub_distrib]
  change mass F s j - mass F t j = _
  rw [mass_card,mass_card]

omit [DecidableEq V] in
theorem rev_fun (B : Finset A) (s t : A → V) : revS B s t = fun e => if e ∈ B then t e else s e := rfl

theorem concrete :
∀ (v a : Nat) (tail head : Fin a → Fin v) (supply : Fin v → Int) (w : Fin a → Int),
  let net := fun (s t : Fin a → Fin v) (F : Finset (Fin a)) (j : Fin v) =>
    ((F.filter (fun e => s e = j)).card : Int) - ((F.filter (fun e => t e = j)).card : Int)
  let cost := fun (F : Finset (Fin a)) => ∑ e ∈ F, w e
  let diff := fun (F G : Finset (Fin a)) => (F \ G) ∪ (G \ F)
  ∀ B : Finset (Fin a), net tail head B = supply →
    (∀ F, net tail head F = supply → cost B ≤ cost F) →
    let s := fun e => if e ∈ B then head e else tail e
    let t := fun e => if e ∈ B then tail e else head e
    let p := fun e => if e ∈ B then -w e else w e
    let active := (Finset.univ : Finset (Fin a)).filter (fun e =>
      ∃ F, net tail head F = supply ∧ cost F = cost B ∧ e ∈ diff B F)
    ∃ u : Fin v → Int,
      (∀ e, let slack := (v : Int) * p e + u (s e) - u (t e)
            0 ≤ slack ∧ (slack = 0 ↔ e ∈ active)) ∧
      ∀ F, (net tail head F = supply ∧ cost F = cost B) ↔
        diff B F ⊆ active ∧ net s t (diff B F) = 0 := by
  dsimp only
  intro v a s t b w B hb opt
  subst b
  obtain ⟨u,hu,hh⟩ := main s t w B (fun F h => opt F (by simpa only [net_eq] using h))
  refine ⟨u,?_,?_⟩
  · intro e
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, active,net_eq,cost,diff,changeW,rev_fun] using hu e
  · intro F
    simpa only [Finset.subset_iff,Finset.mem_filter,Finset.mem_univ,true_and,active,net_eq,cost,diff,rev_fun] using hh F

end PEqualNP.Outside.L_lib_2774_aux

theorem PEqualNP.Outside.L_lib_2774 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (v a : Nat) (tail head : Fin a → Fin v) (supply : Fin v → Int) (w : Fin a → Int),
  let net := fun (s t : Fin a → Fin v) (F : Finset (Fin a)) (j : Fin v) =>
    ((F.filter (fun e => s e = j)).card : Int) - ((F.filter (fun e => t e = j)).card : Int)
  let cost := fun (F : Finset (Fin a)) => ∑ e ∈ F, w e
  let diff := fun (F G : Finset (Fin a)) => (F \ G) ∪ (G \ F)
  ∀ B : Finset (Fin a), net tail head B = supply →
    (∀ F, net tail head F = supply → cost B ≤ cost F) →
    let s := fun e => if e ∈ B then head e else tail e
    let t := fun e => if e ∈ B then tail e else head e
    let p := fun e => if e ∈ B then -w e else w e
    let active := (Finset.univ : Finset (Fin a)).filter (fun e =>
      ∃ F, net tail head F = supply ∧ cost F = cost B ∧ e ∈ diff B F)
    ∃ u : Fin v → Int,
      (∀ e, let slack := (v : Int) * p e + u (s e) - u (t e)
            0 ≤ slack ∧ (slack = 0 ↔ e ∈ active)) ∧
      ∀ F, (net tail head F = supply ∧ cost F = cost B) ↔
        diff B F ⊆ active ∧ net s t (diff B F) = 0 := by
  dsimp only
  intro v a s t b w B
  have hh := PEqualNP.Outside.L_lib_2774_aux.concrete v a s t b w B
  dsimp only at hh
  convert! hh using 0
  congr!
