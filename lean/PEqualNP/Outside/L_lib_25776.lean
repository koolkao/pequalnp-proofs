import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25776

open Finset
abbrev K := ZMod 2
variable {V E T : Type} [Fintype V] [Fintype E] [Fintype T]

noncomputable def inc (l r : E → V) : Matrix E V K := by
  classical exact fun e v => (if l e = v then 1 else 0) - (if r e = v then 1 else 0)

omit [Fintype E] in
theorem inc_grad (l r : E → V) (x : V → K) (e : E) :
    (inc l r).mulVec x e = x (l e) - x (r e) := by
  classical
  simp [Matrix.mulVec, dotProduct, inc, sub_mul, Finset.sum_sub_distrib,
    ite_mul, Finset.sum_ite_eq]

noncomputable def star (s d : E → T) (t : T) : Finset E := by
  classical exact univ.filter (fun e => s e = t ∨ d e = t)

omit [Fintype T] in
@[simp] theorem mem_star (s d : E → T) (e : E) (t : T) :
    e ∈ star s d t ↔ s e = t ∨ d e = t := by classical simp [star]

theorem neg_two (x : K) : -x = x := by revert x; decide

omit [Fintype T] in
theorem inc_div (s d : E → T) (hne : ∀ e, s e ≠ d e) (x : E → K) (t : T) :
    (inc s d).transpose.mulVec x t = ∑ e ∈ star s d t, x e := by
  classical
  simp only [star, sum_filter, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  apply sum_congr rfl
  intro e _
  have := hne e
  by_cases hs : s e = t <;> by_cases hd : d e = t <;> simp_all [inc]

omit [Fintype E] in
theorem rank_bound {W : Type} [Fintype W] (l r : E → W)
    (hconn : ∀ x : W → K, (∀ e, x (l e) = x (r e)) → ∀ i j, x i = x j) :
    Fintype.card W ≤ (inc l r).rank + 1 := by
  classical
  cases isEmpty_or_nonempty W with
  | inl h => simp
  | inr h =>
    let L := (inc l r).mulVecLin
    let a := Classical.choice h
    let f : LinearMap.ker L →ₗ[K] K := (LinearMap.proj a).comp (LinearMap.ker L).subtype
    have hf : Function.Injective f := by
      apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro x hx
      apply Subtype.ext
      funext w
      have hk := x.property
      rw [LinearMap.mem_ker] at hk
      have he (e : E) : x.val (l e) = x.val (r e) := by
        apply sub_eq_zero.mp
        rw [← inc_grad]
        exact congrFun hk e
      exact (hconn _ he w a).trans hx
    have h1 := LinearMap.finrank_le_finrank_of_injective hf
    have h2 := L.finrank_range_add_finrank_ker
    simp only [Module.finrank_self] at h1
    simp at h2
    change Fintype.card W ≤ Module.finrank K (LinearMap.range L) + 1
    omega

theorem integrate (l r : E → V) (s d : E → T)
    (hv : ∀ x : V → K, (∀ e, x (l e) = x (r e)) → ∀ i j, x i = x j)
    (ht : ∀ x : T → K, (∀ e, x (s e) = x (d e)) → ∀ i j, x i = x j)
    (hc : Fintype.card T + Fintype.card V = Fintype.card E + 2)
    (hz : ∀ x : V → K, (inc s d).transpose.mulVec ((inc l r).mulVec x) = 0)
    (y : E → K) (hy : (inc s d).transpose.mulVec y = 0) :
    ∃ x : V → K, ∀ e, x (l e) - x (r e) = y e := by
  let A := (inc l r).mulVecLin
  let B := (inc s d).transpose.mulVecLin
  have le : LinearMap.range A ≤ LinearMap.ker B := by
    rintro _ ⟨x,rfl⟩
    exact hz x
  have ha := rank_bound l r hv
  have hb := rank_bound s d ht
  rw [← Matrix.rank_transpose] at hb
  change _ ≤ Module.finrank K (LinearMap.range A) + 1 at ha
  change _ ≤ Module.finrank K (LinearMap.range B) + 1 at hb
  have hn := B.finrank_range_add_finrank_ker
  simp at hn
  have hd := Submodule.finrank_mono le
  have he := Submodule.eq_of_le_of_finrank_eq le (by omega)
  have hmem : y ∈ LinearMap.range A := he.symm ▸ (show y ∈ LinearMap.ker B from hy)
  obtain ⟨x,hx⟩ := hmem
  exact ⟨x, fun e => by rw [← inc_grad]; exact congrFun hx e⟩


noncomputable def cut (s d : E → T) (U : Finset T) : Finset E := by
  classical exact univ.filter fun e => ¬ (s e ∈ U ↔ d e ∈ U)

theorem cut_sum (s d : E → T) (U : Finset T) (y : E → K) :
    ∑ t ∈ U, (inc s d).transpose.mulVec y t = ∑ e ∈ cut s d U, y e := by
  classical
  let x : T → K := fun t => if t ∈ U then 1 else 0
  have hl : ∑ t ∈ U, (inc s d).transpose.mulVec y t =
      dotProduct x ((inc s d).transpose.mulVec y) := by
    simp [dotProduct, x, ite_mul]
  rw [hl, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, cut, sum_filter]
  unfold dotProduct
  apply sum_congr rfl
  intro e _
  rw [inc_grad]
  by_cases h : s e ∈ U <;> by_cases h' : d e ∈ U <;> simp [x, h, h']

theorem three_cut (s d : E → T) (hne : ∀ e, s e ≠ d e)
    (hdeg : ∀ t, (star s d t).card = 3)
    (hcyc : ∀ e, ∃ y : E → K, y e ≠ 0 ∧ (inc s d).transpose.mulVec y = 0)
    (U : Finset T) (hodd : Odd U.card) : 3 ≤ (cut s d U).card := by
  classical
  have par := cut_sum s d U (fun _ => 1)
  simp only [inc_div s d hne, sum_const, nsmul_eq_mul, mul_one, hdeg] at par
  obtain ⟨k,hk⟩ := hodd
  have hp : ((cut s d U).card : K) = 1 := by
    rw [← par, hk]
    push_cast
    ring_nf
    rfl
  by_contra! h
  have hc : (cut s d U).card = 1 := by
    interval_cases hh : (cut s d U).card
    · exact False.elim ((by decide : ¬ ((0 : ℕ) : K) = 1) hp)
    · rfl
    · exact False.elim ((by decide : ¬ ((2 : ℕ) : K) = 1) hp)
  obtain ⟨e,he⟩ := card_eq_one.mp hc
  obtain ⟨y,hy,hz⟩ := hcyc e
  have := cut_sum s d U y
  simp [hz, he] at this
  exact hy this.symm

theorem tutteMatch (s d : E → T) (G : SimpleGraph T)
    (hadj : ∀ e, G.Adj (s e) (d e))
    (hdeg : ∀ t, (star s d t).card = 3)
    (hcut : ∀ U, Odd U.card → 3 ≤ (cut s d U).card) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  classical
  apply G.tutte.mpr
  intro u
  let H := (⊤ : G.Subgraph).deleteVerts u
  let C := H.coe.oddComponents
  let region (c : C) := c.val.supp.toFinset.image Subtype.val
  have hcard (c : C) : (region c).card = c.val.supp.ncard := by
    simp only [region, card_image_of_injective _ Subtype.val_injective, Set.ncard_eq_toFinset_card']
  have hreg (c : C) (v : T) : v ∈ region c ↔ ∃ h : v ∈ H.verts,
      H.coe.connectedComponentMk ⟨v,h⟩ = c.val := by
    simp [region, SimpleGraph.ConnectedComponent.mem_supp_iff]
  have hvert (v : T) : v ∈ H.verts ↔ v ∉ u := by simp [H]
  have hjoin (e : E) (a : s e ∈ H.verts) (b : d e ∈ H.verts) :
      H.coe.connectedComponentMk ⟨s e,a⟩ = H.coe.connectedComponentMk ⟨d e,b⟩ := by
    apply SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
    apply SimpleGraph.Subgraph.Adj.coe
    exact SimpleGraph.Subgraph.deleteVerts_adj.mpr ⟨Set.mem_univ _,(hvert _).mp a,
      Set.mem_univ _,(hvert _).mp b,hadj e⟩
  let dest (e : E) := if s e ∈ u then s e else d e
  let orig (e : E) := if s e ∈ u then d e else s e
  have hbound (c : C) (e : E) (he : e ∈ cut s d (region c)) :
      dest e ∈ u ∧ orig e ∈ region c := by
    simp only [cut, mem_filter, mem_univ, true_and] at he
    by_cases hs : s e ∈ u <;> by_cases hd : d e ∈ u <;>
      simp [dest,orig,hs,hd] <;> grind
  let idx (c : C) : Fin 3 ↪ cut s d (region c) :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (by
      simpa using hcut (region c) ((hcard c).symm ▸ c.prop)))
  let destType := (v : u) × star s d v.val
  let send (p : C × Fin 3) : destType :=
    let e := idx p.1 p.2
    ⟨⟨dest e,(hbound _ _ e.prop).1⟩,⟨e,(mem_star ..).mpr (by dsimp [dest]; split <;> simp)⟩⟩
  have hinj : Function.Injective send := by
    rintro ⟨c,i⟩ ⟨b,j⟩ hij
    have ee : (idx c i).val = (idx b j).val := congrArg (fun p : destType => p.2.val) hij
    have hc := (hreg _ _).mp (hbound _ _ (idx c i).prop).2
    have hb := (hreg _ _).mp (hbound _ _ (idx b j).prop).2
    rw [ee] at hc
    have eq : c = b := Subtype.ext (hc.choose_spec.symm.trans hb.choose_spec)
    subst b
    exact Prod.ext rfl ((idx c).injective (Subtype.ext ee))
  have h := Fintype.card_le_of_injective _ hinj
  simp only [destType, Fintype.card_prod, Fintype.card_fin, Fintype.card_sigma,
    Fintype.card_coe, hdeg, sum_const, card_univ, smul_eq_mul] at h
  rw [SimpleGraph.IsTutteViolator, not_lt]
  change C.ncard ≤ u.ncard
  simpa only [Set.toFinset_card, Set.ncard_eq_toFinset_card'] using
    (show Fintype.card C ≤ Fintype.card u by omega)


theorem choose_matching (s d : E → T) (hne : ∀ e, s e ≠ d e)
    (hdeg : ∀ t, (star s d t).card = 3)
    (hcut : ∀ U, Odd U.card → 3 ≤ (cut s d U).card) :
    ∃ pick : E → Prop, ∀ t, ∃! e, e ∈ star s d t ∧ pick e := by
  classical
  let G := SimpleGraph.fromRel (fun t u => ∃ e, s e = t ∧ d e = u)
  obtain ⟨M,hm⟩ := tutteMatch s d G (fun e => ⟨hne e,Or.inl ⟨e,rfl,rfl⟩⟩) hdeg hcut
  let key (e : E) := Sym2.mk (s e) (d e)
  let rep (k : Set.range key) := k.prop.choose
  have hrep (k : Set.range key) : key (rep k) = k.val := k.prop.choose_spec
  let pick (e : E) := M.Adj (s e) (d e) ∧ rep ⟨key e,e,rfl⟩ = e
  refine ⟨pick,?_⟩
  intro t
  obtain ⟨w,hw,hu⟩ := SimpleGraph.Subgraph.isPerfectMatching_iff.mp hm t
  have hedge : Sym2.mk t w ∈ Set.range key := by
    rcases (M.adj_sub hw).2 with ⟨e,hs,hd⟩ | ⟨e,hs,hd⟩
    · exact ⟨e,by simp [key,hs,hd]⟩
    · exact ⟨e,by simp [key,hs,hd,Sym2.eq_swap]⟩
  let k : Set.range key := ⟨_,hedge⟩
  let e := rep k
  have ke : key e = Sym2.mk t w := hrep k
  have ends : (s e = t ∧ d e = w) ∨ (s e = w ∧ d e = t) := by
    exact (Sym2.eq_iff.mp ke)
  refine ⟨e,⟨(mem_star ..).mpr (by tauto), ?_⟩,?_⟩
  · refine ⟨?_,congrArg rep (Subtype.ext ke)⟩
    rcases ends with ⟨hs,hd⟩ | ⟨hs,hd⟩ <;> rw [hs,hd]
    · exact hw
    · exact hw.symm
  · intro f hf
    obtain ⟨hmem,hmf,hf⟩ := hf
    rw [mem_star] at hmem
    have kf : key f = Sym2.mk t w := by
      rcases hmem with hs | hd
      · have h := hu _ (hs ▸ hmf : M.Adj t (d f))
        simp [key,hs,h]
      · have h := hu _ (hd ▸ hmf.symm : M.Adj t (s f))
        simp [key,hd,h,Sym2.eq_swap]
    exact hf.symm.trans (congrArg rep (Subtype.ext kf))

theorem coloring (l r : E → V) (s d : E → T)
    (hl : ∀ e, l e ≠ r e) (hs : ∀ e, s e ≠ d e)
    (deg : ∀ t, (star s d t).card = 3)
    (hv : ∀ x : V → K, (∀ e, x (l e) = x (r e)) → ∀ i j, x i = x j)
    (ht : ∀ x : T → K, (∀ e, x (s e) = x (d e)) → ∀ i j, x i = x j)
    (hc : Fintype.card T + Fintype.card V = Fintype.card E + 2)
    (hz : ∀ x : V → K, (inc s d).transpose.mulVec ((inc l r).mulVec x) = 0) :
    ∃ x : V → K, ∀ t, ∃ e ∈ star s d t, x (l e) ≠ x (r e) := by
  classical
  have cyc (e : E) : ∃ y : E → K, y e ≠ 0 ∧ (inc s d).transpose.mulVec y = 0 := by
    let x (v : V) : K := if v = l e then 1 else 0
    exact ⟨_,by simp [inc_grad,x,Ne.symm (hl e)],hz x⟩
  obtain ⟨p,hp⟩ := choose_matching s d hs deg (three_cut s d hs deg cyc)
  let y (e : E) : K := if p e then 0 else 1
  have hsum (t : T) : ∑ e ∈ star s d t, y e = 0 := by
    obtain ⟨e,he,hu⟩ := hp t
    rw [← sum_erase_add _ _ he.1]
    have hy (j) (hj : j ∈ (star s d t).erase e) : y j = 1 := by
      simp only [mem_erase] at hj
      have hh : ¬p j := fun h => hj.1 (hu _ ⟨hj.2,h⟩)
      simp [y, hh]
    rw [sum_congr rfl hy, sum_const, card_erase_of_mem he.1,deg]
    simp [y,he.2]
    rfl
  obtain ⟨x,hx⟩ := integrate l r s d hv ht hc hz y (funext fun t => (inc_div s d hs y t).trans (hsum t))
  refine ⟨x,fun t => ?_⟩
  obtain ⟨e,he,hu⟩ := hp t
  have hn : ((star s d t).erase e).Nonempty := by
    rw [← card_pos,card_erase_of_mem he.1,deg]; decide
  obtain ⟨j,hj⟩ := hn
  rw [mem_erase] at hj
  refine ⟨j,hj.2,?_⟩
  have h := hx j
  have hnp : ¬ p j := fun h => hj.1 (hu _ ⟨hj.2,h⟩)
  simp [y,hnp] at h
  intro h'
  simp [h'] at h

abbrev D (C : Type) := C × Fin 3
def rot {C : Type} (x : D C) : D C := (x.1,x.2 + 1)

variable {C F W : Type} [Fintype C] [Fintype F] [Fintype W]

def src : D C ⊕ D C → C ⊕ D C := Sum.elim (fun x => .inl x.1) Sum.inr
def dst (N : D C ≃ D C) : D C ⊕ D C → C ⊕ D C :=
  Sum.elim Sum.inr (fun x => .inr (N.symm x))
def leftV (v : D C → W) : D C ⊕ D C → W ⊕ F :=
  Sum.elim (fun x => .inl (v x)) (fun x => .inl (v x))
def rightV (v : D C → W) (a : D C → F) : D C ⊕ D C → W ⊕ F :=
  Sum.elim (fun x => .inl (v (rot x))) (fun x => .inr (a x))

theorem face_star [DecidableEq C] (N : D C ≃ D C) (c : C) :
    star src (dst N) (.inl c) = {Sum.inl (c,0), Sum.inl (c,1), Sum.inl (c,2)} := by
  classical
  ext e
  rcases e with ⟨b,i⟩ | j
  · fin_cases i <;> simp [src,dst]
  · simp [src,dst]

theorem other_star [DecidableEq C] (N : D C ≃ D C) (x : D C) :
    star src (dst N) (.inr x) = {Sum.inl x,Sum.inr x,Sum.inr (N x)} := by
  classical
  ext e
  cases e <;> simp [src,dst,Equiv.symm_apply_eq]

theorem triangle_color (v : D C → W) (a : D C → F) (N : D C ≃ D C)
    (hdiff : ∀ x, v x ≠ v (rot x)) (hvN : ∀ x, v (N x) = v (rot x))
    (haN : ∀ x, a (N x) = a x)
    (hv : ∀ x : W ⊕ F → K, (∀ j, x (.inl (v j)) = x (.inl (v (rot j)))) →
      (∀ j, x (.inl (v j)) = x (.inr (a j))) → ∀ i j, x i = x j)
    (ht : ∀ x : C ⊕ D C → K, (∀ j, x (.inl j.1) = x (.inr j)) →
      (∀ j, x (.inr j) = x (.inr (N.symm j))) → ∀ i j, x i = x j)
    (hc : Fintype.card C + Fintype.card W + Fintype.card F = 3 * Fintype.card C + 2) :
    ∃ x : W → K, ∀ c, ∃ p : Fin 3, x (v (c,p)) ≠ x (v (rot (c,p))) := by
  classical
  have hn (j : D C) : N j ≠ j := fun h => hdiff j ((congrArg v h).symm.trans (hvN j))
  have hsym (j : D C) : j ≠ N.symm j := fun h => hn j (by rw [h, N.apply_symm_apply]; exact h)
  have lh (e) : leftV (F := F) v e ≠ rightV v a e := by
    cases e <;> simp [leftV,rightV,hdiff]
  have sh (e) : src e ≠ dst N e := by cases e <;> simp [src,dst,hsym]
  have deg (t) : (star src (dst N) t).card = 3 := by
    cases t with
    | inl c => simp [face_star]
    | inr x => simp [other_star,Ne.symm (hn x)]
  have hz (x : W ⊕ F → K) :
      (inc src (dst N)).transpose.mulVec ((inc (leftV v) (rightV v a)).mulVec x) = 0 := by
    funext t
    rw [inc_div _ _ sh]
    cases t with
    | inl c =>
      simp [face_star,inc_grad,leftV,rightV,rot]
      abel
    | inr j =>
      simp [other_star,Ne.symm (hn j),inc_grad,leftV,rightV,hvN,haN]
      have neg (z : K) : z + z = 0 := by rw [← neg_add_cancel z, neg_two]
      linear_combination (norm := abel) neg (x (.inl (v j))) - neg (x (.inr (a j)))
  obtain ⟨x,hx⟩ := coloring (leftV v) (rightV v a) src (dst N) lh sh deg
    (fun x h => hv x (fun j => h (.inl j)) (fun j => h (.inr j)))
    (fun x h => ht x (fun j => h (.inl j)) (fun j => h (.inr j))) (by
      simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,D]; omega) hz
  refine ⟨fun w => x (.inl w), fun c => ?_⟩
  obtain ⟨e,he,hnz⟩ := hx (.inl c)
  rw [face_star] at he
  simp only [mem_insert, mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · exact ⟨0,hnz⟩
  · exact ⟨1,hnz⟩
  · exact ⟨2,hnz⟩

theorem map_color (v : D C → W) (a : D C → F) (N : D C ≃ D C)
    (hdiff : ∀ j, v j ≠ v (rot j)) (hvN : ∀ j, v (N j) = v (rot j))
    (haN : ∀ j, a (N j) = a j) (sv : Function.Surjective v) (sa : Function.Surjective a)
    (hlink : ∀ g : D C → K, (∀ j, g (rot j) = g (N j)) →
      ∀ i j, v i = v j → g i = g j)
    (hconn : ∀ f : W → K, (∀ j : D C, f (v j) = f (v (j.1,0))) →
      ∀ i j, f i = f j)
    (hc : Fintype.card C + Fintype.card W + Fintype.card F = 3 * Fintype.card C + 2) :
    ∃ x : W → K, ∀ c, ∃ p : Fin 3, x (v (c,p)) ≠ x (v (rot (c,p))) := by
  classical
  apply triangle_color v a N hdiff hvN haN _ _ hc
  · intro x h1 h2
    have h3 := hconn (fun w => x (.inl w)) (by
      rintro ⟨c,p⟩
      have e0 := h1 (c,0)
      have e1 := h1 (c,1)
      have e2 := h1 (c,2)
      fin_cases p
      · rfl
      · exact e0.symm
      · exact e2)
    have rep (i : W ⊕ F) : ∃ w, x i = x (.inl w) := by
      cases i with
      | inl w => exact ⟨w,rfl⟩
      | inr b => obtain ⟨j,rfl⟩ := sa b; exact ⟨_,(h2 j).symm⟩
    intro i j
    obtain ⟨u,hu⟩ := rep i
    obtain ⟨w,hw⟩ := rep j
    exact hu.trans ((h3 u w).trans hw.symm)
  · intro x h1 h2
    let g (j : D C) := x (.inl j.1)
    have hg := hlink g (fun j => by
      change x (.inl j.1) = x (.inl (N j).1)
      rw [h1 j,h1 (N j), h2 (N j),N.symm_apply_apply])
    let f (w : W) := g ((sv w).choose)
    have hf (j : D C) : f (v j) = g j := hg _ _ (sv (v j)).choose_spec
    have equal := hconn f (fun j => (hf j).trans (hf (j.1,0)).symm)
    let repr : C ⊕ D C → D C := Sum.elim (fun c => (c,0)) id
    have hr (i : C ⊕ D C) : f (v (repr i)) = x i := by
      cases i with
      | inl c => exact hf (c,0)
      | inr j => exact (hf j).trans (h1 j)
    intro i j
    exact (hr i).symm.trans ((equal _ _).trans (hr j))

def bit (z : K) : Bool := decide (z = 1)

theorem bit_inj : Function.Injective bit := by
  intro x y
  revert y x
  decide

end PEqualNP.Outside.L_lib_25776

theorem PEqualNP.Outside.L_lib_25776 : ∀ (Cl : List (List ℕ)) (n : ℕ) (Fa : List (List (List ℕ))),
  let m : ℕ := Cl.length
  let len : ℕ → ℕ := fun c => (Cl.getD c []).length
  let lit : ℕ → ℕ → ℕ := fun c p => (Cl.getD c []).getD p 0
  let nae : (ℕ → Bool) → ℕ → Prop := fun A c =>
    ∃ p : ℕ, p < len c ∧ ∃ q : ℕ, q < len c ∧
      (A (lit c p / 2) != (lit c p % 2 == 1)) ≠ (A (lit c q / 2) != (lit c q % 2 == 1))
  let fl : ℕ → ℕ := fun a => (Fa.getD a []).length
  let fk : ℕ → ℕ → ℕ := fun a t => ((Fa.getD a []).getD t []).getD 0 0
  let fi : ℕ → ℕ → ℕ := fun a t => ((Fa.getD a []).getD t []).getD 1 0
  let fj : ℕ → ℕ → ℕ := fun a t => ((Fa.getD a []).getD t []).getD 2 0
  let nx : ℕ → ℕ → ℕ := fun a t => (t + 1) % fl a
  (∀ c : ℕ, c < m → ((len c = 2 ∨ len c = 3) ∧
     (∀ p : ℕ, p < len c → (lit c p / 2 < n ∧ (∀ q : ℕ, q < p → lit c q / 2 ≠ lit c p / 2))))) →
  (∀ v : ℕ, v < n → ∃ c : ℕ, c < m ∧ ∃ p : ℕ, p < len c ∧ lit c p / 2 = v) →
  (∀ a : ℕ, a < Fa.length → (0 < fl a ∧ (∀ t : ℕ, t < fl a →
     (fk a t < m ∧ fi a t < len (fk a t) ∧ fj a t = (fi a t + 1) % len (fk a t) ∧
      lit (fk a t) (fj a t) / 2 = lit (fk a (nx a t)) (fi a (nx a t)) / 2)))) →
  (∀ c : ℕ, c < m → ∀ p : ℕ, p < len c → ∃ a : ℕ, a < Fa.length ∧ ∃ t : ℕ, t < fl a ∧ fk a t = c ∧ fi a t = p) →
  (∀ a : ℕ, a < Fa.length → ∀ t : ℕ, t < fl a → ∀ b : ℕ, b < Fa.length → ∀ s : ℕ, s < fl b →
     fk a t = fk b s → fi a t = fi b s → (a = b ∧ t = s)) →
  (∀ g : ℕ → ℕ → Bool,
     (∀ a : ℕ, a < Fa.length → ∀ t : ℕ, t < fl a → g (fk a t) (fj a t) = g (fk a (nx a t)) (fi a (nx a t))) →
     ∀ c : ℕ, c < m → ∀ p : ℕ, p < len c → ∀ d : ℕ, d < m → ∀ q : ℕ, q < len d →
       lit c p / 2 = lit d q / 2 → g c p = g d q) →
  (∀ f : ℕ → Bool,
     (∀ c : ℕ, c < m → ∀ p : ℕ, p < len c → f (lit c p / 2) = f (lit c 0 / 2)) →
     ∀ v : ℕ, v < n → f v = f 0) →
  (m + n + Fa.length = (∑ c ∈ Finset.range m, len c) + 2) →
  (∀ c : ℕ, c < m → (len c = 3 ∧ (∀ p : ℕ, p < 3 → lit c p % 2 = 0))) →
  ∃ A : ℕ → Bool, ∀ c : ℕ, c < m → nae A c := by
  classical
  intro Cl n Fa m len lit nae fl fk fi fj nx hcl hocc hface hsur hinj hlink hconn heuler htri
  let Q := (a : Fin Fa.length) × Fin (fl a)
  let P (z : Q) : PEqualNP.Outside.L_lib_25776.D (Fin m) :=
    let h := (hface z.1 z.1.isLt).2 z.2 z.2.isLt
    (⟨_,h.1⟩,⟨fi z.1 z.2,by have := h.2.1; have := (htri _ h.1).1; omega⟩)
  have bi : Function.Bijective P := by
    constructor
    · rintro ⟨a,t⟩ ⟨b,u⟩ eq
      have h := hinj a a.isLt t t.isLt b b.isLt u u.isLt
        (congrArg (fun j : PEqualNP.Outside.L_lib_25776.D (Fin m) => j.1.val) eq)
        (congrArg (fun j : PEqualNP.Outside.L_lib_25776.D (Fin m) => j.2.val) eq)
      have hab : a = b := Fin.ext h.1
      subst b
      have htu : t = u := Fin.ext h.2
      subst u
      rfl
    · rintro ⟨c,p⟩
      obtain ⟨a,ha,t,ht,hk,hi⟩ := hsur c c.isLt p (by rw [(htri _ c.isLt).1]; exact p.isLt)
      exact ⟨⟨⟨a,ha⟩,⟨t,ht⟩⟩,Prod.ext (Fin.ext hk) (Fin.ext hi)⟩
  let B := Equiv.ofBijective P bi
  let S : Q ≃ Q := Equiv.sigmaCongrRight fun a : Fin Fa.length => finRotate (fl a)
  let N := (B.symm.trans S).trans B
  let a (j : PEqualNP.Outside.L_lib_25776.D (Fin m)) := (B.symm j).1
  let v (j : PEqualNP.Outside.L_lib_25776.D (Fin m)) : Fin n := ⟨lit j.1 j.2 / 2,
    ((hcl j.1 j.1.isLt).2 j.2 (by rw [(htri _ j.1.isLt).1]; exact j.2.isLt)).1⟩
  have nb (z : Q) : N (B z) = B (S z) := by simp [N]
  have av (z : Q) : a (B z) = z.1 := by simp [a]
  have sp (z : Q) : (S z).2.val = nx z.1 z.2 := by
    change (finRotate _ z.2).val = (z.2.val + 1) % fl z.1
    let := z.2.neZero
    rw [finRotate_apply,Fin.val_add]
    exact Nat.add_mod_mod _ _ _
  have jp (z : Q) : (PEqualNP.Outside.L_lib_25776.rot (B z)).2.val = fj z.1 z.2 := by
    obtain ⟨hk,_,hj,_⟩ := (hface _ z.1.isLt).2 _ z.2.isLt
    rw [hj,(htri _ hk).1]
    rfl
  have jN (z : Q) : v (N (B z)) = v (PEqualNP.Outside.L_lib_25776.rot (B z)) := by
    rw [nb]
    apply Fin.ext
    change lit (fk z.1 (S z).2) (fi z.1 (S z).2) / 2 =
      lit (fk z.1 z.2) (PEqualNP.Outside.L_lib_25776.rot (B z)).2 / 2
    rw [sp,jp]
    exact ((hface _ z.1.isLt).2 _ z.2.isLt).2.2.2.symm
  have hdiff (j : PEqualNP.Outside.L_lib_25776.D (Fin m)) : v j ≠ v (PEqualNP.Outside.L_lib_25776.rot j) := by
    have hlen := (htri _ j.1.isLt).1
    let q := (PEqualNP.Outside.L_lib_25776.rot j).2
    have hn : j.2 ≠ q := by
      change j.2 ≠ j.2 + 1
      exact fun h => (by decide : (0 : Fin 3) ≠ 1) (by simpa using congrArg (fun p => p - j.2) h)
    have hs := (hcl _ j.1.isLt).2
    have hp := j.2.isLt
    have hq := q.isLt
    change (⟨_,_⟩ : Fin n) ≠ ⟨_,_⟩
    intro he
    have he' : lit j.1 j.2 / 2 = lit j.1 q / 2 := congrArg Fin.val he
    rcases lt_or_gt_of_ne hn with h | h
    · exact (hs q (by omega)).2 j.2 h he'
    · exact (hs j.2 (by omega)).2 q h he'.symm
  have sv : Function.Surjective v := by
    intro w
    obtain ⟨c,hc,p,hp,hv⟩ := hocc w w.isLt
    exact ⟨(⟨c,hc⟩,⟨p,by rwa [← (htri c hc).1]⟩),Fin.ext hv⟩
  have sa : Function.Surjective a := by
    intro b
    exact ⟨B ⟨b,⟨0,(hface b b.isLt).1⟩⟩,av _⟩
  have gl (g : PEqualNP.Outside.L_lib_25776.D (Fin m) → PEqualNP.Outside.L_lib_25776.K) (hg : ∀ j, g (PEqualNP.Outside.L_lib_25776.rot j) = g (N j)) :
      ∀ i j, v i = v j → g i = g j := by
    let G (c p : ℕ) := if hc : c < m then if hp : p < 3 then
      PEqualNP.Outside.L_lib_25776.bit (g (⟨c,hc⟩,⟨p,hp⟩)) else false else false
    have gg (j : PEqualNP.Outside.L_lib_25776.D (Fin m)) : G j.1 j.2 = PEqualNP.Outside.L_lib_25776.bit (g j) := by simp [G,j.1.isLt,j.2.isLt]
    have hg' (z : Q) : G (fk z.1 z.2) (fj z.1 z.2) =
        G (fk z.1 (nx z.1 z.2)) (fi z.1 (nx z.1 z.2)) := by
      have h := congrArg PEqualNP.Outside.L_lib_25776.bit (hg (B z))
      rw [nb, ← gg, ← gg] at h
      change G _ (PEqualNP.Outside.L_lib_25776.rot (B z)).2.val = G (fk z.1 (S z).2) (fi z.1 (S z).2) at h
      rwa [jp,sp] at h
    intro i j he
    apply PEqualNP.Outside.L_lib_25776.bit_inj
    rw [← gg,← gg]
    exact hlink G (fun a ha t ht => hg' ⟨⟨a,ha⟩,⟨t,ht⟩⟩) i.1 i.1.isLt i.2
      (by rw [(htri _ i.1.isLt).1]; exact i.2.isLt) j.1 j.1.isLt j.2
      (by rw [(htri _ j.1.isLt).1]; exact j.2.isLt) (congrArg Fin.val he)
  have fc (f : Fin n → PEqualNP.Outside.L_lib_25776.K) (hf : ∀ j : PEqualNP.Outside.L_lib_25776.D (Fin m), f (v j) = f (v (j.1,0))) :
      ∀ i j, f i = f j := by
    let g (u : ℕ) := if h : u < n then PEqualNP.Outside.L_lib_25776.bit (f ⟨u,h⟩) else false
    have gf (w : Fin n) : g w = PEqualNP.Outside.L_lib_25776.bit (f w) := by simp [g,w.isLt]
    have hg (c) (hc : c < m) (p) (hp : p < len c) :
        g (lit c p / 2) = g (lit c 0 / 2) := by
      let j : PEqualNP.Outside.L_lib_25776.D (Fin m) := (⟨c,hc⟩,⟨p,by rwa [← (htri c hc).1]⟩)
      exact (gf (v j)).trans ((congrArg PEqualNP.Outside.L_lib_25776.bit (hf j)).trans (gf (v (j.1,0))).symm)
    intro i j
    apply PEqualNP.Outside.L_lib_25776.bit_inj
    rw [← gf,← gf]
    exact (hconn g hg i i.isLt).trans (hconn g hg j j.isLt).symm
  have hcard : m + n + Fa.length = 3 * m + 2 := by
    rw [heuler]
    have hsum : ∑ c ∈ Finset.range m, len c = m * 3 := by
      calc
        _ = ∑ _ ∈ Finset.range m, 3 := Finset.sum_congr rfl fun c h => (htri _ (Finset.mem_range.mp h)).1
        _ = _ := by simp
    omega
  obtain ⟨x,hx⟩ := PEqualNP.Outside.L_lib_25776.map_color v a N hdiff (fun j => by
    obtain ⟨z,rfl⟩ := B.surjective j; exact jN z) (fun j => by
    obtain ⟨z,rfl⟩ := B.surjective j; rw [nb,av,av]; rfl) sv sa gl fc (by simpa using hcard)
  let A (u : ℕ) := if h : u < n then PEqualNP.Outside.L_lib_25776.bit (x ⟨u,h⟩) else false
  refine ⟨A,fun c hc => ?_⟩
  obtain ⟨p,hp⟩ := hx ⟨c,hc⟩
  let j : PEqualNP.Outside.L_lib_25776.D (Fin m) := (⟨c,hc⟩,p)
  let q := (PEqualNP.Outside.L_lib_25776.rot j).2
  have hy (i : PEqualNP.Outside.L_lib_25776.D (Fin m)) : A (lit i.1 i.2 / 2) = PEqualNP.Outside.L_lib_25776.bit (x (v i)) := by
    have hv := (v i).isLt
    change lit i.1 i.2 / 2 < n at hv
    simp [A,hv,v]
  obtain ⟨hl,hs⟩ := htri c hc
  refine ⟨p,by rw [hl]; exact p.isLt,q,by rw [hl]; exact q.isLt,?_⟩
  simp only [hs p p.isLt, hs q q.isLt, show ((0 : ℕ) == 1) = false from rfl, Bool.bne_false]
  change A (lit j.1 j.2 / 2) ≠ A (lit (PEqualNP.Outside.L_lib_25776.rot j).1 (PEqualNP.Outside.L_lib_25776.rot j).2 / 2)
  rw [hy,hy]
  exact fun h => hp (PEqualNP.Outside.L_lib_25776.bit_inj h)
