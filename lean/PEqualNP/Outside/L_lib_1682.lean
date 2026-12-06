import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1682_aux

variable {n m : Nat} (u v : Fin m → Fin n)

def incident (x : Fin n) (e : Fin m) := u e = x ∨ v e = x

def around (F : Finset (Fin m)) (x : Fin n) := F.filter fun e => u e = x ∨ v e = x

def edge (e : Fin m) (x y : Fin n) := (u e = x ∧ v e = y) ∨ (v e = x ∧ u e = y)

def adj (x y : Fin n) := ∃ e, edge u v e x y

def good (π : Equiv.Perm (Fin n)) := ∀ x, π x = x ∨ adj u v x (π x)

def forest := ∀ F : Finset (Fin m), F.Nonempty → ∃ x, (around u v F x).card = 1

theorem edge_symm {e x y} (h : edge u v e x y) : edge u v e y x := h.elim
  (fun ⟨a,b⟩ => Or.inr ⟨b,a⟩) (fun ⟨a,b⟩ => Or.inl ⟨b,a⟩)

theorem edge_inc {e x y} (h : edge u v e x y) : incident u v x e :=
  h.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)

theorem edge_det {e x y z}
    (a : edge u v e x y) (b : edge u v e x z) : y = z := by
  rcases a with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases b with ⟨h,g⟩ | ⟨h,g⟩ <;> grind

theorem edge_unique (f : forest u v) {a b x y} (h : edge u v a x y) (g : edge u v b x y) : a = b := by
  classical
  by_contra ne
  obtain ⟨z,hz⟩ := f {a,b} (by simp)
  have same : incident u v z a ↔ incident u v z b := by
    rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> rcases g with ⟨g1,g2⟩ | ⟨g1,g2⟩ <;>
      simp [incident,h1,h2,g1,g2,or_comm]
  by_cases ha : incident u v z a
  · have hb := same.mp ha
    simp only [around,Finset.filter_insert,Finset.filter_singleton,incident] at *
    simp [ha,hb,ne] at hz
  · have hb := mt same.mpr ha
    change ¬(u a = z ∨ v a = z) at ha
    change ¬(u b = z ∨ v b = z) at hb
    simp [around,Finset.filter_insert,Finset.filter_singleton,ha,hb] at hz

theorem invol (f : forest u v) {π : Equiv.Perm (Fin n)} (g : good u v π) :
    Function.Involutive π := by
  classical
  let unusual (a : Fin n) := π (π a) ≠ a
  have forward (a) (h : unusual a) : unusual (π a) := fun e => h (π.injective e)
  have witness (a) (h : unusual a) : ∃ e, edge u v e a (π a) :=
    (g a).resolve_left (fun e => h (by rw [e,e]))
  let F := Finset.univ.filter (fun e => ∃ a, unusual a ∧ edge u v e a (π a))
  intro a
  by_contra ha
  obtain ⟨e,he⟩ := witness a ha
  have ne : F.Nonempty := ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,ha,he⟩⟩
  obtain ⟨x,hx⟩ := f F ne
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp hx
  have hmem : j ∈ around u v F x := by simp [hj]
  obtain ⟨jf,jx⟩ := Finset.mem_filter.mp hmem
  obtain ⟨b,hb,eb⟩ := (Finset.mem_filter.mp jf).2
  have bx : x = b ∨ x = π b := by
    rcases eb with ⟨p,q⟩ | ⟨p,q⟩ <;> rcases jx with h | h <;> grind
  have ux : unusual x := bx.elim (fun e => e ▸ hb) (fun e => e ▸ forward b hb)
  let y := π.symm x
  have yx : π y = x := π.apply_symm_apply x
  have uy : unusual y := by
    intro h
    apply ux
    change π (π y) = y at h
    rw [yx] at h
    rw [h,yx]
  obtain ⟨a1,e1⟩ := witness x ux
  obtain ⟨a2,e2⟩ := witness y uy
  have eqj (c i) (hi : unusual i) (ec : edge u v c i (π i)) (inc : incident u v x c) : c = j := by
    have : c ∈ around u v F x := Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,hi,ec⟩,inc⟩
    simpa [hj] using this
  have h1 := eqj a1 x ux e1 (edge_inc u v e1)
  have e2' : edge u v a2 x y := yx ▸ edge_symm u v e2
  have h2 := eqj a2 y uy e2 (edge_inc u v e2')
  have opposite : π x = y := by
    rcases e1 with ⟨p,q⟩ | ⟨p,q⟩ <;> rcases e2' with ⟨r,s⟩ | ⟨r,s⟩ <;> grind
  exact ux (by rw [opposite,yx])

def moving (π : Equiv.Perm (Fin n)) (U : Finset (Fin n)) : Finset (Fin m) :=
  Finset.univ.filter (fun e => π (u e) = v e ∧ π (v e) = u e ∧ ¬(u e ∈ U ↔ v e ∈ U))

theorem moving_char (f : forest u v) {π : Equiv.Perm (Fin n)} (g : good u v π)
    (U : Finset (Fin n)) (x : Fin n) :
    (around u v (moving u v π U) x).card = if (π x ∈ U ↔ x ∈ U) then 0 else 1 := by
  classical
  have inv := invol u v f g
  have char (e) : e ∈ around u v (moving u v π U) x ↔ edge u v e x (π x) ∧ ¬(π x ∈ U ↔ x ∈ U) := by
    simp only [around,moving,Finset.mem_filter,Finset.mem_univ,true_and,edge]
    constructor
    · rintro ⟨⟨h1,h2,h⟩,hx | hx⟩ <;> subst x <;> grind
    · have := inv x
      rintro ⟨(⟨h1,h2⟩ | ⟨h1,h2⟩),hc⟩ <;> grind
  split_ifs with hx
  · apply Finset.card_eq_zero.mpr
    ext e
    simp [char,hx]
  · obtain ⟨e,he⟩ := (g x).resolve_left (fun eq => hx (by rw [eq]))
    apply Finset.card_eq_one.mpr
    refine ⟨e,?_⟩
    ext j
    rw [char,Finset.mem_singleton]
    exact ⟨fun h => edge_unique u v f h.1 he,fun h => h ▸ ⟨he,hx⟩⟩

def diff {α : Type} [DecidableEq α] (A B : Finset α) := A \ B ∪ B \ A

theorem around_diff (A B : Finset (Fin m)) (x : Fin n) :
    around u v (diff A B) x = diff (around u v A x) (around u v B x) := by
  ext j
  simp only [diff,around,Finset.mem_union,Finset.mem_filter,Finset.mem_sdiff]
  tauto

theorem size_diff {α : Type} [DecidableEq α] (A B : Finset α) :
    (diff A B).card + 2*(A ∩ B).card = A.card + B.card := by
  have dis : Disjoint (A \ B) (B \ A) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hj).1
  rw [diff,Finset.card_union_of_disjoint dis]
  have a := Finset.card_sdiff_add_card_inter A B
  have b := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm B A] at b
  omega

theorem im_mem {π : Equiv.Perm (Fin n)} (inv : Function.Involutive π) (U : Finset (Fin n)) (x) :
    x ∈ U.image (fun i => π i) ↔ π x ∈ U := by
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    rwa [inv]
  · exact fun h => Finset.mem_image.mpr ⟨_,h,inv _⟩

theorem forward (f : forest u v) (U : Finset (Fin n)) {π ρ : Equiv.Perm (Fin n)}
    (p : good u v π) (r : good u v ρ) :
    ∃ F, (∀ x, (around u v F x).card ≤ 2) ∧
      Finset.univ.filter (fun x => (around u v F x).card % 2 = 1) =
        diff (U.image (fun i => π i)) (U.image (fun i => ρ i)) := by
  classical
  let A := moving u v π U
  let B := moving u v ρ U
  have h (x) := size_diff (around u v A x) (around u v B x)
  have sizes (x) : (around u v (diff A B) x).card + 2*((around u v A x) ∩ (around u v B x)).card =
      (if (π x ∈ U ↔ x ∈ U) then 0 else 1) + (if (ρ x ∈ U ↔ x ∈ U) then 0 else 1) := by
    rw [around_diff,h]
    exact congrArg₂ (· + ·) (moving_char u v f p U x) (moving_char u v f r U x)
  refine ⟨diff A B,?_,?_⟩
  · intro x
    have hh := sizes x
    split_ifs at hh <;> omega
  · apply Finset.ext
    intro x
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ,true_and,diff,Finset.mem_union,Finset.mem_sdiff,
      im_mem (invol u v f p),im_mem (invol u v f r)]
    have hh := sizes x
    change (around u v (diff A B) x).card % 2 = 1 ↔ _
    by_cases hp : π x ∈ U <;> by_cases hr : ρ x ∈ U <;> by_cases hU : x ∈ U <;>
      simp only [hp,hr,hU,iff_true,iff_false,ite_true,ite_false,not_false_eq_true,
        not_true_eq_false,and_true,and_false,or_true,or_false] at hh ⊢ <;> omega

theorem colors (loops : ∀ e, u e ≠ v e) (f : forest u v) (F : Finset (Fin m))
    (d : ∀ x, (around u v F x).card ≤ 2) :
    ∃ (c : Fin m → Bool) (b : Fin n → Bool),
    (∀ e ∈ F, b (u e) ≠ b (v e)) ∧
    ∀ x, ∀ e ∈ around u v F x, ∀ j ∈ around u v F x, c e = c j → e = j := by
  classical
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases nf : F.Nonempty
    · obtain ⟨x,hx⟩ := f F nf
      obtain ⟨e,ex⟩ := Finset.card_eq_one.mp hx
      have em : e ∈ around u v F x := by simp [ex]
      obtain ⟨ef,xe⟩ := Finset.mem_filter.mp em
      let G := F.erase e
      have sub : G ⊂ F := Finset.erase_ssubset ef
      have mon (z) : around u v G z ⊆ around u v F z :=
        Finset.filter_subset_filter _ (Finset.erase_subset _ _)
      obtain ⟨c,b,bp,cp⟩ := ih G sub (fun z => (Finset.card_le_card (mon z)).trans (d z))
      let y := if u e = x then v e else u e
      have ed : edge u v e x y := by
        dsimp [y]
        split_ifs with h
        · exact Or.inl ⟨h,rfl⟩
        · exact Or.inr ⟨xe.resolve_left h,rfl⟩
      have xy : x ≠ y := by rcases ed with ⟨h,g⟩ | ⟨h,g⟩ <;> grind
      have zj (i) (hi : i ∈ F) (ne : i ≠ e) : u i ≠ x ∧ v i ≠ x := by
        by_contra! h
        have hinc : u i = x ∨ v i = x := by tauto
        have mem : i ∈ around u v F x := Finset.mem_filter.mpr ⟨hi,hinc⟩
        simp [ex,ne] at mem
      have aroundG : around u v G y = (around u v F y).erase e := by
        ext i
        simp [around,G,and_assoc]
      have ey : e ∈ around u v F y := Finset.mem_filter.mpr ⟨ef,edge_inc u v (edge_symm u v ed)⟩
      have small : (around u v G y).card ≤ 1 := by
        have := d y
        have := Finset.card_erase_add_one ey
        rw [aroundG]
        omega
      let color := !(decide (∃ j ∈ around u v G y, c j = true))
      have newcolor (j) (hj : j ∈ around u v G y) : color ≠ c j := by
        cases eq : c j
        · have hh : ¬∃ z ∈ around u v G y, c z = true := by
            rintro ⟨z,hz,e⟩
            have := Finset.card_le_one.mp small z hz j hj
            grind
          simp [color,hh]
        · have hh : ∃ z ∈ around u v G y, c z = true := ⟨j,hj,eq⟩
          simp [color,hh]
      let c' (j) := if j = e then color else c j
      let b' (z) := if z = x then !(b y) else b z
      refine ⟨c',b',?_,?_⟩
      · intro j hj
        by_cases h : j = e
        · subst j
          rcases ed with ⟨p,q⟩ | ⟨p,q⟩ <;> simp [b',p,q,xy.symm]
        · obtain ⟨p,q⟩ := zj j hj h
          simpa [b',p,q] using bp j (Finset.mem_erase.mpr ⟨h,hj⟩)
      · have unequal (z j) (he : e ∈ around u v F z) (hj : j ∈ around u v F z) (ne : j ≠ e) :
            c' e ≠ c' j := by
          have zz : z = x ∨ z = y := by
            have := (Finset.mem_filter.mp he).2
            rcases ed with ⟨p,q⟩ | ⟨p,q⟩ <;> grind
          rcases zz with rfl | rfl
          · have := Finset.mem_singleton.mp (ex ▸ hj)
            contradiction
          · have mem : j ∈ around u v G y := by
              rw [aroundG]
              exact Finset.mem_erase.mpr ⟨ne,hj⟩
            simpa [c',ne] using newcolor j mem
        intro z i hi j hj eq
        by_cases ie : i = e
        · subst i
          by_contra ne
          exact unequal z j hi hj (Ne.symm ne) eq
        by_cases je : j = e
        · subst j
          exact (unequal z i hj hi ie eq.symm).elim
        · apply cp z i (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ie,(Finset.mem_filter.mp hi).1⟩,
              (Finset.mem_filter.mp hi).2⟩) j (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
              ⟨je,(Finset.mem_filter.mp hj).1⟩,(Finset.mem_filter.mp hj).2⟩)
          simpa [c',ie,je] using eq
    · have : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp nf
      subst F
      exact ⟨fun _ => false,fun _ => false,by simp,by simp [around]⟩

theorem matching (M : Finset (Fin m)) (hh : ∀ x, (around u v M x).card ≤ 1) :
    ∃ π : Equiv.Perm (Fin n), good u v π ∧ Function.Involutive π ∧
      ∀ x, ((around u v M x = ∅ → π x = x) ∧ (∀ e ∈ around u v M x, edge u v e x (π x))) := by
  classical
  let f (x) := if h : ∃ e ∈ M, incident u v x e then
    let e := Classical.choose h
    if u e = x then v e else u e
    else x
  have edgef (x e) (he : e ∈ around u v M x) : edge u v e x (f x) := by
    have h : ∃ j ∈ M, incident u v x j := ⟨e,(Finset.mem_filter.mp he).1,(Finset.mem_filter.mp he).2⟩
    have h' : Classical.choose h ∈ around u v M x := Finset.mem_filter.mpr (Classical.choose_spec h)
    have eq := Finset.card_le_one.mp (hh x) _ h' _ he
    simp only [f,dite_eq_left h,eq]
    split_ifs with p
    · exact Or.inl ⟨p,rfl⟩
    · exact Or.inr ⟨(Finset.mem_filter.mp he).2.resolve_left p,rfl⟩
  have fixed (x) (h : around u v M x = ∅) : f x = x := by
    have hh : ¬∃ e ∈ M, incident u v x e := by
      rintro ⟨e,he,inc⟩
      have hm : e ∈ around u v M x := Finset.mem_filter.mpr ⟨he,inc⟩
      simp [h] at hm
    simp [f,hh]
  have inv : Function.Involutive f := by
    intro x
    by_cases h : (around u v M x).Nonempty
    · obtain ⟨e,he⟩ := h
      have h' := edge_symm u v (edgef x e he)
      have he' : e ∈ around u v M (f x) := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1,edge_inc u v h'⟩
      exact edge_det u v (edgef _ e he') h'
    · rw [fixed x (Finset.not_nonempty_iff_eq_empty.mp h),fixed x (Finset.not_nonempty_iff_eq_empty.mp h)]
  refine ⟨⟨f,f,inv,inv⟩,?_,inv,fun x => ⟨fixed x,edgef x⟩⟩
  intro x
  by_cases h : (around u v M x).Nonempty
  · obtain ⟨e,he⟩ := h
    exact Or.inr ⟨e,edgef x e he⟩
  · exact Or.inl (fixed x (Finset.not_nonempty_iff_eq_empty.mp h))

theorem backward (loops : ∀ e, u e ≠ v e) (f : forest u v) (F : Finset (Fin m))
    (d : ∀ x, (around u v F x).card ≤ 2) :
    ∃ (U : Finset (Fin n)) (π ρ : Equiv.Perm (Fin n)), good u v π ∧ good u v ρ ∧
      diff (U.image (fun i => π i)) (U.image (fun i => ρ i)) =
        Finset.univ.filter (fun x => (around u v F x).card % 2 = 1) := by
  classical
  obtain ⟨c,b,bp,cp⟩ := colors u v loops f F d
  let M (i : Bool) := F.filter (fun e => c e = i)
  let U := Finset.univ.filter (fun z => b z = true)
  have am (i x e) : e ∈ around u v (M i) x ↔ e ∈ around u v F x ∧ c e = i := by
    simp [around,M,and_left_comm,and_comm]
  have make (i : Bool) : ∃ π : Equiv.Perm (Fin n), good u v π ∧ Function.Involutive π ∧
      ∀ x, (around u v (M i) x).card = if (π x ∈ U ↔ x ∈ U) then 0 else 1 := by
    have small (x) : (around u v (M i) x).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro e he j hj
      obtain ⟨h,p⟩ := (am ..).mp he
      obtain ⟨g,q⟩ := (am ..).mp hj
      exact cp x e h j g (p.trans q.symm)
    obtain ⟨π,g,iv,sp⟩ := matching u v (M i) small
    refine ⟨π,g,iv,?_⟩
    intro x
    by_cases ne : (around u v (M i) x).Nonempty
    · obtain ⟨e,he⟩ := ne
      have diffb := bp e (Finset.mem_filter.mp ((am ..).mp he).1).1
      have flag : ¬(π x ∈ U ↔ x ∈ U) := by
        simp only [U,Finset.mem_filter,Finset.mem_univ,true_and]
        rcases (sp x).2 e he with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> grind
      rw [ite_eq_right flag]
      have := small x
      have := Finset.card_pos.mpr (show (around u v (M i) x).Nonempty from ⟨e,he⟩)
      omega
    · have em := Finset.not_nonempty_iff_eq_empty.mp ne
      simp [em,(sp x).1 em]
  obtain ⟨π,p,ip,sp⟩ := make false
  obtain ⟨ρ,r,ir,sr⟩ := make true
  refine ⟨U,π,ρ,p,r,?_⟩
  apply Finset.ext
  intro x
  have dj : Disjoint (around u v (M false) x) (around u v (M true) x) := by
    apply Finset.disjoint_left.mpr
    intro e he hj
    exact Bool.false_ne_true (((am ..).mp he).2.symm.trans ((am ..).mp hj).2)
  have un : around u v (M false) x ∪ around u v (M true) x = around u v F x := by
    ext e
    rw [Finset.mem_union,am,am]
    cases c e <;> simp
  have h := Finset.card_union_of_disjoint dj
  rw [un,sp,sr] at h
  rw [Finset.mem_filter]
  simp only [diff,Finset.mem_union,Finset.mem_sdiff,im_mem ip,im_mem ir,Finset.mem_univ,true_and]
  rw [h]
  by_cases hp : π x ∈ U <;> by_cases hr : ρ x ∈ U <;> by_cases hU : x ∈ U <;>
    simp only [hp,hr,hU,iff_true,iff_false,ite_true,ite_false,not_false_eq_true,
      not_true_eq_false,and_true,and_false,or_true,or_false] <;> decide

def traceable (x y : Fin n) (V : Finset (Fin n)) := ∃ F : Finset (Fin m),
  (∀ i, (around u v F i).card ≤ 2) ∧ (around u v F y).card ≤ 1 ∧
  (∀ i, (around u v F i).card % 2 = 1 ↔ (i = x ∧ i ≠ y) ∨ (i = y ∧ i ≠ x)) ∧
  (∀ e ∈ F, u e ∈ V ∧ v e ∈ V)

theorem path_exists {x y : Fin n} (path : Relation.ReflTransGen (adj u v) x y) :
    ∃ V : Finset (Fin n), x ∈ V ∧ y ∈ V ∧ ∀ z ∈ V, traceable u v x z V := by
  classical
  induction path with
  | refl =>
    refine ⟨{x},by simp,by simp,?_⟩
    intro z hz
    have := Finset.mem_singleton.mp hz
    subst z
    exact ⟨∅,by simp [around],by simp [around],by simp [around],by simp⟩
  | @tail y z _ step ih =>
    obtain ⟨V,hx,hy,t⟩ := ih
    by_cases hz : z ∈ V
    · exact ⟨V,hx,hz,t⟩
    obtain ⟨e,ee⟩ := step
    obtain ⟨F,bnd,last,odd,inside⟩ := t y hy
    have ne : e ∉ F := by
      intro he
      rcases ee with ⟨p,q⟩ | ⟨p,q⟩
      · exact hz (q ▸ (inside e he).2)
      · exact hz (q ▸ (inside e he).1)
    have noZ : around u v F z = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      obtain ⟨h,a | a⟩ := Finset.mem_filter.mp hj
      · exact hz (a ▸ (inside j h).1)
      · exact hz (a ▸ (inside j h).2)
    have yz : y ≠ z := fun e => hz (e ▸ hy)
    have xz : x ≠ z := fun e => hz (e ▸ hx)
    have upd (i) : (around u v (insert e F) i).card = (around u v F i).card +
        if i = y ∨ i = z then 1 else 0 := by
      have h : (u e = i ∨ v e = i) ↔ (i = y ∨ i = z) := by
        rcases ee with ⟨p,q⟩ | ⟨p,q⟩ <;> grind
      have he : e ∉ around u v F i := fun hm => ne (Finset.mem_filter.mp hm).1
      simp only [around,Finset.filter_insert]
      split_ifs <;> simp_all [around]
    refine ⟨insert z V,Finset.mem_insert_of_mem hx,Finset.mem_insert_self ..,?_⟩
    intro w hw
    rcases Finset.mem_insert.mp hw with hw | hw
    · subst w
      refine ⟨insert e F,?_,?_,?_,?_⟩
      · intro i
        rw [upd]
        by_cases iy : i = y
        · subst i
          simp
          omega
        by_cases iz : i = z
        · simp [iz,noZ]
        · simpa [iy,iz] using bnd i
      · simp [upd,noZ]
      · intro i
        rw [upd]
        have hh := odd i
        by_cases iy : i = y
        · subst i
          by_cases ix : y = x <;> simp [ix,yz] at hh ⊢ <;> omega
        by_cases iz : i = z
        · subst i
          simp [noZ,xz.symm,yz.symm]
        · simpa [iy,iz] using hh
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · rcases ee with ⟨p,q⟩ | ⟨p,q⟩ <;> simp [p,q,hy]
        · exact ⟨Finset.mem_insert_of_mem (inside j hj).1,Finset.mem_insert_of_mem (inside j hj).2⟩
    · obtain ⟨G,b,l,o,s⟩ := t w hw
      exact ⟨G,b,l,o,fun j hj => ⟨Finset.mem_insert_of_mem (s j hj).1,Finset.mem_insert_of_mem (s j hj).2⟩⟩

theorem component_inj {P : Finset (Fin n)}
    (sep : ∀ x y : Fin n, x ≠ y → Relation.ReflTransGen (adj u v) x y → x ∈ P ∨ y ∈ P)
    (U : Finset (Fin n)) {π ρ : Equiv.Perm (Fin n)} (g : good u v π) (h : good u v ρ)
    (eq : U.image (fun i => π i) ∩ P = U.image (fun i => ρ i) ∩ P) :
    U.image (fun i => π i) = U.image (fun i => ρ i) := by
  classical
  let A := U.image (fun i => π i)
  let B := U.image (fun i => ρ i)
  have agree (x) (hx : x ∈ P) : x ∈ A ↔ x ∈ B := by
    have hh := Finset.ext_iff.mp eq x
    simpa [hx,A,B] using hh
  apply Finset.ext
  intro x
  by_cases xp : x ∈ P
  · exact agree x xp
  let V := Finset.univ.filter (fun z => Relation.ReflTransGen (adj u v) x z)
  have xv : x ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Relation.ReflTransGen.refl⟩
  have rest (z) (hz : z ∈ V) (ne : z ≠ x) : z ∈ P :=
    (sep _ _ ne.symm (Finset.mem_filter.mp hz).2).resolve_left xp
  have count (σ : Equiv.Perm (Fin n)) (goodσ : good u v σ) :
      ((U.image (fun i => σ i)) ∩ V).card = (U ∩ V).card := by
    have stable (i : Fin n) : i ∈ V ↔ σ i ∈ V := by
      rcases goodσ i with e | ⟨e,he⟩
      · rw [e]
      · simp only [V,Finset.mem_filter,Finset.mem_univ,true_and]
        exact ⟨fun a => a.tail ⟨e,he⟩,fun a => a.tail ⟨e,edge_symm u v he⟩⟩
    have eq' : U.image (fun i => σ i) ∩ V = (U ∩ V).image (fun i => σ i) := by
      ext z
      simp only [Finset.mem_inter,Finset.mem_image]
      constructor
      · rintro ⟨⟨i,hi,rfl⟩,hz⟩
        exact ⟨i,⟨hi,(stable i).mpr hz⟩,rfl⟩
      · rintro ⟨i,⟨hi,hv⟩,rfl⟩
        exact ⟨⟨i,hi,rfl⟩,(stable i).mp hv⟩
    rw [eq',Finset.card_image_of_injective _ σ.injective]
  have sz : (A ∩ V).card = (B ∩ V).card := (count π g).trans (count ρ h).symm
  have eqv : (A ∩ V).erase x = (B ∩ V).erase x := by
    ext i
    simp only [Finset.mem_erase,Finset.mem_inter]
    by_cases iv : i ∈ V
    · by_cases ne : i = x
      · simp [ne]
      · simp [ne,iv,agree i (rest i iv ne)]
    · simp [iv]
  have eqc := congrArg Finset.card eqv
  change x ∈ A ↔ x ∈ B
  have mono (L R : Finset (Fin n)) (eqc : ((L ∩ V).erase x).card = ((R ∩ V).erase x).card)
      (sz : (L ∩ V).card = (R ∩ V).card) (hL : x ∈ L) : x ∈ R := by
    by_contra hR
    have hl : x ∈ L ∩ V := Finset.mem_inter.mpr ⟨hL,xv⟩
    have hr : x ∉ R ∩ V := fun hi => hR (Finset.mem_inter.mp hi).1
    rw [Finset.erase_eq_of_notMem hr] at eqc
    have := Finset.card_erase_add_one hl
    omega
  exact ⟨mono A B eqc sz,mono B A eqc.symm sz.symm⟩

theorem assembled (loops : ∀ e, u e ≠ v e) (f : forest u v) :
    (∀ D : Finset (Fin n),
      (∃ (U : Finset (Fin n)) (π ρ : Equiv.Perm (Fin n)), good u v π ∧ good u v ρ ∧ diff (U.image (fun i => π i)) (U.image (fun i => ρ i)) = D) ↔
      ∃ F : Finset (Fin m), (∀ x, (around u v F x).card ≤ 2) ∧
        Finset.univ.filter (fun x => (around u v F x).card % 2 = 1) = D) ∧
    ∀ P : Finset (Fin n),
      (∀ (U : Finset (Fin n)) π ρ, good u v π → good u v ρ →
        U.image (fun i => π i) ∩ P = U.image (fun i => ρ i) ∩ P →
        U.image (fun i => π i) = U.image (fun i => ρ i)) ↔
      ∀ x y : Fin n, x ≠ y → Relation.ReflTransGen (adj u v) x y → x ∈ P ∨ y ∈ P := by
  classical
  constructor
  · intro D
    constructor
    · rintro ⟨U,π,ρ,p,r,rfl⟩
      exact forward u v f U p r
    · rintro ⟨F,h,rfl⟩
      exact backward u v loops f F h
  · intro P
    refine ⟨?_,fun h U _ _ p r => component_inj u v h U p r⟩
    intro h x y ne path
    by_contra! miss
    obtain ⟨V,_,hy,walk⟩ := path_exists u v path
    obtain ⟨F,deg,_,odd,_⟩ := walk y hy
    obtain ⟨U,π,ρ,p,r,eq⟩ := backward u v loops f F deg
    let A := U.image (fun i => π i)
    let B := U.image (fun i => ρ i)
    have ab (z) : (z ∈ A ∧ z ∉ B ∨ z ∈ B ∧ z ∉ A) ↔ (z = x ∧ z ≠ y ∨ z = y ∧ z ≠ x) := by
      have hh := Finset.ext_iff.mp eq z
      simpa only [diff,Finset.mem_union,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_univ,true_and,
        odd,A,B] using hh
    have same : A ∩ P = B ∩ P := by
      ext z
      simp only [Finset.mem_inter]
      have := ab z
      by_cases zx : z = x <;> by_cases zy : z = y <;> grind
    have allsame : A = B := h U π ρ p r same
    have := (ab x).mpr (Or.inl ⟨rfl,ne⟩)
    simp [allsame] at this

end PEqualNP.Outside.L_lib_1682_aux

set_option maxHeartbeats 700000 in
theorem PEqualNP.Outside.L_lib_1682 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n m : Nat) (u v : Fin m → Fin n),
  let deg := fun (F : Finset (Fin m)) (x : Fin n) =>
    (F.filter (fun e => u e = x ∨ v e = x)).card
  (∀ e, u e ≠ v e) → (∀ F, F.Nonempty → ∃ x, deg F x = 1) →
  let adj := fun x y : Fin n =>
    ∃ e, (u e = x ∧ v e = y) ∨ (v e = x ∧ u e = y)
  let good := fun π : Equiv.Perm (Fin n) => ∀ x, π x = x ∨ adj x (π x)
  let image := fun (U : Finset (Fin n)) (π : Equiv.Perm (Fin n)) => U.image (fun i => π i)
  (∀ D : Finset (Fin n),
    (∃ U π ρ, good π ∧ good ρ ∧
      ((image U π \ image U ρ) ∪ (image U ρ \ image U π)) = D) ↔
    ∃ F : Finset (Fin m), (∀ x, deg F x ≤ 2) ∧
      Finset.univ.filter (fun x => deg F x % 2 = 1) = D) ∧
  ∀ P : Finset (Fin n),
    (∀ U π ρ, good π → good ρ → image U π ∩ P = image U ρ ∩ P →
      image U π = image U ρ) ↔
    ∀ x y : Fin n, x ≠ y → Relation.ReflTransGen adj x y → x ∈ P ∨ y ∈ P := by
  open PEqualNP.Outside.L_lib_1682_aux in
    classical
    dsimp only
    intro n m u v loops f
    have ff : forest u v := by
      unfold forest around
      convert! f using 0; congr!
    have h := assembled u v loops ff
    unfold good adj edge diff around at h
    convert! h using 0; congr!
