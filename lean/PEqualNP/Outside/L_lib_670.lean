import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_670_aux

def unit (e : Nat) : ℚ := 1 / 2^e

theorem unit_pos (e) : 0 < unit e := by unfold unit; positivity

theorem unit_anti {a b : Nat} (h : a ≤ b) : unit b ≤ unit a := by
  unfold unit
  gcongr
  norm_num

theorem unit_sum (a b) : unit (a+b) = unit a * unit b := by simp [unit,pow_add,mul_comm]

theorem spacing (l : List Nat) (D q r : Nat) (hq : 0 < q)
    (budget : (2*q*l.length : Nat) ≤ 2^D) (big : 2*q ≤ 2^D)
    (small : (l.map unit).sum < (r : ℚ)/q) :
    unit ((l.length+1)*D) ≤ (r : ℚ)/q - (l.map unit).sum := by
  by_cases h : l = []
  · subst l
    simp only [List.map_nil,List.sum_nil,List.length_nil,Nat.zero_add,Nat.one_mul,sub_zero] at *
    have hr : 0 < r := by by_contra! hn; simp [Nat.eq_zero_of_le_zero hn] at small
    unfold unit
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hpow : (q : ℚ) ≤ 2^D := by exact_mod_cast (show q ≤ 2^D by omega)
    have rr : (1 : ℚ) ≤ r := by exact_mod_cast hr
    nlinarith
  · obtain ⟨e,mem,least⟩ : ∃ e ∈ l, ∀ x ∈ l, e ≤ x := by
      have ne : l.toFinset.Nonempty := by simpa using h
      exact ⟨_, List.mem_toFinset.mp (l.toFinset.min'_mem ne),
        fun x hx => l.toFinset.min'_le x (List.mem_toFinset.mpr hx)⟩
    have hr : 0 < r := by
      have nneg : 0 ≤ (l.map unit).sum := List.sum_nonneg (by simpa using fun x (_ : x ∈ l) => (unit_pos x).le)
      by_contra! hn
      simp [Nat.eq_zero_of_le_zero hn] at small
      linarith
    by_cases hd : D ≤ e
    · have up : (l.map unit).sum ≤ (l.length : ℚ) * unit D := by
        calc
          _ ≤ (l.map (fun _ => unit D)).sum := List.sum_le_sum (fun x hx => unit_anti (hd.trans (least x hx)))
          _ = _ := by simp [nsmul_eq_mul]
      have qD : (2:ℚ)*q*l.length ≤ 2^D := by exact_mod_cast budget
      have qB : (2:ℚ)*q ≤ 2^D := by exact_mod_cast big
      have qr : (1:ℚ) ≤ r := by exact_mod_cast hr
      apply (unit_anti (show D ≤ (l.length+1)*D by nlinarith)).trans
      rw [le_sub_iff_add_le]
      calc
        unit D + (l.map unit).sum ≤ (1+l.length)*unit D := by linarith
        _ ≤ _ := by
          unfold unit
          have hq' : (0:ℚ) < q := by exact_mod_cast hq
          have hD : (0:ℚ) < 2^D := by positivity
          field_simp
          nlinarith [mul_nonneg (sub_nonneg.mpr qr) hD.le]
    · let tail := l.erase e
      let rest := tail.map (fun x => x-e)
      have len : tail.length + 1 = l.length := by simp [tail,List.length_erase_of_mem mem]; have := List.length_pos_of_mem mem; omega
      have len' : rest.length = tail.length := by simp [rest]
      have decomp : (l.map unit).sum = unit e * (1+(rest.map unit).sum) := by
        have perm := List.perm_cons_erase mem
        have he : (tail.map unit).sum = unit e * (rest.map unit).sum := by
          unfold rest
          rw [List.map_map,← List.sum_map_mul_left]
          apply congrArg List.sum
          apply List.map_congr_left
          intro x hx
          have hx' := least x (List.mem_of_mem_erase hx)
          change unit x = unit e * unit (x-e)
          rw [← unit_sum, Nat.add_sub_of_le hx']
        calc
          _ = unit e + (tail.map unit).sum := (perm.map unit).sum_eq
          _ = _ := by rw [he]; ring
      have den : (0:ℚ) < 2^e := by positivity
      have qpos : (0:ℚ) < q := by exact_mod_cast hq
      have nonneg : 0 ≤ (rest.map unit).sum := List.sum_nonneg (by simpa using fun x (_ : x ∈ rest) => (unit_pos x).le)
      rw [decomp] at small
      change (1 / (2:ℚ)^e) * (1+(rest.map unit).sum) < _ at small
      have hs : (1 + (rest.map unit).sum)*q < (r:ℚ)*2^e := by
        field_simp at small
        linarith
      have ge : q ≤ r*2^e := by
        exact_mod_cast (show (q:ℚ) ≤ (r:ℚ)*2^e by nlinarith)
      have cast : ((r*2^e-q : Nat) : ℚ) = r*2^e-q := by rw [Nat.cast_sub ge]; push_cast; rfl
      have hrec := spacing rest D q (r*2^e-q) hq
        (by nlinarith : 2*q*rest.length ≤ 2^D) big
        (by rw [cast,lt_div_iff₀ qpos]; linarith)
      rw [cast] at hrec
      calc
        unit ((l.length+1)*D) ≤ unit (e+(rest.length+1)*D) := unit_anti (by rw [← len,len']; nlinarith)
        _ = unit e * unit ((rest.length+1)*D) := unit_sum _ _
        _ ≤ unit e * (((r:ℚ)*2^e-q)/q-(rest.map unit).sum) := mul_le_mul_of_nonneg_left hrec (unit_pos _).le
        _ = _ := by rw [decomp]; unfold unit; field_simp; ring

termination_by l.length
decreasing_by simp [List.length_erase_of_mem mem]; have := List.length_pos_of_mem mem; omega

abbrev Word (α : Type) := α → Bool
abbrev Clause (α : Type) := (α × Bool) × (α × Bool)
abbrev Form (α : Type) := Finset (Clause α)

def sat {α : Type} (A : Form α) (x : Word α) := ∀ cl ∈ A, x cl.1.1 ≠ cl.1.2 ∨ x cl.2.1 ≠ cl.2.2

noncomputable def prob {α : Type} [Fintype α] (P : Word α → Prop) : ℚ := by
  classical
  exact (∑ x, if P x then 1 else 0) * unit (Fintype.card α)

theorem prob_as {α : Type} [Fintype α] [DecidableEq α] (P : Word α → Prop) [DecidablePred P] :
    prob P = (∑ x, if P x then 1 else 0) * unit (Fintype.card α) := by
  unfold prob
  congr 1
  apply Finset.sum_congr (by ext; simp)
  intro x _
  by_cases h : P x <;> simp [h]

theorem prob_card {α : Type} [Fintype α] [DecidableEq α] (P : Word α → Prop) [DecidablePred P] :
    prob P = ((Finset.univ.filter P).card : ℚ) * unit (Fintype.card α) := by
  rw [prob_as,Finset.sum_boole]

theorem prob_mono {α : Type} [Fintype α] {P Q : Word α → Prop} (h : ∀ x, P x → Q x) :
    prob P ≤ prob Q := by
  classical
  rw [prob_card,prob_card]
  apply mul_le_mul_of_nonneg_right _ (unit_pos _).le
  exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right Finset.univ (fun x _ => h x))

theorem prob_congr {α : Type} [Fintype α] {P Q : Word α → Prop} (h : ∀ x, P x ↔ Q x) :
    prob P = prob Q := le_antisymm (prob_mono fun x => (h x).1) (prob_mono fun x => (h x).2)

theorem prob_all {α : Type} [Fintype α] : prob (fun _ : Word α => True) = 1 := by
  simp [prob,unit,Word,Fintype.card_pi]

def restrict {α : Type} (U : Finset α) (x : Word α) : Word U := fun i => x i

theorem partitionP {α : Type} [Fintype α] [DecidableEq α] (U : Finset α) (P : Word α → Prop) :
    prob P = ∑ y : Word U, prob (fun x => P x ∧ restrict U x = y) := by
  classical
  simp only [prob_as,← Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Word U))) (t := (Finset.univ : Finset (Word α)))]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : P x <;> simp [h]

theorem cylinder {α : Type} [Fintype α] (U : Finset α) (y : Word U) :
    prob (fun x => restrict U x = y) = unit U.card := by
  classical
  let E := Equiv.piEquivPiSubtypeProd (fun i => i ∈ U) (fun _ => Bool)
  have h : (∑ x : Word α, (if restrict U x = y then (1:ℚ) else 0)) =
      ∑ z : Word U × Word {i // i ∉ U}, if z.1 = y then 1 else 0 :=
    Fintype.sum_equiv E _ _ (fun _ => rfl)
  have hc : Fintype.card {i // i ∉ U} + U.card = Fintype.card α := by
    rw [Fintype.card_subtype_compl]; simp [Nat.sub_add_cancel (Finset.card_le_univ U)]
  rw [prob_as]
  rw [h,Fintype.sum_prod_type,← hc,unit_sum]
  have per (x : Word U) : (∑ _ : Word {i // i ∉ U}, if x = y then (1:ℚ) else 0) =
      if x = y then (2:ℚ)^(Fintype.card {i // i ∉ U}) else 0 := by
    by_cases e : x = y <;> simp [e,Word,Fintype.card_pi]
  simp only [per,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp [unit]

theorem marginal {α β : Type} [Fintype α] [Fintype β] (e : α ↪ β) (P : Word α → Prop) :
    prob (fun x : Word β => P (x ∘ e)) = prob P := by
  classical
  let U := Finset.univ.map e
  let E : α ≃ U := Equiv.ofBijective (fun i => (⟨e i, by simp [U]⟩ : U)) (by
    constructor
    · exact fun i j h => e.injective (congrArg Subtype.val h)
    · intro j
      obtain ⟨i,_,hi⟩ := Finset.mem_map.mp j.property
      exact ⟨i,Subtype.ext hi⟩)
  rw [partitionP U]
  let H := E.arrowCongr (Equiv.refl Bool)
  trans ∑ y : Word α, if P y then unit U.card else 0
  · apply Fintype.sum_equiv (M := ℚ) H.symm
    intro y
    have he (x : Word β) (h : restrict U x = y) : x ∘ e = H.symm y := by
      funext i
      exact congrFun h (E i)
    by_cases hy : P (H.symm y)
    · simp only [hy,ite_true]
      rw [← cylinder U y]
      exact prob_congr (fun x => ⟨And.right,fun h => ⟨(he x h) ▸ hy,h⟩⟩)
    · simp only [hy,ite_false]
      have eq := prob_congr (P := fun x : Word β => P (x ∘ e) ∧ restrict U x = y)
        (Q := fun _ => False) (by intro x; constructor; rintro ⟨hx,h⟩; exact hy ((he x h) ▸ hx); simp)
      simpa [prob] using eq
  · simp only [U,Finset.card_map,Finset.card_univ,prob_as,Finset.sum_mul,ite_mul,one_mul,zero_mul]

def Dep {α : Type} (U : Finset α) (P : Word α → Prop) :=
  ∀ x y, (∀ i ∈ U, x i = y i) → (P x ↔ P y)

def fill {α : Type} [DecidableEq α] (U : Finset α) (y : Word U) : Word α :=
  fun i => if hi : i ∈ U then y ⟨i,hi⟩ else false

theorem depends {α : Type} [DecidableEq α] (U : Finset α) {P : Word α → Prop}
    (hp : Dep U P) (x : Word α) : P x ↔ P (fill U (restrict U x)) :=
  hp _ _ (by intro i hi; simp [fill,hi,restrict])

theorem indep {α : Type} [Fintype α] [DecidableEq α] (U : Finset α) (P Q : Word α → Prop)
    (hp : Dep U P) (hq : Dep Uᶜ Q) :
    prob (fun x => P x ∧ Q x) = prob P * prob Q := by
  classical
  let p := fun y : Word U => P (fill U y)
  let q := fun y : Word (Uᶜ : Finset α) => Q (fill Uᶜ y)
  let E : Word α ≃ Word U × Word (Uᶜ : Finset α) := {
    toFun := fun x => (restrict U x,restrict Uᶜ x)
    invFun := fun z i => if h : i ∈ U then z.1 ⟨i,h⟩ else z.2 ⟨i,Finset.mem_compl.mpr h⟩
    left_inv := by intro x; funext i; dsimp; split <;> rfl
    right_inv := by
      rintro ⟨x,y⟩
      apply Prod.ext <;> funext i
      · simp [restrict,i.property]
      · simp [restrict,Finset.mem_compl.mp i.property] }
  have h (x : Word α) : (P x ∧ Q x) ↔ (p (E x).1 ∧ q (E x).2) :=
    (depends _ hp x).and (depends _ hq x)
  have m (S : Finset α) (G : Word α → Prop) (hd : Dep S G) :
      prob G = prob (fun y => G (fill S y)) := by
    rw [← marginal (Function.Embedding.subtype (fun i => i ∈ S)) (fun y => G (fill S y))]
    exact prob_congr (depends S hd)
  rw [m _ _ hp,m _ _ hq]
  change _ = prob p * prob q
  have hs := Fintype.sum_equiv E (fun x => if P x ∧ Q x then (1:ℚ) else 0)
    (fun z => (if p z.1 then 1 else 0) * (if q z.2 then 1 else 0))
    (by intro x; simp only [h]; split_ifs <;> simp_all)
  rw [Fintype.sum_prod_type] at hs
  change _ = ∑ x : Word U, ∑ y : Word (Uᶜ : Finset α), (if p x then (1:ℚ) else 0) * (if q y then 1 else 0) at hs
  simp only [← Finset.mul_sum,← Finset.sum_mul] at hs
  simp only [prob_as]
  rw [hs,← Finset.card_add_card_compl U,unit_sum]
  simp only [Fintype.card_coe]
  ring

def accept {α : Type} (cl : Clause α) (x : Word α) :=
  x cl.1.1 ≠ cl.1.2 ∨ x cl.2.1 ≠ cl.2.2

theorem coverLemma {α : Type} [Fintype α] [DecidableEq α] (A : Form α)
    (real : ∀ cl ∈ A, ∃ x, ¬ accept cl x) :
    ∃ (U : Finset α) (m : Nat), U.card ≤ 2*m ∧
      (∀ cl ∈ A, cl.1.1 ∈ U ∨ cl.2.1 ∈ U) ∧ prob (sat A) ≤ (3/4:ℚ)^m := by
  classical
  by_cases ha : A.Nonempty
  · obtain ⟨cl,hcl⟩ := ha
    let I : Finset α := {cl.1.1,cl.2.1}
    let B := A.filter (fun c => c.1.1 ∉ I ∧ c.2.1 ∉ I)
    have sub : B ⊆ A := Finset.filter_subset _ _
    have lt : B.card < A.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,
      by intro he; have : cl ∈ B := he ▸ hcl; simp [B,I,hcl] at this⟩)
    obtain ⟨U,m,hu,hcover,hprob⟩ := coverLemma B (fun c hc => real c (sub hc))
    have hI : I.card ≤ 2 := Finset.card_insert_le .. |>.trans (by simp)
    refine ⟨I ∪ U,m+1,(Finset.card_union_le ..).trans (by omega),?_,?_⟩
    · intro c hc
      by_cases h : c.1.1 ∉ I ∧ c.2.1 ∉ I
      · simpa [h.1,h.2] using hcover c (Finset.mem_filter.mpr ⟨hc,h⟩)
      · simp only [Finset.mem_union]; tauto
    · have pI : Dep I (accept cl) := by
        intro x y eq; unfold accept; rw [eq cl.1.1 (by simp [I]),eq cl.2.1 (by simp [I])]
      have pB : Dep Iᶜ (sat B) := by
        intro x y eq
        have h (c) (hc : c ∈ B) := (Finset.mem_filter.mp hc).2
        unfold sat
        apply forall_congr'; intro c
        apply forall_congr'; intro hc
        rw [eq _ (Finset.mem_compl.mpr (h c hc).1),eq _ (Finset.mem_compl.mpr (h c hc).2)]
      obtain ⟨x,hx⟩ := real cl hcl
      have upper : prob (accept cl) ≤ 3/4 := by
        have le := prob_mono (P := accept cl) (Q := fun y => restrict I y ≠ restrict I x)
          (by intro y hy he; apply hx; apply (pI _ _ _).mp hy; intro i hi; exact congrFun he ⟨i,hi⟩)
        have e : prob (fun y => restrict I y ≠ restrict I x) + prob (fun y => restrict I y = restrict I x) = 1 := by
          rw [← prob_all (α := α)]
          simp only [prob_as,← add_mul,← Finset.sum_add_distrib]
          congr 1
          apply Finset.sum_congr rfl
          intro y _
          by_cases h : restrict I y = restrict I x <;> simp [h]
        rw [cylinder] at e
        have h := unit_anti hI
        change (1/4:ℚ) ≤ unit I.card at h
        linarith
      calc
        _ ≤ prob (fun x => accept cl x ∧ sat B x) := prob_mono (fun x h => ⟨h cl hcl,fun c hc => h c (sub hc)⟩)
        _ = _ := indep I _ _ pI pB
        _ ≤ (3/4:ℚ) * (3/4)^m := by
          apply mul_le_mul upper hprob _ (by norm_num)
          rw [prob_card]
          exact mul_nonneg (by positivity) (unit_pos _).le
        _ = _ := by ring
  · refine ⟨∅,0,by simp,by simp [Finset.not_nonempty_iff_eq_empty.mp ha],?_⟩
    simpa using (prob_mono (P := sat A) (Q := fun _ => True) (by simp)).trans_eq prob_all
termination_by A.card
decreasing_by exact lt

def Two {α : Type} (P : Word α → Prop) := ∀ x, ¬ P x → ∃ i j : α,
  ∀ y, y i = x i → y j = x j → ¬ P y

theorem two_sat {α : Type} (A : Form α) : Two (sat A) := by
  classical
  intro x hx
  simp only [sat,not_forall,not_or,not_not] at hx
  obtain ⟨cl,hc,h₁,h₂⟩ := hx
  exact ⟨_,_,fun y e f hy => (hy cl hc).elim (fun h => h (e.trans h₁)) (fun h => h (f.trans h₂))⟩

theorem represent {α : Type} [Fintype α] (P : Word α → Prop) (two : Two P) :
    ∃ A : Form α, ∀ x, sat A x ↔ P x := by
  classical
  let A := Finset.univ.filter (fun cl : Clause α => ∀ x, P x → accept cl x)
  refine ⟨A,fun x => ⟨?_,?_⟩⟩
  · intro hx
    by_contra hn
    obtain ⟨i,j,h⟩ := two x hn
    have mem : ((i,x i),(j,x j)) ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      intro y hy
      change y i ≠ x i ∨ y j ≠ x j
      by_contra! ne
      exact h _ ne.1 ne.2 hy⟩
    exact (hx _ mem).elim (fun e => e rfl) (fun e => e rfl)
  · intro hx cl hc
    exact (Finset.mem_filter.mp hc).2 x hx

theorem two_precomp {α β : Type} {P : Word α → Prop} (hp : Two P)
    (f : Word β → Word α) (hf : ∀ i, ∃ j, ∀ x y, x j = y j → f x i = f y i) :
    Two (fun x => P (f x)) := by
  intro x hx
  obtain ⟨i,j,h⟩ := hp _ hx
  obtain ⟨u,hu⟩ := hf i
  obtain ⟨v,hv⟩ := hf j
  exact ⟨u,v,fun y d e => h _ (hu _ _ d) (hv _ _ e)⟩

theorem compress {α : Type} [Fintype α] [DecidableEq α] (P : Word α → Prop) (hp : Two P)
    (S : Finset α) (ds : Dep S P) (K : Nat) (hk : 0 < K) (bound : S.card ≤ K) :
    ∃ A : Form (Fin K), prob (sat A) = prob P := by
  classical
  let e : S ↪ Fin K := (Fintype.equivFin S).toEmbedding.trans
    (Fin.castLEEmb (by simpa using bound))
  let f := fun (x : Word (Fin K)) => fill S (x ∘ e)
  obtain ⟨A,ha⟩ := represent (fun x => P (f x)) (two_precomp hp f (by
    intro i
    by_cases hi : i ∈ S
    · exact ⟨e ⟨i,hi⟩,fun x y h => by simpa [f,fill,hi] using h⟩
    · exact ⟨⟨0,hk⟩,fun x y _ => by simp [f,fill,hi]⟩))
  refine ⟨A,(prob_congr ha).trans ?_⟩
  calc
    _ = prob (fun y => P (fill S y)) := marginal e (fun y => P (fill S y))
    _ = prob (fun x : Word α => P (fill S (restrict S x))) :=
      (marginal (Function.Embedding.subtype (fun i => i ∈ S)) (fun y => P (fill S y))).symm
    _ = _ := prob_congr (fun x => (depends S ds x).symm)

noncomputable def nb {α : Type} [Fintype α] [DecidableEq α] (A : Form α) (U : Finset α) (i : α) (b : Bool) :=
  open Classical in Finset.univ.filter (fun t => t ∉ U ∧ ∃ cl ∈ A,
    (cl.1 = (i,b) ∧ cl.2.1 = t) ∨ (cl.2 = (i,b) ∧ cl.1.1 = t))

noncomputable def front {α : Type} [Fintype α] [DecidableEq α] (A : Form α) (U : Finset α) (y : Word U) :=
  U ∪ Finset.univ.biUnion (fun i : U => nb A U i (y i))

theorem forcedBits {α : Type} [Fintype α] [DecidableEq α] (A : Form α) (U : Finset α) (x z : Word α)
    (hx : sat A x) (hz : sat A z) (e : restrict U x = restrict U z) :
    restrict (front A U (restrict U x)) x = restrict (front A U (restrict U x)) z := by
  funext t
  rcases Finset.mem_union.mp t.property with ht|ht
  · exact congrFun e ⟨_,ht⟩
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp ht
  obtain ⟨_,cl,hcl,hh⟩ := (Finset.mem_filter.mp hi).2
  have a := hx cl hcl
  have b := hz cl hcl
  have eq : x i = z i := congrFun e i
  change x t = z t
  rcases hh with ⟨h,j⟩|⟨h,j⟩
  · have f := congrArg Prod.fst h
    have g := congrArg Prod.snd h
    change cl.1.2 = x i at g
    rw [show cl.1.1 = i.val from f,g,j] at a b
    exact (show ∀ v w b : Bool, v ≠ b → w ≠ b → v = w by decide) _ _ _ (a.resolve_left (by simp)) (b.resolve_left (by simp [eq]))
  · have f := congrArg Prod.fst h
    have g := congrArg Prod.snd h
    change cl.2.2 = x i at g
    rw [show cl.2.1 = i.val from f,g,j] at a b
    exact (show ∀ v w b : Bool, v ≠ b → w ≠ b → v = w by decide) _ _ _ (a.resolve_right (by simp)) (b.resolve_right (by simp [eq]))

theorem byFront {α : Type} [Fintype α] [DecidableEq α] (A : Form α) (U : Finset α)
    (cover : ∀ c ∈ A, c.1.1 ∈ U ∨ c.2.1 ∈ U) (x z : Word α) (hx : sat A x)
    (h : ∀ i ∈ front A U (restrict U x), x i = z i) : sat A z := by
  intro cl hc
  have ok := hx cl hc
  have hu (i) (hi : i ∈ U) := h i (Finset.mem_union_left _ hi)
  have side (i j : α) (b : Bool) (hi : i ∈ U) (hc' : (cl.1 = (i,b) ∧ cl.2.1 = j) ∨
      (cl.2 = (i,b) ∧ cl.1.1 = j)) (active : x i = b) : x j = z j := by
    by_cases hj : j ∈ U
    · exact hu _ hj
    · apply h
      apply Finset.mem_union_right
      apply Finset.mem_biUnion.mpr
      refine ⟨⟨i,hi⟩,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj,cl,hc,?_⟩⟩
      simpa [restrict,active] using hc'
  rcases cover cl hc with h₁|h₂
  · rw [← hu _ h₁]
    by_cases e : x cl.1.1 = cl.1.2
    · rw [← side _ _ _ h₁ (Or.inl ⟨rfl,rfl⟩) e]; exact ok
    · exact Or.inl e
  · rw [← hu _ h₂]
    by_cases e : x cl.2.1 = cl.2.2
    · rw [← side _ _ _ h₂ (Or.inr ⟨rfl,rfl⟩) e]; exact ok
    · exact Or.inr e

theorem sliced {α : Type} [Fintype α] [DecidableEq α] (A : Form α) (U : Finset α)
    (cov : ∀ c ∈ A, c.1.1 ∈ U ∨ c.2.1 ∈ U) (C : Word U → Prop) [DecidablePred C] :
    prob (fun x => sat A x ∧ C (restrict U x)) =
    ∑ y : Word U, (open Classical in if (∃ x, sat A x ∧ restrict U x = y) ∧ C y
      then unit (front A U y).card else 0) := by
  classical
  rw [partitionP U]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : (∃ x, sat A x ∧ restrict U x = y) ∧ C y
  · simp only [h]
    obtain ⟨⟨x,hx,rfl⟩,hy⟩ := h
    rw [← cylinder _ (restrict (front A U (restrict U x)) x)]
    apply prob_congr
    intro z
    constructor
    · rintro ⟨⟨hz,_⟩,he⟩
      exact (forcedBits A U x z hx hz he.symm).symm
    · intro eq
      have same (i) (hi : i ∈ front A U (restrict U x)) : x i = z i := congrFun eq.symm ⟨i,hi⟩
      have hu : restrict U z = restrict U x := by
        funext i
        exact (same _ (Finset.mem_union_left _ i.property)).symm
      exact ⟨⟨byFront A U cov x z hx same,hu ▸ hy⟩,hu⟩
  · simp only [h,ite_false]
    have he := prob_congr (P := fun z => (sat A z ∧ C (restrict U z)) ∧ restrict U z = y)
      (Q := fun _ => False) (by intro z; constructor; rintro ⟨⟨hz,hc⟩,eq⟩; exact h ⟨⟨z,hz,eq⟩,eq ▸ hc⟩; simp)
    simpa [prob] using he

theorem doubled {α : Type} [Fintype α] [DecidableEq α] (P : Word α → Prop) (p2 : Two P)
    (S : Finset α) (ds : Dep S P) (i : α) (b : Bool) (pin : ∀ x, P x → x i = b)
    (K : Nat) (hk : 0 < K) (hs : S.card ≤ K) :
    ∃ A : Form (Fin K), prob (sat A) = 2 * prob P := by
  classical
  let f := fun (x : Word α) => Function.update x i b
  let Q := fun x => P (f x)
  have h0 (x y : Word α) (j : α) (hj : x j = y j) : f x j = f y j := by
    by_cases he : j = i <;> simp [f,he,hj]
  obtain ⟨A,ha⟩ := compress Q (two_precomp p2 f (fun j => ⟨j,fun x y => h0 x y j⟩)) S
    (fun x y eq => ds _ _ (fun j hj => h0 _ _ _ (eq j hj))) K hk hs
  have eq := prob_congr (P := P) (Q := fun x => x i = b ∧ Q x) (by
    intro x
    have hf (h : x i = b) : f x = x := by simp [f,← h]
    exact ⟨fun h => ⟨pin _ h,by simpa [Q,hf (pin _ h)] using h⟩,fun ⟨h,hq⟩ => by simpa [Q,hf h] using hq⟩)
  have inde := indep {i} (fun x => x i = b) Q (by
    intro x y h; dsimp; rw [h i (by simp)]) (by
    intro x y h
    have he : f x = f y := by
      funext j
      by_cases e : j = i
      · simp [f,e]
      · exact h0 _ _ _ (h j (by simpa using e))
    simp [Q,he])
  have one : prob (fun x : Word α => x i = b) = 1/2 := by
    rw [show (1/2:ℚ) = unit ({i} : Finset α).card by simp [unit],← cylinder _ (fun _ => b)]
    apply prob_congr
    intro x
    exact ⟨fun h => funext fun j => by obtain ⟨j,hj⟩ := j; simpa [restrict,Finset.mem_singleton.mp hj] using h,
      fun h => congrFun h ⟨i,by simp⟩⟩
  rw [inde,one] at eq
  exact ⟨A,by linarith⟩

theorem listSum {α : Type} (S : Finset α) (f : α → ℚ) :
    (S.toList.map f).sum = ∑ x ∈ S, f x := by
  change ((S.toList : Multiset α).map f).sum = (S.val.map f).sum
  simp

theorem kernel {α : Type} [Fintype α] [DecidableEq α] (A : Form α) (U : Finset α)
    (cov : ∀ cl ∈ A, cl.1.1 ∈ U ∨ cl.2.1 ∈ U) (c q r D H K : Nat)
    (cu : U.card ≤ c) (qpos : 0 < q) (big : 2*q*2^c ≤ 2^D) (hh : H = 2^c*D)
    (hk : 0 < K) (ks : c+2*c*H ≤ K) (target : (r:ℚ)/q ≤ prob (sat A)) :
    ∃ B : Form (Fin K), (r:ℚ)/q ≤ prob (sat B) ∧ prob (sat B) ≤ prob (sat A) ∧
      (prob (sat B) < prob (sat A) → ∃ B' : Form (Fin K), prob (sat B') = 2*prob (sat B)) := by
  classical
  let good := fun (y : Word U) => ∀ i : U, (nb A U i (y i)).card ≤ H
  let G := fun x => sat A x ∧ good (restrict U x)
  let block := fun t : U × Bool => if (nb A U t.1 t.2).card ≤ H then nb A U t.1 t.2 else ∅
  let S := U ∪ Finset.univ.biUnion block
  have us : U ⊆ S := Finset.subset_union_left
  have sf (y : Word U) (hy : good y) : front A U y ⊆ S := by
    intro t ht
    rcases Finset.mem_union.mp ht with ht|ht
    · exact us ht
    · obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp ht
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(i,y i),Finset.mem_univ _,by simpa [block,hy i] using hi⟩)
  have size : S.card ≤ K := by
    have hb (i : U × Bool) : (block i).card ≤ H := by unfold block; split <;> simp_all
    have hu := Finset.card_biUnion_le (s := Finset.univ) (t := block)
    have he := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_coe,
      nsmul_eq_mul] at he
    have h := Finset.card_union_le U (Finset.univ.biUnion block)
    dsimp only [S]
    nlinarith [Nat.mul_le_mul_right H cu]
  have dep : Dep S G := by
    have imp (x z : Word α) (eq : ∀ i ∈ S, x i = z i) (g : G x) : G z := by
      have h : restrict U x = restrict U z := funext fun i => eq i (us i.property)
      exact ⟨byFront A U cov x z g.1 (fun i hi => eq _ (sf _ g.2 hi)),h ▸ g.2⟩
    exact fun x y h => ⟨imp _ _ h,imp _ _ (fun i hi => (h i hi).symm)⟩
  have two : Two G := by
    intro x hx
    by_cases h : sat A x
    · have hbad : ¬ good (restrict U x) := fun hg => hx ⟨h,hg⟩
      unfold good at hbad
      push Not at hbad
      obtain ⟨i,hi⟩ := hbad
      refine ⟨i,i,fun y eq _ hy => ?_⟩
      have := hy.2 i
      change (nb A U i (y i)).card ≤ H at this
      change H < (nb A U i (x i)).card at hi
      rw [eq] at this
      omega
    · obtain ⟨i,j,hj⟩ := two_sat A x h
      exact ⟨i,j,fun y e f hy => hj y e f hy.1⟩
  obtain ⟨B,eqB⟩ := compress G two S dep K hk size
  have upper : prob G ≤ prob (sat A) := prob_mono (fun x h => h.1)
  refine ⟨B,?_,eqB ▸ upper,?_⟩
  · rw [eqB]
    by_contra! below
    have bad : ∃ y, ¬ good y := by
      by_contra! h
      have e := prob_congr (P := G) (Q := sat A) (fun x => ⟨And.left,fun hx => ⟨hx,h _⟩⟩)
      linarith
    let live := Finset.univ.filter (fun y : Word U => (∃ x, sat A x ∧ restrict U x = y) ∧ good y)
    let l := live.toList.map (fun y => (front A U y).card)
    have mass : prob G = (l.map unit).sum := by
      rw [sliced A U cov good]
      simp only [l,List.map_map,listSum,live,Finset.sum_filter,Function.comp_apply]
    have count : l.length < 2^c := by
      obtain ⟨y,hy⟩ := bad
      have strict : live ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,by
        intro e; have mem : y ∈ live := e ▸ Finset.mem_univ y; exact hy (Finset.mem_filter.mp mem).2.2⟩
      have sc := Finset.card_lt_card strict
      simp [Word,Fintype.card_pi] at sc
      simpa [l] using sc.trans_le (Nat.pow_le_pow_right (by decide) cu)
    have hgap := spacing l D q r qpos (by nlinarith [Nat.mul_le_mul_left (2*q) count.le])
      (by nlinarith [Nat.one_le_pow c 2 (by decide)]) (by rwa [← mass])
    rw [← mass] at hgap
    have gap : unit H ≤ (r:ℚ)/q - prob G :=
      (unit_anti (by rw [hh]; nlinarith [Nat.mul_le_mul_right D count])).trans hgap
    have eA := sliced A U cov (fun _ => True)
    simp only [and_true] at eA
    have eG := sliced A U cov good
    have diff : prob (sat A) - prob G ≤ unit (H+1) := by
      rw [eA,eG,← Finset.sum_sub_distrib]
      calc
        _ ≤ ∑ _ : Word U, unit (U.card+(H+1)) := by
          apply Finset.sum_le_sum
          intro y _
          by_cases ok : good y
          · simp [ok,(unit_pos _).le]
          · by_cases ex : ∃ x, sat A x ∧ restrict U x = y
            · simp only [ex,true_and,ok,ite_true,ite_false,sub_zero]
              apply unit_anti
              obtain ⟨i,hi⟩ : ∃ i : U, H < (nb A U i (y i)).card := by simpa [good,not_forall] using ok
              have dis : Disjoint U (nb A U i (y i)) := Finset.disjoint_left.mpr
                (fun t hu hn => (Finset.mem_filter.mp hn).2.1 hu)
              have sub : U ∪ nb A U i (y i) ⊆ front A U y := Finset.union_subset_union_right
                (Finset.subset_biUnion_of_mem (fun j : U => nb A U j (y j)) (Finset.mem_univ i))
              have h := Finset.card_le_card sub
              rw [Finset.card_union_of_disjoint dis] at h
              omega
            · simp [ex,(unit_pos _).le]
        _ = _ := by simp [unit,Word,Fintype.card_pi]; field_simp; simp only [pow_add]
    have strict : unit (H+1) < unit H := by rw [unit_sum]; have := unit_pos H; norm_num [unit] at *
    linarith
  · intro less
    rw [eqB] at less ⊢
    by_cases all : ∀ y, good y
    · have e := prob_congr (P := G) (Q := sat A) (fun x => ⟨And.left,fun hx => ⟨hx,all _⟩⟩)
      linarith
    · push Not at all
      obtain ⟨y,hy⟩ := all
      change ¬ ∀ i : U, (nb A U i (y i)).card ≤ H at hy
      push Not at hy
      obtain ⟨i,hi⟩ := hy
      apply doubled G two S dep i (!(y i)) _ K hk size
      intro z hz
      have h := hz.2 i
      change (nb A U i (z i)).card ≤ H at h
      have ne : z i ≠ y i := by intro e; rw [e] at h; omega
      exact (show ∀ x y : Bool, x ≠ y → x = !y by decide) _ _ ne


theorem coverBound (p q m : Nat) (hp : 0 < p) (hpq : p ≤ q)
    (h : (p:ℚ)/q ≤ (3/4:ℚ)^m) :
    2*m ≤ 6*(1+Nat.clog 2 ((q+p-1)/p)) := by
  let L := Nat.clog 2 ((q+p-1)/p)
  have ceil : q ≤ ((q+p-1)/p)*p := by
    have := Nat.mod_lt (q+p-1) hp
    have := Nat.div_add_mod (q+p-1) p
    rw [Nat.mul_comm] at this
    omega
  have le : q ≤ 2^L*p := ceil.trans (Nat.mul_le_mul_right p (Nat.le_pow_clog (by decide) _))
  change 2*m ≤ 6*(1+L)
  by_contra! bad
  have hm : 3*(L+1) ≤ m := by omega
  have u := pow_le_pow_of_le_one (by norm_num : (0:ℚ) ≤ 3/4) (by norm_num : (3/4:ℚ) ≤ 1) hm
  rw [pow_mul] at u
  have v := pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ (3/4)^3)
    (by norm_num : (3/4:ℚ)^3 ≤ 1/2) (L+1)
  have lt := h.trans (u.trans v)
  rw [one_div_pow, pow_succ] at lt
  have hq : (0:ℚ)<q := by exact_mod_cast (show 0<q by omega)
  have e := (div_le_div_iff₀ hq (by positivity)).mp lt
  have e' : (q:ℚ) ≤ (2:ℚ)^L*p := by exact_mod_cast le
  have pos : (0:ℚ)<p := by exact_mod_cast hp
  nlinarith [mul_pos (show (0:ℚ)<2^L by positivity) pos]

theorem reduceForm (p q : Nat) (hp : 0 < p) (hpq : p ≤ q)
    (c D H K : Nat) (ec : c = 6*(1+Nat.clog 2 ((q+p-1)/p)))
    (ed : D = Nat.clog 2 q + c + 1) (eh : H = 2^c*D) (ek : K = c+2*c*H)
    {n} (A : Form (Fin n)) (r : Nat) (hpr : p ≤ r) (hr : (r:ℚ)/q ≤ prob (sat A)) :
    ∃ B : Form (Fin K), (r:ℚ)/q ≤ prob (sat B) ∧ prob (sat B) ≤ prob (sat A) ∧
      (prob (sat B) < prob (sat A) → ∃ B' : Form (Fin K), prob (sat B') = 2*prob (sat B)) := by
  classical
  let A' := A.filter (fun cl => ∃ x, ¬ accept cl x)
  have same : prob (sat A') = prob (sat A) := by
    apply prob_congr
    intro x
    constructor
    · intro hx cl hcl
      by_contra hn
      exact hn (hx cl (Finset.mem_filter.mpr ⟨hcl,x,hn⟩))
    · exact fun hx c hc => hx c (Finset.mem_filter.mp hc).1
  obtain ⟨U,m,sz,cov,hm⟩ := coverLemma A' (fun cl h => (Finset.mem_filter.mp h).2)
  rw [same] at hm
  have hq : 0 < q := by omega
  have pr : (p:ℚ)/q ≤ (r:ℚ)/q := by gcongr
  have cu := sz.trans (coverBound p q m hp hpq (pr.trans (hr.trans hm)))
  rw [← same] at hr ⊢
  apply kernel A' U cov c q r D H K (ec ▸ cu) hq _ eh _ ek.ge hr
  · rw [ed,pow_succ,pow_add]
    have := Nat.mul_le_mul_right (2^c) (Nat.le_pow_clog (b := 2) (by decide) q)
    nlinarith
  · omega

end PEqualNP.Outside.L_lib_670_aux

theorem PEqualNP.Outside.L_lib_670 :
let W := fun width : ℕ => Fin width → Bool
let F := fun arity : ℕ => Finset ((Fin arity × Bool) × (Fin arity × Bool))
let mass := fun (len : ℕ) (A : F len) =>
  (Finset.univ.filter (fun x : W len => ∀ cl ∈ A,
    x cl.1.1 ≠ cl.1.2 ∨ x cl.2.1 ≠ cl.2.2)).card
∀ p q : ℕ, 0 < p → p ≤ q →
  let c := 6 * (1 + Nat.clog 2 ((q + p - 1) / p))
  let H := 2 ^ c * (Nat.clog 2 q + c + 1)
  let K := c + 2 * c * H
  let found := fun num : ℕ => decide (((Finset.univ : Finset (F K)).filter
    (fun candidate => q * mass K candidate = num * 2 ^ K)).Nonempty)
  (∀ r : ℕ, p ≤ r → (found r = true ↔
    ∃ (d : ℕ) (B : F d), q * mass d B = r * 2 ^ d)) ∧
  (found (2 * p) = false → ∀ (n : ℕ) (A : F n),
    p * 2 ^ n < q * mass n A →
      (p * 2 ^ K + 1) * 2 ^ n ≤ q * mass n A * 2 ^ K) := by
  intro W F mass p q hp hpq c H K found
  classical
  have qp : 0 < (q:ℚ) := by exact_mod_cast (show 0<q by omega)
  have val (n : Nat) (A : F n) : PEqualNP.Outside.L_lib_670_aux.prob (PEqualNP.Outside.L_lib_670_aux.sat A) =
      (mass n A : ℚ)/2^n := by
    rw [PEqualNP.Outside.L_lib_670_aux.prob_card]
    simp only [PEqualNP.Outside.L_lib_670_aux.unit,Fintype.card_fin,mul_one_div]
    congr 2
    apply congrArg Finset.card
    ext x
    simp [PEqualNP.Outside.L_lib_670_aux.sat]
  have criterion (n) (A : F n) (r) : q*mass n A = r*2^n ↔
      PEqualNP.Outside.L_lib_670_aux.prob (PEqualNP.Outside.L_lib_670_aux.sat A) = (r:ℚ)/q := by
    rw [val,div_eq_div_iff (by positivity) qp.ne']
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm (mass n A : ℚ)] using
      (Nat.cast_inj (R := ℚ) (m := q*mass n A) (n := r*2^n)).symm
  have search (r) : found r = true ↔ ∃ A : F K,
      PEqualNP.Outside.L_lib_670_aux.prob (PEqualNP.Outside.L_lib_670_aux.sat A) = (r:ℚ)/q := by
    simp [found,Finset.filter_nonempty_iff,criterion]
  have red (n : Nat) := PEqualNP.Outside.L_lib_670_aux.reduceForm p q hp hpq c (Nat.clog 2 q+c+1) H K
    rfl rfl rfl rfl (n := n)
  constructor
  · intro r pr
    rw [search]
    constructor
    · rintro ⟨A,ha⟩
      exact ⟨K,A,(criterion _ _ _).mpr ha⟩
    · rintro ⟨n,A,e⟩
      have eq := (criterion n A r).mp e
      obtain ⟨B,lo,hi,_⟩ := red n A r pr eq.ge
      exact ⟨B,le_antisymm (hi.trans eq.le) lo⟩
  · intro no n A gt
    have ab : (p:ℚ)/q < PEqualNP.Outside.L_lib_670_aux.prob (PEqualNP.Outside.L_lib_670_aux.sat A) := by
      rw [val,div_lt_div_iff₀ qp (by positivity)]
      rw [mul_comm (mass n A : ℚ)]
      exact_mod_cast gt
    obtain ⟨B,lo,hi,double⟩ := red n A p le_rfl ab.le
    have lt : (p:ℚ)/q < PEqualNP.Outside.L_lib_670_aux.prob (PEqualNP.Outside.L_lib_670_aux.sat B) := by
      apply lt_of_le_of_ne lo
      intro eq
      obtain ⟨B',hB'⟩ := double (eq ▸ ab)
      have h := (search (2*p)).mpr ⟨B',by rw [hB',← eq]; push_cast; ring⟩
      simp [no] at h
    rw [val,div_lt_div_iff₀ qp (by positivity)] at lt
    rw [val,val,div_le_div_iff₀ (by positivity) (by positivity)] at hi
    have h₁ : p*2^K+1 ≤ q*mass K B := by
      apply Nat.succ_le_of_lt
      rw [mul_comm (mass K B : ℚ)] at lt
      exact_mod_cast lt
    have h₂ : mass K B*2^n ≤ mass n A*2^K := by exact_mod_cast hi
    calc
      _ ≤ (q*mass K B)*2^n := Nat.mul_le_mul_right _ h₁
      _ = q*(mass K B*2^n) := Nat.mul_assoc .. 
      _ ≤ q*(mass n A*2^K) := Nat.mul_le_mul_left _ h₂
      _ = _ := (Nat.mul_assoc ..).symm
