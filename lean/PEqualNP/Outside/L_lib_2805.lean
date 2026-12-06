import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2805_aux

variable {E V : Type}

def path (s t : E → V) (x : V) : List E → V → Prop
  | [], y => x = y
  | e :: l, y => x = s e ∧ path s t (t e) l y

theorem path_app (s t : E → V) (a b : List E) (x y : V) :
    path s t x (a ++ b) y ↔ ∃ z, path s t x a z ∧ path s t z b y := by
  induction a generalizing x with
  | nil => simp [path]
  | cons e a ih =>
    simp only [List.cons_append, path, ih]
    aesop

def mass {G : Type} [AddCommMonoid G] (f : E → G) (l : List E) := (l.map f).sum

theorem mass_app {G : Type} [AddCommMonoid G] (f : E → G) (a b : List E) :
    mass f (a ++ b) = mass f a + mass f b := by simp [mass]

theorem split_dup (s t : E → V) (l : List E) (x y : V)
    (p : path s t x l y) (h : ¬ l.Nodup) :
    ∃ a b c, l = a ++ b ++ c ∧ path s t x (a ++ c) y ∧
      (∃ z, path s t z b z) ∧ b ≠ [] ∧ a ++ c ≠ [] := by
  induction l generalizing x with
  | nil => simp at h
  | cons e l ih =>
    obtain ⟨rfl, hp⟩ := p
    by_cases he : e ∈ l
    · obtain ⟨b, c, rfl⟩ := List.append_of_mem he
      obtain ⟨z, hb, hz, hc⟩ := (path_app _ _ _ _ _ _).mp hp
      subst z
      exact ⟨[], e :: b, e :: c, rfl, ⟨rfl, hc⟩, ⟨_, rfl, hb⟩, by simp, by simp⟩
    · obtain ⟨a,b,c,hh,hp,hz,hb,hac⟩ := ih _ hp (by simpa [List.nodup_cons, he] using h)
      exact ⟨e :: a,b,c, by simp [hh], ⟨rfl,hp⟩,hz,hb,by simp⟩

def tick [DecidableEq V] (u j : V) : Int := if u = j then 1 else 0

def bal [DecidableEq V] (s t : E → V) (B : Finset E) := ∀ j,
  ∑ e ∈ B, tick (s e) j = ∑ e ∈ B, tick (t e) j

theorem path_net [DecidableEq V] (s t : E → V) (l : List E) (x y : V) (p : path s t x l y) (j : V) :
    mass (fun e => tick (s e) j) l - mass (fun e => tick (t e) j) l = tick x j - tick y j := by
  induction l generalizing x with
  | nil => obtain rfl := p; simp [mass]
  | cons e l ih =>
    obtain ⟨rfl,h⟩ := p
    specialize ih _ h
    simp [mass] at ih ⊢
    omega

theorem mass_nodup [DecidableEq E] {G : Type} [AddCommMonoid G] (f : E → G) (l : List E) (h : l.Nodup) :
    mass f l = ∑ e ∈ l.toFinset, f e := by
  induction l with
  | nil => simp [mass]
  | cons e l ih =>
    obtain ⟨he,hl⟩ := List.nodup_cons.mp h
    simpa [mass, he] using congrArg (f e + ·) (ih hl)

theorem path_bal [DecidableEq E] [DecidableEq V] (s t : E → V) (l : List E) (z : V) (p : path s t z l z) (h : l.Nodup) :
    bal s t l.toFinset := by
  intro j
  have h' := path_net _ _ _ _ _ p j
  rw [mass_nodup _ _ h, mass_nodup _ _ h] at h'
  omega


theorem closed_prop {G : Type} [AddCommMonoid G] (s t : E → V) (f : E → G)
    (ok : E → Prop) (P : G → Prop) (add : ∀ a b, P a → P b → P (a+b))
    (base : ∀ l z, path s t z l z → l.Nodup → (∀ e ∈ l, ok e) → P (mass f l))
    (l : List E) (z : V) (p : path s t z l z) (hl : ∀ e ∈ l, ok e) : P (mass f l) := by
  by_cases hn : l.Nodup
  · exact base l z p hn hl
  obtain ⟨a,b,c,rfl,pp,⟨u,pu⟩,hb,hac⟩ := split_dup _ _ _ _ _ p hn
  have lb : b.length < ((a ++ b) ++ c).length := by
    have := List.length_pos_iff.mpr hac
    simp only [List.length_append] at *
    omega
  have lac : (a ++ c).length < ((a ++ b) ++ c).length := by
    have := List.length_pos_iff.mpr hb
    simp only [List.length_append] at *
    omega
  have h1 := closed_prop s t f ok P add base (a ++ c) z pp (by
    intro e he; apply hl; simpa only [List.mem_append] using (by
      simp only [List.mem_append] at he ⊢; tauto : e ∈ (a ++ b) ++ c))
  have h2 := closed_prop s t f ok P add base b u pu (by
    intro e he; apply hl; simp [he])
  convert add _ _ h1 h2 using 1
  simp only [mass_app]
  abel
termination_by l.length
decreasing_by all_goals simp_wf; subst_vars; simp only [List.length_append] at *; omega

theorem path_shorten (s t : E → V) (ok : E → Prop) (l : List E) (x y : V)
    (p : path s t x l y) (h : ∀ e ∈ l, ok e) :
    ∃ k, path s t x k y ∧ k.Nodup ∧ ∀ e ∈ k, ok e := by
  by_cases hn : l.Nodup
  · exact ⟨l,p,hn,h⟩
  obtain ⟨a,b,c,rfl,pp,_,hb,_⟩ := split_dup _ _ _ _ _ p hn
  have : (a ++ c).length < ((a ++ b) ++ c).length := by
    have := List.length_pos_iff.mpr hb
    simp only [List.length_append] at *
    omega
  apply path_shorten s t ok (a ++ c) x y pp
  intro e he
  apply h
  simp only [List.mem_append] at he ⊢
  tauto
termination_by l.length
decreasing_by simp_wf; subst_vars; simp only [List.length_append] at *; omega

theorem sum_fib [Fintype V] [DecidableEq V] {G : Type} [AddCommMonoid G]
    (B : Finset E) (s : E → V) (f : V → G) :
    ∑ e ∈ B, f (s e) = ∑ j, (B.filter (fun e => s e = j)).card • f j := by
  classical
  symm
  calc
    _ = ∑ j : V, ∑ e ∈ B, if s e = j then f j else 0 := by
      congr 1; ext j; rw [← Finset.sum_filter]; simp
    _ = _ := by rw [Finset.sum_comm]; simp

theorem bal_sum [Fintype V] [DecidableEq V] {G : Type} [AddCommMonoid G]
    (s t : E → V) (B : Finset E) (h : bal s t B) (f : V → G) :
    ∑ e ∈ B, f (s e) = ∑ e ∈ B, f (t e) := by
  rw [sum_fib, sum_fib]
  congr 1; ext j
  have hh := h j
  have eq : (B.filter (fun e => s e = j)).card = (B.filter (fun e => t e = j)).card := by
    exact_mod_cast (show ((B.filter (fun e => s e = j)).card : Int) = ((B.filter (fun e => t e = j)).card : Int) by
      simpa only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, tick] using hh)
  rw [eq]

theorem cycle_at [Fintype V] [DecidableEq E] [DecidableEq V]
    (s t : E → V) (B : Finset E) (h : bal s t B) (e : E) (he : e ∈ B) :
    ∃ l, path s t (t e) l (s e) ∧ (e :: l).Nodup ∧ ∀ d ∈ l, d ∈ B := by
  classical
  let reach := fun z => ∃ l : List E, path s t (t e) l z ∧ ∀ d ∈ l, d ∈ B ∧ d ≠ e
  have ht : reach (t e) := ⟨[],rfl,by simp⟩
  have step (d) (hd : d ∈ B) (hr : reach (s d)) : reach (t d) := by
    by_cases eq : d = e
    · simpa [eq] using ht
    obtain ⟨l,p,hl⟩ := hr
    refine ⟨l ++ [d], (path_app _ _ _ _ _ _).mpr ⟨_,p,rfl,rfl⟩,?_⟩
    intro k hk
    rcases List.mem_append.mp hk with hk | hk
    · exact hl k hk
    · obtain rfl : k = d := by simpa using hk
      exact ⟨hd,eq⟩
  have hs : reach (s e) := by
    by_contra hn
    let f := fun z => if reach z then (1 : Nat) else 0
    have hh := bal_sum _ _ _ h f
    have lt : ∑ d ∈ B, f (s d) < ∑ d ∈ B, f (t d) := by
      apply Finset.sum_lt_sum
      · intro d hd
        by_cases q : reach (s d)
        · simp [f,q,step d hd q]
        · simp [f,q]
      · exact ⟨e,he,by simp [f,hn,ht]⟩
    omega
  obtain ⟨l,p,hl⟩ := hs
  obtain ⟨k,pk,hk,hm⟩ := path_shorten _ _ _ _ _ _ p hl
  exact ⟨k,pk,List.nodup_cons.mpr ⟨fun he => (hm _ he).2 rfl,hk⟩,fun d hd => (hm d hd).1⟩

def travel {G : Type} [AddCommGroup G] (s t : E → V) (f : E → G) (ok : E → Prop)
    (x y : V) (a : G) := ∃ l, path s t x l y ∧ (∀ e ∈ l, ok e) ∧ mass f l = a

theorem travel_add {G : Type} [AddCommGroup G] {s t : E → V} {f : E → G} {ok : E → Prop}
    {x y z : V} {a b : G} (h : travel s t f ok x y a) (k : travel s t f ok y z b) :
    travel s t f ok x z (a+b) := by
  obtain ⟨l,pl,hl,rfl⟩ := h
  obtain ⟨m,pm,hm,rfl⟩ := k
  exact ⟨l ++ m,(path_app _ _ _ _ _ _).mpr ⟨_,pl,pm⟩,
    fun e he => (List.mem_append.mp he).elim (hl e) (hm e),mass_app _ _ _⟩

theorem integrates {G : Type} [AddCommGroup G] (T : V → V → G → Prop)
    (refl : ∀ x, T x x 0)
    (add : ∀ {x y z a b}, T x y a → T y z b → T x z (a+b))
    (opp : ∀ {x y a}, T x y a → T y x (-a))
    (zero : ∀ {x a}, T x x a → a = 0) :
    ∃ g : V → G, ∀ x y a, T x y a → g y = g x + a := by
  classical
  let S : Setoid V := ⟨fun x y => ∃ a, T x y a,
    ⟨fun x => ⟨_,refl x⟩,fun ⟨a,h⟩ => ⟨_,opp h⟩,fun ⟨a,h⟩ ⟨b,k⟩ => ⟨_,add h k⟩⟩⟩
  let q := Quotient.mk S
  have pick (x : V) : ∃ a, T (q x).out x a := Quotient.exact (Quotient.out_eq (q x))
  refine ⟨fun x => (pick x).choose,?_⟩
  intro x y a h
  have eq : q x = q y := Quotient.sound (show S.r x y from ⟨a,h⟩)
  have k := add (pick x).choose_spec h
  rw (occs := .pos [1]) [eq] at k
  have z := zero (add k (opp (pick y).choose_spec))
  exact (sub_eq_zero.mp (by simpa [sub_eq_add_neg] using z : (pick x).choose + a - (pick y).choose = 0)).symm

theorem potentials [Fintype V] [DecidableEq V] [DecidableEq E] {G : Type} [AddCommGroup G]
    (s t : E → V) (f : E → G) (ok : E → Prop) (P : G → Prop)
    (add : ∀ a b, P a → P b → P (a+b)) (point : ∀ a, P a → P (-a) → a = 0)
    (pos : ∀ B : Finset E, bal s t B → (∀ e ∈ B, ok e) → P (∑ e ∈ B, f e)) :
    ∃ g : V → G, ∀ B : Finset E, bal s t B → (∀ e ∈ B, ok e) →
      ∑ e ∈ B, f e = 0 → ∀ e ∈ B, g (t e) = g (s e) + f e := by
  classical
  let U := travel s t f ok
  let T := fun x y a => U x y a ∧ U y x (-a)
  have closed (x a) (ha : U x x a) : P a := by
    obtain ⟨l,p,hl,rfl⟩ := ha
    apply closed_prop s t f ok P add _ l x p hl
    intro k z pk hk hm
    rw [mass_nodup _ _ hk]
    exact pos _ (path_bal _ _ _ _ pk hk) (fun d hd => hm d (List.mem_toFinset.mp hd))
  obtain ⟨g,hg⟩ := integrates T (fun x => by
    have hh : U x x 0 := ⟨[],rfl,by simp,by simp [mass]⟩
    exact ⟨hh,by simpa using hh⟩)
    (fun ⟨h,h'⟩ ⟨k,k'⟩ => ⟨travel_add h k,by simpa [add_comm] using travel_add k' h'⟩)
    (fun ⟨h,h'⟩ => ⟨h',by simpa using h⟩)
    (fun ⟨h,h'⟩ => point _ (closed _ _ h) (closed _ _ h'))
  refine ⟨g,?_⟩
  intro B h hb hz e he
  obtain ⟨l,pl,hl,hm⟩ := cycle_at _ _ _ h e he
  let C := (e :: l).toFinset
  have sub : C ⊆ B := by simpa [C, Finset.insert_subset_iff] using And.intro he (show l.toFinset ⊆ B from fun d hd => hm d (List.mem_toFinset.mp hd))
  have bc : bal s t C := path_bal _ _ _ _ (show path s t (s e) (e :: l) (s e) from ⟨rfl,pl⟩) hl
  have br : bal s t (B \ C) := by
    intro j
    have k := bc j
    have m := h j
    have a := Finset.sum_sdiff sub (f := fun e => tick (s e) j)
    have b := Finset.sum_sdiff sub (f := fun e => tick (t e) j)
    omega
  have hc := pos C bc (fun d hd => hb _ (sub hd))
  have hr := pos _ br (fun d hd => hb _ (Finset.mem_sdiff.mp hd).1)
  have sm := Finset.sum_sdiff sub (f := f)
  rw [hz] at sm
  have neg := eq_neg_of_add_eq_zero_left sm
  rw [neg] at hr
  have z := point _ hc hr
  have mz := mass_nodup f _ hl
  change mass f (e :: l) = ∑ e ∈ C, f e at mz
  rw [z] at mz
  change f e + mass f l = 0 at mz
  apply hg
  exact ⟨⟨[e],⟨rfl,rfl⟩,by simpa using hb e he,by simp [mass]⟩,
    ⟨l,pl,fun d hd => hb d (hm _ hd),eq_neg_of_add_eq_zero_right mz⟩⟩

def flip [Fintype E] [DecidableEq E] (F D : Finset E) :=
  Finset.univ.filter (fun e => if e ∈ D then e ∉ F else e ∈ F)

def sign [DecidableEq E] {G : Type} [AddCommGroup G] (F : Finset E) (f : E → G) (e : E) :=
  if e ∈ F then -f e else f e

theorem sum_flip [Fintype E] [DecidableEq E] {G : Type} [AddCommGroup G]
    (F D : Finset E) (f : E → G) :
    ∑ e ∈ flip F D, f e = ∑ e ∈ F, f e + ∑ e ∈ D, sign F f e := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not F (fun e => e ∈ D) f]
  rw [← Finset.sum_filter_add_sum_filter_not D (fun e => e ∈ F) (sign F f)]
  have a : (D.filter fun e => e ∈ F) = (F.filter fun e => e ∈ D) := by ext; simp [and_comm]
  have neg : ∑ e ∈ D.filter (fun e => e ∈ F), sign F f e = -(∑ e ∈ F.filter (fun e => e ∈ D), f e) := by
    rw [← Finset.sum_neg_distrib, ← a]
    exact Finset.sum_congr rfl fun e he => ite_eq_left (Finset.mem_filter.mp he).2
  have yes : ∑ e ∈ D.filter (fun e => e ∉ F), sign F f e = ∑ e ∈ D.filter (fun e => e ∉ F), f e :=
    Finset.sum_congr rfl fun e he => ite_eq_right (Finset.mem_filter.mp he).2
  rw [neg,yes]
  have u : flip F D = (F.filter fun e => e ∉ D) ∪ (D.filter fun e => e ∉ F) := by
    ext e; by_cases h : e ∈ D <;> simp [flip,h]
  rw [u,Finset.sum_union (by
    rw [Finset.disjoint_left]; intro e he he'; exact (Finset.mem_filter.mp he).2 (Finset.mem_filter.mp he').1)]
  abel

theorem flip_back [Fintype E] [DecidableEq E] (F X : Finset E) : flip F (flip F X) = X := by
  ext e
  by_cases h : e ∈ F <;> by_cases k : e ∈ X <;> simp [h,k,flip]

def arc [DecidableEq V] (s t : E → V) (e : E) (j : V) := tick (s e) j - tick (t e) j

def net [DecidableEq V] (s t : E → V) (F : Finset E) (j : V) := ∑ e ∈ F, arc s t e j

theorem net_val [DecidableEq V] (s t : E → V) (F : Finset E) (j : V) :
    net s t F j = ((F.filter (fun e => s e = j)).card : Int) - ((F.filter (fun e => t e = j)).card : Int) := by
  simp only [net,arc,Finset.sum_sub_distrib,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,tick]

def rev [DecidableEq E] (F : Finset E) (s t : E → V) (e : E) := if e ∈ F then t e else s e

theorem bal_flip [Fintype E] [DecidableEq E] [DecidableEq V]
    (F D : Finset E) (s t : E → V) :
    bal (rev F s t) (rev F t s) D ↔ net s t (flip F D) = net s t F := by
  have hh j : ∑ e ∈ D, sign F (fun e => arc s t e j) e =
      ∑ e ∈ D, tick (rev F s t e) j - ∑ e ∈ D, tick (rev F t s e) j := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro e he
    by_cases h : e ∈ F <;> simp [rev,sign,arc,h]
  simp only [bal,funext_iff,net,sum_flip,hh]
  exact forall_congr' fun j => by omega

def best [DecidableEq V] (s t : E → V) (u : V → Int) (w : E → Int) (F : Finset E) :=
  net s t F = u ∧ ∀ D, net s t D = u → ∑ e ∈ F, w e ≤ ∑ e ∈ D, w e

theorem opt_potential [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]
    {G : Type} [AddCommGroup G] (s t : E → V) (u : V → Int) (w : E → Int)
    (H : E → G) (F : Finset E) (hf : best s t u w F)
    (same : ∀ D, best s t u w D → ∑ e ∈ D, H e = ∑ e ∈ F, H e) :
    ∃ g : V → G, ∀ D, best s t u w D → ∀ e ∈ flip F D, g (t e) = g (s e) + H e := by
  classical
  let f := fun e => (sign F w e, sign F H e)
  let P := fun a : Int × G => 0 ≤ a.1 ∧ (a.1 = 0 → a.2 = 0)
  have add (a b : Int × G) (ha : P a) (hb : P b) : P (a+b) := by
    obtain ⟨ha,ka⟩ := ha
    obtain ⟨hb,kb⟩ := hb
    exact ⟨add_nonneg ha hb,fun h => by
      change a.1 + b.1 = 0 at h
      change a.2 + b.2 = 0
      rw [ka (by omega),kb (by omega),add_zero]⟩
  have point (a : Int × G) (ha : P a) (hb : P (-a)) : a = 0 := by
    obtain ⟨ha,ka⟩ := ha
    have hb' : 0 ≤ -a.1 := hb.1
    exact Prod.ext (by change a.1 = 0; omega) (ka (by omega))
  have cost (D : Finset E) (h : bal (rev F s t) (rev F t s) D) :
      net s t (flip F D) = u := ((bal_flip _ _ _ _).mp h).trans hf.1
  have val (D : Finset E) : ∑ e ∈ D, f e = (∑ e ∈ D, sign F w e, ∑ e ∈ D, sign F H e) := by
    induction D using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; rfl
    | insert a D ha ih => simp [ha,ih,f, Prod.mk_add_mk] at *
  obtain ⟨g,hg⟩ := potentials (rev F s t) (rev F t s) f (fun _ => True) P add point (by
    intro D h _
    rw [val]
    have k := hf.2 _ (cost D h)
    rw [sum_flip] at k
    refine ⟨by dsimp; omega,?_⟩
    intro hz
    change ∑ e ∈ D, sign F w e = 0 at hz
    have hb : best s t u w (flip F D) := ⟨cost D h,fun X hx => by
      rw [sum_flip,hz,add_zero]; exact hf.2 _ hx⟩
    have eq := same _ hb
    rw [sum_flip] at eq
    exact add_left_cancel (eq.trans (add_zero _).symm))
  refine ⟨fun j => (g j).2,?_⟩
  intro D hd e he
  have eq := flip_back F D
  have hz := hd.2 F hf.1
  have le := hf.2 D hd.1
  have k := sum_flip F (flip F D) w
  have m := sum_flip F (flip F D) H
  rw [eq] at k m
  rw [same _ hd] at m
  have z : ∑ i ∈ flip F D, f i = 0 := by
    rw [val]
    exact Prod.ext (by dsimp; omega) (add_left_cancel (m.symm.trans (add_zero _).symm))
  have hh := congrArg Prod.snd (hg _ ((bal_flip _ _ _ _).mpr (by rw [eq,hd.1,hf.1]))
    (by simp) z e he)
  by_cases h : e ∈ F
  · have h' : (g (s e)).2 = (g (t e)).2 - H e := by simpa [rev,f,sign,h,sub_eq_add_neg] using hh
    exact (eq_sub_iff_add_eq.mp h').symm
  · simpa [rev,f,sign,h] using hh

theorem conserve [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]
    {G : Type} [AddCommGroup G] (s t : E → V) (F D : Finset E) (hn : net s t D = net s t F)
    (v : V → G) (f : E → G) (h : ∀ e ∈ flip F D, f e = v (t e) - v (s e)) :
    ∑ e ∈ D, f e = ∑ e ∈ F, f e := by
  let C := flip F D
  have eq : flip F C = D := flip_back _ _
  have hb := (bal_flip F C s t).mpr (eq ▸ hn)
  have hh := bal_sum _ _ _ hb v
  have val : ∑ e ∈ C, sign F f e = ∑ e ∈ C, (v (rev F t s e) - v (rev F s t e)) := by
    apply Finset.sum_congr rfl
    intro e he
    by_cases k : e ∈ F <;> simp [sign,h e he,rev,k]
  rw [← eq,sum_flip,val,Finset.sum_sub_distrib,hh,sub_self,add_zero]

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def obs (F : Finset (Sum I J)) := Finset.univ.filter (fun i => Sum.inl i ∈ F)

theorem expanded {A G : Type} [Fintype A] [DecidableEq A] [AddCommMonoid G]
    (F : Finset A) (f : A → G) : ∑ e ∈ F, f e = ∑ e : A, if e ∈ F then f e else 0 := by
  rw [← Finset.sum_filter]
  simp

theorem obs_sum {G : Type} [AddCommMonoid G] (F : Finset (Sum I J)) (H : I → G) :
    ∑ e ∈ F, Sum.elim H (fun _ => 0) e = ∑ i ∈ obs F, H i := by
  rw [expanded, Fintype.sum_sum_type,obs,Finset.sum_filter]
  simp

omit [Fintype J] [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem model_best [DecidableEq V] (s t : Sum I J → V) (u : V → Int) (w : Sum I J → Int)
    (F : Finset (Sum I J)) :
    best s t u w F ↔
      (∀ j, ((F.filter (fun e => s e = j)).card : Int) = ((F.filter (fun e => t e = j)).card : Int) + u j) ∧
      (∀ D : Finset (Sum I J), (∀ j, ((D.filter (fun e => s e = j)).card : Int) = ((D.filter (fun e => t e = j)).card : Int) + u j) → ∑ e ∈ F, w e ≤ ∑ e ∈ D, w e) := by
  simp only [best,funext_iff,net_val]
  simp only [sub_eq_iff_eq_add', add_comm]

def coeff (M K : Finset I) (i : I) : Int := if i ∈ M then (if i ∈ K then -1 else 1) else 0

theorem dist_formula (M K X : Finset I) (sub : K ⊆ M) :
    ((((X ∩ M) \ K) ∪ (K \ X)).card : Int) = (K.card : Int) + ∑ i ∈ X, coeff M K i := by
  have un (A : Finset I) : (A.card : Int) = ∑ i : I, if i ∈ A then (1 : Int) else 0 := by
    simp
  rw [un, un, expanded X, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases a : i ∈ X <;> by_cases b : i ∈ M <;> by_cases c : i ∈ K <;>
    simp_all [coeff]; exact b (sub c)

theorem parity_formula (M K X : Finset I) (sub : K ⊆ M) :
    ((((X ∩ M) \ K) ∪ (K \ X)).card + 2 * (X ∩ K).card) = (X ∩ M).card + K.card := by
  have un (A : Finset I) : A.card = ∑ i : I, if i ∈ A then 1 else 0 := by
    simp
  simp only [un, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases a : i ∈ X <;> by_cases b : i ∈ M <;> by_cases c : i ∈ K <;> simp_all; exact b (sub c)

theorem layer [Fintype V] [DecidableEq V]
    (s t : Sum I J → V) (u : V → Int) (w : Sum I J → Int) (M : Finset I)
    (F : Finset (Sum I J)) (hf : best s t u w F)
    (par : ∀ D, best s t u w D → ((obs D ∩ M).card % 2) = ((obs F ∩ M).card % 2)) :
    ∃ K ⊆ M, ∃ r ≤ M.card, ∀ D, best s t u w D → (((obs D ∩ M) \ K) ∪ (K \ obs D)).card = r := by
  classical
  let H := fun i : I => if i ∈ M then (1 : ZMod 2) else 0
  have val (D : Finset (Sum I J)) : ∑ i ∈ obs D, H i = ((obs D ∩ M).card : ZMod 2) := by
    rw [show obs D ∩ M = (obs D).filter (fun i => i ∈ M) by ext; simp]
    simp [H,Finset.card_filter]
  obtain ⟨g,hg⟩ := opt_potential s t u w (Sum.elim H (fun _ => 0)) F hf (by
    intro D hd
    rw [obs_sum,obs_sum,val,val,ZMod.natCast_eq_natCast_iff]
    exact par D hd)
  let K := M.filter (fun i => g (s (.inl i)) ≠ 0)
  have sub : K ⊆ M := Finset.filter_subset _ _
  refine ⟨K,sub,_,Finset.card_le_card (show ((obs F ∩ M) \ K) ∪ (K \ obs F) ⊆ M by
    intro i hi
    rcases Finset.mem_union.mp hi with h | h
    · exact (Finset.mem_inter.mp (Finset.mem_sdiff.mp h).1).2
    · exact sub (Finset.mem_sdiff.mp h).1),?_⟩
  intro D hd
  have hh := conserve s t F D (hd.1.trans hf.1.symm) (fun j => ((g j).val : Int))
    (Sum.elim (coeff M K) (fun _ => 0)) (by
      intro e he
      rw [hg D hd e he]
      cases e with
      | inr j => simp
      | inl i =>
        simp only [Sum.elim_inl,coeff,K,Finset.mem_filter,H]
        by_cases h : i ∈ M
        · simp only [h,true_and,ite_true]
          generalize g (s (Sum.inl i)) = z
          fin_cases z <;> decide
        · simp [h])
  rw [obs_sum,obs_sum] at hh
  exact_mod_cast (show ((((obs D ∩ M) \ K) ∪ (K \ obs D)).card : Int) = ((((obs F ∩ M) \ K) ∪ (K \ obs F)).card : Int) by
    rw [dist_formula _ _ _ sub, hh, ← dist_formula _ _ _ sub])

def presentation (I : Type) [Fintype I] [DecidableEq I] (R : Finset I → Prop) :=
  ∃ v h : Nat, ∃ (s t : Sum I (Fin h) → Fin v) (u : Fin v → Int) (w : Sum I (Fin h) → Int),
    ∀ X, R X ↔ ∃ F, best s t u w F ∧ X = obs F

theorem get_layer (R : Finset I → Prop) (hr : presentation I R) (M : Finset I)
    (par : ∀ X Y, R X → R Y → (X ∩ M).card % 2 = (Y ∩ M).card % 2) :
    ∃ K ⊆ M, ∃ r ≤ M.card, ∀ X, R X → (((X ∩ M) \ K) ∪ (K \ X)).card = r := by
  classical
  obtain ⟨v,h,s,t,u,w,rep⟩ := hr
  by_cases hex : ∃ X, R X
  · obtain ⟨X,hx⟩ := hex
    obtain ⟨F,hf,rfl⟩ := (rep X).mp hx
    obtain ⟨K,sub,r,le,eq⟩ := layer s t u w M F hf (fun D hd => par _ _ ((rep _).mpr ⟨D,hd,rfl⟩) hx)
    refine ⟨K,sub,r,le,?_⟩
    intro X hx
    obtain ⟨D,hd,rfl⟩ := (rep X).mp hx
    exact eq D hd
  · exact ⟨∅,Finset.empty_subset _,0,Nat.zero_le _,fun X hx => (hex ⟨X,hx⟩).elim⟩

theorem flat_net (v : Nat) (s t : I → Fin v) (u : Fin v → Int) :
    ∃ (s' t' : Sum I (Fin 0) → Fin v), ∀ X : Finset I, net s t X = u ↔
      ∃ F, best s' t' u (fun _ => 0) F ∧ X = obs F := by
  classical
  let lift := fun f : I → Fin v => Sum.elim f Fin.elim0
  have eq (F : Finset (Sum I (Fin 0))) : net (lift s) (lift t) F = net s t (obs F) := by
    ext j
    unfold net
    rw [← obs_sum F (fun e => arc s t e j)]
    apply Finset.sum_congr rfl
    rintro (i|i) _
    · rfl
    · exact i.elim0
  refine ⟨lift s,lift t,?_⟩
  intro X
  constructor
  · intro h
    let F := X.image (Sum.inl : I → Sum I (Fin 0))
    have ho : obs F = X := by ext; simp [F,obs]
    exact ⟨F,⟨by rw [eq,ho,h],by simp⟩,ho.symm⟩
  · rintro ⟨F,hf,rfl⟩
    exact (eq F).symm.trans hf.1

abbrev PWord (n p : Nat) := {X : Finset (Fin n) // X.card % 2 = p}

theorem parity_size (n p : Nat) (hn : 0 < n) (hp : p < 2) : Fintype.card (PWord n p) = 2^(n-1) := by
  classical
  let i : Fin n := ⟨0,hn⟩
  let U := (Finset.univ : Finset (Fin n)).erase i
  let f := fun X : Finset (Fin n) => if X.card % 2 = p then X else insert i X
  have no (X : ↥U.powerset) : i ∉ X.val := fun h => Finset.notMem_erase i _ (Finset.mem_powerset.mp X.prop h)
  let e : ↥U.powerset ≃ PWord n p := {
    toFun := fun X => ⟨f X, by dsimp [f]; split <;> simp_all [Finset.card_insert_of_notMem, no X]; omega⟩
    invFun := fun X => ⟨X.val.erase i,Finset.mem_powerset.mpr (Finset.erase_subset_erase _ (Finset.subset_univ _))⟩
    left_inv := by intro X; apply Subtype.ext; dsimp [f]; split <;> simp [no X]
    right_inv := by
      intro ⟨X,hX⟩
      apply Subtype.ext
      dsimp [f]
      by_cases h : i ∈ X
      · rw [Finset.card_erase_of_mem h,ite_eq_right (by have := Finset.card_pos.mpr ⟨i,h⟩; omega),Finset.insert_erase h]
      · simp [Finset.erase_eq_of_notMem h,hX] }
  rw [← Fintype.card_congr e]
  rw [Fintype.card_coe,Finset.card_powerset]
  simp [U]

abbrev Sized (n r : Nat) := ↥((Finset.univ : Finset (Fin n)).powersetCard r)

theorem sized_card (n r : Nat) : Fintype.card (Sized n r) = n.choose r := by
  simp [Sized]

def row {m n : Nat} (X : Finset (Fin m × Fin n)) (j : Fin m) :=
  Finset.univ.filter (fun i => (j,i) ∈ X)

def joinRows {m n : Nat} (X : Fin m → Finset (Fin n)) :=
  Finset.univ.filter (fun p : Fin m × Fin n => p.2 ∈ X p.1)

theorem row_join {m n : Nat} (X : Fin m → Finset (Fin n)) (j : Fin m) : row (joinRows X) j = X j := by
  ext; simp [row,joinRows]

theorem join_row {m n : Nat} (X : Finset (Fin m × Fin n)) : joinRows (row X) = X := by
  ext; simp [row,joinRows]

def mask {m : Nat} (n : Nat) (j : Fin m) := Finset.univ.filter (fun p : Fin m × Fin n => p.1 = j)

theorem row_image {m n : Nat} (X : Finset (Fin m × Fin n)) (j : Fin m) :
    X ∩ mask n j = (row X j).image (Prod.mk j) := by
  ext ⟨k,i⟩; simp [row,mask]; aesop

theorem row_count {m n : Nat} (X : Finset (Fin m × Fin n)) (j : Fin m) :
    (X.filter (fun p => p.1 = j)).card = (row X j).card := by
  have eq : X.filter (fun p => p.1 = j) = X ∩ mask n j := by ext; simp [mask]
  rw [eq,row_image,Finset.card_image_of_injective _ (by intro a b h; exact (Prod.mk.inj h).2)]

theorem flip_dist {A : Type} [Fintype A] [DecidableEq A] (X K : Finset A) :
    flip X K = (X \ K) ∪ (K \ X) := by
  ext i; by_cases h : i ∈ K <;> simp [flip,h]

theorem flip_comm {A : Type} [Fintype A] [DecidableEq A] (X K : Finset A) : flip X K = flip K X := by
  simp only [flip_dist, Finset.union_comm (s₁ := X \ K) (s₂ := K \ X)]

theorem flip_par {A : Type} [Fintype A] [DecidableEq A] (X K : Finset A) :
    (flip X K).card % 2 = (X.card + K.card) % 2 := by
  have hh := parity_formula Finset.univ K X (Finset.subset_univ _)
  rw [Finset.inter_univ,← flip_dist] at hh
  omega

theorem row_layer {m n : Nat} (R : Finset (Fin m × Fin n) → Prop) (hm : presentation _ R)
    (sound : ∀ X, R X → ∀ j, (row X j).card % 2 = 0) (j : Fin m) :
    ∃ K : Finset (Fin n), ∃ r, ∀ X, R X → (flip K (row X j)).card = r := by
  have count (X : Finset (Fin m × Fin n)) : (X ∩ mask n j).card = (row X j).card := by
    rw [row_image,Finset.card_image_of_injective _ (by intro a b h; exact (Prod.mk.inj h).2)]
  obtain ⟨K,sub,r,_,hr⟩ := get_layer _ hm (mask n j) (by
    intro X Y hx hy; rw [count,count,sound X hx j,sound Y hy j])
  refine ⟨row K j,r,?_⟩
  intro X hx
  rw [← hr X hx]
  have eq : (((X ∩ mask n j) \ K) ∪ (K \ X)) = (flip (row K j) (row X j)).image (Prod.mk j) := by
    ext ⟨k,i⟩
    have hk : (k,i) ∈ K → k = j := fun h => (Finset.mem_filter.mp (sub h)).2
    by_cases e : k = j
    · subst k; simp [row,mask,flip_dist]; tauto
    · have no : (k,i) ∉ K := fun h => e (hk h)
      simp [mask,e,Ne.symm e,no]
  rw [eq,Finset.card_image_of_injective _ (by intro a b h; exact (Prod.mk.inj h).2)]

theorem block_model {m n : Nat} (K : Fin m → Finset (Fin n)) (r : Nat) :
    presentation (Fin m × Fin n) (fun X => ∀ j, (flip (K j) (row X j)).card = r) := by
  classical
  let e := Fintype.equivFin (Fin m × Bool)
  let s := fun p : Fin m × Fin n => e (p.1, decide (p.2 ∈ K p.1))
  let t := fun p : Fin m × Fin n => e (p.1, !decide (p.2 ∈ K p.1))
  let d := fun j => (r : Int) - (K j).card
  let u := fun v => if (e.symm v).2 then -d (e.symm v).1 else d (e.symm v).1
  obtain ⟨s',t',hh⟩ := flat_net _ s t u
  refine ⟨_,0,s',t',u,fun _ => 0,?_⟩
  intro X
  rw [← hh]
  have calcNet (j : Fin m) (b : Bool) :
      net s t X (e (j,b)) = if b then -(∑ i ∈ row X j, coeff Finset.univ (K j) i)
        else ∑ i ∈ row X j, coeff Finset.univ (K j) i := by
    have eq : net s t X (e (j,b)) = ∑ p ∈ (row X j).image (Prod.mk j), arc s t p (e (j,b)) := by
      rw [← row_image,net]
      symm
      apply Finset.sum_subset Finset.inter_subset_left
      intro p hp h
      have ne : p.1 ≠ j := by simpa [mask,hp] using h
      simp [arc,tick,s,t,Prod.mk.injEq,ne]
    rw [eq,Finset.sum_image (by intro a _ b _ h; exact (Prod.mk.inj h).2)]
    cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true, ← Finset.sum_neg_distrib] <;>
      apply Finset.sum_congr rfl <;> intro i _
    all_goals by_cases h : i ∈ K j <;> simp [s,t,arc,tick,coeff,h,Prod.mk.injEq]
  have card j := dist_formula Finset.univ (K j) (row X j) (Finset.subset_univ _)
  simp only [Finset.inter_univ, ← flip_dist] at card
  constructor
  · intro h
    ext v
    obtain ⟨⟨j,b⟩,rfl⟩ := e.surjective v
    have hv := h j
    rw [flip_comm] at hv
    rw [calcNet]
    simp only [u,Equiv.symm_apply_apply,d]
    cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> have := card j <;> omega
  · intro h j
    have hj := congrFun h (e (j,false))
    rw [calcNet] at hj
    simp [u,d] at hj
    rw [flip_comm]
    have := card j
    omega

theorem greed {A C : Type} [Fintype A] [Fintype C] [DecidableEq A] [DecidableEq C] [Nonempty C]
    (B : C → Finset A) (d : Nat) (hd : 0 < d)
    (gain : ∀ S : Finset A, ∃ c, S.card ≤ d * (S ∩ B c).card)
    (q : Nat) (hq : Fintype.card A < 2^q) :
    ∃ T : Finset C, T.card ≤ q*d ∧ ∀ x, ∃ c ∈ T, x ∈ B c := by
  classical
  let rem := fun (S : Finset A) (T : Finset C) => S \ T.biUnion B
  have step (S : Finset A) (t : Nat) : ∃ T : Finset C, T.card ≤ t ∧
      (2 * (rem S T).card ≤ S.card ∨ 2*d*(rem S T).card + t*S.card ≤ 2*d*S.card) := by
    induction t with
    | zero => exact ⟨∅,by simp,Or.inr (by simp [rem])⟩
    | succ t ih =>
      obtain ⟨T,ht,h⟩ := ih
      by_cases done' : 2 * (rem S T).card ≤ S.card
      · exact ⟨T,by omega, Or.inl done'⟩
      obtain ⟨c,hc⟩ := gain (rem S T)
      have eq : rem S (insert c T) = rem S T \ B c := by
        ext; simp [rem]; tauto
      have hh := Finset.card_sdiff_add_card_inter (rem S T) (B c)
      refine ⟨insert c T, (Finset.card_insert_le _ _).trans (by omega),Or.inr ?_⟩
      rw [eq]
      have prev := h.resolve_left done'
      have diff : 2*d*(rem S T \ B c).card + 2*d*(rem S T ∩ B c).card =
          2*d*(rem S T).card := by rw [← Nat.mul_add,hh]
      simp only [Nat.succ_mul] at *
      nlinarith only [prev,diff,hc,done']
  have half (S : Finset A) : ∃ T : Finset C, T.card ≤ d ∧ 2*(rem S T).card ≤ S.card := by
    obtain ⟨T,ht,h⟩ := step S d
    refine ⟨T,ht,h.elim id (fun h => ?_)⟩
    exact Nat.le_of_mul_le_mul_left (by nlinarith only [h] : d * (2*(rem S T).card) ≤ d*S.card) hd
  have many (k : Nat) : ∃ T : Finset C, T.card ≤ k*d ∧ 2^k * (rem Finset.univ T).card ≤ Fintype.card A := by
    induction k with
    | zero => exact ⟨∅,by simp,by simp [rem]⟩
    | succ k ih =>
      obtain ⟨T,ht,h⟩ := ih
      obtain ⟨U,hu,hh⟩ := half (rem Finset.univ T)
      refine ⟨T ∪ U,(Finset.card_union_le T U).trans (by rw [Nat.succ_mul]; omega),?_⟩
      have eq : rem Finset.univ (T ∪ U) = rem (rem Finset.univ T) U := by
        ext; simp [rem,Finset.union_biUnion]
      rw [eq,pow_succ,Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ hh).trans h
  obtain ⟨T,ht,h⟩ := many q
  refine ⟨T,ht,?_⟩
  intro x
  by_contra! no
  have hx : x ∈ rem Finset.univ T := by simpa [rem] using no
  have le := Nat.le_mul_of_pos_right (2^q) (Finset.card_pos.mpr ⟨x,hx⟩)
  omega

theorem regular_gain {A C : Type} [Fintype A] [Fintype C] [DecidableEq A] [Nonempty C]
    (B : C → Finset A) (b d : Nat) (_hb : 0 < b) (hd : Fintype.card C ≤ b*d)
    (reg : ∀ x, (Finset.univ.filter (fun c => x ∈ B c)).card = b) (S : Finset A) :
    ∃ c, S.card ≤ d * (S ∩ B c).card := by
  classical
  have eq : ∑ c : C, (S ∩ B c).card = S.card * b := by
    have hh c : (S ∩ B c).card = ∑ x ∈ S, if x ∈ B c then 1 else 0 := by
      rw [Finset.sum_boole]; congr 1
    simp_rw [hh]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_boole,reg]
    simp
  by_contra! no
  have lt := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := C))
    (fun c _ => no c)
  rw [← Finset.mul_sum,eq,Finset.sum_const,Finset.card_univ,smul_eq_mul] at lt
  have := Nat.mul_le_mul_right S.card hd
  nlinarith only [lt,this]

def covers (m n k : Nat) := ∃ R : Fin k → Finset (Fin m × Fin n) → Prop,
  (∀ j, presentation _ (R j)) ∧ ∀ X, (∀ j, (row X j).card % 2 = 0) ↔ ∃ j, R j X

theorem lower5 (m n k : Nat) (hn : 0 < n) (hk : covers m n k) :
    (2 ^ (n-1))^m ≤ k * (n.choose (n/2))^m := by
  classical
  obtain ⟨R,hm,hr⟩ := hk
  let W := Fin m → PWord n 0
  let word := fun x : W => joinRows (fun j => (x j).val)
  let B := fun a => Finset.univ.filter (fun x : W => R a (word x))
  have all : (Finset.univ : Finset W) ⊆ Finset.univ.biUnion B := by
    intro x _
    obtain ⟨a,ha⟩ := (hr (word x)).mp (fun j => by simpa [word,row_join] using (x j).prop)
    exact Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩⟩
  have size (a) : (B a).card ≤ (n.choose (n/2))^m := by
    have sound (X) (h : R a X) := (hr X).mpr ⟨a,h⟩
    choose K r hz using row_layer _ (hm a) sound
    let f := fun (x : ↥(B a)) (j : Fin m) => (⟨flip (K j) (x.val j).val,Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, by simpa [word,row_join] using hz j _ (Finset.mem_filter.mp x.prop).2⟩⟩ : Sized n (r j))
    have inj : Function.Injective f := by
      intro x y h
      apply Subtype.ext
      funext j
      apply Subtype.ext
      have hh := congrArg Subtype.val (congrFun h j)
      simpa [f,flip_back] using congrArg (flip (K j)) hh
    have le := Fintype.card_le_of_injective f inj
    simp only [Fintype.card_coe,Fintype.card_pi] at le
    apply le.trans
    simpa using (Finset.prod_le_prod (s := (Finset.univ : Finset (Fin m))) (fun j _ => Nat.choose_le_middle (r j) n))
  have hh := (Finset.card_le_card all).trans ((Finset.card_biUnion_le (s := Finset.univ) (t := B)).trans (Finset.sum_le_sum (fun a _ => size a)))
  simpa [W, Fintype.card_pi,parity_size _ _ hn (by decide : 0 < 2)] using hh

theorem upper5 (m n : Nat) (hn : 0 < n) :
    ∃ k, covers m n k ∧ k ≤ (1 + m*(n-1))*(((2^(n-1))^m + (n.choose (n/2))^m - 1) / (n.choose (n/2))^m) := by
  classical
  let r := n / 2
  let W := Fin m → PWord n 0
  let C := Fin m → PWord n (r % 2)
  let U := (2 ^ (n-1))^m
  let b := (n.choose r)^m
  let d := (U+b-1)/b
  have wc : Fintype.card W = U := by simp [W,U,Fintype.card_pi,parity_size _ _ hn (by decide : 0 < 2)]
  have cc : Fintype.card C = U := by simp [C,U,Fintype.card_pi,parity_size _ _ hn (Nat.mod_lt _ (by decide : 0 < 2))]
  have hU : 0 < U := by dsimp [U]; positivity
  have hb : 0 < b := pow_pos (Nat.choose_pos (Nat.div_le_self _ _)) _
  have hd : U ≤ b*d := by
    have h := Nat.div_add_mod (U+b-1) b
    have h' := Nat.mod_lt (U+b-1) hb
    dsimp [d]
    omega
  have dp : 0 < d := by
    by_contra! h
    have eq : d = 0 := Nat.eq_zero_of_le_zero h
    rw [eq,Nat.mul_zero] at hd
    omega
  have : Nonempty C := Fintype.card_pos_iff.mp (cc ▸ hU)
  let B := fun c : C => Finset.univ.filter (fun x : W => ∀ j, (flip (c j).val (x j).val).card = r)
  have reg (x : W) : (Finset.univ.filter (fun c => x ∈ B c)).card = b := by
    let T := Finset.univ.filter (fun c => x ∈ B c)
    have spec (c : ↥T) (j) : (flip (c.val j).val (x j).val).card = r :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp c.prop).2).2 j
    let back := fun (z : Fin m → Sized n r) (j : Fin m) =>
      (⟨flip (x j).val (z j).val,by
        rw [flip_par,Nat.add_mod,(x j).prop,(Finset.mem_powersetCard.mp (z j).prop).2]
        simp⟩ : PWord n (r % 2))
    let e : ↥T ≃ (Fin m → Sized n r) := {
      toFun := fun c j => ⟨flip (x j).val (c.val j).val,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by rw [flip_comm]; exact spec c j⟩⟩
      invFun := fun z => ⟨back z,by
        simp only [T,B,Finset.mem_filter,Finset.mem_univ,true_and]
        intro j
        rw [flip_comm]
        simpa [back,flip_back] using (Finset.mem_powersetCard.mp (z j).prop).2⟩
      left_inv := by intro c; apply Subtype.ext; funext j; apply Subtype.ext; exact flip_back _ _
      right_inv := by intro z; funext j; apply Subtype.ext; exact flip_back _ _ }
    change T.card = b
    rw [← Fintype.card_coe,Fintype.card_congr e,Fintype.card_pi]
    simp [b]
  have q : Fintype.card W < 2^(1+m*(n-1)) := by
    rw [wc]
    dsimp [U]
    rw [← pow_mul,Nat.mul_comm (n-1) m,pow_add]
    dsimp [U] at hU
    rw [← pow_mul,Nat.mul_comm (n-1) m] at hU
    omega
  obtain ⟨T,ht,cover⟩ := greed B d dp (regular_gain B b d hb (cc ▸ hd) reg) _ q
  let e := Fintype.equivFin ↥T
  let c := fun (i : Fin (Fintype.card ↥T)) => (e.symm i).val
  let R := fun i (X : Finset (Fin m × Fin n)) => ∀ j, (flip ((c i) j).val (row X j)).card = r
  refine ⟨_,⟨R,fun i => block_model _ _,?_⟩,by simpa [d,U,b,r] using ht⟩
  intro X
  constructor
  · intro hx
    let x : W := fun j => ⟨row X j,hx j⟩
    obtain ⟨a,ha,hx⟩ := cover x
    refine ⟨e ⟨a,ha⟩,?_⟩
    simpa [R,c,x,B] using hx
  · rintro ⟨i,h⟩ j
    have hh := flip_par ((c i) j).val (row X j)
    rw [h j] at hh
    have := ((c i) j).prop
    omega

end PEqualNP.Outside.L_lib_2805_aux

theorem PEqualNP.Outside.L_lib_2805 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n m : Nat, let I := Fin m × Fin n
  let model := fun (R : Finset I → Prop) =>
    ∃ v h : Nat, let E := Sum I (Fin h)
    ∃ (s t : E → Fin v) (supply : Fin v → Int) (w : E → Int),
      let bal := fun (F : Finset E) => ∀ j : Fin v,
        ((F.filter (fun e => s e = j)).card : Int) =
          ((F.filter (fun e => t e = j)).card : Int) + supply j
      let cost := fun (F : Finset E) => ∑ e ∈ F, w e
      ∀ X : Finset I, R X ↔ ∃ F : Finset E, bal F ∧
        (∀ G, bal G → cost F ≤ cost G) ∧
        X = (Finset.univ : Finset I).filter (fun i => Sum.inl i ∈ F)
  let target := fun (X : Finset I) => ∀ j : Fin m,
    (X.filter (fun i => i.1 = j)).card % 2 = 0
  let cover := fun (k : Nat) => ∃ R : Fin k → Finset I → Prop,
    (∀ j, model (R j)) ∧ ∀ X, target X ↔ ∃ j, R j X
  let U := (2 ^ (n - 1)) ^ m
  let B := (Nat.choose n (n / 2)) ^ m
  0 < n → (∀ k : Nat, cover k → U ≤ k * B) ∧
    ∃ k : Nat, cover k ∧ k ≤ (1 + m * (n - 1)) * ((U + B - 1) / B) := by
  classical
  intro n m I model target cover U B hn
  have equiv (k : Nat) : cover k ↔ PEqualNP.Outside.L_lib_2805_aux.covers m n k := by
    dsimp only [cover,model,target,I,PEqualNP.Outside.L_lib_2805_aux.covers,PEqualNP.Outside.L_lib_2805_aux.presentation]
    simp only [PEqualNP.Outside.L_lib_2805_aux.model_best,PEqualNP.Outside.L_lib_2805_aux.obs,and_assoc]
    have count (X : Finset (Fin m × Fin n)) (j : Fin m) :
        (@Finset.filter _ (fun p : Fin m × Fin n => p.1 = j) (fun _ => Classical.propDecidable _) X).card = (PEqualNP.Outside.L_lib_2805_aux.row X j).card := by
      convert! PEqualNP.Outside.L_lib_2805_aux.row_count X j using 1
      congr!
    simp only [count]
    congr!
  exact ⟨fun k hk => PEqualNP.Outside.L_lib_2805_aux.lower5 m n k hn ((equiv k).mp hk),by
    obtain ⟨k,hk,le⟩ := PEqualNP.Outside.L_lib_2805_aux.upper5 m n hn
    exact ⟨k,(equiv k).mpr hk,le⟩⟩
