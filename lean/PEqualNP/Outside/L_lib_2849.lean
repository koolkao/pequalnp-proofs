import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2849_aux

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

def repr (v h : Nat) (flat : Bool) (R : Finset (Finset I)) :=
  ∃ (s t : Sum I (Fin h) → Fin v) (u : Fin v → Int) (w : Sum I (Fin h) → Int),
    (flat = true → ∀ e, w e = 0) ∧ ∀ X, X ∈ R ↔ ∃ F, best s t u w F ∧ X = obs F


def fit (P : Finset I → Prop) (b : Nat) (S : Finset (Finset I)) :=
  ∃ v h, ∃ R : Finset (Finset I), v ≤ b ∧ repr v h false R ∧ S ⊆ R ∧ ∀ X ∈ R, P X

theorem visible_repr (v : Nat) (s t : I → Fin v) (u : Fin v → Int) (w : I → Int) :
    repr v 0 false (@Finset.filter _ (best s t u w) (fun _ => Classical.propDecidable _) Finset.univ) := by
  classical
  let a := Sum.elim s (Fin.elim0 : Fin 0 → Fin v)
  let b := Sum.elim t (Fin.elim0 : Fin 0 → Fin v)
  let c := Sum.elim w (fun _ : Fin 0 => (0 : Int))
  have eq (F : Finset (Sum I (Fin 0))) : net a b F = net s t (obs F) := by
    ext j
    unfold net
    rw [← obs_sum F (fun e => arc s t e j)]
    exact Finset.sum_congr rfl (by rintro (i|i) _; exacts [rfl,i.elim0])
  have sur (X : Finset I) : ∃ F : Finset (Sum I (Fin 0)), obs F = X :=
    ⟨X.image Sum.inl,by ext; simp [obs]⟩
  have equiv (F : Finset (Sum I (Fin 0))) : best a b u c F ↔ best s t u w (obs F) := by
    simp only [best,eq,c,obs_sum]
    exact and_congr_right fun _ => ⟨fun h X hx => by obtain ⟨B,rfl⟩ := sur X; exact h B hx,fun h B => h _⟩
  refine ⟨a,b,u,c,by simp,?_⟩
  intro X
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,equiv]
  exact ⟨fun h => by obtain ⟨F,rfl⟩ := sur X; exact ⟨F,h,rfl⟩,by rintro ⟨F,h,rfl⟩; exact h⟩

theorem compress {G : Type} [AddCommGroup G] [DecidableEq G] (H : I → G) (b : G) (v h : Nat)
    (R : Finset (Finset I)) (hr : repr v h false R) (hs : ∀ X ∈ R, ∑ i ∈ X, H i = b)
    (Z : Finset I) (hz : Z ∈ R) :
    ∃ (a d : I → Fin v) (u : Fin v → Int) (c : I → Int),
      (∀ X ∈ R, best a d u c X) ∧ ∀ X, best a d u c X → ∑ i ∈ X, H i = b := by
  classical
  obtain ⟨s,t,u,w,_,rep⟩ := hr
  obtain ⟨F,hf,rfl⟩ := (rep Z).mp hz
  obtain ⟨g,hg⟩ := opt_potential s t u w (Sum.elim H (fun _ => 0)) F hf (by
    intro D hd
    rw [obs_sum,obs_sum,hs _ hz,hs _ ((rep _).mpr ⟨D,hd,rfl⟩)])
  let S := Setoid.ker g
  let q := fun v => (Quotient.mk S v).out
  have gq j : g (q j) = g j := Quotient.exact (Quotient.out_eq (Quotient.mk S j))
  let a := fun i : I => q (s (.inl i))
  let d := fun i : I => q (t (.inl i))
  let bad := fun i => H i ≠ g (d i) - g (a i)
  let c := fun i => if bad i then (if i ∈ obs F then (-1 : Int) else 1) else 0
  have loss (X : Finset I) : ∑ i ∈ X, c i = ∑ i ∈ obs F, c i + (((flip (obs F) X).filter bad).card : Int) := by
    have hh := sum_flip (obs F) (flip (obs F) X) c
    rw [flip_back] at hh
    rw [hh]
    congr 1
    simp only [Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : bad i <;> by_cases k : i ∈ obs F <;> simp [c,sign,h,k]
  have castFlip (D : Finset (Sum I (Fin h))) (i : I) (hi : i ∈ flip (obs F) (obs D)) : Sum.inl i ∈ flip F D := by
    simpa only [flip,obs,Finset.mem_filter,Finset.mem_univ,true_and] using hi
  refine ⟨a,d,net a d (obs F),c,?_,?_⟩
  · intro X hx
    obtain ⟨D,hd,rfl⟩ := (rep X).mp hx
    constructor
    · funext j
      have eq := conserve s t F D (hd.1.trans hf.1.symm) (fun v => -tick (q v) j)
        (Sum.elim (fun i => arc a d i j) (fun _ => 0)) (by
          rintro (i|k) he
          · simp [a,d,arc]; abel
          · have hh : q (t (.inr k)) = q (s (.inr k)) := congrArg Quotient.out
              (Quotient.sound (show S.r _ _ from (by simpa using hg D hd _ he : g (t (.inr k)) = g (s (.inr k)))))
            simp [hh])
      simp only [obs_sum] at eq
      unfold net
      convert! eq using 1
    · have zero : (flip (obs F) (obs D)).filter bad = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        obtain ⟨incl,hb⟩ := Finset.mem_filter.mp hi
        have eq := hg D hd _ (castFlip D i incl)
        apply hb
        simp [a,d,gq,eq]
      intro X _
      have h1 := loss (obs D)
      rw [zero,Finset.card_empty,Nat.cast_zero,add_zero] at h1
      rw [h1]
      have := loss X
      omega
  · intro X hx
    have hle := hx.2 (obs F) rfl
    have ll := loss X
    have zero : ((flip (obs F) X).filter bad).card = 0 := by omega
    have eq := conserve a d (obs F) X hx.1 g H (by
      intro i hi
      by_contra ne
      have pos : 0 < ((flip (obs F) X).filter bad).card := Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,ne⟩⟩
      omega)
    exact eq.trans (hs _ hz)

def cert (T S : Finset (Finset I)) := ∀ (w : I → Int) (c : Int),
  (∀ X ∈ T, ∑ i ∈ X, w i = c) → ∀ X ∈ S, ∑ i ∈ X, w i = c

def aug (X : Finset I) : Option I → ℚ
  | none => 1
  | some i => if i ∈ X then 1 else 0

def sampleSpan (T : Finset (Finset I)) := Submodule.span ℚ (aug '' (T : Set (Finset I)))

theorem span_sample (S : Finset (Finset I)) : ∃ T ⊆ S, sampleSpan T = sampleSpan S ∧
    T.card ≤ Module.finrank ℚ (sampleSpan S) := by
  classical
  have mono : Monotone (sampleSpan (I := I)) := fun A B h =>
    Submodule.span_mono (Set.image_mono h)
  induction S using Finset.induction_on with
  | empty => exact ⟨∅,by simp,rfl,by simp⟩
  | insert X S h ih =>
    obtain ⟨T,sub,eq,le⟩ := ih
    have inc := mono (Finset.subset_insert X S)
    rcases eq_or_lt_of_le inc with same | lt
    · exact ⟨T,sub.trans (Finset.subset_insert _ _),eq.trans same,same ▸ le⟩
    · have form (A : Finset (Finset I)) : sampleSpan (insert X A) = ℚ ∙ aug X ⊔ sampleSpan A := by
        simp [sampleSpan,Submodule.span_insert]
      exact ⟨insert X T,Finset.insert_subset_insert _ sub,by rw [form,form,eq],
        (Finset.card_insert_le _ _).trans (by have := Submodule.finrank_lt_finrank_of_lt lt; omega)⟩

theorem certificate (S : Finset (Finset I)) : ∃ T ⊆ S, T.card ≤ Fintype.card I + 1 ∧ cert T S := by
  classical
  obtain ⟨T,sub,eq,le⟩ := span_sample S
  refine ⟨T,sub,le.trans (by simpa using (sampleSpan S).finrank_le),?_⟩
  intro w c h X hx
  let k : Option I → ℚ := Option.elim' (-(c : ℚ)) (fun i => (w i : ℚ))
  let f : (Option I → ℚ) →ₗ[ℚ] ℚ := ∑ i, k i • LinearMap.proj i
  have form (Y : Finset I) : f (aug Y) = -(c : ℚ) + ∑ i ∈ Y, (w i : ℚ) := by
    simp [f,k,LinearMap.sum_apply,Fintype.sum_option,aug,mul_ite,Finset.sum_ite_mem]
  have lk : sampleSpan T ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨Y,hy,rfl⟩
    change f (aug Y) = 0
    rw [form,← Int.cast_sum,h Y hy]; simp
  rw [eq] at lk
  have hh := lk (Submodule.subset_span (show aug X ∈ aug '' (S : Set (Finset I)) from ⟨X,hx,rfl⟩))
  change f (aug X) = 0 at hh
  rw [form,← Int.cast_sum] at hh
  exact_mod_cast (show ((∑ i ∈ X, w i : Int) : ℚ) = c by linarith)

theorem small_fit {G : Type} [AddCommGroup G] [DecidableEq G] (H : I → G) (z : G)
    (b : Nat) (S : Finset (Finset I))
    (h : ∀ T ⊆ S, T.card ≤ Fintype.card I + 1 → fit (fun X => ∑ i ∈ X, H i = z) b T) :
    fit (fun X => ∑ i ∈ X, H i = z) b S := by
  classical
  obtain ⟨T,sub,le,ct⟩ := certificate S
  obtain ⟨v,k,R,hv,model,inc,sound⟩ := h T sub le
  rcases T.eq_empty_or_nonempty with eq | ⟨Z,hz⟩
  · have se : S = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro X hx
      have := ct (fun _ => 0) 1 (by simp [eq]) X hx
      simp at this
    exact ⟨v,k,R,hv,model,by simp [se],sound⟩
  obtain ⟨a,d,u,w,all,safe⟩ := compress H z v k R model sound Z (inc hz)
  refine ⟨v,0,_,hv,visible_repr v a d u w,?_,fun X hx => safe X (Finset.mem_filter.mp hx).2⟩
  intro X hx
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩
  · funext j
    exact ct (fun i => arc a d i j) (u j) (fun Y hy => congrFun (all Y (inc hy)).1 j) X hx
  · intro Y hy
    have zbest := all Z (inc hz)
    have eq := ct w (∑ i ∈ Z, w i) (fun D hd =>
      le_antisymm ((all D (inc hd)).2 Z zbest.1) (zbest.2 D (all D (inc hd)).1)) X hx
    rw [eq]
    exact zbest.2 Y hy
theorem layer_repr (K : Finset I) (r : Nat) :
    repr 2 0 false (Finset.univ.filter (fun X : Finset I => ((X \ K) ∪ (K \ X)).card = r)) := by
  classical
  let s := fun i : I => if i ∈ K then (1 : Fin 2) else 0
  let t := fun i : I => if i ∈ K then (0 : Fin 2) else 1
  let d : Int := r - (K.card : Int)
  let u := fun j : Fin 2 => if j = 0 then d else -d
  obtain ⟨s',t',hr⟩ := flat_net 2 s t u
  refine ⟨s',t',u,fun _ => 0,by simp,?_⟩
  intro X
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  rw [← hr]
  have eq (j : Fin 2) : net s t X j = if j = 0 then ∑ i ∈ X, coeff Finset.univ K i else -(∑ i ∈ X, coeff Finset.univ K i) := by
    fin_cases j <;> simp only [Fin.isValue,ite_true,ite_false,Fin.zero_eta,Fin.reduceEq,Fin.mk_one] <;>
      unfold net <;> try rw [← Finset.sum_neg_distrib]
    all_goals
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i ∈ K <;> simp [arc,tick,s,t,coeff,h]
  have hh := dist_formula Finset.univ K X (Finset.subset_univ _)
  rw [Finset.inter_univ] at hh
  constructor
  · intro h
    ext j
    rw [eq]
    simp only [u]
    split <;> dsimp [d] <;> omega
  · intro h
    have hj := congrFun h 0
    rw [eq] at hj
    simp [u,d] at hj
    omega

theorem layer_fit (K : Finset I) (r : Nat) (S : Finset (Finset I))
    (hr : (r + K.card) % 2 = 0) (h : ∀ X ∈ S, ((X \ K) ∪ (K \ X)).card = r) :
    fit (fun X => X.card % 2 = 0) 2 S := by
  classical
  refine ⟨2,0,_,le_rfl,layer_repr K r,fun X hx => ?_,fun X hx => ?_⟩
  · simp [h X hx]
  · have hh := parity_formula Finset.univ K X (Finset.subset_univ _)
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hx
    rw [Finset.inter_univ,hx] at hh
    omega

theorem sharp (n : Nat) (hn : 3 ≤ n) (odd : n % 2 = 1) :
    ∃ S : Finset (Finset (Fin n)), S.card = n+1 ∧ (∀ X ∈ S, X.card % 2 = 0) ∧
      (∀ b, ¬ fit (fun X => X.card % 2 = 0) b S) ∧
      (∀ T : Finset (Finset (Fin n)), T ⊂ S → fit (fun X => X.card % 2 = 0) 2 T) := by
  classical
  have : NeZero n := ⟨by omega⟩
  let next := fun i : Fin n => i + 1
  let edge := fun i : Fin n => ({i,next i} : Finset (Fin n))
  let S := insert ∅ (Finset.univ.image edge)
  have nxt (i : Fin n) : (next i).val = if i.val + 1 < n then i.val + 1 else 0 := by
    change (i.val + (1 % n)) % n = _
    rw [Nat.mod_eq_of_lt (by omega : 1 < n)]
    split
    · exact Nat.mod_eq_of_lt (by assumption)
    · have eq : i.val + 1 = n := by omega
      simp [eq]
  have ne (i : Fin n) : i ≠ next i := by
    intro h
    have hh := congrArg Fin.val h
    rw [nxt] at hh
    split at hh <;> omega
  have next2 (i : Fin n) : next (next i) ≠ i := by
    intro h
    have hh := congrArg Fin.val h
    rw [nxt,nxt] at hh
    split_ifs at hh <;> omega
  have inj : Function.Injective edge := by
    intro i j hh
    have hi : i ∈ edge j := hh ▸ (show i ∈ edge i by simp [edge])
    have hj : j ∈ edge i := hh.symm ▸ (show j ∈ edge j by simp [edge])
    simp only [edge,Finset.mem_insert,Finset.mem_singleton] at hi hj
    rcases hi with h | h
    · exact h
    rcases hj with e | e
    · exact e.symm
    · rw [e] at h
      exact (next2 i h.symm).elim
  have card (i) : (edge i).card = 2 := by simp [edge,ne]
  have has (i) : edge i ∈ S := Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  have no : ∅ ∉ Finset.univ.image edge := by
    intro h
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
    have := card i
    rw [hi,Finset.card_empty] at this
    omega
  refine ⟨S,by simp [S,no,Finset.card_image_of_injective _ inj],?_,?_,?_⟩
  · intro X hx
    rcases Finset.mem_insert.mp hx with rfl | h
    · simp
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      simp [card]
  · rintro b ⟨v,h,R,_,model,inc,sound⟩
    have pr : presentation (Fin n) (· ∈ R) := by
      obtain ⟨s,t,u,w,_,eq⟩ := model
      exact ⟨v,h,s,t,u,w,eq⟩
    obtain ⟨K,sub,r,_,hr⟩ := get_layer _ pr Finset.univ (by
      intro X Y hx hy; simpa using (sound X hx).trans (sound Y hy).symm)
    have he := hr ∅ (inc (Finset.mem_insert_self _ _))
    simp only [Finset.empty_inter,Finset.empty_sdiff,Finset.sdiff_empty,Finset.empty_union] at he
    let f := coeff Finset.univ K
    have zero i : f i + f (next i) = 0 := by
      have hh := dist_formula Finset.univ K (edge i) sub
      rw [hr _ (inc (has i))] at hh
      simp [edge,ne] at hh
      dsimp [f]
      omega
    have sum : ∑ i, (f i + f (next i)) = ∑ _ : Fin n, (0 : Int) := Finset.sum_congr rfl (fun i _ => zero i)
    rw [Finset.sum_add_distrib] at sum
    have eq : ∑ i, f (next i) = ∑ i, f i := Fintype.sum_equiv (Equiv.addRight (1 : Fin n)) _ _ (fun _ => rfl)
    rw [eq,Finset.sum_const_zero] at sum
    have all := dist_formula Finset.univ K Finset.univ sub
    change ∑ i, f i + ∑ i, f i = 0 at sum
    have hz : ∑ i, f i = 0 := by omega
    change ∑ i, coeff Finset.univ K i = 0 at hz
    rw [hz] at all
    simp [Finset.card_sdiff_of_subset] at all
    have le : K.card ≤ n := by simpa using Finset.card_le_univ K
    omega
  · intro T ht
    by_cases h0 : ∅ ∈ T
    · obtain ⟨A,ha,hna⟩ := Finset.exists_of_ssubset ht
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact (hna h0).elim
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      let K := Finset.univ.filter (fun x : Fin n => x.val % 2 = if x.val ≤ i.val then 0 else 1)
      have opp (j : Fin n) (hj : j ≠ i) : j ∈ K ↔ next j ∉ K := by
        have diff : j.val ≠ i.val := fun h => hj (Fin.ext h)
        simp only [K, Finset.mem_filter,Finset.mem_univ,true_and,nxt]
        split_ifs <;> omega
      refine layer_fit K K.card T (by omega) (fun X hx => ?_)
      rcases Finset.mem_insert.mp (ht.le hx) with rfl | he
      · simp
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp he
      have diff : j ≠ i := fun h => hna (h ▸ hx)
      have hh := dist_formula Finset.univ K (edge j) (Finset.subset_univ _)
      rw [Finset.inter_univ] at hh
      have zero : ∑ x ∈ edge j, coeff Finset.univ K x = 0 := by
        by_cases k : j ∈ K
        · simp [edge,ne,coeff,k,(opp j diff).mp k]
        · have kk : next j ∈ K := by by_contra no; exact k ((opp j diff).mpr no)
          simp [edge,ne,coeff,k,kk]
      rw [zero,add_zero] at hh
      exact_mod_cast hh
    · refine layer_fit ∅ 2 T (by simp) (fun X hx => ?_)
      rcases Finset.mem_insert.mp (ht.le hx) with rfl | h
      · exact (h0 hx).elim
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      simpa using card i

end PEqualNP.Outside.L_lib_2849_aux

theorem PEqualNP.Outside.L_lib_2849 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : Nat, let I := Fin n
  let model := fun (v h : Nat) (flat : Bool) (R : Finset (Finset I)) =>
    let E := Sum I (Fin h)
    ∃ (s t : E → Fin v) (supply : Fin v → Int) (w : E → Int),
      let bal := fun (F : Finset E) => ∀ j : Fin v,
        ((F.filter (fun e => s e = j)).card : Int) =
          ((F.filter (fun e => t e = j)).card : Int) + supply j
      let cost := fun (F : Finset E) => ∑ e ∈ F, w e
      (flat = true → ∀ e, w e = 0) ∧
      ∀ X : Finset I, X ∈ R ↔ ∃ F : Finset E, bal F ∧
        (∀ G, bal G → cost F ≤ cost G) ∧
        X = (Finset.univ : Finset I).filter (fun i => Sum.inl i ∈ F)
  let fits := fun (P : Finset I → Prop) (b : Nat) (S : Finset (Finset I)) =>
    ∃ v h : Nat, ∃ R : Finset (Finset I), v ≤ b ∧ model v h false R ∧ S ⊆ R ∧ ∀ X ∈ R, P X
  (∀ (r : Nat) (H : I → (Fin r → ZMod 2)) (z : Fin r → ZMod 2),
    let P := fun (X : Finset I) => (∑ i ∈ X, H i) = z
    ∀ (b : Nat) (S : Finset (Finset I)),
      fits P b S ↔ (∀ T : Finset (Finset I), T ⊆ S → T.card ≤ n+1 → fits P b T)) ∧
  (3 ≤ n → n % 2 = 1 →
    let P := fun (X : Finset I) => X.card % 2 = 0
    ∃ S : Finset (Finset I), S.card = n+1 ∧ (∀ X ∈ S, P X) ∧
      (∀ b, ¬ fits P b S) ∧ (∀ T : Finset (Finset I), T ⊂ S → fits P 2 T)) := by
  classical
  intro n I model fits
  have fe (P b S) : fits P b S ↔ PEqualNP.Outside.L_lib_2849_aux.fit P b S := by
    dsimp only [fits,model,I,PEqualNP.Outside.L_lib_2849_aux.fit,PEqualNP.Outside.L_lib_2849_aux.repr]
    simp only [PEqualNP.Outside.L_lib_2849_aux.model_best,PEqualNP.Outside.L_lib_2849_aux.obs,and_assoc]
    congr!
  constructor
  · intro r H z P b S
    simp only [fe]
    constructor
    · rintro ⟨v,h,R,le,m,sub,sound⟩ T ht _
      exact ⟨v,h,R,le,m,ht.trans sub,sound⟩
    · intro h
      exact PEqualNP.Outside.L_lib_2849_aux.small_fit H z b S (by simpa [I] using h)
  · intro hn odd P
    simp only [fe]
    exact PEqualNP.Outside.L_lib_2849_aux.sharp n hn odd
