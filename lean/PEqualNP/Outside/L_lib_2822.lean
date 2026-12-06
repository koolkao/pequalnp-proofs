import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2822_aux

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

def ways (t : Nat) (z : Int) := if z < 0 then 0 else t.choose z.toNat

def orderKey (z : Int) : Nat := if 0 < z then (2*z-1).toNat else (-2*z).toNat

def profile (t k : Nat) := if k ≤ t then t.choose ((t-k)/2) else 0

theorem key_ok (t : Nat) (z : Int) :
    orderKey (z - (t/2 : Nat)) ≤ t ↔ 0 ≤ z ∧ z ≤ t := by
  unfold orderKey
  split <;> omega

theorem centered (t : Nat) (z : Int) : ways t z = profile t (orderKey (z - (t/2 : Nat))) := by
  by_cases h : 0 ≤ z ∧ z ≤ t
  · rw [profile,ite_eq_left ((key_ok _ _).mpr h),ways,ite_eq_right (by omega)]
    have size : (t-orderKey (z-(t/2 : Nat)))/2 = min z.toNat (t-z.toNat) := by
      unfold orderKey
      split <;> omega
    rw [size]
    rcases le_total z.toNat (t-z.toNat) with hh | hh
    · rw [min_eq_left hh]
    · rw [min_eq_right hh,Nat.choose_symm (by omega)]
  · rw [profile,ite_eq_right (fun k => h ((key_ok _ _).mp k))]
    unfold ways
    split
    · rfl
    · exact Nat.choose_eq_zero_of_lt (by omega)

theorem prof_mono (t : Nat) : Antitone (profile t) := by
  intro a b h
  unfold profile
  split_ifs with hb ha ha
  · have step (k : Nat) (hk : k < t/2) : t.choose k ≤ t.choose (k+1) := Nat.choose_le_succ_of_lt_half_left hk
    have chain (u v : Nat) (h : u ≤ v) (hv : v ≤ t/2) : t.choose u ≤ t.choose v := by
      induction v with
      | zero => have := Nat.eq_zero_of_le_zero h; subst u; rfl
      | succ v ih =>
        rcases Nat.eq_or_lt_of_le h with rfl | lt
        · rfl
        · exact (ih (by omega) (by omega)).trans (step v (by omega))
    apply chain <;> omega
  · omega
  · exact Nat.zero_le _
  · rfl

theorem threshold_le {A J : Type} [Fintype A] [Fintype J] [DecidableEq A]
    (rank : A → Nat) (F G : J → A → Nat)
    (mono : ∀ j x y, rank x ≤ rank y → G j y ≤ G j x)
    (le : ∀ j k, (Finset.univ.filter (fun x => k < F j x)).card ≤
      (Finset.univ.filter (fun x => k < G j x)).card) (k : J → Nat) :
    (Finset.univ.filter (fun x => ∀ j, k j < F j x)).card ≤
      (Finset.univ.filter (fun x => ∀ j, k j < G j x)).card := by
  classical
  cases isEmpty_or_nonempty J with
  | inl h => simp
  | inr h =>
    let S := fun j => Finset.univ.filter (fun x => k j < G j x)
    obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ (fun j => (S j).card) Finset.univ_nonempty
    have sub (i) : S j ⊆ S i := by
      by_contra no
      obtain ⟨x,hx,hn⟩ := Finset.not_subset.mp no
      have rev : S i ⊆ S j := by
        intro y hy
        simp only [S,Finset.mem_filter,Finset.mem_univ,true_and] at *
        rcases le_total (rank x) (rank y) with h | h
        · exact (hn (lt_of_lt_of_le hy (mono i x y h))).elim
        · exact lt_of_lt_of_le hx (mono j y x h)
      exact hn ((Finset.eq_of_subset_of_card_le rev (hj i (Finset.mem_univ _))).symm ▸ hx)
    apply (Finset.card_le_card (show Finset.univ.filter (fun x => ∀ j, k j < F j x) ⊆
      Finset.univ.filter (fun x => k j < F j x) from fun x hx =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hx).2 j⟩)).trans
    exact (le j (k j)).trans (Finset.card_le_card (fun x hx =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun i => (Finset.mem_filter.mp (sub i hx)).2⟩))

theorem prod_bound {A J : Type} [Fintype A] [Fintype J] [DecidableEq A] [DecidableEq J]
    (rank : A → Nat) (F G : J → A → Nat)
    (mono : ∀ j x y, rank x ≤ rank y → G j y ≤ G j x)
    (le : ∀ j k, (Finset.univ.filter (fun x => k < F j x)).card ≤
      (Finset.univ.filter (fun x => k < G j x)).card) :
    ∑ x, ∏ j, F j x ≤ ∑ x, ∏ j, G j x := by
  classical
  let N := ∑ j, ∑ x, (F j x + G j x)
  have bound (j) (x) : F j x + G j x ≤ N :=
    (Finset.single_le_sum (f := fun x => F j x + G j x) (by simp) (Finset.mem_univ x)).trans
    (Finset.single_le_sum (s := Finset.univ) (f := fun j => ∑ x, (F j x + G j x)) (by simp) (Finset.mem_univ j))
  have count (w : Nat) (hw : w ≤ N) : w = ∑ i : Fin N, if i.val < w then 1 else 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => if i < w then 1 else 0) N, ← Finset.sum_filter]
    have hh : (Finset.range N).filter (fun i => i < w) = Finset.range w := by
      ext i; simp; omega
    rw [hh]; simp
  have form (D : J → A → Nat) (hd : ∀ j x, D j x ≤ N) :
      ∑ x, ∏ j, D j x = ∑ ks : J → Fin N, (Finset.univ.filter (fun x => ∀ j, (ks j).val < D j x)).card := by
    conv_lhs => enter [2,x,2,j]; rw [count _ (hd j x)]
    simp_rw [Fintype.prod_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro x _
    split_ifs with h
    · simp [h]
    · push Not at h
      obtain ⟨j,hj⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
  rw [form F (fun j x => (Nat.le_add_right _ _).trans (bound j x)),
      form G (fun j x => (Nat.le_add_left _ _).trans (bound j x))]
  exact Finset.sum_le_sum (fun ks _ => threshold_le rank F G mono le (fun j => (ks j).val))
theorem weighted {A : Type} [DecidableEq A] (S T : Finset A) (w : A → Nat)
    (le : S.card ≤ T.card) (ord : ∀ x ∈ S \ T, ∀ y ∈ T \ S, w x ≤ w y) :
    ∑ x ∈ S, w x ≤ ∑ x ∈ T, w x := by
  classical
  have card : (S \ T).card ≤ (T \ S).card := by
    have a := Finset.card_sdiff_add_card_inter S T
    have b := Finset.card_sdiff_add_card_inter T S
    rw [Finset.inter_comm T S] at b
    omega
  have diff : ∑ x ∈ S \ T, w x ≤ ∑ x ∈ T \ S, w x := by
    rcases (S \ T).eq_empty_or_nonempty with h | h
    · simp [h]
    obtain ⟨x,hx,hm⟩ := Finset.exists_max_image (S \ T) w h
    calc
      _ ≤ ∑ _ ∈ S \ T, w x := Finset.sum_le_sum hm
      _ ≤ ∑ _ ∈ T \ S, w x := by simp; exact Nat.mul_le_mul_right _ card
      _ ≤ _ := Finset.sum_le_sum (ord x hx)
  have s := Finset.sum_sdiff (Finset.inter_subset_left (s₁ := S) (s₂ := T)) (f := w)
  have t := Finset.sum_sdiff (Finset.inter_subset_left (s₁ := T) (s₂ := S)) (f := w)
  have con (U B : Finset A) : U \ (U ∩ B) = U \ B := by ext; simp
  rw [con] at s t
  rw [Finset.inter_comm T S] at t
  omega

theorem slice_cmp (a c r k : Nat) :
    ∑ u : Fin (c+1), (if k < ways a ((r : Int) - u.val) then c.choose u.val else 0) ≤
      ∑ u : Fin (c+1), (if k < ways a (((a/2 : Nat) : Int) + u.val - ((c/2 : Nat) : Int)) then c.choose u.val else 0) := by
  classical
  let key := fun u : Fin (c+1) => orderKey ((u.val : Int) - ((c/2 : Nat) : Int))
  let alt := fun u : Fin (c+1) => (r : Int) - u.val - ((a/2 : Nat) : Int)
  have ca u : ways a ((r : Int) - (u : Fin (c+1)).val) = profile a (orderKey (alt u)) := centered _ _
  have cb (u : Fin (c+1)) : ways a (((a/2 : Nat) : Int) + u.val - ((c/2 : Nat) : Int)) = profile a (key u) := by
    rw [centered]
    congr 2
    dsimp [key]
    abel
  have wc (u : Fin (c+1)) : c.choose u.val = profile c (key u) := by
    simpa [ways,key,show ¬ (u.val : Int) < 0 by omega] using centered c (u.val : Int)
  simp_rw [ca,cb]
  rw [← Finset.sum_filter,← Finset.sum_filter]
  let S := Finset.univ.filter (fun u => k < profile a (orderKey (alt u)))
  let T := Finset.univ.filter (fun u => k < profile a (key u))
  change ∑ u ∈ S, c.choose u.val ≤ ∑ u ∈ T, c.choose u.val
  by_cases full : T = Finset.univ
  · rw [full]; exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have miss : ∃ y, y ∉ T := by by_contra! h; exact full (Finset.eq_univ_of_forall h)
  obtain ⟨y,hy⟩ := miss
  have fit (u) (hu : u ∈ S) : 0 ≤ ((c/2 : Nat) : Int) + alt u ∧ ((c/2 : Nat) : Int) + alt u ≤ c := by
    apply (key_ok _ _).mp
    rw [add_comm,add_sub_cancel_right]
    have less : orderKey (alt u) < key y := by
      by_contra! h
      apply hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_lt_of_le (Finset.mem_filter.mp hu).2 (prof_mono a h)⟩
    exact less.le.trans ((key_ok c y.val).mpr ⟨by positivity,by exact_mod_cast Nat.le_of_lt_succ y.isLt⟩)
  let f := fun u : ↥S => (⟨(((c/2 : Nat) : Int) + alt u.val).toNat,by have := fit _ u.prop; omega⟩ : Fin (c+1))
  have val (u : ↥S) : ((f u).val : Int) = ((c/2 : Nat) : Int) + alt u.val := Int.toNat_of_nonneg (fit _ u.prop).1
  have into (u : ↥S) : f u ∈ T := by
    have eq : key (f u) = orderKey (alt u.val) := by simp [key,val]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq ▸ (Finset.mem_filter.mp u.prop).2⟩
  let g := fun u : ↥S => (⟨f u,into u⟩ : ↥T)
  have inj : Function.Injective g := by
    intro u v h
    have hh := congrArg (fun w : ↥T => ((w.val.val : Nat) : Int)) h
    change ((f u).val : Int) = ((f v).val : Int) at hh
    rw [val,val] at hh
    apply Subtype.ext
    apply Fin.ext
    dsimp [alt] at hh
    omega
  apply weighted S T _ (by simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g inj)
  intro x hx z hz
  have no := (Finset.mem_sdiff.mp hx).2
  have yes := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hz).1).2
  rw [wc,wc]
  apply prof_mono
  by_contra! ne
  apply no
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_lt_of_le yes (prof_mono a ne.le)⟩

theorem byCard (c : Nat) (f : Nat → Nat) :
    ∑ X : Finset (Fin c), f X.card = ∑ u : Fin (c+1), c.choose u.val * f u.val := by
  classical
  let g := fun X : Finset (Fin c) => (⟨X.card,by have := Finset.card_le_univ X; simpa using Nat.lt_succ_of_le this⟩ : Fin (c+1))
  rw [← Finset.sum_fiberwise Finset.univ g]
  apply Finset.sum_congr rfl
  intro u _
  have setEq : Finset.univ.filter (fun X => g X = u) = Finset.univ.powersetCard u.val := by
    ext X; simp [g,Fin.ext_iff]
  rw [setEq]
  calc
    _ = ∑ _ ∈ (Finset.univ : Finset (Fin c)).powersetCard u.val, f u.val := by
      apply Finset.sum_congr rfl
      intro X hx
      rw [(Finset.mem_powersetCard.mp hx).2]
    _ = _ := by simp

theorem slice_dist (a c r k : Nat) (K : Finset (Fin c)) :
    (Finset.univ.filter (fun X => k < ways a ((r : Int) - (flip K X).card))).card ≤
      (Finset.univ.filter (fun X : Finset (Fin c) => k < ways a (((a/2 : Nat) : Int) + X.card - ((c/2 : Nat) : Int)))).card := by
  classical
  let e : Finset (Fin c) ≃ Finset (Fin c) := ⟨flip K,flip K,flip_back K,flip_back K⟩
  rw [Finset.card_filter,Finset.card_filter]
  have tr := Fintype.sum_equiv e (fun X => if k < ways a ((r : Int) - (flip K X).card) then 1 else 0)
    (fun X => if k < ways a ((r : Int) - X.card) then 1 else 0) (fun _ => rfl)
  rw [tr,byCard c (fun z => if k < ways a ((r : Int) - z) then 1 else 0),
    byCard c (fun z => if k < ways a (((a/2 : Nat) : Int) + z - ((c/2 : Nat) : Int)) then 1 else 0)]
  simpa [mul_ite] using slice_cmp a c r k
abbrev Edges {m : Nat} (c : Nat) (a : Fin m → Nat) := Sum (Fin c) ((j : Fin m) × Fin (a j))

def coreSet {m c : Nat} {a : Fin m → Nat} (X : Finset (Edges c a)) :=
  Finset.univ.filter (fun i => Sum.inl i ∈ X)

def part {m c : Nat} {a : Fin m → Nat} (X : Finset (Edges c a)) (j : Fin m) :=
  Finset.univ.filter (fun i => Sum.inr (Sigma.mk j i) ∈ X)

noncomputable def assemble {m c : Nat} {a : Fin m → Nat} (C : Finset (Fin c)) (Y : ∀ j, Finset (Fin (a j))) : Finset (Edges c a) := by
  classical
  exact Finset.univ.filter (Sum.elim (· ∈ C) (fun p => p.2 ∈ Y p.1) : Edges c a → Prop)

theorem core_assemble {m c : Nat} {a : Fin m → Nat} (C : Finset (Fin c)) (Y : ∀ j, Finset (Fin (a j))) :
    coreSet (assemble C Y) = C := by ext; simp [coreSet,assemble]

theorem part_assemble {m c : Nat} {a : Fin m → Nat} (C : Finset (Fin c)) (Y : ∀ j, Finset (Fin (a j))) (j) :
    part (assemble C Y) j = Y j := by ext; simp [part,assemble]

theorem blocks_ext {m c : Nat} {a : Fin m → Nat} {X Y : Finset (Edges c a)}
    (h : coreSet X = coreSet Y) (p : ∀ j, part X j = part Y j) : X = Y := by
  ext e
  cases e with
  | inl i => simpa [coreSet] using Finset.ext_iff.mp h i
  | inr z => simpa [part] using Finset.ext_iff.mp (p z.1) z.2

theorem block_sum {m c : Nat} {a : Fin m → Nat} {G : Type} [AddCommMonoid G]
    (X : Finset (Edges c a)) (f : Edges c a → G) :
    ∑ e ∈ X, f e = ∑ i ∈ coreSet X, f (.inl i) + ∑ j, ∑ i ∈ part X j, f (.inr ⟨j,i⟩) := by
  rw [expanded,Fintype.sum_sum_type,Fintype.sum_sigma]
  simp only [coreSet,part,Finset.sum_filter]

def checkSet {m c : Nat} (a : Fin m → Nat) (j : Fin m) (e : Edges c a) :=
  Sum.elim (fun _ => True) (fun p => p.1 = j) e

theorem count_check {m c : Nat} {a : Fin m → Nat} (X : Finset (Edges c a)) (j : Fin m)
    [D : DecidablePred (checkSet (c := c) a j)] :
    (X.filter (checkSet a j)).card = (coreSet X).card + (part X j).card := by
  classical
  rw [Finset.card_filter,block_sum]
  have l (i : Fin c) : (if checkSet a j (.inl i) then 1 else 0) = 1 :=
    ite_eq_left (by trivial)
  have rr (k : Fin m) (i : Fin (a k)) :
      (if checkSet (c := c) a j (.inr ⟨k,i⟩) then 1 else 0) = if k = j then 1 else 0 := by
    by_cases h : k = j
    · rw [ite_eq_left h,ite_eq_left (show checkSet (c := c) a j (.inr ⟨k,i⟩) from h)]
    · rw [ite_eq_right h,ite_eq_right (show ¬ checkSet (c := c) a j (.inr ⟨k,i⟩) from h)]
  simp_rw [l,rr]
  simp [Finset.sum_ite_irrel]

noncomputable def support {m c : Nat} (a : Fin m → Nat) (j : Fin m) : Finset (Edges c a) := by
  classical
  exact Finset.univ.filter (checkSet a j)

theorem in_support {m c : Nat} {a : Fin m → Nat} (X : Finset (Edges c a)) (j : Fin m) :
    (X ∩ support a j).card = (coreSet X).card + (part X j).card := by
  classical
  rw [← count_check X j]
  congr 1; ext; simp [support]

theorem block_dist {m c : Nat} {a : Fin m → Nat} (X K : Finset (Edges c a)) (j : Fin m)
    (sub : K ⊆ support a j) :
    (((X ∩ support a j) \ K) ∪ (K \ X)).card =
    (flip (coreSet K) (coreSet X)).card + (flip (part K j) (part X j)).card := by
  classical
  let Y := ((X ∩ support a j) \ K) ∪ (K \ X)
  have inc : Y ⊆ support a j := by
    intro i hi
    rcases Finset.mem_union.mp hi with h | h
    · exact (Finset.mem_inter.mp (Finset.mem_sdiff.mp h).1).2
    · exact sub (Finset.mem_sdiff.mp h).1
  have co : coreSet Y = flip (coreSet K) (coreSet X) := by
    ext i
    by_cases h : Sum.inl i ∈ X <;> simp [Y,coreSet,flip,support,checkSet,h]
  have pr : part Y j = flip (part K j) (part X j) := by
    ext i
    by_cases h : Sum.inr (Sigma.mk j i) ∈ X <;> simp [Y,part,flip,support,checkSet,h]
  change Y.card = _
  rw [← co, ← pr,← in_support,Finset.inter_eq_left.mpr inc]

abbrev CountSet (n : Nat) (z : Int) := {X : Finset (Fin n) // (X.card : Int) = z}

theorem count_choices (n : Nat) (z : Int) : Fintype.card (CountSet n z) = ways n z := by
  classical
  rw [Fintype.card_subtype]
  by_cases h : z < 0
  · rw [ways,ite_eq_left h]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro X hx
    have eq := (Finset.mem_filter.mp hx).2
    omega
  · have eq : Finset.univ.filter (fun X : Finset (Fin n) => (X.card : Int) = z) = Finset.univ.powersetCard z.toNat := by
      ext X
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_powersetCard,Finset.subset_univ]
      omega
    rw [ways,ite_eq_right h,eq,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]

abbrev Choices {m : Nat} (c : Nat) (a : Fin m → Nat) (f : Fin m → Finset (Fin c) → Int) :=
  (C : Finset (Fin c)) × ((j : Fin m) → CountSet (a j) (f j C))

theorem choices_size {m c : Nat} (a : Fin m → Nat) (f : Fin m → Finset (Fin c) → Int) :
    Fintype.card (Choices c a f) = ∑ C, ∏ j, ways (a j) (f j C) := by
  simp only [Choices,Fintype.card_sigma,Fintype.card_pi,count_choices]

def center {m : Nat} (c : Nat) (a : Fin m → Nat) (j : Fin m) (C : Finset (Fin c)) : Int :=
  ((a j / 2 : Nat) : Int) + C.card - ((c/2 : Nat) : Int)

def peak {m : Nat} (c : Nat) (a : Fin m → Nat) :=
  ∑ u ∈ Finset.range (c+1), c.choose u * ∏ j, ways (a j) (((a j / 2 : Nat) : Int) + u - ((c/2 : Nat) : Int))

theorem center_count {m c : Nat} (a : Fin m → Nat) :
    ∑ C, ∏ j, ways (a j) (center c a j C) = peak c a := by
  unfold center peak
  rw [byCard c (fun u => ∏ j, ways (a j) (((a j / 2 : Nat) : Int) + u - ((c/2 : Nat) : Int)))]
  exact Fin.sum_univ_eq_sum_range (fun u => c.choose u * ∏ j, ways (a j) (((a j / 2 : Nat) : Int) + u - ((c/2 : Nat) : Int))) (c+1)

theorem upper22 {m c : Nat} (a : Fin m → Nat) (v h : Nat) (R : Finset (Finset (Edges c a)))
    (model : repr v h false R) (sound : ∀ X ∈ R, ∀ j, ((coreSet X).card + (part X j).card) % 2 = 0) :
    R.card ≤ peak c a := by
  classical
  have pres : presentation (Edges c a) (· ∈ R) := by
    obtain ⟨s,t,u,w,_,eq⟩ := model
    exact ⟨v,h,s,t,u,w,eq⟩
  have lay (j : Fin m) := get_layer _ pres (support a j) (by
    intro X Y hx hy; rw [in_support,in_support,sound X hx j,sound Y hy j])
  choose K sub r _ hr using lay
  let f := fun j (C : Finset (Fin c)) => (r j : Int) - (flip (coreSet (K j)) C).card
  let encode := fun X : ↥R => (⟨coreSet X.val, fun j => ⟨flip (part (K j) j) (part X.val j),by
    have hh := hr j X.val X.prop
    rw [block_dist _ _ _ (sub j)] at hh
    dsimp [f]; omega⟩⟩ : Choices c a f)
  have inj : Function.Injective encode := by
    intro X Y hh
    apply Subtype.ext
    apply blocks_ext (congrArg Sigma.fst hh)
    intro j
    have h := congrArg (fun z : Choices c a f => (z.2 j).val) hh
    simpa [encode,flip_back] using congrArg (flip (part (K j) j)) h
  have le := Fintype.card_le_of_injective encode inj
  rw [Fintype.card_coe,choices_size] at le
  apply le.trans
  rw [← center_count]
  apply prod_bound (fun C => orderKey ((C.card : Int) - ((c/2 : Nat) : Int)))
  · intro j X Y ord
    have eq (Z : Finset (Fin c)) : ways (a j) (center c a j Z) =
        profile (a j) (orderKey ((Z.card : Int) - ((c/2 : Nat) : Int))) := by
      rw [centered]; unfold center; congr 2; abel
    rw [eq,eq]
    exact prof_mono _ ord
  · intro j k
    exact slice_dist (a j) c (r j) k (coreSet (K j))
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

theorem core_flip {m c : Nat} {a : Fin m → Nat} (Z X : Finset (Edges c a)) :
    coreSet (flip Z X) = flip (coreSet Z) (coreSet X) := by
  ext; simp [coreSet,flip]

theorem part_flip {m c : Nat} {a : Fin m → Nat} (Z X : Finset (Edges c a)) (j : Fin m) :
    part (flip Z X) j = flip (part Z j) (part X j) := by
  ext; simp [part,flip]

theorem choices_ext {m c : Nat} {a : Fin m → Nat} {f : Fin m → Finset (Fin c) → Int}
    {x y : Choices c a f} (h : x.1 = y.1) (p : ∀ j, (x.2 j).val = (y.2 j).val) : x = y := by
  obtain ⟨C,x⟩ := x
  obtain ⟨D,y⟩ := y
  dsimp at h
  subst D
  congr 1
  funext j
  exact Subtype.ext (p j)

def groupIdx {m c : Nat} {a : Fin m → Nat} : Edges c a → Fin (m+1) :=
  Sum.elim (fun _ => 0) (fun p => p.1.succ)

def groupCount {m c : Nat} {a : Fin m → Nat} (X : Finset (Edges c a)) (k : Fin (m+1)) :=
  (X.filter (fun e => groupIdx e = k)).card

theorem count_zero {m c : Nat} {a : Fin m → Nat} (X : Finset (Edges c a)) : groupCount X 0 = (coreSet X).card := by
  rw [groupCount,Finset.card_filter,block_sum]
  simp [groupIdx]

theorem count_succ {m c : Nat} {a : Fin m → Nat} (X : Finset (Edges c a)) (j : Fin m) :
    groupCount X j.succ = (part X j).card := by
  rw [groupCount,Finset.card_filter,block_sum]
  simp [groupIdx,Finset.sum_ite_irrel,Ne.symm (Fin.succ_ne_zero j)]

theorem cycle_bal {m c : Nat} {a : Fin m → Nat} (Z X : Finset (Edges c a))
    (hc : (coreSet Z).card = c/2) (ha : ∀ j, (part Z j).card = a j / 2) :
    let s : Edges c a → Fin (m+1) := groupIdx
    let t := fun e => s e + 1
    net (rev Z s t) (rev Z t s) X = 0 ↔
      ∀ j, ((part (flip Z X) j).card : Int) = center c a j (coreSet (flip Z X)) := by
  classical
  intro s t
  let d := fun k => (groupCount (flip Z X) k : Int) - (groupCount Z k : Int)
  have revval (k) : net s t (flip Z X) k = net s t Z k + net (rev Z s t) (rev Z t s) X k := by
    unfold net
    rw [sum_flip]
    congr 1
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : e ∈ Z <;> simp [arc,rev,sign,h]
  have node (Y : Finset (Edges c a)) (k : Fin (m+1)) :
      net s t Y (k+1) = (groupCount Y (k+1) : Int) - (groupCount Y k : Int) := by
    rw [net_val]
    simp [groupCount,t,s]
  have diff (k) : net (rev Z s t) (rev Z t s) X (k+1) = d (k+1) - d k := by
    have hh := revval (k+1)
    rw [node,node] at hh
    unfold d
    omega
  have all : net (rev Z s t) (rev Z t s) X = 0 ↔ ∀ k, d k = d 0 := by
    constructor
    · intro h k
      induction k using Fin.induction with
      | zero => rfl
      | succ i ih =>
        have hh := diff i.castSucc
        rw [h] at hh
        have eq : i.castSucc + 1 = i.succ := by
          apply Fin.ext
          change (i.val + 1 % (m+1)) % (m+1) = i.val + 1
          rw [Nat.add_mod_mod,Nat.mod_eq_of_lt (by omega)]
        rw [eq,ih] at hh
        change (0 : Int) = _ at hh
        omega
    · intro h
      funext k
      obtain ⟨j,rfl⟩ := (Equiv.addRight (1 : Fin (m+1))).surjective k
      change net _ _ _ (j+1) = 0
      rw [diff,h (j+1),h j,sub_self]
  rw [all]
  have eq (j : Fin m) : d j.succ = d 0 ↔ ((part (flip Z X) j).card : Int) = center c a j (coreSet (flip Z X)) := by
    simp only [d,count_succ,count_zero,hc,ha,center]
    omega
  constructor
  · exact fun h j => (eq j).mp (h j.succ)
  · intro h k
    exact Fin.cases rfl (fun j => (eq j).mpr (h j)) k

theorem lower22 {m c : Nat} (a : Fin m → Nat) :
    ∃ R : Finset (Finset (Edges c a)), repr (m+1) 0 true R ∧
      (∀ X ∈ R, ∀ j, ((coreSet X).card + (part X j).card) % 2 = 0) ∧ R.card = peak c a := by
  classical
  have middle (n : Nat) : ∃ K : Finset (Fin n), K.card = n/2 := by
    obtain ⟨K,_,hk⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n))) (n := n/2) (by simpa using Nat.div_le_self n 2)
    exact ⟨K,hk⟩
  obtain ⟨C,hc⟩ := middle c
  choose K hK using fun j => middle (a j)
  let Z := assemble C K
  have co : (coreSet Z).card = c/2 := by simpa [Z,core_assemble] using hc
  have pr j : (part Z j).card = a j/2 := by simpa [Z,part_assemble] using hK j
  let s : Edges c a → Fin (m+1) := groupIdx
  let t := fun e => s e + 1
  let R := Finset.univ.filter (fun X => net (rev Z s t) (rev Z t s) X = 0)
  have mem (X : Finset (Edges c a)) : X ∈ R ↔ ∀ j, ((part (flip Z X) j).card : Int) = center c a j (coreSet (flip Z X)) := by
    simp only [R,Finset.mem_filter,Finset.mem_univ,true_and]
    exact cycle_bal Z X co pr
  refine ⟨R,?_,?_,?_⟩
  · obtain ⟨s',t',eq⟩ := flat_net (m+1) (rev Z s t) (rev Z t s) 0
    exact ⟨s',t',0,fun _ => 0,by simp,fun X => by simpa [R] using eq X⟩
  · intro X hx j
    have h := (mem X).mp hx j
    have h1 := flip_par (coreSet Z) (coreSet X)
    have h2 := flip_par (part Z j) (part X j)
    rw [← core_flip,co] at h1
    rw [← part_flip,pr] at h2
    unfold center at h
    omega
  · let encode := fun X : ↥R => (⟨coreSet (flip Z X.val),fun j => ⟨part (flip Z X.val) j,(mem _).mp X.prop j⟩⟩ : Choices c a (center c a))
    have inj : Function.Injective encode := by
      intro X Y h
      have eq := blocks_ext (congrArg Sigma.fst h) (fun j => congrArg (fun z : Choices c a (center c a) => (z.2 j).val) h)
      apply Subtype.ext
      simpa [flip_back] using congrArg (flip Z) eq
    have sur : Function.Surjective encode := by
      intro z
      let Y := assemble z.1 (fun j => (z.2 j).val)
      have hx : flip Z Y ∈ R := by
        rw [mem,flip_back]
        intro j
        simpa [Y,part_assemble,core_assemble] using (z.2 j).prop
      refine ⟨⟨_,hx⟩,choices_ext ?_ ?_⟩
      · simp [encode,flip_back,Y,core_assemble]
      · intro j; simp [encode,flip_back,Y,part_assemble]
    rw [← center_count,← choices_size,← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.ofBijective encode ⟨inj,sur⟩)

end PEqualNP.Outside.L_lib_2822_aux

theorem PEqualNP.Outside.L_lib_2822 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (m c : Nat) (a : Fin m → Nat),
  let ways := fun (t : Nat) (z : Int) => if z < 0 then 0 else Nat.choose t z.toNat
  let peak := ∑ u ∈ Finset.range (c + 1), Nat.choose c u *
    ∏ j : Fin m, ways (a j) (((a j / 2 : Nat) : Int) + (u : Int) - ((c / 2 : Nat) : Int))
  let I := Sum (Fin c) ((j : Fin m) × Fin (a j))
  let legal := fun (X : Finset I) => ∀ j : Fin m,
    (X.filter (fun e => Sum.elim (fun _ => True) (fun p => p.1 = j) e)).card % 2 = 0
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
  (∀ v h R, model v h false R → (∀ X ∈ R, legal X) → R.card ≤ peak) ∧
    ∃ R, model (m + 1) 0 true R ∧ (∀ X ∈ R, legal X) ∧ R.card = peak := by
  classical
  intro m c a ways peak I legal model
  have mr (v h flat R) : model v h flat R ↔ PEqualNP.Outside.L_lib_2822_aux.repr v h flat R := by
    dsimp only [model,PEqualNP.Outside.L_lib_2822_aux.repr]
    simp only [PEqualNP.Outside.L_lib_2822_aux.model_best,PEqualNP.Outside.L_lib_2822_aux.obs,and_assoc]
    congr!
  have legalEq (X : Finset I) : legal X ↔ ∀ j, ((PEqualNP.Outside.L_lib_2822_aux.coreSet X).card + (PEqualNP.Outside.L_lib_2822_aux.part X j).card) % 2 = 0 := by
    apply forall_congr'
    intro j
    have eq := @PEqualNP.Outside.L_lib_2822_aux.count_check m c a X j (fun _ => Classical.propDecidable _)
    rw [← eq]
    rfl
  have peakEq : peak = PEqualNP.Outside.L_lib_2822_aux.peak c a := by
    dsimp only [peak,ways,PEqualNP.Outside.L_lib_2822_aux.peak,PEqualNP.Outside.L_lib_2822_aux.ways]
    congr!
  rw [peakEq]
  constructor
  · intro v h R hm hs
    exact PEqualNP.Outside.L_lib_2822_aux.upper22 a v h R ((mr _ _ _ _).mp hm) (fun X hx => (legalEq X).mp (hs X hx))
  · obtain ⟨R,hm,hs,eq⟩ := PEqualNP.Outside.L_lib_2822_aux.lower22 (c := c) a
    exact ⟨R,(mr _ _ _ _).mpr hm,fun X hx => (legalEq X).mpr (hs X hx),eq⟩
