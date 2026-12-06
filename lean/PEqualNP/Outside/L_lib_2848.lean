import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2848_aux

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

def active (R : Finset (Finset I)) := Finset.univ.filter (fun i => ∃ X ∈ R, ∃ Y ∈ R, i ∈ X ∧ i ∉ Y)

noncomputable def fiber {G : Type} [DecidableEq G] (H p : I → G) [Add G] (Z : Finset I) : Finset (Finset I) := by
  classical
  exact Finset.univ.filter (fun X => net p (fun i => p i + H i) X = net p (fun i => p i + H i) Z)

theorem embed_flow {G : Type} [AddCommGroup G] [DecidableEq G] (H : I → G) (b : G) (v h : Nat)
    (R : Finset (Finset I)) (hr : repr v h false R) (sound : ∀ X ∈ R, ∑ i ∈ X, H i = b)
    (Z : Finset I) (hz : Z ∈ R) :
    ∃ p : I → G, R ⊆ fiber H p Z ∧ ((active R).image p ∪ (active R).image (fun i => p i + H i)).card ≤ v := by
  classical
  obtain ⟨s,t,u,w,_,rep⟩ := hr
  obtain ⟨F,hf,rfl⟩ := (rep Z).mp hz
  obtain ⟨g,hg⟩ := opt_potential s t u w (Sum.elim H (fun _ => 0)) F hf (by
    intro D hd
    rw [obs_sum,obs_sum,sound _ hz,sound _ ((rep _).mpr ⟨D,hd,rfl⟩)])
  let p := fun i : I => g (s (.inl i))
  refine ⟨p,?_,?_⟩
  · intro X hx
    obtain ⟨D,hd,rfl⟩ := (rep X).mp hx
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    funext j
    have hh := conserve s t F D (hd.1.trans hf.1.symm) (fun v => tick (g v) j)
      (Sum.elim (fun i => tick (p i + H i) j - tick (p i) j) (fun _ => 0)) (by
        intro e he
        rw [hg D hd e he]
        cases e <;> simp [p])
    rw [obs_sum,obs_sum,Finset.sum_sub_distrib,Finset.sum_sub_distrib] at hh
    simp only [net,arc,Finset.sum_sub_distrib]
    omega
  · have sub : (active R).image p ∪ (active R).image (fun i => p i + H i) ⊆ Finset.univ.image g := by
      intro x hx
      rcases Finset.mem_union.mp hx with hl | hr
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hl
        exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩
      · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hr
        obtain ⟨X,hX,Y,hY,hx,hy⟩ := (Finset.mem_filter.mp hi).2
        obtain ⟨D,hd,rfl⟩ := (rep X).mp hX
        obtain ⟨B,hb,rfl⟩ := (rep Y).mp hY
        simp only [obs,Finset.mem_filter,Finset.mem_univ,true_and] at hx hy
        refine Finset.mem_image.mpr ⟨t (.inl i),Finset.mem_univ _,?_⟩
        by_cases k : Sum.inl i ∈ F
        · exact hg B hb _ (by simp [flip,k,hy])
        · exact hg D hd _ (by simp [flip,k,hx])
    exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans_eq (by simp))

theorem realize_fiber {G : Type} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (H p : I → G) (Z : Finset I) (v : Nat) (hc : Fintype.card G = v) :
    repr v 0 true (fiber H p Z) ∧ ∀ Y ∈ fiber H p Z, ∑ i ∈ Y, H i = ∑ i ∈ Z, H i := by
  classical
  let t := fun i => p i + H i
  let e := Fintype.equivFinOfCardEq hc
  let s' := fun i => e (p i)
  let t' := fun i => e (t i)
  have eq (X : Finset I) (j : G) : net s' t' X (e j) = net p t X j := by
    simp [net,arc,tick,s',t']
  obtain ⟨a,b,hr⟩ := flat_net v s' t' (net s' t' Z)
  constructor
  · refine ⟨a,b,net s' t' Z,fun _ => 0,by simp,?_⟩
    intro X
    rw [← hr]
    simp only [fiber,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · intro h
      ext j
      obtain ⟨k,rfl⟩ := e.surjective j
      rw [eq,eq]
      exact congrFun h k
    · intro h
      ext j
      simpa only [eq] using congrFun h (e j)
  · intro Y hy
    exact conserve p t Z Y (by simpa only [fiber,Finset.mem_filter,Finset.mem_univ,true_and] using hy) id H (by simp [t])

theorem vcard (r : Nat) : Fintype.card (Fin r → ZMod 2) = 2^r := by simp [ZMod.card]

abbrev Labels (r : Nat) := Fin r → ZMod 2

theorem twice {r} (x : Labels r) : x + x = 0 := by
  ext i
  change x i + x i = 0
  generalize x i = z
  fin_cases z <;> decide

def weight {r} (e : Labels r × Labels r) := e.1 + e.2

def config (r b : Nat) := ∃ v h : Nat, ∃ R : Finset (Finset (Labels r × Labels r)),
  v ≤ b ∧ repr v h false R ∧ ∅ ∈ R ∧
    (∀ x y : Labels r, ({(x,y),(y,x)} : Finset _) ∈ R) ∧
    (∀ x y : Labels r, x ≠ 0 → y ≠ 0 → x ≠ y → ({(0,x),(x,y),(y,0)} : Finset _) ∈ R) ∧
    ∀ X ∈ R, ∑ e ∈ X, weight e = 0

theorem build_config (r : Nat) : config r (2^r) := by
  classical
  let p := fun e : Labels r × Labels r => e.1
  let R := fiber weight p ∅
  obtain ⟨model,sound⟩ := realize_fiber weight p (∅ : Finset (Labels r × Labels r)) _ (vcard r)
  have eq (e : Labels r × Labels r) : p e + weight e = e.2 := by
    simp [p,weight,← add_assoc,twice]
  have mem (X : Finset (Labels r × Labels r)) :
      X ∈ R ↔ ∀ j, ∑ e ∈ X, (tick e.1 j - tick e.2 j) = 0 := by
    simp [R,fiber,net,arc,eq,p,funext_iff]
  obtain ⟨s,t,u,w,_,hm⟩ := model
  refine ⟨_,0,R,le_rfl,⟨s,t,u,w,by simp,hm⟩,(mem _).mpr (by simp),?_,?_,fun X h => by simpa using sound X h⟩
  · intro x y
    apply (mem _).mpr
    intro j
    by_cases h : x = y
    · subst y; simp
    · simp [h,Prod.mk.injEq]; abel
  · intro x y hx hy hxy
    apply (mem _).mpr
    intro j
    simp [hx,hy,Ne.symm hx,Ne.symm hy,Prod.mk.injEq,hxy]
    abel

theorem rook {A G : Type} (P : A → Prop) (a b : A → G)
    (h : ∀ x, P x → ∀ y, P y → a x = a y ∨ b x = b y) :
    (∀ x, P x → ∀ y, P y → a x = a y) ∨ (∀ x, P x → ∀ y, P y → b x = b y) := by
  classical
  by_cases all : ∀ x, P x → ∀ y, P y → a x = a y
  · exact Or.inl all
  push Not at all
  obtain ⟨x,hx,y,hy,hxy⟩ := all
  have be := (h x hx y hy).resolve_left hxy
  have any z (hz : P z) : b z = b x := by
    by_cases e : a z = a x
    · exact ((h z hz y hy).resolve_left (fun he => hxy (e.symm.trans he))).trans be.symm
    · exact (h z hz x hx).resolve_left e
  exact Or.inr fun z hz w hw => (any _ hz).trans (any _ hw).symm

theorem config_bound {r b : Nat} (h : config r b) : 2^r ≤ b := by
  classical
  obtain ⟨v,k,R,le,model,empty,digon,tri,sound⟩ := h
  obtain ⟨p,hp,small⟩ := embed_flow weight 0 v k R model sound ∅ empty
  let t := fun e => p e + weight e
  let S := (active R).image p ∪ (active R).image t
  have act (e : Labels r × Labels r) : e ∈ active R := by
    obtain ⟨x,y⟩ := e
    simp only [active,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨_,digon x y,∅,empty,by simp,by simp⟩
  let a := fun x : Labels r => p (0,x)
  let z := fun x => a x + x
  have am x : a x ∈ S := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,act (0,x),rfl⟩)
  have ez x : t (0,x) = z x := by simp [t,z,a,weight]
  have zm x : z x ∈ S := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,act (0,x),ez x⟩)
  have tel (X : Finset _) (hx : X ∈ R) (f : Labels r → Int) :
      ∑ e ∈ X, (f (t e) - f (p e)) = 0 := by
    have hn : net p t X = net p t ∅ := by simpa only [fiber,Finset.mem_filter,Finset.mem_univ,true_and] using hp hx
    have hh := conserve p t ∅ X hn f (fun e => f (t e) - f (p e)) (by simp)
    simpa using hh
  have common := rook (fun x : Labels r => x ≠ 0) a z (by
    intro x hx y hy
    by_cases eq : x = y
    · exact Or.inl (congrArg a eq)
    by_contra! nh
    have nx : z x ≠ a x := by simpa [z] using hx
    have ny : a y ≠ z y := by simpa [z,eq_comm] using hy
    let f := fun w : Labels r => if w = a x ∨ w = z y then (1 : Int) else 0
    have h1 := tel _ (tri x y hx hy eq) f
    have h2 := tel _ (digon 0 y) f
    simp only [Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
      Ne.symm hx,Ne.symm hy,hx,hy,eq,and_false,or_self,not_false_eq_true,
      Finset.sum_singleton] at h1 h2
    have sy : p (0,y) = a y := rfl
    have sx : p (0,x) = a x := rfl
    rw [ez,sx] at h1
    rw [ez,sy] at h2
    have ax : f (a x) = 1 := by simp [f]
    have zy : f (z y) = 1 := by simp [f]
    have zx : f (z x) = 0 := by simp [f,nx,nh.2]
    have ay : f (a y) = 0 := by simp [f,ny,Ne.symm nh.1]
    rw [ax,zx] at h1
    rw [zy,ay] at h2
    have lo (w) : 0 ≤ f w := by dsimp [f]; split <;> decide
    have hi (w) : f w ≤ 1 := by dsimp [f]; split <;> decide
    have := hi (t (x,y))
    have := lo (p (x,y))
    omega)
  have full : (Finset.univ : Finset (Labels r)) ⊆ S := by
    intro w _
    by_cases ex : ∃ x : Labels r, x ≠ 0
    · obtain ⟨x,hx⟩ := ex
      rcases common with first | last
      · let d := w - a x
        by_cases hd : d = 0
        · exact (sub_eq_zero.mp hd) ▸ am x
        · have h := zm d
          simpa [z,first d hd x hx,d] using h
      · let d := w - z x
        by_cases hd : d = 0
        · exact (sub_eq_zero.mp hd) ▸ zm x
        · have hh := last d hd x hx
          change a d + d = z x at hh
          have := congrArg (· + d) hh
          rw [add_assoc,twice,add_zero] at this
          have hh' := am d
          rw [this] at hh'
          simpa [d] using hh'
    · push Not at ex
      rw [show w = a 0 from (ex w).trans (ex _).symm]
      exact am 0
  exact (by simpa [vcard,Labels] using Finset.card_le_card full : 2^r ≤ S.card) |>.trans (small.trans le)

end PEqualNP.Outside.L_lib_2848_aux

theorem PEqualNP.Outside.L_lib_2848 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ r : Nat, let V := Fin r → ZMod 2
  let I := V × V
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
  let fits := fun (b : Nat) => ∃ v h : Nat, ∃ R : Finset (Finset I),
    v ≤ b ∧ model v h false R ∧ ∅ ∈ R ∧
    (∀ x y : V, ({(x,y), (y,x)} : Finset I) ∈ R) ∧
    (∀ x y : V, x ≠ 0 → y ≠ 0 → x ≠ y → ({(0,x), (x,y), (y,0)} : Finset I) ∈ R) ∧
    (∀ X ∈ R, (∑ e ∈ X, (e.1 + e.2)) = (0 : V))
  ∀ b : Nat, fits b ↔ 2 ^ r ≤ b := by
  classical
  intro r V I model fits b
  have fe (d : Nat) : fits d ↔ PEqualNP.Outside.L_lib_2848_aux.config r d := by
    dsimp only [fits,model,V,I,PEqualNP.Outside.L_lib_2848_aux.config,PEqualNP.Outside.L_lib_2848_aux.repr,PEqualNP.Outside.L_lib_2848_aux.Labels,PEqualNP.Outside.L_lib_2848_aux.weight]
    simp only [PEqualNP.Outside.L_lib_2848_aux.model_best,PEqualNP.Outside.L_lib_2848_aux.obs,and_assoc]
    congr!
  rw [fe]
  refine ⟨PEqualNP.Outside.L_lib_2848_aux.config_bound,?_⟩
  intro le
  obtain ⟨v,h,R,hv,rest⟩ := PEqualNP.Outside.L_lib_2848_aux.build_config r
  exact ⟨v,h,R,hv.trans le,rest⟩
