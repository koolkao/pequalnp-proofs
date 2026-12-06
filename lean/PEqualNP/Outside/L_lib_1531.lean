import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1531_aux

abbrev W (m : Nat) (v : Bool) := (Fin (if v then 1 else 0) → Bool) × ((Fin m → Bool) × (Fin m → Bool))

def good {m v} (A : Finset (Fin m)) (x : W m v) := ∃ t : Bool,
  (∀ u, x.1 u = t) ∧ ∀ i, xor (x.2.1 i) (x.2.2 i) = xor t (decide (i ∈ A))

def mix {m v} (op : Bool → Bool → Bool) (x y : W m v) : W m v :=
  ((fun u => op (x.1 u) (y.1 u)), (fun i => op (x.2.1 i) (y.2.1 i)),
   (fun i => op (x.2.2 i) (y.2.2 i)))

def cover {m v} (A : Finset (Fin m)) (s : Bool) (r : Nat) := ∃ F : Fin r → Finset (W m v),
  (∀ x, good A x ↔ ∃ j, x ∈ F j) ∧
  (∀ j, ∀ x ∈ F j, ∀ y ∈ F j, mix (· && ·) x y ∈ F j ∧ mix (· || ·) x y ∈ F j) ∧
  (s = true → ∀ j k, j ≠ k → Disjoint (F j) (F k))

theorem build {m v s r} {A : Finset (Fin m)} {ι : Type} [Fintype ι]
    (F : ι → Finset (W m v)) (cov : ∀ x, good A x ↔ ∃ j, x ∈ F j)
    (cl : ∀ j, ∀ x ∈ F j, ∀ y ∈ F j, mix (· && ·) x y ∈ F j ∧ mix (· || ·) x y ∈ F j)
    (sep : s = true → ∀ j k, j ≠ k → Disjoint (F j) (F k)) (hr : Fintype.card ι ≤ r) :
    cover (v := v) A s r := by
  classical
  let e : ι ↪ Fin r := (Fintype.equivFin ι).toEmbedding.trans (Fin.castLEEmb hr)
  let G (j : Fin r) := if h : ∃ i, e i = j then F h.choose else ∅
  have atE (i : ι) : G (e i) = F i := by
    dsimp [G]
    split <;> rename_i h
    · rw [e.injective h.choose_spec]
    · exact (h ⟨i,rfl⟩).elim
  have mem {x j} (hx : x ∈ G j) : ∃ i, e i = j ∧ x ∈ F i := by
    dsimp [G] at hx
    split at hx <;> rename_i h
    · exact ⟨_, h.choose_spec, hx⟩
    · simp at hx
  refine ⟨G, fun x => ⟨fun h => ?_, fun ⟨j,h⟩ => ?_⟩, ?_, ?_⟩
  · obtain ⟨i,hi⟩ := (cov x).mp h
    exact ⟨e i,atE i ▸ hi⟩
  · obtain ⟨i,_,hi⟩ := mem h
    exact (cov x).mpr ⟨i,hi⟩
  · intro j x hx y hy
    obtain ⟨i,rfl,hi⟩ := mem hx
    rw [atE] at hy ⊢
    exact cl i x hi y hy
  · intro hs j k hj
    refine Finset.disjoint_left.mpr fun {x} hx hy => ?_
    obtain ⟨i,rfl,hi⟩ := mem hx
    obtain ⟨i',rfl,hi'⟩ := mem hy
    exact Finset.disjoint_left.mp (sep hs i i' (fun he => hj (congrArg e he))) hi hi'

def active {m} (A : Finset (Fin m)) (t : Bool) := if t then Aᶜ else A

theorem act {m} (A : Finset (Fin m)) (t : Bool) (i : Fin m) :
    decide (i ∈ active A t) = xor t (decide (i ∈ A)) := by
  cases t <;> by_cases h : i ∈ A <;> simp [active,h]

def row {m v} (A : Finset (Fin m)) (t : Bool) (f : Fin m → Bool) : W m v :=
  (fun _ => t, f, fun i => xor (f i) (decide (i ∈ active A t)))

theorem good_iff {m v} (A : Finset (Fin m)) (x : W m v) :
    good A x ↔ ∃ t, x = row A t x.2.1 := by
  constructor
  · rintro ⟨t,h,hy⟩
    refine ⟨t,Prod.ext (funext h) (Prod.ext rfl (funext fun i => ?_))⟩
    have hh := hy i
    change x.2.2 i = xor (x.2.1 i) (decide (i ∈ active A t))
    rw [act, ← hh]
    cases x.2.1 i <;> cases x.2.2 i <;> rfl
  · rintro ⟨t,h⟩
    nth_rewrite 1 [h]
    refine ⟨t, fun _ => rfl, fun i => ?_⟩
    simp [row,act]

def block {m v} (A : Finset (Fin m)) (t : Bool) (g : ↥(active A t) → Bool)
    (x : W m v) := x = row A t x.2.1 ∧ ∀ i : ↥(active A t), x.2.1 i = g i

theorem block_closed {m v} (A : Finset (Fin m)) (t : Bool) (g : ↥(active A t) → Bool)
    (op : Bool → Bool → Bool) (hop : ∀ b, op b b = b) {x y : W m v}
    (hx : block A t g x) (hy : block A t g y) : block A t g (mix op x y) := by
  obtain ⟨ex,fx⟩ := hx
  obtain ⟨ey,fy⟩ := hy
  constructor
  · refine Prod.ext (funext fun i => ?_) (Prod.ext rfl (funext fun i => ?_))
    · change op (x.1 i) (y.1 i) = t
      rw [congrArg (fun z : W m v => z.1 i) ex, congrArg (fun z : W m v => z.1 i) ey]
      exact hop t
    · have h1 := congrArg (fun z : W m v => z.2.2 i) ex
      have h2 := congrArg (fun z : W m v => z.2.2 i) ey
      change op (x.2.2 i) (y.2.2 i) = xor (op (x.2.1 i) (y.2.1 i)) _
      rw [h1,h2]
      by_cases hi : i ∈ active A t
      · have a := fx ⟨i,hi⟩
        have b := fy ⟨i,hi⟩
        simp only [row,hi,decide_true] at *
        rw [a,b,hop,hop]
      · simp [row,hi]
  · intro i
    change op (x.2.1 i) (y.2.1 i) = g i
    rw [fx i,fy i,hop]

theorem unique_tag {m v} (A : Finset (Fin m)) (hv : v = true ∨ 0 < m)
    {t u : Bool} {x : W m v} (hx : x = row A t x.2.1) (hy : x = row A u x.2.1) : t = u := by
  rcases hv with rfl | hn
  · exact congrArg (fun z : W m true => z.1 ⟨0,by decide⟩) (hx.symm.trans hy)
  · let i : Fin m := ⟨0,hn⟩
    have hh := congrArg (fun z : W m v => z.2.2 i) (hx.symm.trans hy)
    simp only [row,act] at hh
    exact Bool.xor_left_inj.mp (Bool.xor_right_inj.mp hh)

theorem split_upper {m v s r} (A : Finset (Fin m)) (hv : v = true ∨ 0 < m)
    (hr : 2^A.card + 2^(m-A.card) ≤ r) : cover (v := v) A s r := by
  classical
  let J := (t : Bool) × (↥(active A t) → Bool)
  let F (j : J) := Finset.univ.filter (block (v := v) A j.1 j.2)
  apply build F
  · intro x
    simp only [F,Finset.mem_filter,Finset.mem_univ,true_and]
    rw [good_iff]
    exact ⟨fun ⟨t,ht⟩ => ⟨⟨t,fun i => x.2.1 i⟩,ht,fun _ => rfl⟩,
      fun ⟨j,hj⟩ => ⟨j.1,hj.1⟩⟩
  · simp only [F,Finset.mem_filter,Finset.mem_univ,true_and]
    intro j x hx y hy
    exact ⟨block_closed A _ _ _ Bool.and_self hx hy, block_closed A _ _ _ Bool.or_self hx hy⟩
  · intro _ j k hj
    apply Finset.disjoint_left.mpr
    simp only [F,Finset.mem_filter,Finset.mem_univ,true_and]
    rintro x ⟨hx,fx⟩ ⟨hy,fy⟩
    obtain ⟨t,g⟩ := j
    obtain ⟨u,g'⟩ := k
    have hu : t = u := unique_tag A hv hx hy
    subst u
    exact hj (congrArg (Sigma.mk t) (funext fun i => (fx i).symm.trans (fy i)))
  · dsimp only [J]
    rw [Fintype.card_sigma, Fintype.sum_bool]
    simpa [active,Nat.add_comm] using hr

abbrev Key {m} (A : Finset (Fin m)) := (t : Bool) × (↥(active A t) → Bool)

def fill {m} {A : Finset (Fin m)} (v t : Bool) (g : ↥(active A t) → Bool) (i : Fin m) :=
  if h : i ∈ active A t then g ⟨i,h⟩ else v && !t

def rep {m} (v : Bool) (A : Finset (Fin m)) (j : Key A) : W m v :=
  row A j.1 (fill v j.1 j.2)

theorem lower {m v s r} {A : Finset (Fin m)} {ι : Type} [Fintype ι]
    (f : ι → W m v) (hf : ∀ j, good A (f j))
    (incomp : ∀ i j, good A (mix (· && ·) (f i) (f j)) → i = j)
    (hc : cover (v := v) A s r) : Fintype.card ι ≤ r := by
  classical
  obtain ⟨F, hF, hcl, _⟩ := hc
  choose tag htag using fun j => (hF _).mp (hf j)
  rw [← Fintype.card_fin r]
  apply Fintype.card_le_of_injective tag
  intro i j hij
  apply incomp
  exact (hF _).mpr ⟨tag i, (hcl _ _ (htag i) _ (hij ▸ htag j)).1⟩

theorem cross_bad {m v} (A : Finset (Fin m)) (hn : 0 < m)
    (hc : v = true ∨ A.Nonempty ∧ Aᶜ.Nonempty)
    (f : ↥(active A false) → Bool) (g : ↥(active A true) → Bool) :
    ¬ good A (mix (· && ·) (rep v A ⟨false,f⟩) (rep v A ⟨true,g⟩)) := by
  rintro ⟨t,hv,h⟩
  have yes (i : Fin m) (hi : i ∈ A) : t = true := by
    have hh := h i
    simpa [mix,rep,row,fill,active,hi] using hh.symm
  have no (i : Fin m) (hi : i ∉ A) : t = v := by
    have hh := h i
    simp [mix,rep,row,fill,active,hi] at hh
    cases v <;> cases t <;> simp_all
  rcases hc with rfl | ⟨⟨i,hi⟩,⟨j,hj⟩⟩
  · have ht := hv ⟨0,by decide⟩
    change false = t at ht
    let i : Fin m := ⟨0,hn⟩
    by_cases hi : i ∈ A
    · simp_all [yes i hi]
    · simp_all [no i hi]
  · have ht := yes i hi
    cases v
    · have he := no j (Finset.mem_compl.mp hj)
      simp_all
    · have he := hv ⟨0,by decide⟩
      change false = t at he
      simp_all

theorem same_key {m v} (A : Finset (Fin m)) (t : Bool)
    (hc : v = true ∨ (active A t)ᶜ.Nonempty)
    (f g : ↥(active A t) → Bool)
    (hh : good A (mix (· && ·) (rep v A ⟨t,f⟩) (rep v A ⟨t,g⟩))) : f = g := by
  obtain ⟨u,hv,h⟩ := hh
  have he : u = t := by
    rcases hc with rfl | ⟨i,hi⟩
    · simpa [mix,rep,row] using (hv ⟨0,by decide⟩).symm
    · have hn := Finset.mem_compl.mp hi
      have hh := h i
      rw [← act] at hh
      simp only [mix,rep,row,decide_eq_false hn,Bool.xor_false,Bool.xor_self] at hh
      exact Bool.xor_left_inj.mp (((act A u i).symm.trans hh.symm).trans ((decide_eq_false hn).symm.trans (act A t i)))
  subst u
  ext i
  have hx := h i
  rw [← act] at hx
  simp [mix,rep,row,fill,i.property] at hx
  revert hx
  generalize f i = a
  generalize g i = b
  decide +revert

theorem split_lower {m v s r} (A : Finset (Fin m)) (hn : 0 < m)
    (hc : v = true ∨ A.Nonempty ∧ Aᶜ.Nonempty) (hs : cover (v := v) A s r) :
    2^A.card + 2^(m-A.card) ≤ r := by
  have hh := lower (rep v A) (fun j => (good_iff _ _).mpr ⟨j.1,rfl⟩) (fun i j hm => ?_) hs
  · dsimp only [Key] at hh
    rw [Fintype.card_sigma,Fintype.sum_bool] at hh
    simpa [active,Nat.add_comm] using hh
  obtain ⟨t,f⟩ := i
  obtain ⟨u,g⟩ := j
  have hsame (t : Bool) : v = true ∨ (active A t)ᶜ.Nonempty := by
    rcases hc with h | h
    · exact Or.inl h
    · cases t <;> simp_all [active]
  cases t <;> cases u
  · exact congrArg (Sigma.mk false) (same_key A _ (hsame _) f g hm)
  · exact (cross_bad A hn hc f g hm).elim
  · have he (a b : W m v) : mix (· && ·) a b = mix (· && ·) b a := by
      apply Prod.ext
      · exact funext fun _ => Bool.and_comm ..
      · exact Prod.ext (funext fun _ => Bool.and_comm ..) (funext fun _ => Bool.and_comm ..)
    rw [he] at hm
    exact (cross_bad A hn hc g f hm).elim
  · exact congrArg (Sigma.mk true) (same_key A _ (hsame _) f g hm)

def pair {m} (f g : Fin m → Bool) : W m false := (fun _ => false, f, g)

def diag {m} (f : Fin m → Bool) := pair f f

def anti {m} (f : Fin m → Bool) := pair f (fun i => !f i)

theorem pair_eta {m} (x : W m false) : x = pair x.2.1 x.2.2 := by
  exact Prod.ext (funext fun i => Fin.elim0 i) rfl

theorem pure_iff {m} {A : Finset (Fin m)} (ha : A = ∅ ∨ A = Finset.univ)
    (x : W m false) : good A x ↔ (∃ f, x = diag f) ∨ (∃ f, x = anti f) := by
  constructor
  · rintro ⟨t,_,ht⟩
    have act0 : ∃ b : Bool, ∀ i, xor t (decide (i ∈ A)) = b := by
      rcases ha with rfl | rfl
      · exact ⟨t,by simp⟩
      · exact ⟨!t,by simp⟩
    obtain ⟨b,hb⟩ := act0
    have hh (i : Fin m) := (ht i).trans (hb i)
    cases b
    · exact Or.inl ⟨x.2.1,(pair_eta x).trans (Prod.ext rfl (Prod.ext rfl (funext fun i => by
        dsimp only [pair,anti,diag]
        have hh' := hh i
        revert hh'
        generalize x.2.1 i = a
        generalize x.2.2 i = b
        decide +revert)))⟩
    · exact Or.inr ⟨x.2.1,(pair_eta x).trans (Prod.ext rfl (Prod.ext rfl (funext fun i => by
        dsimp only [pair,anti,diag]
        have hh' := hh i
        revert hh'
        generalize x.2.1 i = a
        generalize x.2.2 i = b
        decide +revert)))⟩
  · rintro (⟨f,rfl⟩ | ⟨f,rfl⟩) <;> rcases ha with rfl | rfl
    · exact ⟨false,fun i => Fin.elim0 i, by simp [diag,pair]⟩
    · exact ⟨true,fun i => Fin.elim0 i, by simp [diag,pair]⟩
    · exact ⟨true,fun i => Fin.elim0 i, by simp [anti,pair]⟩
    · exact ⟨false,fun i => Fin.elim0 i, by simp [anti,pair]⟩

theorem anti_mix {m} {A : Finset (Fin m)} (ha : A = ∅ ∨ A = Finset.univ)
    {f g : Fin m → Bool} (h : good A (mix (· && ·) (anti f) (anti g))) :
    f = g ∨ g = fun i => !f i := by
  rcases (pure_iff ha _).mp h with ⟨d,hd⟩ | ⟨d,hd⟩
  all_goals
    have he (i : Fin m) := congrArg (fun z : W m false => z.2.1 i) hd
    have he' (i : Fin m) := congrArg (fun z : W m false => z.2.2 i) hd
  · right
    funext i
    have h1 := he i
    have h2 := he' i
    simp only [mix,anti,diag,pair] at h1 h2
    revert h1 h2
    generalize f i = a
    generalize g i = b
    generalize d i = c
    decide +revert
  · left
    funext i
    have h1 := he i
    have h2 := he' i
    simp only [mix,anti,pair] at h1 h2
    revert h1 h2
    generalize f i = a
    generalize g i = b
    generalize d i = c
    decide +revert

theorem diag_anti_mix {m} {A : Finset (Fin m)} (ha : A = ∅ ∨ A = Finset.univ)
    {d f : Fin m → Bool} (h : good A (mix (· && ·) (diag d) (anti f))) :
    (∀ i, d i = false) ∨ (∀ i, d i = true) := by
  rcases (pure_iff ha _).mp h with ⟨g,hg⟩ | ⟨g,hg⟩
  all_goals
    have he (i : Fin m) := congrArg (fun z : W m false => z.2.1 i) hg
    have he' (i : Fin m) := congrArg (fun z : W m false => z.2.2 i) hg
  · left
    intro i
    have h1 := he i
    have h2 := he' i
    simp only [mix,anti,diag,pair] at h1 h2
    revert h1 h2
    generalize f i = a
    generalize g i = b
    generalize d i = c
    decide +revert
  · right
    intro i
    have h1 := he i
    have h2 := he' i
    simp only [mix,anti,diag,pair] at h1 h2
    revert h1 h2
    generalize f i = a
    generalize g i = b
    generalize d i = c
    decide +revert

theorem anti_bottom {m} (f : Fin m → Bool) :
    mix (· && ·) (anti f) (anti (fun i => !f i)) = diag (fun _ => false) := by
  refine Prod.ext (funext fun i => Fin.elim0 i) ?_
  apply Prod.ext <;> funext i <;> simp [mix,anti,pair,diag]

theorem diag_bottom {m} (f : Fin m → Bool) :
    mix (· && ·) (diag f) (diag (fun i => !f i)) = diag (fun _ => false) := by
  refine Prod.ext (funext fun i => Fin.elim0 i) ?_
  apply Prod.ext <;> funext i <;> simp [mix,pair,diag]

theorem disj_lower {m r} {A : Finset (Fin m)} (hm : 2 ≤ m)
    (ha : A = ∅ ∨ A = Finset.univ) (hc : cover (v := false) A true r) :
    2^m+1 ≤ r := by
  classical
  obtain ⟨F,hF,cl,sep⟩ := hc
  let G := Fin m → Bool
  let d : G := fun i => decide (i.val = 0)
  let e : G := fun i => !d i
  let bot := diag (m := m) (fun _ => false)
  have ag (f : G) := (hF _).mp ((pure_iff ha _).mpr (Or.inr ⟨f,rfl⟩))
  choose tag mem using ag
  obtain ⟨u,hu⟩ := (hF _).mp ((pure_iff ha _).mpr (Or.inl ⟨d,rfl⟩))
  obtain ⟨v,hv⟩ := (hF _).mp ((pure_iff ha _).mpr (Or.inl ⟨e,rfl⟩))
  have apart {j f} (h : diag f ∈ F j) (a b : Fin m) (hab : f a ≠ f b)
      (g : G) : j ≠ tag g := by
    intro he
    have hh := (cl _ _ h _ (he ▸ mem g)).1
    rcases diag_anti_mix ha ((hF _).mpr ⟨_,hh⟩) with hz | hz <;> exact hab ((hz a).trans (hz b).symm)
  let i : Fin m := ⟨0,by omega⟩
  let i' : Fin m := ⟨1,by omega⟩
  have au := apart hu i i' (by simp [d,i,i'] : d i ≠ d i')
  have av := apart hv i i' (by simp [e,d,i,i'] : e i ≠ e i')
  have cmp {f g : G} (he : tag f = tag g) (hne : f ≠ g) :
      g = (fun i => !f i) ∧ bot ∈ F (tag f) := by
    have hh := (cl _ _ (mem f) _ (he ▸ mem g)).1
    obtain he' := (anti_mix ha ((hF _).mpr ⟨_,hh⟩)).resolve_left hne
    exact ⟨he',by simpa only [he',anti_bottom] using hh⟩
  have uniq {j k : Fin r} (hj : bot ∈ F j) (hk : bot ∈ F k) : j = k := by
    by_contra hne
    exact Finset.disjoint_left.mp (sep rfl _ _ hne) hj hk
  by_cases hex : ∃ f g : G, tag f = tag g ∧ f ≠ g
  · obtain ⟨f,g,hfg,hne⟩ := hex
    obtain ⟨neg,hbot⟩ := cmp hfg hne
    have huv : u ≠ v := by
      intro he
      have hh := (cl _ _ hu _ (he ▸ hv)).1
      change mix (· && ·) (diag d) (diag fun j => !d j) ∈ F u at hh
      rw [diag_bottom] at hh
      exact au f (uniq hh hbot)
    let J := {a : G // a ≠ g}
    have inj : Function.Injective (fun a : J => tag a.val) := by
      intro a b he
      apply Subtype.ext
      by_contra hne'
      obtain ⟨nb,hb⟩ := cmp he hne'
      have eqt := uniq hb hbot
      by_cases hf : a.val = f
      · exact b.prop (by rw [nb,hf,← neg])
      · have eqn := (cmp eqt hf).1
        exact a.prop ((show a.val = (fun i => !f i) by rw [eqn]; simp).trans neg.symm)
    let emb : Bool ⊕ J → Fin r := Sum.elim (fun b => if b then u else v) (fun a => tag a.val)
    have hin : Function.Injective emb := by
      rintro (b|a) (c|a') he
      · cases b <;> cases c <;> simp [emb,huv,Ne.symm huv] at he ⊢
      · cases b
        · exact (av _ he).elim
        · exact (au _ he).elim
      · cases c
        · exact (av _ he.symm).elim
        · exact (au _ he.symm).elim
      · exact congrArg Sum.inr (inj he)
    have hh := Fintype.card_le_of_injective emb hin
    have cj : Fintype.card J = 2^m - 1 := by
      dsimp [J]
      rw [Fintype.card_subtype_compl]
      simp [G]
    simp only [Fintype.card_sum,Fintype.card_bool,cj,Fintype.card_fin] at hh
    have hp : 0 < 2^m := by positivity
    omega
  · let emb : Option G → Fin r := Option.elim' u tag
    have hi : Function.Injective emb := by
      rintro (_|a) (_|b) he
      · rfl
      · exact (au b he).elim
      · exact (au a he.symm).elim
      · exact congrArg some (by by_contra hn; exact hex ⟨a,b,he,hn⟩)
    simpa [G] using Fintype.card_le_of_injective emb hi

def diamond {m} (f : Fin m → Bool) (a b : Bool) : W m false :=
  pair (fun i => if f i then a else b) (fun i => if f i then b else a)

theorem diamond_same {m} (f : Fin m → Bool) (a : Bool) :
    diamond f a a = diag (fun _ => a) := by simp [diamond,diag]

theorem diamond_pos {m} (f : Fin m → Bool) : diamond f true false = anti f := by simp [diamond,anti]
theorem diamond_neg {m} (f : Fin m → Bool) : diamond f false true = anti (fun i => !f i) := by simp [diamond,anti]

theorem diamond_mix {m} (op : Bool → Bool → Bool) (f : Fin m → Bool) (a b c d : Bool)
    :
    mix op (diamond f a b) (diamond f c d) = diamond f (op a c) (op b d) := by
  refine Prod.ext (funext fun i => Fin.elim0 i) (Prod.ext ?_ ?_) <;> funext i <;>
    cases h : f i <;> simp [mix,diamond,pair,h]

theorem diag_mix {m} (op : Bool → Bool → Bool) (f g : Fin m → Bool) :
    mix op (diag f) (diag g) = diag (fun i => op (f i) (g i)) := by
  refine Prod.ext (funext fun i => Fin.elim0 i) rfl

theorem overlap_upper {n r} {A : Finset (Fin (n+1))} (ha : A = ∅ ∨ A = Finset.univ)
    (hr : 2^n+1 ≤ r) : cover (v := false) A false r := by
  classical
  let memB (j : Option (Fin n → Bool)) (x : W (n+1) false) := match j with
    | none => ∃ d, x = diag d
    | some g => ∃ a b, x = diamond (Fin.cons false g) a b
  let F (j) := Finset.univ.filter (memB j)
  apply build F
  · intro x
    simp only [F,Finset.mem_filter,Finset.mem_univ,true_and]
    rw [pure_iff ha]
    constructor
    · rintro (hh | ⟨f,rfl⟩)
      · exact ⟨none,hh⟩
      · cases h : f 0
        · refine ⟨some (Fin.tail f),true,false,?_⟩
          rw [diamond_pos]
          apply congrArg anti
          rw [← h,Fin.cons_self_tail]
        · refine ⟨some (fun i => !f i.succ),false,true,?_⟩
          rw [diamond_neg]
          apply congrArg anti
          funext i
          refine Fin.cases ?_ (fun j => ?_) i
          · simpa using h
          · simp
    · rintro ⟨(_|g),hh⟩
      · exact Or.inl hh
      · obtain ⟨a,b,rfl⟩ := hh
        cases a <;> cases b
        · exact Or.inl ⟨_,diamond_same ..⟩
        · exact Or.inr ⟨_,diamond_neg ..⟩
        · exact Or.inr ⟨_,diamond_pos ..⟩
        · exact Or.inl ⟨_,diamond_same ..⟩
  · simp only [F,Finset.mem_filter,Finset.mem_univ,true_and]
    rintro (_|g) x hx y hy
    · obtain ⟨f,rfl⟩ := hx
      obtain ⟨f',rfl⟩ := hy
      exact ⟨⟨_,diag_mix ..⟩,⟨_,diag_mix ..⟩⟩
    · obtain ⟨a,b,rfl⟩ := hx
      obtain ⟨c,d,rfl⟩ := hy
      exact ⟨⟨_,_,diamond_mix ..⟩,⟨_,_,diamond_mix ..⟩⟩
  · simp
  · simpa using hr

theorem overlap_lower {n r} {A : Finset (Fin (n+1))} (hn : 0 < n)
    (ha : A = ∅ ∨ A = Finset.univ) (hc : cover (v := false) A false r) : 2^n+1 ≤ r := by
  let d (i : Fin (n+1)) := decide (i.val = 0)
  let rep' : Option (Fin n → Bool) → W (n+1) false := Option.elim' (diag d) (fun f => anti (Fin.cons false f))
  have cross (f : Fin n → Bool) : ¬good A (mix (· && ·) (diag d) (anti (Fin.cons false f))) := by
    intro h
    rcases diag_anti_mix ha h with he | he
    · simpa [d] using he 0
    · have hf := he ⟨1,by omega⟩
      change decide (1 = 0) = true at hf
      contradiction
  have hh := lower rep' (fun j => ?_) (fun j k he => ?_) hc
  · simpa using hh
  · cases j
    · exact (pure_iff ha _).mpr (Or.inl ⟨_,rfl⟩)
    · exact (pure_iff ha _).mpr (Or.inr ⟨_,rfl⟩)
  · cases j <;> cases k
    · rfl
    · exact (cross _ he).elim
    · rename_i f
      apply (cross f ?_).elim
      have hc' (x y : W (n+1) false) : mix (· && ·) x y = mix (· && ·) y x :=
        Prod.ext (funext fun _ => Bool.and_comm ..) (Prod.ext (funext fun _ => Bool.and_comm ..) (funext fun _ => Bool.and_comm ..))
      rw [hc']
      exact he
    · rename_i f g
      change good A (mix (· && ·) (anti (Fin.cons false f)) (anti (Fin.cons false g))) at he
      rcases anti_mix ha he with h | h
      · exact congrArg some (funext fun i => by simpa using congrFun h i.succ)
      · have := congrFun h 0
        simp at this

def price {m} (v s : Bool) (A : Finset (Fin m)) :=
  if m = 0 then 1 else if v then 2^A.card + 2^(m-A.card) else if m = 1 then 1
  else if s then 2^A.card + 2^(m-A.card) else if A.card = 0 ∨ m-A.card = 0 then 2^(m-1)+1
  else 2^A.card + 2^(m-A.card)

theorem full_cover {m v} (s : Bool) (A : Finset (Fin m)) (h : ∀ x : W m v, good A x)
    (r : Nat) : cover (v := v) A s r ↔ 1 ≤ r := by
  classical
  constructor
  · rintro ⟨F,hF,_⟩
    obtain ⟨j,_⟩ := (hF _).mp (h default)
    exact Nat.zero_lt_of_lt j.isLt
  · intro hr
    apply build (ι := Unit) (fun _ => Finset.univ)
    · simp [h]
    · simp
    · simp
    · simpa using hr

theorem classify {m} (v s : Bool) (A : Finset (Fin m)) (r : Nat) :
    cover (v := v) A s r ↔ price v s A ≤ r := by
  classical
  by_cases hz : m = 0
  · subst m
    change cover _ _ _ ↔ 1 ≤ r
    apply full_cover
    intro x
    cases v
    · exact ⟨false,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
    · let j : Fin (if true then 1 else 0) := ⟨0,by decide⟩
      exact ⟨x.1 j,fun i => congrArg x.1 (Fin.ext (by have hi : i.val < 1 := i.isLt; change i.val = 0; omega)),fun i => Fin.elim0 i⟩
  have hn : 0 < m := Nat.pos_of_ne_zero hz
  cases v
  case true =>
    simpa [price,hz] using (Iff.intro (split_lower A hn (Or.inl rfl)) (split_upper A (Or.inl rfl)) :
      cover (v := true) A s r ↔ _)
  case false =>
    by_cases h1 : m = 1
    · subst m
      change cover _ _ _ ↔ 1 ≤ r
      apply full_cover
      intro x
      let t := xor (xor (x.2.1 0) (x.2.2 0)) (decide (0 ∈ A))
      refine ⟨t,fun i => Fin.elim0 i,fun i => ?_⟩
      have hi : i = 0 := Subsingleton.elim ..
      subst i
      simp [t]
    by_cases ha : A.card = 0 ∨ m-A.card = 0
    · have hp : A = ∅ ∨ A = Finset.univ := by
        rcases ha with ha | ha
        · exact Or.inl (Finset.card_eq_zero.mp ha)
        · apply Or.inr
          apply Finset.eq_univ_of_card
          have hh := Finset.card_le_univ A
          simp at hh ⊢
          omega
      cases s
      · cases m with
        | zero => contradiction
        | succ n =>
          simpa only [price,hz,h1,ha,Bool.false_eq_true,↓reduceIte,Nat.add_sub_cancel] using (Iff.intro (overlap_lower (by omega) hp) (overlap_upper hp) :
            cover (v := false) A false r ↔ _)
      · have hc : 2^A.card+2^(m-A.card) = 2^m+1 := by
          rcases hp with rfl | rfl <;> simp [Nat.add_comm]
        simpa [price,hz,h1] using (Iff.intro (fun h => hc.symm ▸ disj_lower (by omega) hp h) (split_upper A (Or.inr hn)) :
          cover (v := false) A true r ↔ _)
    · have hm : A.Nonempty ∧ Aᶜ.Nonempty := by
        rw [← Finset.card_pos,← Finset.card_pos,Finset.card_compl]
        rw [Fintype.card_fin]
        omega
      have hh := (Iff.intro (split_lower A hn (Or.inr hm)) (split_upper A (Or.inr hn)) :
        cover (v := false) A s r ↔ _)
      cases s <;> simpa only [price,hz,h1,ha,Bool.false_eq_true,↓reduceIte] using hh

theorem exponent {m} (v s : Bool) (d : Nat) :
    (∃ A : Finset (Fin m), cover (v := v) A s (2^d)) ↔
      m = 0 ∨ (m = 1 ∧ v = false) ∨ (m+1)/2+1 ≤ d := by
  simp only [classify]
  by_cases hz : m = 0
  · simp [price,hz]
    exact Nat.one_le_pow _ _ (by decide)
  by_cases hs : m = 1 ∧ v = false
  · obtain ⟨rfl,rfl⟩ := hs
    simp [price]
    exact Nat.one_le_pow _ _ (by decide)
  have splitBound (a b : Nat) (hab : a+b=m) (le : 2^a+2^b ≤ 2^d) :
      (m+1)/2+1 ≤ d := by
    have pos1 : 0 < 2^a := by positivity
    have pos2 : 0 < 2^b := by positivity
    have h1 : a < d := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
    have h2 : b < d := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
    omega
  constructor
  · rintro ⟨A,hA⟩
    right; right
    have hcard := Finset.card_le_univ A
    simp only [Fintype.card_fin] at hcard
    have hh := splitBound A.card (m-A.card) (by omega)
    cases v
    · have h1 : m ≠ 1 := fun he => hs ⟨he,rfl⟩
      cases s
      · simp only [price,hz,h1,Bool.false_eq_true,↓reduceIte] at hA
        split at hA
        · have h' : m-1 < d := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
          omega
        · exact hh hA
      · exact hh (by simpa [price,hz,h1] using hA)
    · exact hh (by simpa [price,hz] using hA)
  · rintro (he | he | le)
    · contradiction
    · contradiction
    · obtain ⟨A,_,hA⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin m))) (n := m/2)
          (by simp; omega)
      use A
      have h1 : 2^A.card ≤ 2^((m+1)/2) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 2^(m-A.card) ≤ 2^((m+1)/2) := Nat.pow_le_pow_right (by decide) (by omega)
      have hh : 2^A.card+2^(m-A.card) ≤ 2^d := calc
        _ ≤ 2^((m+1)/2) + 2^((m+1)/2) := Nat.add_le_add h1 h2
        _ = 2^((m+1)/2+1) := by rw [pow_succ]; omega
        _ ≤ _ := Nat.pow_le_pow_right (by decide) le
      cases v
      · have hm : m ≠ 1 := fun he => hs ⟨he,rfl⟩
        have hpos : 0 < A.card ∧ 0 < m-A.card := by omega
        have hne : ¬(A.card = 0 ∨ m-A.card = 0) := by omega
        cases s <;> simpa only [price,hz,hm,hne,Bool.false_eq_true,↓reduceIte] using hh
      · simpa [price,hz] using hh

end PEqualNP.Outside.L_lib_1531_aux

theorem PEqualNP.Outside.L_lib_1531 :
letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ (m : Nat) (visible separate : Bool),
let W := (Fin (if visible then 1 else 0) → Bool) × ((Fin m → Bool) × (Fin m → Bool))
let legal := fun (A : Finset (Fin m)) (x : W) => ∃ t : Bool,
  (∀ u, x.1 u = t) ∧ ∀ i, xor (x.2.1 i) (x.2.2 i) = xor t (decide (i ∈ A))
let combine : (Bool → Bool → Bool) → W → W → W := fun op x y =>
  ((fun u => op (x.1 u) (y.1 u)), (fun i => op (x.2.1 i) (y.2.1 i)),
   (fun i => op (x.2.2 i) (y.2.2 i)))
let possible := fun (A : Finset (Fin m)) (r : Nat) =>
  ∃ F : Fin r → Finset W, (∀ x, legal A x ↔ ∃ j, x ∈ F j) ∧
    (∀ j, ∀ x ∈ F j, ∀ y ∈ F j,
      combine (fun b c => b && c) x y ∈ F j ∧ combine (fun b c => b || c) x y ∈ F j) ∧
    (separate = true → ∀ j k, j ≠ k → Disjoint (F j) (F k))
(∀ (A : Finset (Fin m)) (r : Nat),
  let a := A.card
  let b := m - a
  let split := 2^a + 2^b
  let cost := if m = 0 then 1 else if visible then split else if m = 1 then 1
    else if separate then split else if a = 0 ∨ b = 0 then 2^(m-1)+1 else split
  possible A r ↔ cost ≤ r) ∧
∀ d : Nat, (∃ A : Finset (Fin m), possible A (2^d)) ↔
  m = 0 ∨ (m = 1 ∧ visible = false) ∨ (m+1)/2+1 ≤ d := by
  intro m v s
  have hd : Classical.propDecidable (v = true) = Bool.decEq v true := Subsingleton.elim ..
  rw [hd]
  constructor
  · intro A r
    convert! L_lib_1531_aux.classify v s A r using 0
    simp only [L_lib_1531_aux.cover,L_lib_1531_aux.W,L_lib_1531_aux.price,L_lib_1531_aux.good,L_lib_1531_aux.mix]
    congr!
  · intro d
    convert! L_lib_1531_aux.exponent (m := m) v s d using 0
    simp only [L_lib_1531_aux.cover,L_lib_1531_aux.W,L_lib_1531_aux.good,L_lib_1531_aux.mix]
    congr!
