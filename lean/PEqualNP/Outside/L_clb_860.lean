import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_860

open Finset

private def Cover {V : Type} (R : V → V → Prop) (s q : Finset V) :=
  ∀ a ∈ s, ∀ b ∈ s, R a b → a ∈ q ∨ b ∈ q

private def feasible {V : Type} (R : V → V → Prop) (k : ℕ) (s : Finset V) :=
  ∃ q : Finset V, q.card ≤ k ∧ Cover R s q

private theorem kernel {n k : ℕ} (R : Fin n → Fin n → Prop)
    (hn : ¬ feasible R k univ) :
    ∃ s : Finset (Fin n), s.card ≤ 2*(k+1)^2 ∧ ¬ feasible R k s := by
  classical
  let P (j : ℕ) := ∃ s : Finset (Fin n), s.card = j ∧ ¬ feasible R k s
  have ex : ∃ j, P j := ⟨_,univ,rfl,hn⟩
  obtain ⟨s,hs,hsbad⟩ := Nat.find_spec ex
  have ne : s.Nonempty := by
    by_contra! he
    subst s
    exact hsbad ⟨∅,by simp,by simp [Cover]⟩
  obtain ⟨v,hv⟩ := ne
  have ok : feasible R k (s.erase v) := by
    by_contra h
    have j := Nat.find_min' ex (show P (s.erase v).card from ⟨_,rfl,h⟩)
    have := card_erase_lt_of_mem hv
    omega
  obtain ⟨q,hq,hcov⟩ := ok
  let D := insert v q
  have dcard : D.card ≤ k+1 := (card_insert_le ..).trans (by omega)
  have dcov : Cover R s D := by
    intro a ha b hb hab
    by_cases av : a = v
    · simp [D,av]
    by_cases bv : b = v
    · simp [D,bv]
    exact (hcov a (mem_erase.mpr ⟨av,ha⟩) b (mem_erase.mpr ⟨bv,hb⟩) hab).imp
      (mem_insert_of_mem) (mem_insert_of_mem)
  let N (a : Fin n) := s.filter (fun b => R a b ∨ R b a)
  have sel (a : Fin n) := exists_subset_card_eq (s := N a) (min_le_right (k+1) (N a).card)
  choose T hsub hsize using sel
  let W := D ∪ D.biUnion T
  refine ⟨W,?_,?_⟩
  · have h₁ := card_biUnion_le (s := D) (t := T)
    have h₂ : (∑ a ∈ D, (T a).card) ≤ ∑ _a ∈ D, (k+1) :=
      sum_le_sum (fun a _ => (hsize a).le.trans (min_le_left ..))
    simp only [sum_const,smul_eq_mul] at h₂
    have h₃ := card_union_le D (D.biUnion T)
    have h₄ := Nat.mul_le_mul_right (k+1) dcard
    dsimp [W]
    nlinarith
  · rintro ⟨u,hu,huc⟩
    apply hsbad
    refine ⟨u,hu,?_⟩
    have force (a : Fin n) (ha : a ∈ D) (hau : a ∉ u) : N a ⊆ u := by
      have haW : a ∈ W := mem_union_left _ ha
      have sub : T a ⊆ u := by
        intro b hb
        have hbW : b ∈ W := mem_union_right _ (mem_biUnion.mpr ⟨a,ha,hb⟩)
        rcases (mem_filter.mp (hsub a hb)).2 with r | r
        · exact (huc a haW b hbW r).resolve_left hau
        · exact (huc b hbW a haW r).resolve_right hau
      have hle := (card_le_card sub).trans hu
      rw [hsize] at hle
      have eq := eq_of_subset_of_card_le (hsub a) (show (N a).card ≤ (T a).card by rw [hsize]; omega)
      exact eq ▸ sub
    intro a ha b hb r
    by_contra! h
    obtain ⟨hna,hnb⟩ := h
    rcases dcov a ha b hb r with h | h
    · exact hnb (force a h hna (mem_filter.mpr ⟨hb,Or.inl r⟩))
    · exact hna (force b h hnb (mem_filter.mpr ⟨ha,Or.inr r⟩))

open Finset

private theorem halfBad {n t : ℕ} (hn : 0 < n) (s : Finset (Fin n)) (hs : s.card ≤ t) :
    2*(univ.filter (fun f : Fin n → Fin (t*t) => ¬ Set.InjOn f s)).card ≤ (t*t)^n := by
  classical
  let C := Fin (t*t)
  let B (e : Finset (Fin n)) := univ.filter (fun f : Fin n → C =>
    ∀ a ∈ e, ∀ b ∈ e, f a = f b)
  have one (e) (he : e ∈ s.powersetCard 2) : (B e).card ≤ (t*t)^(n-1) := by
    obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp he).2
    let J := (univ : Finset (Fin n)).erase a
    let restrict (f : ↥(B {a,b})) (x : ↥J) := f.val x.val
    have inj : Function.Injective restrict := by
      intro f g h
      have heq (i : Fin n) (hi : i ≠ a) : f.val i = g.val i :=
        congrFun h ⟨i,mem_erase.mpr ⟨hi,mem_univ _⟩⟩
      apply Subtype.ext
      funext i
      by_cases hi : i = a
      · subst i
        have p := (mem_filter.mp f.property).2 a (by simp) b (by simp)
        have q := (mem_filter.mp g.property).2 a (by simp) b (by simp)
        exact p.trans ((heq b hab.symm).trans q.symm)
      · exact heq i hi
    simpa [C,J] using Fintype.card_le_of_injective restrict inj
  have sub : (univ.filter (fun f : Fin n → C => ¬ Set.InjOn f s)) ⊆
      (s.powersetCard 2).biUnion B := by
    intro f hf
    have h := (mem_filter.mp hf).2
    unfold Set.InjOn at h
    push Not at h
    obtain ⟨a,ha,b,hb,eqv,ne⟩ := h
    refine mem_biUnion.mpr ⟨{a,b},mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨ha,singleton_subset_iff.mpr hb⟩, by simp [ne]⟩,?_⟩
    simp [B,eqv]
  have h := (card_le_card sub).trans (card_biUnion_le_card_mul _ _ _ one)
  rw [card_powersetCard] at h
  have pairs : 2*s.card.choose 2 ≤ t*t := by
    rw [Nat.choose_two_right]
    have u := Nat.mul_le_mul hs (show s.card-1 ≤ t by omega)
    omega
  have u := Nat.mul_le_mul_right ((t*t)^(n-1)) pairs
  rw [Nat.mul_assoc] at u
  have eqn : (t*t)*((t*t)^(n-1)) = (t*t)^n := by
    rw [← pow_succ']; congr 1; omega
  exact (Nat.mul_le_mul_left 2 h).trans (u.trans_eq eqn)

private theorem hashes {n t : ℕ} (hn : 0 < n) (ht : 0 < t) :
    ∃ F : Fin (t*(Nat.log 2 n+1)+1) → Fin n → Fin (t*t),
      ∀ s : Finset (Fin n), s.card ≤ t → ∃ i, Set.InjOn (F i) s := by
  classical
  let C := Fin (t*t)
  let A := Fin n → C
  let M := (t*t)^n
  let r := t*(Nat.log 2 n+1)+1
  let I := Fin r
  let B (s : Finset (Fin n)) := univ.filter (fun f : A => ¬ Set.InjOn f s)
  let S := (univ : Finset (Fin n)).powersetCard (min n t)
  let bad (s : Finset (Fin n)) := Fintype.piFinset (fun _ : I => B s)
  have small (s) (hs : s ∈ S) : 2^r*(bad s).card ≤ M^r := by
    have h := Nat.pow_le_pow_left (halfBad hn s
      ((mem_powersetCard.mp hs).2.le.trans (min_le_right ..))) r
    simpa only [bad,Fintype.card_piFinset,Finset.prod_const,card_univ,Fintype.card_fin,
      I,mul_pow,B,M,C,A] using h
  have hS : S.card < 2^r := by
    simp only [S,card_powersetCard,card_univ,Fintype.card_fin]
    calc
      _ ≤ n^(min n t) := Nat.choose_le_pow .. 
      _ ≤ n^t := Nat.pow_le_pow_right hn (min_le_right ..)
      _ ≤ (2^(Nat.log 2 n+1))^t := Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le _
      _ < 2^r := by rw [← pow_mul]; dsimp [r]; rw [Nat.mul_comm t]; simp [pow_succ]
  have non : (S.biUnion bad).card < Fintype.card (I → A) := by
    simp only [Fintype.card_fun,Fintype.card_fin,I,A,C]
    change _ < M^r
    have bound := sum_le_sum small
    rw [← mul_sum, sum_const, smul_eq_mul] at bound
    have h := Nat.mul_le_mul_left (2^r) (card_biUnion_le (s := S) (t := bad))
    have j := h.trans bound
    have plus : 0 < M^r := by dsimp [M]; positivity
    have tight := j.trans_lt (Nat.mul_lt_mul_of_pos_right hS plus)
    exact Nat.lt_of_mul_lt_mul_left tight
  obtain ⟨F,_,hF⟩ := exists_mem_notMem_of_card_lt_card (non.trans_eq card_univ.symm)
  refine ⟨F,fun s hs => ?_⟩
  have sn : s.card ≤ n := by simpa using s.card_le_univ
  obtain ⟨w,sw,_,hw⟩ := exists_subsuperset_card_eq (subset_univ s) (le_min sn hs)
    (show min n t ≤ (univ : Finset (Fin n)).card by simp)
  by_contra! hh
  apply hF
  refine mem_biUnion.mpr ⟨w,mem_powersetCard.mpr ⟨subset_univ _,hw⟩,?_⟩
  exact Fintype.mem_piFinset.mpr (fun i => mem_filter.mpr ⟨mem_univ _,fun h => hh i (h.mono sw)⟩)

open PEqualNP.CircuitLowerBounds

private abbrev Inp (m : ℕ) := {x : List Bool // x.length = 2*m}
private def traceG {α : Type} (fn : List α → Gate → α) (gs : List Gate) (w : List α) :=
  gs.foldl (fun s g => s ++ [fn s g]) w

private theorem trLen {α} (fn : List α → Gate → α) (gs : List Gate) (w : List α) :
    (traceG fn gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [traceG]
  | cons g gs ih =>
    change (traceG fn gs (w ++ [_])).length = _
    rw [ih]
    simp
    omega

private theorem trOld {α} (fn : List α → Gate → α) (gs : List Gate) (w : List α)
    (v : α) {j : ℕ} (hj : j < w.length) :
    (traceG fn gs w).getD j v = w.getD j v := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (traceG fn gs (w ++ [_])).getD j v = _
    rw [ih (w ++ [_]) (by simp; omega)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

private def gb (w : List Bool) (g : Gate) := g.op.eval (g.inputs.map (fun i => w.getD i false))
private def gd (w : List ℕ) (g : Gate) := (g.inputs.map (fun i => w.getD i 0)).foldr max 0 + 1


private abbrev Bit (m : ℕ) := Inp m → Bool
private abbrev depths (m : ℕ) (gs : List Gate) := traceG gd gs (List.replicate (2*m) 0)
private abbrev vals {m : ℕ} (gs : List Gate) (x : Inp m) := traceG gb gs x.val

private def Reads {m : ℕ} (gs : List Gate) (d : ℕ) (f : Bit m) (i : ℕ) :=
  (depths m gs).getD i 0 ≤ d ∧ ∀ x, (vals gs x).getD i false = f x

private def Known {m : ℕ} (gs : List Gate) (d : ℕ) (f : Bit m) :=
  ∃ i, i < 2*m + gs.length ∧ Reads gs d f i

private def Good (_m : ℕ) (gs : List Gate) := ∀ g ∈ gs,
  g.op = .and ∨ g.op = .or
private def Next (m : ℕ) (g h : List Gate) (n : ℕ) :=
  ∃ t, h = g ++ t ∧ Good m t ∧ t.length ≤ n

private theorem same (m : ℕ) (g : List Gate) : Next m g g 0 :=
  ⟨[], by simp, by simp [Good], by simp⟩

private theorem chain {m : ℕ} {g h l : List Gate} {a b c : ℕ} (p : Next m g h a)
    (q : Next m h l b) (bound : a+b ≤ c) : Next m g l c := by
  obtain ⟨s,rfl,hs,ha⟩ := p
  obtain ⟨t,rfl,ht,hb⟩ := q
  refine ⟨s++t, List.append_assoc .., ?_, by simp; omega⟩
  intro i hi
  exact (List.mem_append.mp hi).elim (hs i) (ht i)

private theorem trApp {α} (fn : List α → Gate → α) (g t) (w : List α) :
    traceG fn (g++t) w = traceG fn t (traceG fn g w) := by simp [traceG]

private theorem carry {m : ℕ} {g h : List Gate} {n d : ℕ} (p : Next m g h n)
    {P : Bit m} (hf : Known g d P) : Known h d P := by
  obtain ⟨t,rfl,_,_⟩ := p
  obtain ⟨i,hi,hd,he⟩ := hf
  refine ⟨i, by simp; omega, ?_, fun x => ?_⟩
  · rw [depths,trApp,trOld _ _ _ _ (by simpa [trLen] using hi)]
    exact hd
  · rw [vals,trApp,trOld _ _ _ _ (by simpa [trLen,x.property] using hi)]
    exact he x

private theorem foldMax (l : List ℕ) (d : ℕ) (h : ∀ i ∈ l, i ≤ d) : l.foldr max 0 ≤ d := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih => exact max_le (h _ (by simp)) (ih (fun i hi => h _ (by simp [hi])))

private theorem lastVal {α} (w : List α) (a v : α) : (w++[a]).getD w.length v = a := by
  simp [List.getD_eq_getElem?_getD]

private theorem makeGate {m d : ℕ} (gs : List Gate) (op : GateOp)
    (args : List (Bit m))
    (hr : ∀ f ∈ args, ∃ i, Reads gs d f i) (out : Bit m)
    (he : ∀ x, op.eval (args.map (fun f => f x)) = out x) :
    ∃ gate : Gate, gate.op = op ∧ Reads (gs++[gate]) (d+1) out (2*m+gs.length) := by
  classical
  let idx (f : Bit m) := if h : ∃ i, Reads gs d f i then h.choose else 0
  have read (f) (hf : f ∈ args) : Reads gs d f (idx f) := by
    simpa [idx,hr f hf] using (hr f hf).choose_spec
  let gate : Gate := ⟨op,args.map idx⟩
  refine ⟨gate,rfl,?_,?_⟩
  · rw [show depths m (gs++[gate]) = depths m gs ++ [gd (depths m gs) gate] by
          simp [depths,traceG]]
    rw [show 2*m+gs.length = (depths m gs).length by simp [trLen],lastVal]
    apply Nat.succ_le_succ
    apply foldMax
    intro j hj
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hi
    exact (read f hf).1
  · intro x
    rw [show vals (gs++[gate]) x = vals gs x ++ [gb (vals gs x) gate] by
          simp [vals,traceG]]
    rw [show 2*m+gs.length = (vals gs x).length by simp [trLen,x.property],lastVal]
    unfold gb
    change op.eval ((args.map idx).map _) = _
    simp only [List.map_map,Function.comp_def]
    rw [List.map_congr_left (g := fun f => f x)
      (fun f hf => (read f hf).2 x)]
    exact he x

private theorem available {m d : ℕ} {g : List Gate} {f : Bit m} (h : Known g d f) :
    ∃ i, Reads g d f i := ⟨h.choose,h.choose_spec.2⟩

private def raw {m : ℕ} (i : ℕ) : Bit m := fun x => x.val.getD i false

private theorem rawRead {m i : ℕ} (g : List Gate) (hi : i < 2*m) :
    ∃ j, Reads g 0 (raw (m := m) i) j := by
  refine ⟨i,?_,fun x => ?_⟩
  · rw [depths,trOld _ _ _ _ (by simpa using hi)]
    simp [List.getD_eq_getElem?_getD,hi]
  · exact trOld _ _ _ _ (by simpa [x.property] using hi)


private theorem layer {m d : ℕ} {ι : Type} [Fintype ι] (gs : List Gate) (out : ι → Bit m)
    (one : ∀ i, ∀ h u, Next m gs h u → ∃ g : Gate, (g.op = .and ∨ g.op = .or) ∧
      Reads (h++[g]) d (out i) (2*m+h.length)) :
    ∃ l, Next m gs l (Fintype.card ι) ∧ ∀ i, Known l d (out i) := by
  classical
  have build (s : Finset ι) : ∃ l, Next m gs l s.card ∧ ∀ i ∈ s, Known l d (out i) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨gs,same m gs,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨h,ph,vh⟩ := ih
      obtain ⟨g,good,read⟩ := one i h _ ph
      have pq : Next m h (h++[g]) 1 := ⟨[g],rfl,by simpa [Good] using good,by simp⟩
      refine ⟨_,chain ph pq (by simp [hi]),?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | js
      · exact ⟨_,by simp,read⟩
      · exact carry pq (vh j js)
  simpa using build Finset.univ

private def allBits {m} (args : List (Bit m)) : Bit m :=
  fun x => (args.map (fun f => f x)).all id

private def anyBits {m} (args : List (Bit m)) : Bit m :=
  fun x => (args.map (fun f => f x)).any id

private theorem three {m : ℕ} {I J : Type} [Fintype I] [Fintype J]
    (indices : I → J → List ℕ) (bound : ∀ i j a, a ∈ indices i j → a < 2*m) :
    ∃ C : Circuit, Good m C.gates ∧ C.depth (2*m) ≤ 3 ∧
      (2*m ≤ C.output ∧ ∃ g : Gate, C.gates[C.output-2*m]? = some g ∧ g.op = .and) ∧
      C.size ≤ Fintype.card I * (Fintype.card J+1)+1 ∧
      ∀ x : Inp m, C.eval x.val = true ↔ ∀ i, ∃ j, ∀ a ∈ indices i j, x.val.getD a false = true := by
  classical
  let args (p : I × J) := (indices p.1 p.2).map (raw (m := m))
  let bot (p : I × J) := allBits (args p)
  obtain ⟨a,pa,va⟩ := layer (d := 1) [] bot (by
    intro p h u ph
    obtain ⟨g,hg,read⟩ := makeGate (d := 0) h .and (args p) (by
      intro f hf
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hf
      exact rawRead _ (bound _ _ _ hv)) (bot p) (by intro x; rfl)
    exact ⟨g,Or.inl hg,read⟩)
  let mids (i : I) := (Finset.univ : Finset J).toList.map (fun j => bot (i,j))
  let mid (i : I) := anyBits (mids i)
  obtain ⟨b,pb,vb⟩ := layer (d := 2) a mid (by
    intro i h u ph
    obtain ⟨g,hg,read⟩ := makeGate (d := 1) h .or (mids i) (by
      intro f hf
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hf
      exact available (carry ph (va (i,j)))) (mid i) (by intro x; rfl)
    exact ⟨g,Or.inr hg,read⟩)
  let tops := (Finset.univ : Finset I).toList.map mid
  obtain ⟨g,hg,dep,ev⟩ := makeGate (d := 2) b .and tops (by
    intro f hf
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hf
    exact available (vb i)) (allBits tops) (by intro x; rfl)
  obtain ⟨s,bs,good,sz⟩ := chain pa pb (Nat.le_refl _)
  simp only [List.nil_append] at bs
  subst s
  let C : Circuit := ⟨b++[g],2*m+b.length⟩
  refine ⟨C,?_,dep,⟨by dsimp [C]; omega,g,by simp [C],hg⟩,?_,?_⟩
  · intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact good _ hz
    · obtain rfl := List.mem_singleton.mp hz
      exact Or.inl hg
  · change (b++[g]).length ≤ _
    simp only [List.length_append,List.length_cons,List.length_nil] 
    rw [Fintype.card_prod] at sz
    rw [Nat.mul_add,Nat.mul_one]
    omega
  · intro x
    change (vals (b++[g]) x).getD _ false = true ↔ _
    rw [ev]
    simp [allBits,tops,mid,anyBits,mids,bot,args,raw,List.all_map,List.any_map,Function.comp_def]

private abbrev Choices (c k : ℕ) := ↥((univ : Finset (Fin c)).powersetCard k)

private theorem colored {n k t r : ℕ} (ht : t = 2*(k+1)^2) (hc : k ≤ t*t)
    (R : Fin n → Fin n → Prop) (F : Fin r → Fin n → Fin (t*t))
    (hf : ∀ s : Finset (Fin n), s.card ≤ t → ∃ i, Set.InjOn (F i) s) :
    (∀ i, ∃ q : Choices (t*t) k, ∀ a b, R a b → F i a ∈ q.val ∨ F i b ∈ q.val) ↔
      feasible R k univ := by
  classical
  constructor
  · intro h
    by_contra fail
    obtain ⟨w,hw,hwbad⟩ := kernel R fail
    obtain ⟨i,inj⟩ := hf w (ht ▸ hw)
    obtain ⟨q,hq⟩ := h i
    let u := w.filter (fun a => F i a ∈ q.val)
    have sub : u.image (F i) ⊆ q.val := by
      intro b hb
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
      exact (mem_filter.mp ha).2
    have card := card_le_card sub
    have inj' : Set.InjOn (F i) u := inj.mono (filter_subset ..)
    rw [card_image_of_injOn inj',(mem_powersetCard.mp q.property).2] at card
    apply hwbad
    refine ⟨u,card,?_⟩
    intro a ha b hb hab
    exact (hq _ _ hab).imp (fun v => mem_filter.mpr ⟨ha,v⟩) (fun v => mem_filter.mpr ⟨hb,v⟩)
  · rintro ⟨u,hu,cover⟩ i
    obtain ⟨q,hq,sub,sz⟩ := exists_subsuperset_card_eq (subset_univ (u.image (F i)))
      (card_image_le.trans hu) (show k ≤ (univ : Finset (Fin (t*t))).card by simpa using hc)
    refine ⟨⟨q,mem_powersetCard.mpr ⟨sub,sz⟩⟩,fun a b h => ?_⟩
    exact (cover a (mem_univ _) b (mem_univ _) h).imp (fun ha => hq (mem_image_of_mem _ ha))
      (fun hb => hq (mem_image_of_mem _ hb))

private def addr {n : ℕ} (a b : Fin n) := b.val*(b.val-1)/2+a.val

private theorem addr_lt {n : ℕ} (a b : Fin n) (h : a.val < b.val) :
    addr a b < n.choose 2 := by
  have step : (b.val+1).choose 2 = b.val + b.val.choose 2 := by
    simpa using Nat.choose_succ_succ b.val 1
  have le : (b.val+1).choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 b.isLt
  unfold addr
  rw [← Nat.choose_two_right]
  omega

private def gap {n : ℕ} (x : List Bool) (a b : Fin n) :=
  a.val < b.val ∧ x.getD (addr a b) false ≠ true

private theorem clique {n k : ℕ} (hk : k < n) (x : List Bool) :
    feasible (gap (n := n) x) k univ ↔
      ∃ s : Finset (Fin n), s.card = n-k ∧
        ∀ a ∈ s, ∀ b ∈ s, a.val < b.val → x.getD (addr a b) false = true := by
  classical
  constructor
  · rintro ⟨q,hq,cover⟩
    have hcard : n-k ≤ qᶜ.card := by rw [card_compl,Fintype.card_fin]; omega
    obtain ⟨s,hs,sz⟩ := exists_subset_card_eq hcard
    refine ⟨s,sz,?_⟩
    intro a ha b hb ab
    by_contra bit
    exact (cover a (mem_univ _) b (mem_univ _) ⟨ab,bit⟩).elim
      (mem_compl.mp (hs ha)) (mem_compl.mp (hs hb))
  · rintro ⟨s,hs,ok⟩
    refine ⟨sᶜ,by rw [card_compl,Fintype.card_fin,hs]; omega,?_⟩
    intro a _ b _ h
    by_contra! bad
    simp only [mem_compl,not_not] at bad
    exact h.2 (ok a bad.1 b bad.2 h.1)

private noncomputable def wiresFor {n c : ℕ} (f : Fin n → Fin c) (q : Finset (Fin c)) :=
  ((univ : Finset (Fin n × Fin n)).filter (fun p =>
    p.1.val < p.2.val ∧ f p.1 ∉ q ∧ f p.2 ∉ q)).toList.map (fun p => addr p.1 p.2)

private theorem wires_mem {n c : ℕ} (f : Fin n → Fin c) (q : Finset (Fin c)) (v : ℕ) :
    v ∈ wiresFor f q ↔ ∃ a b : Fin n, a.val < b.val ∧ f a ∉ q ∧ f b ∉ q ∧ addr a b = v := by
  simp [wiresFor,and_assoc]

private theorem wireSpec {n c : ℕ} (f : Fin n → Fin c) (q : Finset (Fin c)) (x : List Bool)
    (hx : x.length = n.choose 2) :
    (∀ v ∈ wiresFor f q, (x ++ x.map (fun b => !b)).getD v false = true) ↔
      ∀ a b, gap x a b → f a ∈ q ∨ f b ∈ q := by
  have eqn (a b : Fin n) (ab : a.val < b.val) :
      (x ++ x.map (fun b => !b)).getD (addr a b) false = x.getD (addr a b) false := by
    simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left (hx ▸ addr_lt a b ab)]
  constructor
  · intro h a b r
    by_contra! no
    have mem := (wires_mem f q _).mpr ⟨a,b,r.1,no.1,no.2,rfl⟩
    exact r.2 ((eqn a b r.1) ▸ h _ mem)
  · intro h v hv
    obtain ⟨a,b,ab,ha,hb,rfl⟩ := (wires_mem f q _).mp hv
    rw [eqn a b ab]
    by_contra bit
    exact (h _ _ ⟨ab,bit⟩).elim ha hb

private theorem result : ∀ (n k t : ℕ), t = 2 * (k + 1) ^ 2 → k < n →
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧
    C.depth (2 * n.choose 2) ≤ 3 ∧
    (2 * n.choose 2 ≤ C.output ∧ ∃ g : PEqualNP.CircuitLowerBounds.Gate, C.gates[C.output - 2 * n.choose 2]? = some g ∧ g.op = PEqualNP.CircuitLowerBounds.GateOp.and) ∧
    C.size ≤ (t * (Nat.log 2 n + 1) + 1) * ((t * t).choose k + 1) + 1 ∧
    (∀ x : List Bool, x.length = n.choose 2 →
      (C.eval (x ++ x.map (fun b => !b)) = true ↔
        ∃ S : Finset (Fin n), S.card = (n - k) ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
          x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) := by
  classical
  intro n k t ht hk
  have pos : 0 < t := by rw [ht]; positivity
  have hc : k ≤ t*t := by rw [ht]; nlinarith
  obtain ⟨F,hF⟩ := hashes (show 0 < n by omega) pos
  let inds (i : Fin (t*(Nat.log 2 n+1)+1)) (q : Choices (t*t) k) := wiresFor (F i) q.val
  obtain ⟨C,good,dep,out,sz,ev⟩ := three (m := n.choose 2) inds (by
    intro i q v hv
    obtain ⟨a,b,ab,_,_,rfl⟩ := (wires_mem _ _ _).mp hv
    have := addr_lt a b ab
    omega)
  refine ⟨C,good,dep,out,?_,?_⟩
  · simpa [Choices] using sz
  · intro x hx
    let y : Inp (n.choose 2) := ⟨x++x.map (fun b => !b),by simp [hx,two_mul]⟩
    rw [show C.eval (x++x.map (fun b => !b)) = C.eval y.val from rfl,ev]
    change (∀ i, ∃ q : Choices (t*t) k, ∀ v ∈ wiresFor (F i) q.val,
      (x++x.map (fun b => !b)).getD v false = true) ↔ _
    simp_rw [wireSpec _ _ _ hx]
    exact (colored ht hc (gap x) F hF).trans (clique hk x)

end PEqualNP.Outside.L_clb_860

theorem PEqualNP.Outside.L_clb_860 : ∀ (n k t : ℕ), t = 2 * (k + 1) ^ 2 → k < n →
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧
    C.depth (2 * n.choose 2) ≤ 3 ∧
    (2 * n.choose 2 ≤ C.output ∧ ∃ g : PEqualNP.CircuitLowerBounds.Gate, C.gates[C.output - 2 * n.choose 2]? = some g ∧ g.op = PEqualNP.CircuitLowerBounds.GateOp.and) ∧
    C.size ≤ (t * (Nat.log 2 n + 1) + 1) * ((t * t).choose k + 1) + 1 ∧
    (∀ x : List Bool, x.length = n.choose 2 →
      (C.eval (x ++ x.map (fun b => !b)) = true ↔
        ∃ S : Finset (Fin n), S.card = (n - k) ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
          x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) := by
  exact L_clb_860.result
