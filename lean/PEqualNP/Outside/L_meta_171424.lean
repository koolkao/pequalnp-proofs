import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171424

open CircuitLowerBounds

private def run (gs : List Gate) (w : List Bool) :=
  gs.foldl (fun s g => s ++ [g.op.eval (g.inputs.map (fun j => s.getD j false))]) w

private def ok (gs : List Gate) :=
  ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set _) ∧ g.inputs.length ≤ 2

private theorem okAppend {gs hs : List Gate} (hg : ok gs) (hh : ok hs) : ok (gs ++ hs) := by
  intro g h
  rcases List.mem_append.mp h with h | h
  · exact hg g h
  · exact hh g h

private theorem runAppend (gs hs : List Gate) (w : List Bool) :
    run (gs ++ hs) w = run hs (run gs w) := by simp [run]

private theorem runLength (gs : List Gate) (w : List Bool) :
    (run gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [run]
  | cons g gs ih =>
    change (run gs (w ++ [_])).length = _
    rw [ih]
    simp
    omega

private theorem runOld (gs : List Gate) (w : List Bool) {j : ℕ} (hj : j < w.length) :
    (run gs w).getD j false = w.getD j false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (run gs (w ++ [_])).getD j false = _
    rw [ih (w ++ [_]) (by simp; omega)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

private def keep (a j : ℕ) := if j < a then j else a + 1

private theorem readKeep (w : List Bool) (b : Bool) (j : ℕ) :
    (w ++ [b]).getD (keep w.length j) false = w.getD j false := by
  by_cases h : j < w.length
  · simp [keep, h, List.getD_eq_getElem?_getD, List.getElem?_append_left]
  · rw [List.getD_eq_default w _ (by omega)]
    apply List.getD_eq_default
    simp [keep, h]

private theorem readNew (w : List Bool) (b : Bool) :
    (w ++ [b]).getD w.length false = b := by
  simp [List.getD_eq_getElem?_getD]

private theorem readOther (w : List Bool) (b : Bool) (j : ℕ) (hj : j ≠ w.length) :
    (w ++ [b]).getD j false = w.getD j false := by
  by_cases h : j < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, h]
  · rw [List.getD_eq_default w _ (by omega), List.getD_eq_default]
    simp
    omega

open MetaComplexity

private abbrev Vec (n : ℕ) := Fin n → Bool
private def val {n : ℕ} (gs : List Gate) (x : Vec n) := run gs (List.ofFn x)
private def invs (gs : List Gate) := (gs.filter fun g => g.op.eval [true] = false).length
private def owns {n : ℕ} (gs : List Gate) (f : Vec n → Bool) :=
  ∃ i : ℕ, ∀ x, (val gs x).getD i false = f x
private def tick (w : List Bool) (g : Gate) := w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
private theorem appended {n : ℕ} (gs : List Gate) (g : Gate) (x : Vec n) :
    val (gs++[g]) x = tick (val gs x) g := by simp [val,run,tick,List.foldl_append]
private theorem kept {n : ℕ} {gs : List Gate} {f : Vec n → Bool} (h : owns gs f) (g : Gate) :
    owns (gs++[g]) f := by
  obtain ⟨i,hi⟩ := h
  refine ⟨keep (n+gs.length) i,fun x => ?_⟩
  have hl : (val gs x).length=n+gs.length := by simp [val,runLength]
  rw [appended,tick,← hl,readKeep,hi]

private def blend (o a b : Bool) := if o then a || b else a && b
private def foldBits {n : ℕ} (o : Bool) (l : List (Vec n → Bool)) (f : Vec n → Bool) (x : Vec n) :=
  l.foldl (fun b g => blend o b (g x)) (f x)

private theorem combine {n : ℕ} (o : Bool) (l : List (Vec n → Bool)) (gs : List Gate) (f : Vec n → Bool)
    (hm : ok gs) (hf : owns gs f) (hl : ∀ g ∈ l, owns gs g) :
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ gs.length+l.length ∧
      ∀ x, C.eval (List.ofFn x) = foldBits o l f x := by
  induction l generalizing gs f with
  | nil =>
    obtain ⟨j,hj⟩ := hf
    exact ⟨⟨gs,j⟩,hm,by simp [Circuit.size],hj⟩
  | cons g l ih =>
    obtain ⟨i,hi⟩ := hf
    obtain ⟨j,hj⟩ := hl g (by simp)
    let q : Gate := ⟨if o then .or else .and,[i,j]⟩
    have hq : ok [q] := by
      intro a ha
      have he : a=q := by simpa using ha
      subst a
      cases o <;> simp [q]
    have hn : owns (gs++[q]) (fun x => blend o (f x) (g x)) := by
      refine ⟨n+gs.length,fun x => ?_⟩
      have hlen : (val gs x).length=n+gs.length := by simp [val,runLength]
      rw [appended,tick,← hlen,readNew]
      simp only [q,List.map_cons,List.map_nil,hi,hj]
      cases o <;> simp [blend,GateOp.eval]
    obtain ⟨C,hC,hs,he⟩ := ih (gs++[q]) _ (okAppend hm hq) hn (fun a ha => kept (hl a (by simp [ha])) q)
    exact ⟨C,hC,by simp at hs ⊢; omega,he⟩

private theorem fold_rule {n : ℕ} (o : Bool) (l : List (Vec n → Bool)) (f : Vec n → Bool) (x : Vec n) :
    foldBits o l f x = if o then f x || l.any (fun g => g x) else f x && l.all (fun g => g x) := by
  induction l generalizing f with
  | nil => cases o <;> simp [foldBits]
  | cons g l ih =>
    change foldBits o l (fun x => blend o (f x) (g x)) x = _
    rw [ih]
    cases o <;> simp [blend,Bool.and_assoc,Bool.or_assoc]

private abbrev PairC := Circuit × Circuit
private def score {n : ℕ} (c : PairC) (x : Vec n) :=
  (c.2.eval (List.ofFn x) && !(c.1.eval (List.ofFn x))).toNat
private def valid (s : ℕ) (c : PairC) := Monotone2 c.1 ∧ Monotone2 c.2 ∧ c.1.size ≤ s ∧ c.2.size ≤ s
private def guardVal {n : ℕ} (a b : List (Vec n → Bool)) (x : Vec n) (v : Bool) :=
  (v && b.all (fun f => f x) && !a.any (fun f => f x)).toNat

private theorem splitC {n : ℕ} (gs : List Gate) (o t s : ℕ) (pre : List Gate)
    (a b : List (Vec n → Bool)) (hm : ok pre) (hg : FanInTwo ⟨gs,0⟩)
    (ht : invs gs ≤ t) (hs : pre.length+gs.length+a.length+b.length+t+1 ≤ s)
    (ha : ∀ f ∈ a, owns pre f) (hb : ∀ f ∈ b, owns pre f) :
    ∃ L : List PairC, L.length ≤ 2^t ∧ (∀ c ∈ L, valid s c) ∧
      ∀ x, (L.map (fun c => score c x)).sum =
        guardVal a b x ((run gs (val pre x)).getD o false) := by
  induction gs generalizing t pre a b with
  | nil =>
    obtain ⟨A,hA,hsA,hvA⟩ := combine true a pre (fun _ => false) hm (by
      refine ⟨n+pre.length,fun x => List.getD_eq_default _ _ (by simp [val,runLength])⟩) ha
    obtain ⟨B,hB,hsB,hvB⟩ := combine false b pre (fun x => (val pre x).getD o false) hm ⟨o,fun _ => rfl⟩ hb
    refine ⟨[(A,B)],show 1 ≤ 2^t from Nat.pow_pos (by decide) (n := t),?_,?_⟩
    · intro c hc
      have hh : c=(A,B) := by simpa using hc
      subst c
      exact ⟨hA,hB,show A.size ≤ s by omega,show B.size ≤ s by omega⟩
    · intro x
      simp [score,hvA,hvB,fold_rule,guardVal,run]
  | cons g gs ih =>
    have htail : FanInTwo ⟨gs,0⟩ := fun j hj => hg j (List.mem_cons_of_mem _ hj)
    obtain ⟨hop,hl⟩ := hg g (List.mem_cons_self ..)
    by_cases hn : g.op = .not
    · have htv : invs gs+1 ≤ t := by simpa only [invs,List.filter_cons,hn,GateOp.eval,List.headD_cons,
          Bool.not_true,decide_true,ite_true,List.length_cons] using ht
      let f (x : Vec n) := (g.inputs.map (fun j => (val pre x).getD j false)).headD false
      have hf : owns pre f := by
        cases he : g.inputs with
        | nil => exact ⟨n+pre.length,fun x => by rw [List.getD_eq_default _ _ (by simp [val,runLength])]; simp [f,he]⟩
        | cons j l => exact ⟨j,by simp [f,he]⟩
      let q (z : Bool) : Gate := ⟨if z then .or else .and,[]⟩
      have hq (z) : ok (pre++[q z]) := okAppend hm (by
        intro g hg
        have he : g=q z := by simpa using hg
        subst g
        cases z <;> simp [q])
      have hv (z) (x : Vec n) (h : f x=z) : val (pre++[q z]) x = tick (val pre x) g := by
        rw [appended]
        unfold tick
        rw [hn]
        change _ = val pre x ++ [!f x]
        rw [h]
        cases z <;> rfl
      obtain ⟨L,hL,hmL,hvL⟩ := ih (t-1) (pre++[q false]) (f::a) b (hq false) htail (by omega)
        (by simp at hs ⊢; omega) (fun j hj => kept (by rcases List.mem_cons.mp hj with rfl | hj; exact hf; exact ha j hj) _)
        (fun j hj => kept (hb j hj) _)
      obtain ⟨R,hR,hmR,hvR⟩ := ih (t-1) (pre++[q true]) a (f::b) (hq true) htail (by omega)
        (by simp at hs ⊢; omega) (fun j hj => kept (ha j hj) _)
        (fun j hj => kept (by rcases List.mem_cons.mp hj with rfl | hj; exact hf; exact hb j hj) _)
      refine ⟨L++R,?_,fun c hc => (List.mem_append.mp hc).elim (hmL c) (hmR c),?_⟩
      · have he : t=t-1+1 := by omega
        rw [List.length_append,he,pow_succ]
        omega
      · intro x
        rw [List.map_append,List.sum_append,hvL,hvR]
        change _ = guardVal a b x ((run gs (tick (val pre x) g)).getD o false)
        cases hx : f x <;> simp [guardVal,hx,hv _ x hx,Bool.and_assoc]
    · have hmono : ok [g] := by
        intro j hj
        have he : j=g := by simpa using hj
        subst j
        exact ⟨by rcases hop with h | h | h; exact Or.inl h; exact Or.inr h; contradiction,hl⟩
      have ht' : invs gs ≤ t := by
        unfold invs at *
        by_cases h : g.op.eval [true] = false <;> simp [h] at ht ⊢ <;> omega
      obtain ⟨L,hL,hmL,hvL⟩ := ih t (pre++[g]) a b (okAppend hm hmono) htail ht' (by simp at hs ⊢; omega)
        (fun j hj => kept (ha j hj) _) (fun j hj => kept (hb j hj) _)
      exact ⟨L,hL,hmL,fun x => (hvL x).trans (by rw [appended]; rfl)⟩

private def cnt {n : ℕ} (f : Vec n → Bool) := (Finset.univ.filter (fun x => f x = true)).card

private theorem cnt_sum {n : ℕ} (f : Vec n → Bool) : cnt f = ∑ x, (f x).toNat := by
  rw [cnt,Finset.card_filter]
  apply Finset.sum_congr rfl
  intro x _
  cases f x <;> rfl

private theorem decomposition {n t : ℕ} (C : Circuit) (hC : FanInTwo C) (ht : invs C.gates ≤ t) :
    ∃ a b : Fin (2^t) → Circuit, (∀ i, valid (C.size+t+1) (a i,b i)) ∧
      cnt (fun x : Vec n => C.eval (List.ofFn x)) =
        ∑ i, cnt (fun x : Vec n => (b i).eval (List.ofFn x) && !(a i).eval (List.ofFn x)) := by
  classical
  obtain ⟨L,hlen,hv,he⟩ := splitC (n := n) C.gates C.output t (C.size+t+1) [] [] []
    (by intro g hg; contradiction) hC ht (by simp [Circuit.size]) (by simp) (by simp)
  let Z : Circuit := ⟨[],0⟩
  let S := L ++ List.replicate (2^t-L.length) (Z,Z)
  have hs : S.length=2^t := by simp [S]; omega
  let c (i : Fin (2^t)) := S[i.val]'(by rw [hs]; exact i.isLt)
  have hlist : List.ofFn c = S := by
    apply List.ext_getElem
    · simp [hs]
    · simp [c]
  refine ⟨fun i => (c i).1,fun i => (c i).2,?_,?_⟩
  · intro i
    have hm : c i ∈ S := List.getElem_mem ..
    rcases List.mem_append.mp hm with h | h
    · exact hv _ h
    · have hZ : c i = (Z,Z) := (List.mem_replicate.mp h).2
      change valid _ (c i)
      rw [hZ]
      exact ⟨by intro g hg; contradiction,by intro g hg; contradiction,Nat.zero_le _,Nat.zero_le _⟩
  · simp_rw [cnt_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    change _ = ∑ i, score (c i) x
    rw [← List.sum_ofFn]
    have hm : List.ofFn (fun i => score (c i) x) = S.map (fun q => score q x) := by rw [← hlist,List.map_ofFn]; rfl
    rw [hm]
    simp only [S,List.map_append,List.map_replicate,List.sum_append]
    have hz : score (Z,Z) x = 0 := by simp [score]
    simp [hz,List.sum_replicate]
    simpa [guardVal,val,run,Circuit.eval,Circuit.wires] using (he x).symm


private def play {X : Type} : ℕ → (List Bool → X) → (X → Bool) → List Bool
  | 0, _, _ => []
  | q+1, nx, f => let b := f (nx []); b :: play q (fun l => nx (b::l)) f

private theorem fold_play {X : Type} (q : ℕ) (nx : List Bool → X) (f : X → Bool) (acc : List Bool) :
    (List.range q).foldl (fun a _ => a++[f (nx a)]) acc =
      acc ++ play q (fun l => nx (acc++l)) f := by
  have h (L : List ℕ) (u : List Bool) : L.foldl (fun a _ => a++[f (nx a)]) u =
      u ++ play L.length (fun l => nx (u++l)) f := by
    induction L generalizing u with
    | nil => simp [play]
    | cons i L ih =>
      simp only [List.foldl_cons,List.length_cons,play,List.append_nil,ih,List.append_assoc,List.singleton_append]
  simpa using h (List.range q) acc

private def Can {X : Type} : ℕ → ((X → Bool) → Prop) → ((X → Bool) → ℕ) → Prop
  | 0, H, V => ∃ a, ∀ f, H f → V f = a
  | q+1,H,V => ∃ i : X, ∀ b : Bool, Can q (fun f => H f ∧ f i = b) V

private theorem constCan {X : Type} [Inhabited X] (q : ℕ) (H : (X → Bool) → Prop)
    (V : (X → Bool) → ℕ) (c : ℕ) (he : ∀ f, H f → V f = c) : Can q H V := by
  induction q generalizing H with
  | zero => exact ⟨c,he⟩
  | succ q ih => exact ⟨default,fun _ => ih _ (fun f h => he f h.1)⟩

private theorem mapCan {X : Type} {H J : (X → Bool) → Prop} {V W : (X → Bool) → ℕ} {q : ℕ}
    (h : Can q H V) (hj : ∀ f, J f → H f) (g : ℕ → ℕ) (he : ∀ f, J f → W f = g (V f)) : Can q J W := by
  induction q generalizing H J with
  | zero =>
    obtain ⟨c,hc⟩ := h
    exact ⟨g c,fun f hf => (he f hf).trans (congrArg g (hc f (hj f hf)))⟩
  | succ q ih =>
    obtain ⟨i,hi⟩ := h
    exact ⟨i,fun b => ih (hi b) (fun f hf => ⟨hj f hf.1,hf.2⟩) (fun f hf => he f hf.1)⟩

private theorem sumCan {X : Type} {H : (X → Bool) → Prop} {U V : (X → Bool) → ℕ} {a b : ℕ}
    (h : Can a H U) (k : Can b H V) : Can (a+b) H (fun f => U f+V f) := by
  induction a generalizing H with
  | zero =>
    obtain ⟨c,hc⟩ := h
    simpa using mapCan (J := H) (W := fun f => U f+V f) k (fun _ h => h) (c+·) (fun f h => by rw [hc f h])
  | succ a ih =>
    rw [Nat.succ_add]
    obtain ⟨i,hi⟩ := h
    refine ⟨i,fun b => ih (hi b) (mapCan k (fun _ h => h.1) id (fun _ _ => rfl))⟩

private theorem manyCan {X I : Type} [Inhabited X] (L : List I) (c : I → ℕ) (H : (X → Bool) → Prop)
    (V : I → (X → Bool) → ℕ) (h : ∀ i ∈ L, Can (c i) H (V i)) :
    Can (L.map c).sum H (fun f => (L.map (fun i => V i f)).sum) := by
  induction L with
  | nil => exact constCan _ _ _ 0 (by simp)
  | cons i L ih => exact sumCan (h i (by simp)) (ih (fun j hj => h j (by simp [hj])))

private theorem realize {X : Type} [Inhabited X] {H : (X → Bool) → Prop} {V : (X → Bool) → ℕ} {q : ℕ}
    (h : Can q H V) : ∃ nx : List Bool → X, ∃ out : List Bool → ℕ, ∀ f, H f → out (play q nx f) = V f := by
  induction q generalizing H with
  | zero =>
    obtain ⟨c,hc⟩ := h
    exact ⟨fun _ => default,fun _ => c,fun f hf => (hc f hf).symm⟩
  | succ q ih =>
    obtain ⟨i,hi⟩ := h
    choose nx out he using fun b => ih (hi b)
    let next : List Bool → X | [] => i | b::l => nx b l
    let res : List Bool → ℕ | [] => 0 | b::l => out b l
    exact ⟨next,res,fun f hf => he (f i) f ⟨hf,rfl⟩⟩

private def asked {X : Type} : ℕ → (List Bool → X) → (X → Bool) → List X
  | 0, _, _ => []
  | q+1,nx,f => nx [] :: asked q (fun l => nx (f (nx []) :: l)) f

private theorem asked_len {X : Type} (q : ℕ) (nx : List Bool → X) (f : X → Bool) : (asked q nx f).length=q := by
  induction q generalizing nx with
  | zero => rfl
  | succ q ih => simp [asked,ih]

private theorem indist {X : Type} (q : ℕ) (nx : List Bool → X) (f g : X → Bool)
    (h : ∀ x ∈ asked q nx f, f x=g x) : play q nx f = play q nx g := by
  induction q generalizing nx with
  | zero => rfl
  | succ q ih =>
    have he := h (nx []) (List.mem_cons_self ..)
    simp only [play,← he]
    exact congrArg (List.cons _) (ih _ (fun x hx => h x (List.mem_cons_of_mem _ hx)))

private def mono {n : ℕ} (f : Vec n → Bool) :=
  ∀ x y : Vec n, (∀ i, x i=true → y i=true) → f x=true → f y=true

private lemma mono_le {n : ℕ} {f : Vec n → Bool} (h : mono f) {x y : Vec n} (hxy : x ≤ y) :
    f x ≤ f y := by
  apply Bool.le_iff_imp.mpr
  exact h x y (fun i => Bool.le_iff_imp.mp (hxy i))

private def wt {m : ℕ} (x : Fin m → Bool) := (List.ofFn x).count true
private def layer (m k : ℕ) := Finset.univ.filter fun x : Fin m → Bool => wt x = k
private lemma cardLayer (m k : ℕ) : (layer m k).card = m.choose k := by
  let supp := fun (x : Fin m → Bool) => Finset.univ.filter fun i => x i = true
  rw [show m.choose k = ((Finset.univ : Finset (Fin m)).powersetCard k).card by simp [Finset.card_powersetCard]]
  apply Finset.card_bij (fun x _ => supp x)
  · intro x hx
    simp_all [layer,wt,supp,List.count_ofFn]
  · intro a _ b _ h
    funext i
    apply Bool.eq_iff_iff.mpr
    have := Finset.ext_iff.mp h i
    simpa [supp] using this
  · intro S hS
    let x := fun i => decide (i ∈ S)
    have hx : supp x = S := by ext; simp [x,supp]
    refine ⟨x,?_,hx⟩
    have hh := (Finset.mem_powersetCard.mp hS).2
    simpa [layer,wt,List.count_ofFn,← hh] using congrArg Finset.card hx



private theorem weight_lt {n : ℕ} {x y : Vec n} (hxy : ∀ i, x i = true → y i = true) (hne : x ≠ y) :
    wt x < wt y := by
  simp only [wt,List.count_ofFn]
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hxy i (Finset.mem_filter.mp hi).2⟩,?_⟩
  intro he
  apply hne
  funext i
  apply Bool.eq_iff_iff.mpr
  simpa using Finset.ext_iff.mp he i

private theorem flip_count {n : ℕ} (f : Vec n → Bool) (a : Vec n) :
    cnt (Function.update f a (!f a)) ≠ cnt f := by
  classical
  let g := Function.update f a (!f a)
  let E := Finset.univ.filter (fun x => f x = true)
  let B := Finset.univ.filter (fun x => g x = true)
  change B.card ≠ E.card
  cases hf : f a with
  | false =>
    have he : B = insert a E := by ext x; by_cases h : x=a <;> simp [B,E,g,h,hf,Function.update_of_ne]
    rw [he,Finset.card_insert_of_notMem (by simp [E,hf])]
    omega
  | true =>
    have he : B = E.erase a := by ext x; by_cases h : x=a <;> simp [B,E,g,h,hf,Function.update_of_ne]
    rw [he]
    exact ne_of_lt (Finset.card_erase_lt_of_mem (by simp [E,hf]))

private theorem lower {n q : ℕ} (hn : 1 ≤ n) (nx : List Bool → Vec n) (out : List Bool → ℕ)
    (hok : ∀ f, mono f → out (play q nx f)=cnt f) :
    n.choose (n/2) + n.choose (n/2-1) ≤ q := by
  classical
  let d := n/2-1
  let f (x : Vec n) := decide (d+1 ≤ wt x)
  have hmono : mono f := by
    intro x y hxy hx
    by_cases he : x=y
    · exact he ▸ hx
    · have hh := weight_lt hxy he
      simpa [f] using le_trans (of_decide_eq_true hx) hh.le
  let B := layer n d ∪ layer n (d+1)
  have hs : B ⊆ (asked q nx f).toFinset := by
    intro a ha
    have ha' : wt a = d ∨ wt a = d+1 := by simpa [B,layer] using ha
    by_contra h
    let g := Function.update f a (!f a)
    have hg : mono g := by
      intro x y hxy hx
      by_cases he : x=y
      · exact he ▸ hx
      have hh := weight_lt hxy he
      by_cases hxa : x=a
      · subst x
        have hya := Ne.symm he
        simp [g,f,Function.update_of_ne hya] at hx ⊢
        omega
      by_cases hya : y=a
      · subst y
        simp [g,f,Function.update_of_ne hxa] at hx ⊢
        omega
      · rw [show g y=f y from Function.update_of_ne hya ..]
        exact hmono x y hxy (by simpa [g,Function.update_of_ne hxa] using hx)
    have heq := indist q nx f g (fun x hx => (Function.update_of_ne (show x ≠ a from fun he => h
      (List.mem_toFinset.mpr (he ▸ hx))) ..).symm)
    exact flip_count f a ((hok g hg).symm.trans ((congrArg out heq.symm).trans (hok f hmono)))
  have hd : Disjoint (layer n d) (layer n (d+1)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    simp [layer] at hx hy
    omega
  have hc := (Finset.card_le_card hs).trans (List.toFinset_card_le _)
  rw [asked_len] at hc
  change (layer n d ∪ layer n (d+1)).card ≤ q at hc
  rw [Finset.card_union_of_disjoint hd,cardLayer,cardLayer] at hc
  by_cases h : n=1
  · subst n; simpa [d] using hc
  · have he : d+1=n/2 := by dsimp [d]; omega
    rw [he] at hc
    simpa [Nat.add_comm,d] using hc


private def total {α : Type} (l : List α) (f : α → ℕ) := (l.map f).sum

private theorem total_cons {α : Type} (a : α) (l : List α) (f : α → ℕ) :
    total (a::l) f = f a + total l f := rfl

private theorem total_congr {α : Type} (l : List α) {f g : α → ℕ} (h : ∀ a ∈ l, f a=g a) :
    total l f = total l g := congrArg List.sum (List.map_congr_left h)

private theorem total_const {α : Type} (l : List α) (k : ℕ) : total l (fun _ => k)=l.length*k := by
  induction l with
  | nil => simp [total]
  | cons a l ih => rw [total_cons,ih,List.length_cons,Nat.add_mul]; omega

private theorem total_add {α : Type} (l : List α) (f g : α → ℕ) :
    total l (fun a => f a+g a)=total l f+total l g := List.sum_map_add

private theorem total_flat {α β : Type} (l : List α) (s : α → List β) (f : β → ℕ) :
    total (l.flatMap s) f = total l (fun a => total (s a) f) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons,total,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at ih ⊢; rw [ih]

private theorem total_swap {α β : Type} (l : List α) (r : List β) (f : α → β → ℕ) :
    total l (fun x => total r (f x)) = total r (fun y => total l (fun x => f x y)) := by
  induction l with
  | nil => simp [total]
  | cons x l ih =>
    simp only [total_cons]
    rw [total_add,ih]

private def chain {h : ℕ} (l : List (Vec h)) :=
  l.Pairwise (· ≤ ·) ∧ l ≠ [] ∧ ∃ r : ℕ, 2*r+l.length=h+1 ∧
    ∀ j (hj : j < l.length), wt l[j] = r+j

private def liftB {h : ℕ} (b : Bool) (x : Vec h) : Vec (h+1) := Fin.cons b x

private theorem lift_le {h : ℕ} {b c : Bool} {x y : Vec h} (hb : b ≤ c) (hx : x ≤ y) :
    liftB b x ≤ liftB c y := by
  intro i
  exact Fin.cases hb (fun i => hx i) i

private theorem wt_lift {h : ℕ} (b : Bool) (x : Vec h) : wt (liftB b x) = wt x + b.toNat := by
  cases b <;> simp [wt,liftB,List.ofFn_succ]

private def expand {h : ℕ} : List (Vec h) → List (List (Vec (h+1)))
  | [] => []
  | a::l => [liftB false a :: (a::l).map (liftB true)] ++
    (if l=[] then [] else [l.map (liftB false)])

private theorem expand_good {h : ℕ} {l : List (Vec h)} (hl : chain l) :
    ∀ t ∈ expand l, chain t := by
  obtain ⟨hp,hn,r,hr,hw⟩ := hl
  cases l with
  | nil => contradiction
  | cons a l =>
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · have he : t=liftB false a :: (a::l).map (liftB true) := by simpa using ht
      subst t
      refine ⟨List.pairwise_cons.mpr ⟨?_,List.pairwise_map.mpr (hp.imp (lift_le (le_refl true)))⟩,by simp,r,?_,?_⟩
      · intro z hz
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
        apply lift_le (by decide)
        rcases List.mem_cons.mp hu with rfl | hu
        · rfl
        · exact (List.pairwise_cons.mp hp).1 u hu
      · simp at hr ⊢; omega
      · intro j hj
        cases j with
        | zero =>
          have hh : wt a = r+0 := hw 0 (by simp)
          change wt (liftB false a) = r+0
          rw [wt_lift,hh]; rfl
        | succ j =>
          have hh : j < (a::l).length := by simpa using hj
          rw [List.getElem_cons_succ,List.getElem_map,wt_lift,hw j hh]
          simp; omega
    · by_cases he : l=[]
      · simp [he] at ht
      · have heq : t=l.map (liftB false) := by simpa [he] using ht
        subst t
        refine ⟨List.pairwise_map.mpr ((List.pairwise_cons.mp hp).2.imp (lift_le (le_refl false))),
          by simpa using he,r+1,?_,?_⟩
        · simp at hr ⊢; omega
        · intro j hj
          have hh : j < l.length := by simpa using hj
          have hw' := hw (j+1) (by simpa using hh)
          simp only [List.getElem_cons_succ] at hw'
          rw [List.getElem_map,wt_lift,hw']
          simp; omega

private theorem expand_total {h : ℕ} (l : List (Vec h)) (f : Vec (h+1) → ℕ) :
    total (expand l) (fun t => total t f) = total l (fun x => f (liftB false x)+f (liftB true x)) := by
  rw [total_add]
  cases l with
  | nil => rfl
  | cons a l =>
    cases l <;> simp [expand,total,List.map_map,Function.comp_def]; omega

private theorem cube_sum {h : ℕ} (f : Vec (h+1) → ℕ) :
    (∑ x : Vec h, (f (liftB false x)+f (liftB true x))) = ∑ y, f y := by
  have hh := Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (h+1) => Bool))
    (fun p => f (liftB p.1 p.2)) f (fun _ => rfl)
  rw [Fintype.sum_prod_type,Fintype.sum_bool] at hh
  rw [Finset.sum_add_distrib,Nat.add_comm]
  exact hh

private theorem chains (h : ℕ) : ∃ L : List (List (Vec h)), (∀ l ∈ L, chain l) ∧
    ∀ f : Vec h → ℕ, total L (fun l => total l f) = ∑ x, f x := by
  induction h with
  | zero =>
    let z : Vec 0 := fun i => i.elim0
    refine ⟨[[z]],?_,?_⟩
    · intro l hl
      have he : l=[z] := by simpa using hl
      subst l
      refine ⟨by simp,by simp,0,by simp,?_⟩
      intro j hj
      have he : j=0 := by simpa using hj
      subst j
      simp [wt]
    · intro f
      have he : Finset.univ = {z} := by
        rw [Finset.univ_unique]
        congr 1
      rw [he]
      simp [total]
  | succ h ih =>
    obtain ⟨L,hL,ht⟩ := ih
    refine ⟨L.flatMap expand,?_,?_⟩
    · intro l hl
      obtain ⟨c,hc,hl⟩ := List.mem_flatMap.mp hl
      exact expand_good (hL c hc) l hl
    · intro f
      rw [total_flat]
      simp_rw [expand_total]
      exact (ht _).trans (cube_sum f)

private theorem chain_bounds {h : ℕ} {L : List (List (Vec h))} (hL : ∀ l ∈ L, chain l)
    (ht : ∀ f : Vec h → ℕ, total L (fun l => total l f) = ∑ x, f x) :
    L.length ≤ h.choose (h/2) ∧ total L List.length = 2^h := by
  classical
  let f (x : Vec h) : ℕ := if wt x=h/2 then 1 else 0
  have hc (l : List (Vec h)) (hl : l ∈ L) : 1 ≤ total l f := by
    obtain ⟨_,hne,r,hr,hw⟩ := hL l hl
    have hn : 0 < l.length := List.length_pos_iff.mpr hne
    have hi : h/2-r < l.length := by omega
    have hh := hw (h/2-r) hi
    have hval : f l[h/2-r] = 1 := by simp [f,hh,show r+(h/2-r)=h/2 by omega]
    apply List.single_le_sum (fun _ _ => Nat.zero_le _) 1
    exact List.mem_map.mpr ⟨_,List.getElem_mem hi,hval⟩
  constructor
  · have he := List.sum_le_sum (f := fun _ => 1) hc
    change total L (fun _ => 1) ≤ total L (fun l => total l f) at he
    rw [total_const,ht,Nat.mul_one] at he
    have hh := cardLayer h (h/2)
    rw [layer,Finset.card_filter] at hh
    exact he.trans_eq hh
  · have he := ht (fun _ => 1)
    simpa [total_const,Fintype.card_pi] using he


private theorem append_le {h : ℕ} {x y a b : Vec h} (hx : x ≤ y) (ha : a ≤ b) :
    Fin.append x a ≤ Fin.append y b := by
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [Fin.append_left] using hx j
  · simpa only [Fin.append_right] using ha j

private def matrix {h : ℕ} (L R : List (Vec h)) (f : Vec (h+h) → Bool) :=
  total L (fun x => total R (fun y => (f (Fin.append x y)).toNat))

private theorem matrixCan {h : ℕ} (L R : List (Vec h)) (hl : L.Pairwise (· ≤ ·)) (hr : R.Pairwise (· ≥ ·)) :
    Can (L.length+R.length) mono (matrix L R) := by
  induction L generalizing R with
  | nil => exact constCan _ _ _ 0 (fun _ _ => rfl)
  | cons x L ihL =>
    induction R with
    | nil => exact constCan _ _ _ 0 (fun f _ => by simp [matrix,total])
    | cons y R ihR =>
      let i := Fin.append x y
      have hl' := List.pairwise_cons.mp hl
      have hr' := List.pairwise_cons.mp hr
      change ∃ i' : Vec (h+h), ∀ b : Bool, Can ((x::L).length+R.length) (fun f => mono f ∧ f i'=b)
        (matrix (x::L) (y::R))
      refine ⟨i,?_⟩
      intro b
      cases b with
      | false =>
        have hcost : (x::L).length+R.length = L.length+(y::R).length := by simp; omega
        rw [hcost]
        apply mapCan (ihL (y::R) hl'.2 hr) (fun _ hh => hh.1) id
        intro f hf
        have hn (z : Vec h) (hz : z ∈ y::R) : f (Fin.append x z) = false := by
          apply Bool.eq_false_iff.mpr
          intro he
          have hy : z ≤ y := by rcases List.mem_cons.mp hz with rfl | hz; rfl; exact hr'.1 _ hz
          have hc := Bool.le_iff_imp.mp (mono_le hf.1 (append_le (le_refl x) hy)) he
          exact Bool.noConfusion (hf.2.symm.trans hc)
        have hZ : total (y::R) (fun z => (f (Fin.append x z)).toNat) = 0 := by
          rw [total_congr _ (g := fun _ => 0) (fun z hz => by rw [hn z hz]; rfl),total_const,Nat.mul_zero]
        simp only [matrix,total_cons (a := x),hZ,Nat.zero_add,id_eq]
      | true =>
        apply mapCan (ihR hr'.2) (fun _ hh => hh.1) (fun k => (x::L).length+k)
        intro f hf
        have ht (z : Vec h) (hz : z ∈ x::L) : f (Fin.append z y) = true := by
          have hx : x ≤ z := by rcases List.mem_cons.mp hz with rfl | hz; rfl; exact hl'.1 _ hz
          exact Bool.le_iff_imp.mp (mono_le hf.1 (append_le hx (le_refl y))) hf.2
        unfold matrix
        simp only [total_cons (a := y)]
        rw [total_add,total_congr _ (g := fun _ => 1) (fun z hz => by rw [ht z hz]; rfl),total_const,Nat.mul_one]


private theorem total_mul {α : Type} (L : List α) (f : α → ℕ) (k : ℕ) :
    total L (fun a => k*f a) = k*total L f := by
  induction L with
  | nil => simp [total]
  | cons a l ih => rw [total_cons,total_cons,ih,Nat.mul_add]

private theorem countCan (h : ℕ) : Can (2*h.choose (h/2)*2^h) mono (@cnt (h+h)) := by
  classical
  obtain ⟨L,hL,hT⟩ := chains h
  obtain ⟨hc,hv⟩ := chain_bounds hL hT
  let rowCost (l : List (Vec h)) := total L (fun r => l.length+r.length)
  let V (l : List (Vec h)) (f : Vec (h+h) → Bool) := total L (fun r => matrix l r.reverse f)
  have row (l : List (Vec h)) (hl : l ∈ L) : Can (rowCost l) mono (V l) := by
    apply manyCan L (fun r => l.length+r.length) mono (fun r => matrix l r.reverse)
    intro r hr
    have hp : r.reverse.Pairwise (· ≥ ·) := List.pairwise_reverse.mpr (hL r hr).1
    simpa using matrixCan l r.reverse (hL l hl).1 hp
  have hh := manyCan L rowCost mono V row
  have hbudget : total L rowCost ≤ 2*h.choose (h/2)*2^h := by
    have he (l : List (Vec h)) : rowCost l = L.length*l.length+2^h := by
      dsimp only [rowCost]
      rw [total_add,total_const,hv]
    have hcost : total L rowCost = 2*L.length*2^h := by
      rw [total_congr L (fun l _ => he l),total_add,total_mul,total_const,hv]
      ring
    rw [hcost]
    gcongr
  have heq (f : Vec (h+h) → Bool) : total L (fun l => V l f) = cnt f := by
    have hrev (l r : List (Vec h)) : matrix l r.reverse f = matrix l r f := by
      unfold matrix
      apply total_congr
      intro x _
      simp [total,List.map_reverse]
    have hrow (l : List (Vec h)) : V l f = total l (fun x => ∑ y : Vec h, (f (Fin.append x y)).toNat) := by
      change total L _ = _
      rw [total_congr L (fun r _ => hrev l r)]
      unfold matrix
      rw [total_swap]
      exact total_congr l (fun x _ => hT (fun y => (f (Fin.append x y)).toNat))
    simp only [hrow,hT,cnt_sum]
    rw [← Fintype.sum_prod_type (fun p : Vec h × Vec h => (f (Fin.append p.1 p.2)).toNat)]
    exact Fintype.sum_equiv (Fin.appendEquiv h h) _ _ (fun _ => rfl)
  obtain ⟨extra,hex⟩ := Nat.exists_eq_add_of_le hbudget
  rw [hex]
  have hz := constCan extra (@mono (h+h)) (fun _ => 0) 0 (fun _ _ => rfl)
  exact mapCan (sumCan hh hz) (fun _ h => h) id (fun f _ => by simpa [total] using (heq f).symm)

private theorem upper (n : ℕ) (hn : 2 ∣ n) :
    ∃ nx : List Bool → Vec n, ∃ out : List Bool → ℕ, ∀ f, mono f →
      out (play (2*(n/2).choose (n/2/2)*2^(n/2)) nx f) = cnt f := by
  obtain ⟨h,rfl⟩ := hn
  have he : 2*h=h+h := by omega
  rw [he]
  have hh : (h+h)/2=h := by omega
  rw [hh]
  exact realize (countCan h)

end PEqualNP.Outside.L_meta_171424

theorem PEqualNP.Outside.L_meta_171424 : ∀ (n T q : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) (nxt : List Bool → (Fin n → Bool)) (out : List Bool → ℕ),
  let mono : ((Fin n → Bool) → Bool) → Prop := fun f =>
    ∀ x y : Fin n → Bool, (∀ i, x i = true → y i = true) → f x = true → f y = true
  let cnt : ((Fin n → Bool) → Bool) → ℕ := fun f =>
    (Finset.univ.filter (fun x : Fin n → Bool => f x = true)).card
  (PEqualNP.MetaComplexity.FanInTwo C → (C.gates.filter (fun g => g.op.eval [true] = false)).length ≤ T →
    ∃ a b : Fin (2 ^ T) → PEqualNP.CircuitLowerBounds.Circuit,
      (∀ i, PEqualNP.MetaComplexity.Monotone2 (a i) ∧ PEqualNP.MetaComplexity.Monotone2 (b i) ∧
        (a i).size ≤ C.size + T + 1 ∧ (b i).size ≤ C.size + T + 1) ∧
      cnt (fun x => C.eval (List.ofFn x)) =
        ∑ i, cnt (fun x => (b i).eval (List.ofFn x) && !(a i).eval (List.ofFn x))) ∧
  (2 ∣ n → ∃ (nxt' : List Bool → (Fin n → Bool)) (out' : List Bool → ℕ),
    ∀ f, mono f →
      out' ((List.range (2 * (n / 2).choose (n / 2 / 2) * 2 ^ (n / 2))).foldl
        (fun acc _ => acc ++ [f (nxt' acc)]) []) = cnt f) ∧
  (1 ≤ n →
    (∀ f, mono f → out ((List.range q).foldl (fun acc _ => acc ++ [f (nxt acc)]) []) = cnt f) →
    n.choose (n / 2) + n.choose (n / 2 - 1) ≤ q) := by
  intro n T q C nxt out mono cnt
  refine ⟨fun hC ht => L_meta_171424.decomposition (n := n) C hC ht,?_,?_⟩
  · intro hn
    obtain ⟨nx,res,he⟩ := L_meta_171424.upper n hn
    refine ⟨nx,res,fun f hf => ?_⟩
    simpa only [L_meta_171424.fold_play,List.nil_append,cnt,L_meta_171424.cnt] using he f hf
  · intro hn hc
    apply L_meta_171424.lower hn nxt out
    intro f hf
    simpa only [L_meta_171424.fold_play,List.nil_append,cnt,L_meta_171424.cnt] using hc f hf
