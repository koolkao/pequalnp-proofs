import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_819

open PEqualNP.CircuitLowerBounds

private abbrev Inp (m : ℕ) := {x : List Bool // x.length = m}
private def enc {m : ℕ} (x : Inp m) := x.val ++ x.val.map (!·)
private theorem encLen {m : ℕ} (x : Inp m) : (enc x).length = 2*m := by
  simp [enc, x.property, two_mul]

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

private def Known {m : ℕ} (gs : List Gate) (d : ℕ) (P : Inp m → Prop) :=
  ∃ i, i < 2*m + gs.length ∧ (traceG gd gs (List.replicate (2*m) 0)).getD i 0 ≤ d ∧
    ∀ x, (traceG gb gs (enc x)).getD i false = true ↔ P x

private def Good (gs : List Gate) := ∀ g ∈ gs, g.op = .and ∨ g.op = .or
private def Next (g h : List Gate) (n : ℕ) :=
  ∃ t, h = g ++ t ∧ Good t ∧ t.length ≤ n

private theorem same (g : List Gate) : Next g g 0 :=
  ⟨[], by simp, by simp [Good], by simp⟩

private theorem chain {g h l : List Gate} {a b c : ℕ} (p : Next g h a)
    (q : Next h l b) (bound : a+b ≤ c) : Next g l c := by
  obtain ⟨s,rfl,hs,ha⟩ := p
  obtain ⟨t,rfl,ht,hb⟩ := q
  refine ⟨s++t, List.append_assoc .., ?_, by simp; omega⟩
  intro i hi
  exact (List.mem_append.mp hi).elim (hs i) (ht i)

private theorem trApp {α} (fn : List α → Gate → α) (g t) (w : List α) :
    traceG fn (g++t) w = traceG fn t (traceG fn g w) := by simp [traceG]

private theorem carry {m : ℕ} {g h : List Gate} {n d : ℕ} (p : Next g h n)
    {P : Inp m → Prop} (hf : Known g d P) : Known h d P := by
  obtain ⟨t,rfl,_,_⟩ := p
  obtain ⟨i,hi,hd,he⟩ := hf
  refine ⟨i, by simp; omega, ?_, fun x => ?_⟩
  · rw [trApp,trOld _ _ _ _ (by simpa [trLen] using hi)]
    exact hd
  · rw [trApp,trOld _ _ _ _ (by simpa [trLen,encLen] using hi)]
    exact he x

private theorem collect {a : Type} [Fintype a] (n : ℕ) (g : List Gate)
    (P : a → List Gate → Prop)
    (keep : ∀ i {h l u}, Next h l u → P i h → P i l)
    (one : ∀ i h u, Next g h u → ∃ l, Next h l n ∧ P i l) :
    ∃ h, Next g h (Fintype.card a*n) ∧ ∀ i, P i h := by
  classical
  have aux (s : Finset a) : ∃ h, Next g h (s.card*n) ∧ ∀ i ∈ s, P i h := by
    induction s using Finset.induction_on with
    | empty => exact ⟨g,by simpa using same g,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨h,hg,hp⟩ := ih
      obtain ⟨l,hl,lp⟩ := one i h _ hg
      refine ⟨l,chain hg hl (by simp [hi,add_mul]),?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hjs
      · exact lp
      · exact keep j hl (hp j hjs)
  simpa using aux Finset.univ

private theorem foldMax (l : List ℕ) (d : ℕ) (h : ∀ i ∈ l, i ≤ d) : l.foldr max 0 ≤ d := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih => exact max_le (h _ (by simp)) (ih (fun i hi => h _ (by simp [hi])))

private theorem lastVal {α} (w : List α) (a v : α) : (w++[a]).getD w.length v = a := by
  simp [List.getD_eq_getElem?_getD]

private theorem joinG {m : ℕ} {a : Type} [Fintype a] (g : List Gate) (d : ℕ)
    (P : a → Inp m → Prop) (v : ∀ i, Known g d (P i)) (b : Bool) :
    ∃ h, Next g h 1 ∧ Known h (d+1) (fun x => if b then ∀ i, P i x else ∃ i, P i x) := by
  classical
  choose idx _ dep val using v
  let wires := Finset.univ.toList.map idx
  let gate : Gate := ⟨if b then .and else .or, wires⟩
  refine ⟨g++[gate], ⟨_,rfl,?_,by simp⟩, 2*m+g.length,by simp,?_,?_⟩
  · intro z hz
    obtain rfl := List.mem_singleton.mp hz
    cases b <;> simp [gate]
  · rw [trApp]
    change ((traceG gd g _ ) ++ [_]).getD _ 0 ≤ _
    rw [show 2*m+g.length = (traceG gd g (List.replicate (2*m) 0)).length by simp [trLen]]
    rw [lastVal]
    apply Nat.succ_le_succ
    apply foldMax
    intro y hy
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
    exact dep i
  · intro x
    rw [trApp]
    change ((traceG gb g (enc x)) ++ [_]).getD _ false = true ↔ _
    rw [show 2*m+g.length = (traceG gb g (enc x)).length by simp [trLen,encLen]]
    rw [lastVal]
    simp only [List.getD_eq_getElem?_getD] at val
    cases b <;> simp [gb,gate,wires,GateOp.eval,List.any_eq_true,List.all_eq_true,val]

private theorem both {m : ℕ} {a : Type} [Fintype a] (g : List Gate) (d : ℕ)
    (P : a → Inp m → Prop) (v : ∀ i, Known g d (P i)) :
    ∃ h, Next g h 1 ∧ Known h (d+1) (fun x => ∀ i, P i x) := by
  simpa using joinG g d P v true

private theorem eitherG {m : ℕ} {a : Type} [Fintype a] (g : List Gate) (d : ℕ)
    (P : a → Inp m → Prop) (v : ∀ i, Known g d (P i)) :
    ∃ h, Next g h 1 ∧ Known h (d+1) (fun x => ∃ i, P i x) := by
  simpa using joinG g d P v false

private theorem tableG {m B q : ℕ} (g : List Gate) (d : ℕ)
    (v : Fin B → Inp m → Fin q) (ready : ∀ i z, Known g d (fun x => v i x = z))
    (F : (Fin B → Fin q) → Prop) :
    ∃ h, Next g h (q^B+1) ∧ Known h (d+2) (fun x => F (fun i => v i x)) := by
  classical
  let M (a : Fin B → Fin q) (x : Inp m) := ∀ i, v i x = a i
  obtain ⟨h,hh,hm⟩ := collect 1 g (fun a l => Known l (d+1) (M a))
    (fun _ {_ _ _} p hp => carry p hp)
    (fun a l _ p => both l d (fun i x => v i x = a i) (fun i => carry p (ready i _)))
  obtain ⟨l,hl,he⟩ := eitherG h (d+1) (fun a : {a // F a} => M a.val) (fun i => hm i.val)
  refine ⟨l,chain hh hl (by simp),?_⟩
  convert he using 1
  funext x
  apply propext
  constructor
  · intro hx
    exact ⟨⟨_,hx⟩,fun _ => rfl⟩
  · rintro ⟨a,ha⟩
    exact (funext ha) ▸ a.property

private def res (q : ℕ) (hq : 0 < q) (v : ℕ) : Fin q := ⟨v%q,Nat.mod_lt _ hq⟩

private theorem tree {m B q : ℕ} (hq : 0 < q) (hB : 0 < B) (k : ℕ) (g : List Gate) (d : ℕ)
    (v : Fin (B^k) → Inp m → ℕ)
    (ready : ∀ i z, Known g d (fun x => res q hq (v i x) = z)) :
    ∃ h, Next g h (k * B^k * q * (q^B+1)) ∧
      ∀ z, Known h (d+2*k) (fun x => res q hq (∑ i, v i x) = z) := by
  classical
  induction k generalizing g d with
  | zero =>
    refine ⟨g, by simpa using same g, fun z => ?_⟩
    change Known g (d+2*0) (fun x => res q hq (∑ i : Fin 1, v i x) = z)
    simpa [Fin.sum_univ_one] using ready (0 : Fin 1) z
  | succ k ih =>
    let ix (i : Fin (B^k)) (j : Fin B) := Fin.cast (pow_succ B k).symm (finProdFinEquiv (i,j))
    let w (i : Fin (B^k)) (x : Inp m) := ∑ j, v (ix i j) x
    obtain ⟨h,hh,hw⟩ := collect (q^B+1) g
      (fun a : Fin (B^k) × Fin q => fun l => Known l (d+2) (fun x => res q hq (w a.1 x) = a.2))
      (fun _ {_ _ _} p hp => carry p hp) (by
        intro a l u p
        obtain ⟨l',p',hp⟩ := tableG l d (fun j x => res q hq (v (ix a.1 j) x))
          (fun j z => carry p (ready _ z)) (fun t => res q hq (∑ i, (t i).val) = a.2)
        refine ⟨l',p',?_⟩
        convert hp using 1
        funext x
        simp only [Fin.ext_iff,res,w]
        rw [← Finset.sum_nat_mod])
    obtain ⟨l,hl,ht⟩ := ih h (d+2) w (fun i z => hw (i,z))
    have inc : B^k ≤ B^(k+1) := Nat.pow_le_pow_right hB (by omega)
    refine ⟨l,chain hh hl ?_,fun z => ?_⟩
    · simp only [Fintype.card_prod,Fintype.card_fin]
      calc
        _ = (k+1)*B^k*q*(q^B+1) := by ring
        _ ≤ _ := by gcongr
    · have sumEq (x : Inp m) : ∑ i, w i x = ∑ i, v i x := by
        unfold w
        rw [← Fintype.sum_prod_type (f := fun a : Fin (B^k) × Fin B => v (ix a.1 a.2) x)]
        apply Fintype.sum_equiv (finProdFinEquiv.trans (finCongr (pow_succ B k).symm))
        intro a
        rfl
      simpa only [sumEq,show d+2+2*k = d+2*(k+1) by omega] using ht z

private theorem distinguish {Q m a b : ℕ} (big : (Q+1)*m < 2^Q)
    (ha : a ≤ m) (hb : b ≤ m) (sameR : ∀ q, 0 < q → q ≤ Q → a%q = b%q) : a = b := by
  suffices small : ∀ u v : ℕ, u < v → v ≤ m → (∀ q, 0 < q → q ≤ Q → u%q = v%q) → False by
    rcases lt_trichotomy a b with h | h | h
    · exact (small _ _ h hb sameR).elim
    · exact h
    · exact (small _ _ h ha (fun q hp hq => (sameR q hp hq).symm)).elim
  intro u v huv hvm hh
  have dq (q : ℕ) (hp : 0 < q) (hle : q ≤ Q) : q ∣ v-u :=
    (Nat.modEq_iff_dvd' huv.le).mp (hh q hp hle)
  have bc (i : ℕ) (hi : i ∈ Finset.range (Q+1)) : Q.choose i ≤ m := by
    have pos := Nat.choose_pos (show i ≤ Q by simpa using hi)
    apply le_trans (Nat.le_of_dvd (Nat.sub_pos_of_lt huv) ?_) (by omega : v-u ≤ m)
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p k pp hd
    have h1 := (pp.pow_dvd_iff_le_factorization pos.ne').mp hd
    have h2 := h1.trans (Nat.factorization_choose_le_log (n := Q))
    by_cases hQ : Q = 0
    · subst Q
      simp at h2
      simp [h2]
    exact dq _ (pow_pos pp.pos _) ((Nat.pow_le_pow_right pp.pos h2).trans
      (Nat.pow_log_le_self _ hQ))
  have sumle := Finset.sum_le_sum bc
  rw [Nat.sum_range_choose] at sumle
  simpa using (show ¬ (2^Q ≤ (Q+1)*m) from Nat.not_le.mpr big) (by simpa using sumle)

private def digit {m : ℕ} (i : ℕ) (x : Inp m) := x.val.getD i false

private theorem literal {m i : ℕ} (hi : i < m) (b : Bool) :
    Known [] 1 (fun x : Inp m => digit i x = b) := by
  cases b with
  | true =>
    refine ⟨i, by simp; omega, ?_, fun x => ?_⟩
    · simp [traceG,List.getD_eq_getElem?_getD,show i < 2*m by omega]
    · have hi' : i < x.val.length := by rwa [x.property]
      simp [traceG,enc,digit,List.getD_eq_getElem?_getD,List.getElem?_append_left hi']
  | false =>
    refine ⟨m+i, by simp; omega, ?_, fun x => ?_⟩
    · simp [traceG,List.getD_eq_getElem?_getD,show m+i < 2*m by omega]
    · have hi' : i < x.val.length := by rwa [x.property]
      have hge : x.val.length ≤ m+i := by rw [x.property]; omega
      simp [traceG,enc,digit,List.getD_eq_getElem?_getD,List.getElem?_append_right hge,
        x.property,List.getElem?_eq_getElem hi']

private theorem seed (m : ℕ) : ∃ g, Next [] g 2 ∧
    ∀ (i : ℕ) (P : Bool → Prop), Known g 1 (fun x : Inp m => P (digit i x)) := by
  classical
  obtain ⟨g,p,hg⟩ := both ([] : List Gate) 0 (fun (_ : Fin 0) (_ : Inp m) => False)
    (fun i => i.elim0)
  obtain ⟨h,q,hh⟩ := eitherG g 0 (fun (_ : Fin 0) (_ : Inp m) => True) (fun i => i.elim0)
  have yes : Known h 1 (fun _ : Inp m => True) := by simpa using carry q hg
  have no : Known h 1 (fun _ : Inp m => False) := by simpa using hh
  have ph := chain p q (le_refl _)
  refine ⟨h,ph,fun i P => ?_⟩
  by_cases hi : i < m
  · by_cases h0 : P false <;> by_cases h1 : P true
    · convert yes using 1
      funext x
      cases digit i x <;> simp [*]
    · convert carry ph (literal hi false) using 1
      funext x
      cases digit i x <;> simp [*]
    · convert carry ph (literal hi true) using 1
      funext x
      cases digit i x <;> simp [*]
    · convert no using 1
      funext x
      cases digit i x <;> simp [*]
  · have he (x : Inp m) : digit i x = false := by
      simp [digit,List.getD_eq_getElem?_getD,List.getElem?_eq_none (by rw [x.property]; omega : x.val.length ≤ i)]
    simp only [he]
    by_cases h0 : P false
    · simpa [h0] using yes
    · simpa [h0] using no

private theorem sumBits (n : ℕ) (l : List Bool) (hi : l.length ≤ n) :
    (∑ i : Fin n, (l.getD i false).toNat) = l.count true := by
  induction n generalizing l with
  | zero =>
    have e : l = [] := List.length_eq_zero_iff.mp (by omega)
    simp [e]
  | succ n ih =>
    cases l with
    | nil => simp [List.getD_eq_getElem?_getD]
    | cons b l =>
      rw [Fin.sum_univ_succ]
      change b.toNat + (∑ i : Fin n, (l.getD i false).toNat) = _
      rw [ih l (by simpa using hi)]
      cases b <;> simp [Nat.add_comm]

private theorem assemble {m B k Q t : ℕ} (hB : 0 < B) (pad : m ≤ B^k)
    (big : (Q+1)*m < 2^Q) :
    ∃ C : Circuit, Good C.gates ∧
      (∀ x : Inp m, C.eval (enc x) = true ↔ t ≤ x.val.count true) ∧
      C.size ≤ 2 + Q*(k*B^k*Q*(Q^B+1)) + (m+1) + 1 ∧ C.depth (2*m) ≤ 1+2*k+2 := by
  classical
  obtain ⟨g,pg,seeded⟩ := seed m
  let q (i : Fin Q) := i.val+1
  have qp (i : Fin Q) : 0 < q i := Nat.succ_pos _
  have qle (i : Fin Q) : q i ≤ Q := i.isLt
  let f (x : Inp m) := x.val.count true
  obtain ⟨h,ph,hr⟩ := collect (k*B^k*Q*(Q^B+1)) g
    (fun i : Fin Q => fun l => ∀ z, Known l (1+2*k) (fun x => res (q i) (qp i) (f x) = z))
    (fun _ {_ _ _} p hp z => carry p (hp z)) (by
      intro i l u p
      obtain ⟨l',p',r⟩ := tree (qp i) hB k l 1 (fun j x => (digit j.val x).toNat)
        (fun j z => carry p (seeded j.val (fun b => res (q i) (qp i) b.toNat = z)))
      refine ⟨l',chain p' (same l') ?_,fun z => ?_⟩
      · rw [Nat.add_zero]
        gcongr <;> exact qle i
      · have he (x : Inp m) : (∑ j : Fin (B^k), (digit j.val x).toNat) = f x :=
          sumBits _ _ (x.property.trans_le pad)
        simpa only [he] using r z)
  let Hit (s : Fin (m+1)) (x : Inp m) := ∀ i : Fin Q,
    res (q i) (qp i) (f x) = res (q i) (qp i) s.val
  obtain ⟨l,pl,hs⟩ := collect 1 h (fun s => fun l => Known l (1+2*k+1) (Hit s))
    (fun _ {_ _ _} p hp => carry p hp) (fun s l _ p =>
      both l _ _ (fun i => carry p (hr i (res (q i) (qp i) s.val))))
  obtain ⟨l',pl',out⟩ := eitherG l _ (fun s : {s : Fin (m+1) // t ≤ s.val} => Hit s.val)
    (fun s => hs s.val)
  obtain ⟨w,_,wd,wv⟩ := out
  obtain ⟨a,ea,ga,la⟩ := chain (chain (chain pg ph (le_refl _)) pl (le_refl _)) pl' (le_refl _)
  simp only [List.nil_append] at ea
  subst a
  refine ⟨⟨l',w⟩,ga,fun x => (wv x).trans ?_,by simpa [Circuit.size] using la,wd⟩
  have fm : f x ≤ m := (List.count_le_length).trans_eq x.property
  constructor
  · rintro ⟨s,hs'⟩
    have he : f x = s.val.val := distinguish big fm (by omega) (by
      intro j hj hQ
      let i : Fin Q := ⟨j-1, by omega⟩
      have e : q i = j := by dsimp [q,i]; omega
      simpa only [res, e] using congrArg Fin.val (hs' i))
    change t ≤ f x
    rw [he]
    exact s.property
  · intro ht
    exact ⟨⟨⟨f x,by omega⟩,ht⟩,fun _ => rfl⟩

private theorem linPow (n : ℕ) : n+1 ≤ 2^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ]; omega

private theorem polyPow (n : ℕ) : (n+1)^4 ≤ 4096*2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    by_cases hn : n < 8
    · interval_cases n <;> decide
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 8 ≤ n by omega)
    rw [pow_succ (a := 2)]
    calc
      _ ≤ ((8+j)+1)^4 * 2 := by
        ring_nf
        omega
      _ ≤ _ := by omega

private theorem tableExp (v : ℕ) : (v+4)*2^(v/4+1) ≤ 2^v + 48 := by
  suffices hi : ∀ w : ℕ, 8 ≤ w → (w+4)*2^(w/4+1) ≤ 2^w by
    by_cases hv : 8 ≤ v
    · exact le_trans (hi v hv) (by omega)
    · interval_cases v <;> decide
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw
    by_cases h' : w < 12
    · interval_cases w <;> decide
    let j := w-4
    have ej : w = j+4 := by dsimp [j]; omega
    have bound := ih j (by omega) (by omega)
    rw [ej,Nat.add_div_right _ (by decide : 0 < 4),pow_succ (a := 2) (n := j/4+1),
      pow_add (a := 2) (m := j) (n := 4)]
    have mult := Nat.mul_le_mul_right (2^(j/4+1)) (show j+4+4 ≤ 8*(j+4) by omega)
    norm_num only [Nat.reducePow]
    nlinarith only [mult,bound]

private theorem parameters (m : ℕ) (hm : 16 ≤ m) :
    ∃ B k Q : ℕ, 0 < B ∧ m ≤ B^k ∧ (Q+1)*m < 2^Q ∧
      2 + Q*(k*B^k*Q*(Q^B+1)) + (m+1) + 1 ≤ (2^72)*m^3 ∧
      (1+2*k+2)*Nat.log 2 (Nat.log 2 m) ≤ (2^72)*Nat.log 2 m := by
  let L := Nat.log 2 m
  let K := Nat.log 2 L
  let s := K/4+1
  let B := 2^s
  let k := L/s+1
  let Q := 4*(L+1)
  have mpos : 0 < m := by omega
  have lowL : 4 ≤ L := by
    exact (Nat.le_log_iff_pow_le (by decide) mpos.ne').mpr hm
  have Lpos : 0 < L := by omega
  have sPos : 0 < s := Nat.succ_pos _
  have bPos : 0 < B := pow_pos (by decide) _
  have pL : 2^L ≤ m := Nat.pow_log_le_self 2 mpos.ne'
  have lM : m < 2^(L+1) := Nat.lt_pow_succ_log_self (by decide) _
  have pK : 2^K ≤ L := Nat.pow_log_le_self 2 Lpos.ne'
  have lL : L < 2^(K+1) := Nat.lt_pow_succ_log_self (by decide) _
  have dlow : L/s*s ≤ L := Nat.div_mul_le_self _ _
  have remn := Nat.mod_add_div L s
  have remLt := Nat.mod_lt L sPos
  have sklo : L+1 ≤ s*k := by dsimp [k]; rw [Nat.mul_add]; omega
  have skhi : s*k ≤ L+s := by dsimp [k]; rw [Nat.mul_add,Nat.mul_comm s (L/s)]; omega
  have bk : B^k = 2^(s*k) := (pow_mul 2 s k).symm
  have pad : m ≤ B^k := by rw [bk]; exact lM.le.trans (Nat.pow_le_pow_right (by decide) sklo)
  have capacity : B^k ≤ m*B := by
    rw [bk]
    calc
      _ ≤ 2^(L+s) := Nat.pow_le_pow_right (by decide) skhi
      _ = 2^L * B := pow_add ..
      _ ≤ _ := Nat.mul_le_mul_right _ pL
  have qBound : Q+1 ≤ 8*2^L := by have h := linPow L; dsimp [Q]; omega
  have big : (Q+1)*m < 2^Q := by
    calc
      _ < (8*2^L)*2^(L+1) := Nat.mul_lt_mul_of_le_of_lt qBound lM (by positivity)
      _ = 2^((3+L)+(L+1)) := by rw [pow_add 2 (3+L),pow_add 2 3]; rfl
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by dsimp [Q]; omega)
  have bb : B ≤ 2*(L+1) := by
    have h := Nat.pow_le_pow_right (n := 2) (by decide) (show s ≤ K+1 by dsimp [s]; omega)
    rw [pow_succ 2 K] at h
    dsimp [B]
    omega
  have table : Q^B ≤ 2^48 * m := by
    have qb : Q ≤ 2^(K+4) := by
      rw [show K+4 = (K+1)+3 by omega,pow_add 2 (K+1)]
      dsimp [Q]
      omega
    calc
      Q^B ≤ (2^(K+4))^B := Nat.pow_le_pow_left qb B
      _ = 2^((K+4)*B) := (pow_mul ..).symm
      _ ≤ 2^(L+48) := Nat.pow_le_pow_right (by decide) ((tableExp K).trans (by omega))
      _ = 2^48 * 2^L := by rw [pow_add,Nat.mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ pL
  refine ⟨B,k,Q,bPos,pad,big,?_,?_⟩
  · have kk : k ≤ L+1 := Nat.succ_le_succ (Nat.div_le_self ..)
    have ht : Q^B+1 ≤ (2^48+1)*m := by rw [Nat.add_mul]; omega
    have poly := (polyPow L).trans (Nat.mul_le_mul_left 4096 pL)
    have cost : Q*(k*B^k*Q*(Q^B+1)) ≤ 32*(2^48+1)*4096*m^3 := by
      calc
        _ ≤ Q*((L+1)*(m*(2*(L+1)))*Q*((2^48+1)*m)) := by
          gcongr
          exact capacity.trans (Nat.mul_le_mul_left _ bb)
        _ = 32*(2^48+1)*((L+1)^4)*m^2 := by dsimp [Q]; ring
        _ ≤ 32*(2^48+1)*(4096*m)*m^2 := by gcongr
        _ = _ := by ring
    have msmall : m ≤ m^3 := by simpa using Nat.pow_le_pow_right mpos (by decide : 1 ≤ 3)
    omega
  · have ks : K ≤ 4*s := by dsimp [s]; omega
    have kl := Nat.log_le_self 2 L
    change K ≤ L at kl
    have mult := Nat.mul_le_mul_left (L/s) ks
    change (1+2*k+2)*K ≤ (2^72)*L
    dsimp [k]
    nlinarith only [mult,dlow,kl]

end PEqualNP.Outside.L_clb_819

theorem PEqualNP.Outside.L_clb_819 : ∃ c : ℕ, ∀ (m t : ℕ), 16 ≤ m →
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧
    (∀ x : List Bool, x.length = m → (C.eval (x ++ x.map (fun b => !b)) = true ↔ t ≤ x.count true)) ∧
    C.size ≤ c * m ^ 3 ∧
    C.depth (2 * m) * Nat.log 2 (Nat.log 2 m) ≤ c * Nat.log 2 m := by
  refine ⟨2^72, fun m t hm => ?_⟩
  obtain ⟨B,k,Q,hB,pad,big,sz,dp⟩ := L_clb_819.parameters m hm
  obtain ⟨C,good,he,hs,hd⟩ := L_clb_819.assemble (t := t) hB pad big
  exact ⟨C,good,fun x hx => he ⟨x,hx⟩,hs.trans sz,
    (Nat.mul_le_mul_right _ hd).trans dp⟩
