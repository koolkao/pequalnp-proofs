import PEqualNP.Defs
import Mathlib.Combinatorics.Hall.Basic

namespace PEqualNP.Outside.L_lib_395_aux

abbrev S (n : Nat) := Fin n → Bool

def Fwd {I : Type} {n : Nat} (A B : I → S n) :=
  ∀ (j : Fin n) x y, (∀ k, j ≤ k → A x k = A y k) →
    (∀ k, k < j → B x k = B y k) → B x j = B y j

def Bwd {I : Type} {n : Nat} (A B : I → S n) :=
  ∀ (j : Fin n) x y, (∀ k, k ≤ j → A x k = A y k) →
    (∀ k, j < k → B x k = B y k) → B x j = B y j

def cons {n : Nat} (b : Bool) (s : S n) : S (n+1) := Fin.cons b s
def tail {n : Nat} (s : S (n+1)) : S n := fun k => s k.succ

theorem cons_eta {n : Nat} (s : S (n+1)) : cons (s 0) (tail s) = s := Fin.cons_self_tail s
theorem tail_cons {n : Nat} (b : Bool) (s : S n) : tail (cons b s) = s := by funext i; simp [tail,cons]
theorem head_cons {n : Nat} (b : Bool) (s : S n) : cons b s 0 = b := rfl

theorem state_ext {n : Nat} {s t : S (n+1)} (hh : s 0 = t 0) (ht : tail s = tail t) : s = t := by
  rw [← cons_eta s, hh, ht, cons_eta]

theorem switch {n : Nat} (f : S (n+1) ≃ S (n+1)) :
    ∃ sel : S n → Bool, ∀ b : Bool, Function.Bijective
      (fun u => tail (f (cons (xor (sel u) b) u))) := by
  classical
  let A := S n
  let nb (x : A) : Finset A := Finset.univ.image fun b : Bool => tail (f (cons b x))
  have hall (s : Finset A) : s.card ≤ (s.biUnion nb).card := by
    let enc := fun z : Bool × A => (f (cons z.1 z.2) 0, tail (f (cons z.1 z.2)))
    have hm : Set.MapsTo enc ↑((Finset.univ : Finset Bool) ×ˢ s)
        ↑((Finset.univ : Finset Bool) ×ˢ s.biUnion nb) := by
      intro z hz
      apply Finset.mem_product.mpr
      refine ⟨Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨z.2, (Finset.mem_product.mp hz).2, ?_⟩⟩
      exact Finset.mem_image_of_mem _ (Finset.mem_univ z.1)
    have hi : Function.Injective enc := by
      intro a b he
      have hh := f.injective (state_ext (congrArg Prod.fst he) (congrArg Prod.snd he))
      exact Prod.ext (congrArg (· 0) hh) (by simpa only [tail_cons] using congrArg tail hh)
    have hc := Finset.card_le_card_of_injOn enc hm hi.injOn
    simp only [Finset.card_product, Finset.card_univ, Fintype.card_bool] at hc
    omega
  have he : (∀ s : Finset A, s.card ≤ (s.biUnion nb).card) ↔ ∃ g : A → A, Function.Injective g ∧ ∀ u, g u ∈ nb u := Finset.all_card_le_biUnion_card_iff_existsInjective' nb
  obtain ⟨g, hg, hn⟩ := he.mp hall
  have hex u : ∃ b, tail (f (cons b u)) = g u := by
    obtain ⟨b,_,hb⟩ := Finset.mem_image.mp (hn u)
    exact ⟨b,hb⟩
  choose sel hs using hex
  refine ⟨sel, ?_⟩
  intro b
  apply Finite.injective_iff_bijective.mp
  cases b with
  | false => simpa only [Bool.xor_false, hs] using hg
  | true =>
    simp only [Bool.xor_true]
    intro u v huv
    obtain ⟨z,hz⟩ := (Finite.surjective_of_injective hg) (tail (f (cons (!(sel u)) u)))
    have diff (a : A) (ha : tail (f (cons (sel z) z)) = tail (f (cons (!(sel a)) a))) :
        f (cons (sel z) z) 0 ≠ f (cons (!(sel a)) a) 0 := by
      intro he
      have hh := f.injective (state_ext he ha)
      have hza : z = a := by simpa only [tail_cons] using congrArg tail hh
      subst a
      have hh' := congrArg (· 0) hh
      simp only [head_cons] at hh'
      exact (by decide : ∀ b : Bool, b ≠ !b) _ hh'
    have hz' := (hs z).trans hz
    have d₁ := diff u hz'
    have d₂ := diff v (hz'.trans huv)
    have same : f (cons (!sel u) u) 0 = f (cons (!sel v) v) 0 := by
      exact (by decide : ∀ a b c : Bool, a ≠ b → a ≠ c → b = c) _ _ _ d₁ d₂
    have hh := f.injective (state_ext same huv)
    simpa only [tail_cons] using congrArg tail hh

theorem route (n : Nat) (f : S n ≃ S n) :
    ∃ M : S n → S n, Fwd id M ∧ Bwd M f := by
  classical
  induction n with
  | zero => exact ⟨id, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
  | succ n ih =>
    obtain ⟨sel,hs⟩ := switch f
    let p (b : Bool) : S n ≃ S n := Equiv.ofBijective _ (hs b)
    choose m hm hn using fun b => ih (p b)
    let lane (x : S (n+1)) := xor (sel (tail x)) (x 0)
    have reco (x : S (n+1)) : cons (xor (sel (tail x)) (lane x)) (tail x) = x := by
      simp [lane, cons_eta]
    have out (x : S (n+1)) : p (lane x) (tail x) = tail (f x) := by
      change tail (f (cons _ _)) = _
      rw [reco]
    let M := fun x => cons (lane x) (m (lane x) (tail x))
    refine ⟨M, ?_, ?_⟩
    · intro j x y hA hB
      cases j using Fin.cases with
      | zero =>
        have h : x = y := funext fun k => hA k (Fin.zero_le _)
        rw [h]
      | succ j =>
        have hl : lane x = lane y := hB 0 (Fin.succ_pos _)
        change m (lane x) (tail x) j = m (lane y) (tail y) j
        rw [← hl]
        apply hm
        · intro k hk
          exact hA k.succ (by simpa using hk)
        · intro k hk
          have hh := hB k.succ (by simpa using hk)
          change m (lane x) (tail x) k = m (lane y) (tail y) k at hh
          rwa [← hl] at hh
    · intro j x y hA hB
      cases j using Fin.cases with
      | zero =>
        have hl : lane x = lane y := hA 0 le_rfl
        have ht : tail (f x) = tail (f y) := funext fun k => hB k.succ (Fin.succ_pos _)
        rw [← out x, ← out y, ← hl] at ht
        have he := (p _).injective ht
        have hh : x = y := by
          calc x = cons (xor (sel (tail x)) (lane x)) (tail x) := (reco x).symm
               _ = cons (xor (sel (tail y)) (lane y)) (tail y) := by rw [he,hl]
               _ = y := reco y
        rw [hh]
      | succ j =>
        have hl : lane x = lane y := hA 0 (Fin.zero_le _)
        change tail (f x) j = tail (f y) j
        rw [← out x, ← out y, ← hl]
        apply hn
        · intro k hk
          have hh := hA k.succ (by simpa using hk)
          change m (lane x) (tail x) k = m (lane y) (tail y) k at hh
          rwa [← hl] at hh
        · intro k hk
          have hh := hB k.succ (by simpa using hk)
          change tail (f x) k = tail (f y) k at hh
          rwa [← out x, ← out y, ← hl] at hh

def shift {d : Nat} (s : S (d+1)) (f : S (d+1) → Bool) : S (d+1) := Fin.snoc (tail s) (f s)

def reach {I : Type} {d : Nat} (k : Nat) (A B : I → S (d+1)) :=
  ∃ l : List (S (d+1) → Bool), l.length = k ∧ ∀ x, l.foldl shift (A x) = B x

theorem join {I : Type} {d k j : Nat} {A B C : I → S (d+1)} (h : reach k A B) (g : reach j B C) :
    reach (k+j) A C := by
  obtain ⟨l,hl,hf⟩ := h
  obtain ⟨s,hs,hg⟩ := g
  exact ⟨l++s, by simp [hl,hs], fun x => by rw [List.foldl_append,hf,hg]⟩

theorem reindex {I J : Type} {d k : Nat} {A B : I → S (d+1)} (h : reach k A B) (f : J → I) :
    reach k (A ∘ f) (B ∘ f) := by
  obtain ⟨l,hl,hf⟩ := h
  exact ⟨l,hl,fun x => hf (f x)⟩

def mix {I : Type} {d : Nat} (A B : I → S (d+1)) (r : Nat) (x : I) (j : Fin (d+1)) :=
  if h : j.val+r < d+1 then A x ⟨j.val+r,h⟩ else B x ⟨min (j.val+r-(d+1)) d, by omega⟩

theorem sweep {I : Type} {d : Nat} {A B : I → S (d+1)} (h : Fwd A B) : reach (d+1) A B := by
  classical
  have step (r : Nat) (hr : r < d+1) : reach 1 (mix A B r) (mix A B (r+1)) := by
    let j : Fin (d+1) := ⟨r,hr⟩
    have uniq (x y : I) (he : mix A B r x = mix A B r y) : B x j = B y j := by
      apply h
      · intro k hk
        let l : Fin (d+1) := ⟨k.val-r, by have := k.isLt; omega⟩
        have hl : l.val+r = k.val := Nat.sub_add_cancel hk
        have hh := congrFun he l
        simpa [mix, hl, k.isLt] using hh
      · intro k hk
        have hkr : k.val < r := hk
        let l : Fin (d+1) := ⟨d+1-r+k.val, by omega⟩
        have hl : l.val+r = d+1+k.val := by dsimp [l]; omega
        have hh := congrFun he l
        have hu : min (d+1+k.val-(d+1)) d = k.val := by have := k.isLt; omega
        simpa only [mix, hl, Nat.lt_irrefl, show ¬ d+1+k.val < d+1 by omega,
          ↓reduceDIte, hu] using hh
    let f (s : S (d+1)) := if e : ∃ x, mix A B r x = s then B (Classical.choose e) j else false
    have val (x) : f (mix A B r x) = B x j := by
      have e : ∃ y, mix A B r y = mix A B r x := ⟨x,rfl⟩
      simpa only [f, dite_eq_left e] using uniq _ x (Classical.choose_spec e)
    refine ⟨[f],rfl,?_⟩
    intro x
    change shift (mix A B r x) f = _
    funext k
    cases k using Fin.lastCases with
    | last =>
      rw [shift, Fin.snoc_last, val]
      have h₀ : ¬d+(r+1) < d+1 := by omega
      have h₁ : min (d+(r+1)-(d+1)) d = r := by omega
      simp only [mix, Fin.val_last, h₀, ↓reduceDIte, h₁]
      rfl
    | cast k =>
      rw [shift, Fin.snoc_castSucc]
      simp only [tail, mix, Fin.val_succ, Fin.val_castSucc, Nat.add_assoc, Nat.add_comm 1 r]
  have part (r : Nat) (hr : r ≤ d+1) : reach r A (mix A B r) := by
    induction r with
    | zero => exact ⟨[],rfl,fun x => by funext j; simp [mix, j.isLt]⟩
    | succ r ih => exact join (ih (by omega)) (step r (by omega))
  have last : mix A B (d+1) = B := by
    funext x j
    have h₀ : ¬ j.val+(d+1) < d+1 := by omega
    have h₁ : min (j.val+(d+1)-(d+1)) d = j.val := by have := j.isLt; omega
    simp only [mix,h₀,↓reduceDIte,h₁]
  simpa only [last] using part (d+1) le_rfl

def rev {n : Nat} (s : S n) : S n := fun i => s i.rev

def tmp {n : Nat} (s : S n) (i : Fin n) :=
  if i < i.rev then xor (s i) (s i.rev) else s i.rev

theorem revPass {I : Type} {d : Nat} (A : I → S (d+1)) :
    reach ((d+1)+(d+1)) A (rev ∘ A) := by
  apply join (B := tmp ∘ A) <;> apply sweep
  · intro j x y ht hp
    change tmp (A x) j = tmp (A y) j
    rcases lt_trichotomy j j.rev with h | h | h
    · simp [tmp, h, ht j le_rfl, ht j.rev h.le]
    · simp [tmp, show ¬j < j.rev from not_lt_of_ge h.ge, ht j.rev h.le]
    · have hh := hp j.rev h
      simp only [Function.comp_apply, tmp, Fin.rev_rev, h, ↓reduceIte] at hh
      rw [ht j le_rfl] at hh
      simpa [tmp, not_lt_of_ge h.le] using hh
  · intro j x y ht _
    have hh := ht j le_rfl
    change tmp (A x) j = tmp (A y) j at hh
    change A x j.rev = A y j.rev
    by_cases h : j < j.rev
    · have hk := ht j.rev h.le
      simp only [Function.comp_apply,tmp,Fin.rev_rev,not_lt_of_gt h,↓reduceIte] at hk
      simpa [tmp,h,hk] using hh
    · simpa [tmp,h] using hh

def bits {n : Nat} (x : Fin (2^n)) : S n := fun j => x.val.testBit j.val

theorem bitHigh {n : Nat} (x : Fin (2^n)) (i : Nat) (hi : n ≤ i) : x.val.testBit i = false := by
  have hx : x.val < 2^i := x.isLt.trans_le (Nat.pow_le_pow_right (by decide) hi)
  have hh := Nat.testBit_mod_two_pow x.val i i
  simpa [Nat.mod_eq_of_lt hx] using hh

noncomputable def bitEquiv (n : Nat) : Fin (2^n) ≃ S n := by
  apply Equiv.ofBijective bits
  have hi : Function.Injective (@bits n) := by
    intro x y he
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases h : i < n
    · exact congrFun he ⟨i,h⟩
    · rw [bitHigh x i (by omega), bitHigh y i (by omega)]
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,by simp [S]⟩

theorem staircase {N C : Nat} (g : Fin N → Fin C) (hm : Monotone g) (hs : Function.Surjective g)
    (i j : Fin N) (hij : i ≤ j) : (g j).val ≤ (g i).val + (j.val-i.val) := by
  have step (k : Fin (N-1)) (a b : Fin N) (ha : a.val = k.val) (hb : b.val = k.val+1) :
      (g b).val ≤ (g a).val+1 := by
    by_contra! hc
    let c : Fin C := ⟨(g a).val+1, by have := (g b).isLt; omega⟩
    obtain ⟨x,hx⟩ := hs c
    have hh : (g x).val = (g a).val+1 := congrArg Fin.val hx
    by_cases hxa : x ≤ a
    · have : (g x).val ≤ (g a).val := hm hxa
      omega
    · have hbx : b ≤ x := by change b.val ≤ x.val; change ¬ x.val ≤ a.val at hxa; omega
      have : (g b).val ≤ (g x).val := hm hbx
      omega
  generalize he : j.val = v
  induction v generalizing j with
  | zero =>
    have : i = j := Fin.ext (by change i.val ≤ j.val at hij; omega)
    subst i
    omega
  | succ v ih =>
    by_cases heq : i = j
    · subst i; omega
    have hj := j.isLt
    let a : Fin N := ⟨v, by omega⟩
    have hia : i ≤ a := by
      change i.val ≤ v
      have : i.val < j.val := (show i < j from lt_of_le_of_ne hij heq)
      omega
    have h₁ := ih a hia rfl
    have h₂ := step ⟨v, by omega⟩ a j rfl he
    dsimp [a] at h₁ h₂
    omega

theorem monotoneSweep {n C : Nat} (g : Fin (2^n) → Fin C) (hm : Monotone g)
    (hs : Function.Surjective g) (hC : C ≤ 2^n) :
    Fwd (@bits n) (fun i => bits (Fin.castLE hC (g i))) := by
  intro j x y hA hB
  let h := 2^j.val
  have hh : 0 < h := by dsimp [h]; positivity
  have hab : x.val/h = y.val/h := by
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [h, Nat.testBit_div_two_pow]
    by_cases hk : k+j.val < n
    · exact hA ⟨k+j.val,hk⟩ (by change j.val ≤ k+j.val; omega)
    · rw [bitHigh x _ (by omega),bitHigh y _ (by omega)]
  have hmod : (g x).val % h = (g y).val % h := by
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [h, Nat.testBit_mod_two_pow]
    by_cases hk : k < j.val
    · have hn := j.isLt
      simpa [hk,bits] using (hB ⟨k,by omega⟩ hk)
    · simp [hk]
  have hclose (a b : Fin (2^n)) (e : a.val/h = b.val/h) (hab : a ≤ b)
      (em : (g a).val % h = (g b).val % h) : g a = g b := by
    have h₁ := Nat.mod_add_div a.val h
    have h₂ := Nat.mod_add_div b.val h
    rw [e] at h₁
    have h₃ := Nat.mod_lt b.val hh
    have h₄ := staircase g hm hs a b hab
    have h₅ : (g a).val ≤ (g b).val := hm hab
    have hdiv : h ∣ (g b).val-(g a).val := (Nat.modEq_iff_dvd' h₅).mp em
    have hz := Nat.eq_zero_of_dvd_of_lt hdiv (by omega)
    exact Fin.ext (by omega)
  have he : g x = g y := (le_total x y).elim (fun hl => hclose x y hab hl hmod)
    (fun hl => (hclose y x hab.symm hl hmod.symm).symm)
  exact congrArg (fun c => bits (Fin.castLE hC c) j) he

theorem sortedPerm {N : Nat} (f : Fin N → Fin N) :
    ∃ e : Equiv.Perm (Fin N), Monotone (f ∘ e) := by
  classical
  let tag (i : Fin N) := toLex (f i,i)
  have hinj : Function.Injective tag := fun a b h => congrArg (fun z => (ofLex z).2) h
  let inc := Equiv.ofInjective tag hinj
  let o := Fintype.orderIsoFinOfCardEq (Set.range tag)
    (show Fintype.card (Set.range tag) = N by rw [← Fintype.card_congr inc]; simp)
  let e := o.toEquiv.trans inc.symm
  have key (i : Fin N) : tag (e i) = (o i).val := by
    change (inc (inc.symm (o i))).val = _
    rw [Equiv.apply_symm_apply]
  refine ⟨e, ?_⟩
  intro a b hab
  have hh : tag (e a) ≤ tag (e b) := by rw [key,key]; exact o.monotone hab
  change Prod.Lex (· < ·) (· ≤ ·) (f (e a),e a) (f (e b),e b) at hh
  have keyle (v u : Fin N × Fin N) (h : Prod.Lex (· < ·) (· ≤ ·) v u) : v.1 ≤ u.1 := by
    cases h with
    | left _ _ h => exact h.le
    | right => exact le_rfl
  exact keyle _ _ hh

theorem collapse {n : Nat} (f : Fin (2^n) → Fin (2^n)) :
    ∃ e q : Equiv.Perm (Fin (2^n)), Fwd (@bits n) (fun i => bits (q.symm (f (e i)))) := by
  classical
  obtain ⟨e,he⟩ := sortedPerm f
  let u := Finset.univ.image (f ∘ e)
  let C := u.card
  have hC : C ≤ 2^n := by simpa [C] using u.card_le_univ
  let o := u.orderIsoOfFin (k := C) rfl
  have mem (i) : f (e i) ∈ u := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  let g i := o.symm ⟨f (e i), mem i⟩
  have hm : Monotone g := fun _ _ h => o.symm.monotone (he h)
  have hs : Function.Surjective g := by
    intro c
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (o c).property
    refine ⟨i, o.injective ?_⟩
    change o (o.symm _) = _
    rw [OrderIso.apply_symm_apply]
    exact Subtype.ext hi
  let trunc : {x : Fin (2^n) // x.val < C} ≃ Fin C :=
    ⟨fun x => ⟨x.val.val,x.property⟩, fun x => ⟨x.castLE hC,x.isLt⟩, fun _ => rfl, fun _ => rfl⟩
  let map := trunc.trans o.toEquiv
  let q := Equiv.extendSubtype map
  have val (i) : q ((g i).castLE hC) = f (e i) := by
    change map.extendSubtype _ = _
    rw [Equiv.extendSubtype_apply_of_mem]
    case hx => exact (g i).isLt
    change (o (o.symm _)).val = _
    rw [OrderIso.apply_symm_apply]
  have eqn (i) : q.symm (f (e i)) = (g i).castLE hC := by rw [← val, Equiv.symm_apply_apply]
  refine ⟨e,q,?_⟩
  simp_rw [eqn]
  exact monotoneSweep g hm hs hC

def revEquiv (n : Nat) : Equiv.Perm (S n) :=
  ⟨rev, rev, fun x => by funext k; simp [rev], fun x => by funext k; simp [rev]⟩

theorem permFour {d : Nat} (p : Equiv.Perm (S (d+1))) : reach (4*(d+1)) id p := by
  let R := revEquiv (d+1)
  let f := p.trans R
  obtain ⟨M,h₁,h₂⟩ := route (d+1) f
  have h₃ : Fwd (rev ∘ M) (rev ∘ f) := by
    intro j x y ht hp
    apply h₂ j.rev
    · intro k hk
      simpa [rev] using ht k.rev (by simpa only [Fin.rev_rev] using Fin.rev_le_rev.mpr hk)
    · intro k hk
      simpa [rev] using hp k.rev (by simpa only [Fin.rev_rev] using Fin.rev_lt_rev.mpr hk)
  have hgoal := join (join (sweep h₁) (revPass M)) (sweep h₃)
  have he : rev ∘ f = ⇑p := by funext x j; simp [f, R, revEquiv, rev]
  rw [he] at hgoal
  convert hgoal using 1
  omega

theorem nine {d : Nat} (G : S (d+1) → S (d+1)) : reach (9*(d+1)) id G := by
  classical
  let b := bitEquiv (d+1)
  let F (i) := b.symm (G (b i))
  obtain ⟨e,q,h⟩ := collapse F
  let P := (b.symm.trans e.symm).trans b
  let Q := (b.symm.trans q).trans b
  let C := fun x => b (q.symm (b.symm (G x)))
  have r₁ := permFour P
  have r₂ : reach (d+1) P C := by
    have r := reindex (sweep h) (fun x => e.symm (b.symm x))
    change reach _ (fun x => b (e.symm (b.symm x)))
      (fun x => b (q.symm (b.symm (G (b (e (e.symm (b.symm x)))))))) at r
    simp only [Equiv.apply_symm_apply] at r
    exact r
  have r₃ : reach (4*(d+1)) C G := by
    have r := reindex (permFour Q) C
    change reach _ C (fun x => b (q (b.symm (b (q.symm (b.symm (G x))))))) at r
    simpa only [Equiv.symm_apply_apply,Equiv.apply_symm_apply] using r
  have r := join (join r₁ r₂) r₃
  convert r using 1
  omega

theorem recorded_statement :
∀ d : ℕ,
  let w := d + 1
  let D := Fin d → Bool
  let State := Fin w → Bool
  let active := fun (x : D) => Fin.cons (α := fun _ : Fin w => Bool) false x
  ∀ f : D → D,
    ∃ feedback : Fin (9 * w) → State → Bool,
      ∀ x : D, (List.finRange (9 * w)).foldl (fun (s : State) row =>
        Fin.snoc (α := fun _ : Fin w => Bool) (fun j : Fin d => s j.succ)
          (feedback row s)) (active x) = active (f x) := by
  intro d
  dsimp only
  intro f
  obtain ⟨l,hl,h⟩ := nine (fun s : S (d+1) => cons false (f (tail s)))
  let fb (i : Fin (9*(d+1))) := l[i.val]'(by rw [hl]; exact i.isLt)
  refine ⟨fb,?_⟩
  intro x
  have eqn : (List.finRange (9*(d+1))).map fb = l := by
    apply List.ext_getElem
    · simp [hl]
    · intro i hi hj
      simp [fb]
  change (List.finRange (9*(d+1))).foldl (fun s j => shift s (fb j)) (cons false x) = _
  rw [← List.foldl_map,eqn]
  change l.foldl shift (cons false x) = cons false (f x)
  simpa only [id_eq,tail_cons] using h (cons false x)

end PEqualNP.Outside.L_lib_395_aux

theorem PEqualNP.Outside.L_lib_395 :
∀ d : ℕ,
  let w := d + 1
  let D := Fin d → Bool
  let State := Fin w → Bool
  let active := fun (x : D) => Fin.cons (α := fun _ : Fin w => Bool) false x
  ∀ f : D → D,
    ∃ feedback : Fin (9 * w) → State → Bool,
      ∀ x : D, (List.finRange (9 * w)).foldl (fun (s : State) row =>
        Fin.snoc (α := fun _ : Fin w => Bool) (fun j : Fin d => s j.succ)
          (feedback row s)) (active x) = active (f x) :=
  PEqualNP.Outside.L_lib_395_aux.recorded_statement
