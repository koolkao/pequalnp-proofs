import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25639

namespace Micro

noncomputable abbrev Instr := (ℕ × List ℕ × ℕ) ⊕ (ℕ × List ℕ × ℕ × ℕ) ⊕ (ℕ × List ℕ × ℕ × ℕ) ⊕ (List ℕ × ℕ) ⊕ (List ℕ × ℕ × ℕ) ⊕ (List ℕ) ⊕ Unit

noncomputable abbrev Instr.push (k : ℕ) (tbl : List ℕ) (next : ℕ) : Instr := (Sum.inl ⟨k, tbl, next⟩)
noncomputable abbrev Instr.pop (k : ℕ) (tbl : List ℕ) (w : ℕ) (next : ℕ) : Instr := (Sum.inr (Sum.inl ⟨k, tbl, w, next⟩))
noncomputable abbrev Instr.peek (k : ℕ) (tbl : List ℕ) (w : ℕ) (next : ℕ) : Instr := (Sum.inr (Sum.inr (Sum.inl ⟨k, tbl, w, next⟩)))
noncomputable abbrev Instr.load (tbl : List ℕ) (next : ℕ) : Instr := (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨tbl, next⟩))))
noncomputable abbrev Instr.branch (tbl : List ℕ) (n : ℕ) (m : ℕ) : Instr := (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨tbl, n, m⟩)))))
noncomputable abbrev Instr.goto (tbl : List ℕ) : Instr := (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl tbl))))))
noncomputable abbrev Instr.halt  : Instr := (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))

theorem Instr.elimCases {motive : Instr → Prop} (i : Instr)
    (push : ∀ (k : ℕ) (tbl : List ℕ) (next : ℕ), motive (Instr.push k tbl next))
    (pop : ∀ (k : ℕ) (tbl : List ℕ) (w : ℕ) (next : ℕ), motive (Instr.pop k tbl w next))
    (peek : ∀ (k : ℕ) (tbl : List ℕ) (w : ℕ) (next : ℕ), motive (Instr.peek k tbl w next))
    (load : ∀ (tbl : List ℕ) (next : ℕ), motive (Instr.load tbl next))
    (branch : ∀ (tbl : List ℕ) (n : ℕ) (m : ℕ), motive (Instr.branch tbl n m))
    (goto : ∀ (tbl : List ℕ), motive (Instr.goto tbl))
    (halt : motive (Instr.halt )) : motive i := by
  rcases i with ⟨k,tbl,next⟩ | ⟨k,tbl,w,next⟩ | ⟨k,tbl,w,next⟩ | ⟨tbl,next⟩ | ⟨tbl,n,m⟩ | tbl | ⟨⟩
  · exact push k tbl next
  · exact pop k tbl w next
  · exact peek k tbl w next
  · exact load tbl next
  · exact branch tbl n m
  · exact goto tbl
  · exact halt

noncomputable abbrev Cfg := Option ℕ × ℕ × List (List ℕ)
noncomputable abbrev Cfg.pc (x : Cfg) : Option ℕ := x.1
noncomputable abbrev Cfg.state (x : Cfg) : ℕ := x.2.1
noncomputable abbrev Cfg.stk (x : Cfg) : List (List ℕ) := x.2.2

@[simp] theorem Cfg.pc_mk (p : Option ℕ) (v : ℕ) (s : List (List ℕ)) : Cfg.pc (p,v,s) = p := rfl

@[simp] theorem Cfg.state_mk (p : Option ℕ) (v : ℕ) (s : List (List ℕ)) : Cfg.state (p,v,s) = v := rfl

@[simp] theorem Cfg.stk_mk (p : Option ℕ) (v : ℕ) (s : List (List ℕ)) : Cfg.stk (p,v,s) = s := rfl

noncomputable def topIndex (st : List ℕ) : ℕ :=
  match st with
  | [] => 0
  | s :: _ => s + 1

noncomputable def exec (i : Instr) (v : ℕ) (S : List (List ℕ)) : Cfg :=
  match i with
  | (Sum.inl ⟨k, tbl, next⟩) => ⟨some next, v, S.set k (tbl.getD v 0 :: S.getD k [])⟩
  | (Sum.inr (Sum.inl ⟨k, tbl, w, next⟩)) =>
    ⟨some next, tbl.getD (v * w + topIndex (S.getD k [])) 0, S.set k (S.getD k []).tail⟩
  | (Sum.inr (Sum.inr (Sum.inl ⟨k, tbl, w, next⟩))) => ⟨some next, tbl.getD (v * w + topIndex (S.getD k [])) 0, S⟩
  | (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨tbl, next⟩)))) => ⟨some next, tbl.getD v 0, S⟩
  | (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨tbl, next₁, next₂⟩))))) => ⟨some (if tbl.getD v 0 ≠ 0 then next₁ else next₂), v, S⟩
  | (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl tbl)))))) => ⟨some (tbl.getD v 0), v, S⟩
  | (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))) => ⟨none, v, S⟩

noncomputable def step (P : List Instr) (c : Cfg) : Cfg :=
  match c.pc with
  | none => c
  | some n =>
    match P[n]? with
    | none => ⟨none, c.state, c.stk⟩
    | some i => exec i c.state c.stk

noncomputable abbrev Code := List Instr × ℕ × ℕ × ℕ × ℕ × ℕ
noncomputable abbrev Code.prog (x : Code) : List Instr := x.1
noncomputable abbrev Code.nstk (x : Code) : ℕ := x.2.1
noncomputable abbrev Code.pc₀ (x : Code) : ℕ := x.2.2.1
noncomputable abbrev Code.state₀ (x : Code) : ℕ := x.2.2.2.1
noncomputable abbrev Code.kin (x : Code) : ℕ := x.2.2.2.2.1
noncomputable abbrev Code.kout (x : Code) : ℕ := x.2.2.2.2.2

noncomputable def Code.init (c : Code) (input : List ℕ) : Cfg :=
  ⟨some c.pc₀, c.state₀, (List.replicate c.nstk []).set c.kin input⟩

noncomputable def Code.run (c : Code) (input : List ℕ) (t : ℕ) : Cfg :=
  (step c.prog)^[t] (c.init input)

noncomputable def Code.outputsWithin (c : Code) (input : List ℕ) (t : ℕ) (out : List ℕ) : Prop :=
  (c.run input t).pc = none ∧ (c.run input t).stk.getD c.kout [] = out

end Micro
namespace Micro

open Turing

noncomputable def symIn : Bool ⊕ Bool → ℕ
  | Sum.inl false => 0 | Sum.inl true => 1 | Sum.inr false => 2 | Sum.inr true => 3

noncomputable def bitCode (b : Bool) : ℕ := if b then 1 else 0

noncomputable def symOut : ℕ → Bool ⊕ Bool
  | 0 => Sum.inl false | 1 => Sum.inl true | 2 => Sum.inr false | _ => Sum.inr true

theorem symOut_symIn (x : Bool ⊕ Bool) : symOut (symIn x) = x := by
  rcases x with (_ | _) | (_ | _) <;> rfl

theorem symIn_lt (x : Bool ⊕ Bool) : symIn x < 4 := by
  rcases x with (_ | _) | (_ | _) <;> simp [symIn]

theorem bitCode_le (b : Bool) : bitCode b ≤ 1 := by
  cases b <;> simp [bitCode]

theorem step_of_pc_none (P : List Instr) (c : Cfg) (h : c.pc = none) : step P c = c := by
  unfold step; rw [h]

theorem iterate_step_of_pc_none (P : List Instr) (c : Cfg) (h : c.pc = none) (t : ℕ) :
    (step P)^[t] c = c :=
  Function.iterate_fixed (step_of_pc_none P c h) t

theorem Code.outputsWithin_mono (c : Code) (input : List ℕ) {t t' : ℕ} (h : t ≤ t')
    (out : List ℕ) : c.outputsWithin input t out → c.outputsWithin input t' out := by
  intro ho
  have hrun : c.run input t' = c.run input t := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h
    unfold Code.run
    rw [Nat.add_comm, Function.iterate_add_apply]
    exact iterate_step_of_pc_none _ _ ho.1 s
  unfold Code.outputsWithin
  rw [hrun]
  exact ho

section Flatten

variable {K : Type} {Γ : K → Type} {Λ σ : Type}

noncomputable def subs : TM2.Stmt Γ Λ σ → List (TM2.Stmt Γ Λ σ)
  | .push k f q => .push k f q :: subs q
  | .peek k f q => .peek k f q :: subs q
  | .pop k f q => .pop k f q :: subs q
  | .load a q => .load a q :: subs q
  | .branch f q₁ q₂ => .branch f q₁ q₂ :: (subs q₁ ++ subs q₂)
  | .goto f => [.goto f]
  | .halt => [.halt]

theorem subs_head (q : TM2.Stmt Γ Λ σ) : ∃ t, subs q = q :: t := by
  cases q <;> (rw [subs]; exact ⟨_, rfl⟩)

noncomputable def Placed (L : List (TM2.Stmt Γ Λ σ)) (p : ℕ) (q : TM2.Stmt Γ Λ σ) : Prop :=
  ∃ A B, L = A ++ subs q ++ B ∧ A.length = p

theorem Placed.get {L : List (TM2.Stmt Γ Λ σ)} {p : ℕ} {q : TM2.Stmt Γ Λ σ}
    (h : Placed L p q) : L[p]? = some q := by
  obtain ⟨A, B, rfl, rfl⟩ := h
  obtain ⟨t, ht⟩ := subs_head q
  rw [ht]
  simp

theorem Placed.le {L : List (TM2.Stmt Γ Λ σ)} {p : ℕ} {q : TM2.Stmt Γ Λ σ}
    (h : Placed L p q) : p + (subs q).length ≤ L.length := by
  obtain ⟨A, B, rfl, rfl⟩ := h
  simp only [List.length_append]
  omega

theorem Placed.sub {L : List (TM2.Stmt Γ Λ σ)} {p : ℕ} {q r : TM2.Stmt Γ Λ σ}
    (h : Placed L p q) (X Y : List (TM2.Stmt Γ Λ σ)) (hq : subs q = q :: (X ++ subs r ++ Y)) :
    Placed L (p + 1 + X.length) r := by
  obtain ⟨A, B, rfl, rfl⟩ := h
  refine ⟨A ++ q :: X, Y ++ B, ?_, ?_⟩
  · rw [hq]; simp
  · simp; omega

theorem forall₂_tail {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) : List.Forall₂ R l₁.tail l₂.tail := by
  cases h with
  | nil => exact List.Forall₂.nil
  | cons _ h2 => exact h2

theorem forall₂_singleton {α β : Type} {R : α → β → Prop} {l₁ : List α} {y : β}
    (h : List.Forall₂ R l₁ [y]) : ∃ s, l₁ = [s] ∧ R s y := by
  cases h with
  | cons h1 h3 => cases h3; exact ⟨_, rfl, h1⟩

theorem exists_placed (M : Λ → TM2.Stmt Γ Λ σ) (ls : List Λ) (l : Λ) (h : l ∈ ls) :
    ∃ p, Placed ((ls.map fun l => subs (M l)).flatten) p (M l) := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem h
  exact ⟨((s.map fun l => subs (M l)).flatten).length, (s.map fun l => subs (M l)).flatten,
    (t.map fun l => subs (M l)).flatten, by simp, rfl⟩

end Flatten

noncomputable def Env (K : Type) [DecidableEq K] (Γ : K → Type) (Λ σ : Type) :=
  (Σ' (M : Λ → TM2.Stmt Γ Λ σ), (Σ' (nσ : ℕ), (PProd (0 < nσ) ((Σ' (num : σ → ℕ), (Σ' (σof : ℕ → σ), (PProd (∀ v, σof (num v) = v) ((PProd (∀ v, num v < nσ) ((Σ' (nK : ℕ), (Σ' (numK : K → ℕ), (PProd (∀ k, numK k < nK) ((PProd (Function.Injective numK) ((Σ' (L : List (TM2.Stmt Γ Λ σ)), (Σ' (start : Λ → ℕ), (PProd (∀ l, Placed L (start l) (M l)) ((Σ' (k₀ : K), (PProd (ℕ → Γ k₀) ((Σ' (k₁ : K), Γ k₁ → ℕ))))))))))))))))))))))))

noncomputable abbrev Env.M {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} (E : Env K Γ Λ σ) : Λ → TM2.Stmt Γ Λ σ := E.1
noncomputable abbrev Env.nσ {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} (E : Env K Γ Λ σ) : ℕ := E.2.1
noncomputable abbrev Env.nσ_pos {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} (E : Env K Γ Λ σ) : 0 < E.nσ := E.2.2.1
noncomputable abbrev Env.num {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} (E : Env K Γ Λ σ) : σ → ℕ := E.2.2.2.1
noncomputable abbrev Env.σof {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} (E : Env K Γ Λ σ) : ℕ → σ := E.2.2.2.2.1
noncomputable abbrev Env.σof_num {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} (E : Env K Γ Λ σ) : ∀ v, E.σof (E.num v) = v := E.2.2.2.2.2.1
noncomputable abbrev Env.num_lt {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} (E : Env K Γ Λ σ) : ∀ v, E.num v < E.nσ := E.2.2.2.2.2.2.1
noncomputable abbrev Env.nK {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} (E : Env K Γ Λ σ) : ℕ := E.2.2.2.2.2.2.2.1
noncomputable abbrev Env.numK {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} (E : Env K Γ Λ σ) : K → ℕ := E.2.2.2.2.2.2.2.2.1
noncomputable abbrev Env.numK_lt {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} (E : Env K Γ Λ σ) : ∀ k, E.numK k < E.nK := E.2.2.2.2.2.2.2.2.2.1
noncomputable abbrev Env.numK_inj {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} (E : Env K Γ Λ σ) : Function.Injective E.numK := E.2.2.2.2.2.2.2.2.2.2.1
noncomputable abbrev Env.L {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} (E : Env K Γ Λ σ) : List (TM2.Stmt Γ Λ σ) := E.2.2.2.2.2.2.2.2.2.2.2.1
noncomputable abbrev Env.start {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} (E : Env K Γ Λ σ) : Λ → ℕ := E.2.2.2.2.2.2.2.2.2.2.2.2.1
noncomputable abbrev Env.placed_start {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} (E : Env K Γ Λ σ) : ∀ l, Placed E.L (E.start l) (E.M l) := E.2.2.2.2.2.2.2.2.2.2.2.2.2.1
noncomputable abbrev Env.k₀ {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} (E : Env K Γ Λ σ) : K := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
noncomputable abbrev Env.inSym {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} (E : Env K Γ Λ σ) : ℕ → Γ E.k₀ := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
noncomputable abbrev Env.k₁ {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} (E : Env K Γ Λ σ) : K := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
noncomputable abbrev Env.outBit {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} (E : Env K Γ Λ σ) : Γ E.k₁ → ℕ := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

namespace Env

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} (E : Env K Γ Λ σ)

noncomputable def W : ℕ := 4 + E.nσ * E.L.length + 1

theorem W_pos : 0 < E.W := by unfold W; omega

noncomputable def decS (s : ℕ) : Option (Σ k, Γ k) :=
  if s < 4 then some ⟨E.k₀, E.inSym s⟩
  else match E.L[(s - 4) / E.nσ]? with
    | some (.push k f _) => some ⟨k, f (E.σof ((s - 4) % E.nσ))⟩
    | _ => none

noncomputable def decode (k : K) (s : ℕ) : Option (Γ k) :=
  match E.decS s with
  | some ⟨k', y⟩ => if h : k' = k then some (h ▸ y) else none
  | none => none

theorem decode_of_decS {k : K} {s : ℕ} {y : Γ k} (h : E.decS s = some ⟨k, y⟩) :
    E.decode k s = some y := by
  simp [decode, h]

theorem decode_in {s : ℕ} (h : s < 4) : E.decode E.k₀ s = some (E.inSym s) :=
  E.decode_of_decS (by simp [decS, h])

theorem decode_push {p : ℕ} {k : K} {f : σ → Γ k} {r : TM2.Stmt Γ Λ σ}
    (h : E.L[p]? = some (.push k f r)) {a : ℕ} (ha : a < E.nσ) :
    E.decode k (4 + (a + E.nσ * p)) = some (f (E.σof a)) := by
  apply E.decode_of_decS
  unfold decS
  have e : 4 + (a + E.nσ * p) - 4 = a + E.nσ * p := by omega
  have h4 : ¬ (4 + (a + E.nσ * p) < 4) := by omega
  simp only [h4, ↓reduceIte]
  rw [e, Nat.add_mul_div_left _ _ E.nσ_pos, Nat.div_eq_of_lt ha, zero_add, h,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

theorem decode_lt {k : K} {s : ℕ} {y : Γ k} (h : E.decode k s = some y) : s + 1 < E.W := by
  by_contra hc
  unfold W at hc
  have hd : E.decS s = none := by
    unfold decS
    have h1 : E.L.length ≤ (s - 4) / E.nσ := by
      rw [Nat.le_div_iff_mul_le E.nσ_pos, Nat.mul_comm]
      omega
    have h4 : ¬ (s < 4) := by omega
    simp only [h4, ↓reduceIte]
    rw [List.getElem?_eq_none h1]
  simp [decode, hd] at h

noncomputable def arg (k : K) : ℕ → Option (Γ k)
  | 0 => none
  | s + 1 => E.decode k s

theorem top_spec {k : K} {ns : List ℕ} {ys : List (Γ k)}
    (h : List.Forall₂ (fun s y => E.decode k s = some y) ns ys) :
    topIndex ns < E.W ∧ E.arg k (topIndex ns) = ys.head? := by
  cases h with
  | nil => exact ⟨E.W_pos, rfl⟩
  | cons h1 _ => exact ⟨E.decode_lt h1, by simpa [topIndex, arg] using h1⟩

noncomputable def tbl1 (g : ℕ → ℕ) : List ℕ := (List.range E.nσ).map g

noncomputable def tbl2 (g : ℕ → ℕ → ℕ) : List ℕ :=
  (List.range (E.nσ * E.W)).map fun i => g (i / E.W) (i % E.W)

theorem tbl1_get (g : ℕ → ℕ) {a : ℕ} (ha : a < E.nσ) : (E.tbl1 g)[a]?.getD 0 = g a := by
  simp [tbl1, ha]

theorem tbl2_get (g : ℕ → ℕ → ℕ) {a c : ℕ} (ha : a < E.nσ) (hc : c < E.W) :
    (E.tbl2 g)[a * E.W + c]?.getD 0 = g a c := by
  have hlt : a * E.W + c < E.nσ * E.W :=
    calc a * E.W + c < a * E.W + E.W := by omega
      _ = (a + 1) * E.W := (Nat.succ_mul ..).symm
      _ ≤ E.nσ * E.W := Nat.mul_le_mul_right _ ha
  have h1 : (a * E.W + c) / E.W = a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ E.W_pos, Nat.div_eq_of_lt hc, zero_add]
  have h2 : (a * E.W + c) % E.W = c := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
  simp [tbl2, hlt, h1, h2]

noncomputable def pcOf : Option Λ → ℕ
  | some l => E.start l
  | none => E.L.length

noncomputable def instrOf (p : ℕ) : TM2.Stmt Γ Λ σ → Instr
  | .push k _ _ => .push (E.numK k) (E.tbl1 fun a => 4 + (a + E.nσ * p)) (p + 1)
  | .peek k f _ =>
    .peek (E.numK k) (E.tbl2 fun a c => E.num (f (E.σof a) (E.arg k c))) E.W (p + 1)
  | .pop k f _ =>
    .pop (E.numK k) (E.tbl2 fun a c => E.num (f (E.σof a) (E.arg k c))) E.W (p + 1)
  | .load f _ => .load (E.tbl1 fun a => E.num (f (E.σof a))) (p + 1)
  | .branch f q₁ _ =>
    .branch (E.tbl1 fun a => if f (E.σof a) then 1 else 0) (p + 1) (p + 1 + (subs q₁).length)
  | .goto f => .goto (E.tbl1 fun a => E.start (f (E.σof a)))
  | .halt => .branch [] E.L.length E.L.length

noncomputable def finTbl : List ℕ :=
  E.tbl2 fun _ c => match E.arg E.k₁ c with
    | some y => E.outBit y
    | none => 0

noncomputable def P : List Instr :=
  E.L.mapIdx E.instrOf ++
    [.pop (E.numK E.k₁) E.finTbl E.W (E.L.length + 1),
     .push (E.numK E.k₁) [0, 1] (E.L.length + 2),
     .halt]

theorem step_at {p : ℕ} {q : TM2.Stmt Γ Λ σ} (h : E.L[p]? = some q) (a : ℕ)
    (T : List (List ℕ)) : step E.P ⟨some p, a, T⟩ = exec (E.instrOf p q) a T := by
  have hp : p < E.L.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at h
    cases h
  have : E.P[p]? = some (E.instrOf p q) := by
    unfold P
    rw [List.getElem?_append_left (by simpa using hp), List.getElem?_mapIdx, h]
    rfl
  simp [step, this]

theorem step_fin (i : ℕ) (I : Instr)
    (h : [Instr.pop (E.numK E.k₁) E.finTbl E.W (E.L.length + 1),
      Instr.push (E.numK E.k₁) [0, 1] (E.L.length + 2), Instr.halt][i]? = some I)
    (a : ℕ) (T : List (List ℕ)) : step E.P ⟨some (E.L.length + i), a, T⟩ = exec I a T := by
  have : E.P[E.L.length + i]? = some I := by
    unfold P
    rw [List.getElem?_append_right (by simp)]
    simpa using h
  simp [step, this]

noncomputable def StkRel (T : List (List ℕ)) (S : ∀ k, List (Γ k)) : Prop :=
  T.length = E.nK ∧
    ∀ k, List.Forall₂ (fun s y => E.decode k s = some y) (T.getD (E.numK k) []) (S k)

variable {E}

theorem StkRel.set {T : List (List ℕ)} {S : ∀ k, List (Γ k)} (h : E.StkRel T S) (k : K)
    {ns : List ℕ} {ys : List (Γ k)}
    (h2 : List.Forall₂ (fun s y => E.decode k s = some y) ns ys) :
    E.StkRel (T.set (E.numK k) ns) (Function.update S k ys) := by
  refine ⟨by simp [h.1], fun k' => ?_⟩
  by_cases hk : k' = k
  · subst hk
    have hlt : E.numK k' < T.length := by rw [h.1]; exact E.numK_lt k'
    simpa [List.getD_eq_getElem?_getD, hlt] using h2
  · have hne : E.numK k ≠ E.numK k' := fun e => hk (E.numK_inj e).symm
    rw [Function.update_of_ne hk]
    simpa [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne] using h.2 k'

theorem StkRel.init (k : K) {ns : List ℕ} {ys : List (Γ k)}
    (h2 : List.Forall₂ (fun s y => E.decode k s = some y) ns ys) :
    E.StkRel ((List.replicate E.nK []).set (E.numK k) ns)
      (Function.update (fun _ => []) k ys) := by
  refine StkRel.set ⟨by simp, fun k' => ?_⟩ k h2
  simp [List.getD_eq_getElem?_getD, E.numK_lt k']

variable (E)

theorem sim_stmt (q : TM2.Stmt Γ Λ σ) : ∀ (p : ℕ) (v : σ) (S : ∀ k, List (Γ k))
    (T : List (List ℕ)), Placed E.L p q → E.StkRel T S →
    ∃ t ≤ (subs q).length, ∃ T', (step E.P)^[t] ⟨some p, E.num v, T⟩ =
        ⟨some (E.pcOf (TM2.stepAux q v S).l), E.num (TM2.stepAux q v S).var, T'⟩ ∧
      E.StkRel T' (TM2.stepAux q v S).stk := by
  induction q with
  | push k f q ih =>
    intro p v S T hp hr
    have hs := E.step_at hp.get (E.num v) T
    have hd := E.decode_push hp.get (E.num_lt v)
    rw [E.σof_num] at hd
    obtain ⟨t, ht, T', h, hr'⟩ := ih (p + 1) v (Function.update S k (f v :: S k)) _
      (hp.sub [] [] (by simp [subs])) (hr.set k (List.Forall₂.cons hd (hr.2 k)))
    refine ⟨t + 1, by simp [subs]; omega, T', ?_, by simpa using hr'⟩
    rw [Function.iterate_succ_apply, hs]
    simpa [instrOf, exec, E.tbl1_get _ (E.num_lt v)] using h
  | peek k f q ih =>
    intro p v S T hp hr
    have hs := E.step_at hp.get (E.num v) T
    obtain ⟨htop, harg⟩ := E.top_spec (hr.2 k)
    rw [List.getD_eq_getElem?_getD] at htop harg
    obtain ⟨t, ht, T', h, hr'⟩ := ih (p + 1) (f v (S k).head?) S T
      (hp.sub [] [] (by simp [subs])) hr
    refine ⟨t + 1, by simp [subs]; omega, T', ?_, by simpa using hr'⟩
    rw [Function.iterate_succ_apply, hs]
    simpa [instrOf, exec, E.tbl2_get _ (E.num_lt v) htop, harg, E.σof_num] using h
  | pop k f q ih =>
    intro p v S T hp hr
    have hs := E.step_at hp.get (E.num v) T
    obtain ⟨htop, harg⟩ := E.top_spec (hr.2 k)
    rw [List.getD_eq_getElem?_getD] at htop harg
    have htail : List.Forall₂ (fun s y => E.decode k s = some y)
        (T.getD (E.numK k) []).tail (S k).tail := by
      exact forall₂_tail (hr.2 k)
    obtain ⟨t, ht, T', h, hr'⟩ := ih (p + 1) (f v (S k).head?) (Function.update S k (S k).tail) _
      (hp.sub [] [] (by simp [subs])) (hr.set k htail)
    refine ⟨t + 1, by simp [subs]; omega, T', ?_, by simpa using hr'⟩
    rw [Function.iterate_succ_apply, hs]
    simpa [instrOf, exec, E.tbl2_get _ (E.num_lt v) htop, harg, E.σof_num] using h
  | load a q ih =>
    intro p v S T hp hr
    have hs := E.step_at hp.get (E.num v) T
    obtain ⟨t, ht, T', h, hr'⟩ := ih (p + 1) (a v) S T (hp.sub [] [] (by simp [subs])) hr
    refine ⟨t + 1, by simp [subs]; omega, T', ?_, by simpa using hr'⟩
    rw [Function.iterate_succ_apply, hs]
    simpa [instrOf, exec, E.tbl1_get _ (E.num_lt v), E.σof_num] using h
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro p v S T hp hr
    have hs := E.step_at hp.get (E.num v) T
    cases hf : f v
    · obtain ⟨t, ht, T', h, hr'⟩ := ih₂ (p + 1 + (subs q₁).length) v S T
        (hp.sub (subs q₁) [] (by simp [subs])) hr
      refine ⟨t + 1, by simp [subs]; omega, T', ?_, by simpa [hf] using hr'⟩
      rw [Function.iterate_succ_apply, hs]
      simpa [instrOf, exec, E.tbl1_get _ (E.num_lt v), E.σof_num, hf] using h
    · obtain ⟨t, ht, T', h, hr'⟩ := ih₁ (p + 1) v S T
        (hp.sub [] (subs q₂) (by simp [subs])) hr
      refine ⟨t + 1, by simp [subs]; omega, T', ?_, by simpa [hf] using hr'⟩
      rw [Function.iterate_succ_apply, hs]
      simpa [instrOf, exec, E.tbl1_get _ (E.num_lt v), E.σof_num, hf] using h
  | goto f =>
    intro p v S T hp hr
    have hs := E.step_at hp.get (E.num v) T
    refine ⟨1, by simp [subs], T, ?_, by simpa using hr⟩
    rw [Function.iterate_one, hs]
    simp [instrOf, exec, E.tbl1_get _ (E.num_lt v), E.σof_num, pcOf]
  | halt =>
    intro p v S T hp hr
    have hs := E.step_at hp.get (E.num v) T
    refine ⟨1, by simp [subs], T, ?_, by simpa using hr⟩
    rw [Function.iterate_one, hs]
    simp [instrOf, exec, pcOf]

noncomputable def Rel (c : TM2.Cfg Γ Λ σ) (X : Cfg) : Prop :=
  X.pc = some (E.pcOf c.l) ∧ X.state = E.num c.var ∧ E.StkRel X.stk c.stk

theorem iterate_bind_none {α : Type} (f : α → Option α) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

theorem sim_run : ∀ (n : ℕ) (c c' : TM2.Cfg Γ Λ σ) (X : Cfg),
    (flip bind (TM2.step E.M))^[n] (some c) = some c' → E.Rel c X →
    ∃ t ≤ E.L.length * n, E.Rel c' ((step E.P)^[t] X) := by
  intro n
  induction n with
  | zero =>
    intro c c' X h hr
    simp only [Function.iterate_zero, id, Option.some.injEq] at h
    subst h
    exact ⟨0, by simp, hr⟩
  | succ n ih =>
    intro c c' X h hr
    rw [Function.iterate_succ_apply] at h
    obtain ⟨l, v, S⟩ := c
    obtain ⟨pc, a, T⟩ := X
    obtain ⟨h1, h2, h3⟩ := hr
    simp only at h1 h2 h3
    subst h1 h2
    cases l with
    | none =>
      have : flip bind (TM2.step E.M) (some (⟨none, v, S⟩ : TM2.Cfg Γ Λ σ)) = none := rfl
      rw [this, iterate_bind_none] at h
      cases h
    | some l =>
      have : flip bind (TM2.step E.M) (some (⟨some l, v, S⟩ : TM2.Cfg Γ Λ σ)) =
          some (TM2.stepAux (E.M l) v S) := rfl
      rw [this] at h
      obtain ⟨t₁, ht₁, T', hs, hr'⟩ := E.sim_stmt (E.M l) (E.start l) v S T (E.placed_start l) h3
      have hle := (E.placed_start l).le
      obtain ⟨t₂, ht₂, hfin⟩ := ih _ c' ((step E.P)^[t₁] ⟨some (E.start l), E.num v, T⟩) h
        (by rw [hs]; exact ⟨rfl, rfl, hr'⟩)
      refine ⟨t₂ + t₁, ?_, ?_⟩
      · rw [Nat.mul_succ]; omega
      · rw [Function.iterate_add_apply]; exact hfin

theorem sim_fin (a : ℕ) (ha : a < E.nσ) (T : List (List ℕ)) (hT : T.length = E.nK) (s : ℕ)
    (y : Γ E.k₁) (hs : T.getD (E.numK E.k₁) [] = [s]) (hy : E.decode E.k₁ s = some y)
    (hb : E.outBit y ≤ 1) :
    ∃ T', (step E.P)^[3] ⟨some E.L.length, a, T⟩ = ⟨none, E.outBit y, T'⟩ ∧
      T'.getD (E.numK E.k₁) [] = [E.outBit y] := by
  have hlt : E.numK E.k₁ < T.length := by rw [hT]; exact E.numK_lt _
  have e1 := E.step_fin 0 _ rfl a T
  have e2 := E.step_fin 1 _ rfl
  have e3 := E.step_fin 2 _ rfl
  have hget : E.finTbl.getD (a * E.W + (s + 1)) 0 = E.outBit y := by
    unfold finTbl
    rw [List.getD_eq_getElem?_getD, E.tbl2_get _ ha (E.decode_lt hy)]
    simp [arg, hy]
  have hpush : [0, 1].getD (E.outBit y) 0 = E.outBit y := by
    generalize E.outBit y = c at hb
    obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
    all_goals rfl
  refine ⟨(T.set (E.numK E.k₁) []).set (E.numK E.k₁) [E.outBit y], ?_, ?_⟩
  · simp only [Function.iterate_succ_apply, Function.iterate_zero, id, Nat.add_zero] at e1 ⊢
    rw [e1]
    simp only [exec, hs, topIndex, hget, List.tail_cons]
    rw [e2]
    simp only [exec, hpush]
    rw [e3]
    simp [exec, List.getD_eq_getElem?_getD, hlt]
  · simp [List.getD_eq_getElem?_getD, hlt]

end Env

section Compile

variable (tm : Turing.FinTM2) (eIn : tm.Γ tm.k₀ ≃ Bool ⊕ Bool) (eOut : tm.Γ tm.k₁ ≃ Bool)

noncomputable def σEquiv : tm.σ ≃ Fin (@Fintype.card tm.σ tm.σFin) :=
  @Fintype.equivFin tm.σ tm.σFin

noncomputable def kEquiv : tm.K ≃ Fin (@Fintype.card tm.K tm.kFin) :=
  @Fintype.equivFin tm.K tm.kFin

noncomputable def flatList : List (TM2.Stmt tm.Γ tm.Λ tm.σ) :=
  ((@Finset.univ tm.Λ tm.ΛFin).toList.map fun l => subs (tm.m l)).flatten

theorem flatList_placed (l : tm.Λ) : ∃ p, Placed (flatList tm) p (tm.m l) :=
  exists_placed tm.m _ l (by simp)

noncomputable def envOf : Env tm.K tm.Γ tm.Λ tm.σ :=
  ⟨tm.m,
    @Fintype.card tm.σ tm.σFin,
    @Fintype.card_pos tm.σ tm.σFin ⟨tm.initialState⟩,
    (fun v => (σEquiv tm v).val),
    (fun n => if h : n < @Fintype.card tm.σ tm.σFin then (σEquiv tm).symm ⟨n, h⟩ else tm.initialState),
    (fun v => by simp),
    (fun v => (σEquiv tm v).isLt),
    @Fintype.card tm.K tm.kFin,
    (fun k => (kEquiv tm k).val),
    (fun k => (kEquiv tm k).isLt),
    fun a b h => (kEquiv tm).injective (Fin.ext h),
    flatList tm,
    (fun l => Classical.choose (flatList_placed tm l)),
    (fun l => Classical.choose_spec (flatList_placed tm l)),
    tm.k₀,
    (fun n => eIn.symm (symOut n)),
    tm.k₁,
    (fun y => bitCode (eOut y))⟩

theorem compile :
    ∃ (c : Code) (d : ℕ), ∀ (l : List (Bool ⊕ Bool)) (b : Bool) (n : ℕ),
      (flip bind (Turing.TM2.step tm.m))^[n] (some (Turing.initList tm (l.map eIn.invFun))) =
          some (Turing.haltList tm [eOut.invFun b]) →
      c.outputsWithin (l.map symIn) (d * n + d) [bitCode b] := by
  let E := envOf tm eIn eOut
  refine ⟨⟨E.P, E.nK, E.start tm.main, E.num tm.initialState, E.numK tm.k₀, E.numK tm.k₁⟩,
    E.L.length + 3, fun l b n hrun => ?_⟩

  have hin : List.Forall₂ (fun s y => E.decode tm.k₀ s = some y) (l.map symIn)
      (l.map eIn.invFun) := by
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.2 fun x _ => ?_
    have := E.decode_in (symIn_lt x)
    change E.decode tm.k₀ (symIn x) = some (eIn.symm (symOut (symIn x))) at this
    rw [symOut_symIn] at this
    exact this
  have hstk : (Turing.initList tm (l.map eIn.invFun)).stk =
      Function.update (fun _ => []) tm.k₀ (l.map eIn.invFun) := by
    funext k
    by_cases hk : k = tm.k₀
    · subst hk; simp [Turing.initList]
    · simp [Turing.initList, hk]
  have hrel : E.Rel (Turing.initList tm (l.map eIn.invFun))
      ⟨some (E.start tm.main), E.num tm.initialState,
        (List.replicate E.nK []).set (E.numK tm.k₀) (l.map symIn)⟩ := by
    refine ⟨rfl, rfl, ?_⟩
    rw [hstk]
    exact Env.StkRel.init tm.k₀ hin
  obtain ⟨t, ht, hpc, hst, hsr⟩ := E.sim_run n _ _ _ hrun hrel

  generalize hX : (step E.P)^[t] _ = X at hpc hst hsr
  obtain ⟨pc, a, T⟩ := X
  simp only [Cfg.pc,Cfg.state,Cfg.stk] at hpc hst hsr
  have hout : (Turing.haltList tm [eOut.invFun b]).stk tm.k₁ = [eOut.invFun b] := by
    simp [Turing.haltList]
  have h2 := hsr.2 tm.k₁
  rw [hout] at h2
  obtain ⟨s, hs, hy⟩ : ∃ s, T.getD (E.numK tm.k₁) [] = [s] ∧
      E.decode tm.k₁ s = some (eOut.invFun b) := by
    exact forall₂_singleton (R := fun s y => E.decode tm.k₁ s = some y) h2
  have hbit : E.outBit (eOut.invFun b) = bitCode b := by exact congrArg bitCode (eOut.right_inv b)
  obtain ⟨T', hfin, hT'⟩ := E.sim_fin a (by rw [hst]; exact E.num_lt _) T hsr.1 s
    (eOut.invFun b) hs hy (by rw [hbit]; exact bitCode_le b)
  have hpc' : pc = some E.L.length := hpc
  subst hpc'
  rw [← hX, ← Function.iterate_add_apply, hbit] at hfin
  rw [hbit] at hT'
  refine Code.outputsWithin_mono _ _ (t := 3 + t) ?_ _ ?_
  · have : E.L.length * n ≤ (E.L.length + 3) * n := Nat.mul_le_mul_right _ (by omega)
    omega
  · unfold Code.outputsWithin Code.run Code.init
    dsimp only [Code.prog,Code.nstk,Code.pc₀,Code.state₀,Code.kin,Code.kout]
    rw [hfin]
    exact ⟨rfl, hT'⟩

end Compile

end Micro
namespace Cook

open PEqualNP.Outside.L_lib_25639.Micro PEqualNP.Search

noncomputable def uvar : List ℕ → ℕ
  | [] => 0
  | a :: r => 2 ^ a * (2 * uvar r + 1)

noncomputable def vP (t q : ℕ) : ℕ := uvar [0, q, t]

noncomputable def vQ (t v : ℕ) : ℕ := uvar [1, v, t]

noncomputable def vC (t k j x : ℕ) : ℕ := uvar [2, k, x, j, t]

noncomputable def imp (prem : List ℕ) (concl : ℕ) : Clause :=
  prem.map (fun x => (x, false)) ++ [(concl, true)]

noncomputable def pcCode : Option ℕ → ℕ
  | none => 0
  | some n => n + 1

noncomputable def instrAt (P : List Instr) : ℕ → Instr
  | 0 => .halt
  | q + 1 => P.getD q .halt

noncomputable def nextCode (i : Instr) (v : ℕ) : ℕ :=
  match i with
  | (Sum.inl ⟨_, _, next⟩) => next + 1
  | (Sum.inr (Sum.inl ⟨_, _, _, next⟩)) => next + 1
  | (Sum.inr (Sum.inr (Sum.inl ⟨_, _, _, next⟩))) => next + 1
  | (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨_, next⟩)))) => next + 1
  | (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨tbl, next₁, next₂⟩))))) => (if tbl.getD v 0 ≠ 0 then next₁ else next₂) + 1
  | (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl tbl)))))) => tbl.getD v 0 + 1
  | (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))) => 0

noncomputable def rdStack (i : Instr) : Option ℕ :=
  match i with
  | (Sum.inr (Sum.inl ⟨k, _, _, _⟩)) => some k
  | (Sum.inr (Sum.inr (Sum.inl ⟨k, _, _, _⟩))) => some k
  | _ => none

noncomputable def newState (i : Instr) (v a : ℕ) : ℕ :=
  match i with
  | (Sum.inr (Sum.inl ⟨_, tbl, w, _⟩)) => tbl.getD (v * w + a) 0
  | (Sum.inr (Sum.inr (Sum.inl ⟨_, tbl, w, _⟩))) => tbl.getD (v * w + a) 0
  | (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨tbl, _⟩)))) => tbl.getD v 0
  | _ => v

noncomputable abbrev Op := Unit ⊕ (List ℕ) ⊕ Unit

noncomputable abbrev Op.keep  : Op := (Sum.inl ())
noncomputable abbrev Op.push (tbl : List ℕ) : Op := (Sum.inr (Sum.inl tbl))
noncomputable abbrev Op.pop  : Op := (Sum.inr (Sum.inr ()))

theorem Op.elimCases {motive : Op → Prop} (i : Op)
    (keep : motive (Op.keep ))
    (push : ∀ (tbl : List ℕ), motive (Op.push tbl))
    (pop : motive (Op.pop )) : motive i := by
  rcases i with ⟨⟩ | tbl | ⟨⟩
  · exact keep
  · exact push tbl
  · exact pop

@[simp] theorem Op.keep_push (l : List ℕ) : Op.keep ≠ Op.push l := by simp [Op.keep,Op.push]

@[simp] theorem Op.keep_pop : Op.keep ≠ Op.pop := by simp [Op.keep,Op.pop]

@[simp] theorem Op.push_keep (l : List ℕ) : Op.push l ≠ Op.keep := by simp [Op.push,Op.keep]

@[simp] theorem Op.push_pop (l : List ℕ) : Op.push l ≠ Op.pop := by simp [Op.push,Op.pop]

@[simp] theorem Op.pop_keep : Op.pop ≠ Op.keep := by simp [Op.pop,Op.keep]

@[simp] theorem Op.pop_push (l : List ℕ) : Op.pop ≠ Op.push l := by simp [Op.pop,Op.push]

noncomputable def stackOp (i : Instr) (k : ℕ) : Op :=
  match i with
  | (Sum.inl ⟨k', tbl, _⟩) => if k' = k then .push tbl else .keep
  | (Sum.inr (Sum.inl ⟨k', _, _, _⟩)) => if k' = k then .pop else .keep
  | _ => .keep

noncomputable def reads (K B t : ℕ) (o : Option ℕ) : List (List ℕ × ℕ) :=
  match o with
  | none => [([], 0)]
  | some k =>
    if k < K then (List.range (B + 1)).map fun x => ([vC t k 0 x], x)
    else [([], 0)]

noncomputable def pcClauses (B t q : ℕ) (i : Instr) : CNF :=
  (List.range B).map fun v => imp [vP t q, vQ t v] (vP (t + 1) (nextCode i v))

noncomputable def stateClauses (K B t q : ℕ) (i : Instr) : CNF :=
  (List.range B).flatMap fun v =>
    (reads K B t (rdStack i)).map fun r =>
      imp (vP t q :: vQ t v :: r.1) (vQ (t + 1) (newState i v r.2))

noncomputable def cellClauses (H B t q k : ℕ) (op : Op) : CNF :=
  match op with
  | (Sum.inl ()) =>
    (List.range H).flatMap fun j =>
      (List.range (B + 1)).map fun x => imp [vP t q, vC t k j x] (vC (t + 1) k j x)
  | (Sum.inr (Sum.inl tbl)) =>
    ((List.range B).map fun v =>
      imp [vP t q, vQ t v] (vC (t + 1) k 0 (tbl.getD v 0 + 1)))
    ++ ((List.range (H - 1)).flatMap fun j =>
      (List.range (B + 1)).map fun x => imp [vP t q, vC t k j x] (vC (t + 1) k (j + 1) x))
  | (Sum.inr (Sum.inr ())) =>
    ((List.range (H - 1)).flatMap fun j =>
      (List.range (B + 1)).map fun x => imp [vP t q, vC t k (j + 1) x] (vC (t + 1) k j x))
    ++ [imp [vP t q] (vC (t + 1) k (H - 1) 0)]

noncomputable def stepClauses (K H B : ℕ) (P : List Instr) (t : ℕ) : CNF :=
  (List.range (B + 1)).flatMap fun q =>
    pcClauses B t q (instrAt P q) ++ stateClauses K B t q (instrAt P q) ++
      (List.range K).flatMap fun k => cellClauses H B t q k (stackOp (instrAt P q) k)

noncomputable def initClauses (c : Code) (zs : List ℕ) (m H : ℕ) : CNF :=
  [imp [] (vP 0 (c.pc₀ + 1)), imp [] (vQ 0 c.state₀)]
  ++ ((List.range c.nstk).flatMap fun k =>
    if k = c.kin then [] else (List.range H).map fun j => imp [] (vC 0 k j 0))
  ++ (if c.kin < c.nstk then
      ((List.range zs.length).map fun j => imp [] (vC 0 c.kin j (zs.getD j 0 + 1)))
      ++ ((List.range m).map fun j =>
        [(vC 0 c.kin (zs.length + j) 0, true), (vC 0 c.kin (zs.length + j) 3, true),
          (vC 0 c.kin (zs.length + j) 4, true)])
      ++ ((List.range (m - 1)).map fun j =>
        imp [vC 0 c.kin (zs.length + j) 0] (vC 0 c.kin (zs.length + (j + 1)) 0))
      ++ ((List.range H).map fun j => imp [] (vC 0 c.kin (zs.length + m + j) 0))
    else [])

noncomputable def finalClauses (c : Code) (B T : ℕ) : CNF :=
  ((List.range B).map fun p => [(vP T (p + 1), false)])
  ++ (if c.kout < c.nstk then
      [[(vC T c.kout 0 0, false)]]
      ++ ((List.range B).flatMap fun x =>
        if x = 1 then [] else [[(vC T c.kout 0 (x + 1), false)]])
      ++ ((List.range B).map fun x => [(vC T c.kout 1 (x + 1), false)])
    else [[]])

noncomputable def Instr.bd : Instr → ℕ
  | (Sum.inl ⟨_, tbl, next⟩) => tbl.sum + next
  | (Sum.inr (Sum.inl ⟨_, tbl, _, next⟩)) => tbl.sum + next
  | (Sum.inr (Sum.inr (Sum.inl ⟨_, tbl, _, next⟩))) => tbl.sum + next
  | (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨tbl, next⟩)))) => tbl.sum + next
  | (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨_, next₁, next₂⟩))))) => next₁ + next₂
  | (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl tbl)))))) => tbl.sum
  | (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))) => 0

noncomputable def bound (c : Code) : ℕ :=
  c.pc₀ + c.state₀ + (c.prog.map Instr.bd).sum + 4

noncomputable def cellsOf (n m T : ℕ) : ℕ := n + m + T + 2

noncomputable def tableau (c : Code) (zs : List ℕ) (m T : ℕ) : CNF :=
  initClauses c zs m (cellsOf zs.length m T)
  ++ ((List.range T).flatMap fun t =>
    stepClauses c.nstk (cellsOf zs.length m T) (bound c) c.prog t)
  ++ finalClauses c (bound c) T

end Cook
namespace Cook

open PEqualNP.Outside.L_lib_25639.Micro PEqualNP.Search

namespace Snd

noncomputable def cellVal (st : List ℕ) (j : ℕ) : ℕ :=
  match st[j]? with
  | none => 0
  | some s => s + 1

theorem cellVal_nil (j : ℕ) : cellVal [] j = 0 := by simp [cellVal]

theorem cellVal_cons_zero (a : ℕ) (st : List ℕ) : cellVal (a :: st) 0 = a + 1 := by
  simp [cellVal]

theorem cellVal_cons_succ (a : ℕ) (st : List ℕ) (j : ℕ) :
    cellVal (a :: st) (j + 1) = cellVal st j := by
  simp [cellVal]

theorem cellVal_tail (st : List ℕ) (j : ℕ) : cellVal st.tail j = cellVal st (j + 1) := by
  cases st <;> simp [cellVal]

theorem cellVal_of_le {st : List ℕ} {j : ℕ} (h : st.length ≤ j) : cellVal st j = 0 := by
  simp [cellVal, List.getElem?_eq_none h]

theorem cellVal_zero (st : List ℕ) : cellVal st 0 = topIndex st := by
  cases st <;> simp [cellVal, topIndex]

theorem cellVal_le {st : List ℕ} {B : ℕ} (h : ∀ s ∈ st, s < B) (j : ℕ) : cellVal st j ≤ B := by
  rcases hj : st[j]? with _ | s
  · simp [cellVal, hj]
  · simp only [cellVal, hj]
    exact Nat.succ_le_of_lt (h s (List.mem_of_getElem? hj))

theorem cellVal_append_left {zs r : List ℕ} {j : ℕ} (h : j < zs.length) :
    cellVal (zs ++ r) j = zs.getD j 0 + 1 := by
  simp [cellVal, List.getElem?_append_left h, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h]

theorem cellVal_append_right (zs r : List ℕ) (j : ℕ) :
    cellVal (zs ++ r) (zs.length + j) = cellVal r j := by
  simp [cellVal, List.getElem?_append_right]

theorem getD_le_sum (tbl : List ℕ) (v : ℕ) : tbl.getD v 0 ≤ tbl.sum := by
  induction tbl generalizing v with
  | nil => simp
  | cons a r ih =>
    cases v with
    | zero => simp
    | succ v =>
      simp only [List.getD_cons_succ, List.sum_cons]
      exact (ih v).trans (Nat.le_add_left _ _)

theorem le_sum_of_mem {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons b r ih =>
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · simp only [List.sum_cons]
      exact (ih h).trans (Nat.le_add_left _ _)

theorem eval_all {σ : Assignment} {φ : CNF} (h : CNF.eval σ φ = true) {cl : Clause}
    (hc : cl ∈ φ) : Clause.eval σ cl = true := by
  unfold CNF.eval at h
  exact List.all_eq_true.1 h cl hc

theorem imp_true {σ : Assignment} {prem : List ℕ} {concl : ℕ}
    (h : Clause.eval σ (imp prem concl) = true) (hp : ∀ x ∈ prem, σ x = true) :
    σ concl = true := by
  unfold Clause.eval imp at h
  rcases List.any_eq_true.1 h with ⟨l, hl, he⟩
  rcases List.mem_append.1 hl with hl | hl
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hl
    have := hp x hx
    simp [Literal.eval, this] at he
  · rw [List.mem_singleton] at hl
    subst hl
    simpa [Literal.eval] using he

theorem imp0 {σ : Assignment} {a : ℕ} (h : Clause.eval σ (imp [] a) = true) : σ a = true :=
  imp_true h (by simp)

theorem imp1 {σ : Assignment} {x a : ℕ} (h : Clause.eval σ (imp [x] a) = true)
    (hx : σ x = true) : σ a = true :=
  imp_true h (by simpa using hx)

theorem imp2 {σ : Assignment} {x y a : ℕ} (h : Clause.eval σ (imp [x, y] a) = true)
    (hx : σ x = true) (hy : σ y = true) : σ a = true :=
  imp_true h (by simp [hx, hy])

theorem unit_false {σ : Assignment} {x : ℕ} (h : Clause.eval σ [(x, false)] = true) :
    σ x = false := by
  simpa [Clause.eval, Literal.eval] using h

theorem step_eq (P : List Instr) (cfg : Cfg) :
    step P cfg = exec (instrAt P (pcCode cfg.pc)) cfg.state cfg.stk := by
  rcases cfg with ⟨pc, v, S⟩
  cases pc with
  | none => rfl
  | some n =>
    simp only [step, pcCode, instrAt, List.getD_eq_getElem?_getD]
    cases P[n]? <;> rfl

theorem exec_pc (i : Instr) (v : ℕ) (S : List (List ℕ)) :
    pcCode (exec i v S).pc = nextCode i v := by
  cases i using Instr.elimCases <;> rfl

theorem exec_state (i : Instr) (v : ℕ) (S : List (List ℕ)) :
    (exec i v S).state =
      newState i v (match rdStack i with
        | none => 0
        | some k => topIndex (S.getD k [])) := by
  cases i using Instr.elimCases <;> rfl

theorem exec_len (i : Instr) (v : ℕ) (S : List (List ℕ)) :
    (exec i v S).stk.length = S.length := by
  cases i using Instr.elimCases <;> simp [exec]

theorem exec_stk (i : Instr) (v : ℕ) (S : List (List ℕ)) (k : ℕ) (hk : k < S.length) :
    (exec i v S).stk.getD k [] =
      match stackOp i k with
      | (Sum.inl ()) => S.getD k []
      | (Sum.inr (Sum.inl tbl)) => tbl.getD v 0 :: S.getD k []
      | (Sum.inr (Sum.inr ())) => (S.getD k []).tail := by
  cases i using Instr.elimCases with
  | push k' tbl nx =>
    by_cases h : k' = k
    · subst h
      simp [exec, stackOp, List.getD_eq_getElem?_getD, hk]
    · simp [exec, stackOp, List.getD_eq_getElem?_getD, h, List.getElem?_set_ne h]
  | pop k' tbl w nx =>
    by_cases h : k' = k
    · subst h
      simp [exec, stackOp, List.getD_eq_getElem?_getD, hk]
    · simp [exec, stackOp, List.getD_eq_getElem?_getD, h, List.getElem?_set_ne h]
  | _ => rfl

theorem stackOp_push_bd {i : Instr} {k : ℕ} {tbl : List ℕ} (h : stackOp i k = .push tbl) :
    tbl.sum ≤ Instr.bd i := by
  cases i using Instr.elimCases with
  | push k' tbl' nx =>
    simp only [stackOp] at h
    split_ifs at h
    cases h
    simp [Instr.bd]
  | pop k' tbl' w nx =>
    simp only [stackOp] at h
    split_ifs at h; cases h
  | _ => cases h

theorem nextCode_le {i : Instr} {B : ℕ} (h : Instr.bd i < B) (v : ℕ) : nextCode i v ≤ B := by
  cases i using Instr.elimCases with
  | branch tbl a b =>
    simp only [nextCode, Instr.bd] at *
    split_ifs <;> omega
  | goto tbl =>
    simp only [nextCode, Instr.bd] at *
    have := getD_le_sum tbl v
    omega
  | halt => exact Nat.zero_le _
  | _ =>
    simp only [nextCode, Instr.bd] at *
    omega

theorem exec_state_lt {i : Instr} {B v : ℕ} (h : Instr.bd i < B) (hv : v < B)
    (S : List (List ℕ)) : (exec i v S).state < B := by
  cases i using Instr.elimCases with
  | pop k tbl w nx =>
    simp only [exec, Instr.bd,Cfg.state_mk] at *
    have := getD_le_sum tbl (v * w + topIndex (S.getD k []))
    omega
  | peek k tbl w nx =>
    simp only [exec, Instr.bd,Cfg.state_mk] at *
    have := getD_le_sum tbl (v * w + topIndex (S.getD k []))
    omega
  | load tbl nx =>
    simp only [exec, Instr.bd,Cfg.state_mk] at *
    have := getD_le_sum tbl v
    omega
  | _ => exact hv

theorem instrAt_bd {P : List Instr} {B : ℕ} (hP : ∀ i ∈ P, Instr.bd i < B) (hB : 0 < B)
    (q : ℕ) : Instr.bd (instrAt P q) < B := by
  cases q with
  | zero => exact hB
  | succ n =>
    simp only [instrAt, List.getD_eq_getElem?_getD]
    rcases hn : P[n]? with _ | i
    · exact hB
    · exact hP i (List.mem_of_getElem? hn)

theorem mem_step {K H B t q : ℕ} {P : List Instr} {cl : Clause} (hq : q ≤ B)
    (h : cl ∈ pcClauses B t q (instrAt P q) ∨ cl ∈ stateClauses K B t q (instrAt P q) ∨
      ∃ k < K, cl ∈ cellClauses H B t q k (stackOp (instrAt P q) k)) :
    cl ∈ stepClauses K H B P t := by
  simp only [stepClauses, List.mem_flatMap, List.mem_range, List.mem_append]
  refine ⟨q, Nat.lt_succ_of_le hq, ?_⟩
  rcases h with h | h | ⟨k, hk, h⟩
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr ⟨k, hk, h⟩

theorem keep_cl {σ : Assignment} {H B t q k : ℕ}
    (hcl : ∀ cl ∈ cellClauses H B t q k .keep, Clause.eval σ cl = true) {j x : ℕ}
    (hj : j < H) (hx : x ≤ B) (hp : σ (vP t q) = true) (hc : σ (vC t k j x) = true) :
    σ (vC (t + 1) k j x) = true :=
  imp2 (hcl _ (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj,
    List.mem_map.2 ⟨x, List.mem_range.2 (Nat.lt_succ_of_le hx), rfl⟩⟩)) hp hc

theorem push_cl_top {σ : Assignment} {H B t q k : ℕ} {tbl : List ℕ}
    (hcl : ∀ cl ∈ cellClauses H B t q k (.push tbl), Clause.eval σ cl = true) {v : ℕ}
    (hv : v < B) (hp : σ (vP t q) = true) (hq : σ (vQ t v) = true) :
    σ (vC (t + 1) k 0 (tbl.getD v 0 + 1)) = true :=
  imp2 (hcl _ (List.mem_append_left _ (List.mem_map.2 ⟨v, List.mem_range.2 hv, rfl⟩))) hp hq

theorem push_cl_shift {σ : Assignment} {H B t q k : ℕ} {tbl : List ℕ}
    (hcl : ∀ cl ∈ cellClauses H B t q k (.push tbl), Clause.eval σ cl = true) {j x : ℕ}
    (hj : j < H - 1) (hx : x ≤ B) (hp : σ (vP t q) = true) (hc : σ (vC t k j x) = true) :
    σ (vC (t + 1) k (j + 1) x) = true :=
  imp2 (hcl _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj,
    List.mem_map.2 ⟨x, List.mem_range.2 (Nat.lt_succ_of_le hx), rfl⟩⟩))) hp hc

theorem pop_cl_shift {σ : Assignment} {H B t q k : ℕ}
    (hcl : ∀ cl ∈ cellClauses H B t q k .pop, Clause.eval σ cl = true) {j x : ℕ}
    (hj : j < H - 1) (hx : x ≤ B) (hp : σ (vP t q) = true)
    (hc : σ (vC t k (j + 1) x) = true) : σ (vC (t + 1) k j x) = true :=
  imp2 (hcl _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj,
    List.mem_map.2 ⟨x, List.mem_range.2 (Nat.lt_succ_of_le hx), rfl⟩⟩))) hp hc

theorem pop_cl_last {σ : Assignment} {H B t q k : ℕ}
    (hcl : ∀ cl ∈ cellClauses H B t q k .pop, Clause.eval σ cl = true)
    (hp : σ (vP t q) = true) : σ (vC (t + 1) k (H - 1) 0) = true :=
  imp1 (hcl _ (List.mem_append_right _ (List.mem_singleton.2 rfl))) hp

noncomputable def Inv (σ : Assignment) (K H B h t : ℕ) (cfg : Cfg) : Prop :=
  (σ (vP t (pcCode cfg.pc)) = true) ∧
  (σ (vQ t cfg.state) = true) ∧
  (∀ k < K, ∀ j < H, σ (vC t k j (cellVal (cfg.stk.getD k []) j)) = true) ∧
  (cfg.stk.length = K) ∧
  (pcCode cfg.pc ≤ B) ∧
  (cfg.state < B) ∧
  (∀ k < K, ∀ s ∈ cfg.stk.getD k [], s < B) ∧
  (∀ k < K, (cfg.stk.getD k []).length ≤ h)
noncomputable abbrev Inv.pc {σ : Assignment} {K H B h t : ℕ} {cfg : Cfg} (a : Inv σ K H B h t cfg) : σ (vP t (pcCode cfg.pc)) = true := a.1
noncomputable abbrev Inv.st {σ : Assignment} {K H B h t : ℕ} {cfg : Cfg} (a : Inv σ K H B h t cfg) : σ (vQ t cfg.state) = true := a.2.1
noncomputable abbrev Inv.cell {σ : Assignment} {K H B h t : ℕ} {cfg : Cfg} (a : Inv σ K H B h t cfg) : ∀ k < K, ∀ j < H, σ (vC t k j (cellVal (cfg.stk.getD k []) j)) = true := a.2.2.1
noncomputable abbrev Inv.pcB {σ : Assignment} {K H B h t : ℕ} {cfg : Cfg} (a : Inv σ K H B h t cfg) : pcCode cfg.pc ≤ B := a.2.2.2.2.1
noncomputable abbrev Inv.symB {σ : Assignment} {K H B h t : ℕ} {cfg : Cfg} (a : Inv σ K H B h t cfg) : ∀ k < K, ∀ s ∈ cfg.stk.getD k [], s < B := a.2.2.2.2.2.2.1
noncomputable abbrev Inv.ht {σ : Assignment} {K H B h t : ℕ} {cfg : Cfg} (a : Inv σ K H B h t cfg) : ∀ k < K, (cfg.stk.getD k []).length ≤ h := a.2.2.2.2.2.2.2

theorem reads_ok {σ : Assignment} {K H B t : ℕ} {S : List (List ℕ)} (hlen : S.length = K)
    (hcell : ∀ k < K, ∀ j < H, σ (vC t k j (cellVal (S.getD k []) j)) = true) (hH : 0 < H)
    (hsym : ∀ k < K, ∀ s ∈ S.getD k [], s < B) (o : Option ℕ) :
    ∃ r ∈ reads K B t o, (∀ x ∈ r.1, σ x = true) ∧
      r.2 = (match o with
        | none => 0
        | some k => topIndex (S.getD k [])) := by
  cases o with
  | none => exact ⟨([], 0), by simp [reads], by simp, rfl⟩
  | some k =>
    by_cases hk : k < K
    · refine ⟨([vC t k 0 (cellVal (S.getD k []) 0)], cellVal (S.getD k []) 0), ?_, ?_,
        cellVal_zero _⟩
      · simp only [reads, hk, ↓reduceIte]
        exact List.mem_map.2 ⟨_, List.mem_range.2
          (Nat.lt_succ_of_le (cellVal_le (hsym k hk) 0)), rfl⟩
      · intro x hx
        rw [List.mem_singleton] at hx
        subst hx
        exact hcell k hk 0 hH
    · refine ⟨([], 0), by simp [reads, hk], by simp, ?_⟩
      have : S.getD k [] = [] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
        rfl
      show 0 = topIndex (S.getD k [])
      rw [this]
      rfl

theorem step_inv {σ : Assignment} {K H B h t : ℕ} {P : List Instr} {cfg : Cfg}
    (hI : Inv σ K H B h t cfg) (hH : h < H) (hP : ∀ i ∈ P, Instr.bd i < B)
    (hc : ∀ cl ∈ stepClauses K H B P t, Clause.eval σ cl = true) :
    Inv σ K H B (h + 1) (t + 1) (step P cfg) := by
  obtain ⟨hpc, hst, hcell, hlen, hpcB, hstB, hsymB, hht⟩ := hI
  rw [step_eq]
  have hbd : Instr.bd (instrAt P (pcCode cfg.pc)) < B :=
    instrAt_bd hP (Nat.lt_of_le_of_lt (Nat.zero_le _) hstB) _
  have hcl : ∀ k < K, ∀ cl ∈ cellClauses H B t (pcCode cfg.pc) k
      (stackOp (instrAt P (pcCode cfg.pc)) k), Clause.eval σ cl = true :=
    fun k hk cl hm => hc cl (mem_step hpcB (Or.inr (Or.inr ⟨k, hk, hm⟩)))
  have hstk := fun k (hk : k < K) =>
    exec_stk (instrAt P (pcCode cfg.pc)) cfg.state cfg.stk k (hlen ▸ hk)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [exec_pc]
    exact imp2 (hc _ (mem_step hpcB (Or.inl
      (List.mem_map.2 ⟨cfg.state, List.mem_range.2 hstB, rfl⟩)))) hpc hst
  · rw [exec_state]
    obtain ⟨r, hr, hprem, hr2⟩ := reads_ok (σ := σ) (B := B) (t := t) hlen hcell
      (Nat.lt_of_le_of_lt (Nat.zero_le _) hH) hsymB (rdStack (instrAt P (pcCode cfg.pc)))
    rw [← hr2]
    refine imp_true (hc _ (mem_step hpcB (Or.inr (Or.inl
      (List.mem_flatMap.2 ⟨cfg.state, List.mem_range.2 hstB,
        List.mem_map.2 ⟨r, hr, rfl⟩⟩))))) ?_
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hpc
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hst
    · exact hprem x hx
  · intro k hk j hj
    have hs := hstk k hk
    have hcl' := hcl k hk
    cases hop : stackOp (instrAt P (pcCode cfg.pc)) k using Op.elimCases with
    | keep =>
      rw [hop] at hs hcl'
      simp only at hs
      rw [hs]
      exact keep_cl hcl' hj (cellVal_le (hsymB k hk) j) hpc (hcell k hk j hj)
    | push tbl =>
      rw [hop] at hs hcl'
      simp only at hs
      rw [hs]
      cases j with
      | zero =>
        rw [cellVal_cons_zero]
        exact push_cl_top hcl' hstB hpc hst
      | succ j =>
        rw [cellVal_cons_succ]
        exact push_cl_shift hcl' (by omega) (cellVal_le (hsymB k hk) j) hpc
          (hcell k hk j (by omega))
    | pop =>
      rw [hop] at hs hcl'
      simp only at hs
      rw [hs, cellVal_tail]
      by_cases hj' : j < H - 1
      · exact pop_cl_shift hcl' hj' (cellVal_le (hsymB k hk) (j + 1)) hpc
          (hcell k hk (j + 1) (by omega))
      · have h0 : cellVal (cfg.stk.getD k []) (j + 1) = 0 :=
          cellVal_of_le (by have := hht k hk; omega)
        have hjH : j = H - 1 := by omega
        rw [h0, hjH]
        exact pop_cl_last hcl' hpc
  · exact (exec_len _ _ _).trans hlen
  · rw [exec_pc]
    exact nextCode_le hbd _
  · exact exec_state_lt hbd hstB _
  · intro k hk s hs'
    have hs := hstk k hk
    cases hop : stackOp (instrAt P (pcCode cfg.pc)) k using Op.elimCases with
    | keep =>
      rw [hop] at hs
      simp only at hs
      rw [hs] at hs'
      exact hsymB k hk s hs'
    | push tbl =>
      rw [hop] at hs
      simp only at hs
      rw [hs] at hs'
      rcases List.mem_cons.1 hs' with rfl | hs'
      · have h1 := getD_le_sum tbl cfg.state
        have h2 := stackOp_push_bd hop
        omega
      · exact hsymB k hk s hs'
    | pop =>
      rw [hop] at hs
      simp only at hs
      rw [hs] at hs'
      exact hsymB k hk s (List.mem_of_mem_tail hs')
  · intro k hk
    have hs := hstk k hk
    have hl := hht k hk
    cases hop : stackOp (instrAt P (pcCode cfg.pc)) k using Op.elimCases with
    | keep =>
      rw [hop] at hs
      simp only at hs
      rw [hs]
      omega
    | push tbl =>
      rw [hop] at hs
      simp only at hs
      rw [hs, List.length_cons]
      omega
    | pop =>
      rw [hop] at hs
      simp only at hs
      rw [hs, List.length_tail]
      omega

theorem wit_exists (f : ℕ → ℕ → Bool) (m : ℕ)
    (h1 : ∀ j < m, f j 0 = true ∨ f j 3 = true ∨ f j 4 = true)
    (h2 : ∀ j, j + 1 < m → f j 0 = true → f (j + 1) 0 = true) :
    ∃ w : List Bool, w.length ≤ m ∧
      ∀ j < m, f j (cellVal (w.map (fun b => cond b 3 2)) j) = true := by
  induction m generalizing f with
  | zero => exact ⟨[], Nat.le_refl _, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ m ih =>
    by_cases h0 : f 0 0 = true
    · refine ⟨[], Nat.zero_le _, fun j hj => ?_⟩
      simp only [List.map_nil, cellVal_nil]
      induction j with
      | zero => exact h0
      | succ j ihj => exact h2 j hj (ihj (by omega))
    · obtain ⟨w, hw, hwj⟩ := ih (fun j => f (j + 1)) (fun j hj => h1 (j + 1) (by omega))
        (fun j hj => h2 (j + 1) (by omega))
      rcases h1 0 (Nat.succ_pos _) with h | h | h
      · exact absurd h h0
      · refine ⟨false :: w, by simpa using hw, fun j hj => ?_⟩
        cases j with
        | zero => simpa [cellVal_cons_zero] using h
        | succ j => simpa [cellVal_cons_succ] using hwj j (by omega)
      · refine ⟨true :: w, by simpa using hw, fun j hj => ?_⟩
        cases j with
        | zero => simpa [cellVal_cons_zero] using h
        | succ j => simpa [cellVal_cons_succ] using hwj j (by omega)

theorem wit {σ : Assignment} (c : Code) (zs : List ℕ) (m H : ℕ)
    (hinit : ∀ cl ∈ initClauses c zs m H, Clause.eval σ cl = true) :
    ∃ w : List Bool, w.length ≤ m ∧ (c.kin < c.nstk → ∀ j < m,
      σ (vC 0 c.kin (zs.length + j) (cellVal (w.map (fun b => cond b 3 2)) j)) = true) := by
  by_cases hk : c.kin < c.nstk
  · unfold initClauses at hinit
    simp only [hk, ↓reduceIte] at hinit
    have h1 : ∀ j < m, σ (vC 0 c.kin (zs.length + j) 0) = true ∨
        σ (vC 0 c.kin (zs.length + j) 3) = true ∨ σ (vC 0 c.kin (zs.length + j) 4) = true := by
      intro j hj
      have := hinit _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)))))
      simpa [Clause.eval, Literal.eval] using this
    have h2 : ∀ j, j + 1 < m → σ (vC 0 c.kin (zs.length + j) 0) = true →
        σ (vC 0 c.kin (zs.length + (j + 1)) 0) = true := by
      intro j hj h0
      exact imp1 (hinit _ (List.mem_append_right _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_map.2 ⟨j, List.mem_range.2 (by omega), rfl⟩))))) h0
    obtain ⟨w, hw, hj⟩ := wit_exists (fun j x => σ (vC 0 c.kin (zs.length + j) x)) m h1 h2
    exact ⟨w, hw, fun _ => hj⟩
  · exact ⟨[], Nat.zero_le _, fun h => absurd h hk⟩

theorem init_stk_kin (c : Code) (inp : List ℕ) (hk : c.kin < c.nstk) :
    (c.init inp).stk.getD c.kin [] = inp := by
  simp [Code.init, List.getD_eq_getElem?_getD, hk]

theorem init_stk_ne (c : Code) (inp : List ℕ) {k : ℕ} (hne : k ≠ c.kin) :
    (c.init inp).stk.getD k [] = [] := by
  simp only [Code.init]
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne), List.getElem?_replicate]
  split_ifs <;> rfl

theorem init_inv {σ : Assignment} (c : Code) (zs : List ℕ) (m H : ℕ) (w : List Bool)
    (hz : ∀ z ∈ zs, z < 4) (hw : w.length ≤ m)
    (hinit : ∀ cl ∈ initClauses c zs m H, Clause.eval σ cl = true)
    (hwit : c.kin < c.nstk → ∀ j < m,
      σ (vC 0 c.kin (zs.length + j) (cellVal (w.map (fun b => cond b 3 2)) j)) = true) :
    Inv σ c.nstk H (bound c) (zs.length + m) 0
      (c.init (zs ++ w.map (fun b => cond b 3 2))) := by
  unfold initClauses at hinit
  have hB : 4 ≤ bound c := by unfold bound; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact imp0 (hinit _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_cons.2 (Or.inl rfl)))))
  · exact imp0 (hinit _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_cons.2 (Or.inr (List.mem_cons.2 (Or.inl rfl)))))))
  · intro k hk j hj
    by_cases hkin : k = c.kin
    · subst hkin
      simp only [hk, ↓reduceIte] at hinit
      rw [init_stk_kin c _ hk]
      rcases Nat.lt_or_ge j zs.length with h1 | h1
      · rw [cellVal_append_left h1]
        exact imp0 (hinit _ (List.mem_append_right _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _
            (List.mem_map.2 ⟨j, List.mem_range.2 h1, rfl⟩))))))
      · obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le h1
        rw [cellVal_append_right]
        rcases Nat.lt_or_ge j' m with h2 | h2
        · exact hwit hk j' h2
        · obtain ⟨j'', rfl⟩ := Nat.exists_eq_add_of_le h2
          rw [cellVal_of_le (by rw [List.length_map]; omega)]
          have := imp0 (hinit _ (List.mem_append_right _ (List.mem_append_right _
            (List.mem_map.2 ⟨j'', List.mem_range.2 (by omega), rfl⟩))))
          rwa [Nat.add_assoc] at this
    · rw [init_stk_ne c _ hkin, cellVal_nil]
      exact imp0 (hinit _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.2 ⟨k, List.mem_range.2 hk, by
          simp only [hkin, ↓reduceIte]
          exact List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩⟩))))
  · simp [Code.init]
  · show c.pc₀ + 1 ≤ bound c
    unfold bound
    omega
  · show c.state₀ < bound c
    unfold bound
    omega
  · intro k hk s hs
    by_cases hkin : k = c.kin
    · subst hkin
      rw [init_stk_kin c _ hk] at hs
      rcases List.mem_append.1 hs with hs | hs
      · exact Nat.lt_of_lt_of_le (hz s hs) hB
      · obtain ⟨b, -, rfl⟩ := List.mem_map.1 hs
        cases b <;> simp <;> omega
    · rw [init_stk_ne c _ hkin] at hs
      simp at hs
  · intro k hk
    by_cases hkin : k = c.kin
    · subst hkin
      rw [init_stk_kin c _ hk, List.length_append, List.length_map]
      omega
    · rw [init_stk_ne c _ hkin]
      exact Nat.zero_le _

theorem prog_bd (c : Code) : ∀ i ∈ c.prog, Instr.bd i < bound c := by
  intro i hi
  have := le_sum_of_mem (List.mem_map_of_mem (f := Instr.bd) hi)
  unfold bound
  omega

theorem final_out {σ : Assignment} {c : Code} {H B h T : ℕ} {cfg : Cfg}
    (hI : Inv σ c.nstk H B h T cfg) (hH : 2 ≤ H)
    (hf : ∀ cl ∈ finalClauses c B T, Clause.eval σ cl = true) :
    cfg.pc = none ∧ cfg.stk.getD c.kout [] = [1] := by
  unfold finalClauses at hf
  constructor
  · rcases hpc : cfg.pc with _ | n
    · rfl
    · have h1 := hI.pc
      have h2 := hI.pcB
      rw [hpc] at h1 h2
      have h3 := unit_false (hf _ (List.mem_append_left _
        (List.mem_map.2 ⟨n, List.mem_range.2 h2, rfl⟩)))
      rw [show pcCode (some n) = n + 1 from rfl, h3] at h1
      cases h1
  · by_cases hk : c.kout < c.nstk
    · simp only [hk, ↓reduceIte] at hf
      have h0 := hI.cell c.kout hk 0 (by omega)
      have h1 := hI.cell c.kout hk 1 (by omega)
      have hsym := hI.symB c.kout hk
      have hA : σ (vC T c.kout 0 0) = false :=
        unit_false (hf _ (List.mem_append_right _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_singleton.2 rfl)))))
      have hBx : ∀ x < B, x ≠ 1 → σ (vC T c.kout 0 (x + 1)) = false := fun x hx hne =>
        unit_false (hf _ (List.mem_append_right _ (List.mem_append_left _
          (List.mem_append_right _ (List.mem_flatMap.2 ⟨x, List.mem_range.2 hx, by
            simp only [hne, ↓reduceIte]
            exact List.mem_singleton.2 rfl⟩)))))
      have hCx : ∀ x < B, σ (vC T c.kout 1 (x + 1)) = false := fun x hx =>
        unit_false (hf _ (List.mem_append_right _ (List.mem_append_right _
          (List.mem_map.2 ⟨x, List.mem_range.2 hx, rfl⟩))))
      rcases hO : cfg.stk.getD c.kout [] with _ | ⟨a, r⟩
      · rw [hO, cellVal_nil, hA] at h0
        cases h0
      · rw [hO] at h0 h1 hsym
        rw [cellVal_cons_zero] at h0
        have ha : a = 1 := by
          by_contra hne
          rw [hBx a (hsym a (by simp)) hne] at h0
          cases h0
        subst ha
        rcases r with _ | ⟨b, r'⟩
        · rfl
        · rw [cellVal_cons_succ, cellVal_cons_zero, hCx b (hsym b (by simp))] at h1
          cases h1
    · have := hf [] (List.mem_append_right _ (by
        simp only [hk, ↓reduceIte]
        exact List.mem_singleton.2 rfl))
      simp [Clause.eval] at this

end Snd

theorem accepts_of_sat (c : Code) (zs : List ℕ) (m T : ℕ) (hz : ∀ z ∈ zs, z < 4)
    (h : PEqualNP.Search.Satisfiable (tableau c zs m T)) :
    ∃ w : List Bool, w.length ≤ m ∧
      c.outputsWithin (zs ++ w.map (fun b => cond b 3 2)) T [1] := by
  obtain ⟨σ, hσ⟩ := h
  have hall : ∀ cl ∈ tableau c zs m T, Clause.eval σ cl = true :=
    fun cl hcl => Snd.eval_all hσ hcl
  have hinit : ∀ cl ∈ initClauses c zs m (cellsOf zs.length m T), Clause.eval σ cl = true :=
    fun cl hcl => hall cl (List.mem_append_left _ (List.mem_append_left _ hcl))
  have hstep : ∀ t < T, ∀ cl ∈ stepClauses c.nstk (cellsOf zs.length m T) (bound c) c.prog t,
      Clause.eval σ cl = true :=
    fun t ht cl hcl => hall cl (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.2 ⟨t, List.mem_range.2 ht, hcl⟩)))
  have hfin : ∀ cl ∈ finalClauses c (bound c) T, Clause.eval σ cl = true :=
    fun cl hcl => hall cl (List.mem_append_right _ hcl)
  obtain ⟨w, hw, hwit⟩ := Snd.wit c zs m (cellsOf zs.length m T) hinit
  refine ⟨w, hw, ?_⟩
  have hrun : ∀ t ≤ T, Snd.Inv σ c.nstk (cellsOf zs.length m T) (bound c)
      (zs.length + m + t) t (c.run (zs ++ w.map (fun b => cond b 3 2)) t) := by
    intro t
    induction t with
    | zero =>
      intro _
      exact Snd.init_inv c zs m _ w hz hw hinit hwit
    | succ t ih =>
      intro ht
      have hlt : zs.length + m + t < cellsOf zs.length m T := by
        show zs.length + m + t < zs.length + m + T + 2
        omega
      have := Snd.step_inv (ih (by omega)) hlt (Snd.prog_bd c) (hstep t (by omega))
      rw [Code.run, Function.iterate_succ_apply']
      exact this
  exact Snd.final_out (hrun T (Nat.le_refl _))
    (by show 2 ≤ zs.length + m + T + 2; omega) hfin

end Cook
namespace Cook

open PEqualNP.Outside.L_lib_25639.Micro PEqualNP.Search

namespace Cpl

theorem pow_odd_inj (a : ℕ) :
    ∀ b u v : ℕ, 2 ^ a * (2 * u + 1) = 2 ^ b * (2 * v + 1) → a = b ∧ u = v := by
  induction a with
  | zero =>
    intro b u v h
    cases b with
    | zero =>
      rw [pow_zero, one_mul, one_mul] at h
      exact ⟨rfl, by omega⟩
    | succ b =>
      exfalso
      have e : 2 ^ (b + 1) * (2 * v + 1) = 2 * (2 ^ b * (2 * v + 1)) := by rw [pow_succ',Nat.mul_assoc]
      rw [e, pow_zero, one_mul] at h
      generalize 2 ^ b * (2 * v + 1) = Y at h
      omega
  | succ a ih =>
    intro b u v h
    cases b with
    | zero =>
      exfalso
      have e : 2 ^ (a + 1) * (2 * u + 1) = 2 * (2 ^ a * (2 * u + 1)) := by rw [pow_succ',Nat.mul_assoc]
      rw [e, pow_zero, one_mul] at h
      generalize 2 ^ a * (2 * u + 1) = Y at h
      omega
    | succ b =>
      have e1 : 2 ^ (a + 1) * (2 * u + 1) = 2 * (2 ^ a * (2 * u + 1)) := by rw [pow_succ',Nat.mul_assoc]
      have e2 : 2 ^ (b + 1) * (2 * v + 1) = 2 * (2 ^ b * (2 * v + 1)) := by rw [pow_succ',Nat.mul_assoc]
      rw [e1, e2] at h
      have h' := ih b u v (Nat.eq_of_mul_eq_mul_left (by decide) h)
      exact ⟨by rw [h'.1], h'.2⟩

theorem uvar_inj : ∀ l l' : List ℕ, uvar l = uvar l' → l = l'
  | [], [], _ => rfl
  | [], b :: s, h => by
    exfalso
    have hpos : 0 < 2 ^ b * (2 * uvar s + 1) := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.succ_pos _)
    simp only [uvar] at h
    exact absurd h hpos.ne
  | a :: r, [], h => by
    exfalso
    have hpos : 0 < 2 ^ a * (2 * uvar r + 1) := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.succ_pos _)
    simp only [uvar] at h
    exact absurd h hpos.ne'
  | a :: r, b :: s, h => by
    simp only [uvar] at h
    obtain ⟨h1, h2⟩ := pow_odd_inj a b _ _ h
    rw [h1, uvar_inj r s h2]

noncomputable def cellOf (st : List ℕ) (j : ℕ) : ℕ := ((st[j]?).map (· + 1)).getD 0

theorem cellOf_zero (st : List ℕ) : cellOf st 0 = topIndex st := by
  cases st <;> simp [cellOf, topIndex]

theorem cellOf_cons_zero (a : ℕ) (st : List ℕ) : cellOf (a :: st) 0 = a + 1 := by
  simp [cellOf]

theorem cellOf_cons_succ (a : ℕ) (st : List ℕ) (j : ℕ) :
    cellOf (a :: st) (j + 1) = cellOf st j := by
  simp [cellOf]

theorem cellOf_tail (st : List ℕ) (j : ℕ) : cellOf st.tail j = cellOf st (j + 1) := by
  cases st <;> simp [cellOf]

theorem cellOf_eq_zero_iff (st : List ℕ) (j : ℕ) : cellOf st j = 0 ↔ st.length ≤ j := by
  by_cases hj : j < st.length
  · simp [cellOf, List.getElem?_eq_getElem hj]
    omega
  · have hj' : st.length ≤ j := by omega
    simp [cellOf, hj']

theorem cellOf_append_left (zs ws : List ℕ) (j : ℕ) (hj : j < zs.length) :
    cellOf (zs ++ ws) j = zs.getD j 0 + 1 := by
  simp [cellOf, List.getElem?_append_left hj, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hj]

theorem cellOf_append_right (zs ws : List ℕ) (j : ℕ) :
    cellOf (zs ++ ws) (zs.length + j) = cellOf ws j := by
  simp [cellOf, List.getElem?_append_right]

theorem cellOf_witness (w : List Bool) (j : ℕ) :
    cellOf (w.map fun b => cond b 3 2) j = 0 ∨ cellOf (w.map fun b => cond b 3 2) j = 3 ∨
      cellOf (w.map fun b => cond b 3 2) j = 4 := by
  unfold cellOf
  rw [List.getElem?_map]
  cases w[j]? with
  | none => simp
  | some b => cases b <;> simp

theorem getD_of_le (S : List (List ℕ)) (k : ℕ) (h : S.length ≤ k) : S.getD k [] = [] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem getD_set (S : List (List ℕ)) (k k' : ℕ) (x : List ℕ) :
    (S.set k x).getD k' [] = if k = k' ∧ k < S.length then x else S.getD k' [] := by
  by_cases hk : k = k'
  · subst hk
    by_cases hl : k < S.length
    · simp [List.getD_eq_getElem?_getD, hl]
    · have hl' : S.length ≤ k := by omega
      rw [ite_eq_right (fun e => (hl e.2).elim), List.set_eq_of_length_le hl']
  · rw [ite_eq_right (fun e => (hk e.1).elim)]
    simp [List.getD_eq_getElem?_getD, hk]

theorem getD_replicate (n k : ℕ) : (List.replicate n ([] : List ℕ)).getD k [] = [] := by
  by_cases hk : k < n
  · simp [List.getD_eq_getElem?_getD, hk]
  · exact getD_of_le _ _ (by simp; omega)

theorem step_eq (P : List Instr) (cfg : Cfg) :
    step P cfg = exec (instrAt P (pcCode cfg.pc)) cfg.state cfg.stk := by
  obtain ⟨pc, v, S⟩ := cfg
  cases pc with
  | none => simp [step, pcCode, instrAt, exec]
  | some n =>
    simp only [step, pcCode, instrAt, List.getD_eq_getElem?_getD]
    cases P[n]? with
    | none => simp [exec]
    | some i => simp

theorem run_zero (c : Code) (input : List ℕ) : c.run input 0 = c.init input := rfl

theorem run_succ (c : Code) (input : List ℕ) (t : ℕ) :
    c.run input (t + 1) = exec (instrAt c.prog (pcCode (c.run input t).pc))
      (c.run input t).state (c.run input t).stk := by
  rw [← step_eq]
  exact Function.iterate_succ_apply' _ _ _

theorem pcCode_exec (i : Instr) (v : ℕ) (S : List (List ℕ)) :
    pcCode (exec i v S).pc = nextCode i v := by
  cases i using Instr.elimCases <;> rfl

theorem state_exec (i : Instr) (v : ℕ) (S : List (List ℕ)) (a : ℕ)
    (h : ∀ k, rdStack i = some k → a = topIndex (S.getD k [])) :
    (exec i v S).state = newState i v a := by
  cases i using Instr.elimCases <;> simp_all [exec, newState, rdStack]

theorem exec_len (i : Instr) (v : ℕ) (S : List (List ℕ)) :
    (exec i v S).stk.length = S.length := by
  cases i using Instr.elimCases <;> simp [exec]

theorem stk_exec_keep (i : Instr) (v : ℕ) (S : List (List ℕ)) (k : ℕ)
    (h : stackOp i k = .keep) : (exec i v S).stk.getD k [] = S.getD k [] := by
  cases i using Instr.elimCases with
  | push k' tbl next =>
    have hk : k' ≠ k := by
      intro e
      simp [stackOp, e] at h
    simp [exec, hk]
  | pop k' tbl w next =>
    have hk : k' ≠ k := by
      intro e
      simp [stackOp, e] at h
    simp [exec, hk]
  | _ => rfl

theorem stk_exec_push (i : Instr) (v : ℕ) (S : List (List ℕ)) (k : ℕ) (tbl : List ℕ)
    (hk : k < S.length) (h : stackOp i k = .push tbl) :
    (exec i v S).stk.getD k [] = tbl.getD v 0 :: S.getD k [] := by
  cases i using Instr.elimCases with
  | push k' tbl' next =>
    by_cases e : k' = k
    · subst e
      simp only [stackOp, ite_true, Op.push, Sum.inr.injEq,Sum.inl.injEq] at h
      subst h
      simp [exec, hk]
    · simp [stackOp, e] at h
  | pop k' tbl' w next =>
    by_cases e : k' = k <;> simp [stackOp, e] at h
  | _ => simp [stackOp] at h

theorem stk_exec_pop (i : Instr) (v : ℕ) (S : List (List ℕ)) (k : ℕ)
    (hk : k < S.length) (h : stackOp i k = .pop) :
    (exec i v S).stk.getD k [] = (S.getD k []).tail := by
  cases i using Instr.elimCases with
  | push k' tbl' next =>
    by_cases e : k' = k <;> simp [stackOp, e] at h
  | pop k' tbl' w next =>
    by_cases e : k' = k
    · subst e
      simp [exec, hk]
    · simp [stackOp, e] at h
  | _ => simp [stackOp] at h

theorem exec_height (i : Instr) (v : ℕ) (S : List (List ℕ)) (n : ℕ)
    (h : ∀ k, (S.getD k []).length ≤ n) (k : ℕ) :
    ((exec i v S).stk.getD k []).length ≤ n + 1 := by
  have hk := h k
  cases i using Instr.elimCases with
  | push k' tbl next =>
    have hk' := h k'
    simp only [exec]
    rw [getD_set]
    split_ifs <;> (try simp only [List.length_cons]) <;> omega
  | pop k' tbl w next =>
    have hk' := h k'
    simp only [exec]
    rw [getD_set]
    split_ifs <;> (try simp only [List.length_tail]) <;> omega
  | _ => exact Nat.le_succ_of_le hk

theorem len_run (c : Code) (input : List ℕ) (t : ℕ) : (c.run input t).stk.length = c.nstk := by
  induction t with
  | zero => simp [run_zero, Code.init]
  | succ t ih => rw [run_succ, exec_len, ih]

theorem stk_init (c : Code) (input : List ℕ) (k : ℕ) :
    (c.run input 0).stk.getD k [] = if c.kin = k ∧ c.kin < c.nstk then input else [] := by
  rw [run_zero]
  simp only [Code.init]
  rw [getD_set, getD_replicate, List.length_replicate]

theorem height (c : Code) (input : List ℕ) (t k : ℕ) :
    ((c.run input t).stk.getD k []).length ≤ input.length + t := by
  induction t generalizing k with
  | zero =>
    rw [stk_init]
    split_ifs <;> simp
  | succ t ih =>
    rw [run_succ]
    exact exec_height _ _ _ _ ih k

noncomputable def Holds (c : Code) (input : List ℕ) (x : ℕ) : Prop :=
  ∃ t, x = vP t (pcCode (c.run input t).pc) ∨ x = vQ t (c.run input t).state ∨
    ∃ k j, x = vC t k j (cellOf ((c.run input t).stk.getD k []) j)

noncomputable def asg (c : Code) (input : List ℕ) : Assignment :=
  fun x => @decide (Holds c input x) (Classical.propDecidable _)

theorem asg_iff (c : Code) (input : List ℕ) (x : ℕ) : asg c input x = true ↔ Holds c input x := by
  unfold asg
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

theorem asg_vP (c : Code) (input : List ℕ) (t q : ℕ) :
    asg c input (vP t q) = true ↔ q = pcCode (c.run input t).pc := by
  rw [asg_iff]
  constructor
  · rintro ⟨t', h | h | ⟨k, j, h⟩⟩
    · simp only [vP] at h
      have h' := uvar_inj _ _ h
      simp only [List.cons.injEq, and_true, true_and] at h'
      obtain ⟨h1, rfl⟩ := h'
      exact h1
    · simp only [vP, vQ] at h
      have h' := uvar_inj _ _ h
      simp at h'
    · simp only [vP, vC] at h
      have h' := uvar_inj _ _ h
      simp at h'
  · rintro rfl
    exact ⟨t, Or.inl rfl⟩

theorem asg_vQ (c : Code) (input : List ℕ) (t v : ℕ) :
    asg c input (vQ t v) = true ↔ v = (c.run input t).state := by
  rw [asg_iff]
  constructor
  · rintro ⟨t', h | h | ⟨k, j, h⟩⟩
    · simp only [vP, vQ] at h
      have h' := uvar_inj _ _ h
      simp at h'
    · simp only [vQ] at h
      have h' := uvar_inj _ _ h
      simp only [List.cons.injEq, and_true, true_and] at h'
      obtain ⟨h1, rfl⟩ := h'
      exact h1
    · simp only [vQ, vC] at h
      have h' := uvar_inj _ _ h
      simp at h'
  · rintro rfl
    exact ⟨t, Or.inr (Or.inl rfl)⟩

theorem asg_vC (c : Code) (input : List ℕ) (t k j x : ℕ) :
    asg c input (vC t k j x) = true ↔ x = cellOf ((c.run input t).stk.getD k []) j := by
  rw [asg_iff]
  constructor
  · rintro ⟨t', h | h | ⟨k', j', h⟩⟩
    · simp only [vP, vC] at h
      have h' := uvar_inj _ _ h
      simp at h'
    · simp only [vQ, vC] at h
      have h' := uvar_inj _ _ h
      simp at h'
    · simp only [vC] at h
      have h' := uvar_inj _ _ h
      simp only [List.cons.injEq, and_true, true_and] at h'
      obtain ⟨rfl, h1, rfl, rfl⟩ := h'
      exact h1
  · rintro rfl
    exact ⟨t, Or.inr (Or.inr ⟨k, j, rfl⟩)⟩

theorem eval_imp (σ : Assignment) (prem : List ℕ) (concl : ℕ)
    (h : (∀ x ∈ prem, σ x = true) → σ concl = true) : Clause.eval σ (imp prem concl) = true := by
  unfold Clause.eval imp
  rw [List.any_append, Bool.or_eq_true]
  by_cases hp : ∀ x ∈ prem, σ x = true
  · right
    simp [Literal.eval, h hp]
  · left
    push Not at hp
    obtain ⟨x, hx, hx'⟩ := hp
    rw [List.any_eq_true]
    refine ⟨(x, false), List.mem_map.2 ⟨x, hx, rfl⟩, ?_⟩
    simpa [Literal.eval] using hx'

theorem eval_neg (σ : Assignment) (x : ℕ) (h : ¬ σ x = true) :
    Clause.eval σ [(x, false)] = true := by
  simpa [Clause.eval, Literal.eval] using h

theorem eval_pos (σ : Assignment) (cl : Clause) (x : ℕ) (hx : (x, true) ∈ cl)
    (h : σ x = true) : Clause.eval σ cl = true := by
  unfold Clause.eval
  rw [List.any_eq_true]
  exact ⟨(x, true), hx, by simp [Literal.eval, h]⟩

theorem reads_ok (c : Code) (input : List ℕ) (t B : ℕ) (o : Option ℕ) (r : List ℕ × ℕ)
    (hr : r ∈ reads c.nstk B t o) (h3 : ∀ x ∈ r.1, asg c input x = true) (k : ℕ)
    (hk : o = some k) : r.2 = topIndex ((c.run input t).stk.getD k []) := by
  subst hk
  simp only [reads] at hr
  split_ifs at hr with hlt
  · simp only [List.mem_map, List.mem_range] at hr
    obtain ⟨x, -, rfl⟩ := hr
    have h := (asg_vC c input t k 0 x).1 (h3 _ (by simp))
    rw [cellOf_zero] at h
    exact h
  · rw [List.mem_singleton] at hr
    subst hr
    rw [getD_of_le _ _ (by rw [len_run]; omega)]
    rfl

theorem step_ok (c : Code) (input : List ℕ) (t H B : ℕ) (hH : input.length + t ≤ H) :
    ∀ cl ∈ stepClauses c.nstk H B c.prog t, Clause.eval (asg c input) cl = true := by
  intro cl hcl
  simp only [stepClauses, List.mem_flatMap, List.mem_append, List.mem_range] at hcl
  obtain ⟨q, -, (hcl | hcl) | ⟨k, hk, hcl⟩⟩ := hcl
  · simp only [pcClauses, List.mem_map, List.mem_range] at hcl
    obtain ⟨v, -, rfl⟩ := hcl
    apply eval_imp
    intro hp
    have h1 := (asg_vP c input t q).1 (hp _ (by simp))
    have h2 := (asg_vQ c input t v).1 (hp _ (by simp))
    rw [asg_vP, run_succ, pcCode_exec, ← h1, ← h2]
  · simp only [stateClauses, List.mem_flatMap, List.mem_map, List.mem_range] at hcl
    obtain ⟨v, -, r, hr, rfl⟩ := hcl
    apply eval_imp
    intro hp
    have h1 := (asg_vP c input t q).1 (hp _ (by simp))
    have h2 := (asg_vQ c input t v).1 (hp _ (by simp))
    have h3 : ∀ x ∈ r.1, asg c input x = true := fun x hx => hp x (by simp [hx])
    rw [asg_vQ, run_succ, ← h1, ← h2]
    symm
    apply state_exec
    intro k hk
    exact reads_ok c input t B _ r hr h3 k hk
  · have hkS : k < (c.run input t).stk.length := by rw [len_run]; exact hk
    cases hop : stackOp (instrAt c.prog q) k using Op.elimCases with
    | keep =>
      rw [hop] at hcl
      simp only [cellClauses, List.mem_flatMap, List.mem_map, List.mem_range] at hcl
      obtain ⟨j, -, x, -, rfl⟩ := hcl
      apply eval_imp
      intro hp
      have h1 := (asg_vP c input t q).1 (hp _ (by simp))
      have h2 := (asg_vC c input t k j x).1 (hp _ (by simp))
      rw [asg_vC, run_succ, ← h1, stk_exec_keep _ _ _ _ hop]
      exact h2
    | push tbl =>
      rw [hop] at hcl
      simp only [cellClauses, List.mem_append, List.mem_flatMap, List.mem_map,
        List.mem_range] at hcl
      rcases hcl with ⟨v, -, rfl⟩ | ⟨j, -, x, -, rfl⟩
      · apply eval_imp
        intro hp
        have h1 := (asg_vP c input t q).1 (hp _ (by simp))
        have h2 := (asg_vQ c input t v).1 (hp _ (by simp))
        rw [asg_vC, run_succ, ← h1, ← h2, stk_exec_push _ _ _ _ _ hkS hop, cellOf_cons_zero]
      · apply eval_imp
        intro hp
        have h1 := (asg_vP c input t q).1 (hp _ (by simp))
        have h2 := (asg_vC c input t k j x).1 (hp _ (by simp))
        rw [asg_vC, run_succ, ← h1, stk_exec_push _ _ _ _ _ hkS hop, cellOf_cons_succ]
        exact h2
    | pop =>
      rw [hop] at hcl
      simp only [cellClauses, List.mem_append, List.mem_flatMap, List.mem_map,
        List.mem_range, List.mem_singleton] at hcl
      rcases hcl with ⟨j, -, x, -, rfl⟩ | rfl
      · apply eval_imp
        intro hp
        have h1 := (asg_vP c input t q).1 (hp _ (by simp))
        have h2 := (asg_vC c input t k (j + 1) x).1 (hp _ (by simp))
        rw [asg_vC, run_succ, ← h1, stk_exec_pop _ _ _ _ hkS hop, cellOf_tail]
        exact h2
      · apply eval_imp
        intro hp
        have h1 := (asg_vP c input t q).1 (hp _ (by simp))
        rw [asg_vC, run_succ, ← h1, stk_exec_pop _ _ _ _ hkS hop, eq_comm, cellOf_eq_zero_iff,
          List.length_tail]
        have hh := height c input t k
        omega

theorem init_ok (c : Code) (zs : List ℕ) (w : List Bool) (m H : ℕ) (hw : w.length ≤ m) :
    ∀ cl ∈ initClauses c zs m H,
      Clause.eval (asg c (zs ++ w.map fun b => cond b 3 2)) cl = true := by
  intro cl hcl
  simp only [initClauses, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range,
    List.not_mem_nil, or_false] at hcl
  rcases hcl with ((rfl | rfl) | ⟨k, hk, hcl⟩) | hcl
  · apply eval_imp
    intro _
    rw [asg_vP]
    rfl
  · apply eval_imp
    intro _
    rw [asg_vQ]
    rfl
  · split_ifs at hcl with hkin
    · simp at hcl
    · simp only [List.mem_map, List.mem_range] at hcl
      obtain ⟨j, -, rfl⟩ := hcl
      apply eval_imp
      intro _
      rw [asg_vC, stk_init, ite_eq_right (fun e => hkin e.1.symm)]
      simp [cellOf]
  · split_ifs at hcl with hkin
    · have hin : (c.run (zs ++ w.map fun b => cond b 3 2) 0).stk.getD c.kin [] =
          zs ++ w.map fun b => cond b 3 2 := by
        rw [stk_init, ite_eq_left ⟨rfl, hkin⟩]
      simp only [List.mem_append, List.mem_map, List.mem_range] at hcl
      rcases hcl with ((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
      · apply eval_imp
        intro _
        rw [asg_vC, hin, cellOf_append_left _ _ _ hj]
      · have hcell := cellOf_append_right zs (w.map fun b => cond b 3 2) j
        rcases cellOf_witness w j with h0 | h0 | h0
        · refine eval_pos _ _ (vC 0 c.kin (zs.length + j) 0) (by simp) ?_
          rw [asg_vC, hin, hcell, h0]
        · refine eval_pos _ _ (vC 0 c.kin (zs.length + j) 3) (by simp) ?_
          rw [asg_vC, hin, hcell, h0]
        · refine eval_pos _ _ (vC 0 c.kin (zs.length + j) 4) (by simp) ?_
          rw [asg_vC, hin, hcell, h0]
      · apply eval_imp
        intro hp
        have h1 := (asg_vC c _ 0 c.kin (zs.length + j) 0).1 (hp _ (by simp))
        rw [hin, eq_comm, cellOf_eq_zero_iff] at h1
        rw [asg_vC, hin, eq_comm, cellOf_eq_zero_iff]
        omega
      · apply eval_imp
        intro _
        rw [asg_vC, hin, eq_comm, cellOf_eq_zero_iff]
        simp only [List.length_append, List.length_map]
        omega
    · simp at hcl

theorem final_ok (c : Code) (input : List ℕ) (B T : ℕ) (h : c.outputsWithin input T [1]) :
    ∀ cl ∈ finalClauses c B T, Clause.eval (asg c input) cl = true := by
  obtain ⟨hpc, hout⟩ := h
  intro cl hcl
  simp only [finalClauses, List.mem_append, List.mem_map, List.mem_range] at hcl
  rcases hcl with ⟨p, -, rfl⟩ | hcl
  · apply eval_neg
    rw [asg_vP, hpc]
    simp [pcCode]
  · split_ifs at hcl with hk
    · simp only [List.mem_append, List.mem_singleton, List.mem_flatMap, List.mem_map,
        List.mem_range] at hcl
      rcases hcl with (rfl | ⟨x, -, hx⟩) | ⟨x, -, rfl⟩
      · apply eval_neg
        rw [asg_vC, hout]
        simp [cellOf]
      · split_ifs at hx with hx1
        · simp at hx
        · rw [List.mem_singleton] at hx
          subst hx
          apply eval_neg
          rw [asg_vC, hout]
          simp [cellOf, hx1]
      · apply eval_neg
        rw [asg_vC, hout]
        simp [cellOf]
    · exfalso
      rw [getD_of_le _ _ (by rw [len_run]; omega)] at hout
      simp at hout

end Cpl

theorem sat_of_accepts (c : Code) (zs : List ℕ) (m T : ℕ) (hz : ∀ z ∈ zs, z < 4)
    (w : List Bool) (hw : w.length ≤ m)
    (h : c.outputsWithin (zs ++ w.map (fun b => cond b 3 2)) T [1]) :
    PEqualNP.Search.Satisfiable (tableau c zs m T) := by
  refine ⟨Cpl.asg c (zs ++ w.map (fun b => cond b 3 2)), ?_⟩
  unfold CNF.eval tableau
  rw [List.all_eq_true]
  intro cl hcl
  simp only [List.mem_append, List.mem_flatMap, List.mem_range] at hcl
  rcases hcl with (hcl | ⟨t, ht, hcl⟩) | hcl
  · exact Cpl.init_ok c zs w m _ hw cl hcl
  · refine Cpl.step_ok c _ t _ _ ?_ cl hcl
    have _ := hz
    have hl : (zs ++ w.map (fun b => cond b 3 2)).length = zs.length + w.length := by simp
    rw [hl]
    unfold cellsOf
    omega
  · exact Cpl.final_ok c _ _ T h cl hcl

end Cook

namespace Cook

open Micro Search Library

theorem map_symIn_encodePair (x w : List Bool) :
    (encodePair (x, w)).map symIn =
      x.map (fun b => cond b 1 0) ++ w.map (fun b => cond b 3 2) := by
  simp only [encodePair, List.map_append, List.map_map]
  congr 1 <;> (apply List.map_congr_left; intro b _; cases b <;> rfl)

theorem eval_mono (p : Polynomial ℕ) {x y : ℕ} (h : x ≤ y) : p.eval x ≤ p.eval y := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval_add, Polynomial.eval_add]; exact add_le_add hp hq
  | monomial d c =>
    rw [Polynomial.eval_monomial, Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

noncomputable def formula (c : Code) (p q : Polynomial ℕ) (x : List Bool) :=
  tableau c (x.map (fun b => cond b 1 0)) (p.eval x.length) (q.eval x.length)

theorem np_formula {L : Language Bool} (hL : L ∈ NP) :
    ∃ (c : Code) (p q : Polynomial ℕ), ∀ x, x ∈ L ↔ Satisfiable (formula c p q x) := by
  obtain ⟨R, p, ⟨fR, hfR, ⟨cR⟩⟩, hL⟩ := hL
  obtain ⟨c, d, hc⟩ := compile cR.tm cR.inputAlphabet cR.outputAlphabet
  have hrun : ∀ x w : List Bool, ∃ n, n ≤ cR.time.eval (x.length + w.length) ∧
      c.outputsWithin (x.map (fun b => cond b 1 0) ++ w.map (fun b => cond b 3 2))
        (d * n + d) [bitCode (fR (x, w))] := by
    intro x w
    obtain ⟨n, hn, hev⟩ : ∃ n, n ≤ cR.time.eval (encodePair (x, w)).length ∧
        (flip bind (Turing.TM2.step cR.tm.m))^[n]
          (some (Turing.initList cR.tm ((encodePair (x, w)).map cR.inputAlphabet.invFun))) =
        some (Turing.haltList cR.tm [cR.outputAlphabet.invFun (fR (x, w))]) :=
      ⟨(cR.outputsFun (x, w)).steps, (cR.outputsFun (x, w)).steps_le_m,
        (cR.outputsFun (x, w)).evals_in_steps⟩
    have h := hc (encodePair (x, w)) (fR (x, w)) n hev
    rw [map_symIn_encodePair] at h
    refine ⟨n, ?_, h⟩
    simpa [encodePair] using hn
  let q : Polynomial ℕ :=
    p + Polynomial.C d * cR.time.comp (Polynomial.X + p) + Polynomial.C d
  have hq : ∀ n : ℕ, q.eval n = p.eval n + d * cR.time.eval (n + p.eval n) + d := by
    intro n
    simp [q, Polynomial.eval_comp]
  have hzs : ∀ x : List Bool, ∀ z ∈ x.map (fun b => cond b 1 0), z < 4 := by
    intro x z hz
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hz
    cases b <;> simp
  refine ⟨c,p,q,fun x => ?_⟩
  constructor
  · intro hx
    obtain ⟨w,hwl,hw⟩ := (hL x).1 hx
    apply sat_of_accepts c _ _ _ (hzs x) w hwl
    obtain ⟨n, hn, ho⟩ := hrun x w
    have hfw : fR (x, w) = true := (hfR (x, w)).1 hw
    rw [hfw] at ho
    have hle : d * n + d ≤ q.eval x.length := by
      rw [hq]
      have h1 : n ≤ cR.time.eval (x.length + p.eval x.length) :=
        hn.trans (eval_mono _ (by omega))
      have h2 : d * n ≤ d * cR.time.eval (x.length + p.eval x.length) :=
        Nat.mul_le_mul_left d h1
      omega
    exact Code.outputsWithin_mono c _ hle _ ho
  · intro hsat
    obtain ⟨w, hw, ho⟩ := accepts_of_sat c _ _ _ (hzs x) hsat
    obtain ⟨n, -, ho'⟩ := hrun x w
    have h1 := Code.outputsWithin_mono c _ (le_max_left (q.eval x.length) (d * n + d)) _ ho
    have h2 := Code.outputsWithin_mono c _ (le_max_right (q.eval x.length) (d * n + d)) _ ho'
    have heq : [1] = [bitCode (fR (x, w))] := h1.2.symm.trans h2.2
    have hfw : fR (x, w) = true := by
      cases hb : fR (x, w) with
      | true => rfl
      | false => rw [hb] at heq; simp [bitCode] at heq
    exact (hL x).2 ⟨w, hw, (hfR (x, w)).2 hfw⟩

end Cook

namespace ClauseGrid

open PEqualNP.Search
open PEqualNP.UniformTemplate

noncomputable def tile (nv nc : ℕ) (var : ℕ → ℕ → ℕ) (neg : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ := fun a b =>
    if b < nv then
      (if a = b then 6
       else if a + b = 2 * nv + 2 then 5
       else if b < a ∧ a + b < 2 * nv + 2 then 2
       else if b + 1 = (nv + 4 * nc) then 10 else 1)
    else if a < nv then
      (if (b - nv) % 4 = 1 ∨ (b - nv) % 4 = 3 then
         (if var ((b - nv) / 4) ((b - nv) % 4 / 2) = a then (if b + 1 = (nv + 4 * nc) then 4 else 8)
          else if var ((b - nv) / 4) ((b - nv) % 4 / 2) < a then 11
          else if b + 1 = (nv + 4 * nc) then 10 else 1)
       else 1)
    else if a = nv then
      (if (b - nv) % 4 = 0 ∨ (b - nv) % 4 = 2 then 6
       else if (b - nv) % 4 = 1 then (if neg ((b - nv) / 4) 0 = true then 7 else 3)
       else (if neg ((b - nv) / 4) 1 = true then 3 else 7))
    else if a = nv + 1 then
      (if (b - nv) % 4 = 0 then 5 else if (b - nv) % 4 = 1 then 1 else if (b - nv) % 4 = 2 then 12 else 10)
    else if a = nv + 2 then
      (if (b - nv) % 4 = 1 then 6
       else if (b - nv) % 4 = 2 then (if neg ((b - nv) / 4) 2 = true then 7 else 3)
       else 0)
    else
      (if (b - nv) % 4 = 1 then
         (if var ((b - nv) / 4) 2 + a = 2 * nv + 2 then 9
          else if var ((b - nv) / 4) 2 + a < 2 * nv + 2 then 11
          else 1)
       else if b + 1 = (nv + 4 * nc) then 10 else 1)

noncomputable def X  : List (List ℕ) := [[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 2, 1, 1, 2, 0, 0, 0, 0], [1, 2, 1, 2, 0, 0, 0, 0, 1, 2, 1, 2], [0, 0, 2, 0, 2, 1, 1, 2, 0, 1, 0, 0], [0, 0, 1, 0, 1, 2, 2, 1, 0, 2, 0, 0], [0, 0, 2, 1, 0, 0, 0, 0, 2, 1, 0, 0], [0, 0, 0, 0, 1, 2, 2, 1, 0, 0, 0, 0], [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0]]

noncomputable def Y  : List (List ℕ) := [[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0], [1, 2, 1, 2, 0, 0, 1, 2, 1, 2, 1, 2], [0, 0, 2, 0, 2, 1, 0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 1, 0, 0, 0, 0, 2, 0, 0], [0, 0, 2, 0, 2, 0, 0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 1, 2, 2, 1, 0, 2, 0, 0], [0, 0, 2, 1, 0, 0, 0, 0, 2, 1, 0, 0], [0, 0, 0, 0, 1, 2, 2, 1, 0, 0, 0, 0], [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0]]

noncomputable def pattern  : ℕ → ℕ → ℕ → ℕ := fun t i j =>
    if t = 11 then (X.getD i []).getD j 0
    else if t = 12 then (Y.getD i []).getD j 0
    else if t = 0 then 0
    else if i = 4 ∧ j = 4 then (if t = 7 then 2 else 1)
    else if (i = 4 ∧ j < 4 ∧ (t = 1 ∨ t = 3 ∨ t = 4 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10)) ∨ (i = 4 ∧ 4 < j ∧ (t = 1 ∨ t = 5 ∨ t = 6 ∨ t = 8 ∨ t = 9)) ∨
            (j = 4 ∧ i < 4 ∧ (t = 2 ∨ t = 3 ∨ t = 5 ∨ t = 7 ∨ t = 9)) ∨ (j = 4 ∧ 4 < i ∧ (t = 2 ∨ t = 4 ∨ t = 6 ∨ t = 8))
      then (if (i + j) % 2 = 0 then 1 else 2)
    else 0

noncomputable def Good (n m : ℕ) (f : ℕ → Fin 3) : Prop :=
  ∀ u v, u < n → v < n → adj m u v = true → f u ≠ f v

private noncomputable def pack (f : ℕ → Fin 3) : ℕ → ℕ
  | 0 => 0
  | n + 1 => (f 0).val + 3 * pack (fun i => f (i + 1)) n

private theorem pack_lt (f : ℕ → Fin 3) (n : ℕ) : pack f n < 3 ^ n := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    have := ih (fun i => f (i + 1))
    have := (f 0).isLt
    rw [pack, pow_succ]
    omega

private theorem pack_dig (f : ℕ → Fin 3) (n u : ℕ) (hu : u < n) :
    dig 3 (pack f n) (u + 1) = (f u).val := by
  simp only [dig, Nat.add_sub_cancel]
  induction n generalizing u f with
  | zero => omega
  | succ n ih =>
    rw [pack]
    cases u with
    | zero => simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (f 0).isLt]
    | succ u =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt (f 0).isLt, Nat.zero_add]
      exact ih _ _ (by omega)

theorem color_iff (n m : ℕ) : threeCol n m = true ↔ ∃ f, Good n m f := by
  simp only [threeCol, List.any_eq_true, List.mem_range, List.all_eq_true,
    Bool.not_eq_true', Bool.and_eq_false_imp, beq_eq_false_iff_ne]
  constructor
  · rintro ⟨c, _, hc⟩
    refine ⟨fun i => ⟨dig 3 c (i + 1), Nat.mod_lt _ (by decide)⟩, ?_⟩
    intro u v hu hv h e
    exact hc u hu v hv h (congrArg Fin.val e)
  · rintro ⟨f, hf⟩
    refine ⟨pack f n, pack_lt f n, ?_⟩
    intro u hu v hv h e
    exact hf u v hu hv h (Fin.ext ((pack_dig f n u hu).symm.trans (e.trans (pack_dig f n v hv))))

noncomputable abbrev nae (a b c : Bool) : Prop := a ≠ b ∨ b ≠ c

noncomputable def sat (nc : ℕ) (var : ℕ → ℕ → ℕ) (neg : ℕ → ℕ → Bool) (x : ℕ → Bool) : Prop :=
  ∀ q, q < nc → nae (xor (x (var q 0)) (neg q 0)) (xor (x (var q 1)) (neg q 1))
    (xor (x (var q 2)) (neg q 2))

private theorem splitAux (a b c z : Bool) :
    (∃ t, nae a b t ∧ nae (!t) c z) ↔ a ≠ z ∨ b ≠ z ∨ c ≠ z := by
  cases a <;> cases b <;> cases c <;> cases z <;> decide

noncomputable abbrev flags (t : ℕ) (w n e s : Bool) : Prop :=
  match t with
  | 0 => True
  | 1 => w = e
  | 2 => n = s
  | 3 => w = n
  | 4 => w = s
  | 5 => e = n
  | 6 => e = s
  | 7 => w = !n
  | 8 => w = e ∧ w = s
  | 9 => w = e ∧ w = n
  | 10 => True
  | 11 => w = e ∧ n = s
  | _ => w = e ∧ nae w (!n) s

noncomputable def Wired (r c : ℕ) (t : ℕ → ℕ → ℕ) (h v : ℕ → ℕ → Bool) : Prop :=
  ∀ a b, a < r → b < c → flags (t a b) (h a b) (v a b) (h a (b+1)) (v (a+1) b)

set_option maxHeartbeats 650000 in
private theorem wire_of_sat (nv nc : ℕ) (var : ℕ → ℕ → ℕ) (neg : ℕ → ℕ → Bool)
    (x : ℕ → Bool) (hs : sat nc var neg x) :
    ∃ h v, Wired (2*nv+3) (nv+4*nc) (tile nv nc var neg) h v := by
  let lit q k := xor (x (var q k)) (neg q k)
  let h a b := if a < nv then x a else if nv+2 < a then x (2*nv+2-a)
    else if a = nv+2 then x (var ((b-nv)/4) 2)
    else if a = nv ∧ (b-nv) % 4 = 3 then !lit ((b-nv)/4) 1 else lit ((b-nv)/4) 0
  let v a b := if b < nv then x b else if a ≤ nv then x (var ((b-nv)/4) ((b-nv) % 4 / 2))
    else if a = nv+1 then (if (b-nv) % 4 = 2 then !lit ((b-nv)/4) 1 else lit ((b-nv)/4) 0)
    else if a = nv+2 then lit ((b-nv)/4) 2 else x (var ((b-nv)/4) 2)
  refine ⟨h,v,?_⟩
  intro a b _ hb
  by_cases hleft : b < nv
  · simp only [tile, hleft, ↓reduceIte]
    split_ifs with h₁ h₂ h₃ h₄
    · subst a
      simp [flags, h, v, hleft]
    · have ha : nv+2 < a := by omega
      have hv : 2*nv+2-a = b := by omega
      simp [flags, h, v, hleft, ha, hv, show ¬a < nv by omega]
    · simp [flags, v, hleft]
    · trivial
    · by_cases ha : a < nv
      · simp [flags, h, ha]
      · have hh : nv+2 < a := by omega
        simp [flags, h, ha, hh]
  · let q := (b-nv)/4
    let r := (b-nv) % 4
    have he : b = nv+4*q+r := by dsimp [q,r]; omega
    have hq : q < nc := by dsimp [q]; omega
    have hr : r < 4 := Nat.mod_lt _ (by decide)
    have hvals : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rw [he]
    have A (z : ℕ) : nv+4*q+z-nv = 4*q+z := by omega
    have B (z : ℕ) : ¬nv+4*q+z < nv := by omega
    have D (z : ℕ) : nv+4*q+z+1-nv = 4*q+(z+1) := by omega
    by_cases ht : a < nv
    · have hts : a+1 ≤ nv := by omega
      simp only [tile, B, ht, ↓reduceIte, A, Nat.mul_add_div (by decide : 0 < 4),
        Nat.mul_add_mod, Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hr, Nat.add_zero]
      split_ifs <;> simp [flags, h, v, Nat.mul_add_div, Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hr, Nat.le_of_lt ht, *]
    · by_cases ha₀ : a = nv
      · subst a
        rcases hvals with hval | hval | hval | hval <;> rw [hval] <;> cases h₀ : neg q 0 <;> cases h₁ : neg q 1 <;>
          simp [tile, flags, h, v, lit, A, B, D, Nat.mul_add_div, h₀, h₁]
      · by_cases ha₁ : a = nv+1
        · subst a
          have hh := hs q hq
          rcases hvals with hval | hval | hval | hval <;> rw [hval] <;> simp [tile, flags, h, v, lit, A, B, D, Nat.mul_add_div, hh]
        · by_cases ha₂ : a = nv+2
          · subst a
            rcases hvals with hval | hval | hval | hval <;> rw [hval] <;> cases he₂ : neg q 2 <;>
              simp [tile, flags, h, v, lit, A, B, D, Nat.mul_add_div, he₂]
          · have hbot : nv+2 < a := by omega
            have hv (z : ℕ) (hz : z+a = 2*nv+2) : 2*nv+2-a = z := by omega
            simp only [tile, B, ht, ha₀, ha₁, ha₂, ↓reduceIte, A, Nat.mul_add_mod,
              Nat.mod_eq_of_lt hr, Nat.mul_add_div (by decide : 0 < 4), Nat.div_eq_of_lt hr,
              Nat.add_zero]
            have h₀ : ¬a ≤ nv := by omega
            have h₁ : ¬a+1 ≤ nv := by omega
            have h₂ : a+1 ≠ nv+1 := by omega
            have h₃ : a+1 ≠ nv+2 := by omega
            split_ifs <;> simp [flags, h, v, Nat.mul_add_div, *]
            exact congrArg x (hv _ (by assumption))

private theorem along (f : ℕ → Bool) {l r : ℕ} (hl : l ≤ r)
    (step : ∀ i, l ≤ i → i < r → f i = f (i+1)) : f l = f r := by
  induction r with
  | zero => simp [show l = 0 by omega]
  | succ r ih =>
    by_cases he : l = r+1
    · rw [he]
    · exact (ih (by omega) (fun i h₁ h₂ => step i h₁ (by omega))).trans (step r (by omega) (by omega))

set_option maxHeartbeats 600000 in
private theorem sat_of_wire (nv nc : ℕ) (var : ℕ → ℕ → ℕ) (neg : ℕ → ℕ → Bool)
    (hvar : ∀ q k, q < nc → k < 3 → var q k < nv)
    (h v : ℕ → ℕ → Bool) (hw : Wired (2*nv+3) (nv+4*nc) (tile nv nc var neg) h v) :
    ∃ x, sat nc var neg x := by
  let x (k : ℕ) := h k (k+1)
  have join (k : ℕ) (hk : k < nv) : x k = h (2*nv+2-k) (k+1) := by
    let z := 2*nv+2-k
    have hz : z+k = 2*nv+2 := by dsimp [z]; omega
    have hne : z ≠ k := by omega
    have hfrom := hw k k (by omega) (by omega)
    have toB := hw z k (by omega) (by omega)
    simp [tile, hk, flags] at hfrom
    simp [tile, hk, flags, hne, hz] at toB
    have across := along (fun a => v a k) (show k+1 ≤ z by omega) (by
      intro a hl hr
      have hh := hw a k (by omega) (by omega)
      simpa [tile, hk, show a ≠ k by omega, show a+k ≠ 2*nv+2 by omega,
        show k<a by omega, show a+k<2*nv+2 by omega, flags] using hh)
    exact hfrom.trans (across.trans toB.symm)
  have row (k a b : ℕ) (hk : k < nv) (ha : a = k ∨ a = 2*nv+2-k)
      (hl : k+1 ≤ b) (hr : b < nv+4*nc) : x k = h a b := by
    have start : x k = h a (k+1) := by rcases ha with rfl | rfl; rfl; exact join k hk
    refine start.trans (along (h a) hl ?_)
    intro j hj hj'
    have haa : a < 2*nv+3 := by rcases ha with ha | ha <;> omega
    have hh := hw a j haa (by omega)
    have hlast : j+1 ≠ nv+4*nc := by omega
    by_cases hleft : j < nv
    · have h₁ : a ≠ j := by rcases ha with ha | ha <;> omega
      have h₂ : a+j ≠ 2*nv+2 := by rcases ha with ha | ha <;> omega
      have h₃ : ¬(j<a ∧ a+j<2*nv+2) := by rcases ha with ha | ha <;> omega
      simpa [tile,hleft,h₁,h₂,h₃,hlast,flags] using hh
    · rcases ha with rfl | rfl
      · simp only [tile,hleft,hk,hlast,↓reduceIte] at hh
        split_ifs at hh <;> first | exact hh | exact hh.1
      · have hb : nv+2 < 2*nv+2-k := by omega
        simp only [tile,hleft,show ¬2*nv+2-k < nv by omega,show 2*nv+2-k ≠ nv by omega,
          show 2*nv+2-k ≠ nv+1 by omega,show 2*nv+2-k ≠ nv+2 by omega,hlast,↓reduceIte] at hh
        split_ifs at hh <;> first | exact hh | exact hh.1
  refine ⟨x,?_⟩
  intro q hq
  let b := nv+4*q
  have hb (r : ℕ) (hr : r < 4) : b+r < nv+4*nc := by dsimp [b]; omega
  have hb' (r : ℕ) : ¬ b+r < nv := by dsimp [b]; omega
  have D (r : ℕ) (hr : r<4) : (b+r-nv)/4 = q := by dsimp [b]; omega
  have M (r : ℕ) (hr : r<4) : (b+r-nv) % 4 = r := by dsimp [b]; omega
  have tap (r k : ℕ) (hr : r < 4) (hr' : r = 1 ∨ r = 3) (hk : r/2 = k) :
      x (var q k) = v nv (b+r) := by
    let a := var q k
    have ha : a < nv := hvar q k hq (by omega)
    have hh := hw a (b+r) (by omega) (hb _ hr)
    simp only [tile,hb',ha,D r hr,M r hr,hk,hr',↓reduceIte,show var q k = a from rfl] at hh
    have init : h a (b+r) = v (a+1) (b+r) := by
      split_ifs at hh <;> first | exact hh | exact hh.2
    refine (row a a (b+r) ha (Or.inl rfl) (by dsimp [b]; omega) (hb _ hr)).trans
      (init.trans (along (fun i => v i (b+r)) (show a+1 ≤ nv by omega) ?_))
    intro i hlo hhi
    have hh := hw i (b+r) (by omega) (hb _ hr)
    simp [tile,hb',hhi,D r hr,M r hr,hk,hr',show var q k ≠ i by change a ≠ i; omega,
      show var q k < i by change a < i; omega,flags] at hh
    exact hh.2
  have t₀ := tap 1 0 (by decide) (Or.inl rfl) rfl
  have t₁ := tap 3 1 (by decide) (Or.inr rfl) rfl
  let a := 2*nv+2-var q 2
  have ha := hvar q 2 hq (by decide)
  have ha' : var q 2 + a = 2*nv+2 := by dsimp [a]; omega
  have bot (i : ℕ) (hi : nv+2 < i) (hi' : i < 2*nv+3) :
      flags (if var q 2+i = 2*nv+2 then 9 else if var q 2+i < 2*nv+2 then 11 else 1)
      (h i (b+1)) (v i (b+1)) (h i (b+1+1)) (v (i+1) (b+1)) := by
    simpa [tile,hb',show ¬i < nv by omega,show i ≠ nv by omega,show i ≠ nv+1 by omega,
      show i ≠ nv+2 by omega,M 1 (by decide),D 1 (by decide)] using hw i (b+1) hi' (hb 1 (by decide))
  have atBot := bot a (by omega) (by omega)
  simp only [ha',↓reduceIte] at atBot
  have u₂ := row (var q 2) a (b+1) ha (Or.inr rfl) (by dsimp [b]; omega) (hb 1 (by decide))
  have t₂ : x (var q 2) = v (nv+3) (b+1) := by
    refine (u₂.trans atBot.2).trans (along (fun i => v i (b+1)) (show nv+3 ≤ a by omega) ?_).symm
    intro i hl hr
    have hh := bot i (by omega) (by omega)
    simp only [show var q 2+i ≠ 2*nv+2 by omega,show var q 2+i < 2*nv+2 by omega,↓reduceIte] at hh
    exact hh.2
  have mid (a r : ℕ) (ha : a < 2*nv+3) (hr : r < 4) := hw a (b+r) ha (hb r hr)
  have z₀ := mid nv 0 (by omega) (by decide)
  have z₁ := mid nv 1 (by omega) (by decide)
  have z₂ := mid nv 2 (by omega) (by decide)
  have z₃ := mid nv 3 (by omega) (by decide)
  have y₀ := mid (nv+1) 0 (by omega) (by decide)
  have y₁ := mid (nv+1) 1 (by omega) (by decide)
  have y₂ := mid (nv+1) 2 (by omega) (by decide)
  have j₁ := mid (nv+2) 1 (by omega) (by decide)
  have j₂ := mid (nv+2) 2 (by omega) (by decide)
  rw [t₀,t₁,t₂]
  simp [tile, hb', show ¬b < nv from hb' 0, show (b-nv) % 4 = 0 from M 0 (by decide),
    M 1 (by decide), M 2 (by decide), flags] at z₀ z₂ y₀ y₁ y₂ j₁
  have w : h (nv+1) (b+2) = xor (v nv (b+1)) (neg q 0) := by
    calc
      _ = h (nv+1) (b+1) := y₁.symm
      _ = v (nv+1) b := y₀
      _ = h nv (b+1) := z₀.symm
      _ = _ := by
        cases he : neg q 0 <;>
          simpa [tile,hb',D 1 (by decide),M 1 (by decide),he,flags] using z₁
  have n : (!v (nv+1) (b+2)) = xor (v nv (b+3)) (neg q 1) := by
    rw [←z₂]
    cases he : neg q 1 <;>
      simp [tile,hb',D 3 (by decide),M 3 (by decide),he,flags] at z₃ <;>
      simp [show h nv (b+2+1) = h nv (b+3) from rfl,z₃]
  have s : v (nv+2) (b+2) = xor (v (nv+3) (b+1)) (neg q 2) := by
    rw [←j₁]
    cases he : neg q 2 <;>
      simp [tile,hb',D 2 (by decide),M 2 (by decide),he,flags] at j₂ <;>
      simp [show h (nv+2) (b+1+1) = h (nv+2) (b+2) from rfl,j₂]
  rw [←w,←n,←s]
  exact y₂.2

noncomputable abbrev Cell (p : ℕ) (a b c d : Fin 3) : Prop :=
  a ≠ b ∧ a ≠ c ∧ c ≠ d ∧ b ≠ d ∧ (p = 1 → a ≠ d) ∧ (p = 2 → b ≠ c)

noncomputable def Grid (r c : ℕ) (p : ℕ → ℕ → ℕ) (f : ℕ → ℕ → Fin 3) : Prop :=
  ∀ i j, i < r → j < c → Cell (p i j) (f i j) (f i (j+1)) (f (i+1) j) (f (i+1) (j+1))

private noncomputable def boundary (b : Bool) (i : ℕ) : Fin 3 :=
  if i = 5 then (if b then 2 else 1) else Fin.ofNat 3 (i % 2)

private def diagMarks (t : ℕ) : ℕ × ℕ :=
  [(0,0),
   (6147413491360727040,24589653965442908160),
   (21778071807458620155786052174900996603920,356811928493402032632398678833577928358625280),
   (94575593248522256,90089584733716480),
   (21778071807458620155786074692898059714560,356811928493402032632398678923632328719728640),
   (6124895494297616400,24499599565081804800),
   (21778071807458620155792105012799108808704,356811928493402032632398703333142309067816960),
   (22517999210594320,234204772809572352),
   (21778071807458620155792127530797245661184,356811928493402032632398703423214301615226880),
   (6147413492434468880,24589671557629214720),
   (94575592174780416,90071992547409920),
   (21778074404894546981045665123141521768464,356811928497297463873301354278485112077418496),
   (196089046169250852492023204484139054006288,357073346458768486446773186736594296764628992)].getD t (0,0)

private def hMarks : ℕ := 374098741654677608890559610263248398282433696362495
private def vMarks : ℕ := 91343852333181432387730302044767688728495783935

private def planes (t k : ℕ) : ℕ × ℕ :=
  (([
    [(249429612771140764706762211450245635354612487334570,30442374230214946756319793048937527323055702016),(249428676109895584167849643044767754077498505865898,29483385015584907416211455177862031592159264768),(249429612771140764706761592442440142850183269624458,30442374230214941686026820483207305526256418848),(249428676109895584167849024036962261573069288155786,29483385015584902345918482612131809795359981600),(249429612771140764706762211299129907902783840496298,30442374230214946756319868606801253237379121152),(249428676109895584167849642893652026625669859027626,29483385015584907416211530735725757506482683904),(249429612771140764706761592366882279124268946205322,30442374230214941686026971598934757354903257120),(249428676109895584167849023961404397847154964736650,29483385015584902345918633727859261624006819872),(246506609496478958870354841784813069315300622248618,2953088836968844293193424886989141192850825101312),(246506029647156954821412537950827550411970736466602,2952486659677390743823581120610428070904024350720),(246506609496478958870354222777007576810871404538506,2953088836968844288123131914423410971054025818144),(246506029647156954821411918943022057907541518756490,2952486659677390738753288148044697849107225067552),(246506609496478958870354841633697341863471975410346,2953088836968844293193424962547004918765148520448),(246506029647156954821412537799711822960142089628330,2952486659677390743823581196168291796818347769856),(246506609496478958870354222701449713084957081119370,2953088836968844288123132065539138422882672656416),(246506029647156954821411918867464194181627195337354,2952486659677390738753288299160425300935871905824)],
    [(249429612771140764706762211450245635354612487334570,30442374230214946756319793042794617431322345472),(0,0),(249429612771140764706762211450245634650830545267338,30442374230214946756319793042793843465319432224),(0,0),(0,0),(249414401803498837264666875908511549979775218657962,15212824335533409268020225833053791696308224000),(0,0),(249414401803498837264666875908511549592652625390218,15212824335533409268020225833054530658305130528),(246506609496478958870354841784813069315300622248618,2953088836968844293193424886982998282959091744768),(0,0),(246506609496478958870354841784813068611518680181386,2953088836968844293193424886982997508993088831520),(0,0),(0,0),(246491755340760207918229770814571346314247449258666,2938216098997339245675389891265619831008173309952),(0,0),(246491755340760207918229770814571345927124855990922,2938216098997339245675389891265620569970170216480)],
    [(249429612771140764706762211450245635354612487334570,30442352452143139297699637262885352422059098112),(249429568161482926103711151051027538694652190960298,30375458382327554213561203263174815327479742464),(0,0),(0,0),(249429612771140764706762211299129907902783840496298,30442352452143139297699712820749078336382517248),(249429568161482926103711150899911811242823544122026,30375458382327554213561278821038541241803161600),(0,0),(0,0),(0,0),(0,0),(246491799928638645485806620385770412872673284893322,2938193790085031480251367656775802976782300889120),(246491755318982136110771149525202146874913305438858,2938216098997339245675389740002292153850761199648),(0,0),(0,0),(246491799928638645485806620310212549146758961474186,2938193790085031480251367807891530428610947727392),(246491755318982136110771149449644283148998982019722,2938216098997339245675389891118019605679408037920)],
    [(249429612771140764706762211450245635354612487334570,30442374230214946756319793048847455329434550272),(0,0),(0,0),(249414401803498837264666875984075466165264375392906,15212824335533409268020074717327087626825121824),(249429612771140764706762211299129907902783840496298,30442374230214946756319868606711181243757969408),(0,0),(0,0),(249414401803498837264666875908517602439350051973770,15212824335533409268020225833054539455471960096),(246506609496478958870354841784813069315300622248618,2953088836968844293193424886989051120857203949568),(0,0),(0,0),(246491755340760207918229770890135262499736605993610,2938216098997339245675389740149893126938690207776),(246506609496478958870354841633697341863471975410346,2953088836968844293193424962546914846771527368704),(0,0),(0,0),(246491755340760207918229770814577398773822282574474,2938216098997339245675389891265620578767337046048)],
    [(249429612771140764706762211450245635354612487334570,30442352452143139297699637262867338024623357952),(0,0),(249429612771140764706761592442440142850183269624458,30442352452143134227406664697137116227824074784),(0,0),(249429612771140764706762211299129907902783840496298,30442352452143139297699712820731063938946777088),(0,0),(249429612771140764706761592366882279124268946205322,30442352452143134227406815812864568056470913056),(0,0),(0,0),(246491755318982156881226622353768188217820411767466,2938216098997297709835358481687916158763954159616),(0,0),(246491755318982136110771150734349282373632480422538,2938216098997339245675389740149893118141523378208),(0,0),(246491755318982156881226622202652460765991764929194,2938216098997297709835358557245779884678277578752),(0,0),(246491755318982136110771150658791418647718157003402,2938216098997339245675389891265620569970170216480)],
    [(249429612771140764706762211450245635354612487334570,30442374230214946756319793042812631828758085632),(249428676109895584167849643044767754077498505865898,29483385015584907416211455171737136097861648384),(0,0),(0,0),(0,0),(0,0),(249418192698776620218496316231417132337077277731466,13317143929545192282515555424375645910944333856),(249414401803498837264666874699364414093933450406538,15212824335533409268020225685453566367542951968),(246506609496478958870354841784813069315300622248618,2953088836968844293193424886983016297356527484928),(246506029647156954821412537950827550411970736466602,2952486659677390743823581120604303175409726734336),(0,0),(0,0),(0,0),(0,0),(246495189424114814382088946565984566297765412645514,2935963606668174538719620649364579311438713733152),(246491755340760207918229769605424210428405681007242,2938216098997339245675389891118019605679408037920)],
    [(249429612771140764706762211450245635354612487334570,30442352452143139297699637256832514523946893312),(249429568161482926103711151051027538694652190960298,30375458382327554213561203257121977429367537664),(249429612771140764706762211450245634650830545267338,30442352452143139297699637256831740557943980064),(249429568161482926103711151051027537990870248893066,30375458382327554213561203257121203463364624416),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(246491799928638645485806620310206496687184128158378,2938193790085031480251367807891529685249830502400),(246491755318982136110771149449638230689424148703914,2938216098997339245675389891118018862318290812928),(246491799928638645485806620310206496300061534890634,2938193790085031480251367807891530424211827408928),(246491755318982136110771149449638230302301555436170,2938216098997339245675389891118019601280287719456)],
    [(0,0),(249414403197380508727630319094221143143877389757098,15210036912493625788146413779180146211396337664),(249429609983377442551290796849373331347964225170058,7607804688308679631289387749175442129445077024),(0,0),(0,0),(249414403197380508727630318943105415692048742918826,15210036912493625788146489337043872125719756800),(249429609983377442551290796773815467622049901750922,7607804688308679631289538864902893958091915296),(0,0),(0,0),(246491756734641879381193214000280939478349620357802,2938213311574299462195516079211746185523261423616),(246506606708715636714883427183940765308652360084106,2930254267426938026068394481689379107657214476320),(0,0),(0,0),(246491756734641879381193213849165212026520973519530,2938213311574299462195516154769609911437584842752),(246506606708715636714883427108382901582738036664970,2930254267426938026068394632805106559485861314592),(0,0)],
    [(249429612771140764706762211450245635354612487334570,30442352452143139297699637256814500125437411328),(0,0),(249429612771140764706762211450245634650830545267338,30442352452143139297699637256813726159434498080),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(246491755318982136110771150658785366196941564324522,2938216098997339245675389891265619831008173309952),(0,0),(246491755318982136110771150658785365809818971056778,2938216098997339245675389891265620569970170216480)],
    [(249429612771140764706762211450245635354612487334570,30442374230214946756319793042794617430248603648),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(249414401803498837264666875908511549601450866027146,15212824335533409268020225833054539455471960096),(246506609496478958870354841784813069315300622248618,2953088836968844293193424886982998282958018002944),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(246491755340760207918229770814571345935923096627850,2938216098997339245675389891265620578767337046048)],
    [(249429612771140764706762211450245635354612487334570,30442374230214946756319793048847455330508292096),(249414401803498858035122347603494372000654066100906,15212824335491873427988816255350119452089073664),(249429612771140764706761592442440142850183269624458,30442374230214941686026820483117233533709008928),(249414401803498837264666875984075466156466134755978,15212824335533409268020074717327078829658292256),(249429612771140764706762211299129907902783840496298,30442374230214946756319868606711181244831711232),(249414401803498858035122347452378644548825419262634,15212824335491873427988891813213845366412492800),(249429612771140764706761592366882279124268946205322,30442374230214941686026971598844685362355847200),(249414401803498837264666875908517602430551811336842,15212824335533409268020225833054530658305130528),(246506609496478958870354841784813069315300622248618,2953088836968844293193424886989051120858277691392),(246491755340760228688685242509554168335126296701610,2938216098997297709835358481687916158763954159616),(246506609496478958870354222777007576810871404538506,2953088836968844288123131914423320899061478408224),(246491755340760207918229770890135262490938365356682,2938216098997339245675389740149893118141523378208),(246506609496478958870354841633697341863471975410346,2953088836968844293193424962546914846772601110528),(246491755340760228688685242358438440883297649863338,2938216098997297709835358557245779884678277578752),(246506609496478958870354222701449713084957081119370,2953088836968844288123132065539048350890125246496),(246491755340760207918229770814577398765024041937546,2938216098997339245675389891265620569970170216480)],
    [(249429612771140762110613743497205016960478428703402,30442352430850746508143151098606466754762063872),(0,0),(0,0),(0,0),(0,0),(249429565373719580501912586441539810009221620738730,7540888819154937349002576665645491075360833536),(0,0),(0,0),(0,0),(0,0),(246491799928532334507406117128084333447000097073802,2938193790084976883311768732012824346450039816224),(0,0),(0,0),(0,0),(0,0),(246491755318960843717981594172627157785247610088074,2938216098997336649526921938225002184633278414880)],
    [(249429612596916190247093288889584022084298998459050,29013444160194212447421854209090465209183977472),(0,0),(0,0),(0,0),(0,0),(249418146515662401692214769501282282659210970442410,11823067509211192521954205929703126635939971072),(0,0),(249418146515662401692214769501282138165698541955722,11823067509211192521954205929847971992067260448),(246491801758110988974560309477154266786746155575978,2938190126146437119794994619277652816986694303744),(0,0),(246491801758110988974560309477154121941390006200970,2938190126146437119794994619277796180201147351072),(0,0),(0,0),(0,0),(0,0),(246491753658382893143801931161707091278838414748298,2938215924772764786006467330604007308453848170528)]
    ] : List (List (ℕ × ℕ))).getD t []).getD k (0,0)

private def tint (a b : Bool) : Fin 3 := if a then 1 else if b then 2 else 0
private def pixel (p : ℕ × ℕ) (k : ℕ) := tint (p.1.testBit k) (p.2.testBit k)
private def imageAt (t : ℕ) (w n e s : Bool) := planes t (w.toNat+2*n.toNat+4*e.toNat+8*s.toNat)

private noncomputable def px (t : ℕ) (w n e s : Bool) (i j : ℕ) : Fin 3 :=
  if i = 0 then boundary n j else if i = 12 then boundary s j
  else if j = 0 then boundary w i else if j = 12 then boundary e i
  else pixel (imageAt t w n e s) (13*i+j)

private def separated (p : ℕ × ℕ) (z d : ℕ) : Prop :=
  z &&& ((p.1 ^^^ (p.1 >>> d)) ||| (p.2 ^^^ (p.2 >>> d))) = z
private theorem pixel_ne {p : ℕ × ℕ} {z d k : ℕ} (hp : p.1 &&& p.2 = 0)
    (hz : separated p z d) (hk : z.testBit k = true) : pixel p k ≠ pixel p (k+d) := by
  have ok (j : ℕ) : (p.1.testBit j && p.2.testBit j) = false := by
    simpa only [Nat.testBit_and,Nat.zero_testBit] using congrArg (fun a : ℕ => a.testBit j) hp
  have h := congrArg (fun a : ℕ => a.testBit k) hz
  simp only [Nat.testBit_and,hk,Bool.true_and,Nat.testBit_or,Nat.testBit_xor,Nat.testBit_shiftRight,
    Nat.add_comm d k] at h
  have distinct : ∀ a b c d : Bool, (a && b) = false → (c && d) = false →
      ((a ^^ c) || (b ^^ d)) = true → tint a b ≠ tint c d := by decide
  exact distinct _ _ _ _ (ok k) (ok (k+d)) h

private theorem markFacts : ∀ (t : Fin 13) (i j : Fin 12),
    let k := 13*i.val+j.val
    hMarks.testBit k = true ∧ vMarks.testBit k = true ∧ hMarks.testBit (k+13) = true ∧
    vMarks.testBit (k+1) = true ∧
    (pattern t i j = 1 → (diagMarks t).1.testBit k = true) ∧
    (pattern t i j = 2 → (diagMarks t).2.testBit (k+1) = true) := by decide

private noncomputable def imageOK (t : ℕ) (w n e s : Bool) : Prop :=
  let p := imageAt t w n e s
  p.1 &&& p.2 = 0 ∧ separated p hMarks 1 ∧ separated p vMarks 13 ∧
    separated p (diagMarks t).1 14 ∧ separated p (diagMarks t).2 12 ∧
    ∀ k : Fin 13, pixel p k = boundary n k ∧ pixel p (156+k.val) = boundary s k ∧
      pixel p (13*k.val) = boundary w k ∧ pixel p (13*k.val+12) = boundary e k

private noncomputable def checkedImage (t : ℕ) : Decidable (∀ w n e s : Bool, flags t w n e s → imageOK t w n e s) := by
  letI (a b c d : Bool) : Decidable (flags t a b c d) := by unfold flags; split <;> infer_instance
  letI (a b c d : Bool) : Decidable (imageOK t a b c d) := by unfold imageOK separated; infer_instance
  infer_instance
private theorem image0 : ∀ w n e s : Bool, flags 0 w n e s → imageOK 0 w n e s :=
  @of_decide_eq_true _ (checkedImage 0) rfl
private theorem image1 : ∀ w n e s : Bool, flags 1 w n e s → imageOK 1 w n e s :=
  @of_decide_eq_true _ (checkedImage 1) rfl
private theorem image2 : ∀ w n e s : Bool, flags 2 w n e s → imageOK 2 w n e s :=
  @of_decide_eq_true _ (checkedImage 2) rfl
private theorem image3 : ∀ w n e s : Bool, flags 3 w n e s → imageOK 3 w n e s :=
  @of_decide_eq_true _ (checkedImage 3) rfl
private theorem image4 : ∀ w n e s : Bool, flags 4 w n e s → imageOK 4 w n e s :=
  @of_decide_eq_true _ (checkedImage 4) rfl
private theorem image5 : ∀ w n e s : Bool, flags 5 w n e s → imageOK 5 w n e s :=
  @of_decide_eq_true _ (checkedImage 5) rfl
private theorem image6 : ∀ w n e s : Bool, flags 6 w n e s → imageOK 6 w n e s :=
  @of_decide_eq_true _ (checkedImage 6) rfl
private theorem image7 : ∀ w n e s : Bool, flags 7 w n e s → imageOK 7 w n e s :=
  @of_decide_eq_true _ (checkedImage 7) rfl
private theorem image8 : ∀ w n e s : Bool, flags 8 w n e s → imageOK 8 w n e s :=
  @of_decide_eq_true _ (checkedImage 8) rfl
private theorem image9 : ∀ w n e s : Bool, flags 9 w n e s → imageOK 9 w n e s :=
  @of_decide_eq_true _ (checkedImage 9) rfl
private theorem image10 : ∀ w n e s : Bool, flags 10 w n e s → imageOK 10 w n e s :=
  @of_decide_eq_true _ (checkedImage 10) rfl
private theorem image11 : ∀ w n e s : Bool, flags 11 w n e s → imageOK 11 w n e s :=
  @of_decide_eq_true _ (checkedImage 11) rfl
private theorem image12 : ∀ w n e s : Bool, flags 12 w n e s → imageOK 12 w n e s :=
  @of_decide_eq_true _ (checkedImage 12) rfl

private theorem pictures (t : Fin 13) (w n e s : Bool) (hf : flags t.val w n e s)
    (i j : Fin 12) :
    let f := px t.val w n e s
    Cell (pattern t.val i j) (f i j) (f i (j.val+1)) (f (i.val+1) j) (f (i.val+1) (j.val+1)) := by
  have ok : imageOK t w n e s := by
    have allImages : ∀ j : Fin 13, ∀ w n e s, flags j w n e s → imageOK j w n e s := by
      exact Fin.forall_fin_succ.mpr ⟨image0,Fin.forall_fin_succ.mpr ⟨image1,Fin.forall_fin_succ.mpr ⟨image2,Fin.forall_fin_succ.mpr ⟨image3,Fin.forall_fin_succ.mpr ⟨image4,Fin.forall_fin_succ.mpr ⟨image5,Fin.forall_fin_succ.mpr ⟨image6,Fin.forall_fin_succ.mpr ⟨image7,Fin.forall_fin_succ.mpr ⟨image8,Fin.forall_fin_succ.mpr ⟨image9,Fin.forall_fin_succ.mpr ⟨image10,Fin.forall_fin_succ.mpr ⟨image11,Fin.forall_fin_succ.mpr ⟨image12,fun i => i.elim0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    exact allImages t _ _ _ _ hf
  let p := imageAt t w n e s
  obtain ⟨hp,hh,hv,hd₁,hd₂,hb⟩ := ok
  have color (a b : ℕ) (ha : a < 13) (hb' : b < 13) : px t w n e s a b = pixel p (13*a+b) := by
    unfold px
    split_ifs with hn hs hw he
    · subst a; simpa only [Nat.mul_zero,Nat.zero_add] using (hb ⟨b,hb'⟩).1.symm
    · subst a; exact (hb ⟨b,hb'⟩).2.1.symm
    · subst b; exact (hb ⟨a,ha⟩).2.2.1.symm
    · subst b; exact (hb ⟨a,ha⟩).2.2.2.symm
    · rfl
  have hi := i.isLt
  have hj := j.isLt
  obtain ⟨a,b,c,d,g,h⟩ := markFacts t i j
  let k := 13*i.val+j.val
  have h₀ := color i j (by omega) (by omega)
  have h₁ := color i (j.val+1) (by omega) (by omega)
  have h₂ := color (i.val+1) j (by omega) (by omega)
  have h₃ := color (i.val+1) (j.val+1) (by omega) (by omega)
  rw [show 13*i.val+(j.val+1) = k+1 by dsimp [k]; omega] at h₁
  rw [show 13*(i.val+1)+j.val = k+13 by dsimp [k]; omega] at h₂
  rw [show 13*(i.val+1)+(j.val+1) = k+14 by dsimp [k]; omega] at h₃
  dsimp only
  rw [h₀,h₁,h₂,h₃]
  refine ⟨pixel_ne hp hh a,pixel_ne hp hv b,?_,?_,fun h' => pixel_ne hp hd₁ (g h'),?_⟩
  · exact pixel_ne hp hh c
  · exact pixel_ne hp hv d
  · intro h'; exact pixel_ne hp hd₂ (h h')
private noncomputable def chart (t : ℕ → ℕ → ℕ) (h v : ℕ → ℕ → Bool) (a b : ℕ) :=
  px (t a b) (h a b) (v a b) (h a (b+1)) (v (a+1) b)

private noncomputable def mosaic (t : ℕ → ℕ → ℕ) (h v : ℕ → ℕ → Bool) (i j : ℕ) :=
  chart t h v (i/12) (j/12) (i % 12) (j % 12)

private theorem seam (t : ℕ → ℕ → ℕ) (h v : ℕ → ℕ → Bool) (a b i j : ℕ)
    (hi : i ≤ 12) (hj : j ≤ 12) :
    mosaic t h v (12*a+i) (12*b+j) = chart t h v a b i j := by
  by_cases ei : i = 12 <;> by_cases ej : j = 12
  · subst i; subst j
    simp [mosaic,chart,px,boundary]
  · subst i
    have hj' : j < 12 := by omega
    simp [mosaic,chart,px,Nat.mul_add_div,Nat.mod_eq_of_lt hj',Nat.div_eq_of_lt hj']
  · subst j
    have hi' : i < 12 := by omega
    by_cases ez : i = 0
    · subst i; simp [mosaic,chart,px,boundary]
    · simp [mosaic,chart,px,Nat.mul_add_div,Nat.mod_eq_of_lt hi',Nat.div_eq_of_lt hi',ez,ei]
  · have hi' : i < 12 := by omega
    have hj' : j < 12 := by omega
    simp [mosaic,Nat.mul_add_div,Nat.mod_eq_of_lt hi',Nat.div_eq_of_lt hi',
      Nat.mod_eq_of_lt hj',Nat.div_eq_of_lt hj']

private noncomputable def tiled (t : ℕ → ℕ → ℕ) (i j : ℕ) := pattern (t (i/12) (j/12)) (i % 12) (j % 12)

private theorem grid_of_wired {r c : ℕ} {t : ℕ → ℕ → ℕ} {h v : ℕ → ℕ → Bool}
    (ht : ∀ a b, t a b < 13) (hw : Wired r c t h v) :
    Grid (12*r) (12*c) (tiled t) (mosaic t h v) := by
  intro i j hi hj
  let a := i/12
  let b := j/12
  let u := i % 12
  let z := j % 12
  have hu : u < 12 := Nat.mod_lt _ (by decide)
  have hz : z < 12 := Nat.mod_lt _ (by decide)
  have hm := pictures ⟨t a b,ht a b⟩ _ _ _ _ (hw a b (by dsimp [a]; omega) (by dsimp [b]; omega))
    ⟨u,hu⟩ ⟨z,hz⟩
  change Cell (pattern (t a b) u z) _ _ _ _ at hm ⊢
  have e₀ : i = 12*a+u := by dsimp [a,u]; omega
  have e₁ : j = 12*b+z := by dsimp [b,z]; omega
  conv => arg 2; rw [e₀,e₁,seam _ _ _ _ _ _ _ (by omega) (by omega)]
  conv => arg 3; rw [e₀,e₁,Nat.add_assoc,seam _ _ _ _ _ _ _ (by omega) (by omega)]
  conv => arg 4; rw [e₀,e₁,Nat.add_assoc,seam _ _ _ _ _ _ _ (by omega) (by omega)]
  conv => arg 5; rw [e₀,e₁,Nat.add_assoc,Nat.add_assoc,seam _ _ _ _ _ _ _ (by omega) (by omega)]
  exact hm

private noncomputable def Plate (t : ℕ) (F : ℕ → ℕ → ℤ) : Prop :=
  (∀ i j : ℕ, i ≤ 12 → j < 12 → F i (j+1) - F i j ≤ 1 ∧ -(F i (j+1) - F i j) ≤ 1) ∧
  (∀ i j : ℕ, i < 12 → j ≤ 12 → F (i+1) j - F i j ≤ 1 ∧ -(F (i+1) j - F i j) ≤ 1) ∧
  (∀ i j : ℕ, i < 12 → j < 12 →
    let a := F i (j+1) - F i j
    let b := F (i+1) j - F i j
    let c := F (i+1) (j+1) - F (i+1) j
    let d := F (i+1) (j+1) - F i (j+1)
    (pattern t i j = 1 → a = c ∧ b = d ∧ a = b) ∧
    (pattern t i j = 2 → a = c ∧ b = d ∧ a = -b))
private abbrev Form := List ((ℕ × ℕ) × ℤ)
private def ev (F : ℕ → ℕ → ℤ) : Form → ℤ
  | [] => 0
  | ((i,j),k)::l => k*F i j + ev F l

private def bump (x : (ℕ × ℕ) × ℤ) : Form → Form
  | [] => if x.2 = 0 then [] else [x]
  | y::l => if x.1 = y.1 then
      if x.2+y.2 = 0 then l else (y.1,x.2+y.2)::l
    else if 13*x.1.1+x.1.2 < 13*y.1.1+y.1.2 then
      if x.2 = 0 then y::l else x::y::l
    else y::bump x l
private def normal : Form → Form
  | [] => []
  | x::l => bump x (normal l)
private theorem ev_bump (F : ℕ → ℕ → ℤ) (x : (ℕ × ℕ) × ℤ) (l : Form) :
    ev F (bump x l) = x.2*F x.1.1 x.1.2 + ev F l := by
  rcases x with ⟨⟨i,j⟩,k⟩
  induction l with
  | nil => by_cases h : k = 0 <;> simp [bump,h,ev]
  | cons y l ih =>
    rcases y with ⟨⟨a,b⟩,m⟩
    by_cases he : (i,j) = (a,b)
    · cases he
      by_cases hz : k+m = 0
      · have hk : m = -k := by omega
        simp [bump,ev,hk]
      · simp [bump,hz,ev,add_mul,add_assoc]
    · by_cases hlt : 13*i+j < 13*a+b
      · by_cases hz : k = 0 <;> simp [bump,he,hlt,hz,ev]
      · simp only [bump,he,ite_false,hlt,ev,ih]; omega

private theorem ev_normal (F : ℕ → ℕ → ℤ) (l : Form) : ev F (normal l) = ev F l := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [normal,ev_bump,ih]; rfl

private theorem ev_append (F : ℕ → ℕ → ℤ) (a b : Form) : ev F (a++b) = ev F a + ev F b := by
  induction a with
  | nil => simp [ev]
  | cons x l ih => simp only [List.cons_append,ev,ih,add_assoc]

private def horiz (i j : ℕ) (k : ℤ) : Form := [((i,j+1),k),((i,j),-k)]
private def verticalTerms (i j : ℕ) (k : ℤ) : Form := [((i+1,j),k),((i,j),-k)]
private theorem ev_h (F : ℕ → ℕ → ℤ) (i j : ℕ) (k : ℤ) :
    ev F (horiz i j k) = k*(F i (j+1)-F i j) := by simp [horiz,ev,mul_add,sub_eq_add_neg]
private theorem ev_v (F : ℕ → ℕ → ℤ) (i j : ℕ) (k : ℤ) :
    ev F (verticalTerms i j k) = k*(F (i+1) j-F i j) := by simp [verticalTerms,ev,mul_add,sub_eq_add_neg]

private abbrev RowKey := ℕ × ℕ × ℕ × ℤ
private noncomputable def row (t : ℕ) : RowKey → Form × ℤ
  | (i,j,0,k) => if i ≤ 12 ∧ j < 12 then (horiz i j k,|k|) else ([],0)
  | (i,j,1,k) => if i < 12 ∧ j ≤ 12 then (verticalTerms i j k,|k|) else ([],0)
  | (i,j,n+2,k) =>
    if i < 12 ∧ j < 12 ∧ (pattern t i j = 1 ∨ pattern t i j = 2) then
      (horiz i j k ++ (if n = 0 then horiz (i+1) j (-k)
        else verticalTerms i j (if pattern t i j = 1 then -k else k)),0)
    else ([],0)

private theorem row_ok {t : ℕ} (F : ℕ → ℕ → ℤ) (ok : Plate t F) (r : RowKey) :
    |ev F (row t r).1| ≤ (row t r).2 := by
  have bound (x k : ℤ) (h : x ≤ 1 ∧ -x ≤ 1) : |k*x| ≤ |k| := by
    rw [abs_mul]
    have u : |x| ≤ 1 := abs_le.mpr ⟨by omega,h.1⟩
    simpa only [mul_one] using mul_le_mul_of_nonneg_left u (abs_nonneg k)
  rcases r with ⟨i,j,n,k⟩
  cases n with
  | zero =>
    simp only [row]; split
    · rename_i h; rw [ev_h]; exact bound _ _ (ok.1 i j h.1 h.2)
    · change |(0 : ℤ)| ≤ 0; decide
  | succ n =>
    cases n with
    | zero =>
      simp only [row]; split
      · rename_i h
        have hh := ok.2.1 i j h.1 h.2
        rw [ev_v]; exact bound _ _ hh
      · change |(0 : ℤ)| ≤ 0; decide
    | succ n =>
      simp only [row]; split
      · rename_i h
        obtain ⟨hi,hj,he⟩ := h
        have hh := ok.2.2 i j hi hj
        simp only [ev_append]
        rcases he with h | h
        · obtain ⟨ha,_,hb⟩ := hh.1 h
          rw [ev_h]; split
          · simp [ev_h,←ha]
          · simp [ev_v,hb]
        · obtain ⟨ha,_,hb⟩ := hh.2 h
          rw [ev_h]; split
          · simp [ev_h,←ha]
          · simp only [ev_v,h,hb]; simp [mul_sub]
      · change |(0 : ℤ)| ≤ 0; decide

private noncomputable def joined (t : ℕ) (rs : List RowKey) :=
  rs.flatMap (fun r => (row t r).1)
private noncomputable def cost (t : ℕ) (rs : List RowKey) :=
  (rs.map (fun r => (row t r).2)).sum
private theorem joined_ok {t : ℕ} (F : ℕ → ℕ → ℤ) (ok : Plate t F) (rs : List RowKey) :
    |ev F (joined t rs)| ≤ cost t rs := by
  induction rs with
  | nil => change |(0 : ℤ)| ≤ 0; decide
  | cons r rs ih =>
    change |ev F ((row t r).1 ++ joined t rs)| ≤ (row t r).2 + cost t rs
    rw [ev_append]
    exact (abs_add_le ..).trans (add_le_add (row_ok F ok r) ih)

private theorem combine {t : ℕ} (F : ℕ → ℕ → ℤ) (ok : Plate t F) (rs : List RowKey)
    (z : Form) (c : ℤ) (h : normal (joined t rs) = normal z ∧ cost t rs = c) :
    -c ≤ ev F z ∧ ev F z ≤ c := by
  have hh := joined_ok F ok rs
  rw [←ev_normal F,h.1,ev_normal,h.2] at hh
  exact abs_le.mp hh

private theorem cert1p0d0 (F : ℕ → ℕ → ℤ) (ok : Plate 1 F) :
    1*(F 5 0 - F 4 0)  - 1*(F 5 12 - F 4 12) = 0 := by
  have h := combine F ok [(4,0,2,1),(4,1,2,1),(4,2,2,1),(4,3,2,1),(4,4,2,1),(4,5,2,1),(4,6,2,1),(4,7,2,1),(4,8,2,1),(4,9,2,1),(4,10,2,1),(4,11,2,1)]
    [((5,0),1),((4,0),-1),((5,12),-1),((4,12),1)] 0 (by decide)
  simp only [ev] at h
  omega

private theorem cert2p0d0 (F : ℕ → ℕ → ℤ) (ok : Plate 2 F) :
    1*(F 0 5 - F 0 4)  - 1*(F 12 5 - F 12 4) = 0 := by
  have h := combine F ok [(0,4,2,1),(1,4,2,1),(2,4,2,1),(3,4,2,1),(4,4,2,1),(5,4,2,1),(6,4,2,1),(7,4,2,1),(8,4,2,1),(9,4,2,1),(10,4,2,1),(11,4,2,1)]
    [((0,5),1),((0,4),-1),((12,5),-1),((12,4),1)] 0 (by decide)
  simp only [ev] at h
  omega

private theorem cert3p0d0 (F : ℕ → ℕ → ℤ) (ok : Plate 3 F) :
    1*(F 5 0 - F 4 0)  - 1*(F 0 5 - F 0 4) = 0 := by
  have h := combine F ok [(0,4,2,-1),(1,4,2,-1),(2,4,2,-1),(3,4,2,-1),(4,0,2,1),(4,1,2,1),(4,2,2,1),(4,3,2,1),(4,4,3,-1)]
    [((5,0),1),((4,0),-1),((0,5),-1),((0,4),1)] 0 (by decide)
  simp only [ev] at h
  omega

private theorem cert4p0d0 (F : ℕ → ℕ → ℤ) (ok : Plate 4 F) :
    1*(F 5 0 - F 4 0)  - 1*(F 12 5 - F 12 4) = 0 := by
  have h := combine F ok [(4,0,2,1),(4,1,2,1),(4,2,2,1),(4,3,2,1),(4,4,2,1),(4,4,3,-1),(5,4,2,1),(6,4,2,1),(7,4,2,1),(8,4,2,1),(9,4,2,1),(10,4,2,1),(11,4,2,1)]
    [((5,0),1),((4,0),-1),((12,5),-1),((12,4),1)] 0 (by decide)
  simp only [ev] at h
  omega

private theorem cert5p0d0 (F : ℕ → ℕ → ℤ) (ok : Plate 5 F) :
    - 1*(F 0 5 - F 0 4)  + 1*(F 5 12 - F 4 12) = 0 := by
  have h := combine F ok [(0,4,2,-1),(1,4,2,-1),(2,4,2,-1),(3,4,2,-1),(4,4,2,-1),(4,4,3,-1),(4,5,2,-1),(4,6,2,-1),(4,7,2,-1),(4,8,2,-1),(4,9,2,-1),(4,10,2,-1),(4,11,2,-1)]
    [((0,5),-1),((0,4),1),((5,12),1),((4,12),-1)] 0 (by decide)
  simp only [ev] at h
  omega

private theorem cert6p0d0 (F : ℕ → ℕ → ℤ) (ok : Plate 6 F) :
    1*(F 5 12 - F 4 12)  - 1*(F 12 5 - F 12 4) = 0 := by
  have h := combine F ok [(4,4,3,-1),(4,5,2,-1),(4,6,2,-1),(4,7,2,-1),(4,8,2,-1),(4,9,2,-1),(4,10,2,-1),(4,11,2,-1),(5,4,2,1),(6,4,2,1),(7,4,2,1),(8,4,2,1),(9,4,2,1),(10,4,2,1),(11,4,2,1)]
    [((5,12),1),((4,12),-1),((12,5),-1),((12,4),1)] 0 (by decide)
  simp only [ev] at h
  omega

private theorem cert7p0d0 (F : ℕ → ℕ → ℤ) (ok : Plate 7 F) :
    1*(F 5 0 - F 4 0)  + 1*(F 0 5 - F 0 4) = 0 := by
  have h := combine F ok [(0,4,2,1),(1,4,2,1),(2,4,2,1),(3,4,2,1),(4,0,2,1),(4,1,2,1),(4,2,2,1),(4,3,2,1),(4,4,3,1)]
    [((5,0),1),((4,0),-1),((0,5),1),((0,4),-1)] 0 (by decide)
  simp only [ev] at h
  omega

private theorem cert8p0d0 (F : ℕ → ℕ → ℤ) (ok : Plate 8 F) :
    1*(F 5 0 - F 4 0)  - 1*(F 5 12 - F 4 12) = 0 := by
  have h := combine F ok [(4,0,2,1),(4,1,2,1),(4,2,2,1),(4,3,2,1),(4,4,2,1),(4,5,2,1),(4,6,2,1),(4,7,2,1),(4,8,2,1),(4,9,2,1),(4,10,2,1),(4,11,2,1)]
    [((5,0),1),((4,0),-1),((5,12),-1),((4,12),1)] 0 (by decide)
  simp only [ev] at h
  omega

private theorem cert8p1d0 (F : ℕ → ℕ → ℤ) (ok : Plate 8 F) :
    1*(F 5 0 - F 4 0)  - 1*(F 12 5 - F 12 4) = 0 := by
  have h := combine F ok [(4,0,2,1),(4,1,2,1),(4,2,2,1),(4,3,2,1),(4,4,2,1),(4,4,3,-1),(5,4,2,1),(6,4,2,1),(7,4,2,1),(8,4,2,1),(9,4,2,1),(10,4,2,1),(11,4,2,1)]
    [((5,0),1),((4,0),-1),((12,5),-1),((12,4),1)] 0 (by decide)
  simp only [ev] at h
  omega

private theorem cert9p0d0 (F : ℕ → ℕ → ℤ) (ok : Plate 9 F) :
    1*(F 5 0 - F 4 0)  - 1*(F 5 12 - F 4 12) = 0 := by
  have h := combine F ok [(4,0,2,1),(4,1,2,1),(4,2,2,1),(4,3,2,1),(4,4,2,1),(4,5,2,1),(4,6,2,1),(4,7,2,1),(4,8,2,1),(4,9,2,1),(4,10,2,1),(4,11,2,1)]
    [((5,0),1),((4,0),-1),((5,12),-1),((4,12),1)] 0 (by decide)
  simp only [ev] at h
  omega

private theorem cert9p1d0 (F : ℕ → ℕ → ℤ) (ok : Plate 9 F) :
    1*(F 5 0 - F 4 0)  - 1*(F 0 5 - F 0 4) = 0 := by
  have h := combine F ok [(0,4,2,-1),(1,4,2,-1),(2,4,2,-1),(3,4,2,-1),(4,0,2,1),(4,1,2,1),(4,2,2,1),(4,3,2,1),(4,4,3,-1)]
    [((5,0),1),((4,0),-1),((0,5),-1),((0,4),1)] 0 (by decide)
  simp only [ev] at h
  omega

private theorem cert11p0d0 (F : ℕ → ℕ → ℤ) (ok : Plate 11 F) :
    1*(F 5 0 - F 4 0)  - 1*(F 5 12 - F 4 12) = 0 := by
  have h := combine F ok [(3,4,2,-2),(3,4,3,1),(3,5,2,-1),(3,5,3,1),(3,6,3,1),(3,7,2,-1),(3,7,3,1),(4,0,2,1),(4,1,2,1),(4,2,2,1),(4,3,2,1),(4,8,2,1),(4,9,2,1),(4,10,2,1),(4,11,2,1),(5,4,2,1),(5,4,3,-1),(5,5,3,-1),(5,6,2,-1),(5,6,3,-1),(5,7,3,-1)]
    [((5,0),1),((4,0),-1),((5,12),-1),((4,12),1)] 0 (by decide)
  simp only [ev] at h
  omega

private theorem cert11extra2 (F : ℕ → ℕ → ℤ) (ok : Plate 11 F) :
    - 1*(F 5 0 - F 4 0)  - 1*(F 0 5 - F 0 4)  + 1*(F 12 5 - F 12 4) ≤ 2 := by
  have h := combine F ok [(0,4,0,-1),(0,4,2,-1),(1,4,2,-1),(2,4,2,-1),(3,4,2,3),(3,4,3,-2),(3,5,2,2),(3,5,3,-1),(3,6,2,1),(3,6,3,-1),(4,0,2,-2),(4,1,2,-2),(4,2,2,-2),(4,2,3,1),(4,3,2,-1),(4,7,1,-1),(5,2,2,-1),(5,4,2,-1),(5,4,3,1),(5,6,3,1),(6,2,2,-1),(6,4,3,1),(6,5,3,1),(7,2,2,1),(7,2,3,-1),(7,3,2,1),(7,5,1,1),(8,4,2,-1),(9,4,2,-1),(10,4,2,-1),(11,4,2,-1),(12,4,0,1)]
    [((5,0),-2),((4,0),2),((0,5),-2),((0,4),2),((12,5),2),((12,4),-2)] 4 (by decide)
  simp only [ev] at h
  omega

private theorem cert11extra3 (F : ℕ → ℕ → ℤ) (ok : Plate 11 F) :
    - 1*(F 5 0 - F 4 0)  + 1*(F 0 5 - F 0 4)  - 1*(F 12 5 - F 12 4) ≤ 2 := by
  have h := combine F ok [(0,4,0,2),(0,4,2,2),(1,4,2,2),(2,4,2,2),(3,4,2,2),(4,0,2,-4),(4,1,2,-4),(4,2,2,-4),(4,2,3,2),(4,3,2,-2),(4,5,1,-2),(5,2,2,-2),(5,4,3,1),(5,5,2,-1),(5,5,3,1),(6,2,2,-2),(6,4,2,1),(6,4,3,3),(6,5,3,1),(6,6,2,-2),(6,6,3,2),(7,2,2,2),(7,2,3,-2),(7,3,2,2),(7,7,1,2),(8,4,2,-2),(8,4,3,-4),(8,5,2,-2),(8,5,3,-2),(8,6,3,-2),(9,4,2,2),(10,4,2,2),(11,4,2,2),(12,4,0,-2)]
    [((5,0),-4),((4,0),4),((0,5),4),((0,4),-4),((12,5),-4),((12,4),4)] 8 (by decide)
  simp only [ev] at h
  omega

private theorem cert11extra4 (F : ℕ → ℕ → ℤ) (ok : Plate 11 F) :
    - 1*(F 0 5 - F 0 4)  + 1*(F 5 12 - F 4 12)  + 1*(F 12 5 - F 12 4) ≤ 2 := by
  have h := combine F ok [(0,4,0,-1),(0,4,2,-1),(1,4,2,-1),(2,4,2,-1),(3,4,2,1),(3,4,3,-1),(3,5,2,1),(3,5,3,-1),(3,6,3,-1),(3,7,2,1),(3,7,3,-1),(4,5,1,1),(4,8,2,-1),(4,9,2,-3),(4,9,3,1),(4,10,2,-2),(4,11,2,-2),(5,5,2,1),(5,5,3,1),(5,6,2,2),(5,6,3,1),(5,7,2,-1),(5,7,3,2),(5,9,2,-1),(6,7,2,-1),(6,9,2,-1),(7,7,1,-1),(7,8,2,1),(7,9,3,-1),(8,4,3,1),(8,5,2,1),(8,6,2,1),(8,7,3,-1),(9,4,2,-1),(10,4,2,-1),(11,4,2,-1),(12,4,0,1)]
    [((0,5),-2),((0,4),2),((5,12),2),((4,12),-2),((12,5),2),((12,4),-2)] 4 (by decide)
  simp only [ev] at h
  omega

set_option maxRecDepth 4096 in
private theorem cert11extra5 (F : ℕ → ℕ → ℤ) (ok : Plate 11 F) :
    1*(F 0 5 - F 0 4)  + 1*(F 5 12 - F 4 12)  - 1*(F 12 5 - F 12 4) ≤ 2 := by
  have h := combine F ok [(0,4,0,4),(0,4,2,4),(1,4,2,4),(2,4,2,4),(3,4,3,2),(3,5,2,-2),(3,5,3,-2),(3,6,2,-4),(3,6,3,-2),(3,7,2,6),(3,7,3,-6),(4,2,3,-2),(4,3,2,-2),(4,7,1,4),(4,8,2,-6),(4,9,2,-10),(4,9,3,2),(4,10,2,-8),(4,11,2,-8),(5,2,2,2),(5,4,3,1),(5,5,2,1),(5,5,3,4),(5,6,2,5),(5,6,3,4),(5,7,2,-1),(5,7,3,7),(5,9,2,-2),(6,2,2,2),(6,4,2,1),(6,4,3,-1),(6,5,2,-3),(6,6,2,-3),(6,7,2,-2),(6,7,3,1),(6,9,2,-2),(7,2,2,-2),(7,2,3,2),(7,3,2,-2),(7,5,1,-4),(7,8,2,2),(7,9,3,-2),(8,4,2,2),(8,4,3,-2),(8,5,3,-2),(8,6,2,2),(8,6,3,-2),(8,7,3,-2),(9,4,2,4),(10,4,2,4),(11,4,2,4),(12,4,0,-4)]
    [((0,5),8),((0,4),-8),((5,12),8),((4,12),-8),((12,5),-8),((12,4),8)] 16 (by decide)
  simp only [ev] at h
  omega

private theorem cert12p0d0 (F : ℕ → ℕ → ℤ) (ok : Plate 12 F) :
    1*(F 5 0 - F 4 0)  - 1*(F 5 12 - F 4 12) = 0 := by
  have h := combine F ok [(3,4,2,-2),(3,4,3,1),(3,5,2,-1),(3,5,3,1),(4,0,2,1),(4,1,2,1),(4,2,2,1),(4,3,2,1),(4,6,2,1),(4,7,2,1),(4,8,2,1),(4,9,2,1),(4,10,2,1),(4,11,2,1),(5,4,2,1),(5,4,3,-1),(5,5,3,-1)]
    [((5,0),1),((4,0),-1),((5,12),-1),((4,12),1)] 0 (by decide)
  simp only [ev] at h
  omega

private theorem cert12extra2 (F : ℕ → ℕ → ℤ) (ok : Plate 12 F) :
    - 1*(F 5 0 - F 4 0)  + 1*(F 0 5 - F 0 4)  - 1*(F 12 5 - F 12 4) ≤ 2 := by
  have h := combine F ok [(0,4,0,1),(0,4,2,1),(1,4,2,1),(2,4,2,1),(3,4,2,1),(4,0,2,-2),(4,1,2,-2),(4,2,2,-2),(4,2,3,1),(4,3,2,-1),(4,5,1,-1),(5,2,2,-1),(5,4,2,1),(6,2,2,-1),(6,4,2,1),(7,2,2,-1),(7,4,2,1),(8,2,2,-1),(8,4,2,1),(8,4,3,2),(8,5,3,1),(8,6,2,-1),(8,6,3,1),(9,2,2,1),(9,2,3,-1),(9,3,2,1),(9,7,1,1),(10,4,0,-1),(10,4,3,-2),(10,5,2,-1),(10,5,3,-1),(10,6,3,-1),(11,4,2,2)]
    [((5,0),-2),((4,0),2),((0,5),2),((0,4),-2),((12,5),-2),((12,4),2)] 4 (by decide)
  simp only [ev] at h
  omega

set_option maxRecDepth 4096 in
private theorem cert12extra3 (F : ℕ → ℕ → ℤ) (ok : Plate 12 F) :
    - 1*(F 0 5 - F 0 4)  + 1*(F 5 12 - F 4 12)  + 1*(F 12 5 - F 12 4) ≤ 2 := by
  have h := combine F ok [(0,4,0,-1),(0,4,2,-1),(1,4,2,-1),(2,4,2,-1),(3,4,2,1),(3,4,3,-1),(3,5,2,1),(3,5,3,-1),(4,5,1,1),(4,6,2,-1),(4,7,2,-1),(4,8,2,-1),(4,9,2,-3),(4,9,3,1),(4,10,2,-2),(4,11,2,-2),(5,4,2,-2),(5,4,3,1),(5,5,3,1),(5,9,2,-1),(6,4,2,-1),(6,9,2,-1),(7,4,2,-1),(7,9,2,-1),(8,4,2,-1),(8,4,3,-1),(8,5,2,-1),(8,6,2,-1),(8,7,2,-1),(8,7,3,1),(8,9,2,-1),(9,7,1,-1),(9,8,2,1),(9,9,3,-1),(10,4,3,1),(10,5,2,1),(10,6,2,1),(10,7,3,-1),(11,4,2,-1),(12,4,0,1)]
    [((0,5),-2),((0,4),2),((5,12),2),((4,12),-2),((12,5),2),((12,4),-2)] 4 (by decide)
  simp only [ev] at h
  omega

private noncomputable def pos (z : ℤ) : Bool := decide (0 < z)

private noncomputable def tileCheck (w n e s : ℤ) : ℕ → Bool
  | 1 => decide (1*w  - 1*e = 0)
  | 2 => decide (1*n  - 1*s = 0)
  | 3 => decide (1*w  - 1*n = 0)
  | 4 => decide (1*w  - 1*s = 0)
  | 5 => decide (- 1*n  + 1*e = 0)
  | 6 => decide (1*e  - 1*s = 0)
  | 7 => decide (1*w  + 1*n = 0)
  | 8 => decide (1*w  - 1*e = 0) && decide (1*w  - 1*s = 0)
  | 9 => decide (1*w  - 1*e = 0) && decide (1*w  - 1*n = 0)
  | 11 => decide (1*w  - 1*e = 0) && decide (- 1*w  - 1*n  + 1*s ≤ 2) && decide (- 1*w  + 1*n  - 1*s ≤ 2) && decide (- 1*n  + 1*e  + 1*s ≤ 2) && decide (1*n  + 1*e  - 1*s ≤ 2)
  | 12 => decide (1*w  - 1*e = 0) && decide (- 1*w  + 1*n  - 1*s ≤ 2) && decide (- 1*n  + 1*e  + 1*s ≤ 2)
  | _ => true

private theorem tileCheck_of_plate (F : ℕ → ℕ → ℤ) : ∀ t, Plate t F → tileCheck (F 5 0 - F 4 0) (F 0 5 - F 0 4) (F 5 12 - F 4 12) (F 12 5 - F 12 4) t = true
  | 0, _ => rfl
  | 1, h => by simp only [tileCheck,decide_eq_true_eq]; exact cert1p0d0 F h
  | 2, h => by simp only [tileCheck,decide_eq_true_eq]; exact cert2p0d0 F h
  | 3, h => by simp only [tileCheck,decide_eq_true_eq]; exact cert3p0d0 F h
  | 4, h => by simp only [tileCheck,decide_eq_true_eq]; exact cert4p0d0 F h
  | 5, h => by simp only [tileCheck,decide_eq_true_eq]; exact cert5p0d0 F h
  | 6, h => by simp only [tileCheck,decide_eq_true_eq]; exact cert6p0d0 F h
  | 7, h => by simp only [tileCheck,decide_eq_true_eq]; exact cert7p0d0 F h
  | 8, h => by simp only [tileCheck,Bool.and_eq_true,decide_eq_true_eq]; exact ⟨cert8p0d0 F h, cert8p1d0 F h⟩
  | 9, h => by simp only [tileCheck,Bool.and_eq_true,decide_eq_true_eq]; exact ⟨cert9p0d0 F h, cert9p1d0 F h⟩
  | 10, _ => rfl
  | 11, h => by simp only [tileCheck,Bool.and_eq_true,decide_eq_true_eq]; exact ⟨⟨⟨⟨cert11p0d0 F h, cert11extra2 F h⟩, cert11extra3 F h⟩, cert11extra4 F h⟩, cert11extra5 F h⟩
  | 12, h => by simp only [tileCheck,Bool.and_eq_true,decide_eq_true_eq]; exact ⟨⟨cert12p0d0 F h, cert12extra2 F h⟩, cert12extra3 F h⟩
  | _+13, _ => rfl

private noncomputable def signedBit (b : Bool) : ℤ := if b then 1 else -1

private theorem tileCheck_flags : ∀ (t : Fin 13) (w n e s : Bool),
    tileCheck (signedBit w) (signedBit n) (signedBit e) (signedBit s) t = true →
    flags t w n e s := by
  let (t : ℕ) (w n e s : Bool) : Decidable (flags t w n e s) := by
    unfold flags; split <;> infer_instance
  decide

private theorem plate_flags (t : ℕ) (ht : t < 13) (F : ℕ → ℕ → ℤ) (ok : Plate t F)
    (w n e s : ℤ)
    (w0 : w = F 5 0 - F 4 0) (n0 : n = F 0 5 - F 0 4)
    (e0 : e = F 5 12 - F 4 12) (s0 : s = F 12 5 - F 12 4)
    (hw : w = 1 ∨ w = -1) (hn : n = 1 ∨ n = -1)
    (he : e = 1 ∨ e = -1) (hs : s = 1 ∨ s = -1) :
    flags t (pos w) (pos n) (pos e) (pos s) := by
  have hu (z : ℤ) (h : z = 1 ∨ z = -1) : signedBit (pos z) = z := by
    rcases h with rfl | rfl <;> decide
  apply tileCheck_flags ⟨t,ht⟩
  rw [hu w hw,hu n hn,hu e he,hu s hs,w0,n0,e0,s0]
  exact tileCheck_of_plate F t ok

private noncomputable def step (a b : Fin 3) : ℤ :=
  if (b.val + 3 - a.val) % 3 = 1 then 1 else -1

private theorem step_spec : ∀ a b : Fin 3, a ≠ b →
    ((a.val : ℤ) + step a b) % 3 = b.val ∧ (step a b = 1 ∨ step a b = -1) := by
  decide

private theorem square : ∀ a b c d : Fin 3, a ≠ b → a ≠ c → b ≠ d → c ≠ d →
    step a b + step b d = step a c + step c d := by
  decide

private noncomputable def firstCol (f : ℕ → ℕ → Fin 3) : ℕ → ℤ
  | 0 => 4 * (f 0 0).val
  | i + 1 => firstCol f i + step (f i 0) (f (i + 1) 0)

private noncomputable def height (f : ℕ → ℕ → Fin 3) (i : ℕ) : ℕ → ℤ
  | 0 => firstCol f i
  | j + 1 => height f i j + step (f i j) (f i (j + 1))

private theorem vert {R C : ℕ} {f : ℕ → ℕ → Fin 3}
    (hor : ∀ i j, i < R → j + 1 < C → f i j ≠ f i (j + 1))
    (ver : ∀ i j, i + 1 < R → j < C → f i j ≠ f (i + 1) j)
    (i j : ℕ) (hi : i + 1 < R) (hj : j < C) :
    height f (i + 1) j = height f i j + step (f i j) (f (i + 1) j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h := square _ _ _ _ (ver i j hi (by omega)) (hor i j (by omega) hj)
      (hor (i + 1) j hi hj) (ver i (j + 1) hi hj)
    simp only [height] at ⊢
    rw [ih (by omega)]
    omega

private theorem mark_one : ∀ a b c d : Fin 3, Cell 1 a b c d →
    step a b = step c d ∧ step a c = step b d ∧ step a b = step a c := by decide

private theorem mark_two : ∀ a b c d : Fin 3, Cell 2 a b c d →
    step a b = step c d ∧ step a c = step b d ∧ step a b = -step a c := by decide

private theorem gridHV {r c : ℕ} {P : ℕ → ℕ → ℕ} {f : ℕ → ℕ → Fin 3}
    (hr : 0 < r) (hc : 0 < c) (hg : Grid r c P f) :
    (∀ i j, i < r+1 → j+1 < c+1 → f i j ≠ f i (j+1)) ∧
    (∀ i j, i+1 < r+1 → j < c+1 → f i j ≠ f (i+1) j) := by
  constructor
  · intro i j hi hj
    by_cases h : i < r
    · exact (hg i j h (by omega)).1
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
      exact (hg k j (by omega) (by omega)).2.2.1
  · intro i j hi hj
    by_cases h : j < c
    · exact (hg i j (by omega) h).2.1
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
      exact (hg i k (by omega) (by omega)).2.2.2.1

private theorem wired_of_grid {r c : ℕ} {t : ℕ → ℕ → ℕ} {f : ℕ → ℕ → Fin 3}
    (hr : 0 < r) (hc : 0 < c) (ht : ∀ a b, t a b < 13) (hg : Grid (12*r) (12*c) (tiled t) f) :
    ∃ h v, Wired r c t h v := by
  obtain ⟨hor,ver⟩ := gridHV (by omega) (by omega) hg
  let dh i j := step (f i j) (f i (j+1))
  let dv i j := step (f i j) (f (i+1) j)
  refine ⟨fun a b => pos (dv (12*a+4) (12*b)),fun a b => pos (dh (12*a) (12*b+4)),?_⟩
  intro a b ha hb
  let F i j := height f (12*a+i) (12*b+j)
  have H (i j : ℕ) : F i (j+1) - F i j = dh (12*a+i) (12*b+j) := by
    change height f (12*a+i) (12*b+j+1) - _ = _
    rw [height]
    simp [dh,F]
  have V (i j : ℕ) (hi : i < 12) (hj : j ≤ 12) :
      F (i+1) j - F i j = dv (12*a+i) (12*b+j) := by
    change height f (12*a+i+1) (12*b+j) - _ = _
    rw [vert hor ver _ _ (by omega) (by omega)]
    simp [dv,F]
  have unitH (i j : ℕ) (hi : i ≤ 12) (hj : j < 12) :=
    (step_spec _ _ (hor (12*a+i) (12*b+j) (by omega) (by omega))).2
  have unitV (i j : ℕ) (hi : i < 12) (hj : j ≤ 12) :=
    (step_spec _ _ (ver (12*a+i) (12*b+j) (by omega) (by omega))).2
  have ok : Plate (t a b) F := by
    refine ⟨?_,?_,?_⟩
    · intro i j hi hj
      rw [H]
      have h := unitH i j hi hj
      dsimp [dh]
      omega
    · intro i j hi hj
      rw [V i j hi hj]
      have h := unitV i j hi hj
      dsimp [dv]
      omega
    · intro i j hi hj
      dsimp only
      rw [H,H,V i j hi (by omega),V i (j+1) hi (by omega)]
      have hh := hg (12*a+i) (12*b+j) (by omega) (by omega)
      simp only [tiled,Nat.mul_add_div (by decide : 0 < 12),Nat.div_eq_of_lt hi,
        Nat.div_eq_of_lt hj,Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at hh
      constructor <;> intro hp <;> rw [hp] at hh
      · exact mark_one _ _ _ _ hh
      · exact mark_two _ _ _ _ hh
  have h₀ := V 4 0 (by decide) (by decide)
  have n₀ := H 0 4
  have e₀ := V 4 12 (by decide) (by decide)
  have s₀ := H 12 4
  simpa [Nat.mul_succ,dh,dv] using plate_flags _ (ht a b) F ok _ _ _ _
    h₀.symm n₀.symm e₀.symm s₀.symm (unitV 4 0 (by decide) (by decide))
    (unitH 0 4 (by decide) (by decide)) (unitV 4 12 (by decide) (by decide))
    (unitH 12 4 (by decide) (by decide))

noncomputable def Mask (R C m : ℕ) (d : ℕ → ℕ → Fin 3) : Prop :=
  ∀ u v : ℕ, u < v → v < R * C → (adj m u v = true ↔
    ((v = u + 1 ∧ u % C + 1 < C) ∨ v = u + C ∨
      (v = u + C + 1 ∧ u % C + 1 < C ∧ d (u / C) (u % C) = 1) ∨
      (v + 1 = u + C ∧ 1 ≤ u % C ∧ d (u / C) (u % C - 1) = 2)))

private theorem grid_mask {r c m : ℕ} {d : ℕ → ℕ → Fin 3}
    (hr : 0 < r) (hc : 0 < c) (hm : Mask (r+1) (c+1) m d) :
    (∃ f, Good ((r+1)*(c+1)) m f) ↔ ∃ f, Grid r c (fun i j => (d i j).val) f := by
  let C := c+1
  have hC : 0 < C := by dsimp [C]; omega
  let pt (i j : ℕ) := C*i+j
  have row (i j : ℕ) (hj : j < C) : pt i j / C = i := by
    simp [pt, Nat.mul_add_div hC, Nat.div_eq_of_lt hj]
  have col (i j : ℕ) (hj : j < C) : pt i j % C = j := by simp [pt,Nat.mod_eq_of_lt hj]
  have lim (i j : ℕ) (hi : i ≤ r) (hj : j < C) : pt i j < (r+1)*(c+1) := by
    have hh := Nat.mul_le_mul_left C hi
    rw [Nat.succ_mul, Nat.mul_comm r]
    change C*i+j < C*r+C
    omega
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨fun i j => f (pt i j),?_⟩
    intro i j hi hj
    have h₀ : j < C := by dsimp [C]; omega
    have h₁ : j+1 < C := by dsimp [C]; omega
    have E (i j k l : ℕ) (hi : i ≤ r) (hj : j < C) (hk : k ≤ r) (hl : l < C)
        (hs : pt i j < pt k l)
        (h : (pt k l = pt i j+1 ∧ j+1<C) ∨ pt k l = pt i j+C ∨
          (pt k l = pt i j+C+1 ∧ j+1<C ∧ d i j = 1) ∨
          (pt k l+1 = pt i j+C ∧ 1 ≤ j ∧ d i (j-1) = 2)) : f (pt i j) ≠ f (pt k l) := by
      apply hf _ _ (lim _ _ hi hj) (lim _ _ hk hl)
      apply (hm _ _ hs (lim _ _ hk hl)).mpr
      change (_ ∧ pt i j % C+1 < C) ∨ _ ∨ (_ ∧ pt i j % C+1 < C ∧ d (pt i j/C) (pt i j % C) = 1) ∨
        (_ ∧ 1 ≤ pt i j % C ∧ d (pt i j/C) (pt i j % C - 1) = 2)
      simpa only [row _ _ hj,col _ _ hj] using h
    have hor (k : ℕ) (hk : k ≤ r) : f (pt k j) ≠ f (pt k (j+1)) :=
      E k j k (j+1) hk h₀ hk h₁ (by dsimp [pt]; omega) (Or.inl ⟨rfl,h₁⟩)
    have ver (l : ℕ) (hl : l < C) : f (pt i l) ≠ f (pt (i+1) l) :=
      E i l (i+1) l (by omega) hl hi hl (by simp only [pt,Nat.mul_succ]; omega)
        (Or.inr (Or.inl (by simp only [pt,Nat.mul_succ]; omega)))
    refine ⟨hor i (by omega),ver j h₀,hor (i+1) hi,ver (j+1) h₁,?_,?_⟩
    · intro hd
      exact E i j (i+1) (j+1) (by omega) h₀ hi h₁ (by simp only [pt,Nat.mul_succ]; omega)
        (Or.inr (Or.inr (Or.inl ⟨by simp only [pt,Nat.mul_succ]; omega,h₁,Fin.ext hd⟩)))
    · intro hd
      exact E i (j+1) (i+1) j (by omega) h₁ hi h₀ (by simp only [pt,Nat.mul_succ]; omega)
        (Or.inr (Or.inr (Or.inr ⟨by simp only [pt,Nat.mul_succ]; omega,by omega,Fin.ext hd⟩)))
  · rintro ⟨f,hf⟩
    obtain ⟨hor,ver⟩ := gridHV hr hc hf
    let g (u : ℕ) := f (u/C) (u % C)
    have sorted (u v : ℕ) (huv : u < v) (hv : v < (r+1)*C) (ha : adj m u v = true) : g u ≠ g v := by
      let i := u/C
      let j := u % C
      let k := v/C
      let l := v % C
      have hj : j < C := Nat.mod_lt _ hC
      have hl : l < C := Nat.mod_lt _ hC
      have hi : i < r+1 := (Nat.div_lt_iff_lt_mul hC).mpr (lt_trans huv hv)
      have hk : k < r+1 := (Nat.div_lt_iff_lt_mul hC).mpr hv
      have hu : u = pt i j := by dsimp [pt,i,j]; rw [Nat.add_comm,Nat.mod_add_div]
      have get (y x : ℕ) (hx : x < C) (e : v = pt y x) : k = y ∧ l = x := by
        dsimp [k,l]
        rw [e,row _ _ hx,col _ _ hx]
        exact ⟨rfl,rfl⟩
      have he := (hm u v huv hv).mp ha
      change (_ ∧ j+1 < C) ∨ v = u+C ∨ (v = u+C+1 ∧ j+1<C ∧ d i j = 1) ∨
        (v+1 = u+C ∧ 1≤j ∧ d i (j-1) = 2) at he
      change f i j ≠ f k l
      rcases he with ⟨he,hj'⟩ | he | ⟨he,hj',hd⟩ | ⟨he,hj',hd⟩
      · obtain ⟨e₁,e₂⟩ := get i (j+1) hj' (by rw [he,hu]; rfl)
        rw [e₁,e₂]
        exact hor _ _ hi hj'
      · obtain ⟨e₁,e₂⟩ := get (i+1) j hj (by rw [he,hu]; simp only [pt,Nat.mul_succ]; omega)
        rw [e₁,e₂]
        exact ver _ _ (by omega) hj
      · obtain ⟨e₁,e₂⟩ := get (i+1) (j+1) hj' (by rw [he,hu]; simp only [pt,Nat.mul_succ]; omega)
        rw [e₁,e₂]
        exact (hf i j (by omega) (by dsimp [C] at hj'; omega)).2.2.2.2.1 (congrArg Fin.val hd)
      · have hj'' : j-1<C := by omega
        obtain ⟨e₁,e₂⟩ := get (i+1) (j-1) hj'' (by rw [hu] at he; simp only [pt,Nat.mul_succ] at *; omega)
        rw [e₁,e₂]
        have h := (hf i (j-1) (by omega) (by dsimp [C] at hj; omega)).2.2.2.2.2 (congrArg Fin.val hd)
        rwa [show j-1+1=j by omega] at h
    refine ⟨g,?_⟩
    intro u v hu hv ha
    rcases lt_trichotomy u v with h | rfl | h
    · exact sorted _ _ h hv ha
    · simp [adj] at ha
    · apply Ne.symm (sorted _ _ h hu ?_)
      have he : (v != u) = (u != v) := bne_comm
      simpa only [adj,pairIdx,min_comm v u,max_comm v u,he] using ha

private theorem tile_lt (nv nc : ℕ) (var : ℕ → ℕ → ℕ) (neg : ℕ → ℕ → Bool) (a b : ℕ) :
    tile nv nc var neg a b < 13 := by
  unfold tile
  split_ifs <;> decide

private theorem reduceGrid {r c : ℕ} {t : ℕ → ℕ → ℕ} {d : ℕ → ℕ → Fin 3} {m : ℕ}
    (hr : 0 < r) (hc : 0 < c) (ht : ∀ a b, t a b < 13)
    (hd : ∀ i j : ℕ, i < 12*r → j < 12*c → (d i j).val = tiled t i j)
    (hm : Mask (12*r+1) (12*c+1) m d) :
    threeCol ((12*r+1)*(12*c+1)) m = true ↔ ∃ h v, Wired r c t h v := by
  rw [color_iff,grid_mask (by omega) (by omega) hm]
  have eqv (f : ℕ → ℕ → Fin 3) : Grid (12*r) (12*c) (fun i j => (d i j).val) f ↔
      Grid (12*r) (12*c) (tiled t) f := by
    constructor <;> intro h i j hi hj <;> have hh := h i j hi hj
    · rwa [←hd _ _ hi hj]
    · change Cell (d i j).val _ _ _ _
      rwa [hd _ _ hi hj]
  constructor
  · rintro ⟨f,hf⟩
    exact wired_of_grid hr hc ht ((eqv f).mp hf)
  · rintro ⟨h,v,hw⟩
    exact ⟨_,(eqv _).mpr (grid_of_wired ht hw)⟩

private theorem idx_eq {u v : ℕ} (h : u < v) : pairIdx u v = v.choose 2 + u := by
  simp [pairIdx, min_eq_left h.le, max_eq_right h.le, Nat.choose_two_right]

private theorem idx_lt {u v w : ℕ} (hu : u < v) (hv : v < w) : pairIdx u v < w.choose 2 := by
  rw [idx_eq hu]
  have h := Nat.choose_le_choose 2 (show v + 1 ≤ w by omega)
  rw [Nat.choose_succ_succ, Nat.choose_one_right] at h
  change v + v.choose 2 ≤ w.choose 2 at h
  omega

private theorem idx_inj {u v i j : ℕ} (hu : u < v) (hi : i < j)
    (h : pairIdx u v = pairIdx i j) : u = i ∧ v = j := by
  rcases lt_trichotomy v j with hl | rfl | hg
  · have hlt := idx_lt hu hl
    rw [h,idx_eq hi] at hlt
    omega
  · rw [idx_eq hu,idx_eq hi] at h
    exact ⟨by omega,rfl⟩
  · have hlt := idx_lt hi hg
    rw [←h,idx_eq hu] at hlt
    omega

private noncomputable def makeBits : List ℕ → ℕ
  | [] => 0
  | i :: rest => 2 ^ i ||| makeBits rest

private theorem bits_iff (l : List ℕ) (k : ℕ) : (makeBits l).testBit k = true ↔ k ∈ l := by
  induction l with
  | nil => simp [makeBits]
  | cons i l ih => simp only [makeBits, Nat.testBit_lor, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq, ih, List.mem_cons]; exact or_congr eq_comm Iff.rfl

noncomputable def edgeBits (n : ℕ) (e : ℕ → ℕ → Bool) : List ℕ :=
  (List.range n).flatMap fun v => ((List.range v).filter fun u => e u v).map fun u => pairIdx u v

noncomputable def graphMask (n : ℕ) (e : ℕ → ℕ → Bool) : ℕ := makeBits (edgeBits n e)

theorem graphMask_spec (n : ℕ) (e : ℕ → ℕ → Bool) (u v : ℕ) (hu : u < v) (hv : v < n) :
    adj (graphMask n e) u v = true ↔ e u v = true := by
  simp only [adj, Bool.and_eq_true, bne_iff_ne, graphMask,bits_iff,edgeBits,List.mem_flatMap,
    List.mem_map,List.mem_filter,List.mem_range]
  constructor
  · rintro ⟨_,j,_,i,⟨hi,he⟩,h⟩
    obtain ⟨rfl,rfl⟩ := idx_inj hi hu h
    exact he
  · intro he
    exact ⟨hu.ne,v,hv,u,⟨hu,he⟩,rfl⟩

noncomputable def gridEdge (C : ℕ) (d : ℕ → ℕ → Fin 3) (u v : ℕ) : Bool :=
  decide ((v = u + 1 ∧ u % C + 1 < C) ∨
    v = u + C ∨
    (v = u + C + 1 ∧ u % C + 1 < C ∧ d (u / C) (u % C) = 1) ∨
    (v + 1 = u + C ∧ 1 ≤ u % C ∧ d (u / C) (u % C - 1) = 2))

private theorem tile_val (t i j : ℕ) (hi : i < 12) (hj : j < 12) :
    pattern t i j < 3 := by
  have hx : ∀ a b : Fin 12, (X.getD a.val []).getD b.val 0 < 3 := by decide
  have hy : ∀ a b : Fin 12, (Y.getD a.val []).getD b.val 0 < 3 := by decide
  unfold pattern
  split_ifs <;> first | exact hx ⟨i,hi⟩ ⟨j,hj⟩ | exact hy ⟨i,hi⟩ ⟨j,hj⟩ | decide

noncomputable def names (f : CNF) : List ℕ := f.flatten.map Prod.fst

noncomputable def clauseAt (f : CNF) (q : ℕ) : Clause := f.getD q []

noncomputable def literalSlot (f : CNF) (q k : ℕ) : ℕ × Bool :=
  match (clauseAt f q)[k]? with
  | none => (0, false)
  | some (v,b) => ((names f).idxOf v + 1, !b)

noncomputable def helper (f : CNF) (q : ℕ) : ℕ := (names f).length + 1 + q

noncomputable def slot (f : CNF) (q k : ℕ) : ℕ × Bool :=
  let c := q / 2
  if q % 2 = 0 then
    if k = 2 then (helper f c, false) else literalSlot f c k
  else if k = 0 then (helper f c, true)
    else if k = 1 then literalSlot f c 2 else (0, false)

noncomputable def value (x : ℕ → Bool) (p : ℕ × Bool) := xor (x p.1) p.2

private theorem paired (f : CNF) (x : ℕ → Bool) :
    sat (2*f.length) (fun q k => (slot f q k).1) (fun q k => (slot f q k).2) x ↔
    ∀ q < f.length,
      nae (value x (literalSlot f q 0)) (value x (literalSlot f q 1)) (x (helper f q)) ∧
      nae (!(x (helper f q))) (value x (literalSlot f q 2)) (x 0) := by
  have even (q : ℕ) : (2*q) % 2 = 0 ∧ (2*q)/2=q := by omega
  have odd (q : ℕ) : (2*q+1) % 2 = 1 ∧ (2*q+1)/2=q := by omega
  unfold sat
  constructor
  · intro h q hq
    constructor
    · simpa [slot,(even q).1,(even q).2,value] using h (2*q) (by omega)
    · simpa [slot,(odd q).1,(odd q).2,value] using h (2*q+1) (by omega)
  · intro h i hi
    obtain hh := h (i/2) (by omega)
    rcases (show i % 2 = 0 ∨ i % 2 = 1 by omega) with he | ho
    · simpa [slot,he,value] using hh.1
    · simpa [slot,ho,value] using hh.2

private noncomputable def litValue (σ : Assignment) (c : Clause) (k : ℕ) :=
  ((getElem? c k).map (Literal.eval σ)).getD false

private theorem threeSlots (c : Clause) (h : c.length ≤ 3) (σ : Assignment) :
    Clause.eval σ c = true ↔ litValue σ c 0 = true ∨ litValue σ c 1 = true ∨
      litValue σ c 2 = true := by
  match c with
  | [] | [_] | [_,_] | [_,_,_] => simp [Clause.eval,litValue]
  | _::_::_::_::_ => simp at h; omega

private theorem mem_name {f : CNF} {q k : ℕ} (hq : q < f.length) {v : ℕ} {b : Bool}
    (h : (clauseAt f q)[k]? = some (v,b)) : v ∈ names f := by
  have hc : clauseAt f q ∈ f := by
    rw [clauseAt,List.getD_eq_getElem _ _ hq]
    exact List.getElem_mem _
  exact List.mem_map.mpr ⟨(v,b),List.mem_flatten.mpr ⟨_,hc,List.mem_of_getElem? h⟩,rfl⟩

private noncomputable def readAssignment (f : CNF) (x : ℕ → Bool) (v : ℕ) :=
  xor (x ((names f).idxOf v + 1)) (x 0)

private theorem literal_read (f : CNF) (x : ℕ → Bool) (q k : ℕ) :
    value x (literalSlot f q k) ≠ x 0 ↔
      litValue (readAssignment f x) (clauseAt f q) k = true := by
  unfold literalSlot litValue
  cases hl : (clauseAt f q)[k]? with
  | none => simp [value]
  | some l =>
    obtain ⟨v,b⟩ := l
    simp only [Option.map_some,Option.getD_some,value,Literal.eval,readAssignment]
    cases x ((names f).idxOf v + 1) <;> cases x 0 <;> cases b <;> decide

private noncomputable def extend (f : CNF) (σ : Assignment) (i : ℕ) : Bool :=
  if i = 0 then false else if i ≤ (names f).length then σ ((names f).getD (i-1) 0)
  else
    let c := clauseAt f (i - ((names f).length + 1))
    !(litValue σ c 0 || litValue σ c 1)

private theorem extend_lit (f : CNF) (σ : Assignment) (q k : ℕ) (hq : q < f.length) :
    value (extend f σ) (literalSlot f q k) = litValue σ (clauseAt f q) k := by
  unfold literalSlot litValue
  cases h : (clauseAt f q)[k]? with
  | none => simp [value,extend]
  | some l =>
    obtain ⟨v,b⟩ := l
    have hm := mem_name hq h
    have hi := List.idxOf_lt_length_of_mem hm
    simp only [Option.map_some,Option.getD_some,value,extend,Nat.succ_ne_zero,
      Nat.succ_le_iff,hi,↓reduceIte,Nat.add_sub_cancel,List.getD_eq_getElem _ _ hi,
      List.getElem_idxOf,Literal.eval]
    cases σ v <;> cases b <;> rfl

private theorem all_clauses (f : CNF) (σ : Assignment) :
    CNF.eval σ f = true ↔ ∀ q < f.length, Clause.eval σ (clauseAt f q) = true := by
  simp only [CNF.eval,List.all_eq_true,List.mem_iff_getElem]
  constructor
  · intro h q hq
    rw [clauseAt,List.getD_eq_getElem _ _ hq]
    exact h _ ⟨q,hq,rfl⟩
  · rintro h _ ⟨q,hq,rfl⟩
    simpa only [clauseAt,List.getD_eq_getElem _ _ hq] using h q hq

theorem clauses_iff (f : CNF) (hwidth : IsKCNF 3 f) :
    Satisfiable f ↔ ∃ x, sat (2*f.length)
      (fun q k => (slot f q k).1) (fun q k => (slot f q k).2) x := by
  have width (q : ℕ) (hq : q < f.length) : (clauseAt f q).length ≤ 3 := by
    rw [clauseAt,List.getD_eq_getElem _ _ hq]
    exact hwidth _ (List.getElem_mem _)
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨extend f σ,(paired f _).2 ?_⟩
    intro q hq
    rw [extend_lit _ _ _ _ hq,extend_lit _ _ _ _ hq,extend_lit _ _ _ _ hq]
    have ht : extend f σ (helper f q) =
        !(litValue σ (clauseAt f q) 0 || litValue σ (clauseAt f q) 1) := by
      simp [extend,helper,show ¬(names f).length+1+q ≤ (names f).length by omega]
    rw [ht,show extend f σ 0 = false by simp [extend]]
    obtain hh := (threeSlots _ (width q hq) σ).1 ((all_clauses _ _).1 hσ q hq)
    revert hh
    generalize litValue σ (clauseAt f q) 0 = a
    generalize litValue σ (clauseAt f q) 1 = b
    generalize litValue σ (clauseAt f q) 2 = c
    cases a <;> cases b <;> cases c <;> decide
  · rintro ⟨x,hx⟩
    refine ⟨readAssignment f x,(all_clauses _ _).2 ?_⟩
    intro q hq
    apply (threeSlots _ (width q hq) _).2
    have hh := (paired _ _).1 hx q hq
    simpa only [← literal_read] using (splitAux _ _ _ _).1 ⟨_,hh⟩

noncomputable def variableCount (f : CNF) := (names f).length + 1 + f.length

noncomputable def clauseCount (f : CNF) := 2 * f.length

private theorem slot_bound (f : CNF) (q k : ℕ) (hq : q < clauseCount f) :
    (slot f q k).1 < variableCount f := by
  have hq' : q / 2 < f.length := by unfold clauseCount at hq; omega
  have lit (j : ℕ) : (literalSlot f (q / 2) j).1 < variableCount f := by
    unfold literalSlot
    cases h : (clauseAt f (q / 2))[j]? with
    | none => unfold variableCount; dsimp; omega
    | some l =>
      obtain ⟨v,b⟩ := l
      have := List.idxOf_lt_length_of_mem (mem_name hq' h)
      unfold variableCount
      dsimp
      omega
  unfold slot
  dsimp only
  split_ifs <;> first | apply lit | dsimp [helper,variableCount]; omega

noncomputable def formulaTile (f : CNF) :=
  tile (variableCount f) (clauseCount f) (fun q k => (slot f q k).1) (fun q k => (slot f q k).2)

noncomputable def tileRows (f : CNF) := 2 * variableCount f + 3

noncomputable def tileCols (f : CNF) := variableCount f + 4 * clauseCount f

noncomputable def rows (f : CNF) := 12 * tileRows f + 1

noncomputable def cols (f : CNF) := 12 * tileCols f + 1

noncomputable def diagonal (f : CNF) (i j : ℕ) : Fin 3 :=
  ⟨tiled (formulaTile f) i j,
    tile_val _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))⟩

noncomputable def mask (f : CNF) := graphMask (rows f * cols f) (gridEdge (cols f) (diagonal f))

theorem mask_spec (f : CNF) : Mask (rows f) (cols f) (mask f) (diagonal f) := by
  intro u v hu hv
  exact (graphMask_spec _ _ u v hu hv).trans (by simp only [gridEdge, decide_eq_true_eq])

theorem formula_grid (f : CNF) (hwidth : IsKCNF 3 f) :
    threeCol (rows f * cols f) (mask f) = true ↔ Satisfiable f := by
  have hr : 0 < tileRows f := by unfold tileRows; omega
  have hc : 0 < tileCols f := by unfold tileCols variableCount; omega
  change threeCol ((12*tileRows f+1)*(12*tileCols f+1)) _ = true ↔ _
  rw [reduceGrid (r := tileRows f) (c := tileCols f) (t := formulaTile f) (d := diagonal f)
    hr hc (tile_lt _ _ _ _) (fun _ _ _ _ => rfl) (mask_spec f),clauses_iff f hwidth]
  constructor
  · rintro ⟨h,v,hw⟩
    exact sat_of_wire _ _ _ _ (fun q k hq _ => slot_bound f q k hq) h v hw
  · rintro ⟨x,hx⟩
    exact wire_of_sat _ _ _ _ x hx

namespace Split

open PEqualNP.Search

noncomputable def X (i : ℕ) : ℕ := 2 * i + 1

noncomputable def Y (m : ℕ) : ℕ := 2 ^ (m + 1)

noncomputable def chain (m : ℕ) : Clause → CNF
  | [] => [[(Y m, false)], [(Y (m + 1), true)]]
  | l :: c => [(Y m, false), (X l.1, l.2), (Y (m + 1), true)] :: chain (m + 1) c

noncomputable def splitFrom (m : ℕ) : CNF → CNF
  | [] => []
  | c :: φ => chain m c ++ splitFrom (m + c.length + 1) φ

noncomputable def split (φ : CNF) : CNF := [(Y 0, true)] :: splitFrom 0 φ

theorem isKCNF_chain (m : ℕ) (c : Clause) : IsKCNF 3 (chain m c) := by
  induction c generalizing m with
  | nil =>
    intro d hd
    simp only [chain, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> simp
  | cons l c ih =>
    intro d hd
    simp only [chain, List.mem_cons] at hd
    rcases hd with rfl | hd
    · simp
    · exact ih _ d hd

theorem isKCNF_splitFrom (m : ℕ) (φ : CNF) : IsKCNF 3 (splitFrom m φ) := by
  induction φ generalizing m with
  | nil => intro d hd; simp [splitFrom] at hd
  | cons c φ ih =>
    intro d hd
    simp only [splitFrom, List.mem_append] at hd
    rcases hd with hd | hd
    · exact isKCNF_chain _ _ d hd
    · exact ih _ d hd

theorem isKCNF_split (φ : CNF) : IsKCNF 3 (split φ) := by
  intro d hd
  simp only [split, List.mem_cons] at hd
  rcases hd with rfl | hd
  · simp
  · exact isKCNF_splitFrom _ _ d hd

theorem eval_append (σ : Assignment) (φ ψ : CNF) :
    CNF.eval σ (φ ++ ψ) = (CNF.eval σ φ && CNF.eval σ ψ) := by
  simp [CNF.eval]

theorem eval_cons (σ : Assignment) (c : Clause) (φ : CNF) :
    CNF.eval σ (c :: φ) = (Clause.eval σ c && CNF.eval σ φ) := by
  simp [CNF.eval]

theorem ceval_cons (σ : Assignment) (l : Literal) (c : Clause) :
    Clause.eval σ (l :: c) = (Literal.eval σ l || Clause.eval σ c) := by
  simp [Clause.eval]

theorem chain_end (τ : Assignment) (c : Clause) : ∀ m : ℕ,
    CNF.eval τ (chain m c) = true → τ (Y (m + c.length + 1)) = true := by
  induction c with
  | nil =>
    intro m h
    simp only [chain, CNF.eval, Clause.eval, Literal.eval, List.all_cons, List.any_cons,
      List.any_nil, List.all_nil, Bool.or_false, Bool.and_true, Bool.and_eq_true,
      beq_iff_eq] at h
    simpa using h.2
  | cons l c ih =>
    intro m h
    rw [chain, eval_cons, Bool.and_eq_true] at h
    rw [show m + (l :: c).length + 1 = (m + 1) + c.length + 1 by
      simp only [List.length_cons]; omega]
    exact ih (m + 1) h.2

theorem chain_sound (τ : Assignment) (c : Clause) : ∀ m : ℕ,
    CNF.eval τ (chain m c) = true → τ (Y m) = true →
      Clause.eval (fun i => τ (X i)) c = true := by
  induction c with
  | nil =>
    intro m h hm
    simp [chain, CNF.eval, Clause.eval, Literal.eval, hm] at h
  | cons l c ih =>
    intro m h hm
    rw [chain, eval_cons, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    rw [ceval_cons]
    by_cases hl : τ (X l.1) = l.2
    · simp [Literal.eval, hl]
    · have hy : τ (Y (m + 1)) = true := by
        simpa [Clause.eval, Literal.eval, hm, hl] using h1
      simp [ih (m + 1) h2 hy]

theorem splitFrom_sound (τ : Assignment) (φ : CNF) : ∀ m : ℕ,
    CNF.eval τ (splitFrom m φ) = true → τ (Y m) = true →
      CNF.eval (fun i => τ (X i)) φ = true := by
  induction φ with
  | nil => intro m _ _; rfl
  | cons c φ ih =>
    intro m h hm
    rw [splitFrom, eval_append, Bool.and_eq_true] at h
    rw [eval_cons, chain_sound τ c m h.1 hm, ih _ h.2 (chain_end τ c m h.1)]
    rfl

noncomputable def mk (σ : Assignment) (t : ℕ → Bool) : Assignment :=
  fun v => if v % 2 = 1 then σ (v / 2) else t (Nat.log 2 v - 1)

theorem mk_X (σ : Assignment) (t : ℕ → Bool) (i : ℕ) : mk σ t (X i) = σ i := by
  have h1 : (2 * i + 1) % 2 = 1 := by omega
  have h2 : (2 * i + 1) / 2 = i := by omega
  simp [mk, X, h1, h2]

theorem mk_Y (σ : Assignment) (t : ℕ → Bool) (m : ℕ) : mk σ t (Y m) = t m := by
  have h1 : 2 ^ (m + 1) % 2 = 0 := by rw [pow_succ]; exact Nat.mul_mod_left _ _
  have h2 : Nat.log 2 (2 ^ (m + 1)) = m + 1 := Nat.log_pow (by decide) _
  simp [mk, Y, h1, h2]

noncomputable def cv (σ : Assignment) : Clause → ℕ → Bool
  | _, 0 => true
  | [], _ + 1 => false
  | l :: c, j + 1 => !Literal.eval σ l && cv σ c j

noncomputable def tv (σ : Assignment) : CNF → ℕ → Bool
  | [], _ => true
  | c :: φ, j => if j ≤ c.length then cv σ c j else tv σ φ (j - c.length - 1)

theorem cv_zero (σ : Assignment) (c : Clause) : cv σ c 0 = true := by
  cases c <;> rfl

theorem tv_zero (σ : Assignment) (φ : CNF) : tv σ φ 0 = true := by
  cases φ with
  | nil => rfl
  | cons c φ => simp [tv, cv_zero]

theorem chain_complete (σ : Assignment) (c : Clause) : ∀ (m : ℕ) (t : ℕ → Bool) (a : Bool),
    (∀ j ≤ c.length, t (m + j) = (a && cv σ c j)) → t (m + c.length + 1) = true →
    (a = true → Clause.eval σ c = true) → CNF.eval (mk σ t) (chain m c) = true := by
  induction c with
  | nil =>
    intro m t a ht hend ha
    have h0 := ht 0 (le_refl _)
    have ha' : a = false := by
      cases a
      · rfl
      · simpa [Clause.eval] using ha rfl
    rw [ha'] at h0
    simp only [Nat.add_zero, Bool.false_and] at h0
    simp only [List.length_nil, Nat.add_zero] at hend
    simp [chain, CNF.eval, Clause.eval, Literal.eval, mk_Y, h0, hend]
  | cons l c ih =>
    intro m t a ht hend ha
    have h0 := ht 0 (Nat.zero_le _)
    simp only [Nat.add_zero, cv, Bool.and_true] at h0
    have h1 := ht 1 (by simp)
    simp only [cv, cv_zero, Bool.and_true] at h1
    rw [chain, eval_cons, Bool.and_eq_true]
    constructor
    · simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Literal.eval, mk_Y,
        mk_X, h0, h1]
      cases a <;> cases hl : (σ l.1 == l.2) <;> simp
    · refine ih (m + 1) t (a && !Literal.eval σ l) ?_ ?_ ?_
      · intro j hj
        have := ht (j + 1) (by simpa using hj)
        rw [show m + 1 + j = m + (j + 1) by omega, this, cv, Bool.and_assoc]
      · rw [show m + 1 + c.length + 1 = m + (l :: c).length + 1 by
          simp only [List.length_cons]; omega]
        exact hend
      · intro h
        rw [Bool.and_eq_true] at h
        have := ha h.1
        rw [ceval_cons] at this
        cases hl : Literal.eval σ l
        · simpa [hl] using this
        · simp [hl] at h

theorem splitFrom_complete (σ : Assignment) (φ : CNF) : ∀ (m : ℕ) (t : ℕ → Bool),
    (∀ j, t (m + j) = tv σ φ j) → CNF.eval σ φ = true →
      CNF.eval (mk σ t) (splitFrom m φ) = true := by
  induction φ with
  | nil => intro m t _ _; rfl
  | cons c φ ih =>
    intro m t ht h
    rw [eval_cons, Bool.and_eq_true] at h
    rw [splitFrom, eval_append, Bool.and_eq_true]
    constructor
    · refine chain_complete σ c m t true ?_ ?_ (fun _ => h.1)
      · intro j hj
        rw [ht j, tv]
        simp only [hj, ↓reduceIte, Bool.true_and]
      · have e : ¬ c.length + 1 ≤ c.length := by omega
        rw [show m + c.length + 1 = m + (c.length + 1) by omega, ht, tv]
        simp only [e, ↓reduceIte]
        rw [show c.length + 1 - c.length - 1 = 0 by omega, tv_zero]
    · refine ih _ t ?_ h.2
      intro j
      have e : ¬ c.length + 1 + j ≤ c.length := by omega
      rw [show m + c.length + 1 + j = m + (c.length + 1 + j) by omega, ht, tv]
      simp only [e, ↓reduceIte]
      rw [show c.length + 1 + j - c.length - 1 = j by omega]

theorem satisfiable_split (φ : CNF) : Satisfiable (split φ) ↔ Satisfiable φ := by
  constructor
  · rintro ⟨τ, h⟩
    rw [split, eval_cons, Bool.and_eq_true] at h
    refine ⟨fun i => τ (X i), splitFrom_sound τ φ 0 h.2 ?_⟩
    simpa [Clause.eval, Literal.eval] using h.1
  · rintro ⟨σ, h⟩
    refine ⟨mk σ (tv σ φ), ?_⟩
    rw [split, eval_cons, Bool.and_eq_true]
    refine ⟨?_, splitFrom_complete σ φ 0 _ (fun j => by rw [Nat.zero_add]) h⟩
    simp [Clause.eval, Literal.eval, mk_Y, tv_zero]

end Split

noncomputable def items (f : CNF) := f.flatten.length + f.length

end ClauseGrid



namespace Machines

open Library

section
open Turing

theorem iterate_none {σ : Type} (f : σ → Option σ) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

theorem simulate {σ τ : Type} (f : σ → Option σ) (g : τ → Option τ) (emb : σ → τ)
    (h : ∀ c c', f c = some c' → g (emb c) = some (emb c')) :
    ∀ (n : ℕ) (a b : σ), (flip bind f)^[n] (some a) = some b →
      (flip bind g)^[n] (some (emb a)) = some (emb b) := by
  intro n
  induction n with
  | zero =>
    intro a b hab
    have : a = b := Option.some.inj hab
    rw [this]; rfl
  | succ n ih =>
    intro a b hab
    rw [Function.iterate_succ_apply] at hab ⊢
    cases hfa : f a with
    | none =>
      have e : flip bind f (some a) = none := hfa
      rw [e, iterate_none] at hab
      exact absurd hab (by simp)
    | some c =>
      have e : flip bind f (some a) = some c := hfa
      have e' : flip bind g (some (emb a)) = some (emb c) := h a c hfa
      rw [e] at hab
      rw [e']
      exact ih c b hab

section pushes

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

noncomputable def pushes : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => pushes q + 1
  | .peek _ _ q => pushes q
  | .pop _ _ q => pushes q
  | .load _ q => pushes q
  | .branch _ q₁ q₂ => max (pushes q₁) (pushes q₂)
  | .goto _ => 0
  | .halt => 0

theorem stepAux_length (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + pushes q := by
  induction q generalizing v S with
  | push k' f q ih =>
    simp only [TM2.stepAux, pushes]
    refine (ih _ _).trans ?_
    by_cases h : k = k'
    · subst h
      rw [Function.update_self, List.length_cons]; omega
    · rw [Function.update_of_ne h]; omega
  | peek k' f q ih => exact ih _ _
  | pop k' f q ih =>
    simp only [TM2.stepAux, pushes]
    refine (ih _ _).trans ?_
    by_cases h : k = k'
    · subst h
      rw [Function.update_self, List.length_tail]; omega
    · rw [Function.update_of_ne h]
  | load a q ih => exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, pushes]
    cases f v
    · exact (ih₂ v S).trans (by have := le_max_right (pushes q₁) (pushes q₂); omega)
    · exact (ih₁ v S).trans (by have := le_max_left (pushes q₁) (pushes q₂); omega)
  | goto f => simp [TM2.stepAux, pushes]
  | halt => simp [TM2.stepAux, pushes]

end pushes

noncomputable def maxPush (tm : FinTM2) : ℕ :=
  (@Finset.univ tm.Λ tm.ΛFin).sup fun l => pushes (tm.m l)

theorem step_length (tm : FinTM2) (c c' : TM2.Cfg tm.Γ tm.Λ tm.σ)
    (h : TM2.step tm.m c = some c') (k : tm.K) :
    (c'.stk k).length ≤ (c.stk k).length + maxPush tm := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => simp [TM2.step] at h
  | some l =>
    simp only [TM2.step, Option.some.injEq] at h
    subst h
    refine (stepAux_length _ _ _ _).trans ?_
    have : pushes (tm.m l) ≤ maxPush tm :=
      Finset.le_sup (f := fun l => pushes (tm.m l)) (@Finset.mem_univ tm.Λ tm.ΛFin l)
    simpa using this

theorem run_length (tm : FinTM2) (k : tm.K) :
    ∀ (n : ℕ) (a b : TM2.Cfg tm.Γ tm.Λ tm.σ),
      (flip bind (TM2.step tm.m))^[n] (some a) = some b →
      (b.stk k).length ≤ (a.stk k).length + maxPush tm * n := by
  intro n
  induction n with
  | zero =>
    intro a b hab
    have : a = b := Option.some.inj hab
    rw [this]; simp
  | succ n ih =>
    intro a b hab
    rw [Function.iterate_succ_apply] at hab
    cases hfa : TM2.step tm.m a with
    | none =>
      have e : flip bind (TM2.step tm.m) (some a) = none := hfa
      rw [e, iterate_none] at hab
      exact absurd hab (by simp)
    | some c =>
      have e : flip bind (TM2.step tm.m) (some a) = some c := hfa
      rw [e] at hab
      have h1 := ih c b hab
      have h2 := step_length tm a c hfa k
      rw [Nat.mul_succ]; omega

theorem initList_eq (tm : FinTM2) (s : List (tm.Γ tm.k₀)) :
    initList tm s =
      (⟨some tm.main, tm.initialState, Function.update (fun _ => []) tm.k₀ s⟩ :
        TM2.Cfg tm.Γ tm.Λ tm.σ) := by
  unfold initList
  congr 1
  funext k
  by_cases h : k = tm.k₀
  · subst h; simp
  · simp [h]

theorem haltList_eq (tm : FinTM2) (s : List (tm.Γ tm.k₁)) :
    haltList tm s =
      (⟨none, tm.initialState, Function.update (fun _ => []) tm.k₁ s⟩ :
        TM2.Cfg tm.Γ tm.Λ tm.σ) := by
  unfold haltList
  congr 1
  funext k
  by_cases h : k = tm.k₁
  · subst h; simp
  · simp [h]

theorem eval_mono (p : Polynomial ℕ) {x y : ℕ} (h : x ≤ y) : p.eval x ≤ p.eval y := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval_add, Polynomial.eval_add]; exact add_le_add hp hq
  | monomial d c =>
    rw [Polynomial.eval_monomial, Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
end

section
open Turing

section update

variable {ι : Type} [DecidableEq ι] {β : ι → Type}

theorem update3_fst (E : ∀ i, β i) {a b c : ι} (hab : a ≠ b) (hac : a ≠ c)
    (x x' : β a) (y : β b) (z : β c) :
    Function.update (Function.update (Function.update (Function.update E a x) b y) c z) a x' =
      Function.update (Function.update (Function.update E a x') b y) c z := by
  rw [Function.update_comm hac.symm, Function.update_comm hab.symm, Function.update_idem]

theorem update3_snd (E : ∀ i, β i) {a b c : ι} (hbc : b ≠ c)
    (x : β a) (y y' : β b) (z : β c) :
    Function.update (Function.update (Function.update (Function.update E a x) b y) c z) b y' =
      Function.update (Function.update (Function.update E a x) b y') c z := by
  rw [Function.update_comm hbc.symm, Function.update_idem]

end update

variable (M1 M2 : FinTM2)

noncomputable abbrev CK : Type := Option (M1.K ⊕ M2.K)

noncomputable abbrev CΓ : CK M1 M2 → Type
  | none => M2.Γ M2.k₀
  | some (Sum.inl k) => M1.Γ k
  | some (Sum.inr k) => M2.Γ k

noncomputable abbrev CΛ : Type := M1.Λ ⊕ M2.Λ ⊕ Bool

noncomputable abbrev Cσ : Type := M1.σ × M2.σ × Option (M2.Γ M2.k₀)

variable {M1 M2}

noncomputable def tr1 : TM2.Stmt M1.Γ M1.Λ M1.σ → TM2.Stmt (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
  | .push k f q => .push (some (Sum.inl k)) (fun s => f s.1) (tr1 q)
  | .peek k f q => .peek (some (Sum.inl k)) (fun s o => (f s.1 o, s.2)) (tr1 q)
  | .pop k f q => .pop (some (Sum.inl k)) (fun s o => (f s.1 o, s.2)) (tr1 q)
  | .load a q => .load (fun s => (a s.1, s.2)) (tr1 q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (tr1 q₁) (tr1 q₂)
  | .goto f => .goto (fun s => Sum.inl (f s.1))
  | .halt => .goto (fun _ => Sum.inr (Sum.inr false))

noncomputable def tr2 : TM2.Stmt M2.Γ M2.Λ M2.σ → TM2.Stmt (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
  | .push k f q => .push (some (Sum.inr k)) (fun s => f s.2.1) (tr2 q)
  | .peek k f q => .peek (some (Sum.inr k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (tr2 q)
  | .pop k f q => .pop (some (Sum.inr k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (tr2 q)
  | .load a q => .load (fun s => (s.1, a s.2.1, s.2.2)) (tr2 q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.1) (tr2 q₁) (tr2 q₂)
  | .goto f => .goto (fun s => Sum.inr (Sum.inl (f s.2.1)))
  | .halt => .halt

variable (M1 M2)

noncomputable def tA (φ : M1.Γ M1.k₁ → M2.Γ M2.k₀) :
    Option (M2.Γ M2.k₀) → TM2.Stmt (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
  | none => .goto (fun _ => Sum.inr (Sum.inl M2.main))
  | some d =>
    .pop (some (Sum.inl M1.k₁)) (fun s o => (s.1, s.2.1, o.map φ))
      (.branch (fun s => s.2.2.isSome)
        (.push none (fun s => s.2.2.getD d) (.goto fun _ => Sum.inr (Sum.inr false)))
        (.goto fun _ => Sum.inr (Sum.inr true)))

noncomputable def tB : Option (M2.Γ M2.k₀) → TM2.Stmt (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
  | none => .goto (fun _ => Sum.inr (Sum.inl M2.main))
  | some d =>
    .pop none (fun s o => (s.1, s.2.1, o))
      (.branch (fun s => s.2.2.isSome)
        (.push (some (Sum.inr M2.k₀)) (fun s => s.2.2.getD d)
          (.goto fun _ => Sum.inr (Sum.inr true)))
        (.goto fun _ => Sum.inr (Sum.inl M2.main)))

noncomputable def prog (φ : M1.Γ M1.k₁ → M2.Γ M2.k₀) (d : Option (M2.Γ M2.k₀)) :
    CΛ M1 M2 → TM2.Stmt (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
  | Sum.inl l => tr1 (M1.m l)
  | Sum.inr (Sum.inl l) => tr2 (M2.m l)
  | Sum.inr (Sum.inr false) => tA M1 M2 φ d
  | Sum.inr (Sum.inr true) => tB M1 M2 d

noncomputable def comp (φ : M1.Γ M1.k₁ → M2.Γ M2.k₀) (d : Option (M2.Γ M2.k₀)) : FinTM2 :=
  haveI := M1.kFin
  haveI := M2.kFin
  haveI := M1.ΛFin
  haveI := M2.ΛFin
  haveI := M1.σFin
  haveI := M2.σFin
  haveI := M2.Γk₀Fin
  { K := CK M1 M2
    k₀ := some (Sum.inl M1.k₀)
    k₁ := some (Sum.inr M2.k₁)
    Γ := CΓ M1 M2
    Λ := CΛ M1 M2
    main := Sum.inl M1.main
    σ := Cσ M1 M2
    initialState := (M1.initialState, M2.initialState, none)
    Γk₀Fin := M1.Γk₀Fin
    m := prog M1 M2 φ d }

variable {M1 M2}

noncomputable def embStk1 (S : ∀ k, List (M1.Γ k)) : ∀ k, List (CΓ M1 M2 k)
  | none => []
  | some (Sum.inl k) => S k
  | some (Sum.inr _) => []

noncomputable def embStk2 (S : ∀ k, List (M2.Γ k)) : ∀ k, List (CΓ M1 M2 k)
  | none => []
  | some (Sum.inl _) => []
  | some (Sum.inr k) => S k

theorem embStk1_update (S : ∀ k, List (M1.Γ k)) (k : M1.K) (x : List (M1.Γ k)) :
    (embStk1 (Function.update S k x) : ∀ k, List (CΓ M1 M2 k)) =
      Function.update (embStk1 S) (some (Sum.inl k)) x := by
  funext j
  rcases j with _ | j | j
  · rw [Function.update_of_ne (by simp)]; rfl
  · by_cases h : j = k
    · subst h
      rw [Function.update_self]
      show Function.update S j x j = x
      rw [Function.update_self]
    · rw [Function.update_of_ne (by simpa using h)]
      show Function.update S k x j = S j
      rw [Function.update_of_ne h]
  · rw [Function.update_of_ne (by simp)]; rfl

theorem embStk2_update (S : ∀ k, List (M2.Γ k)) (k : M2.K) (x : List (M2.Γ k)) :
    (embStk2 (Function.update S k x) : ∀ k, List (CΓ M1 M2 k)) =
      Function.update (embStk2 S) (some (Sum.inr k)) x := by
  funext j
  rcases j with _ | j | j
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · by_cases h : j = k
    · subst h
      rw [Function.update_self]
      show Function.update S j x j = x
      rw [Function.update_self]
    · rw [Function.update_of_ne (by simpa using h)]
      show Function.update S k x j = S j
      rw [Function.update_of_ne h]

theorem embStk1_nil :
    (embStk1 (fun _ => []) : ∀ k, List (CΓ M1 M2 k)) = fun _ => [] := by
  funext j; rcases j with _ | j | j <;> rfl

theorem embStk2_nil :
    (embStk2 (fun _ => []) : ∀ k, List (CΓ M1 M2 k)) = fun _ => [] := by
  funext j; rcases j with _ | j | j <;> rfl

noncomputable def emb1 (w : M2.σ × Option (M2.Γ M2.k₀)) (c : TM2.Cfg M1.Γ M1.Λ M1.σ) :
    TM2.Cfg (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2) :=
  ⟨some (c.l.elim (Sum.inr (Sum.inr false)) Sum.inl), (c.var, w), embStk1 c.stk⟩

noncomputable def emb2 (u : M1.σ) (b : Option (M2.Γ M2.k₀)) (c : TM2.Cfg M2.Γ M2.Λ M2.σ) :
    TM2.Cfg (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2) :=
  ⟨c.l.map (fun l => Sum.inr (Sum.inl l)), (u, c.var, b), embStk2 c.stk⟩

theorem sim1 (w : M2.σ × Option (M2.Γ M2.k₀)) (q : TM2.Stmt M1.Γ M1.Λ M1.σ) (v : M1.σ)
    (S : ∀ k, List (M1.Γ k)) :
    TM2.stepAux (tr1 q) ((v, w) : Cσ M1 M2) (embStk1 S) = emb1 w (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    have := ih v (Function.update S k (f v :: S k))
    rw [embStk1_update] at this
    exact this
  | peek k f q ih => exact ih _ _
  | pop k f q ih =>
    have := ih (f v (S k).head?) (Function.update S k (S k).tail)
    rw [embStk1_update] at this
    exact this
  | load a q ih => exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [tr1, TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f => rfl
  | halt => rfl

theorem sim2 (u : M1.σ) (b : Option (M2.Γ M2.k₀)) (q : TM2.Stmt M2.Γ M2.Λ M2.σ) (v : M2.σ)
    (S : ∀ k, List (M2.Γ k)) :
    TM2.stepAux (tr2 q) ((u, v, b) : Cσ M1 M2) (embStk2 S) = emb2 u b (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    have := ih v (Function.update S k (f v :: S k))
    rw [embStk2_update] at this
    exact this
  | peek k f q ih => exact ih _ _
  | pop k f q ih =>
    have := ih (f v (S k).head?) (Function.update S k (S k).tail)
    rw [embStk2_update] at this
    exact this
  | load a q ih => exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [tr2, TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f => rfl
  | halt => rfl

variable (φ : M1.Γ M1.k₁ → M2.Γ M2.k₀) (d : Option (M2.Γ M2.k₀))

theorem step1 (w : M2.σ × Option (M2.Γ M2.k₀)) (c c' : TM2.Cfg M1.Γ M1.Λ M1.σ)
    (h : TM2.step M1.m c = some c') :
    TM2.step (prog M1 M2 φ d) (emb1 w c) = some (emb1 w c') := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => simp [TM2.step] at h
  | some l =>
    simp only [TM2.step, Option.some.injEq] at h
    subst h
    exact congrArg some (sim1 w (M1.m l) v S)

theorem step2 (u : M1.σ) (b : Option (M2.Γ M2.k₀)) (c c' : TM2.Cfg M2.Γ M2.Λ M2.σ)
    (h : TM2.step M2.m c = some c') :
    TM2.step (prog M1 M2 φ d) (emb2 u b c) = some (emb2 u b c') := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => simp [TM2.step] at h
  | some l =>
    simp only [TM2.step, Option.some.injEq] at h
    subst h
    exact congrArg some (sim2 u b (M2.m l) v S)

noncomputable def st (l : List (M1.Γ M1.k₁)) (t u : List (M2.Γ M2.k₀)) : ∀ k, List (CΓ M1 M2 k) :=
  Function.update (Function.update (Function.update (fun _ => [])
    (some (Sum.inl M1.k₁)) l) none t) (some (Sum.inr M2.k₀)) u

theorem st_fst (l : List (M1.Γ M1.k₁)) (t u : List (M2.Γ M2.k₀)) :
    (st l t u : ∀ k, List (CΓ M1 M2 k)) (some (Sum.inl M1.k₁)) = l := by
  unfold st
  rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp), Function.update_self]

theorem st_snd (l : List (M1.Γ M1.k₁)) (t u : List (M2.Γ M2.k₀)) :
    (st l t u : ∀ k, List (CΓ M1 M2 k)) none = t := by
  unfold st
  rw [Function.update_of_ne (by simp), Function.update_self]

theorem st_thd (l : List (M1.Γ M1.k₁)) (t u : List (M2.Γ M2.k₀)) :
    (st l t u : ∀ k, List (CΓ M1 M2 k)) (some (Sum.inr M2.k₀)) = u := by
  unfold st
  rw [Function.update_self]

theorem st_set_fst (l l' : List (M1.Γ M1.k₁)) (t u : List (M2.Γ M2.k₀)) :
    Function.update (st l t u : ∀ k, List (CΓ M1 M2 k)) (some (Sum.inl M1.k₁)) l' = st l' t u :=
  update3_fst _ (by simp) (by simp) _ _ _ _

theorem st_set_snd (l : List (M1.Γ M1.k₁)) (t t' u : List (M2.Γ M2.k₀)) :
    Function.update (st l t u : ∀ k, List (CΓ M1 M2 k)) none t' = st l t' u :=
  update3_snd _ (by simp) _ _ _ _

theorem st_set_thd (l : List (M1.Γ M1.k₁)) (t u u' : List (M2.Γ M2.k₀)) :
    Function.update (st l t u : ∀ k, List (CΓ M1 M2 k)) (some (Sum.inr M2.k₀)) u' = st l t u' :=
  Function.update_idem _ _ _

theorem st_start (l : List (M1.Γ M1.k₁)) :
    (st l [] [] : ∀ k, List (CΓ M1 M2 k)) =
      Function.update (fun _ => [] : ∀ k, List (CΓ M1 M2 k)) (some (Sum.inl M1.k₁)) l := by
  unfold st
  rw [Function.update_eq_self_iff.mpr, Function.update_eq_self_iff.mpr]
  · rw [Function.update_of_ne (by simp)]
  · rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp)]

theorem st_end (u : List (M2.Γ M2.k₀)) :
    (st [] [] u : ∀ k, List (CΓ M1 M2 k)) =
      Function.update (fun _ => [] : ∀ k, List (CΓ M1 M2 k)) (some (Sum.inr M2.k₀)) u := by
  unfold st
  congr 1
  rw [Function.update_eq_self_iff.mpr, Function.update_eq_self_iff.mpr]
  · rfl
  · rw [Function.update_of_ne (by simp)]
end

section
open Turing

variable {M1 M2 : FinTM2} (φ : M1.Γ M1.k₁ → M2.Γ M2.k₀)

noncomputable abbrev CCfg (M1 M2 : FinTM2) : Type := TM2.Cfg (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)

theorem stepA_cons (dd : M2.Γ M2.k₀) (v1 : M1.σ) (v2 : M2.σ) (b : Option (M2.Γ M2.k₀))
    (x : M1.Γ M1.k₁) (l : List (M1.Γ M1.k₁)) (t u : List (M2.Γ M2.k₀)) :
    TM2.step (prog M1 M2 φ (some dd))
        (⟨some (Sum.inr (Sum.inr false)), (v1, v2, b), st (x :: l) t u⟩ : CCfg M1 M2) =
      some ⟨some (Sum.inr (Sum.inr false)), (v1, v2, some (φ x)), st l (φ x :: t) u⟩ := by
  simp only [TM2.step, prog, tA, TM2.stepAux]
  rw [st_fst]
  simp only [List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some, Bool.cond_true,
    Option.getD_some]
  rw [st_set_fst, st_snd, st_set_snd]

theorem stepA_nil (dd : M2.Γ M2.k₀) (v1 : M1.σ) (v2 : M2.σ) (b : Option (M2.Γ M2.k₀))
    (t u : List (M2.Γ M2.k₀)) :
    TM2.step (prog M1 M2 φ (some dd))
        (⟨some (Sum.inr (Sum.inr false)), (v1, v2, b), st [] t u⟩ : CCfg M1 M2) =
      some ⟨some (Sum.inr (Sum.inr true)), (v1, v2, none), st [] t u⟩ := by
  simp only [TM2.step, prog, tA, TM2.stepAux]
  rw [st_fst]
  simp only [List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, Bool.cond_false]
  rw [st_set_fst]

theorem stepB_cons (dd : M2.Γ M2.k₀) (v1 : M1.σ) (v2 : M2.σ) (b : Option (M2.Γ M2.k₀))
    (x : M2.Γ M2.k₀) (t u : List (M2.Γ M2.k₀)) :
    TM2.step (prog M1 M2 φ (some dd))
        (⟨some (Sum.inr (Sum.inr true)), (v1, v2, b), st [] (x :: t) u⟩ : CCfg M1 M2) =
      some ⟨some (Sum.inr (Sum.inr true)), (v1, v2, some x), st [] t (x :: u)⟩ := by
  simp only [TM2.step, prog, tB, TM2.stepAux]
  rw [st_snd]
  simp only [List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some]
  rw [st_set_snd, st_thd, st_set_thd]

theorem stepB_nil (dd : M2.Γ M2.k₀) (v1 : M1.σ) (v2 : M2.σ) (b : Option (M2.Γ M2.k₀))
    (u : List (M2.Γ M2.k₀)) :
    TM2.step (prog M1 M2 φ (some dd))
        (⟨some (Sum.inr (Sum.inr true)), (v1, v2, b), st [] [] u⟩ : CCfg M1 M2) =
      some ⟨some (Sum.inr (Sum.inl M2.main)), (v1, v2, none), st [] [] u⟩ := by
  simp only [TM2.step, prog, tB, TM2.stepAux]
  rw [st_snd]
  simp only [List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false]
  rw [st_set_snd]

theorem loopA (dd : M2.Γ M2.k₀) (v1 : M1.σ) (v2 : M2.σ) (u : List (M2.Γ M2.k₀)) :
    ∀ (l : List (M1.Γ M1.k₁)) (t : List (M2.Γ M2.k₀)) (b : Option (M2.Γ M2.k₀)),
      (flip bind (TM2.step (prog M1 M2 φ (some dd))))^[l.length + 1]
          (some (⟨some (Sum.inr (Sum.inr false)), (v1, v2, b), st l t u⟩ : CCfg M1 M2)) =
        some ⟨some (Sum.inr (Sum.inr true)), (v1, v2, none), st [] ((l.map φ).reverse ++ t) u⟩ := by
  intro l
  induction l with
  | nil => intro t b; exact stepA_nil φ dd v1 v2 b t u
  | cons x l ih =>
    intro t b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (prog M1 M2 φ (some dd)))
        (some (⟨some (Sum.inr (Sum.inr false)), (v1, v2, b), st (x :: l) t u⟩ : CCfg M1 M2)) =
        some ⟨some (Sum.inr (Sum.inr false)), (v1, v2, some (φ x)), st l (φ x :: t) u⟩ :=
      stepA_cons φ dd v1 v2 b x l t u
    rw [e, ih]
    simp

theorem loopB (dd : M2.Γ M2.k₀) (v1 : M1.σ) (v2 : M2.σ) :
    ∀ (t u : List (M2.Γ M2.k₀)) (b : Option (M2.Γ M2.k₀)),
      (flip bind (TM2.step (prog M1 M2 φ (some dd))))^[t.length + 1]
          (some (⟨some (Sum.inr (Sum.inr true)), (v1, v2, b), st [] t u⟩ : CCfg M1 M2)) =
        some ⟨some (Sum.inr (Sum.inl M2.main)), (v1, v2, none), st [] [] (t.reverse ++ u)⟩ := by
  intro t
  induction t with
  | nil => intro u b; exact stepB_nil φ dd v1 v2 b u
  | cons x t ih =>
    intro u b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (prog M1 M2 φ (some dd)))
        (some (⟨some (Sum.inr (Sum.inr true)), (v1, v2, b), st [] (x :: t) u⟩ : CCfg M1 M2)) =
        some ⟨some (Sum.inr (Sum.inr true)), (v1, v2, some x), st [] t (x :: u)⟩ :=
      stepB_cons φ dd v1 v2 b x t u
    rw [e, ih]
    simp

theorem transfer (d : Option (M2.Γ M2.k₀)) (hd : d = none → IsEmpty (M2.Γ M2.k₀))
    (v1 : M1.σ) (v2 : M2.σ) (o : List (M1.Γ M1.k₁)) :
    ∃ n, n ≤ 2 * o.length + 2 ∧
      (flip bind (TM2.step (prog M1 M2 φ d)))^[n]
          (some (⟨some (Sum.inr (Sum.inr false)), (v1, v2, none),
            Function.update (fun _ => [] : ∀ k, List (CΓ M1 M2 k)) (some (Sum.inl M1.k₁)) o⟩ :
            CCfg M1 M2)) =
        some ⟨some (Sum.inr (Sum.inl M2.main)), (v1, v2, none),
          Function.update (fun _ => [] : ∀ k, List (CΓ M1 M2 k)) (some (Sum.inr M2.k₀))
            (o.map φ)⟩ := by
  cases d with
  | none =>
    have := hd rfl
    have ho : o = [] := by
      cases o with
      | nil => rfl
      | cons x _ => exact (IsEmpty.false (φ x)).elim
    subst ho
    refine ⟨1, by omega, ?_⟩
    show some _ = some _
    simp only [prog, tA, TM2.stepAux, List.map_nil]
    rw [Function.update_eq_self_iff.mpr rfl, Function.update_eq_self_iff.mpr rfl]
  | some dd =>
    refine ⟨((o.map φ).reverse ++ []).length + 1 + (o.length + 1), by simp; omega, ?_⟩
    rw [Function.iterate_add_apply, ← st_start, loopA, loopB, ← st_end]
    simp

theorem emb1_init (d : Option (M2.Γ M2.k₀)) (i : List (M1.Γ M1.k₀)) :
    emb1 (M2.initialState, none) (initList M1 i) = initList (comp M1 M2 φ d) i := by
  rw [initList_eq]
  refine Eq.trans ?_ (initList_eq (comp M1 M2 φ d) i).symm
  show (⟨_, _, embStk1 _⟩ : CCfg M1 M2) = _
  rw [embStk1_update, embStk1_nil]
  rfl

theorem emb1_halt (w : M2.σ × Option (M2.Γ M2.k₀)) (o : List (M1.Γ M1.k₁)) :
    emb1 w (haltList M1 o) =
      (⟨some (Sum.inr (Sum.inr false)), (M1.initialState, w),
        Function.update (fun _ => [] : ∀ k, List (CΓ M1 M2 k)) (some (Sum.inl M1.k₁)) o⟩ :
        CCfg M1 M2) := by
  rw [haltList_eq]
  show (⟨_, _, embStk1 _⟩ : CCfg M1 M2) = _
  rw [embStk1_update, embStk1_nil]
  rfl

theorem emb2_init (u : M1.σ) (i : List (M2.Γ M2.k₀)) :
    emb2 u none (initList M2 i) =
      (⟨some (Sum.inr (Sum.inl M2.main)), (u, M2.initialState, none),
        Function.update (fun _ => [] : ∀ k, List (CΓ M1 M2 k)) (some (Sum.inr M2.k₀)) i⟩ :
        CCfg M1 M2) := by
  rw [initList_eq]
  show (⟨_, _, embStk2 _⟩ : CCfg M1 M2) = _
  rw [embStk2_update, embStk2_nil]
  rfl

theorem emb2_halt (d : Option (M2.Γ M2.k₀)) (o : List (M2.Γ M2.k₁)) :
    emb2 M1.initialState none (haltList M2 o) = haltList (comp M1 M2 φ d) o := by
  rw [haltList_eq]
  refine Eq.trans ?_ (haltList_eq (comp M1 M2 φ d) o).symm
  show (⟨_, _, embStk2 _⟩ : CCfg M1 M2) = _
  rw [embStk2_update, embStk2_nil]
  rfl

theorem comp_run (d : Option (M2.Γ M2.k₀)) (hd : d = none → IsEmpty (M2.Γ M2.k₀))
    (i : List (M1.Γ M1.k₀)) (o1 : List (M1.Γ M1.k₁)) (o2 : List (M2.Γ M2.k₁)) (s1 s2 : ℕ)
    (h1 : (flip bind (TM2.step M1.m))^[s1] (some (initList M1 i)) = some (haltList M1 o1))
    (h2 : (flip bind (TM2.step M2.m))^[s2] (some (initList M2 (o1.map φ))) =
      some (haltList M2 o2)) :
    ∃ n, n ≤ s1 + (2 * o1.length + 2) + s2 ∧ o1.length ≤ i.length + maxPush M1 * s1 ∧
      (flip bind (TM2.step (prog M1 M2 φ d)))^[n] (some (initList (comp M1 M2 φ d) i)) =
        some (haltList (comp M1 M2 φ d) o2) := by
  have p1 := simulate (TM2.step M1.m) (TM2.step (prog M1 M2 φ d))
    (emb1 (M2.initialState, none)) (step1 φ d _) s1 _ _ h1
  rw [emb1_init φ d, emb1_halt] at p1
  obtain ⟨nt, hnt, pt⟩ := transfer φ d hd M1.initialState M2.initialState o1
  have p2 := simulate (TM2.step M2.m) (TM2.step (prog M1 M2 φ d))
    (emb2 M1.initialState none) (step2 φ d _ _) s2 _ _ h2
  rw [emb2_init, emb2_halt φ d] at p2
  refine ⟨s2 + (nt + s1), by omega, ?_, ?_⟩
  · have := run_length M1 M1.k₁ s1 _ _ h1
    rw [haltList_eq, initList_eq] at this
    simp only [Function.update_self] at this
    refine this.trans (Nat.add_le_add_right ?_ _)
    by_cases h : M1.k₁ = M1.k₀
    · rw [h, Function.update_self]
    · rw [Function.update_of_ne h]; simp
  · rw [Function.iterate_add_apply, Function.iterate_add_apply, p1, pt, p2]
    rfl

theorem comp_polyTime {α β γ αΓ βΓ γΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (ec : γ → List γΓ) (f : α → β) (g : β → γ) (c1 : TM2ComputableInPolyTime ea eb f)
    (c2 : TM2ComputableInPolyTime eb ec g) :
    Nonempty (TM2ComputableInPolyTime ea ec (fun a => g (f a))) := by
  classical
  let φ : c1.tm.Γ c1.tm.k₁ → c2.tm.Γ c2.tm.k₀ :=
    fun x => c2.inputAlphabet.invFun (c1.outputAlphabet x)
  let d : Option (c2.tm.Γ c2.tm.k₀) :=
    if h : Nonempty (c2.tm.Γ c2.tm.k₀) then some (Classical.choice h) else none
  have hd : d = none → IsEmpty (c2.tm.Γ c2.tm.k₀) := by
    intro h
    by_cases hn : Nonempty (c2.tm.Γ c2.tm.k₀)
    · simp [d, hn] at h
    · exact not_nonempty_iff.mp hn
  let T : Polynomial ℕ :=
    c1.time + (Polynomial.C 2 * (Polynomial.X + Polynomial.C (maxPush c1.tm) * c1.time) +
      Polynomial.C 2) +
      c2.time.comp (Polynomial.X + Polynomial.C (maxPush c1.tm) * c1.time)
  have key : ∀ a, ∃ n, n ≤ T.eval (ea a).length ∧
      (flip bind (TM2.step (prog c1.tm c2.tm φ d)))^[n]
          (some (initList (comp c1.tm c2.tm φ d) (List.map c1.inputAlphabet.invFun (ea a)))) =
        some (haltList (comp c1.tm c2.tm φ d)
          (List.map c2.outputAlphabet.invFun (ec (g (f a))))) := by
    intro a
    have r1 := c1.outputsFun a
    have r2 := c2.outputsFun (f a)
    have hφ : (List.map c1.outputAlphabet.invFun (eb (f a))).map φ =
        List.map c2.inputAlphabet.invFun (eb (f a)) := by
      rw [List.map_map]
      refine List.map_congr_left fun y _ => ?_
      show c2.inputAlphabet.invFun (c1.outputAlphabet (c1.outputAlphabet.invFun y)) = _
      exact congrArg _ (c1.outputAlphabet.right_inv y)
    have h2 : (flip bind (TM2.step c2.tm.m))^[r2.steps]
        (some (initList c2.tm ((List.map c1.outputAlphabet.invFun (eb (f a))).map φ))) =
        some (haltList c2.tm (List.map c2.outputAlphabet.invFun (ec (g (f a))))) := by
      rw [hφ]; exact r2.evals_in_steps
    obtain ⟨n, hn, hlen, hrun⟩ := comp_run φ d hd _ _ _ r1.steps r2.steps r1.evals_in_steps h2
    refine ⟨n, hn.trans ?_, hrun⟩
    have b1 := r1.steps_le_m
    have b2 := r2.steps_le_m
    simp only [List.length_map] at hlen
    have hmul : maxPush c1.tm * r1.steps ≤
        maxPush c1.tm * Polynomial.eval (ea a).length c1.time := Nat.mul_le_mul_left _ b1
    have b3 : Polynomial.eval (eb (f a)).length c2.time ≤
        Polynomial.eval ((ea a).length + maxPush c1.tm * Polynomial.eval (ea a).length c1.time)
          c2.time := eval_mono _ (by omega)
    simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_comp, List.length_map]
    omega
  exact ⟨{
    tm := comp c1.tm c2.tm φ d
    inputAlphabet := c1.inputAlphabet
    outputAlphabet := c2.outputAlphabet
    time := T
    outputsFun := fun a =>
      ⟨⟨Classical.choose (key a), (Classical.choose_spec (key a)).2⟩,
        (Classical.choose_spec (key a)).1⟩ }⟩
end

noncomputable def bit : Option (Bool ⊕ Bool) → Bool
  | none => false
  | some (Sum.inl b) => b
  | some (Sum.inr b) => b

noncomputable def isFst : Option (Bool ⊕ Bool) → Bool
  | some (Sum.inl _) => true
  | _ => false
theorem iter_trans {σ : Type} (f : σ → Option σ) {a b : ℕ} {x y z : σ}
    (h₁ : (flip bind f)^[a] (some x) = some y) (h₂ : (flip bind f)^[b] (some y) = some z) :
    (flip bind f)^[b + a] (some x) = some z := by
  rw [Function.iterate_add_apply, h₁, h₂]
theorem filterMap_const_none {γ δ : Type} (l : List γ) :
    l.filterMap (fun _ => (none : Option δ)) = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => simp

theorem encodePair_left (x w : List Bool) :
    (encodePair (x, w)).filterMap Sum.getLeft? = x := by
  have h1 : (Sum.getLeft? ∘ (Sum.inl : Bool → Bool ⊕ Bool) : Bool → Option Bool) = some := rfl
  have h2 : (Sum.getLeft? ∘ (Sum.inr : Bool → Bool ⊕ Bool) : Bool → Option Bool) = fun _ => none := rfl
  simp only [encodePair, List.filterMap_append, List.filterMap_map, h1, h2,
    List.filterMap_some, filterMap_const_none, List.append_nil]

theorem encodePair_right (x w : List Bool) :
    (encodePair (x, w)).filterMap Sum.getRight? = w := by
  have h1 : (Sum.getRight? ∘ (Sum.inl : Bool → Bool ⊕ Bool) : Bool → Option Bool) = fun _ => none := rfl
  have h2 : (Sum.getRight? ∘ (Sum.inr : Bool → Bool ⊕ Bool) : Bool → Option Bool) = some := rfl
  simp only [encodePair, List.filterMap_append, List.filterMap_map, h1, h2,
    List.filterMap_some, filterMap_const_none, List.nil_append]

theorem encodePair_length (x w : List Bool) :
    (encodePair (x, w)).length = x.length + w.length := by
  simp [encodePair]

end Machines

namespace Machines.Iter
open PEqualNP.Library

open Turing

noncomputable abbrev IX := Bool × Bool
noncomputable abbrev IL := Bool × Ordering

variable (M : FinTM2)

noncomputable abbrev ItΓ : M.K ⊕ IX → Type
  | Sum.inl k => M.Γ k
  | Sum.inr (false,false) => Bool ⊕ Bool
  | Sum.inr (false,true) => Bool
  | Sum.inr (true,false) => Bool
  | Sum.inr (true,true) => Bool

noncomputable abbrev ItΛ : Type := M.Λ ⊕ IL

noncomputable abbrev Itσ : Type := M.σ × Option (Bool ⊕ Bool)

variable {M}

noncomputable def trI : TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (ItΓ M) (ItΛ M) (Itσ M)
  | .push k f q => .push (Sum.inl k) (fun s => f s.1) (trI q)
  | .peek k f q => .peek (Sum.inl k) (fun s o => (f s.1 o, s.2)) (trI q)
  | .pop k f q => .pop (Sum.inl k) (fun s o => (f s.1 o, s.2)) (trI q)
  | .load a q => .load (fun s => (a s.1, s.2)) (trI q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (trI q₁) (trI q₂)
  | .goto f => .goto (fun s => Sum.inl (f s.1))
  | .halt => .goto (fun _ => Sum.inr (true,Ordering.lt))

variable (M)

noncomputable def iterProg (e₀ : Bool → M.Γ M.k₀) (d₀ : M.Γ M.k₀ → Bool) (e₁ : M.Γ M.k₁ → Bool) :
    ItΛ M → TM2.Stmt (ItΓ M) (ItΛ M) (Itσ M)
  | Sum.inl l => trI (M.m l)
  | Sum.inr (false,Ordering.lt) =>
    .pop (Sum.inr (false,false)) (fun s o => (s.1, o))
      (.branch (fun s => s.2.isSome)
        (.branch (fun s => isFst s.2)
          (.push (Sum.inr (true,false)) (fun s => bit s.2) (.goto fun _ => Sum.inr (false,Ordering.lt)))
          (.push (Sum.inr (false,true)) (fun s => bit s.2) (.goto fun _ => Sum.inr (false,Ordering.lt))))
        (.goto fun _ => Sum.inr (false,Ordering.eq)))
  | Sum.inr (false,Ordering.eq) =>
    .pop (Sum.inr (true,false)) (fun s o => (s.1, o.map Sum.inl))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inl M.k₀) (fun s => e₀ (bit s.2)) (.goto fun _ => Sum.inr (false,Ordering.eq)))
        (.goto fun _ => Sum.inr (false,Ordering.gt)))
  | Sum.inr (false,Ordering.gt) =>
    .pop (Sum.inr (false,true)) (fun s o => (s.1, o.map Sum.inl))
      (.branch (fun s => s.2.isSome)
        (.goto fun _ => Sum.inl M.main)
        (.goto fun _ => Sum.inr (true,Ordering.eq)))
  | Sum.inr (true,Ordering.lt) =>
    .pop (Sum.inl M.k₁) (fun s o => (s.1, o.map fun y => Sum.inl (e₁ y)))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inr (true,false)) (fun s => bit s.2) (.goto fun _ => Sum.inr (true,Ordering.lt)))
        (.goto fun _ => Sum.inr (false,Ordering.eq)))
  | Sum.inr (true,Ordering.eq) =>
    .pop (Sum.inl M.k₀) (fun s o => (s.1, o.map fun y => Sum.inl (d₀ y)))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inr (true,false)) (fun s => bit s.2) (.goto fun _ => Sum.inr (true,Ordering.eq)))
        (.goto fun _ => Sum.inr (true,Ordering.gt)))
  | Sum.inr (true,Ordering.gt) =>
    .pop (Sum.inr (true,false)) (fun s o => (s.1, o.map Sum.inl))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inr (true,true)) (fun s => bit s.2) (.goto fun _ => Sum.inr (true,Ordering.gt)))
        .halt)

noncomputable def iterM (e₀ : Bool → M.Γ M.k₀) (d₀ : M.Γ M.k₀ → Bool) (e₁ : M.Γ M.k₁ → Bool) : FinTM2 :=
  haveI := M.kFin
  haveI := M.ΛFin
  haveI := M.σFin
  { K := M.K ⊕ IX
    k₀ := Sum.inr (false,false)
    k₁ := Sum.inr (true,true)
    Γ := ItΓ M
    Λ := ItΛ M
    main := Sum.inr (false,Ordering.lt)
    σ := Itσ M
    initialState := (M.initialState, none)
    Γk₀Fin := inferInstanceAs (Fintype (Bool ⊕ Bool))
    m := iterProg M e₀ d₀ e₁ }

variable {M}

noncomputable def istk (S : ∀ k, List (M.Γ k)) (i : List (Bool ⊕ Bool)) (cn t o : List Bool) :
    ∀ k, List (ItΓ M k)
  | Sum.inl k => S k
  | Sum.inr (false,false) => i
  | Sum.inr (false,true) => cn
  | Sum.inr (true,false) => t
  | Sum.inr (true,true) => o

section istk

variable (S : ∀ k, List (M.Γ k)) (i : List (Bool ⊕ Bool)) (cn t o : List Bool)

@[simp] theorem istk_M (k : M.K) : istk S i cn t o (Sum.inl k) = S k := rfl
@[simp] theorem istk_I : istk S i cn t o (Sum.inr (false,false)) = i := rfl
@[simp] theorem istk_C : istk S i cn t o (Sum.inr (false,true)) = cn := rfl
@[simp] theorem istk_T : istk S i cn t o (Sum.inr (true,false)) = t := rfl
@[simp] theorem istk_O : istk S i cn t o (Sum.inr (true,true)) = o := rfl

theorem istk_set_M (k : M.K) (x : List (M.Γ k)) :
    Function.update (istk S i cn t o) (Sum.inl k) x = istk (Function.update S k x) i cn t o := by
  funext j
  rcases j with j | j
  · by_cases h : j = k
    · subst h
      rw [Function.update_self]
      show x = Function.update S j x j
      rw [Function.update_self]
    · rw [Function.update_of_ne (by simpa using h)]
      show S j = Function.update S k x j
      rw [Function.update_of_ne h]
  · rw [Function.update_of_ne (by simp)]; rcases j with ⟨(_ | _),(_ | _)⟩ <;> rfl

theorem istk_set_I (i' : List (Bool ⊕ Bool)) :
    Function.update (istk S i cn t o) (Sum.inr (false,false)) i' = istk S i' cn t o := by
  funext j
  rcases j with j | ⟨(_ | _),(_ | _)⟩
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl

theorem istk_set_C (cn' : List Bool) :
    Function.update (istk S i cn t o) (Sum.inr (false,true)) cn' = istk S i cn' t o := by
  funext j
  rcases j with j | ⟨(_ | _),(_ | _)⟩
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl

theorem istk_set_T (t' : List Bool) :
    Function.update (istk S i cn t o) (Sum.inr (true,false)) t' = istk S i cn t' o := by
  funext j
  rcases j with j | ⟨(_ | _),(_ | _)⟩
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl

theorem istk_set_O (o' : List Bool) :
    Function.update (istk S i cn t o) (Sum.inr (true,true)) o' = istk S i cn t o' := by
  funext j
  rcases j with j | ⟨(_ | _),(_ | _)⟩
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl

end istk

noncomputable abbrev ICfg (M : FinTM2) : Type := TM2.Cfg (ItΓ M) (ItΛ M) (Itσ M)

noncomputable def embI (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (cn t o : List Bool)
    (c : TM2.Cfg M.Γ M.Λ M.σ) : ICfg M :=
  ⟨some (c.l.elim (Sum.inr (true,Ordering.lt)) Sum.inl), (c.var, b), istk c.stk i cn t o⟩

theorem simI (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (cn t o : List Bool)
    (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (S : ∀ k, List (M.Γ k)) :
    TM2.stepAux (trI q) ((v, b) : Itσ M) (istk S i cn t o) =
      embI b i cn t o (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    have := ih v (Function.update S k (f v :: S k))
    rw [← istk_set_M] at this
    exact this
  | peek k f q ih => exact ih _ _
  | pop k f q ih =>
    have := ih (f v (S k).head?) (Function.update S k (S k).tail)
    rw [← istk_set_M] at this
    exact this
  | load a q ih => exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [trI, TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f => rfl
  | halt => rfl

theorem stepI (e₀ : Bool → M.Γ M.k₀) (d₀ : M.Γ M.k₀ → Bool) (e₁ : M.Γ M.k₁ → Bool)
    (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (cn t o : List Bool)
    (c c' : TM2.Cfg M.Γ M.Λ M.σ) (h : TM2.step M.m c = some c') :
    TM2.step (iterProg M e₀ d₀ e₁) (embI b i cn t o c) = some (embI b i cn t o c') := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => simp [TM2.step] at h
  | some l =>
    simp only [TM2.step, Option.some.injEq] at h
    subst h
    exact congrArg some (simI b i cn t o (M.m l) v S)

theorem embI_init (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (cn t o : List Bool)
    (l : List (M.Γ M.k₀)) :
    embI b i cn t o (initList M l) =
      (⟨some (Sum.inl M.main), (M.initialState, b),
        istk (Function.update (fun _ => []) M.k₀ l) i cn t o⟩ : ICfg M) := by
  rw [initList_eq]; rfl

theorem embI_halt (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (cn t o : List Bool)
    (m : List (M.Γ M.k₁)) :
    embI b i cn t o (haltList M m) =
      (⟨some (Sum.inr (true,Ordering.lt)), (M.initialState, b),
        istk (Function.update (fun _ => []) M.k₁ m) i cn t o⟩ : ICfg M) := by
  rw [haltList_eq]; rfl

theorem istk_nil : (istk (fun _ => []) [] [] [] [] : ∀ k, List (ItΓ M k)) = fun _ => [] := by
  funext j; rcases j with j | ⟨(_ | _),(_ | _)⟩ <;> rfl

theorem istk_nil_I (i : List (Bool ⊕ Bool)) :
    (istk (fun _ => []) i [] [] [] : ∀ k, List (ItΓ M k)) =
      Function.update (fun _ => [] : ∀ k, List (ItΓ M k)) (Sum.inr (false,false)) i :=
  (istk_set_I (fun _ => []) [] [] [] [] i).symm.trans (by rw [istk_nil])

theorem istk_nil_O (o : List Bool) :
    (istk (fun _ => []) [] [] [] o : ∀ k, List (ItΓ M k)) =
      Function.update (fun _ => [] : ∀ k, List (ItΓ M k)) (Sum.inr (true,true)) o :=
  (istk_set_O (fun _ => []) [] [] [] [] o).symm.trans (by rw [istk_nil])

end Machines.Iter
namespace Machines.Iter
open PEqualNP.Library

open Turing PEqualNP.Library

variable {M : FinTM2} (e₀ : Bool → M.Γ M.k₀) (d₀ : M.Γ M.k₀ → Bool) (e₁ : M.Γ M.k₁ → Bool)

variable (v : M.σ) (S : ∀ k, List (M.Γ k))

theorem i1_inl (b : Option (Bool ⊕ Bool)) (a : Bool) (i : List (Bool ⊕ Bool))
    (cn t o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr (false,Ordering.lt)), (v, b), istk S (Sum.inl a :: i) cn t o⟩ : ICfg M) =
      some ⟨some (Sum.inr (false,Ordering.lt)), (v, some (Sum.inl a)), istk S i cn (a :: t) o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_I, istk_set_T, isFst, bit]

theorem i1_inr (b : Option (Bool ⊕ Bool)) (a : Bool) (i : List (Bool ⊕ Bool))
    (cn t o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr (false,Ordering.lt)), (v, b), istk S (Sum.inr a :: i) cn t o⟩ : ICfg M) =
      some ⟨some (Sum.inr (false,Ordering.lt)), (v, some (Sum.inr a)), istk S i (a :: cn) t o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_I, istk_set_C, isFst, bit]

theorem i1_nil (b : Option (Bool ⊕ Bool)) (cn t o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr (false,Ordering.lt)), (v, b), istk S [] cn t o⟩ : ICfg M) =
      some ⟨some (Sum.inr (false,Ordering.eq)), (v, none), istk S [] cn t o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_I]

theorem iloop1 (o : List Bool) :
    ∀ (i : List (Bool ⊕ Bool)) (cn t : List Bool) (b : Option (Bool ⊕ Bool)),
    ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[i.length + 1]
        (some (⟨some (Sum.inr (false,Ordering.lt)), (v, b), istk S i cn t o⟩ : ICfg M)) =
      some ⟨some (Sum.inr (false,Ordering.eq)), (v, none),
        istk S [] ((i.filterMap Sum.getRight?).reverse ++ cn)
          ((i.filterMap Sum.getLeft?).reverse ++ t) o⟩ := by
  intro i
  induction i with
  | nil => intro cn t b; exact i1_nil e₀ d₀ e₁ v S b cn t o
  | cons x i ih =>
    intro cn t b
    rw [List.length_cons, Function.iterate_succ_apply]
    cases x with
    | inl a =>
      have e : (flip bind (TM2.step (iterProg M e₀ d₀ e₁)))
          (some (⟨some (Sum.inr (false,Ordering.lt)), (v, b), istk S (Sum.inl a :: i) cn t o⟩ : ICfg M)) =
          some ⟨some (Sum.inr (false,Ordering.lt)), (v, some (Sum.inl a)), istk S i cn (a :: t) o⟩ :=
        i1_inl e₀ d₀ e₁ v S b a i cn t o
      rw [e, ih]; simp [List.filterMap_cons]
    | inr a =>
      have e : (flip bind (TM2.step (iterProg M e₀ d₀ e₁)))
          (some (⟨some (Sum.inr (false,Ordering.lt)), (v, b), istk S (Sum.inr a :: i) cn t o⟩ : ICfg M)) =
          some ⟨some (Sum.inr (false,Ordering.lt)), (v, some (Sum.inr a)), istk S i (a :: cn) t o⟩ :=
        i1_inr e₀ d₀ e₁ v S b a i cn t o
      rw [e, ih]; simp [List.filterMap_cons]

theorem i2_cons (b : Option (Bool ⊕ Bool)) (a : Bool) (i : List (Bool ⊕ Bool))
    (cn t o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr (false,Ordering.eq)), (v, b), istk S i cn (a :: t) o⟩ : ICfg M) =
      some ⟨some (Sum.inr (false,Ordering.eq)), (v, some (Sum.inl a)),
        istk (Function.update S M.k₀ (e₀ a :: S M.k₀)) i cn t o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_T, istk_set_M, bit]

theorem i2_nil (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (cn o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr (false,Ordering.eq)), (v, b), istk S i cn [] o⟩ : ICfg M) =
      some ⟨some (Sum.inr (false,Ordering.gt)), (v, none), istk S i cn [] o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_T]

theorem iloop2 (i : List (Bool ⊕ Bool)) (cn o : List Bool) :
    ∀ (t : List Bool) (S : ∀ k, List (M.Γ k)) (b : Option (Bool ⊕ Bool)),
    ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[t.length + 1]
        (some (⟨some (Sum.inr (false,Ordering.eq)), (v, b), istk S i cn t o⟩ : ICfg M)) =
      some ⟨some (Sum.inr (false,Ordering.gt)), (v, none),
        istk (Function.update S M.k₀ (t.reverse.map e₀ ++ S M.k₀)) i cn [] o⟩ := by
  intro t
  induction t with
  | nil =>
    intro S b
    have : Function.update S M.k₀ (([] : List Bool).reverse.map e₀ ++ S M.k₀) = S := by simp
    rw [this]
    exact i2_nil e₀ d₀ e₁ v S b i cn o
  | cons a t ih =>
    intro S b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : (flip bind (TM2.step (iterProg M e₀ d₀ e₁)))
        (some (⟨some (Sum.inr (false,Ordering.eq)), (v, b), istk S i cn (a :: t) o⟩ : ICfg M)) =
        some ⟨some (Sum.inr (false,Ordering.eq)), (v, some (Sum.inl a)),
          istk (Function.update S M.k₀ (e₀ a :: S M.k₀)) i cn t o⟩ :=
      i2_cons e₀ d₀ e₁ v S b a i cn t o
    rw [e, ih]; simp

theorem i3_cons (b : Option (Bool ⊕ Bool)) (a : Bool) (i : List (Bool ⊕ Bool))
    (cn t o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr (false,Ordering.gt)), (v, b), istk S i (a :: cn) t o⟩ : ICfg M) =
      some ⟨some (Sum.inl M.main), (v, some (Sum.inl a)), istk S i cn t o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_C]

theorem i3_nil (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (t o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr (false,Ordering.gt)), (v, b), istk S i [] t o⟩ : ICfg M) =
      some ⟨some (Sum.inr (true,Ordering.eq)), (v, none), istk S i [] t o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_C]

theorem i4_cons (b : Option (Bool ⊕ Bool)) (y : M.Γ M.k₁) (m : List (M.Γ M.k₁))
    (i : List (Bool ⊕ Bool)) (cn t o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr (true,Ordering.lt)), (v, b), istk (Function.update S M.k₁ (y :: m)) i cn t o⟩ :
          ICfg M) =
      some ⟨some (Sum.inr (true,Ordering.lt)), (v, some (Sum.inl (e₁ y))),
        istk (Function.update S M.k₁ m) i cn (e₁ y :: t) o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_T, istk_set_M, bit]

theorem i4_nil (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (cn t o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr (true,Ordering.lt)), (v, b), istk (Function.update S M.k₁ []) i cn t o⟩ : ICfg M) =
      some ⟨some (Sum.inr (false,Ordering.eq)), (v, none), istk (Function.update S M.k₁ []) i cn t o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_M]

theorem iloop4 (i : List (Bool ⊕ Bool)) (cn o : List Bool) :
    ∀ (m : List (M.Γ M.k₁)) (t : List Bool) (b : Option (Bool ⊕ Bool)),
    ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[m.length + 1]
        (some (⟨some (Sum.inr (true,Ordering.lt)), (v, b), istk (Function.update S M.k₁ m) i cn t o⟩ :
          ICfg M)) =
      some ⟨some (Sum.inr (false,Ordering.eq)), (v, none),
        istk (Function.update S M.k₁ []) i cn (m.reverse.map e₁ ++ t) o⟩ := by
  intro m
  induction m with
  | nil => intro t b; exact i4_nil e₀ d₀ e₁ v S b i cn t o
  | cons y m ih =>
    intro t b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : (flip bind (TM2.step (iterProg M e₀ d₀ e₁)))
        (some (⟨some (Sum.inr (true,Ordering.lt)), (v, b),
          istk (Function.update S M.k₁ (y :: m)) i cn t o⟩ : ICfg M)) =
        some ⟨some (Sum.inr (true,Ordering.lt)), (v, some (Sum.inl (e₁ y))),
          istk (Function.update S M.k₁ m) i cn (e₁ y :: t) o⟩ :=
      i4_cons e₀ d₀ e₁ v S b y m i cn t o
    rw [e, ih]; simp

theorem i5_cons (b : Option (Bool ⊕ Bool)) (y : M.Γ M.k₀) (m : List (M.Γ M.k₀))
    (i : List (Bool ⊕ Bool)) (cn t o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr (true,Ordering.eq)), (v, b), istk (Function.update S M.k₀ (y :: m)) i cn t o⟩ :
          ICfg M) =
      some ⟨some (Sum.inr (true,Ordering.eq)), (v, some (Sum.inl (d₀ y))),
        istk (Function.update S M.k₀ m) i cn (d₀ y :: t) o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_T, istk_set_M, bit]

theorem i5_nil (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (cn t o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr (true,Ordering.eq)), (v, b), istk (Function.update S M.k₀ []) i cn t o⟩ : ICfg M) =
      some ⟨some (Sum.inr (true,Ordering.gt)), (v, none), istk (Function.update S M.k₀ []) i cn t o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_M]

theorem iloop5 (i : List (Bool ⊕ Bool)) (cn o : List Bool) :
    ∀ (m : List (M.Γ M.k₀)) (t : List Bool) (b : Option (Bool ⊕ Bool)),
    ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[m.length + 1]
        (some (⟨some (Sum.inr (true,Ordering.eq)), (v, b), istk (Function.update S M.k₀ m) i cn t o⟩ :
          ICfg M)) =
      some ⟨some (Sum.inr (true,Ordering.gt)), (v, none),
        istk (Function.update S M.k₀ []) i cn (m.reverse.map d₀ ++ t) o⟩ := by
  intro m
  induction m with
  | nil => intro t b; exact i5_nil e₀ d₀ e₁ v S b i cn t o
  | cons y m ih =>
    intro t b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : (flip bind (TM2.step (iterProg M e₀ d₀ e₁)))
        (some (⟨some (Sum.inr (true,Ordering.eq)), (v, b),
          istk (Function.update S M.k₀ (y :: m)) i cn t o⟩ : ICfg M)) =
        some ⟨some (Sum.inr (true,Ordering.eq)), (v, some (Sum.inl (d₀ y))),
          istk (Function.update S M.k₀ m) i cn (d₀ y :: t) o⟩ :=
      i5_cons e₀ d₀ e₁ v S b y m i cn t o
    rw [e, ih]; simp

theorem i6_cons (b : Option (Bool ⊕ Bool)) (a : Bool) (i : List (Bool ⊕ Bool))
    (cn t o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr (true,Ordering.gt)), (v, b), istk S i cn (a :: t) o⟩ : ICfg M) =
      some ⟨some (Sum.inr (true,Ordering.gt)), (v, some (Sum.inl a)), istk S i cn t (a :: o)⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_T, istk_set_O, bit]

theorem i6_nil (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (cn o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr (true,Ordering.gt)), (v, b), istk S i cn [] o⟩ : ICfg M) =
      some ⟨none, (v, none), istk S i cn [] o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_T]

theorem iloop6 (i : List (Bool ⊕ Bool)) (cn : List Bool) :
    ∀ (t o : List Bool) (b : Option (Bool ⊕ Bool)),
    ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[t.length + 1]
        (some (⟨some (Sum.inr (true,Ordering.gt)), (v, b), istk S i cn t o⟩ : ICfg M)) =
      some ⟨none, (v, none), istk S i cn [] (t.reverse ++ o)⟩ := by
  intro t
  induction t with
  | nil => intro o b; exact i6_nil e₀ d₀ e₁ v S b i cn o
  | cons a t ih =>
    intro o b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : (flip bind (TM2.step (iterProg M e₀ d₀ e₁)))
        (some (⟨some (Sum.inr (true,Ordering.gt)), (v, b), istk S i cn (a :: t) o⟩ : ICfg M)) =
        some ⟨some (Sum.inr (true,Ordering.gt)), (v, some (Sum.inl a)), istk S i cn t (a :: o)⟩ :=
      i6_cons e₀ d₀ e₁ v S b a i cn t o
    rw [e, ih]; simp

theorem update_nil_nil (k : M.K) :
    Function.update (fun _ => [] : ∀ k, List (M.Γ k)) k [] = fun _ => [] :=
  Function.update_eq_self k (fun _ => [] : ∀ k, List (M.Γ k))

theorem main_loop_bdd (g : List Bool → List Bool) (p : Polynomial ℕ)
    (hd : ∀ a, d₀ (e₀ a) = a)
    (hrun : ∀ z : List Bool, ∃ (s : ℕ) (m : List (M.Γ M.k₁)), s ≤ p.eval z.length ∧
      (flip bind (TM2.step M.m))^[s] (some (initList M (z.map e₀))) = some (haltList M m) ∧
        m.map e₁ = g z) :
    ∀ (cn z : List Bool) (L : ℕ) (b : Option (Bool ⊕ Bool)),
      (∀ j ≤ cn.length, (g^[j] z).length ≤ L) →
      ∃ n, n ≤ cn.length * (p.eval L + 2 * L + 3) + 2 * L + 3 ∧
        ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[n]
            (some (⟨some (Sum.inr (false,Ordering.gt)), (M.initialState, b),
              istk (Function.update (fun _ => []) M.k₀ (z.map e₀)) [] cn [] []⟩ : ICfg M)) =
          some ⟨none, (M.initialState, none),
            istk (fun _ => []) [] [] [] (g^[cn.length] z)⟩ := by
  intro cn
  induction cn with
  | nil =>
    intro z L b hL
    have hz : ((z.map e₀).reverse.map d₀).reverse = z := by
      rw [List.map_reverse, List.reverse_reverse, List.map_map]
      conv_rhs => rw [← List.map_id z]
      exact List.map_congr_left fun a _ => hd a
    have q1 : ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[1]
        (some (⟨some (Sum.inr (false,Ordering.gt)), (M.initialState, b),
          istk (Function.update (fun _ => []) M.k₀ (z.map e₀)) [] [] [] []⟩ : ICfg M)) =
        some ⟨some (Sum.inr (true,Ordering.eq)), (M.initialState, none),
          istk (Function.update (fun _ => []) M.k₀ (z.map e₀)) [] [] [] []⟩ :=
      i3_nil e₀ d₀ e₁ M.initialState _ b [] [] []
    have q2 := iloop5 e₀ d₀ e₁ M.initialState (fun _ => []) [] [] [] (z.map e₀) [] none
    rw [update_nil_nil, List.append_nil] at q2
    have q3 := iloop6 e₀ d₀ e₁ M.initialState (fun _ => []) [] []
      ((z.map e₀).reverse.map d₀) [] none
    rw [List.append_nil, hz] at q3
    refine ⟨_, ?_, iter_trans _ (iter_trans _ q1 q2) q3⟩
    have hz0 : z.length ≤ L := hL 0 (Nat.zero_le _)
    simp only [List.length_reverse, List.length_map, List.length_nil] at hz0 ⊢
    omega
  | cons a cn ih =>
    intro z L b hL
    obtain ⟨s, m, hs, hm, hmg⟩ := hrun z
    rw [List.length_cons] at hL
    have hz0 : z.length ≤ L := hL 0 (Nat.zero_le _)
    have hgz : (g z).length ≤ L := hL 1 (by omega)
    have hml : m.length = (g z).length := by rw [← hmg, List.length_map]
    have q1 : ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[1]
        (some (⟨some (Sum.inr (false,Ordering.gt)), (M.initialState, b),
          istk (Function.update (fun _ => []) M.k₀ (z.map e₀)) [] (a :: cn) [] []⟩ : ICfg M)) =
        some (embI (some (Sum.inl a)) [] cn [] [] (initList M (z.map e₀))) := by
      rw [embI_init]
      exact i3_cons e₀ d₀ e₁ M.initialState _ b a [] cn [] []
    have q2 := simulate (TM2.step M.m) (TM2.step (iterProg M e₀ d₀ e₁))
      (embI (some (Sum.inl a)) [] cn [] []) (stepI e₀ d₀ e₁ (some (Sum.inl a)) [] cn [] [])
      s _ _ hm
    rw [embI_halt] at q2
    have q3 := iloop4 e₀ d₀ e₁ M.initialState (fun _ => []) [] cn [] m [] (some (Sum.inl a))
    rw [update_nil_nil, List.append_nil, List.map_reverse, hmg] at q3
    have q4 := iloop2 e₀ d₀ e₁ M.initialState [] cn [] (g z).reverse (fun _ => []) none
    rw [List.append_nil, List.reverse_reverse] at q4
    obtain ⟨n, hn, q5⟩ := ih (g z) L none (fun j hj => by
      have := hL (j + 1) (by omega)
      rwa [Function.iterate_succ_apply] at this)
    have e : g^[(a :: cn).length] z = g^[cn.length] (g z) := Function.iterate_succ_apply g _ z
    rw [e]
    refine ⟨_, ?_, iter_trans _ (iter_trans _ (iter_trans _ (iter_trans _ q1 q2) q3) q4) q5⟩
    have hp : p.eval z.length ≤ p.eval L := eval_mono p (by omega)
    rw [List.length_reverse, List.length_cons, Nat.succ_mul]
    generalize cn.length * (p.eval L + 2 * L + 3) = A at hn ⊢
    omega

theorem iter_run_bdd (g : List Bool → List Bool) (p : Polynomial ℕ)
    (hd : ∀ a, d₀ (e₀ a) = a)
    (hrun : ∀ z : List Bool, ∃ (s : ℕ) (m : List (M.Γ M.k₁)), s ≤ p.eval z.length ∧
      (flip bind (TM2.step M.m))^[s] (some (initList M (z.map e₀))) = some (haltList M m) ∧
        m.map e₁ = g z)
    (y u : List Bool) (L : ℕ) (hL : ∀ j ≤ u.length, (g^[j] y).length ≤ L) :
    ∃ n, n ≤ u.length * (p.eval L + 2 * L + 3) + 2 * L + 2 * y.length + u.length + 5 ∧
      ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[n] (some (initList (iterM M e₀ d₀ e₁) (encodePair (y, u)))) =
        some (haltList (iterM M e₀ d₀ e₁) (g^[u.length] y)) := by
  have q1 : ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[(encodePair (y, u)).length + 1]
      (some (initList (iterM M e₀ d₀ e₁) (encodePair (y, u)))) =
      some (⟨some (Sum.inr (false,Ordering.eq)), (M.initialState, none),
        istk (fun _ => []) [] u.reverse y.reverse []⟩ : ICfg M) := by
    have := iloop1 e₀ d₀ e₁ M.initialState (fun _ => []) [] (encodePair (y, u)) [] [] none
    rw [encodePair_left, encodePair_right, List.append_nil, List.append_nil, istk_nil_I] at this
    exact (congrArg (fun c => ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[(encodePair (y, u)).length + 1] (some c))
      (initList_eq (iterM M e₀ d₀ e₁) (encodePair (y, u)))).trans this
  have q2 := iloop2 e₀ d₀ e₁ M.initialState [] u.reverse [] y.reverse (fun _ => []) none
  rw [List.append_nil, List.reverse_reverse] at q2
  obtain ⟨n, hn, q3⟩ := main_loop_bdd e₀ d₀ e₁ g p hd hrun u.reverse y L none
    (by rw [List.length_reverse]; exact hL)
  rw [List.length_reverse] at hn q3
  rw [istk_nil_O] at q3
  have q3' : ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[n]
      (some (⟨some (Sum.inr (false,Ordering.gt)), (M.initialState, none),
        istk (Function.update (fun _ => []) M.k₀ (y.map e₀)) [] u.reverse [] []⟩ : ICfg M)) =
      some (haltList (iterM M e₀ d₀ e₁) (g^[u.length] y)) :=
    q3.trans (congrArg some (haltList_eq (iterM M e₀ d₀ e₁) (g^[u.length] y))).symm
  refine ⟨_, ?_, iter_trans _ (iter_trans _ q1 q2) q3'⟩
  rw [encodePair_length, List.length_reverse]
  omega

theorem iterate_length_measure (g : List Bool → List Bool) (m : List Bool → ℕ)
    (hm : ∀ y : List Bool, m (g y) ≤ m y)
    (hg : ∀ y : List Bool, (g y).length ≤ y.length + m y) (y : List Bool) :
    ∀ j : ℕ, m (g^[j] y) ≤ m y ∧ (g^[j] y).length ≤ y.length + j * m y := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', Nat.succ_mul]
    have h1 := hm (g^[j] y)
    have h2 := hg (g^[j] y)
    obtain ⟨i1, i2⟩ := ih
    generalize j * m y = A at i2 ⊢
    exact ⟨by omega, by omega⟩

theorem measure_arith (A B L V y u : ℕ) (hLV : L ≤ V) (hAB : A ≤ B) :
    A + 2 * L + 2 * y + u + 5 ≤ B + 2 * V + 3 * (y + u) + 5 := by
  omega

theorem iter_polyTime_measure (g : List Bool → List Bool)
    (c : Turing.TM2ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) g)
    (m : List Bool → ℕ) (a : ℕ)
    (hm : ∀ y : List Bool, m (g y) ≤ m y)
    (hg : ∀ y : List Bool, (g y).length ≤ y.length + m y)
    (ha : ∀ y : List Bool, m y ≤ a * y.length + a) :
    Nonempty (Turing.TM2ComputableInPolyTime PEqualNP.Library.encodePair
      (fun x : List Bool => x) (fun p : List Bool × List Bool => g^[p.2.length] p.1)) := by
  let e₀ : Bool → c.tm.Γ c.tm.k₀ := c.inputAlphabet.invFun
  let d₀ : c.tm.Γ c.tm.k₀ → Bool := c.inputAlphabet
  let e₁ : c.tm.Γ c.tm.k₁ → Bool := c.outputAlphabet
  let W : Polynomial ℕ :=
    Polynomial.X + Polynomial.X * (Polynomial.C a * Polynomial.X + Polynomial.C a)
  let T : Polynomial ℕ :=
    Polynomial.X * (c.time.comp W + Polynomial.C 2 * W + Polynomial.C 3) +
      Polynomial.C 2 * W + Polynomial.C 3 * Polynomial.X + Polynomial.C 5
  have hd : ∀ a, d₀ (e₀ a) = a := fun a => c.inputAlphabet.right_inv a
  have hrun : ∀ z : List Bool, ∃ (s : ℕ) (m : List (c.tm.Γ c.tm.k₁)),
      s ≤ c.time.eval z.length ∧
      (flip bind (TM2.step c.tm.m))^[s] (some (initList c.tm (z.map e₀))) =
        some (haltList c.tm m) ∧ m.map e₁ = g z := by
    intro z
    refine ⟨(c.outputsFun z).steps, List.map c.outputAlphabet.invFun (g z),
      (c.outputsFun z).steps_le_m, (c.outputsFun z).evals_in_steps, ?_⟩
    rw [List.map_map]
    conv_rhs => rw [← List.map_id (g z)]
    exact List.map_congr_left fun y _ => c.outputAlphabet.right_inv y
  have key : ∀ q : List Bool × List Bool, ∃ n, n ≤ T.eval (encodePair q).length ∧
      (flip bind (TM2.step (iterProg c.tm e₀ d₀ e₁)))^[n]
          (some (initList (iterM c.tm e₀ d₀ e₁) (encodePair q))) =
        some (haltList (iterM c.tm e₀ d₀ e₁) (g^[q.2.length] q.1)) := by
    rintro ⟨y, u⟩
    have hL : ∀ j ≤ u.length,
        (g^[j] y).length ≤ y.length + u.length * (a * y.length + a) := by
      intro j hj
      have h1 := (iterate_length_measure g m hm hg y j).2
      have h2 : j * m y ≤ u.length * (a * y.length + a) := Nat.mul_le_mul hj (ha y)
      omega
    obtain ⟨n, hn, hr⟩ := iter_run_bdd e₀ d₀ e₁ g c.time hd hrun y u
      (y.length + u.length * (a * y.length + a)) hL
    have hLV : y.length + u.length * (a * y.length + a) ≤
        (y.length + u.length) + (y.length + u.length) * (a * (y.length + u.length) + a) :=
      Nat.add_le_add (by omega) (Nat.mul_le_mul (by omega)
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _))
    have hp := eval_mono c.time hLV
    have hmul : u.length * (Polynomial.eval (y.length + u.length * (a * y.length + a)) c.time +
          2 * (y.length + u.length * (a * y.length + a)) + 3) ≤
        (y.length + u.length) * (Polynomial.eval
          ((y.length + u.length) + (y.length + u.length) * (a * (y.length + u.length) + a))
            c.time +
            2 * ((y.length + u.length) +
              (y.length + u.length) * (a * (y.length + u.length) + a)) + 3) :=
      Nat.mul_le_mul (by omega) (by omega)
    refine ⟨n, hn.trans ?_, hr⟩
    simp only [T, W, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_comp, encodePair_length]
    exact measure_arith _ _ _ _ _ _ hLV hmul
  exact ⟨{
    tm := iterM c.tm e₀ d₀ e₁
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := T
    outputsFun := fun q =>
      { steps := Classical.choose (key q)
        evals_in_steps := by
          have hm : ∀ (γ : Type) (l : List γ), List.map (Equiv.refl γ).invFun l = l :=
            fun γ l => by simp
          exact (congrArg (fun l => (flip bind (TM2.step (iterProg c.tm e₀ d₀ e₁)))^[
            Classical.choose (key q)] (some (initList (iterM c.tm e₀ d₀ e₁) l)))
            (hm _ (encodePair q))).trans ((Classical.choose_spec (key q)).2.trans
            (congrArg (fun l => some (haltList (iterM c.tm e₀ d₀ e₁) l))
              (hm _ (g^[q.2.length] q.1)).symm))
        steps_le_m := (Classical.choose_spec (key q)).1 } }⟩

theorem iter_polyTime (g : List Bool → List Bool)
    (c : Turing.TM2ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) g)
    (k : ℕ) (hk : ∀ y : List Bool, (g y).length ≤ y.length + k) :
    Nonempty (Turing.TM2ComputableInPolyTime PEqualNP.Library.encodePair
      (fun x : List Bool => x)
      (fun p : List Bool × List Bool => g^[p.2.length] p.1)) :=
  iter_polyTime_measure g c (fun _ => k) k (fun _ => le_rfl) hk
    (fun _ => Nat.le_add_left ..)

end Machines.Iter
namespace Machines

open Turing PEqualNP.Library

noncomputable def fstRun {Γ₀ Γ₁ Q : Type} (δ : Q → Γ₀ → Q × Option Γ₁) (fin : Q → Option Γ₁) :
    Q → List Γ₀ → List Γ₁
  | q, [] => (fin q).toList
  | q, a :: l => (δ q a).2.toList ++ fstRun δ fin (δ q a).1 l

noncomputable def fstRun2 {Γ₀ Γ₁ Q : Type} (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (fin : Q → Option Γ₁) :
    Q → List Γ₀ → List Γ₁
  | q, [] => (fin q).toList
  | q, a :: l => (δ q a).2.1.toList ++ (δ q a).2.2.toList ++ fstRun2 δ fin (δ q a).1 l

theorem fstRun_eq_fstRun2 {Γ₀ Γ₁ Q : Type} (δ : Q → Γ₀ → Q × Option Γ₁) (fin : Q → Option Γ₁)
    (q : Q) (l : List Γ₀) :
    fstRun δ fin q l = fstRun2 (fun q a => ((δ q a).1, (δ q a).2, none)) fin q l := by
  induction l generalizing q with
  | nil => rfl
  | cons a l ih => simp [fstRun, fstRun2, ih]

noncomputable abbrev TrK := Ordering

variable {Γ₀ Γ₁ Q : Type}

noncomputable abbrev TrΓ (Γ₀ Γ₁ Q : Type) : TrK → Type
  | Ordering.lt => Γ₀
  | Ordering.eq => Q × Option Γ₀
  | Ordering.gt => Γ₁

noncomputable abbrev TrS (Γ₀ Q : Type) : Type := Q × Option Γ₀ × Bool

noncomputable def trO1 (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (fin : Q → Option Γ₁) :
    Q × Option Γ₀ → Option Γ₁
  | (q, some a) => (δ q a).2.1
  | (q, none) => fin q

noncomputable def trO2 (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) : Q × Option Γ₀ → Option Γ₁
  | (q, some a) => (δ q a).2.2
  | (_, none) => none

noncomputable def trOut (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (fin : Q → Option Γ₁)
    (e : Q × Option Γ₀) : List Γ₁ :=
  (trO1 δ fin e).toList ++ (trO2 δ e).toList

noncomputable def trTrace (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) : Q → List Γ₀ → List (Q × Option Γ₀)
  | q, [] => [(q, none)]
  | q, a :: l => (q, some a) :: trTrace δ (δ q a).1 l

theorem trTrace_length (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (q : Q) (l : List Γ₀) :
    (trTrace δ q l).length = l.length + 1 := by
  induction l generalizing q with
  | nil => rfl
  | cons a l ih => simp [trTrace, ih]

theorem trTrace_out (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (fin : Q → Option Γ₁) (q : Q)
    (l : List Γ₀) : (trTrace δ q l).flatMap (trOut δ fin) = fstRun2 δ fin q l := by
  induction l generalizing q with
  | nil => simp [trTrace, trOut, trO1, trO2, fstRun2]
  | cons a l ih => simp [trTrace, trOut, trO1, trO2, fstRun2, ih]

noncomputable def trWrite (o : TrS Γ₀ Q → Option Γ₁) (d : Option Γ₁)
    (next : TM2.Stmt (TrΓ Γ₀ Γ₁ Q) Bool (TrS Γ₀ Q)) :
    TM2.Stmt (TrΓ Γ₀ Γ₁ Q) Bool (TrS Γ₀ Q) :=
  .branch (fun s => (o s).isSome)
    (match d with
      | some dd => .push Ordering.gt (fun s => (o s).getD dd) next
      | none => next)
    next

noncomputable def trProg (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (fin : Q → Option Γ₁) (q₀ : Q)
    (d : Option Γ₁) : Bool → TM2.Stmt (TrΓ Γ₀ Γ₁ Q) Bool (TrS Γ₀ Q)
  | false =>
    .pop Ordering.lt (fun s o => (s.1, o, o.isSome))
      (.branch (fun s => s.2.2)
        (.push Ordering.eq (fun s => (s.1, s.2.1))
          (.load (fun s => (match s.2.1 with
              | some a => (δ s.1 a).1
              | none => s.1, none, false))
            (.goto fun _ => false)))
        (.push Ordering.eq (fun s => (s.1, none))
          (.load (fun _ => (q₀, none, false)) (.goto fun _ => true))))
  | true =>
    .pop Ordering.eq (fun _ o => match o with
        | some e => (e.1, e.2, true)
        | none => (q₀, none, false))
      (.branch (fun s => s.2.2)
        (trWrite (fun s => trO2 δ (s.1, s.2.1)) d
          (trWrite (fun s => trO1 δ fin (s.1, s.2.1)) d (.goto fun _ => true)))
        .halt)

noncomputable def trM [Fintype Γ₀] [Fintype Q] (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁)
    (fin : Q → Option Γ₁) (q₀ : Q) (d : Option Γ₁) : FinTM2 where
  K := TrK
  k₀ := Ordering.lt
  k₁ := Ordering.gt
  Γ := TrΓ Γ₀ Γ₁ Q
  Λ := Bool
  main := false
  σ := TrS Γ₀ Q
  initialState := (q₀, none, false)
  Γk₀Fin := inferInstanceAs (Fintype Γ₀)
  m := trProg δ fin q₀ d

noncomputable def trSt (l : List Γ₀) (t : List (Q × Option Γ₀)) (u : List Γ₁) : ∀ k, List (TrΓ Γ₀ Γ₁ Q k)
  | Ordering.lt => l
  | Ordering.eq => t
  | Ordering.gt => u

theorem trSt_set_inp (l l' : List Γ₀) (t : List (Q × Option Γ₀)) (u : List Γ₁) :
    Function.update (trSt l t u) Ordering.lt l' = trSt l' t u := by
  funext k; cases k <;> simp [trSt]

theorem trSt_set_tmp (l : List Γ₀) (t t' : List (Q × Option Γ₀)) (u : List Γ₁) :
    Function.update (trSt l t u) Ordering.eq t' = trSt l t' u := by
  funext k; cases k <;> simp [trSt]

theorem trSt_set_out (l : List Γ₀) (t : List (Q × Option Γ₀)) (u u' : List Γ₁) :
    Function.update (trSt l t u) Ordering.gt u' = trSt l t u' := by
  funext k; cases k <;> simp [trSt]

theorem trSt_start (l : List Γ₀) :
    (trSt l [] [] : ∀ k, List (TrΓ Γ₀ Γ₁ Q k)) =
      Function.update (fun _ => [] : ∀ k, List (TrΓ Γ₀ Γ₁ Q k)) Ordering.lt l := by
  funext k; cases k <;> simp [trSt]

theorem trSt_end (u : List Γ₁) :
    (trSt [] [] u : ∀ k, List (TrΓ Γ₀ Γ₁ Q k)) =
      Function.update (fun _ => [] : ∀ k, List (TrΓ Γ₀ Γ₁ Q k)) Ordering.gt u := by
  funext k; cases k <;> simp [trSt]

noncomputable abbrev TrCfg (Γ₀ Γ₁ Q : Type) : Type := TM2.Cfg (TrΓ Γ₀ Γ₁ Q) Bool (TrS Γ₀ Q)

theorem trWrite_stepAux (o : TrS Γ₀ Q → Option Γ₁) (d : Option Γ₁) (hd : ∀ _ : Γ₁, d ≠ none)
    (next : TM2.Stmt (TrΓ Γ₀ Γ₁ Q) Bool (TrS Γ₀ Q)) (s : TrS Γ₀ Q) (l : List Γ₀)
    (t : List (Q × Option Γ₀)) (u : List Γ₁) :
    TM2.stepAux (trWrite o d next) s (trSt l t u) =
      TM2.stepAux next s (trSt l t ((o s).toList ++ u)) := by
  cases ho : o s with
  | none => cases d <;> simp [trWrite, TM2.stepAux, ho]
  | some y =>
    cases d with
    | none => exact absurd rfl (hd y)
    | some dd => simp [trWrite, TM2.stepAux, ho, trSt, trSt_set_out]

variable (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (fin : Q → Option Γ₁) (q₀ : Q)
  (d : Option Γ₁)

theorem trA_cons (s : TrS Γ₀ Q) (a : Γ₀) (l : List Γ₀) (t : List (Q × Option Γ₀))
    (u : List Γ₁) :
    TM2.step (trProg δ fin q₀ d) (⟨some false, s, trSt (a :: l) t u⟩ : TrCfg Γ₀ Γ₁ Q) =
      some ⟨some false, ((δ s.1 a).1, none, false), trSt l ((s.1, some a) :: t) u⟩ := by
  simp [TM2.step, trProg, TM2.stepAux, trSt, trSt_set_inp, trSt_set_tmp]

theorem trA_nil (s : TrS Γ₀ Q) (t : List (Q × Option Γ₀)) (u : List Γ₁) :
    TM2.step (trProg δ fin q₀ d) (⟨some false, s, trSt [] t u⟩ : TrCfg Γ₀ Γ₁ Q) =
      some ⟨some true, (q₀, none, false), trSt [] ((s.1, none) :: t) u⟩ := by
  simp [TM2.step, trProg, TM2.stepAux, trSt, trSt_set_inp, trSt_set_tmp]

theorem trB_cons (hd : ∀ _ : Γ₁, d ≠ none) (s : TrS Γ₀ Q) (e : Q × Option Γ₀)
    (t : List (Q × Option Γ₀)) (u : List Γ₁) :
    TM2.step (trProg δ fin q₀ d) (⟨some true, s, trSt [] (e :: t) u⟩ : TrCfg Γ₀ Γ₁ Q) =
      some ⟨some true, (e.1, e.2, true), trSt [] t (trOut δ fin e ++ u)⟩ := by
  simp only [TM2.step, trProg, TM2.stepAux]
  have e1 : (trSt [] (e :: t) u : ∀ k, List (TrΓ Γ₀ Γ₁ Q k)) Ordering.eq = e :: t := rfl
  rw [e1]
  simp only [List.head?_cons, List.tail_cons, Bool.cond_true]
  rw [trSt_set_tmp, trWrite_stepAux _ _ hd, trWrite_stepAux _ _ hd]
  simp [TM2.stepAux, trOut]

theorem trB_nil (s : TrS Γ₀ Q) (u : List Γ₁) :
    TM2.step (trProg δ fin q₀ d) (⟨some true, s, trSt [] [] u⟩ : TrCfg Γ₀ Γ₁ Q) =
      some ⟨none, (q₀, none, false), trSt [] [] u⟩ := by
  simp [TM2.step, trProg, TM2.stepAux, trSt, trSt_set_tmp]

theorem trLoopA (u : List Γ₁) :
    ∀ (l : List Γ₀) (t : List (Q × Option Γ₀)) (s : TrS Γ₀ Q),
      (flip bind (TM2.step (trProg δ fin q₀ d)))^[l.length + 1]
          (some (⟨some false, s, trSt l t u⟩ : TrCfg Γ₀ Γ₁ Q)) =
        some ⟨some true, (q₀, none, false), trSt [] ((trTrace δ s.1 l).reverse ++ t) u⟩ := by
  intro l
  induction l with
  | nil => intro t s; exact trA_nil δ fin q₀ d s t u
  | cons a l ih =>
    intro t s
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (trProg δ fin q₀ d))
        (some (⟨some false, s, trSt (a :: l) t u⟩ : TrCfg Γ₀ Γ₁ Q)) =
        some ⟨some false, ((δ s.1 a).1, none, false), trSt l ((s.1, some a) :: t) u⟩ :=
      trA_cons δ fin q₀ d s a l t u
    rw [e, ih]
    simp [trTrace]

theorem trLoopB (hd : ∀ _ : Γ₁, d ≠ none) :
    ∀ (t : List (Q × Option Γ₀)) (u : List Γ₁) (s : TrS Γ₀ Q),
      (flip bind (TM2.step (trProg δ fin q₀ d)))^[t.length + 1]
          (some (⟨some true, s, trSt [] t u⟩ : TrCfg Γ₀ Γ₁ Q)) =
        some ⟨none, (q₀, none, false), trSt [] [] (t.reverse.flatMap (trOut δ fin) ++ u)⟩ := by
  intro t
  induction t with
  | nil => intro u s; exact trB_nil δ fin q₀ d s u
  | cons e t ih =>
    intro u s
    rw [List.length_cons, Function.iterate_succ_apply]
    have e' : flip bind (TM2.step (trProg δ fin q₀ d))
        (some (⟨some true, s, trSt [] (e :: t) u⟩ : TrCfg Γ₀ Γ₁ Q)) =
        some ⟨some true, (e.1, e.2, true), trSt [] t (trOut δ fin e ++ u)⟩ :=
      trB_cons δ fin q₀ d hd s e t u
    rw [e', ih]
    simp [List.flatMap_append]

theorem trM_run [Fintype Γ₀] [Fintype Q] (hd : ∀ _ : Γ₁, d ≠ none) (l : List Γ₀) :
    (flip bind (TM2.step (trProg δ fin q₀ d)))^[l.length + 1 + 1 + (l.length + 1)]
        (some (initList (trM δ fin q₀ d) l)) =
      some (haltList (trM δ fin q₀ d) (fstRun2 δ fin q₀ l)) := by
  refine (congrArg (fun c => (flip bind (TM2.step (trProg δ fin q₀ d)))^[l.length + 1 + 1 +
    (l.length + 1)] (some c)) (initList_eq (trM δ fin q₀ d) l)).trans
    (Eq.trans ?_ (congrArg some (haltList_eq (trM δ fin q₀ d) (fstRun2 δ fin q₀ l))).symm)
  show (flip bind (TM2.step (trProg δ fin q₀ d)))^[l.length + 1 + 1 + (l.length + 1)]
    (some (⟨some false, (q₀, none, false), Function.update (fun _ => []) Ordering.lt l⟩ :
      TrCfg Γ₀ Γ₁ Q)) =
    some (⟨none, (q₀, none, false), Function.update (fun _ => []) Ordering.gt (fstRun2 δ fin q₀ l)⟩ :
      TrCfg Γ₀ Γ₁ Q)
  have hA : (flip bind (TM2.step (trProg δ fin q₀ d)))^[l.length + 1]
      (some (⟨some false, (q₀, none, false), trSt l [] []⟩ : TrCfg Γ₀ Γ₁ Q)) =
      some ⟨some true, (q₀, none, false), trSt [] (trTrace δ q₀ l).reverse []⟩ := by
    have := trLoopA δ fin q₀ d [] l [] (q₀, none, false)
    rw [List.append_nil] at this
    exact this
  have hB : (flip bind (TM2.step (trProg δ fin q₀ d)))^[l.length + 1 + 1]
      (some (⟨some true, (q₀, none, false), trSt [] (trTrace δ q₀ l).reverse []⟩ :
        TrCfg Γ₀ Γ₁ Q)) =
      some ⟨none, (q₀, none, false), trSt [] [] (fstRun2 δ fin q₀ l)⟩ := by
    have := trLoopB δ fin q₀ d hd (trTrace δ q₀ l).reverse [] (q₀, none, false)
    rw [List.length_reverse, trTrace_length, List.reverse_reverse, trTrace_out,
      List.append_nil] at this
    exact this
  rw [Function.iterate_add_apply, ← trSt_start, hA, hB, trSt_end]

theorem fst2_polyTime {α β αΓ βΓ Q : Type} [Fintype αΓ] [Fintype Q] (ea : α → List αΓ)
    (eb : β → List βΓ) (f : α → β) (δ : Q → αΓ → Q × Option βΓ × Option βΓ)
    (fin : Q → Option βΓ) (q₀ : Q) (h : ∀ a, eb (f a) = fstRun2 δ fin q₀ (ea a)) :
    Nonempty (Turing.TM2ComputableInPolyTime ea eb f) := by
  classical
  let d : Option βΓ := if h : Nonempty βΓ then some (Classical.choice h) else none
  have hd : ∀ _ : βΓ, d ≠ none := by
    intro y
    have hn : Nonempty βΓ := ⟨y⟩
    simp [d, hn]
  exact ⟨{
    tm := trM δ fin q₀ d
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 3
    outputsFun := fun a =>
      { steps := (ea a).length + 1 + 1 + ((ea a).length + 1)
        evals_in_steps := by
          have hm : ∀ (γ : Type) (l : List γ), List.map (Equiv.refl γ).invFun l = l :=
            fun γ l => by simp
          have := trM_run δ fin q₀ d hd (ea a)
          exact (congrArg (fun l => (flip bind (TM2.step (trProg δ fin q₀ d)))^[(ea a).length +
            1 + 1 + ((ea a).length + 1)] (some (initList (trM δ fin q₀ d) l)))
            (hm αΓ (ea a))).trans
            (this.trans (congrArg (fun l => some (haltList (trM δ fin q₀ d) l))
              ((h a).symm.trans (hm βΓ (eb (f a))).symm)))
        steps_le_m := by
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X]
          omega } }⟩

theorem fst_polyTime {α β αΓ βΓ Q : Type} [Fintype αΓ] [Fintype Q] (ea : α → List αΓ)
    (eb : β → List βΓ) (f : α → β) (δ : Q → αΓ → Q × Option βΓ) (fin : Q → Option βΓ) (q₀ : Q)
    (h : ∀ a, eb (f a) = fstRun δ fin q₀ (ea a)) :
    Nonempty (Turing.TM2ComputableInPolyTime ea eb f) :=
  fst2_polyTime ea eb f (fun q a => ((δ q a).1, (δ q a).2, none)) fin q₀
    (fun a => (h a).trans (fstRun_eq_fstRun2 δ fin q₀ (ea a)))

end Machines
namespace Table

open PEqualNP.UniformTemplate

private theorem maskBit (N : ℕ) (p : ℕ → Bool) (i : ℕ) :
    (maskOf N p).testBit i = (decide (i < N) && p i) := by
  induction N with
  | zero => simp [maskOf]
  | succ N ih =>
    unfold maskOf at ih ⊢
    simp only [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    simp only [Nat.one_shiftLeft] at ih ⊢
    by_cases he : i = N
    · subst i
      cases h : p N <;> simp [h,ih]
    · have hi : (i < N+1) ↔ i < N := by omega
      cases h : p N <;> simp [ih,Ne.symm he,hi]

private noncomputable def entries (N : ℕ) (p : ℕ → Bool) := (List.range N).map p

private noncomputable def rowOf (N m : ℕ) := entries N m.testBit

private theorem entryAt (N i : ℕ) (p : ℕ → Bool) :
    (entries N p).getD i false = (decide (i < N) && p i) := by
  by_cases h : i < N
  · simp [entries,List.getD_eq_getElem?_getD,h]
  · rw [List.getD_eq_default _ _ (by simpa [entries] using (Nat.le_of_not_gt h))]
    simp [h]

private theorem bounded_mask (N : ℕ) (p : ℕ → Bool) : maskOf N p < 2^N := by
  induction N with
  | zero => simp [maskOf]
  | succ N ih =>
    unfold maskOf at ih ⊢
    simp only [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    have hp : 2^N < 2^(N+1) := Nat.pow_lt_pow_right (by decide) (by omega)
    split
    · rw [Nat.one_shiftLeft]
      exact Nat.or_lt_two_pow (ih.trans hp) hp
    · exact ih.trans hp

private noncomputable def lookup (v : List (List Bool)) (i t : ℕ) := (v.getD (i-1) []).getD t false

private theorem lookup_eq {v : List ℕ} {N : ℕ} (h : ∀ w ∈ v, w < 2^N) (i t : ℕ) :
    lookup (v.map (rowOf N)) i t = (getRel v i).testBit t := by
  unfold lookup getRel
  by_cases hi : i-1 < v.length
  · rw [List.getD_eq_getElem (v.map (rowOf N)) [] (by simpa using hi),
      List.getD_eq_getElem v 0 hi,List.getElem_map]
    change (entries N _).getD t false = _
    rw [entryAt]
    by_cases ht : t < N
    · simp [ht]
    · have hpow : 2^N ≤ 2^t := Nat.pow_le_pow_right (by decide) (by omega)
      simp [ht,Nat.testBit_lt_two_pow ((h _ (List.getElem_mem hi)).trans_le hpow)]
  · rw [List.getD_eq_default v 0 (by omega),
      List.getD_eq_default (v.map (rowOf N)) [] (by simpa using (Nat.le_of_not_gt hi))]
    simp

noncomputable def tableRule (n r : ℕ) (edge : ℕ → ℕ → Bool) (prv cur : List (List Bool)) (rule : Rule) :=
  entries (n^r) (fun t => match rule with
    | .E a b => edge (dig n t a) (dig n t b)
    | .eq a b => dig n t a == dig n t b
    | .lt a b => decide (dig n t a < dig n t b)
    | .and i j => lookup cur i t && lookup cur j t
    | .or i j => lookup cur i t || lookup cur j t
    | .not i => !lookup cur i t
    | .ex a i => (List.range n).any fun v => lookup cur i (setDig n t a v)
    | .prev i => lookup prv i t)

private theorem entries_congr {N : ℕ} {f g : ℕ → Bool} (h : ∀ t < N, f t = g t) :
    entries N f = entries N g :=
  List.map_congr_left (fun t ht => h t (List.mem_range.mp ht))

private theorem getRel_lt {N : ℕ} {l : List ℕ} (h : ∀ w ∈ l, w < 2^N) (i : ℕ) :
    getRel l i < 2^N := by
  unfold getRel
  by_cases hi : i-1 < l.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]
    exact Nat.pow_pos (by decide)

private theorem rule_lt (n r m : ℕ) {prv cur : List ℕ}
    (hp : ∀ w ∈ prv, w < 2^(n^r)) (hc : ∀ w ∈ cur, w < 2^(n^r)) (rl : Rule) :
    evalRule n r m prv cur rl < 2^(n^r) := by
  cases rl <;> simp only [evalRule]
  all_goals first
    | apply bounded_mask
    | exact getRel_lt hp _
    | exact Nat.and_lt_two_pow _ (getRel_lt hc _)
    | exact Nat.or_lt_two_pow (getRel_lt hc _) (getRel_lt hc _)
    | exact Nat.xor_lt_two_pow (by have := Nat.two_pow_pos (n^r); omega) (getRel_lt hc _)

private theorem rule_correct (n r m : ℕ) {prv cur : List ℕ}
    (hp : ∀ w ∈ prv, w < 2^(n^r)) (hc : ∀ w ∈ cur, w < 2^(n^r)) (rl : Rule) :
    tableRule n r (adj m) (prv.map (rowOf (n^r))) (cur.map (rowOf (n^r))) rl =
      rowOf (n^r) (evalRule n r m prv cur rl) := by
  apply entries_congr
  intro t ht
  cases rl <;> simp [evalRule,maskBit,ht,lookup_eq hp,lookup_eq hc,Nat.testBit_and,
    Nat.testBit_xor,Nat.testBit_two_pow_sub_one]

noncomputable def tableRound (n r : ℕ) (edge : ℕ → ℕ → Bool) (rules : List Rule)
    (prv : List (List Bool)) : List (List Bool) :=
  rules.foldl (fun cur rl => cur ++ [tableRule n r edge prv cur rl]) []

private theorem fold_correct (n r m : ℕ) (rules : List Rule) (prv cur : List ℕ)
    (hp : ∀ w ∈ prv, w < 2^(n^r)) (hc : ∀ w ∈ cur, w < 2^(n^r)) :
    let N := n^r
    let out := rules.foldl (fun c rl => c ++ [evalRule n r m prv c rl]) cur
    (∀ w ∈ out, w < 2^N) ∧
      rules.foldl (fun c rl => c ++ [tableRule n r (adj m) (prv.map (rowOf N)) c rl])
        (cur.map (rowOf N)) = out.map (rowOf N) := by
  induction rules generalizing cur with
  | nil => exact ⟨hc,rfl⟩
  | cons rl rules ih =>
    have hh : ∀ w ∈ cur ++ [evalRule n r m prv cur rl], w < 2^(n^r) := by
      intro w hw
      simp only [List.mem_append,List.mem_singleton] at hw
      rcases hw with hw | rfl
      · exact hc _ hw
      · exact rule_lt n r m hp hc rl
    simpa only [List.foldl_cons,List.map_append,List.map_singleton,rule_correct n r m hp hc]
      using ih _ hh

noncomputable def tableIter (n r : ℕ) (edge : ℕ → ℕ → Bool) (rules : List Rule) :
    ℕ → List (List Bool) → List (List Bool)
  | 0, s => s
  | k+1, s => tableIter n r edge rules k (tableRound n r edge rules s)

private theorem iter_correct (n r m : ℕ) (rules : List Rule) (k : ℕ)
    (prv : List ℕ) (hp : ∀ w ∈ prv, w < 2^(n^r)) :
    (∀ w ∈ iter n r m rules k prv, w < 2^(n^r)) ∧
      tableIter n r (adj m) rules k (prv.map (rowOf (n^r))) =
        (iter n r m rules k prv).map (rowOf (n^r)) := by
  induction k generalizing prv with
  | zero => exact ⟨hp,rfl⟩
  | succ k ih =>
    have hf := fold_correct n r m rules prv [] hp (by simp)
    obtain ⟨hs,he⟩ := ih (round n r m rules prv) hf.1
    refine ⟨hs,?_⟩
    change tableIter n r (adj m) rules k _ = _
    exact (congrArg (tableIter n r (adj m) rules k) hf.2).trans he

noncomputable def tableAnswer (n r : ℕ) (edge : ℕ → ℕ → Bool) (rules : List Rule) :=
  let N := n^r
  let init := rules.map fun _ => List.replicate N false
  let s := tableIter n r edge rules (rules.length*N) init
  (List.range N).all fun t => lookup s rules.length t

theorem tableAnswer_eq (n r m : ℕ) (rules : List Rule) :
    tableAnswer n r (adj m) rules = answer n r m rules := by
  let N := n^r
  let prv := rules.map fun _ => (0 : ℕ)
  let s := iter n r m rules (rules.length*N) prv
  have hp : ∀ w ∈ prv, w < 2^N := by simp [prv]
  have hh := iter_correct n r m rules (rules.length*N) prv hp
  have hi : prv.map (rowOf N) = rules.map (fun _ => List.replicate N false) := by
    have hz : Nat.testBit 0 = fun _ => false := by funext i; simp
    simp [prv,rowOf,entries,hz]
  unfold tableAnswer answer
  change ((List.range N).all fun t => lookup (tableIter n r (adj m) rules _ _) rules.length t)
    = (getRel s rules.length == 2 ^ N - 1)
  rw [←hi,hh.2]
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,List.mem_range,lookup_eq hh.1,beq_iff_eq]
  change (∀ i < N, (getRel s rules.length).testBit i = true) ↔ getRel s rules.length = 2^N-1
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hi : i < N
    · simp [hi,h i hi]
    · have hh' := (getRel_lt (l := s) hh.1 rules.length).trans_le
          (Nat.pow_le_pow_right (by decide) (show N ≤ i by omega))
      simp [hi,Nat.testBit_lt_two_pow hh']
  · intro h i hi'
    simp [h,Nat.testBit_two_pow_sub_one,hi']

noncomputable def pairBits (a b : List Bool) := List.replicate a.length true ++ false :: (a ++ b)

noncomputable def unpair (s : List Bool) : List Bool × List Bool :=
  let n := (s.takeWhile id).length
  let rest := (s.dropWhile id).tail
  (rest.take n, rest.drop n)

private theorem unpair_pair (a b : List Bool) : unpair (pairBits a b) = (a,b) := by
  simp [unpair,pairBits]

noncomputable def writeRows : List (List Bool) → List Bool
  | [] => []
  | a::l => pairBits a (writeRows l)

noncomputable def readRows : ℕ → List Bool → List (List Bool)
  | 0, _ => []
  | k+1, s => (unpair s).1 :: readRows k (unpair s).2

private theorem rows_read (s : List (List Bool)) : readRows s.length (writeRows s) = s := by
  induction s with
  | nil => rfl
  | cons a s ih => simp only [List.length_cons,writeRows,readRows,unpair_pair,ih]

private theorem rows_length {N : ℕ} (s : List (List Bool)) (h : ∀ a ∈ s, a.length = N) :
    (writeRows s).length = s.length * (2*N+1) := by
  induction s with
  | nil => simp [writeRows]
  | cons a s ih =>
    have hh := ih (fun l hl => h l (by simp [hl]))
    have ha := h a (by simp)
    simp only [writeRows,pairBits,List.length_append,List.length_replicate,List.length_cons,
      hh,ha,Nat.succ_mul]
    omega

private theorem fold_shape (n r : ℕ) (e : ℕ → ℕ → Bool) (rs : List Rule)
    (prv cur : List (List Bool)) (h : ∀ a ∈ cur, a.length = n^r) :
    let out := rs.foldl (fun acc rule => acc ++ [tableRule n r e prv acc rule]) cur
    out.length = rs.length + cur.length ∧ ∀ a ∈ out, a.length = n^r := by
  induction rs generalizing cur with
  | nil => exact ⟨by simp,h⟩
  | cons rule rs ih =>
    have hh : ∀ a ∈ cur ++ [tableRule n r e prv cur rule], a.length = n^r := by
      intro a ha
      simp only [List.mem_append,List.mem_singleton] at ha
      rcases ha with ha | rfl
      · exact h _ ha
      · simp [tableRule,entries]
    obtain ⟨hl,he⟩ := ih _ hh
    exact ⟨by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hl,he⟩

noncomputable def packed (n : List Bool → ℕ) (r : ℕ) (rs : List Rule) (g : List Bool)
    (state : List (List Bool)) : List Bool :=
  ((List.range ((n g)^r)).all fun t => lookup state rs.length t) :: pairBits g (writeRows state)

noncomputable def oneStep (n : List Bool → ℕ) (edge : List Bool → ℕ → ℕ → Bool)
    (r : ℕ) (rs : List Rule) (s : List Bool) : List Bool :=
  let (g, state) := unpair s.tail
  let out := tableRound (n g) r (edge g) rs (readRows rs.length state)
  (packed n r rs g out).take s.length

private theorem frame_iter (n : List Bool → ℕ) (edge : List Bool → ℕ → ℕ → Bool)
    (r : ℕ) (rs : List Rule) (g : List Bool) (t : ℕ) (prv : List (List Bool))
    (hl : prv.length = rs.length) (hp : ∀ a ∈ prv, a.length = (n g)^r) :
    (oneStep n edge r rs)^[t] (packed n r rs g prv) =
      packed n r rs g (tableIter (n g) r (edge g) rs t prv) := by
  induction t generalizing prv with
  | zero => rfl
  | succ t ih =>
    let out := tableRound (n g) r (edge g) rs prv
    obtain ⟨h₁,h₂⟩ := fold_shape (n g) r (edge g) rs prv [] (by simp)
    have ho : out.length = rs.length := by simpa only [out,tableRound,List.length_nil,Nat.add_zero] using h₁
    have hh : (packed n r rs g out).length ≤ (packed n r rs g prv).length := by
      simp only [packed,pairBits,List.length_append,List.length_cons,rows_length _ hp,
        rows_length out h₂,hl,ho,le_refl]
    have hs : oneStep n edge r rs (packed n r rs g prv) = packed n r rs g out := by
      unfold oneStep
      rw [show (packed n r rs g prv).tail = pairBits g (writeRows prv) from rfl,unpair_pair]
      dsimp only
      rw [show readRows rs.length (writeRows prv) = prv by simpa only [hl] using rows_read prv]
      exact List.take_of_length_le hh
    rw [Function.iterate_succ_apply,hs]
    exact ih out ho h₂

noncomputable def initial (n : List Bool → ℕ) (r : ℕ) (rs : List Rule) (g : List Bool) :
    List Bool × List Bool :=
  let N := (n g)^r
  (packed n r rs g (rs.map fun _ => List.replicate N false),
    List.replicate (rs.length*N) true)

theorem eval_run (n : List Bool → ℕ) (edge : List Bool → ℕ → ℕ → Bool)
    (r : ℕ) (rs : List Rule) (g : List Bool) :
    let p := initial n r rs g
    (((oneStep n edge r rs)^[p.2.length]) p.1).headD false =
      tableAnswer (n g) r (edge g) rs := by
  let N := (n g)^r
  let prv := rs.map (fun _ => List.replicate N false)
  have hl : prv.length = rs.length := by simp [prv]
  have hp : ∀ a ∈ prv, a.length = N := by simp [prv]
  simp only [initial,List.length_replicate]
  change ((oneStep n edge r rs)^[rs.length*N] (packed n r rs g prv)).headD false = _
  rw [frame_iter n edge r rs g _ prv hl hp]
  rfl

private noncomputable def readBit (q : Option Bool) (b : Bool) : Option Bool × Option Bool :=
  (some (q.getD b),none)

private theorem read_time : Library.ComputableInPolyTime id Computability.encodeBool
    (fun s : List Bool => s.headD false) := by
  let stop (q : Option Bool) := some (q.getD false)
  have hh (s : List Bool) (b : Bool) : Machines.fstRun readBit stop (some b) s = [b] := by
    induction s with
    | nil => rfl
    | cons a s ih => exact ih
  apply Machines.fst_polyTime _ _ _ readBit stop none
  intro s
  cases s with
  | nil => rfl
  | cons b s => exact (hh s b).symm

theorem eval_poly_of_parts (n : List Bool → ℕ) (edge : List Bool → ℕ → ℕ → Bool)
    (r : ℕ) (rs : List Rule)
    (initTime : Library.ComputableInPolyTime id Library.encodePair (initial n r rs))
    (stepTime : Library.ComputableInPolyTime id id (oneStep n edge r rs))
    :
    Library.ComputableInPolyTime id Computability.encodeBool
      (fun g => tableAnswer (n g) r (edge g) rs) := by
  obtain ⟨ci⟩ := initTime
  obtain ⟨cs⟩ := stepTime
  obtain ⟨ce⟩ := read_time
  let step := oneStep n edge r rs
  have hg (s : List Bool) : (step s).length ≤ s.length + 0 := by
    simp [step,oneStep]
  obtain ⟨ct⟩ := Machines.Iter.iter_polyTime step cs 0 hg
  obtain ⟨cm⟩ := Machines.comp_polyTime _ _ _ _ _ ci ct
  have hc := Machines.comp_polyTime _ _ _ _ _ cm ce
  have he : (fun g => tableAnswer (n g) r (edge g) rs) =
      fun g => (step^[(initial n r rs g).2.length] (initial n r rs g).1).headD false :=
    funext (fun s => (eval_run n edge r rs s).symm)
  rw [he]
  exact hc

private theorem rule_edge_congr {n r : ℕ} (hn : 0 < n) {e f : ℕ → ℕ → Bool}
    (h : ∀ u v, u < n → v < n → e u v = f u v) (prv cur : List (List Bool)) (rl : Rule) :
    tableRule n r e prv cur rl = tableRule n r f prv cur rl := by
  cases rl <;> try rfl
  apply entries_congr
  intro t _
  apply h <;> exact Nat.mod_lt _ hn

theorem answer_edge_congr {n : ℕ} (hn : 0 < n) (r : ℕ) (rs : List Rule) {e f : ℕ → ℕ → Bool}
    (h : ∀ u v, u < n → v < n → e u v = f u v) :
    tableAnswer n r e rs = tableAnswer n r f rs := by
  have hs (prv : List (List Bool)) : tableRound n r e rs prv = tableRound n r f rs prv := by
    simp only [tableRound,rule_edge_congr hn h]
  have ht (k : ℕ) (s : List (List Bool)) : tableIter n r e rs k s = tableIter n r f rs k s := by
    induction k generalizing s with
    | zero => rfl
    | succ k ih => simp only [tableIter,hs,ih]
  simp only [tableAnswer,ht]

end Table

namespace Machines
open PEqualNP.Library

open Turing

noncomputable abbrev FX := Bool × Bool
noncomputable abbrev FL := Option (Bool × Bool)

variable (M : FinTM2)

noncomputable abbrev FstΓ : M.K ⊕ FX → Type
  | Sum.inl k => M.Γ k
  | Sum.inr (false,false) => Bool ⊕ Bool
  | Sum.inr (false,true) => Bool
  | Sum.inr (true,false) => Bool
  | Sum.inr (true,true) => Bool ⊕ Bool

noncomputable abbrev FstΛ : Type := M.Λ ⊕ FL

noncomputable abbrev Fstσ : Type := M.σ × Option (Bool ⊕ Bool)

variable {M}

noncomputable def trF : TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (FstΓ M) (FstΛ M) (Fstσ M)
  | .push k f q => .push (Sum.inl k) (fun s => f s.1) (trF q)
  | .peek k f q => .peek (Sum.inl k) (fun s o => (f s.1 o, s.2)) (trF q)
  | .pop k f q => .pop (Sum.inl k) (fun s o => (f s.1 o, s.2)) (trF q)
  | .load a q => .load (fun s => (a s.1, s.2)) (trF q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (trF q₁) (trF q₂)
  | .goto f => .goto (fun s => Sum.inl (f s.1))
  | .halt => .goto (fun _ => Sum.inr (some (false,true)))

variable (M)

noncomputable def firstProg (e₀ : Bool → M.Γ M.k₀) (e₁ : M.Γ M.k₁ → Bool) :
    FstΛ M → TM2.Stmt (FstΓ M) (FstΛ M) (Fstσ M)
  | Sum.inl l => trF (M.m l)
  | Sum.inr none =>
    .pop (Sum.inr (false,false)) (fun s o => (s.1, o))
      (.branch (fun s => s.2.isSome)
        (.branch (fun s => isFst s.2)
          (.push (Sum.inr (true,false)) (fun s => bit s.2) (.goto fun _ => Sum.inr none))
          (.push (Sum.inr (false,true)) (fun s => bit s.2) (.goto fun _ => Sum.inr none)))
        (.goto fun _ => Sum.inr (some (false,false))))
  | Sum.inr (some (false,false)) =>
    .pop (Sum.inr (true,false)) (fun s o => (s.1, o.map Sum.inl))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inl M.k₀) (fun s => e₀ (bit s.2)) (.goto fun _ => Sum.inr (some (false,false))))
        (.goto fun _ => Sum.inl M.main))
  | Sum.inr (some (false,true)) =>
    .pop (Sum.inr (false,true)) (fun s o => (s.1, o.map Sum.inl))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inr (true,true)) (fun s => Sum.inr (bit s.2)) (.goto fun _ => Sum.inr (some (false,true))))
        (.goto fun _ => Sum.inr (some (true,false))))
  | Sum.inr (some (true,false)) =>
    .pop (Sum.inl M.k₁) (fun s o => (s.1, o.map fun y => Sum.inl (e₁ y)))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inr (true,false)) (fun s => bit s.2) (.goto fun _ => Sum.inr (some (true,false))))
        (.goto fun _ => Sum.inr (some (true,true))))
  | Sum.inr (some (true,true)) =>
    .pop (Sum.inr (true,false)) (fun s o => (s.1, o.map Sum.inl))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inr (true,true)) (fun s => Sum.inl (bit s.2)) (.goto fun _ => Sum.inr (some (true,true))))
        .halt)

noncomputable def firstM (e₀ : Bool → M.Γ M.k₀) (e₁ : M.Γ M.k₁ → Bool) : FinTM2 :=
  haveI := M.kFin
  haveI := M.ΛFin
  haveI := M.σFin
  { K := M.K ⊕ FX
    k₀ := Sum.inr (false,false)
    k₁ := Sum.inr (true,true)
    Γ := FstΓ M
    Λ := FstΛ M
    main := Sum.inr none
    σ := Fstσ M
    initialState := (M.initialState, none)
    Γk₀Fin := inferInstanceAs (Fintype (Bool ⊕ Bool))
    m := firstProg M e₀ e₁ }

variable {M}

noncomputable def fstk (S : ∀ k, List (M.Γ k)) (i : List (Bool ⊕ Bool)) (w t : List Bool)
    (o : List (Bool ⊕ Bool)) : ∀ k, List (FstΓ M k)
  | Sum.inl k => S k
  | Sum.inr (false,false) => i
  | Sum.inr (false,true) => w
  | Sum.inr (true,false) => t
  | Sum.inr (true,true) => o

section fstk

variable (S : ∀ k, List (M.Γ k)) (i : List (Bool ⊕ Bool)) (w t : List Bool)
  (o : List (Bool ⊕ Bool))

theorem fstk_set_M (k : M.K) (x : List (M.Γ k)) :
    Function.update (fstk S i w t o) (Sum.inl k) x = fstk (Function.update S k x) i w t o := by
  funext j
  rcases j with j | j
  · by_cases h : j = k
    · subst h
      rw [Function.update_self]
      show x = Function.update S j x j
      rw [Function.update_self]
    · rw [Function.update_of_ne (by simpa using h)]
      show S j = Function.update S k x j
      rw [Function.update_of_ne h]
  · rw [Function.update_of_ne (by simp)]; rcases j with ⟨(_ | _),(_ | _)⟩ <;> rfl

theorem fstk_set_I (i' : List (Bool ⊕ Bool)) :
    Function.update (fstk S i w t o) (Sum.inr (false,false)) i' = fstk S i' w t o := by
  funext j
  rcases j with j | ⟨(_ | _),(_ | _)⟩
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl

theorem fstk_set_W (w' : List Bool) :
    Function.update (fstk S i w t o) (Sum.inr (false,true)) w' = fstk S i w' t o := by
  funext j
  rcases j with j | ⟨(_ | _),(_ | _)⟩
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl

theorem fstk_set_T (t' : List Bool) :
    Function.update (fstk S i w t o) (Sum.inr (true,false)) t' = fstk S i w t' o := by
  funext j
  rcases j with j | ⟨(_ | _),(_ | _)⟩
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl

theorem fstk_set_O (o' : List (Bool ⊕ Bool)) :
    Function.update (fstk S i w t o) (Sum.inr (true,true)) o' = fstk S i w t o' := by
  funext j
  rcases j with j | ⟨(_ | _),(_ | _)⟩
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl

end fstk

noncomputable abbrev FCfg1 (M : FinTM2) : Type := TM2.Cfg (FstΓ M) (FstΛ M) (Fstσ M)

noncomputable def embF (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (w t : List Bool)
    (o : List (Bool ⊕ Bool)) (c : TM2.Cfg M.Γ M.Λ M.σ) : FCfg1 M :=
  ⟨some (c.l.elim (Sum.inr (some (false,true))) Sum.inl), (c.var, b), fstk c.stk i w t o⟩

theorem simF (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (w t : List Bool)
    (o : List (Bool ⊕ Bool)) (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (S : ∀ k, List (M.Γ k)) :
    TM2.stepAux (trF q) ((v, b) : Fstσ M) (fstk S i w t o) =
      embF b i w t o (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    have := ih v (Function.update S k (f v :: S k))
    rw [← fstk_set_M] at this
    exact this
  | peek k f q ih => exact ih _ _
  | pop k f q ih =>
    have := ih (f v (S k).head?) (Function.update S k (S k).tail)
    rw [← fstk_set_M] at this
    exact this
  | load a q ih => exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [trF, TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f => rfl
  | halt => rfl

theorem stepF (e₀ : Bool → M.Γ M.k₀) (e₁ : M.Γ M.k₁ → Bool) (b : Option (Bool ⊕ Bool))
    (i : List (Bool ⊕ Bool)) (w t : List Bool) (o : List (Bool ⊕ Bool))
    (c c' : TM2.Cfg M.Γ M.Λ M.σ) (h : TM2.step M.m c = some c') :
    TM2.step (firstProg M e₀ e₁) (embF b i w t o c) = some (embF b i w t o c') := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => simp [TM2.step] at h
  | some l =>
    simp only [TM2.step, Option.some.injEq] at h
    subst h
    exact congrArg some (simF b i w t o (M.m l) v S)

end Machines

namespace Machines
open PEqualNP.Library

open Turing

variable {M : FinTM2} (e₀ : Bool → M.Γ M.k₀) (e₁ : M.Γ M.k₁ → Bool)

section fstk
variable (S : ∀ k, List (M.Γ k)) (i : List (Bool ⊕ Bool)) (w t : List Bool)
  (o : List (Bool ⊕ Bool))
@[simp] theorem fstk_M (k : M.K) : fstk S i w t o (Sum.inl k) = S k := rfl
@[simp] theorem fstk_I : fstk S i w t o (Sum.inr (false,false)) = i := rfl
@[simp] theorem fstk_W : fstk S i w t o (Sum.inr (false,true)) = w := rfl
@[simp] theorem fstk_T : fstk S i w t o (Sum.inr (true,false)) = t := rfl
@[simp] theorem fstk_O : fstk S i w t o (Sum.inr (true,true)) = o := rfl
end fstk

variable (v : M.σ) (S : ∀ k, List (M.Γ k)) (w : List Bool) (o : List (Bool ⊕ Bool))

theorem f1_inl (b : Option (Bool ⊕ Bool)) (a : Bool) (i : List (Bool ⊕ Bool)) (t : List Bool) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr none), (v, b), fstk S (Sum.inl a :: i) w t o⟩ : FCfg1 M) =
      some ⟨some (Sum.inr none), (v, some (Sum.inl a)), fstk S i w (a :: t) o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_I, fstk_set_T, isFst, bit]

theorem f1_inr (b : Option (Bool ⊕ Bool)) (a : Bool) (i : List (Bool ⊕ Bool)) (t : List Bool) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr none), (v, b), fstk S (Sum.inr a :: i) w t o⟩ : FCfg1 M) =
      some ⟨some (Sum.inr none), (v, some (Sum.inr a)), fstk S i (a :: w) t o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_I, fstk_set_W, isFst, bit]

theorem f1_nil (b : Option (Bool ⊕ Bool)) (t : List Bool) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr none), (v, b), fstk S [] w t o⟩ : FCfg1 M) =
      some ⟨some (Sum.inr (some (false,false))), (v, none), fstk S [] w t o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_I]

theorem loop1 : ∀ (i : List (Bool ⊕ Bool)) (w t : List Bool) (b : Option (Bool ⊕ Bool)),
    (flip bind (TM2.step (firstProg M e₀ e₁)))^[i.length + 1]
        (some (⟨some (Sum.inr none), (v, b), fstk S i w t o⟩ : FCfg1 M)) =
      some ⟨some (Sum.inr (some (false,false))), (v, none),
        fstk S [] ((i.filterMap Sum.getRight?).reverse ++ w)
          ((i.filterMap Sum.getLeft?).reverse ++ t) o⟩ := by
  intro i
  induction i with
  | nil => intro w t b; exact f1_nil e₀ e₁ v S w o b t
  | cons x i ih =>
    intro w t b
    rw [List.length_cons, Function.iterate_succ_apply]
    cases x with
    | inl a =>
      have e : flip bind (TM2.step (firstProg M e₀ e₁))
          (some (⟨some (Sum.inr none), (v, b), fstk S (Sum.inl a :: i) w t o⟩ : FCfg1 M)) =
          some ⟨some (Sum.inr none), (v, some (Sum.inl a)), fstk S i w (a :: t) o⟩ :=
        f1_inl e₀ e₁ v S w o b a i t
      rw [e, ih]; simp [List.filterMap_cons]
    | inr a =>
      have e : flip bind (TM2.step (firstProg M e₀ e₁))
          (some (⟨some (Sum.inr none), (v, b), fstk S (Sum.inr a :: i) w t o⟩ : FCfg1 M)) =
          some ⟨some (Sum.inr none), (v, some (Sum.inr a)), fstk S i (a :: w) t o⟩ :=
        f1_inr e₀ e₁ v S w o b a i t
      rw [e, ih]; simp [List.filterMap_cons]

theorem f2_cons (b : Option (Bool ⊕ Bool)) (a : Bool) (t : List Bool) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr (some (false,false))), (v, b), fstk S [] w (a :: t) o⟩ : FCfg1 M) =
      some ⟨some (Sum.inr (some (false,false))), (v, some (Sum.inl a)),
        fstk (Function.update S M.k₀ (e₀ a :: S M.k₀)) [] w t o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_T, fstk_set_M, bit]

theorem f2_nil (b : Option (Bool ⊕ Bool)) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr (some (false,false))), (v, b), fstk S [] w [] o⟩ : FCfg1 M) =
      some ⟨some (Sum.inl M.main), (v, none), fstk S [] w [] o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_T]

theorem loop2 : ∀ (t : List Bool) (S : ∀ k, List (M.Γ k)) (b : Option (Bool ⊕ Bool)),
    (flip bind (TM2.step (firstProg M e₀ e₁)))^[t.length + 1]
        (some (⟨some (Sum.inr (some (false,false))), (v, b), fstk S [] w t o⟩ : FCfg1 M)) =
      some ⟨some (Sum.inl M.main), (v, none),
        fstk (Function.update S M.k₀ (t.reverse.map e₀ ++ S M.k₀)) [] w [] o⟩ := by
  intro t
  induction t with
  | nil =>
    intro S b
    have : Function.update S M.k₀ (([] : List Bool).reverse.map e₀ ++ S M.k₀) = S := by simp
    rw [this]
    exact f2_nil e₀ e₁ v S w o b
  | cons a t ih =>
    intro S b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (firstProg M e₀ e₁))
        (some (⟨some (Sum.inr (some (false,false))), (v, b), fstk S [] w (a :: t) o⟩ : FCfg1 M)) =
        some ⟨some (Sum.inr (some (false,false))), (v, some (Sum.inl a)),
          fstk (Function.update S M.k₀ (e₀ a :: S M.k₀)) [] w t o⟩ := f2_cons e₀ e₁ v S w o b a t
    rw [e, ih]; simp

theorem f3_cons (b : Option (Bool ⊕ Bool)) (a : Bool) (w : List Bool) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr (some (false,true))), (v, b), fstk S [] (a :: w) [] o⟩ : FCfg1 M) =
      some ⟨some (Sum.inr (some (false,true))), (v, some (Sum.inl a)), fstk S [] w [] (Sum.inr a :: o)⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_W, fstk_set_O, bit]

theorem f3_nil (b : Option (Bool ⊕ Bool)) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr (some (false,true))), (v, b), fstk S [] [] [] o⟩ : FCfg1 M) =
      some ⟨some (Sum.inr (some (true,false))), (v, none), fstk S [] [] [] o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_W]

theorem loop3 : ∀ (w : List Bool) (o : List (Bool ⊕ Bool)) (b : Option (Bool ⊕ Bool)),
    (flip bind (TM2.step (firstProg M e₀ e₁)))^[w.length + 1]
        (some (⟨some (Sum.inr (some (false,true))), (v, b), fstk S [] w [] o⟩ : FCfg1 M)) =
      some ⟨some (Sum.inr (some (true,false))), (v, none), fstk S [] [] [] (w.reverse.map Sum.inr ++ o)⟩ := by
  intro w
  induction w with
  | nil => intro o b; exact f3_nil e₀ e₁ v S o b
  | cons a w ih =>
    intro o b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (firstProg M e₀ e₁))
        (some (⟨some (Sum.inr (some (false,true))), (v, b), fstk S [] (a :: w) [] o⟩ : FCfg1 M)) =
        some ⟨some (Sum.inr (some (false,true))), (v, some (Sum.inl a)), fstk S [] w [] (Sum.inr a :: o)⟩ :=
      f3_cons e₀ e₁ v S o b a w
    rw [e, ih]; simp

theorem f4_cons (b : Option (Bool ⊕ Bool)) (y : M.Γ M.k₁) (m : List (M.Γ M.k₁)) (t : List Bool) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr (some (true,false))), (v, b), fstk (Function.update S M.k₁ (y :: m)) [] [] t o⟩ :
          FCfg1 M) =
      some ⟨some (Sum.inr (some (true,false))), (v, some (Sum.inl (e₁ y))),
        fstk (Function.update S M.k₁ m) [] [] (e₁ y :: t) o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_T, fstk_set_M, bit]

theorem f4_nil (b : Option (Bool ⊕ Bool)) (t : List Bool) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr (some (true,false))), (v, b), fstk (Function.update S M.k₁ []) [] [] t o⟩ : FCfg1 M) =
      some ⟨some (Sum.inr (some (true,true))), (v, none), fstk (Function.update S M.k₁ []) [] [] t o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_M]

theorem loop4 : ∀ (m : List (M.Γ M.k₁)) (t : List Bool) (b : Option (Bool ⊕ Bool)),
    (flip bind (TM2.step (firstProg M e₀ e₁)))^[m.length + 1]
        (some (⟨some (Sum.inr (some (true,false))), (v, b), fstk (Function.update S M.k₁ m) [] [] t o⟩ :
          FCfg1 M)) =
      some ⟨some (Sum.inr (some (true,true))), (v, none),
        fstk (Function.update S M.k₁ []) [] [] (m.reverse.map e₁ ++ t) o⟩ := by
  intro m
  induction m with
  | nil => intro t b; exact f4_nil e₀ e₁ v S o b t
  | cons y m ih =>
    intro t b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (firstProg M e₀ e₁))
        (some (⟨some (Sum.inr (some (true,false))), (v, b), fstk (Function.update S M.k₁ (y :: m)) [] [] t o⟩ :
          FCfg1 M)) =
        some ⟨some (Sum.inr (some (true,false))), (v, some (Sum.inl (e₁ y))),
          fstk (Function.update S M.k₁ m) [] [] (e₁ y :: t) o⟩ := f4_cons e₀ e₁ v S o b y m t
    rw [e, ih]; simp

theorem f5_cons (b : Option (Bool ⊕ Bool)) (a : Bool) (t : List Bool) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr (some (true,true))), (v, b), fstk S [] [] (a :: t) o⟩ : FCfg1 M) =
      some ⟨some (Sum.inr (some (true,true))), (v, some (Sum.inl a)), fstk S [] [] t (Sum.inl a :: o)⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_T, fstk_set_O, bit]

theorem f5_nil (b : Option (Bool ⊕ Bool)) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr (some (true,true))), (v, b), fstk S [] [] [] o⟩ : FCfg1 M) =
      some ⟨none, (v, none), fstk S [] [] [] o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_T]

theorem loop5 : ∀ (t : List Bool) (o : List (Bool ⊕ Bool)) (b : Option (Bool ⊕ Bool)),
    (flip bind (TM2.step (firstProg M e₀ e₁)))^[t.length + 1]
        (some (⟨some (Sum.inr (some (true,true))), (v, b), fstk S [] [] t o⟩ : FCfg1 M)) =
      some ⟨none, (v, none), fstk S [] [] [] (t.reverse.map Sum.inl ++ o)⟩ := by
  intro t
  induction t with
  | nil => intro o b; exact f5_nil e₀ e₁ v S o b
  | cons a t ih =>
    intro o b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (firstProg M e₀ e₁))
        (some (⟨some (Sum.inr (some (true,true))), (v, b), fstk S [] [] (a :: t) o⟩ : FCfg1 M)) =
        some ⟨some (Sum.inr (some (true,true))), (v, some (Sum.inl a)), fstk S [] [] t (Sum.inl a :: o)⟩ :=
      f5_cons e₀ e₁ v S o b a t
    rw [e, ih]; simp

end Machines

namespace Machines
open PEqualNP.Library

open Turing PEqualNP.Library

variable {M : FinTM2} (e₀ : Bool → M.Γ M.k₀) (e₁ : M.Γ M.k₁ → Bool)

theorem fstk_nil : (fstk (fun _ => []) [] [] [] [] : ∀ k, List (FstΓ M k)) = fun _ => [] := by
  funext j; rcases j with j | ⟨(_ | _),(_ | _)⟩ <;> rfl

theorem fstk_nil_I (i : List (Bool ⊕ Bool)) :
    (fstk (fun _ => []) i [] [] [] : ∀ k, List (FstΓ M k)) =
      Function.update (fun _ => [] : ∀ k, List (FstΓ M k)) (Sum.inr (false,false)) i :=
  (fstk_set_I (fun _ => []) [] [] [] [] i).symm.trans (by rw [fstk_nil])

theorem fstk_nil_O (o : List (Bool ⊕ Bool)) :
    (fstk (fun _ => []) [] [] [] o : ∀ k, List (FstΓ M k)) =
      Function.update (fun _ => [] : ∀ k, List (FstΓ M k)) (Sum.inr (true,true)) o :=
  (fstk_set_O (fun _ => []) [] [] [] [] o).symm.trans (by rw [fstk_nil])

theorem embF_init (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (w t : List Bool)
    (o : List (Bool ⊕ Bool)) (l : List (M.Γ M.k₀)) :
    embF b i w t o (initList M l) =
      (⟨some (Sum.inl M.main), (M.initialState, b),
        fstk (Function.update (fun _ => []) M.k₀ l) i w t o⟩ : FCfg1 M) := by
  rw [initList_eq]; rfl

theorem embF_halt (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (w t : List Bool)
    (o : List (Bool ⊕ Bool)) (m : List (M.Γ M.k₁)) :
    embF b i w t o (haltList M m) =
      (⟨some (Sum.inr (some (false,true))), (M.initialState, b),
        fstk (Function.update (fun _ => []) M.k₁ m) i w t o⟩ : FCfg1 M) := by
  rw [haltList_eq]; rfl

theorem first_run (x w0 : List Bool) (m : List (M.Γ M.k₁)) (s : ℕ)
    (h : (flip bind (TM2.step M.m))^[s] (some (initList M (x.map e₀))) = some (haltList M m)) :
    ∃ n, n ≤ s + 2 * x.length + 2 * w0.length + 2 * m.length + 5 ∧
      (flip bind (TM2.step (firstProg M e₀ e₁)))^[n]
          (some (initList (firstM M e₀ e₁) (encodePair (x, w0)))) =
        some (haltList (firstM M e₀ e₁) (encodePair (m.map e₁, w0))) := by
  have q1 : (flip bind (TM2.step (firstProg M e₀ e₁)))^[(encodePair (x, w0)).length + 1]
      (some (initList (firstM M e₀ e₁) (encodePair (x, w0)))) =
      some (⟨some (Sum.inr (some (false,false))), (M.initialState, none),
        fstk (fun _ => []) [] w0.reverse x.reverse []⟩ : FCfg1 M) := by
    have := loop1 e₀ e₁ M.initialState (fun _ => []) [] (encodePair (x, w0)) [] [] none
    rw [encodePair_left, encodePair_right, List.append_nil, List.append_nil, fstk_nil_I] at this
    exact (congrArg (fun c => (flip bind (TM2.step (firstProg M e₀ e₁)))^[
      (encodePair (x, w0)).length + 1] (some c))
      (initList_eq (firstM M e₀ e₁) (encodePair (x, w0)))).trans this
  have q2 : (flip bind (TM2.step (firstProg M e₀ e₁)))^[x.reverse.length + 1]
      (some (⟨some (Sum.inr (some (false,false))), (M.initialState, none),
        fstk (fun _ => []) [] w0.reverse x.reverse []⟩ : FCfg1 M)) =
      some (embF none [] w0.reverse [] [] (initList M (x.map e₀))) := by
    have := loop2 e₀ e₁ M.initialState w0.reverse [] x.reverse (fun _ => []) none
    rw [embF_init]
    simpa using this
  have q3 := simulate (TM2.step M.m) (TM2.step (firstProg M e₀ e₁))
    (embF none [] w0.reverse [] []) (stepF e₀ e₁ none [] w0.reverse [] []) s _ _ h
  rw [embF_halt] at q3
  have q4 : (flip bind (TM2.step (firstProg M e₀ e₁)))^[w0.reverse.length + 1]
      (some (⟨some (Sum.inr (some (false,true))), (M.initialState, none),
        fstk (Function.update (fun _ => []) M.k₁ m) [] w0.reverse [] []⟩ : FCfg1 M)) =
      some (⟨some (Sum.inr (some (true,false))), (M.initialState, none),
        fstk (Function.update (fun _ => []) M.k₁ m) [] [] [] (w0.map Sum.inr)⟩ : FCfg1 M) := by
    have := loop3 e₀ e₁ M.initialState (Function.update (fun _ => []) M.k₁ m) w0.reverse [] none
    simpa using this
  have q5 : (flip bind (TM2.step (firstProg M e₀ e₁)))^[m.length + 1]
      (some (⟨some (Sum.inr (some (true,false))), (M.initialState, none),
        fstk (Function.update (fun _ => []) M.k₁ m) [] [] [] (w0.map Sum.inr)⟩ : FCfg1 M)) =
      some (⟨some (Sum.inr (some (true,true))), (M.initialState, none),
        fstk (fun _ => []) [] [] (m.reverse.map e₁) (w0.map Sum.inr)⟩ : FCfg1 M) := by
    have := loop4 e₀ e₁ M.initialState (fun _ => []) (w0.map Sum.inr) m [] none
    simpa using this
  have q6 : (flip bind (TM2.step (firstProg M e₀ e₁)))^[(m.reverse.map e₁).length + 1]
      (some (⟨some (Sum.inr (some (true,true))), (M.initialState, none),
        fstk (fun _ => []) [] [] (m.reverse.map e₁) (w0.map Sum.inr)⟩ : FCfg1 M)) =
      some (haltList (firstM M e₀ e₁) (encodePair (m.map e₁, w0))) := by
    have := loop5 e₀ e₁ M.initialState (fun _ => []) (m.reverse.map e₁) (w0.map Sum.inr) none
    rw [fstk_nil_O] at this
    refine this.trans (Eq.trans ?_
      (congrArg some (haltList_eq (firstM M e₀ e₁) (encodePair (m.map e₁, w0)))).symm)
    simp [encodePair]
    rfl
  refine ⟨_, ?_, iter_trans _ (iter_trans _ (iter_trans _ (iter_trans _ (iter_trans _ q1 q2) q3)
    q4) q5) q6⟩
  simp only [encodePair_length, List.length_reverse, List.length_map]
  omega

theorem first_polyTime (f : List Bool → List Bool)
    (c : TM2ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) f) :
    Nonempty (TM2ComputableInPolyTime encodePair encodePair
      (fun p : List Bool × List Bool => (f p.1, p.2))) := by
  let e₀ : Bool → c.tm.Γ c.tm.k₀ := c.inputAlphabet.invFun
  let e₁ : c.tm.Γ c.tm.k₁ → Bool := c.outputAlphabet
  let T : Polynomial ℕ :=
    c.time + Polynomial.C 2 * (Polynomial.X + Polynomial.C (maxPush c.tm) * c.time) +
      Polynomial.C 2 * Polynomial.X + Polynomial.C 5
  have key : ∀ p : List Bool × List Bool, ∃ n, n ≤ T.eval (encodePair p).length ∧
      (flip bind (TM2.step (firstProg c.tm e₀ e₁)))^[n]
          (some (initList (firstM c.tm e₀ e₁) (encodePair p))) =
        some (haltList (firstM c.tm e₀ e₁) (encodePair (f p.1, p.2))) := by
    rintro ⟨x, w⟩
    have hs : ∃ s, s ≤ Polynomial.eval x.length c.time ∧
        (flip bind (TM2.step c.tm.m))^[s] (some (initList c.tm (x.map e₀))) =
          some (haltList c.tm (List.map c.outputAlphabet.invFun (f x))) :=
      ⟨(c.outputsFun x).steps, (c.outputsFun x).steps_le_m, (c.outputsFun x).evals_in_steps⟩
    obtain ⟨s, b1, h⟩ := hs
    obtain ⟨n, hn, hrun⟩ := first_run e₀ e₁ x w _ s h
    have hm : (List.map c.outputAlphabet.invFun (f x)).map e₁ = f x := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id (f x)]
      exact List.map_congr_left fun y _ => c.outputAlphabet.right_inv y
    rw [hm] at hrun
    refine ⟨n, hn.trans ?_, hrun⟩
    have h' := h
    rw [haltList_eq, initList_eq] at h'
    have hlen := run_length c.tm c.tm.k₁ s _ _ h'
    simp only [Function.update_self, List.length_map] at hlen
    have hin : ((Function.update (fun _ => [] : ∀ k, List (c.tm.Γ k)) c.tm.k₀ (x.map e₀))
        c.tm.k₁).length ≤ x.length := by
      by_cases hk : c.tm.k₁ = c.tm.k₀
      · rw [hk, Function.update_self, List.length_map]
      · rw [Function.update_of_ne hk]; simp
    have b2 : Polynomial.eval x.length c.time ≤ Polynomial.eval (x.length + w.length) c.time :=
      eval_mono _ (by omega)
    have hmul : maxPush c.tm * s ≤
        maxPush c.tm * Polynomial.eval (x.length + w.length) c.time :=
      Nat.mul_le_mul_left _ (b1.trans b2)
    simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, encodePair_length, List.length_map]
    omega
  exact ⟨{
    tm := firstM c.tm e₀ e₁
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := T
    outputsFun := fun p =>
      { steps := Classical.choose (key p)
        evals_in_steps := by
          have hm : ∀ (γ : Type) (l : List γ), List.map (Equiv.refl γ).invFun l = l :=
            fun γ l => by simp
          exact (congrArg (fun l => (flip bind (TM2.step (firstProg c.tm e₀ e₁)))^[
            Classical.choose (key p)] (some (initList (firstM c.tm e₀ e₁) l)))
            (hm _ (encodePair p))).trans ((Classical.choose_spec (key p)).2.trans
            (congrArg (fun l => some (haltList (firstM c.tm e₀ e₁) l))
              (hm _ (encodePair (f p.1, p.2))).symm))
        steps_le_m := (Classical.choose_spec (key p)).1 } }⟩

end Machines

namespace Machines
open PEqualNP.Library

open Turing

variable {Γ₀ Γ₁ : Type}

theorem filterMap_polyTime {α β αΓ βΓ : Type} [Fintype αΓ] (ea : α → List αΓ)
    (eb : β → List βΓ) (f : α → β) (φ : αΓ → Option βΓ)
    (h : ∀ a, eb (f a) = (ea a).filterMap φ) :
    Nonempty (TM2ComputableInPolyTime ea eb f) := by
  apply fst_polyTime ea eb f (fun (_ : Unit) x => ((),φ x)) (fun _ => none) ()
  intro a; rw [h]
  induction ea a with
  | nil => rfl
  | cons b l ih => cases he : φ b <;> simp [fstRun,he,ih]

end Machines

namespace Machines
open PEqualNP.Library

open Turing

noncomputable abbrev TPK := Option (Bool × Bool)
noncomputable abbrev TPL := Bool × Bool

variable {Γ₀ Γ₁ : Type}

noncomputable abbrev TPΓ (Γ₀ Γ₁ : Type) : TPK → Type
  | none => Γ₀
  | (some (false,false)) => Option Γ₀
  | (some (false,true)) => Option Γ₀
  | (some (true,false)) => Option Γ₀
  | (some (true,true)) => Γ₁

noncomputable def tpWrite (φ : Γ₀ → Option Γ₁) (d : Option Γ₁) (lbl : TPL) :
    TM2.Stmt (TPΓ Γ₀ Γ₁) TPL (Option Γ₀) :=
  .branch (fun s => (s.bind φ).isSome)
    (match d with
      | some dd => .push (some (true,true)) (fun s => (s.bind φ).getD dd) (.goto fun _ => lbl)
      | none => .goto fun _ => lbl)
    (.goto fun _ => lbl)

noncomputable def tpProg (φ₁ φ₂ : Γ₀ → Option Γ₁) (d : Option Γ₁) :
    TPL → TM2.Stmt (TPΓ Γ₀ Γ₁) TPL (Option Γ₀)
  | (false,false) =>
    .pop none (fun _ o => o)
      (.branch (fun s => s.isSome)
        (.push (some (false,false)) (fun s => s) (.goto fun _ => (false,false)))
        (.goto fun _ => (false,true)))
  | (false,true) =>
    .pop (some (false,false)) (fun _ o => o.join)
      (.branch (fun s => s.isSome)
        (.push (some (false,true)) (fun s => s) (tpWrite φ₂ d (false,true)))
        (.goto fun _ => (true,false)))
  | (true,false) =>
    .pop (some (false,true)) (fun _ o => o.join)
      (.branch (fun s => s.isSome)
        (.push (some (true,false)) (fun s => s) (.goto fun _ => (true,false)))
        (.goto fun _ => (true,true)))
  | (true,true) =>
    .pop (some (true,false)) (fun _ o => o.join)
      (.branch (fun s => s.isSome)
        (tpWrite φ₁ d (true,true))
        .halt)

noncomputable def tp [Fintype Γ₀] (φ₁ φ₂ : Γ₀ → Option Γ₁) (d : Option Γ₁) : FinTM2 where
  K := TPK
  k₀ := none
  k₁ := (some (true,true))
  Γ := TPΓ Γ₀ Γ₁
  Λ := TPL
  main := (false,false)
  σ := Option Γ₀
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Γ₀)
  m := tpProg φ₁ φ₂ d

noncomputable def st5 (l : List Γ₀) (a b c : List (Option Γ₀)) (u : List Γ₁) : ∀ k, List (TPΓ Γ₀ Γ₁ k)
  | none => l
  | (some (false,false)) => a
  | (some (false,true)) => b
  | (some (true,false)) => c
  | (some (true,true)) => u

theorem st5_set_inp (l l' : List Γ₀) (a b c : List (Option Γ₀)) (u : List Γ₁) :
    Function.update (st5 l a b c u) none l' = st5 l' a b c u := by
  funext k; rcases k with _ | ⟨(_ | _),(_ | _)⟩ <;> simp [st5]

theorem st5_set_t1 (l : List Γ₀) (a a' b c : List (Option Γ₀)) (u : List Γ₁) :
    Function.update (st5 l a b c u) (some (false,false)) a' = st5 l a' b c u := by
  funext k; rcases k with _ | ⟨(_ | _),(_ | _)⟩ <;> simp [st5]

theorem st5_set_t2 (l : List Γ₀) (a b b' c : List (Option Γ₀)) (u : List Γ₁) :
    Function.update (st5 l a b c u) (some (false,true)) b' = st5 l a b' c u := by
  funext k; rcases k with _ | ⟨(_ | _),(_ | _)⟩ <;> simp [st5]

theorem st5_set_t3 (l : List Γ₀) (a b c c' : List (Option Γ₀)) (u : List Γ₁) :
    Function.update (st5 l a b c u) (some (true,false)) c' = st5 l a b c' u := by
  funext k; rcases k with _ | ⟨(_ | _),(_ | _)⟩ <;> simp [st5]

theorem st5_set_out (l : List Γ₀) (a b c : List (Option Γ₀)) (u u' : List Γ₁) :
    Function.update (st5 l a b c u) (some (true,true)) u' = st5 l a b c u' := by
  funext k; rcases k with _ | ⟨(_ | _),(_ | _)⟩ <;> simp [st5]

theorem st5_start (l : List Γ₀) :
    (st5 l [] [] [] [] : ∀ k, List (TPΓ Γ₀ Γ₁ k)) =
      Function.update (fun _ => [] : ∀ k, List (TPΓ Γ₀ Γ₁ k)) none l := by
  funext k; rcases k with _ | ⟨(_ | _),(_ | _)⟩ <;> simp [st5]

theorem st5_end (u : List Γ₁) :
    (st5 [] [] [] [] u : ∀ k, List (TPΓ Γ₀ Γ₁ k)) =
      Function.update (fun _ => [] : ∀ k, List (TPΓ Γ₀ Γ₁ k)) (some (true,true)) u := by
  funext k; rcases k with _ | ⟨(_ | _),(_ | _)⟩ <;> simp [st5]

noncomputable abbrev TPCfg (Γ₀ Γ₁ : Type) : Type := TM2.Cfg (TPΓ Γ₀ Γ₁) TPL (Option Γ₀)

variable (φ₁ φ₂ : Γ₀ → Option Γ₁) (d : Option Γ₁)

theorem tpA_cons (s : Option Γ₀) (x : Γ₀) (l : List Γ₀) (a b c : List (Option Γ₀))
    (u : List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some (false,false), s, st5 (x :: l) a b c u⟩ : TPCfg Γ₀ Γ₁) =
      some ⟨some (false,false), some x, st5 l (some x :: a) b c u⟩ := by
  simp [TM2.step, tpProg, TM2.stepAux, st5, st5_set_inp, st5_set_t1]

theorem tpA_nil (s : Option Γ₀) (a b c : List (Option Γ₀)) (u : List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some (false,false), s, st5 [] a b c u⟩ : TPCfg Γ₀ Γ₁) =
      some ⟨some (false,true), none, st5 [] a b c u⟩ := by
  simp [TM2.step, tpProg, TM2.stepAux, st5, st5_set_inp]

theorem tpB_cons (hd : d = none → ∀ x, φ₂ x = none) (s : Option Γ₀) (x : Γ₀)
    (a b c : List (Option Γ₀)) (u : List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some (false,true), s, st5 [] (some x :: a) b c u⟩ : TPCfg Γ₀ Γ₁) =
      some ⟨some (false,true), some x, st5 [] a (some x :: b) c ((φ₂ x).toList ++ u)⟩ := by
  cases hφ : φ₂ x with
  | none =>
    cases d <;>
      simp [TM2.step, tpProg, tpWrite, TM2.stepAux, st5, st5_set_t1, st5_set_t2, hφ]
  | some y =>
    cases d with
    | none => rw [hd rfl x] at hφ; exact absurd hφ (by simp)
    | some dd =>
      simp [TM2.step, tpProg, tpWrite, TM2.stepAux, st5, st5_set_t1, st5_set_t2,
        st5_set_out, hφ]

theorem tpB_nil (s : Option Γ₀) (b c : List (Option Γ₀)) (u : List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some (false,true), s, st5 [] [] b c u⟩ : TPCfg Γ₀ Γ₁) =
      some ⟨some (true,false), none, st5 [] [] b c u⟩ := by
  simp [TM2.step, tpProg, TM2.stepAux, st5, st5_set_t1]

theorem tpC_cons (s : Option Γ₀) (x : Γ₀) (b c : List (Option Γ₀)) (u : List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some (true,false), s, st5 [] [] (some x :: b) c u⟩ : TPCfg Γ₀ Γ₁) =
      some ⟨some (true,false), some x, st5 [] [] b (some x :: c) u⟩ := by
  simp [TM2.step, tpProg, TM2.stepAux, st5, st5_set_t2, st5_set_t3]

theorem tpC_nil (s : Option Γ₀) (c : List (Option Γ₀)) (u : List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some (true,false), s, st5 [] [] [] c u⟩ : TPCfg Γ₀ Γ₁) =
      some ⟨some (true,true), none, st5 [] [] [] c u⟩ := by
  simp [TM2.step, tpProg, TM2.stepAux, st5, st5_set_t2]

theorem tpE_cons (hd : d = none → ∀ x, φ₁ x = none) (s : Option Γ₀) (x : Γ₀)
    (c : List (Option Γ₀)) (u : List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some (true,true), s, st5 [] [] [] (some x :: c) u⟩ : TPCfg Γ₀ Γ₁) =
      some ⟨some (true,true), some x, st5 [] [] [] c ((φ₁ x).toList ++ u)⟩ := by
  cases hφ : φ₁ x with
  | none =>
    cases d <;>
      simp [TM2.step, tpProg, tpWrite, TM2.stepAux, st5, st5_set_t3, hφ]
  | some y =>
    cases d with
    | none => rw [hd rfl x] at hφ; exact absurd hφ (by simp)
    | some dd =>
      simp [TM2.step, tpProg, tpWrite, TM2.stepAux, st5, st5_set_t3, st5_set_out, hφ]

theorem tpE_nil (s : Option Γ₀) (u : List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some (true,true), s, st5 [] [] [] [] u⟩ : TPCfg Γ₀ Γ₁) =
      some ⟨none, none, st5 [] [] [] [] u⟩ := by
  simp [TM2.step, tpProg, TM2.stepAux, st5, st5_set_t3]

theorem tpLoopA (b c : List (Option Γ₀)) (u : List Γ₁) :
    ∀ (l : List Γ₀) (a : List (Option Γ₀)) (s : Option Γ₀),
      (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length + 1]
          (some (⟨some (false,false), s, st5 l a b c u⟩ : TPCfg Γ₀ Γ₁)) =
        some ⟨some (false,true), none, st5 [] (l.reverse.map some ++ a) b c u⟩ := by
  intro l
  induction l with
  | nil => intro a s; exact tpA_nil φ₁ φ₂ d s a b c u
  | cons x l ih =>
    intro a s
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (tpProg φ₁ φ₂ d))
        (some (⟨some (false,false), s, st5 (x :: l) a b c u⟩ : TPCfg Γ₀ Γ₁)) =
        some ⟨some (false,false), some x, st5 l (some x :: a) b c u⟩ := tpA_cons φ₁ φ₂ d s x l a b c u
    rw [e, ih]
    simp

theorem tpLoopB (hd : d = none → ∀ x, φ₂ x = none) (c : List (Option Γ₀)) :
    ∀ (t : List Γ₀) (b : List (Option Γ₀)) (u : List Γ₁) (s : Option Γ₀),
      (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[t.length + 1]
          (some (⟨some (false,true), s, st5 [] (t.map some) b c u⟩ : TPCfg Γ₀ Γ₁)) =
        some ⟨some (true,false), none,
          st5 [] [] (t.reverse.map some ++ b) c ((t.filterMap φ₂).reverse ++ u)⟩ := by
  intro t
  induction t with
  | nil => intro b u s; exact tpB_nil φ₁ φ₂ d s b c u
  | cons x t ih =>
    intro b u s
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (tpProg φ₁ φ₂ d))
        (some (⟨some (false,true), s, st5 [] ((x :: t).map some) b c u⟩ : TPCfg Γ₀ Γ₁)) =
        some ⟨some (false,true), some x, st5 [] (t.map some) (some x :: b) c ((φ₂ x).toList ++ u)⟩ :=
      tpB_cons φ₁ φ₂ d hd s x (t.map some) b c u
    rw [e, ih]
    cases hφ : φ₂ x <;> simp [hφ]

theorem tpLoopC (u : List Γ₁) :
    ∀ (t : List Γ₀) (c : List (Option Γ₀)) (s : Option Γ₀),
      (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[t.length + 1]
          (some (⟨some (true,false), s, st5 [] [] (t.map some) c u⟩ : TPCfg Γ₀ Γ₁)) =
        some ⟨some (true,true), none, st5 [] [] [] (t.reverse.map some ++ c) u⟩ := by
  intro t
  induction t with
  | nil => intro c s; exact tpC_nil φ₁ φ₂ d s c u
  | cons x t ih =>
    intro c s
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (tpProg φ₁ φ₂ d))
        (some (⟨some (true,false), s, st5 [] [] ((x :: t).map some) c u⟩ : TPCfg Γ₀ Γ₁)) =
        some ⟨some (true,false), some x, st5 [] [] (t.map some) (some x :: c) u⟩ :=
      tpC_cons φ₁ φ₂ d s x (t.map some) c u
    rw [e, ih]
    simp

theorem tpLoopE (hd : d = none → ∀ x, φ₁ x = none) :
    ∀ (t : List Γ₀) (u : List Γ₁) (s : Option Γ₀),
      (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[t.length + 1]
          (some (⟨some (true,true), s, st5 [] [] [] (t.map some) u⟩ : TPCfg Γ₀ Γ₁)) =
        some ⟨none, none, st5 [] [] [] [] ((t.filterMap φ₁).reverse ++ u)⟩ := by
  intro t
  induction t with
  | nil => intro u s; exact tpE_nil φ₁ φ₂ d s u
  | cons x t ih =>
    intro u s
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (tpProg φ₁ φ₂ d))
        (some (⟨some (true,true), s, st5 [] [] [] ((x :: t).map some) u⟩ : TPCfg Γ₀ Γ₁)) =
        some ⟨some (true,true), some x, st5 [] [] [] (t.map some) ((φ₁ x).toList ++ u)⟩ :=
      tpE_cons φ₁ φ₂ d hd s x (t.map some) u
    rw [e, ih]
    cases hφ : φ₁ x <;> simp [hφ]

theorem tp_run [Fintype Γ₀] (hd₁ : d = none → ∀ x, φ₁ x = none)
    (hd₂ : d = none → ∀ x, φ₂ x = none) (l : List Γ₀) :
    (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length + 1 + (l.length + 1) + (l.length + 1) +
        (l.length + 1)]
        (some (initList (tp φ₁ φ₂ d) l)) =
      some (haltList (tp φ₁ φ₂ d) (l.filterMap φ₁ ++ l.filterMap φ₂)) := by
  refine (congrArg (fun c => (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length + 1 +
    (l.length + 1) + (l.length + 1) + (l.length + 1)]
    (some c)) (initList_eq (tp φ₁ φ₂ d) l)).trans
    (Eq.trans ?_ (congrArg some
      (haltList_eq (tp φ₁ φ₂ d) (l.filterMap φ₁ ++ l.filterMap φ₂))).symm)
  show (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length + 1 + (l.length + 1) + (l.length + 1) +
      (l.length + 1)]
    (some (⟨some (false,false), none, Function.update (fun _ => []) none l⟩ : TPCfg Γ₀ Γ₁)) =
    some (⟨none, none, Function.update (fun _ => []) (some (true,true))
      (l.filterMap φ₁ ++ l.filterMap φ₂)⟩ : TPCfg Γ₀ Γ₁)
  have hA : (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length + 1]
      (some (⟨some (false,false), none, st5 l [] [] [] []⟩ : TPCfg Γ₀ Γ₁)) =
      some ⟨some (false,true), none, st5 [] (l.reverse.map some) [] [] []⟩ := by
    simpa using tpLoopA φ₁ φ₂ d [] [] [] l [] none
  have hB : (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length + 1]
      (some (⟨some (false,true), none, st5 [] (l.reverse.map some) [] [] []⟩ : TPCfg Γ₀ Γ₁)) =
      some ⟨some (true,false), none, st5 [] [] (l.map some) [] (l.filterMap φ₂)⟩ := by
    have := tpLoopB φ₁ φ₂ d hd₂ [] l.reverse [] [] none
    rw [List.length_reverse] at this
    simpa [List.filterMap_reverse] using this
  have hC : (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length + 1]
      (some (⟨some (true,false), none, st5 [] [] (l.map some) [] (l.filterMap φ₂)⟩ : TPCfg Γ₀ Γ₁)) =
      some ⟨some (true,true), none, st5 [] [] [] (l.reverse.map some) (l.filterMap φ₂)⟩ := by
    simpa using tpLoopC φ₁ φ₂ d (l.filterMap φ₂) l [] none
  have hE : (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length + 1]
      (some (⟨some (true,true), none, st5 [] [] [] (l.reverse.map some) (l.filterMap φ₂)⟩ :
        TPCfg Γ₀ Γ₁)) =
      some ⟨none, none, st5 [] [] [] [] (l.filterMap φ₁ ++ l.filterMap φ₂)⟩ := by
    have := tpLoopE φ₁ φ₂ d hd₁ l.reverse (l.filterMap φ₂) none
    rw [List.length_reverse] at this
    simpa [List.filterMap_reverse] using this
  rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
    ← st5_start, hA, hB, hC, hE, st5_end]

theorem twoPass_polyTime {α β αΓ βΓ : Type} [Fintype αΓ] (ea : α → List αΓ)
    (eb : β → List βΓ) (f : α → β) (φ₁ φ₂ : αΓ → Option βΓ)
    (h : ∀ a, eb (f a) = (ea a).filterMap φ₁ ++ (ea a).filterMap φ₂) :
    Nonempty (Turing.TM2ComputableInPolyTime ea eb f) := by
  classical
  let d : Option βΓ := if h : Nonempty βΓ then some (Classical.choice h) else none
  have hd : ∀ φ : αΓ → Option βΓ, d = none → ∀ x, φ x = none := by
    intro φ hdn x
    by_cases hn : Nonempty βΓ
    · simp [d, hn] at hdn
    · cases hφ : φ x with
      | none => rfl
      | some y => exact absurd ⟨y⟩ hn
  exact ⟨{
    tm := tp φ₁ φ₂ d
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := Polynomial.C 4 * Polynomial.X + Polynomial.C 4
    outputsFun := fun a =>
      { steps := (ea a).length + 1 + ((ea a).length + 1) + ((ea a).length + 1) +
          ((ea a).length + 1)
        evals_in_steps := by
          have hm : ∀ (γ : Type) (l : List γ), List.map (Equiv.refl γ).invFun l = l :=
            fun γ l => by simp
          have := tp_run φ₁ φ₂ d (hd φ₁) (hd φ₂) (ea a)
          exact (congrArg (fun l => (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[(ea a).length + 1 +
            ((ea a).length + 1) + ((ea a).length + 1) + ((ea a).length + 1)]
            (some (initList (tp φ₁ φ₂ d) l))) (hm αΓ (ea a))).trans
            (this.trans (congrArg (fun l => some (haltList (tp φ₁ φ₂ d) l))
              ((h a).symm.trans (hm βΓ (eb (f a))).symm)))
        steps_le_m := by
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X]
          omega } }⟩

end Machines

namespace Machines
open PEqualNP.Library

open PEqualNP.Library

private theorem filterMap_map_some {α β γ : Type} (h : α → β) (φ : β → Option γ) (g : α → γ)
    (hφ : ∀ a, φ (h a) = some (g a)) (l : List α) : (l.map h).filterMap φ = l.map g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [hφ, ih]

private theorem filterMap_map_none {α β γ : Type} (h : α → β) (φ : β → Option γ)
    (hφ : ∀ a, φ (h a) = none) (l : List α) : (l.map h).filterMap φ = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [hφ, ih]

theorem cpt_comp {α β γ αΓ βΓ γΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {ec : γ → List γΓ} {f : α → β} {g : β → γ}
    (hf : PEqualNP.Library.ComputableInPolyTime ea eb f)
    (hg : PEqualNP.Library.ComputableInPolyTime eb ec g) :
    PEqualNP.Library.ComputableInPolyTime ea ec (fun a => g (f a)) := by
  obtain ⟨c1⟩ := hf
  obtain ⟨c2⟩ := hg
  exact comp_polyTime ea eb ec f g c1 c2

theorem cpt_swap :
    PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair
      PEqualNP.Library.encodePair (fun p : List Bool × List Bool => (p.2, p.1)) := by
  refine twoPass_polyTime _ _ _
    (fun s : Bool ⊕ Bool => Sum.elim (fun _ => none) (fun b => some (Sum.inl b)) s)
    (fun s : Bool ⊕ Bool => Sum.elim (fun b => some (Sum.inr b)) (fun _ => none) s) ?_
  rintro ⟨x, w⟩
  simp only [encodePair, List.filterMap_append]
  rw [filterMap_map_none Sum.inl _ (fun _ => rfl) x,
    filterMap_map_some Sum.inr _ Sum.inl (fun _ => rfl) w,
    filterMap_map_some Sum.inl _ Sum.inr (fun _ => rfl) x,
    filterMap_map_none Sum.inr _ (fun _ => rfl) w]
  simp

theorem cpt_dup :
    PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x)
      PEqualNP.Library.encodePair (fun x : List Bool => (x, x)) := by
  refine twoPass_polyTime _ _ _
    (fun b : Bool => some (Sum.inl b)) (fun b : Bool => some (Sum.inr b)) ?_
  intro x
  have h1 := filterMap_map_some (fun b : Bool => b) (fun b : Bool => some (Sum.inl (β := Bool) b))
    Sum.inl (fun _ => rfl) x
  have h2 := filterMap_map_some (fun b : Bool => b) (fun b : Bool => some (Sum.inr (α := Bool) b))
    Sum.inr (fun _ => rfl) x
  simp only [List.map_id'] at h1 h2
  simp only [encodePair, h1, h2]

theorem cpt_fst :
    PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair
      (fun x : List Bool => x) (fun p : List Bool × List Bool => p.1) := by
  refine filterMap_polyTime _ _ _
    (fun s : Bool ⊕ Bool => Sum.elim (fun b => some b) (fun _ => none) s) ?_
  rintro ⟨x, w⟩
  simp only [encodePair, List.filterMap_append]
  rw [filterMap_map_some Sum.inl _ (fun b => b) (fun _ => rfl) x,
    filterMap_map_none Sum.inr _ (fun _ => rfl) w]
  simp

theorem cpt_append :
    PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair
      (fun x : List Bool => x) (fun p : List Bool × List Bool => p.1 ++ p.2) := by
  refine filterMap_polyTime _ _ _
    (fun s : Bool ⊕ Bool => Sum.elim (fun b => some b) (fun b => some b) s) ?_
  rintro ⟨x, w⟩
  simp only [encodePair, List.filterMap_append]
  rw [filterMap_map_some Sum.inl _ (fun b => b) (fun _ => rfl) x,
    filterMap_map_some Sum.inr _ (fun b => b) (fun _ => rfl) w]
  simp

theorem cpt_first {f : List Bool → List Bool}
    (hf : PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x)
      (fun x : List Bool => x) f) :
    PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair
      PEqualNP.Library.encodePair (fun p : List Bool × List Bool => (f p.1, p.2)) := by
  obtain ⟨c⟩ := hf
  exact first_polyTime f c

theorem cpt_second {g : List Bool → List Bool}
    (hg : PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x)
      (fun x : List Bool => x) g) :
    PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair
      PEqualNP.Library.encodePair (fun p : List Bool × List Bool => (p.1, g p.2)) :=
  cpt_comp (cpt_comp cpt_swap (cpt_first hg)) cpt_swap

theorem cpt_pair {f g : List Bool → List Bool}
    (hf : PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x)
      (fun x : List Bool => x) f)
    (hg : PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x)
      (fun x : List Bool => x) g) :
    PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x)
      PEqualNP.Library.encodePair (fun x : List Bool => (f x, g x)) :=
  cpt_comp (cpt_comp cpt_dup (cpt_second hg)) (cpt_first hf)

theorem cpt_id :
    PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x)
      (fun x : List Bool => x) (fun x : List Bool => x) := by
  refine filterMap_polyTime _ _ _ (fun b : Bool => some b) ?_
  intro x
  have h := filterMap_map_some (fun b : Bool => b) (fun b : Bool => some b) (fun b => b)
    (fun _ => rfl) x
  simp only [List.map_id'] at h
  exact h.symm

end Machines

namespace Machines
open PEqualNP.Library

open Turing

theorem constList_polyTime (l : List Bool) :
    Nonempty (Turing.TM2ComputableInPolyTime (fun x : List Bool => x)
      (fun x : List Bool => x) (fun _ : List Bool => l)) := by
  have hc (v : Option Bool) : ComputableInPolyTime id id (fun _ : List Bool => v.toList) := by
    apply fst_polyTime _ _ _ (fun (_ : Unit) (_ : Bool) => ((),none)) (fun _ => v) ()
    intro w
    induction w with
    | nil => rfl
    | cons b w ih => exact ih
  induction l with
  | nil => exact hc none
  | cons b l ih =>
    have h := cpt_comp (cpt_pair (hc (some b)) ih) cpt_append
    exact h

end Machines
namespace Table

open Machines Library UniformTemplate

noncomputable abbrev WordTime (f : List Bool → List Bool) := ComputableInPolyTime id id f

private theorem appTime {a b : List Bool → List Bool} (ha : WordTime a) (hb : WordTime b) :
    WordTime (fun g => a g ++ b g) := cpt_comp (cpt_pair ha hb) cpt_append

private theorem consTime (k : Bool) {a : List Bool → List Bool} (ha : WordTime a) :
    WordTime (fun g => k :: a g) := appTime (constList_polyTime [k]) ha

theorem replicaTime (b : Bool) : WordTime (fun g => List.replicate g.length b) := by
  apply filterMap_polyTime _ _ _ (fun _ : Bool => some b)
  intro l
  change List.replicate l.length b = l.filterMap _
  induction l with
  | nil => rfl
  | cons x l ih => simpa only [List.length_cons,List.replicate_succ,List.filterMap_cons,
      List.cons.injEq,true_and] using ih

end Table

namespace Machines.Rev

open Turing

noncomputable def prog : Unit → TM2.Stmt (fun _ : Bool => Bool) Unit (Option Bool)
  | () =>
    .pop false (fun _ o => o)
      (.branch (fun s => s.isSome)
        (.push true (fun s => s.getD false) (.load (fun _ => none) (.goto fun _ => ())))
        .halt)

noncomputable def tm : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  m := prog

noncomputable abbrev RCfg : Type := TM2.Cfg (fun _ : Bool => Bool) Unit (Option Bool)

noncomputable def st (l u : List Bool) : Bool → List Bool := fun k => cond k u l

theorem st_start (l : List Bool) :
    st l [] = Function.update (fun _ => ([] : List Bool)) false l := by
  funext k; cases k <;> simp [st]

theorem st_end (u : List Bool) :
    st [] u = Function.update (fun _ => ([] : List Bool)) true u := by
  funext k; cases k <;> simp [st]

theorem step_cons (x : Bool) (l u : List Bool) :
    TM2.step prog (⟨some (), none, st (x :: l) u⟩ : RCfg) =
      some ⟨some (), none, st l (x :: u)⟩ := by
  simp only [TM2.step, prog, TM2.stepAux]
  simp only [st, Bool.cond_false, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
    Option.getD_some, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
  funext k; cases k <;> simp [st]

theorem step_nil (u : List Bool) :
    TM2.step prog (⟨some (), none, st [] u⟩ : RCfg) = some ⟨none, none, st [] u⟩ := by
  simp only [TM2.step, prog, TM2.stepAux]
  simp only [st, Bool.cond_false, List.head?_nil, List.tail_nil, Option.isSome_none,
    Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
  funext k; cases k <;> simp [st]

theorem loop : ∀ (l u : List Bool),
    (flip bind (TM2.step prog))^[l.length + 1] (some (⟨some (), none, st l u⟩ : RCfg)) =
      some ⟨none, none, st [] (l.reverse ++ u)⟩ := by
  intro l
  induction l with
  | nil => intro u; exact step_nil u
  | cons x l ih =>
    intro u
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step prog) (some (⟨some (), none, st (x :: l) u⟩ : RCfg)) =
        some ⟨some (), none, st l (x :: u)⟩ := step_cons x l u
    rw [e, ih]
    simp

theorem run (l : List Bool) :
    (flip bind (TM2.step prog))^[l.length + 1] (some (initList tm l)) =
      some (haltList tm l.reverse) := by
  refine (congrArg (fun c => (flip bind (TM2.step prog))^[l.length + 1] (some c))
    (initList_eq tm l)).trans (Eq.trans ?_ (congrArg some (haltList_eq tm l.reverse)).symm)
  show (flip bind (TM2.step prog))^[l.length + 1]
    (some (⟨some (), none, Function.update (fun _ => []) false l⟩ : RCfg)) =
    some (⟨none, none, Function.update (fun _ => []) true l.reverse⟩ : RCfg)
  rw [← st_start, loop, ← st_end]
  simp

noncomputable def reverseComputable :
    TM2ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun x : List Bool => x.reverse) where
  tm := tm
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.X + 1
  outputsFun a :=
    { steps := a.length + 1
      evals_in_steps := by
        have hm : ∀ l : List Bool, List.map (Equiv.refl Bool).invFun l = l := fun l => by simp
        exact (congrArg (fun l => (flip bind (TM2.step prog))^[a.length + 1]
          (some (initList tm l))) (hm a)).trans
          ((run a).trans (congrArg (fun l => some (haltList tm l)) (hm a.reverse).symm))
      steps_le_m := by simp }

end Machines.Rev

namespace Machines
open Turing PEqualNP.Library

theorem output_length_poly (f : List Bool → List Bool)
    (hf : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) f) :
    ∃ q : Polynomial ℕ, ∀ x : List Bool, (f x).length ≤ q.eval x.length := by
  obtain ⟨c⟩ := hf
  refine ⟨Polynomial.X + Polynomial.C (maxPush c.tm) * c.time, fun x => ?_⟩
  obtain ⟨⟨steps, hev⟩, hle⟩ := c.outputsFun x
  have hev' : (flip bind (TM2.step c.tm.m))^[steps]
      (some (⟨some c.tm.main, c.tm.initialState, Function.update (fun _ => []) c.tm.k₀
        (List.map c.inputAlphabet.invFun x)⟩ : TM2.Cfg c.tm.Γ c.tm.Λ c.tm.σ)) =
      some (⟨none, c.tm.initialState, Function.update (fun _ => []) c.tm.k₁
        (List.map c.outputAlphabet.invFun (f x))⟩ : TM2.Cfg c.tm.Γ c.tm.Λ c.tm.σ) := by
    rw [← initList_eq, ← haltList_eq]; exact hev
  have key := run_length c.tm c.tm.k₁ steps _ _ hev'
  simp only [Function.update_self, List.length_map] at key
  have hin : ((Function.update (fun _ => ([] : List _)) c.tm.k₀
      (List.map c.inputAlphabet.invFun x) : ∀ k, List (c.tm.Γ k)) c.tm.k₁).length ≤ x.length := by
    by_cases hk : c.tm.k₁ = c.tm.k₀
    · rw [hk]; simp
    · rw [Function.update_of_ne hk]; simp
  rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
  calc (f x).length ≤ x.length + maxPush c.tm * steps := key.trans (by omega)
    _ ≤ x.length + maxPush c.tm * c.time.eval x.length :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ hle) _

end Machines



namespace Words
open Machines Table Library

noncomputable abbrev Word := List Bool
noncomputable abbrev un (n : ℕ) := List.replicate n true
noncomputable abbrev pairB := pairBits
noncomputable abbrev unpairB := unpair
noncomputable def hd (s : Word) := s.takeWhile id
noncomputable def dropN (s : Word) := (s.dropWhile id).tail
noncomputable def sel (f a b : Word) := if f = [] then a else b
noncomputable def mulU (a b : Word) := un (a.length * b.length)

theorem cptE {f g : Word → Word} (h : WordTime f) (e : ∀ s, f s = g s) : WordTime g :=
  funext e ▸ h

theorem unpairB_pairB (a b : Word) : unpairB (pairB a b) = (a,b) := by simp [unpair,pairBits]

theorem pairB_length (a b : Word) : (pairB a b).length = 2*a.length + b.length + 1 := by
  simp [pairBits]; omega

theorem unpairB_length (s : Word) :
    2*(unpairB s).1.length + (unpairB s).2.length ≤ s.length := by
  have h := congrArg List.length (List.takeWhile_append_dropWhile (p := id) (l := s))
  simp only [List.length_append] at h
  simp only [unpairB,unpair,List.length_take,List.length_drop,List.length_tail]
  omega

theorem un_succ (n : ℕ) : un (n+1) = true :: un n := rfl
@[simp] theorem un_length (n : ℕ) : (un n).length = n := List.length_replicate
@[simp] theorem un_zero : un 0 = [] := rfl
noncomputable abbrev cpt_const := constList_polyTime
private noncomputable def hdD : Bool → Bool → Bool × Option Bool
  | true, true => (true, some true)
  | _, _ => (false, none)

private theorem hdD_run (l : List Bool) :
    fstRun hdD (fun _ => none) false l = [] ∧
      fstRun hdD (fun _ => none) true l = l.takeWhile id := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons b l ih => cases b <;> simp [fstRun, hdD, ih.1, ih.2]

theorem cpt_hd :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) hd :=
  fst_polyTime _ _ _ hdD (fun _ => none) true (fun s => (hdD_run s).2.symm)

private noncomputable def dnD : Bool → Bool → Bool × Option Bool
  | false, true => (false, none)
  | false, false => (true, none)
  | true, b => (true, some b)

private theorem dnD_true (l : List Bool) : fstRun dnD (fun _ => none) true l = l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [fstRun, dnD, ih]

private theorem dnD_false (l : List Bool) :
    fstRun dnD (fun _ => none) false l = (l.dropWhile id).tail := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [fstRun, dnD, ih, dnD_true]

theorem cpt_dropN :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) dropN :=
  fst_polyTime _ _ _ dnD (fun _ => none) false (fun s => (dnD_false s).symm)

private noncomputable def tlD : Bool → Bool → Bool × Option Bool
  | false, _ => (true, none)
  | true, b => (true, some b)

private theorem tlD_true (l : List Bool) : fstRun tlD (fun _ => none) true l = l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [fstRun, tlD, ih]

private theorem tlD_false (l : List Bool) : fstRun tlD (fun _ => none) false l = l.tail := by
  cases l with
  | nil => rfl
  | cons b l => simp [fstRun, tlD, tlD_true]

theorem cpt_tail :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun s : List Bool => s.tail) :=
  fst_polyTime _ _ _ tlD (fun _ => none) false (fun s => (tlD_false s).symm)

theorem changeFn {α β Γ Δ : Type} {a : α → List Γ} {b : β → List Δ} {f g : α → β}
    (h : ComputableInPolyTime a b f) (he : ∀ x, f x = g x) : ComputableInPolyTime a b g :=
  funext he ▸ h

theorem cpt_ifEmpty :
    ComputableInPolyTime encodePair (fun x : List Bool => x)
      (fun p : List Bool × List Bool => if p.1 = [] then p.2 else []) := by
  obtain ⟨c⟩ := constList_polyTime []
  have hI := Iter.iter_polyTime (fun _ : List Bool => ([] : List Bool)) c 0 (by simp)
  refine changeFn (cpt_comp cpt_swap hI) ?_
  rintro ⟨x, w⟩
  cases x with
  | nil => simp
  | cons b l => simp [Function.iterate_succ_apply']

theorem cpt_ifNonempty :
    ComputableInPolyTime encodePair (fun x : List Bool => x)
      (fun p : List Bool × List Bool => if p.1 = [] then [] else p.2) := by
  have hneg : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun x : List Bool => if x = [] then [true] else []) :=
    cpt_comp (cpt_pair cpt_id (constList_polyTime [true])) cpt_ifEmpty
  refine changeFn (cpt_comp (cpt_first hneg) cpt_ifEmpty) ?_
  rintro ⟨x, w⟩
  cases x with
  | nil => simp
  | cons b l => simp

theorem cpt_app2 {u v : Word → Word} (hu : WordTime u) (hv : WordTime v) :
    WordTime (fun s => u s ++ v s) := cpt_comp (cpt_pair hu hv) cpt_append
theorem cpt_cons1 (b : Bool) {u : Word → Word} (h : WordTime u) :
    WordTime (fun s => b :: u s) := cpt_app2 (cpt_const [b]) h
theorem cpt_unary {u : Word → Word} (h : WordTime u) :
    WordTime (fun s => un (u s).length) := by
  have h' := cpt_comp h (Table.replicaTime true)
  exact h'
theorem cpt_pairB2 {u v : Word → Word} (hu : WordTime u) (hv : WordTime v) :
    WordTime (fun s => pairB (u s) (v s)) :=
  cpt_app2 (cpt_unary hu) (cpt_cons1 false (cpt_app2 hu hv))
theorem cpt_iter {g cnt arg : Word → Word} (hg : WordTime g) (k : ℕ)
    (hgl : ∀ y, (g y).length ≤ y.length+k) (hc : WordTime cnt) (ha : WordTime arg) :
    WordTime (fun s => g^[(cnt s).length] (arg s)) :=
  cpt_comp (cpt_pair ha hc) (Iter.iter_polyTime g hg.some k hgl)

theorem cpt_drop {n w : Word → Word} (hn : WordTime n) (hw : WordTime w) :
    WordTime (fun s => (w s).drop (n s).length) := by
  have he (k : ℕ) (l : Word) : List.tail^[k] l = l.drop k := by
    induction k generalizing l with
    | zero => simp
    | succ k ih => cases l <;> simp [Function.iterate_succ_apply,ih]
  exact cptE (cpt_iter cpt_tail 0 (by simp) hn hw) (fun _ => he _ _)

theorem cpt_rev {w : Word → Word} (h : WordTime w) : WordTime (fun s => (w s).reverse) :=
  cpt_comp h ⟨Rev.reverseComputable⟩

theorem cpt_take {n w : Word → Word} (hn : WordTime n) (hw : WordTime w) :
    WordTime (fun s => (w s).take (n s).length) := by
  apply cptE (cpt_rev (cpt_drop (cpt_drop hn hw) (cpt_rev hw)))
  intro s
  simp [List.drop_reverse]; omega

theorem cpt_unpairB1_1 {f : Word → Word} (hf : WordTime f) :
    WordTime (fun s => (unpairB (f s)).1) :=
  cpt_take (n := fun s => hd (f s)) (w := fun s => dropN (f s)) (cpt_comp hf cpt_hd) (cpt_comp hf cpt_dropN)
theorem cpt_unpairB2_1 {f : Word → Word} (hf : WordTime f) :
    WordTime (fun s => (unpairB (f s)).2) :=
  cpt_drop (n := fun s => hd (f s)) (w := fun s => dropN (f s)) (cpt_comp hf cpt_hd) (cpt_comp hf cpt_dropN)
noncomputable abbrev cpt_unpairB1 := cpt_unpairB1_1 cpt_id
noncomputable abbrev cpt_unpairB2 := cpt_unpairB2_1 cpt_id
theorem cpt_tail1 {f : Word → Word} (hf : WordTime f) : WordTime (fun s => (f s).tail) :=
  cpt_comp hf cpt_tail
theorem cpt_sel {f a b : List Bool → List Bool}
    (hf : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) f)
    (ha : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) a)
    (hb : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) b) :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun s => sel (f s) (a s) (b s)) := by
  have h1 := cpt_comp (cpt_pair hf ha) cpt_ifEmpty
  have h2 := cpt_comp (cpt_pair hf hb) cpt_ifNonempty
  refine cptE (cpt_app2 h1 h2) ?_
  intro s
  by_cases h : f s = [] <;> simp [sel, h]

theorem cpt_iterMeasure {g cnt arg : List Bool → List Bool} (hg : WordTime g)
    (m : List Bool → ℕ) (a : ℕ) (hm : ∀ y, m (g y) ≤ m y)
    (hgl : ∀ y, (g y).length ≤ y.length + m y) (ha : ∀ y, m y ≤ a * y.length + a)
    (hcnt : WordTime cnt) (harg : WordTime arg) :
    WordTime (fun s => g^[(cnt s).length] (arg s)) := by
  obtain ⟨c⟩ := hg
  exact cptE (cpt_comp (cpt_pair harg hcnt) (Iter.iter_polyTime_measure g c m a hm hgl ha))
    (fun _ => rfl)

theorem cpt_mulU2 {u v : Word → Word} (hu : WordTime u) (hv : WordTime v) :
    WordTime (fun s => mulU (u s) (v s)) := by
  let g (y : Word) := pairB (unpairB y).1 ((unpairB y).1 ++ (unpairB y).2)
  have hg : WordTime g := cpt_pairB2 cpt_unpairB1 (cpt_app2 cpt_unpairB1 cpt_unpairB2)
  let m (y : Word) := (unpairB y).1.length + 1
  have hi := cpt_iterMeasure hg m 2
    (fun y => by simp only [m,g,unpairB_pairB,le_refl])
    (fun y => by
      have h := unpairB_length y
      simp only [g,pairB_length,List.length_append,m]; omega)
    (fun y => by have h := unpairB_length y; dsimp [m]; omega)
    hv (cpt_pairB2 (cpt_unary hu) (cpt_const []))
  apply cptE (cpt_unpairB2_1 hi)
  intro s
  have h (n : ℕ) : g^[n] (pairB (un (u s).length) []) =
      pairB (un (u s).length) (un ((u s).length*n)) := by
    induction n with
    | zero => simp [un]
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih]
      simp only [g,unpairB_pairB,Nat.mul_succ,Nat.add_comm ((u s).length*n),un,List.replicate_add]
  simp only [h,unpairB_pairB,mulU]

end Words

namespace Table
open Machines Library UniformTemplate
private theorem productTime {a b : List Bool → ℕ}
    (ha : WordTime (fun x => List.replicate (a x) true))
    (hb : WordTime (fun x => List.replicate (b x) true)) :
    WordTime (fun x => List.replicate (a x*b x) true) := by
  simpa only [Words.mulU,List.length_replicate] using Words.cpt_mulU2 ha hb

private theorem exponentTime {n : List Bool → ℕ}
    (hn : WordTime (fun g => List.replicate (n g) true)) (r : ℕ) :
    WordTime (fun g => List.replicate (n g ^ r) true) := by
  induction r with
  | zero =>
    simp only [pow_zero]
    exact constList_polyTime [true]
  | succ r ih => simpa only [pow_succ] using productTime ih hn

theorem polynomialTime (p : Polynomial ℕ) :
    WordTime (fun g => List.replicate (p.eval g.length) true) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add,List.replicate_add]
    exact appTime hp hq
  | monomial n a =>
    simp only [Polynomial.eval_monomial]
    exact productTime (a := fun _ => a) (constList_polyTime _)
      (exponentTime (n := List.length) (replicaTime true) n)

private theorem initial_false (rs : List Rule) (N : ℕ) (hn : 0 < N) :
    ((List.range N).all fun t => lookup (rs.map (fun _ => List.replicate N false)) rs.length t)
      = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have ht := List.all_eq_true.mp h 0 (List.mem_range.mpr hn)
  simp only [lookup,List.getD_eq_getElem?_getD,List.getElem?_map] at ht
  cases he : rs[rs.length-1]? <;> simp [he,hn] at ht

theorem initial_time {n : List Bool → ℕ} (hn : ∀ g, 0 < n g)
    (sizeTime : WordTime (fun g => List.replicate (n g) true)) (r : ℕ) (rs : List Rule) :
    ComputableInPolyTime id encodePair (initial n r rs) := by
  let N (g : List Bool) := n g ^ r
  have ht : WordTime (fun g => List.replicate (N g) true) := exponentTime sizeTime r
  have hf : WordTime (fun g => List.replicate (N g) false) := by
    simpa only [List.length_replicate] using cpt_comp ht (replicaTime false)
  have rowsTime (ls : List Rule) :
      WordTime (fun g => writeRows (ls.map fun _ => List.replicate (N g) false)) := by
    induction ls with
    | nil => exact constList_polyTime []
    | cons _ ls ih =>
      simpa only [List.map_cons,writeRows,pairBits,List.length_replicate]
        using appTime ht (consTime false (appTime hf ih))
  have ps := consTime false (appTime (replicaTime true)
    (consTime false (appTime cpt_id (rowsTime rs))))
  have cs := productTime (a := fun _ => rs.length) (constList_polyTime _) ht
  have hp := cpt_pair ps cs
  change ComputableInPolyTime id encodePair (fun g =>
    (packed n r rs g (rs.map fun _ => List.replicate (N g) false),
     List.replicate (rs.length*N g) true))
  have hb (g : List Bool) := initial_false rs (N g) (pow_pos (hn g) r)
  convert hp using 1 <;> try rfl
  funext g
  dsimp only [packed]
  change (((List.range (N g)).all _) :: _, _) = _
  rw [hb g]
  rfl

end Table

namespace Inclusion
open Library
theorem pSubsetNP : P ⊆ NP := by
  intro L h
  obtain ⟨f,hf,ht⟩ := h
  refine ⟨{p | p.1 ∈ L},0,⟨fun p => f p.1,fun p => hf p.1,Machines.cpt_comp Machines.cpt_fst ht⟩,?_⟩
  intro x
  exact ⟨fun h => ⟨[],by simp,h⟩,fun ⟨_,_,h⟩ => h⟩
end Inclusion

namespace Cook

open Micro ClauseGrid UniformTemplate Search Library

noncomputable def layoutFormula (c : Code) (p q : Polynomial ℕ) (x : List Bool) : CNF :=
  Split.split (formula c p q x)

noncomputable def layoutAnswer (c : Code) (p q : Polynomial ℕ) (r : ℕ) (rs : List Rule) (x : List Bool) : Bool :=
  let f := layoutFormula c p q x
  answer (rows f * cols f) r (mask f) rs

theorem np_grid {L : Language Bool} (hL : L ∈ NP) :
    ∃ (c : Code) (p q : Polynomial ℕ), ∀ x,
      let f := layoutFormula c p q x
      x ∈ L ↔ threeCol (rows f * cols f) (mask f) = true := by
  obtain ⟨c,p,q,h⟩ := np_formula hL
  refine ⟨c,p,q,fun x => ?_⟩
  exact (h x).trans ((Split.satisfiable_split _).symm.trans
    (formula_grid _ (Split.isKCNF_split _)).symm)

noncomputable def TableauEvalTime : Prop :=
  ∀ (c : Code) (p q : Polynomial ℕ) (r : ℕ) (rs : List Rule), WellFormed r true rs = true →
    ComputableInPolyTime (fun x : List Bool => x) Computability.encodeBool (layoutAnswer c p q r rs)

theorem of_tableau_time (ht : TableauEvalTime) :
(∃ (r : ℕ) (rules : List PEqualNP.UniformTemplate.Rule),
  PEqualNP.UniformTemplate.WellFormed r true rules = true ∧
  ∀ (R C : ℕ) (d : ℕ → ℕ → Fin 3) (m : ℕ), 1 ≤ R → 1 ≤ C →
    (∀ u v : ℕ, u < v → v < R * C →
      (PEqualNP.UniformTemplate.adj m u v = true ↔
        ((v = u + 1 ∧ u % C + 1 < C) ∨
         v = u + C ∨
         (v = u + C + 1 ∧ u % C + 1 < C ∧ d (u / C) (u % C) = 1) ∨
         (v + 1 = u + C ∧ 1 ≤ u % C ∧ d (u / C) (u % C - 1) = 2)))) →
    PEqualNP.UniformTemplate.answer (R * C) r m rules = PEqualNP.UniformTemplate.threeCol (R * C) m) →
PEqualNP.Library.P = PEqualNP.Library.NP := by
  rintro ⟨r,rs,hw,hgrid⟩
  apply Set.Subset.antisymm Inclusion.pSubsetNP
  intro L hL
  obtain ⟨c,p,q,h⟩ := np_grid hL
  refine ⟨layoutAnswer c p q r rs,?_,ht c p q r rs hw⟩
  intro x
  let f := layoutFormula c p q x
  have ha := hgrid (rows f) (cols f) (diagonal f) (mask f)
    (Nat.succ_pos _) (Nat.succ_pos _) (mask_spec f)
  exact (h x).trans ((congrArg (fun b => b = true) ha).symm.to_iff)

end Cook

namespace Cook

open Micro ClauseGrid UniformTemplate Library

noncomputable def graphSize (c : Code) (p q : Polynomial ℕ) (x : List Bool) :=
  let f := layoutFormula c p q x
  rows f * cols f

noncomputable def edgeAt (c : Code) (p q : Polynomial ℕ) (x : List Bool) (u v : ℕ) : Bool :=
  let f := layoutFormula c p q x
  gridEdge (cols f) (diagonal f) (min u v) (max u v) && (u != v)

private theorem edgeAt_spec (c : Code) (p q : Polynomial ℕ) (x : List Bool)
    (u v : ℕ) (hu : u < graphSize c p q x) (hv : v < graphSize c p q x) :
    edgeAt c p q x u v = adj (mask (layoutFormula c p q x)) u v := by
  let f := layoutFormula c p q x
  have ordered (a b : ℕ) (hab : a < b) (hb : b < graphSize c p q x) :
      edgeAt c p q x a b = adj (mask f) a b := by
    simp only [edgeAt,min_eq_left hab.le,max_eq_right hab.le,bne_iff_ne.mpr hab.ne,Bool.and_true]
    exact Bool.eq_iff_iff.mpr (graphMask_spec _ _ a b hab hb).symm
  rcases lt_trichotomy u v with h | rfl | h
  · exact ordered u v h hv
  · simp [edgeAt,adj]
  · have he : edgeAt c p q x u v = edgeAt c p q x v u := by
      simp only [edgeAt,min_comm u v,max_comm u v,show (u != v) = (v != u) from bne_comm]
    have ha : adj (mask f) u v = adj (mask f) v u := by
      simp only [adj,pairIdx,min_comm u v,max_comm u v,show (u != v) = (v != u) from bne_comm]
    exact he.trans ((ordered _ _ h hu).trans ha.symm)

noncomputable def setupTime : Prop :=
  ∀ (c : Code) (p q : Polynomial ℕ) (r : ℕ) (rs : List Rule), WellFormed r true rs = true →
    ComputableInPolyTime id encodePair (Table.initial (graphSize c p q) r rs)

noncomputable def roundTime : Prop :=
  ∀ (c : Code) (p q : Polynomial ℕ) (r : ℕ) (rs : List Rule), WellFormed r true rs = true →
    ComputableInPolyTime id id (Table.oneStep (graphSize c p q) (edgeAt c p q) r rs)

theorem of_setup_and_round (hi : setupTime) (hs : roundTime) :
(∃ (r : ℕ) (rules : List PEqualNP.UniformTemplate.Rule),
  PEqualNP.UniformTemplate.WellFormed r true rules = true ∧
  ∀ (R C : ℕ) (d : ℕ → ℕ → Fin 3) (m : ℕ), 1 ≤ R → 1 ≤ C →
    (∀ u v : ℕ, u < v → v < R * C →
      (PEqualNP.UniformTemplate.adj m u v = true ↔
        ((v = u + 1 ∧ u % C + 1 < C) ∨
         v = u + C ∨
         (v = u + C + 1 ∧ u % C + 1 < C ∧ d (u / C) (u % C) = 1) ∨
         (v + 1 = u + C ∧ 1 ≤ u % C ∧ d (u / C) (u % C - 1) = 2)))) →
    PEqualNP.UniformTemplate.answer (R * C) r m rules = PEqualNP.UniformTemplate.threeCol (R * C) m) →
PEqualNP.Library.P = PEqualNP.Library.NP := by
  apply of_tableau_time
  intro c p q r rs hw
  have hm := Table.eval_poly_of_parts _ _ r rs (hi c p q r rs hw) (hs c p q r rs hw)
  have he (x : List Bool) : Table.tableAnswer (graphSize c p q x) r (edgeAt c p q x) rs =
      layoutAnswer c p q r rs x := by
    let f := layoutFormula c p q x
    let n := graphSize c p q x
    have hn : 0 < n := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    change Table.tableAnswer n r _ rs = answer n r (mask f) rs
    rw [←Table.tableAnswer_eq]
    exact Table.answer_edge_congr hn r rs (edgeAt_spec c p q x)
  rw [←funext he]
  exact hm

end Cook

namespace Cook

open Micro UniformTemplate Library

noncomputable def sizeTime : Prop :=
  ∀ (c : Code) (p q : Polynomial ℕ),
    Table.WordTime (fun g => List.replicate (graphSize c p q g) true)

theorem of_size_and_round (hh : sizeTime) (hs : roundTime) :
(∃ (r : ℕ) (rules : List PEqualNP.UniformTemplate.Rule),
  PEqualNP.UniformTemplate.WellFormed r true rules = true ∧
  ∀ (R C : ℕ) (d : ℕ → ℕ → Fin 3) (m : ℕ), 1 ≤ R → 1 ≤ C →
    (∀ u v : ℕ, u < v → v < R * C →
      (PEqualNP.UniformTemplate.adj m u v = true ↔
        ((v = u + 1 ∧ u % C + 1 < C) ∨
         v = u + C ∨
         (v = u + C + 1 ∧ u % C + 1 < C ∧ d (u / C) (u % C) = 1) ∨
         (v + 1 = u + C ∧ 1 ≤ u % C ∧ d (u / C) (u % C - 1) = 2)))) →
    PEqualNP.UniformTemplate.answer (R * C) r m rules = PEqualNP.UniformTemplate.threeCol (R * C) m) →
PEqualNP.Library.P = PEqualNP.Library.NP := by
  apply of_setup_and_round _ hs
  intro c p q r rs _
  exact Table.initial_time (n := graphSize c p q)
    (fun _ => Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (hh c p q) r rs

end Cook

namespace Words
open Machines Table Library

noncomputable def tk (p w : List Bool) : List Bool := (unpairB (mulU p [true] ++ false :: w)).1

theorem tk_eq (p w : List Bool) : tk p w = w.take p.length := by
  have h1 : (mulU p [true] ++ false :: w).takeWhile id = un p.length := by
    simp [mulU, un]
  have h2 : (mulU p [true] ++ false :: w).dropWhile id = false :: w := by
    simp [mulU, un]
  simp [tk, unpairB, unpair, h1, h2, un]

theorem tk_length (p w : List Bool) : (tk p w).length ≤ p.length := by
  rw [tk_eq, List.length_take]
  exact Nat.min_le_left _ _

theorem cpt_tk {p w : List Bool → List Bool} (hp : WordTime p) (hw : WordTime w) :
    WordTime (fun s => tk (p s) (w s)) :=
  cpt_unpairB1_1 (cpt_app2 (cpt_mulU2 hp (cpt_const [true])) (cpt_cons1 false hw))

noncomputable def lstep (f : List Bool → List Bool) (y : List Bool) : List Bool :=
  pairB (unpairB y).1 (pairB (unpairB (unpairB y).2).1.tail
    (pairB (unpairB (unpairB (unpairB y).2).2).1
      (tk (unpairB y).1 (f (pairB (unpairB (unpairB y).2).1.tail
        (unpairB (unpairB (unpairB y).2).2).1)) ++ (unpairB (unpairB (unpairB y).2).2).2)))

theorem cpt_lstep {f : List Bool → List Bool} (hf : WordTime f) : WordTime (lstep f) := by
  have h1 : WordTime (fun y => (unpairB y).1) := cpt_unpairB1
  have h2 : WordTime (fun y => (unpairB y).2) := cpt_unpairB2
  have hr := cpt_tail1 (cpt_unpairB1_1 h2)
  have h3 := cpt_unpairB2_1 h2
  have harg := cpt_unpairB1_1 h3
  have hacc := cpt_unpairB2_1 h3
  exact cpt_pairB2 h1 (cpt_pairB2 hr (cpt_pairB2 harg
    (cpt_app2 (cpt_tk h1 (cpt_comp (cpt_pairB2 hr harg) hf)) hacc)))

theorem lstep_pairB (f : List Bool → List Bool) (pad r arg acc : List Bool) :
    lstep f (pairB pad (pairB r (pairB arg acc))) =
      pairB pad (pairB r.tail (pairB arg (tk pad (f (pairB r.tail arg)) ++ acc))) := by
  simp only [lstep, unpairB_pairB]

theorem lstep_measure (f : List Bool → List Bool) (y : List Bool) :
    (unpairB (lstep f y)).1.length + 3 ≤ (unpairB y).1.length + 3 := by
  simp only [lstep, unpairB_pairB]
  exact le_rfl

theorem lstep_length (f : List Bool → List Bool) (y : List Bool) :
    (lstep f y).length ≤ y.length + ((unpairB y).1.length + 3) := by
  have h1 := unpairB_length y
  have h2 := unpairB_length (unpairB y).2
  have h3 := unpairB_length (unpairB (unpairB y).2).2
  have h4 := tk_length (unpairB y).1 (f (pairB (unpairB (unpairB y).2).1.tail
        (unpairB (unpairB (unpairB y).2).2).1))
  have h5 : (unpairB (unpairB y).2).1.tail.length ≤ (unpairB (unpairB y).2).1.length := by
    simp
  simp only [lstep, pairB_length, List.length_append]
  omega

theorem lstep_iter (f : List Bool → List Bool) (pad arg : List Bool) (n : ℕ)
    (hpad : ∀ i < n, (f (pairB (un i) arg)).length ≤ pad.length) (acc : List Bool) :
    (lstep f)^[n] (pairB pad (pairB (un n) (pairB arg acc))) =
      pairB pad (pairB [] (pairB arg
        ((List.range n).flatMap (fun i => f (pairB (un i) arg)) ++ acc))) := by
  induction n generalizing acc with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, lstep_pairB, un_succ, List.tail_cons, tk_eq,
      List.take_of_length_le (hpad n (by omega)), ih (fun i hi => hpad i (by omega)),
      List.range_succ, List.flatMap_append]
    simp

theorem cpt_flatMapRange {f cnt arg : List Bool → List Bool} (hf : WordTime f) (hcnt : WordTime cnt)
    (harg : WordTime arg) :
    WordTime (fun s => (List.range (cnt s).length).flatMap fun i => f (pairB (un i) (arg s))) := by
  obtain ⟨P, hP⟩ := output_length_poly f hf
  have hpad : WordTime (fun s => List.replicate (P.eval (pairB (cnt s) (arg s)).length) true) :=
    cpt_comp (cpt_pairB2 hcnt harg) (Table.polynomialTime P)
  have hun : WordTime (fun s => mulU (cnt s) [true]) := cpt_mulU2 hcnt (cpt_const [true])
  have hinit := cpt_pairB2 hpad (cpt_pairB2 hun (cpt_pairB2 harg (cpt_const [])))
  have hit := cpt_iterMeasure (cpt_lstep hf) (fun y => (unpairB y).1.length + 3) 3
    (lstep_measure f) (lstep_length f)
    (fun y => by have := unpairB_length y; omega) hcnt hinit
  have hout := cpt_unpairB2_1 (cpt_unpairB2_1 (cpt_unpairB2_1 hit))
  refine cptE hout (fun s => ?_)
  have e : mulU (cnt s) [true] = un (cnt s).length := by simp [mulU]
  have hb : ∀ i < (cnt s).length, (f (pairB (un i) (arg s))).length ≤
      (List.replicate (P.eval (pairB (cnt s) (arg s)).length) true).length := by
    intro i hi
    rw [List.length_replicate]
    refine (hP _).trans (eval_mono P ?_)
    rw [pairB_length, pairB_length, un_length]
    omega
  show (unpairB (unpairB (unpairB ((lstep f)^[(cnt s).length]
    (pairB _ (pairB (mulU (cnt s) [true]) (pairB (arg s) []))))).2).2).2 = _
  rw [e, lstep_iter f _ (arg s) (cnt s).length hb, unpairB_pairB, unpairB_pairB, unpairB_pairB]
  simp

end Words

namespace Words

open Machines Table Library

noncomputable def W {α : Type} (e : α → Word) (f : α → Word) : Prop :=
  ∃ g, WordTime g ∧ ∀ x, g (e x) = f x
noncomputable abbrev N {α : Type} (e : α → Word) (f : α → ℕ) := W e (fun x => un (f x))
noncomputable abbrev B {α : Type} (e : α → Word) (f : α → Bool) := W e (fun x => [f x])
noncomputable abbrev Test {α : Type} (e : α → Word) (p : α → Prop) [DecidablePred p] :=
  B e (fun x => decide (p x))

variable {α β : Type} {e : α → Word} {d : β → Word}

theorem wId : W e e := ⟨id,cpt_id,fun _ => rfl⟩
theorem wK (v : Word) : W e (fun _ => v) := ⟨_,cpt_const v,fun _ => rfl⟩
theorem nK (v : ℕ) : N e (fun _ => v) := wK _
theorem bK (v : Bool) : B e (fun _ => v) := wK _
theorem wEq {f g : α → Word} (h : W e f) (he : ∀ x, f x = g x) : W e g :=
  funext he ▸ h
theorem wSub {f : α → Word} (h : W e f) {a : β → α} (ha : W d (fun x => e (a x))) :
    W d (fun x => f (a x)) := by
  obtain ⟨g,hg,eg⟩ := h
  obtain ⟨k,hk,ek⟩ := ha
  exact ⟨_,cpt_comp hk hg,fun x => by dsimp; rw [ek,eg]⟩
theorem wOne {f : α → Word} {g : Word → Word} (h : W e f) (hg : WordTime g) :
    W e (fun x => g (f x)) := wSub (e := id) ⟨g,hg,fun _ => rfl⟩ h
theorem wTwo {f g : α → Word} (hf : W e f) (hg : W e g) (op : Word → Word → Word)
    (hop : ∀ {u v : Word → Word}, WordTime u → WordTime v → WordTime (fun x => op (u x) (v x))) :
    W e (fun x => op (f x) (g x)) := by
  obtain ⟨u,hu,eu⟩ := hf
  obtain ⟨v,hv,ev⟩ := hg
  exact ⟨_,hop hu hv,fun x => by dsimp; rw [eu,ev]⟩
theorem wApp {f g : α → Word} (hf : W e f) (hg : W e g) : W e (fun x => f x ++ g x) :=
  wTwo hf hg (· ++ ·) (fun hu hv => cpt_app2 hu hv)
theorem wPair {f g : α → Word} (hf : W e f) (hg : W e g) :
    W e (fun x => pairB (f x) (g x)) := wTwo hf hg pairB (fun hu hv => cpt_pairB2 hu hv)
theorem wFst {f : α → Word} (hf : W e f) : W e (fun x => (unpair (f x)).1) :=
  wOne hf cpt_unpairB1
theorem wSnd {f : α → Word} (hf : W e f) : W e (fun x => (unpair (f x)).2) :=
  wOne hf cpt_unpairB2
theorem wTail {f : α → Word} (hf : W e f) : W e (fun x => (f x).tail) := wOne hf cpt_tail
theorem wLen {f : α → Word} (hf : W e f) : N e (fun x => (f x).length) :=
  wOne hf (cpt_unary cpt_id)
theorem nAdd {f g : α → ℕ} (hf : N e f) (hg : N e g) : N e (fun x => f x + g x) :=
  wEq (wApp hf hg) (fun _ => (List.replicate_add ..).symm)
theorem nMul {f g : α → ℕ} (hf : N e f) (hg : N e g) : N e (fun x => f x * g x) := by
  apply wEq (wTwo hf hg mulU (fun u v => cpt_mulU2 u v))
  simp [mulU]
theorem nPow {f : α → ℕ} (hf : N e f) (k : ℕ) : N e (fun x => f x ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using (nK (e := e) 1)
  | succ k ih => simpa only [pow_succ] using nMul ih hf
theorem wDrop {n : α → ℕ} {f : α → Word} (hn : N e n) (hf : W e f) :
    W e (fun x => (f x).drop (n x)) := by
  apply wEq (wTwo hn hf (fun a b => b.drop a.length) (fun u v => cpt_drop u v))
  simp
theorem wTake {n : α → ℕ} {f : α → Word} (hn : N e n) (hf : W e f) :
    W e (fun x => (f x).take (n x)) := by
  apply wEq (wTwo hn hf (fun a b => b.take a.length) (fun u v => cpt_take u v))
  simp
theorem nSub {f g : α → ℕ} (hf : N e f) (hg : N e g) : N e (fun x => f x - g x) :=
  wEq (wDrop hg hf) (fun _ => List.drop_replicate ..)
theorem wSel {f g h : α → Word} (hf : W e f) (hg : W e g) (hh : W e h) :
    W e (fun x => if f x = [] then g x else h x) := by
  obtain ⟨u,hu,eu⟩ := hf
  obtain ⟨v,hv,ev⟩ := hg
  obtain ⟨z,hz,ez⟩ := hh
  exact ⟨_,cpt_sel hu hv hz,fun x => by simp only [sel,eu,ev,ez]⟩
theorem wIf {f : α → Bool} {g h : α → Word} (hf : B e f) (hg : W e g) (hh : W e h) :
    W e (fun x => if f x then g x else h x) := by
  apply wEq (wSel (wOne hf cpt_hd) hh hg)
  intro x; cases f x <;> rfl
theorem bNot {p : α → Bool} (hp : B e p) : B e (fun x => !p x) := by
  apply wEq (wIf hp (wK [false]) (wK [true]))
  intro x; dsimp only; cases p x <;> rfl
theorem bAnd {p q : α → Bool} (hp : B e p) (hq : B e q) : B e (fun x => p x && q x) := by
  apply wEq (wIf hp hq (wK [false]))
  intro x; dsimp only; cases p x <;> rfl
theorem bOr {p q : α → Bool} (hp : B e p) (hq : B e q) : B e (fun x => p x || q x) := by
  apply wEq (wIf hp (wK [true]) hq)
  intro x; dsimp only; cases p x <;> rfl
theorem nLt {f g : α → ℕ} (hf : N e f) (hg : N e g) : Test e (fun x => f x < g x) := by
  apply wEq (wSel (nSub hg hf) (wK [false]) (wK [true]))
  intro x; by_cases h : f x < g x <;> simp [h,un,Nat.sub_eq_zero_iff_le,show g x ≤ f x ↔ ¬ f x < g x by omega]
theorem nLe {f g : α → ℕ} (hf : N e f) (hg : N e g) : Test e (fun x => f x ≤ g x) := by
  apply wEq (bNot (nLt hg hf))
  intro x; dsimp only; by_cases h : f x ≤ g x <;> simp [h,show g x < f x ↔ ¬ f x ≤ g x by omega]
theorem nEq {f g : α → ℕ} (hf : N e f) (hg : N e g) : Test e (fun x => f x = g x) := by
  apply wEq (bAnd (nLe hf hg) (nLe hg hf))
  intro x; dsimp only; by_cases h : f x ≤ g x <;> by_cases k : g x ≤ f x <;> simp_all <;> omega
theorem bGet {f : α → Word} {i : α → ℕ} (hf : W e f) (hi : N e i) :
    B e (fun x => (f x).getD (i x) false) := by
  apply wEq (wTake (nK 1) (wApp (wDrop hi hf) (wK [false])))
  intro x
  dsimp only
  have h : ((f x).drop (i x))[0]? = (f x)[i x]? := by simp
  rw [List.getD_eq_getElem?_getD,←h]
  cases (f x).drop (i x) <;> rfl

noncomputable def extended (e : α → Word) (y : ℕ × α) := pairB (un y.1) (e y.2)
theorem wIndex : N (extended e) Prod.fst :=
  ⟨_,cpt_unpairB1,fun x => congrArg Prod.fst (unpairB_pairB (un x.1) (e x.2))⟩
theorem wLift {f : α → Word} (hf : W e f) : W (extended e) (fun y => f y.2) :=
  wSub hf (a := Prod.snd) ⟨_,cpt_unpairB2,fun x => congrArg Prod.snd (unpairB_pairB (un x.1) (e x.2))⟩
theorem wRange {n : α → ℕ} (hn : N e n) {f : ℕ → α → Word}
    (hf : W (extended e) (fun y => f y.1 y.2)) :
    W e (fun x => (List.range (n x)).flatMap (fun i => f i x)) := by
  obtain ⟨c,hc,ec⟩ := hn
  obtain ⟨g,hg,eg⟩ := hf
  refine ⟨_,cpt_flatMapRange hg hc cpt_id,fun x => ?_⟩
  simp only [ec,un_length]
  exact List.flatMap_congr (fun i _ => eg (i,x))
theorem bMap {n : α → ℕ} (hn : N e n) {f : ℕ → α → Bool}
    (hf : B (extended e) (fun y => f y.1 y.2)) :
    W e (fun x => (List.range (n x)).map (fun i => f i x)) := by
  apply wEq (wRange (f := fun i x => [f i x]) hn hf)
  intro x; induction List.range (n x) with
  | nil => rfl
  | cons a l ih => simp [ih]
theorem bAny {f : α → Word} (hf : W e f) : B e (fun x => (f x).any id) := by
  have ht : WordTime (fun l => l.filter id) := by
    apply filterMap_polyTime _ _ _ (fun b : Bool => if b then some b else none)
    intro l
    induction l with
    | nil => rfl
    | cons b l ih => cases b <;> simp_all
  apply wEq (wSel (wOne hf ht) (wK [false]) (wK [true]))
  intro x
  by_cases h : true ∈ f x <;> simp [List.any_eq_true,List.filter_eq_nil_iff,h] at *
theorem bAll {f : α → Word} (hf : W e f) : B e (fun x => (f x).all id) := by
  have ht : WordTime (fun l => l.filter (!·)) := by
    apply filterMap_polyTime _ _ _ (fun b : Bool => if b then none else some b)
    intro l
    induction l with
    | nil => rfl
    | cons b l ih => cases b <;> simp_all
  apply wEq (wSel (wOne hf ht) (wK [true]) (wK [false]))
  intro x
  by_cases h : false ∈ f x <;> simp [List.all_eq_true,List.filter_eq_nil_iff,h] at *

end Words

namespace Words

open Table Machines Library

variable {α β γ : Type} {e : α → Word}

theorem nIf {p : α → Prop} [DecidablePred p] {a b : α → ℕ}
    (hp : Test e p) (ha : N e a) (hb : N e b) : N e (fun x => if p x then a x else b x) := by
  apply wEq (wIf hp ha hb)
  intro x; by_cases h : p x <;> simp [h]
theorem propIf {p : α → Prop} [DecidablePred p] {a b : α → Word}
    (hp : Test e p) (ha : W e a) (hb : W e b) : W e (fun x => if p x then a x else b x) := by
  apply wEq (wIf hp ha hb)
  intro x; by_cases h : p x <;> simp [h]
theorem tAnd {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (hp : Test e p) (hq : Test e q) : Test e (fun x => p x ∧ q x) := by
  apply wEq (bAnd hp hq)
  intro x; by_cases h : p x <;> simp [h]
theorem tOr {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (hp : Test e p) (hq : Test e q) : Test e (fun x => p x ∨ q x) := by
  apply wEq (bOr hp hq)
  intro x; by_cases h : p x <;> simp [h]
theorem bTrue {p : α → Bool} (hp : B e p) : Test e (fun x => p x = true) := by
  apply wEq hp; intro x; simp
theorem wRepeat {k : α → ℕ} (hk : N e k) (b : Bool) : W e (fun x => List.replicate (k x) b) := by
  have h : WordTime (fun s => List.replicate s.length b) := by
    apply filterMap_polyTime _ _ _ (fun _ : Bool => some b)
    intro s
    induction s with
    | nil => rfl
    | cons a s ih => simp_all [List.replicate_succ]
  exact wEq (wOne hk h) (by simp)

theorem rangeCut (n k : ℕ) : (List.range n).flatMap (fun i => if i < k then [true] else []) =
    un (min n k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,ih]
    by_cases h : n < k
    · simp [h,Nat.min_eq_left h.le,List.replicate_add]
    · simp [h,Nat.min_eq_right (Nat.le_of_not_gt h),Nat.min_eq_right (show k ≤ n+1 by omega)]

theorem nDiv {a b : α → ℕ} (ha : N e a) (hb : N e b) : N e (fun x => a x / b x) := by
  have htest := nLe (nMul (nAdd (wIndex (e := e)) (nK 1)) (wLift hb)) (wLift ha)
  have h := wRange (f := fun i x => if (i+1)*b x ≤ a x then [true] else []) ha
    (propIf htest (wK [true]) (wK []))
  apply wEq (propIf (nEq hb (nK 0)) (wK []) h)
  intro x; dsimp only
  by_cases hb' : b x = 0
  · simp [hb']
  · simp only [hb',↓reduceIte]
    have eqn (i : ℕ) : (i+1)*b x ≤ a x ↔ i < a x / b x := (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hb')).symm
    simp only [eqn,rangeCut,Nat.min_eq_right (Nat.div_le_self ..)]
theorem nMod {a b : α → ℕ} (ha : N e a) (hb : N e b) : N e (fun x => a x % b x) :=
  wEq (nSub ha (nMul hb (nDiv ha hb))) (fun x => by dsimp only; rw [Nat.mod_eq_sub_mul_div])
theorem nMin {a b : α → ℕ} (ha : N e a) (hb : N e b) : N e (fun x => min (a x) (b x)) := by
  simpa only [min_def] using nIf (nLe ha hb) ha hb
theorem nMax {a b : α → ℕ} (ha : N e a) (hb : N e b) : N e (fun x => max (a x) (b x)) := by
  simpa only [max_def] using nIf (nLe ha hb) hb ha

noncomputable def encList {δ : Type} (v : δ → Word) (l : List δ) := l.flatMap (fun a => pairB (v a) [])
noncomputable abbrev L {δ : Type} (e : α → Word) (v : δ → Word) (l : α → List δ) :=
  W e (fun x => encList v (l x))
theorem encCons {v : β → Word} (a : β) (l : List β) :
    encList v (a::l) = pairB (v a) (encList v l) := by simp [encList,pairBits]
theorem encApp {v : β → Word} (l m : List β) :
    encList v (l++m) = encList v l ++ encList v m := List.flatMap_append
theorem lCons {v : β → Word} {a : α → β} {l : α → List β} (ha : W e (fun x => v (a x)))
    (hl : L e v l) : L e v (fun x => a x :: l x) :=
  wEq (wPair ha hl) (fun _ => (encCons ..).symm)
theorem lApp {v : β → Word} {l m : α → List β} (hl : L e v l) (hm : L e v m) :
    L e v (fun x => l x ++ m x) := wEq (wApp hl hm) (fun _ => (encApp ..).symm)
theorem encDrop (v : β → Word) (k : ℕ) (l : List β) :
    (fun s => (unpairB s).2)^[k] (encList v l) = encList v (l.drop k) := by
  induction k generalizing l with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases l with
    | nil =>
      rw [show (unpairB (encList v [])).2 = encList v [] by rfl,List.drop_nil]
      simpa only [List.drop_nil] using ih []
    | cons a l => simp only [encCons,unpairB_pairB,List.drop_succ_cons]; exact ih l
theorem lDrop {v : β → Word} {l : α → List β} {i : α → ℕ} (hl : L e v l) (hi : N e i) :
    L e v (fun x => (l x).drop (i x)) := by
  apply wEq (wTwo hi hl (fun n s => (fun t => (unpairB t).2)^[n.length] s)
    (fun hu hv => cpt_iter cpt_unpairB2 0 (fun y => by have := unpairB_length y; omega) hu hv))
  intro x; simpa only [un_length] using encDrop v (i x) (l x)
theorem encNil (v : β → Word) (l : List β) : encList v l = [] ↔ l = [] := by
  cases l with
  | nil => simp [encList]
  | cons a l => simp [encCons,pairBits]
theorem encLen (v : β → Word) (l : List β) : l.length ≤ (encList v l).length := by
  induction l with
  | nil => simp
  | cons a l ih => rw [encCons,pairB_length,List.length_cons]; omega
theorem lLen {v : β → Word} {l : α → List β} (hl : L e v l) : N e (fun x => (l x).length) := by
  have h := wRange (f := fun i x => if encList v ((l x).drop i) = [] then [] else [true])
    (wLen hl) (wSel (lDrop (wLift hl) wIndex) (wK []) (wK [true]))
  apply wEq h
  intro x
  simp only [encNil,List.drop_eq_nil_iff]
  have he (i : ℕ) : (if (l x).length ≤ i then [] else [true]) =
      (if i < (l x).length then [true] else []) := by by_cases h : i < (l x).length <;> simp [h,show (l x).length ≤ i ↔ ¬ i < (l x).length by omega]
  simp only [he,rangeCut,Nat.min_eq_right (encLen _ _)]
theorem lGet {v : β → Word} {l : α → List β} {i : α → ℕ} (hl : L e v l) (hi : N e i)
    (df : β) : W e (fun x => v ((l x).getD (i x) df)) := by
  have hd := lDrop hl hi
  apply wEq (wSel hd (wK (v df)) (wFst hd))
  intro x
  dsimp only
  have he : ((l x).drop (i x))[0]? = (l x)[i x]? := by simp
  rw [List.getD_eq_getElem?_getD,←he]
  have h (z : List β) : (if encList v z = [] then v df else (unpair (encList v z)).1) =
      v (z[0]?.getD df) := by
    cases z with
    | nil => rfl
    | cons a l => have he : encList v (a::l) ≠ [] := fun hh => List.cons_ne_nil _ _ ((encNil _ _).mp hh)
                  simp only [he,↓reduceIte]; rw [encCons]; exact congrArg Prod.fst (unpairB_pairB _ _)
  exact h _

theorem lRange {v : β → Word} {n : α → ℕ} {f : ℕ → α → β} (hn : N e n)
    (hf : W (extended e) (fun y => v (f y.1 y.2))) :
    L e v (fun x => (List.range (n x)).map (fun i => f i x)) := by
  apply wEq (wRange (f := fun i x => pairB (v (f i x)) []) hn (wPair hf (wK [])))
  simp [encList,List.flatMap_map]
theorem lJoinRange {v : β → Word} {n : α → ℕ} {f : ℕ → α → List β} (hn : N e n)
    (hf : L (extended e) v (fun y => f y.1 y.2)) :
    L e v (fun x => (List.range (n x)).flatMap (fun i => f i x)) := by
  apply wEq (wRange (f := fun i x => encList v (f i x)) hn hf)
  simp [encList,List.flatMap_assoc]
theorem rangeGet (l : List β) (df : β) : (List.range l.length).map (fun i => l.getD i df) = l := by
  apply List.ext_getElem <;> simp_all
theorem lMap {v : β → Word} {z : γ → Word} {l : α → List β} {f : α → β → γ}
    (hl : L e v l) (df : β)
    (hf : ∀ (i : ℕ × α → β), W (extended e) (fun y => v (i y)) →
      W (extended e) (fun y => z (f y.2 (i y)))) : L e z (fun x => (l x).map (f x)) := by
  apply wEq (lRange (f := fun i x => f x ((l x).getD i df)) (lLen hl)
    (hf _ (lGet (l := fun y : ℕ × α => l y.2) (v := v) (wLift hl) wIndex df)))
  intro x; dsimp only; conv_rhs => rw [←rangeGet (l x) df]
  simp only [List.map_map,Function.comp_def]
theorem lFlat {v : β → Word} {z : γ → Word} {l : α → List β} {f : α → β → List γ}
    (hl : L e v l) (df : β)
    (hf : ∀ (i : ℕ × α → β), W (extended e) (fun y => v (i y)) →
      L (extended e) z (fun y => f y.2 (i y))) : L e z (fun x => (l x).flatMap (f x)) := by
  apply wEq (lJoinRange (f := fun i x => f x ((l x).getD i df)) (lLen hl)
    (hf _ (lGet (l := fun y : ℕ × α => l y.2) (v := v) (wLift hl) wIndex df)))
  intro x; dsimp only; conv_rhs => rw [←rangeGet (l x) df]
  simp only [List.flatMap_map]

end Words

namespace Words

open Table UniformTemplate Machines

variable {α : Type} {e : α → Word}
noncomputable def EdgeOK (edge : Word → ℕ → ℕ → Bool) : Prop :=
  ∀ {δ : Type} {d : δ → Word} {g : δ → Word} {u v : δ → ℕ},
    W d g → N d u → N d v → B d (fun x => edge (g x) (u x) (v x))
theorem wDig {n t : α → ℕ} (hn : N e n) (ht : N e t) (a : ℕ) :
    N e (fun x => dig (n x) (t x) a) := nMod (nDiv ht (nPow hn (a-1))) hn
theorem wSet {n t v : α → ℕ} (hn : N e n) (ht : N e t) (hv : N e v) (a : ℕ) :
    N e (fun x => setDig (n x) (t x) a (v x)) :=
  nAdd (nSub ht (nMul (wDig hn ht a) (nPow hn (a-1)))) (nMul hv (nPow hn (a-1)))
theorem wLookup {l : α → List Word} {t : α → ℕ} (hl : L e id l) (ht : N e t) (i : ℕ) :
    B e (fun x => ((l x).getD (i-1) []).getD (t x) false) :=
  bGet (lGet (v := id) hl (nK (i-1)) []) ht
theorem wExists {n : α → ℕ} {f : ℕ → α → Bool} (hn : N e n)
    (hf : B (extended e) (fun y => f y.1 y.2)) :
    B e (fun x => (List.range (n x)).any (fun i => f i x)) := by
  apply wEq (bAny (bMap hn hf))
  simp [List.any_map]
theorem wForall {n : α → ℕ} {f : ℕ → α → Bool} (hn : N e n)
    (hf : B (extended e) (fun y => f y.1 y.2)) :
    B e (fun x => (List.range (n x)).all (fun i => f i x)) := by
  apply wEq (bAll (bMap hn hf))
  simp [List.all_map]
theorem wRule {g : α → Word} {n : α → ℕ} {edge : Word → ℕ → ℕ → Bool}
    {p c : α → List Word} (hg : W e g) (hn : N e n) (he : EdgeOK edge)
    (hp : L e id p) (hc : L e id c) (r : ℕ) (rl : Rule) :
    W e (fun x => tableRule (n x) r (edge (g x)) (p x) (c x) rl) := by
  have n' : N (extended e) (fun y => n y.2) := wLift hn
  have c' : L (extended e) id (fun y => c y.2) := wLift hc
  have p' : L (extended e) id (fun y => p y.2) := wLift hp
  have I : N (extended e) Prod.fst := wIndex
  cases rl with
  | E a b => exact bMap (nPow hn r) (he (wLift hg) (wDig n' I a) (wDig n' I b))
  | eq a b =>
    apply bMap (nPow hn r)
    apply wEq (nEq (wDig n' I a) (wDig n' I b))
    intro x; dsimp only; congr 1
  | lt a b => exact bMap (nPow hn r) (nLt (wDig n' I a) (wDig n' I b))
  | and i j => exact bMap (nPow hn r) (bAnd (wLookup c' I i) (wLookup c' I j))
  | or i j => exact bMap (nPow hn r) (bOr (wLookup c' I i) (wLookup c' I j))
  | not i => exact bMap (nPow hn r) (bNot (wLookup c' I i))
  | prev i => exact bMap (nPow hn r) (wLookup p' I i)
  | ex a i =>
    apply bMap (nPow hn r)
    apply wExists (f := fun v y => ((c y.2).getD (i-1) []).getD (setDig (n y.2) y.1 a v) false) n'
    exact wLookup (l := fun y : ℕ × (ℕ × α) => c y.2.2) (wLift c') (wSet (n := fun y : ℕ × (ℕ × α) => n y.2.2) (t := fun y => y.2.1) (wLift n') (wLift I) wIndex a) i

theorem wFold {g : α → Word} {n : α → ℕ} {edge : Word → ℕ → ℕ → Bool}
    {p : α → List Word} (hg : W e g) (hn : N e n) (he : EdgeOK edge)
    (hp : L e id p) (r : ℕ) (rs : List Rule) {c : α → List Word} (hc : L e id c) :
    L e id (fun x => rs.foldl (fun s rl => s ++ [tableRule (n x) r (edge (g x)) (p x) s rl]) (c x)) := by
  induction rs generalizing c with
  | nil => exact hc
  | cons rl rs ih =>
    apply ih
    exact lApp hc (lCons (v := id) (wRule hg hn he hp hc r rl) (wK []))
theorem wRead {s : α → Word} (hs : W e s) (k : ℕ) : L e id (fun x => readRows k (s x)) := by
  induction k generalizing α with
  | zero => exact wK []
  | succ k ih => exact lCons (v := id) (wFst hs) (ih (wSnd hs))
theorem encRows (l : List Word) : encList id l = writeRows l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [encCons,ih]; rfl
theorem realize {f : Word → Word} (h : W id f) : WordTime f := by
  obtain ⟨g,hg,he⟩ := h
  exact cptE hg he

theorem wPack {n : Word → ℕ} {g : α → Word} {o : α → List Word}
    (hn : N e (fun x => n (g x))) (hg : W e g) (ho : L e id o) (r : ℕ) (rs : List Rule) :
    W e (fun x => packed n r rs (g x) (o x)) := by
  have hw : W e (fun x => writeRows (o x)) := wEq ho (fun _ => encRows _)
  have hh : L (extended e) id (fun y => o y.2) := wLift ho
  have hb := wForall (e := e) (n := fun x => n (g x)^r)
    (f := fun t s => ((o s).getD (rs.length-1) []).getD t false)
    (nPow hn r) (wLookup hh (wIndex (e := e)) rs.length)
  exact wApp hb (wPair hg hw)

theorem genericRound {n : Word → ℕ} {edge : Word → ℕ → ℕ → Bool} (hn : N id n)
    (he : EdgeOK edge) (r : ℕ) (rs : List Rule) : WordTime (oneStep n edge r rs) := by
  let g (s : Word) := (unpair s.tail).1
  let p (s : Word) := readRows rs.length (unpair s.tail).2
  let out (s : Word) := tableRound (n (g s)) r (edge (g s)) rs (p s)
  have hg : W id g := wFst (wTail wId)
  have hp : L id id p := wRead (s := fun s : Word => (unpair s.tail).2) (wSnd (wTail wId)) rs.length
  have hN : N id (fun s => n (g s)) := wSub (e := id) (a := g) (f := fun x => un (n x)) hn hg
  have ho : L id id out := wFold (g := g) (n := fun s => n (g s)) (edge := edge) (p := p) hg hN he hp r rs (c := fun _ => []) (wK [])
  have hpacked := wPack (n := n) (g := g) (o := out) hN hg ho r rs
  have hlen : N (id : Word → Word) List.length := wLen (f := id) wId
  have hcut := wTake hlen hpacked
  exact realize (wEq hcut (fun _ => rfl))

end Words

namespace Words

open Table Cook Micro Search

variable {α β : Type} {e : α → Word}
noncomputable def litBits (l : Literal) := pairB l.1.bits [l.2]
noncomputable abbrev V (e : α → Word) (f : α → ℕ) := W e (fun x => (f x).bits)
noncomputable abbrev Cl (e : α → Word) := L e litBits
noncomputable abbrev Cnf (e : α → Word) := L e (encList litBits)

theorem vLit {v : α → ℕ} {p : α → Bool} (hv : V e v) (hp : B e p) :
    W e (fun x => litBits (v x,p x)) := wPair hv hp
theorem litV {l : α → Literal} (hl : W e (fun x => litBits (l x))) :
    V e (fun x => (l x).1) := wEq (wFst hl) (fun _ => congrArg Prod.fst (unpairB_pairB _ _))
theorem litB {l : α → Literal} (hl : W e (fun x => litBits (l x))) :
    B e (fun x => (l x).2) := wEq (wSnd hl) (fun _ => congrArg Prod.snd (unpairB_pairB _ _))
theorem bits_pow_mul (a m : ℕ) (hm : m ≠ 0) :
    (2 ^ a * m).bits = List.replicate a false ++ m.bits := by
  induction a with
  | zero => simp
  | succ a ih =>
    have e : 2 ^ (a + 1) * m = 2 * (2 ^ a * m) := by rw [pow_succ',Nat.mul_assoc]
    rw [e, Nat.bit0_bits _ (Nat.mul_ne_zero (pow_ne_zero _ two_ne_zero) hm), ih]
    rfl

theorem bits_uvar (l : List ℕ) :
    (uvar l).bits = l.flatMap fun a => List.replicate a false ++ [true] := by
  induction l with
  | nil => simp [uvar]
  | cons a r ih =>
    simp only [uvar]
    rw [bits_pow_mul _ _ (by omega), Nat.bit1_bits, ih]
    simp

theorem vCons {a : α → ℕ} {l : α → List ℕ} (ha : N e a)
    (hl : V e (fun x => uvar (l x))) : V e (fun x => uvar (a x :: l x)) := by
  apply wEq (wApp (wRepeat ha false) (wApp (wK [true]) hl))
  intro x; dsimp only; simp [bits_uvar]
theorem varC_vP {t q : α → ℕ} (ht : N e t) (hq : N e q) :
    V e (fun x => vP (t x) (q x)) :=
  vCons (nK 0) (vCons hq (vCons ht (l := fun _ => []) (wK [])))
theorem varC_vQ {t q : α → ℕ} (ht : N e t) (hq : N e q) :
    V e (fun x => vQ (t x) (q x)) :=
  vCons (nK 1) (vCons hq (vCons ht (l := fun _ => []) (wK [])))
theorem varC_vC {t k j a : α → ℕ} (ht : N e t) (hk : N e k) (hj : N e j) (ha : N e a) :
    V e (fun x => vC (t x) (k x) (j x) (a x)) :=
  vCons (nK 2) (vCons hk (vCons ha (vCons hj (vCons ht (l := fun _ => []) (wK [])))))
theorem clC_imp_nil {v : α → ℕ} (h : V e v) : Cl e (fun x => imp [] (v x)) :=
  lCons (vLit h (bK true)) (wK [])
theorem clC_imp_cons {a v : α → ℕ} {p : α → List ℕ} (ha : V e a)
    (hp : Cl e (fun x => imp (p x) (v x))) : Cl e (fun x => imp (a x :: p x) (v x)) :=
  lCons (vLit ha (bK false)) hp
theorem cnfC_cons {c : α → Clause} {f : α → CNF} (hc : Cl e c) (hf : Cnf e f) :
    Cnf e (fun x => c x :: f x) := lCons hc hf
theorem cnfC_nil : Cnf e (fun _ => []) := wK []
theorem cnfC_append {f g : α → CNF} (hf : Cnf e f) (hg : Cnf e g) :
    Cnf e (fun x => f x ++ g x) := lApp hf hg
theorem cnfC_flatMap_const (l : List β) {f : β → α → CNF} (h : ∀ a, Cnf e (f a)) :
    Cnf e (fun x => l.flatMap (fun a => f a x)) := by
  induction l with
  | nil => exact cnfC_nil
  | cons a l ih => exact cnfC_append (h a) ih
theorem cnfC_map_const (l : List β) {c : β → α → Clause} (h : ∀ a, Cl e (c a)) :
    Cnf e (fun x => l.map (fun a => c a x)) := by
  induction l with
  | nil => exact cnfC_nil
  | cons a l ih => exact cnfC_cons (h a) ih
theorem cnfC_flatMap_range {n : α → ℕ} (hn : N e n) {φ : ℕ → α → CNF}
    (hf : Cnf (extended e) (fun y => φ y.1 y.2)) :
    Cnf e (fun x => (List.range (n x)).flatMap (fun i => φ i x)) := lJoinRange hn hf
theorem natC_succ {n : α → ℕ} (h : N e n) : N e (fun x => n x+1) := nAdd h (nK 1)
theorem natC_pred {n : α → ℕ} (h : N e n) : N e (fun x => n x-1) := nSub h (nK 1)
theorem natC_snd {n : α → ℕ} (h : N e n) : N (extended e) (fun y => n y.2) := wLift h
theorem pcC (B q : ℕ) (i : Instr) {t : α → ℕ} (ht : N e t) :
    Cnf e (fun s => pcClauses B (t s) q i) := by
  refine cnfC_map_const (List.range B)
    (c := fun v s => imp [vP (t s) q, vQ (t s) v] (vP (t s + 1) (nextCode i v))) (fun v => ?_)
  exact clC_imp_cons (varC_vP ht (nK q)) (clC_imp_cons (varC_vQ ht (nK v))
    (clC_imp_nil (varC_vP (natC_succ ht) (nK _))))

theorem readsC (K B q v : ℕ) (o : Option ℕ) (g : ℕ → ℕ) {t : α → ℕ} (ht : N e t) :
    Cnf e (fun s => (reads K B (t s) o).map fun r =>
      imp (vP (t s) q :: vQ (t s) v :: r.1) (vQ (t s + 1) (g r.2))) := by
  have hnone : Cnf e (fun s => [imp [vP (t s) q, vQ (t s) v] (vQ (t s + 1) (g 0))]) :=
    cnfC_cons (clC_imp_cons (varC_vP ht (nK q)) (clC_imp_cons
      (varC_vQ ht (nK v)) (clC_imp_nil (varC_vQ (natC_succ ht) (nK _)))))
      cnfC_nil
  cases o with
  | none => exact hnone
  | some k =>
    by_cases hk : k < K
    · have h : Cnf e (fun s => (List.range (B + 1)).map fun x =>
          imp [vP (t s) q, vQ (t s) v, vC (t s) k 0 x] (vQ (t s + 1) (g x))) :=
        cnfC_map_const _ (fun x => clC_imp_cons (varC_vP ht (nK q)) (clC_imp_cons
          (varC_vQ ht (nK v)) (clC_imp_cons
            (varC_vC ht (nK k) (nK 0) (nK x))
            (clC_imp_nil (varC_vQ (natC_succ ht) (nK _))))))
      refine wEq h (fun s => ?_)
      dsimp only
      simp only [reads, hk, ↓reduceIte, List.map_map]
      rfl
    · refine wEq hnone (fun s => ?_)
      simp [reads, hk]

theorem stateC (K B q : ℕ) (i : Instr) {t : α → ℕ} (ht : N e t) :
    Cnf e (fun s => stateClauses K B (t s) q i) :=
  cnfC_flatMap_const (List.range B) (fun v => readsC K B q v (rdStack i) (newState i v) ht)

theorem rowC (B q k : ℕ) {t j j' : α → ℕ} (ht : N e t) (hj : N e j)
    (hj' : N e j') :
    Cnf e (fun s => (List.range (B + 1)).map fun x =>
      imp [vP (t s) q, vC (t s) k (j s) x] (vC (t s + 1) k (j' s) x)) :=
  cnfC_map_const _ (fun x => clC_imp_cons (varC_vP ht (nK q)) (clC_imp_cons
    (varC_vC ht (nK k) hj (nK x))
    (clC_imp_nil (varC_vC (natC_succ ht) (nK k) hj' (nK x)))))

theorem cellC (B q k : ℕ) (op : Op) {H t : α → ℕ} (hH : N e H) (ht : N e t) :
    Cnf e (fun s => cellClauses (H s) B (t s) q k op) := by
  cases op using Op.elimCases with
  | keep =>
    exact cnfC_flatMap_range hH
      (φ := fun j s => (List.range (B + 1)).map fun x =>
        imp [vP (t s) q, vC (t s) k j x] (vC (t s + 1) k j x))
      (rowC B q k (natC_snd ht) wIndex wIndex)
  | push tbl =>
    refine cnfC_append ?_ ?_
    · exact cnfC_map_const (List.range B)
        (c := fun v s => imp [vP (t s) q, vQ (t s) v] (vC (t s + 1) k 0 (tbl.getD v 0 + 1)))
        (fun v => clC_imp_cons (varC_vP ht (nK q)) (clC_imp_cons
          (varC_vQ ht (nK v)) (clC_imp_nil
            (varC_vC (natC_succ ht) (nK k) (nK 0) (nK _)))))
    · exact cnfC_flatMap_range (natC_pred hH)
        (φ := fun j s => (List.range (B + 1)).map fun x =>
          imp [vP (t s) q, vC (t s) k j x] (vC (t s + 1) k (j + 1) x))
        (rowC B q k (natC_snd ht) wIndex (natC_succ wIndex))
  | pop =>
    refine cnfC_append ?_ ?_
    · exact cnfC_flatMap_range (natC_pred hH)
        (φ := fun j s => (List.range (B + 1)).map fun x =>
          imp [vP (t s) q, vC (t s) k (j + 1) x] (vC (t s + 1) k j x))
        (rowC B q k (natC_snd ht) (natC_succ wIndex) wIndex)
    · exact cnfC_cons (clC_imp_cons (varC_vP ht (nK q)) (clC_imp_nil
        (varC_vC (natC_succ ht) (nK k) (natC_pred hH) (nK 0)))) cnfC_nil

theorem stepC (K B : ℕ) (P : List Instr) {H t : α → ℕ} (hH : N e H) (ht : N e t) :
    Cnf e (fun s => stepClauses K (H s) B P (t s)) :=
  cnfC_flatMap_const (List.range (B + 1)) (fun q =>
    cnfC_append (cnfC_append (pcC B q (instrAt P q) ht) (stateC K B q (instrAt P q) ht))
      (cnfC_flatMap_const (List.range K)
        (fun k => cellC B q k (stackOp (instrAt P q) k) hH ht)))

end Words

namespace Words

open Table Cook Micro Search

variable {α : Type} {e : α → Word}

theorem cmRange {n : α → ℕ} {c : ℕ → α → Clause} (hn : N e n)
    (hc : Cl (extended e) (fun y => c y.1 y.2)) :
    Cnf e (fun x => (List.range (n x)).map (fun i => c i x)) := lRange hn hc

theorem initC (c : Code) {zs : α → List ℕ} {m H : α → ℕ}
    (hz : L e un zs) (hm : N e m) (hH : N e H) :
    Cnf e (fun x => initClauses c (zs x) (m x) (H x)) := by
  unfold initClauses
  apply cnfC_append
  · apply cnfC_append (wK _)
    apply cnfC_flatMap_const
    intro k
    by_cases hk : k = c.kin
    · simp only [hk,↓reduceIte]; exact cnfC_nil
    · simp only [hk,↓reduceIte]
      exact cmRange (c := fun j _ => imp [] (vC 0 k j 0)) hH
        (clC_imp_nil (varC_vC (nK 0) (nK k) wIndex (nK 0)))
  · by_cases hk : c.kin < c.nstk
    · simp only [hk,↓reduceIte]
      have hlen := lLen hz
      have hZ : L (extended e) un (fun y => zs y.2) := wLift hz
      have hlen' := natC_snd hlen
      apply cnfC_append
      · apply cnfC_append
        · apply cnfC_append
          · apply cmRange (c := fun j x => imp [] (vC 0 c.kin j ((zs x).getD j 0 + 1))) hlen
            exact clC_imp_nil (varC_vC (nK 0) (nK _) wIndex (natC_succ (lGet hZ wIndex 0)))
          · apply cmRange (c := fun j x => [(vC 0 c.kin ((zs x).length+j) 0,true),
                (vC 0 c.kin ((zs x).length+j) 3,true),(vC 0 c.kin ((zs x).length+j) 4,true)]) hm
            have h (v : ℕ) := vLit (varC_vC (nK 0) (nK c.kin) (nAdd hlen' wIndex) (nK v)) (bK true)
            exact lCons (h 0) (lCons (h 3) (lCons (h 4) (wK [])))
        · apply cmRange (c := fun j x => imp [vC 0 c.kin ((zs x).length+j) 0]
              (vC 0 c.kin ((zs x).length+(j+1)) 0)) (natC_pred hm)
          exact clC_imp_cons (varC_vC (nK 0) (nK _) (nAdd hlen' wIndex) (nK 0))
            (clC_imp_nil (varC_vC (nK 0) (nK _) (nAdd hlen' (natC_succ wIndex)) (nK 0)))
      · apply cmRange (c := fun j x => imp [] (vC 0 c.kin ((zs x).length+m x+j) 0)) hH
        exact clC_imp_nil (varC_vC (nK 0) (nK _) (nAdd (nAdd hlen' (natC_snd hm)) wIndex) (nK 0))
    · simp only [hk,↓reduceIte]; exact cnfC_nil

theorem finalC (c : Code) (b : ℕ) {t : α → ℕ} (ht : N e t) :
    Cnf e (fun x => finalClauses c b (t x)) := by
  unfold finalClauses
  apply cnfC_append
  · exact cnfC_map_const _ (fun p => lCons (vLit (varC_vP ht (nK (p+1))) (bK false)) (wK []))
  · by_cases hk : c.kout < c.nstk
    · simp only [hk,↓reduceIte]
      have h (j v : ℕ) : Cl e (fun x => [(vC (t x) c.kout j v,false)]) := lCons (vLit (varC_vC ht (nK c.kout) (nK j) (nK v)) (bK false)) (wK [])
      apply cnfC_append
      · apply cnfC_append (cnfC_cons (h 0 0) cnfC_nil)
        apply cnfC_flatMap_const
        intro i
        by_cases hi : i = 1
        · simp only [hi,↓reduceIte]; exact cnfC_nil
        · simp only [hi,↓reduceIte]; exact cnfC_cons (h 0 (i+1)) cnfC_nil
      · exact cnfC_map_const _ (fun i => h 1 (i+1))
    · simp only [hk,↓reduceIte]; exact wK _

theorem zsTime : L (id : Word → Word) un (fun x => x.map (fun b => cond b 1 0)) := by
  have hget : B (extended (id : Word → Word)) (fun y => y.2.getD y.1 false) :=
    bGet (f := Prod.snd) (wLift wId) wIndex
  have hb : N (extended (id : Word → Word)) (fun y => cond (y.2.getD y.1 false) 1 0) := by
    apply wEq (wIf hget (nK 1) (nK 0))
    intro y; dsimp only; cases y.2.getD y.1 false <;> rfl
  apply wEq (lRange (v := un) (f := fun i (s : Word) => cond (s.getD i false) 1 0)
    (wLen (e := (id : Word → Word)) (f := id) wId) hb)
  intro x; dsimp only; conv_rhs => rw [←rangeGet x false]
  simp only [List.map_map,Function.comp_def,id_eq]

theorem formulaTime (c : Code) (p q : Polynomial ℕ) :
    Cnf (id : Word → Word) (formula c p q) := by
  let z (x : Word) := x.map (fun b => cond b 1 0)
  have hz : L (id : Word → Word) un z := zsTime
  have hp : N (id : Word → Word) (fun x => p.eval x.length) :=
    ⟨_,polynomialTime p,fun _ => rfl⟩
  have hq : N (id : Word → Word) (fun x => q.eval x.length) :=
    ⟨_,polynomialTime q,fun _ => rfl⟩
  have hh := nAdd (nAdd (nAdd (lLen hz) hp) hq) (nK 2)
  exact cnfC_append (cnfC_append (initC c hz hp hh)
    (cnfC_flatMap_range (φ := fun t x => stepClauses c.nstk
      (cellsOf (z x).length (p.eval x.length) (q.eval x.length)) (bound c) c.prog t) hq
      (stepC c.nstk (bound c) c.prog (natC_snd hh) wIndex))) (finalC c (bound c) hq)

end Words

namespace Words

open Table Cook Micro Search ClauseGrid

variable {α β : Type} {e : α → Word}

theorem lTake {v : β → Word} {l : α → List β} {i : α → ℕ}
    (hl : L e v l) (hi : N e i) (df : β) : L e v (fun x => (l x).take (i x)) := by
  have h := lRange (f := fun j x => (l x).getD j df) (nMin hi (lLen hl))
    (lGet (v := v) (l := fun y : ℕ × α => l y.2) (wLift hl) wIndex df)
  apply wEq h
  intro x; dsimp only; apply congrArg (encList v)
  apply List.ext_getElem <;> simp_all
theorem lFlatten {v : β → Word} {f : α → List (List β)} (hf : L e (encList v) f) :
    L e v (fun x => (f x).flatten) := by
  have h := lFlat (v := encList v) (z := v) (f := fun _ l => l) hf [] (fun _ h => h)
  apply wEq h; simp
theorem nItems {f : α → CNF} (hf : Cnf e f) : N e (fun x => items (f x)) :=
  nAdd (lLen (lFlatten hf)) (lLen hf)

theorem xBits {v : α → ℕ} (hv : V e v) : V e (fun x => Split.X (v x)) := by
  apply wEq (wApp (wK [true]) hv)
  intro x; dsimp only [Split.X]; rw [Nat.bit1_bits]; rfl
theorem yBits {n : α → ℕ} (hn : N e n) : V e (fun x => Split.Y (n x)) := by
  apply wEq (wApp (wRepeat (natC_succ hn) false) (wK [true]))
  intro x; dsimp only [Split.Y]
  simpa only [Nat.mul_one,show Nat.bits 1 = [true] by decide] using (bits_pow_mul (n x+1) 1 (by decide)).symm

noncomputable def linkClause (m : ℕ) (l : Literal) : Clause :=
  [(Split.Y m,false),(Split.X l.1,l.2),(Split.Y (m+1),true)]
theorem linkTime {m : α → ℕ} {l : α → Literal} (hm : N e m) (hl : W e (fun x => litBits (l x))) :
    Cl e (fun x => linkClause (m x) (l x)) :=
  lCons (vLit (yBits hm) (bK false))
    (lCons (vLit (xBits (litV hl)) (litB hl)) (lCons (vLit (yBits (natC_succ hm)) (bK true)) (wK [])))
theorem chainList (c : Clause) (m : ℕ) : Split.chain m c =
    (List.range c.length).map (fun i => linkClause (m+i) (c.getD i (0,false))) ++
      [[(Split.Y (m+c.length),false)],[(Split.Y (m+c.length+1),true)]] := by
  induction c generalizing m with
  | nil => simp [Split.chain]
  | cons a l ih =>
    rw [Split.chain,ih,List.length_cons,List.range_succ_eq_map]
    simp [List.map_map,Function.comp_def,linkClause,Nat.add_assoc,Nat.add_comm 1]
theorem chainTime {c : α → Clause} {m : α → ℕ} (hc : Cl e c) (hm : N e m) :
    Cnf e (fun x => Split.chain (m x) (c x)) := by
  have hl := lLen hc
  have h1 := cmRange (c := fun i x => linkClause (m x+i) ((c x).getD i (0,false))) hl
    (linkTime (nAdd (natC_snd hm) wIndex)
      (lGet (v := litBits) (l := fun y : ℕ × α => c y.2) (wLift hc) wIndex (0,false)))
  have h2 := nAdd hm hl
  have nilCl : Cl e (fun _ => []) := wK []
  apply wEq (cnfC_append h1 (cnfC_cons
    (lCons (vLit (yBits h2) (bK false)) nilCl)
    (cnfC_cons (lCons (vLit (yBits (natC_succ h2)) (bK true)) nilCl) cnfC_nil)))
  intro x; dsimp only; rw [chainList]

theorem fromList (f : CNF) (m : ℕ) : Split.splitFrom m f =
    (List.range f.length).flatMap (fun i => Split.chain (m+items (f.take i)) (f.getD i [])) := by
  induction f generalizing m with
  | nil => simp [Split.splitFrom]
  | cons c f ih =>
    rw [Split.splitFrom,ih,List.length_cons,List.range_succ_eq_map]
    simp [List.flatMap_map,items,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem splitTime {f : α → CNF} (hf : Cnf e f) : Cnf e (fun x => Split.split (f x)) := by
  apply cnfC_cons (wK _)
  have hf' : Cnf (extended e) (fun y => f y.2) := wLift hf
  have h := cnfC_flatMap_range (φ := fun i x => Split.chain (0+items ((f x).take i)) ((f x).getD i []))
    (lLen hf) (chainTime (lGet hf' wIndex []) (nAdd (nK 0) (nItems (lTake hf' wIndex []))))
  apply wEq h
  intro x; dsimp only; rw [fromList]

theorem layoutTime (c : Code) (p q : Polynomial ℕ) : Cnf id (layoutFormula c p q) :=
  splitTime (formulaTime c p q)

theorem nameLen {f : α → CNF} (hf : Cnf e f) : N e (fun x => (names (f x)).length) := by
  simpa only [names,List.length_map] using lLen (lFlatten hf)
theorem varsTime {f : α → CNF} (hf : Cnf e f) : N e (fun x => variableCount (f x)) :=
  nAdd (natC_succ (nameLen hf)) (lLen hf)
theorem clausesTime {f : α → CNF} (hf : Cnf e f) : N e (fun x => clauseCount (f x)) :=
  nMul (nK 2) (lLen hf)
theorem rowsTime {f : α → CNF} (hf : Cnf e f) : N e (fun x => rows (f x)) :=
  natC_succ (nMul (nK 12) (nAdd (nMul (nK 2) (varsTime hf)) (nK 3)))
theorem colsTime {f : α → CNF} (hf : Cnf e f) : N e (fun x => cols (f x)) :=
  natC_succ (nMul (nK 12) (nAdd (varsTime hf) (nMul (nK 4) (clausesTime hf))))
theorem graphTime (c : Code) (p q : Polynomial ℕ) : N id (graphSize c p q) :=
  nMul (rowsTime (layoutTime c p q)) (colsTime (layoutTime c p q))

theorem exactSize : Cook.sizeTime := by
  intro c p q
  obtain ⟨g,hg,he⟩ := graphTime c p q
  exact cptE hg he

end Words

namespace Words

open Table Cook Micro Search ClauseGrid

variable {α : Type} {e : α → Word}

theorem bSame {a b : α → Bool} (ha : B e a) (hb : B e b) : Test e (fun x => a x = b x) := by
  apply wEq (wIf ha hb (bNot hb))
  intro x; dsimp only; by_cases h : a x = true <;> by_cases k : b x = true <;> simp_all
theorem wSame {a b : α → Word} (ha : W e a) (hb : W e b) : Test e (fun x => a x = b x) := by
  have he := wForall (n := fun x => (a x).length)
    (f := fun i x => decide ((a x).getD i false = (b x).getD i false)) (wLen ha)
    (bSame (bGet (f := fun y => a y.2) (wLift ha) wIndex)
      (bGet (f := fun y => b y.2) (wLift hb) wIndex))
  apply wEq (bAnd (nEq (wLen ha) (wLen hb)) he)
  intro x; dsimp only; congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range]
  constructor
  · rintro ⟨h,hh⟩
    apply List.ext_getElem h
    intro i hi hj
    simpa only [List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hj] using hh i hi
  · intro h; simp [h]
theorem sameVar {a b : α → ℕ} (ha : V e a) (hb : V e b) : Test e (fun x => a x = b x) := by
  have inj : Function.Injective Nat.bits := by
    intro n m h; apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_eq_inth,Nat.testBit_eq_inth,h]
  apply wEq (wSame ha hb)
  simp [inj.eq_iff]
theorem idxCount (l : List ℕ) (a : ℕ) :
    ((l.map (fun i => !decide (i = a))).takeWhile id).length = l.idxOf a := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    by_cases h : i = a
    · simp [h]
    · simp [h,List.idxOf_cons_ne l h,ih]
theorem indexTime {l : α → List ℕ} {a : α → ℕ} (hl : L e Nat.bits l) (ha : V e a) :
    N e (fun x => (l x).idxOf (a x)) := by
  have hmap := bMap (n := fun x => (l x).length)
    (f := fun i x => !decide ((l x).getD i 0 = a x)) (lLen hl)
    (bNot (sameVar (lGet (v := Nat.bits) (l := fun y : ℕ × α => l y.2) (wLift hl) wIndex 0) (wLift ha)))
  apply wEq (wLen (wOne hmap cpt_hd))
  intro x; dsimp only [hd]; rw [←idxCount]
  congr 3
  conv_rhs => rw [←rangeGet (l x) 0]
  simp only [List.map_map,Function.comp_def]
theorem namesTime {f : α → CNF} (hf : Cnf e f) : L e Nat.bits (fun x => names (f x)) :=
  lMap (v := litBits) (f := fun _ l => l.1) (lFlatten hf) (0,false) (fun _ h => litV h)

noncomputable def posBits (a : ℕ × Bool) := pairB (un a.1) [a.2]
noncomputable abbrev Pos (e : α → Word) (f : α → ℕ × Bool) := W e (fun x => posBits (f x))
theorem mkPos {v : α → ℕ} {b : α → Bool} (hv : N e v) (hb : B e b) :
    Pos e (fun x => (v x,b x)) := wPair hv hb
theorem posFirst {f : α → ℕ × Bool} (hf : Pos e f) : N e (fun x => (f x).1) :=
  wEq (wFst hf) (fun _ => congrArg Prod.fst (unpairB_pairB _ _))
theorem posSecond {f : α → ℕ × Bool} (hf : Pos e f) : B e (fun x => (f x).2) :=
  wEq (wSnd hf) (fun _ => congrArg Prod.snd (unpairB_pairB _ _))
theorem posIf {p : α → Prop} [DecidablePred p] {a b : α → ℕ × Bool}
    (hp : Test e p) (ha : Pos e a) (hb : Pos e b) :
    Pos e (fun x => if p x then a x else b x) := by
  apply wEq (propIf hp ha hb)
  intro x; by_cases h : p x <;> simp [h]
theorem literalTime {f : α → CNF} {q k : α → ℕ} (hf : Cnf e f) (hq : N e q) (hk : N e k) :
    Pos e (fun x => literalSlot (f x) (q x) (k x)) := by
  let c (x : α) := clauseAt (f x) (q x)
  let l (x : α) := (c x).getD (k x) (0,false)
  have hc : Cl e c := lGet hf hq []
  have hl : W e (fun x => litBits (l x)) := lGet hc hk (0,false)
  have hpos := mkPos (natC_succ (indexTime (namesTime hf) (litV hl))) (bNot (litB hl))
  apply wEq (posIf (nLt hk (lLen hc)) hpos (mkPos (nK 0) (bK false)))
  intro x
  dsimp only [literalSlot,l]
  change posBits (if k x < (c x).length then _ else _) =
    posBits (match (c x)[k x]? with | none => _ | some (v,b) => ((names (f x)).idxOf v+1,!b))
  by_cases ht : k x < (c x).length
  · simp only [ht,↓reduceIte,List.getElem?_eq_getElem ht,List.getD_eq_getElem _ _ ht]
  · simp only [ht,↓reduceIte,List.getElem?_eq_none (Nat.le_of_not_gt ht)]
theorem slotTime {f : α → CNF} {q k : α → ℕ} (hf : Cnf e f) (hq : N e q) (hk : N e k) :
    Pos e (fun x => slot (f x) (q x) (k x)) := by
  have hc := nDiv hq (nK 2)
  have hh := nAdd (natC_succ (nameLen hf)) hc
  exact posIf (nEq (nMod hq (nK 2)) (nK 0))
    (posIf (nEq hk (nK 2)) (mkPos hh (bK false)) (literalTime hf hc hk))
    (posIf (nEq hk (nK 0)) (mkPos hh (bK true))
      (posIf (nEq hk (nK 1)) (literalTime hf hc (nK 2)) (mkPos (nK 0) (bK false))))

end Words

namespace Words

open Table Cook Micro Search ClauseGrid UniformTemplate

variable {α : Type} {e : α → Word}

theorem tileTime {f : α → CNF} {a b : α → ℕ} (hf : Cnf e f) (ha : N e a) (hb : N e b) :
    N e (fun x => formulaTile (f x) (a x) (b x)) := by
  have hv := varsTime hf
  have hc := clausesTime hf
  have hab := nAdd ha hb
  have hmid := nAdd (nMul (nK 2) hv) (nK 2)
  have hlast := nEq (natC_succ hb) (nAdd hv (nMul (nK 4) hc))
  have hd := nSub hb hv
  have hq := nDiv hd (nK 4)
  have hk := nMod hd (nK 4)
  have hk0 := nEq hk (nK 0)
  have hk1 := nEq hk (nK 1)
  have hk2 := nEq hk (nK 2)
  have hk3 := nEq hk (nK 3)
  have hvar := posFirst (slotTime hf hq (nDiv hk (nK 2)))
  have hn (i : ℕ) := bTrue (posSecond (slotTime hf hq (nK i)))
  have hsum := nAdd (posFirst (slotTime hf hq (nK 2))) ha
  have hborder := nIf hlast (nK 10) (nK 1)
  exact nIf (nLt hb hv)
    (nIf (nEq ha hb) (nK 6) (nIf (nEq hab hmid) (nK 5)
      (nIf (tAnd (nLt hb ha) (nLt hab hmid)) (nK 2) hborder)))
    (nIf (nLt ha hv)
      (nIf (tOr hk1 hk3) (nIf (nEq hvar ha) (nIf hlast (nK 4) (nK 8))
        (nIf (nLt hvar ha) (nK 11) hborder)) (nK 1))
      (nIf (nEq ha hv) (nIf (tOr hk0 hk2) (nK 6)
          (nIf hk1 (nIf (hn 0) (nK 7) (nK 3)) (nIf (hn 1) (nK 3) (nK 7))))
        (nIf (nEq ha (natC_succ hv)) (nIf hk0 (nK 5)
          (nIf hk1 (nK 1) (nIf hk2 (nK 12) (nK 10))))
          (nIf (nEq ha (nAdd hv (nK 2))) (nIf hk1 (nK 6)
            (nIf hk2 (nIf (hn 2) (nK 7) (nK 3)) (nK 0)))
            (nIf hk1 (nIf (nEq hsum hmid) (nK 9)
              (nIf (nLt hsum hmid) (nK 11) (nK 1))) hborder)))))

theorem finiteSelect {i : α → ℕ} (hi : N e i) (k : ℕ) (f : ℕ → α → ℕ)
    (hf : ∀ j, N e (f j)) :
    N e (fun x => if i x < k then f (i x) x else 0) := by
  induction k with
  | zero => simpa only [Nat.not_lt_zero,↓reduceIte] using (nK (e := e) 0)
  | succ k ih =>
    apply wEq (nIf (nEq hi (nK k)) (hf k) ih)
    intro x; dsimp only
    by_cases h : i x = k
    · simp [h]
    · have hh : i x < k+1 ↔ i x < k := by omega
      simp [h,hh]
theorem selectBound {i : α → ℕ} (hi : N e i) {k : ℕ} (hb : ∀ x, i x < k)
    (f : ℕ → α → ℕ) (hf : ∀ j, N e (f j)) : N e (fun x => f (i x) x) :=
  wEq (finiteSelect hi k f hf) (fun x => by simp [hb x])
theorem diagTime {f : α → CNF} {i j : α → ℕ} (hf : Cnf e f) (hi : N e i) (hj : N e j) :
    N e (fun x => (diagonal (f x) (i x) (j x)).val) := by
  have ht := tileTime hf (nDiv hi (nK 12)) (nDiv hj (nK 12))
  have boundT (x : α) : formulaTile (f x) (i x / 12) (j x / 12) < 13 := by
    unfold formulaTile tile; split_ifs <;> decide
  exact selectBound ht boundT (fun t x => pattern t (i x % 12) (j x % 12))
    (fun t => selectBound (nMod hi (nK 12)) (fun x => Nat.mod_lt (i x) (by decide : 0 < 12))
      (fun a x => pattern t a (j x % 12))
      (fun a => selectBound (nMod hj (nK 12)) (fun x => Nat.mod_lt (j x) (by decide : 0 < 12))
        (fun b _ => pattern t a b) (fun b => nK (pattern t a b))))

theorem localGrid {f : α → CNF} {u v : α → ℕ} (hf : Cnf e f) (hu : N e u) (hv : N e v) :
    B e (fun x => gridEdge (cols (f x)) (diagonal (f x)) (u x) (v x)) := by
  have hc := colsTime hf
  have hi := nDiv hu hc
  have hj := nMod hu hc
  have hright := nLt (natC_succ hj) hc
  have hdown := nAdd hu hc
  have h1 := nEq (diagTime hf hi hj) (nK 1)
  have h2 := nEq (diagTime hf hi (natC_pred hj)) (nK 2)
  have h := tOr (tAnd (nEq hv (natC_succ hu)) hright)
    (tOr (nEq hv hdown) (tOr (tAnd (nEq hv (natC_succ hdown)) (tAnd hright h1))
      (tAnd (nEq (natC_succ hv) hdown) (tAnd (nLe (nK 1) hj) h2))))
  apply wEq h
  intro x
  dsimp only [gridEdge]
  rfl

theorem edgeTime (c : Code) (p q : Polynomial ℕ) : EdgeOK (edgeAt c p q) := by
  intro δ d g u v hg hu hv
  have hf : Cnf d (fun x => layoutFormula c p q (g x)) :=
    wSub (a := g) (e := id) (layoutTime c p q) hg
  have he := localGrid hf (nMin hu hv) (nMax hu hv)
  apply wEq (bAnd he (bNot (nEq hu hv)))
  intro x; dsimp only [edgeAt]
  by_cases h : u x = v x <;> simp [h]

theorem exactRound : Cook.roundTime := by
  intro c p q r rs _
  exact genericRound (graphTime c p q) (edgeTime c p q) r rs

end Words

end PEqualNP.Outside.L_lib_25639

theorem PEqualNP.Outside.L_lib_25639 : (∃ (r : ℕ) (rules : List PEqualNP.UniformTemplate.Rule),
  PEqualNP.UniformTemplate.WellFormed r true rules = true ∧
  ∀ (R C : ℕ) (d : ℕ → ℕ → Fin 3) (m : ℕ), 1 ≤ R → 1 ≤ C →
    (∀ u v : ℕ, u < v → v < R * C →
      (PEqualNP.UniformTemplate.adj m u v = true ↔
        ((v = u + 1 ∧ u % C + 1 < C) ∨
         v = u + C ∨
         (v = u + C + 1 ∧ u % C + 1 < C ∧ d (u / C) (u % C) = 1) ∨
         (v + 1 = u + C ∧ 1 ≤ u % C ∧ d (u / C) (u % C - 1) = 2)))) →
    PEqualNP.UniformTemplate.answer (R * C) r m rules = PEqualNP.UniformTemplate.threeCol (R * C) m) →
PEqualNP.Library.P = PEqualNP.Library.NP := by
  exact PEqualNP.Outside.L_lib_25639.Cook.of_size_and_round PEqualNP.Outside.L_lib_25639.Words.exactSize
    PEqualNP.Outside.L_lib_25639.Words.exactRound
