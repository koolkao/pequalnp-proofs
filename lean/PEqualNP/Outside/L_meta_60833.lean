import PEqualNP.Defs
import PEqualNP.Library.LRAT.Checker
import PEqualNP.Library.LRAT.Promise
import PEqualNP.Library.LRAT.PromiseN

namespace PEqualNP.Outside.L_meta_60833
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0xffffffffffffffff) 64) 0xffffffffffffffff
def bigNat_1 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1) 64) 0x0) 64) 0x0
def bigNat_2 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1084421004102040) 64) 0x10057) 64) 0x3f) 64) 0xffffff00000003ff
def bigNat_3 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x2108842000000000) 64) 0x1040810000025c80) 64) 0xfffffffc0) 64) 0xffc00
def bigNat_4 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xce7000033861c38c) 64) 0xe1870e101ff42108) 64) 0x3fff000000000) 64) 0x3ff00000
def bigNat_5 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x339ccc38e1c33) 64) 0xe3870efe0088220) 64) 0xfffc000000000000) 64) 0xffc0000000
def bigNat_6 : Nat := Nat.lor (Nat.shiftLeft (0x7c01f000001fc0) 64) 0x7f01c0700401
def bigNat_7 : Nat := Nat.lor (Nat.shiftLeft (0xf803e00000fe000) 64) 0x3f800e03800802
def bigNat_8 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x210000108004084) 64) 0x2001021004902008) 64) 0xf000000003f00000) 64) 0xfc000f00000300c
def bigNat_9 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x84400820410) 64) 0x208102260008020) 64) 0x3c000fc000003) 64) 0xf00000003c00c030
def bigNat_10 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x54a552905534a969) 64) 0x44922444892d0057) 64) 0xf00000000) 64) 0xf0000
def bigNat_11 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xa94aa52aa2491202) 64) 0x9964c98912425f80) 64) 0x3c) 64) 0x3c0
def bigNat_12 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1084421004102040) 64) 0x10057) 64) 0x7c01f000001fff) 64) 0xffffff01c07007ff
def bigNat_13 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1084421004102040) 64) 0x10057) 64) 0xf803e00000fe03f) 64) 0xffffff0e03800bff
def bigNat_14 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x54a552905534a969) 64) 0x44922444892d0057) 64) 0xf0000003f) 64) 0xffffff00000f03ff
def bigNat_15 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x2108842000000000) 64) 0x1040810000025c80) 64) 0x7c01ffffffffc0) 64) 0x7f01c07ffc01
def bigNat_16 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x2108842000000000) 64) 0x1040810000025c80) 64) 0xf803e0fffffffc0) 64) 0x3f800e038ffc02
def bigNat_17 : Nat := Nat.lor (Nat.shiftLeft (0xf00000000) 64) 0xf0000
def bigNat_18 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xa94aa52aa2491202) 64) 0x9964c98912425f80) 64) 0xffffffffc) 64) 0xfffc0
def bigNat_19 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xce7000033861c38c) 64) 0xe1870e101ff42108) 64) 0xf003fff003f00000) 64) 0xfc000f03ff0300c
def bigNat_20 : Nat := Nat.lor (Nat.shiftLeft (0x3c00000000000) 64) 0x3c000000
def bigNat_21 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xdef552937d75ebed) 64) 0xe5972e549ffd215f) 64) 0x3ffff00000000) 64) 0x3fff0000
def bigNat_22 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xef7aa52bba69d38e) 64) 0xf9e7cf991ff67f88) 64) 0x3fff00000003c) 64) 0x3ff003c0
def bigNat_23 : Nat := Nat.lor (Nat.shiftLeft (0xf000000000000000) 64) 0xf000000000
def bigNat_24 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x339ccc38e1c33) 64) 0xe3870efe0088220) 64) 0xffffc000fc000003) 64) 0xf00000fffc00c030
def bigNat_25 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x54a77bdcd7bebd7b) 64) 0x4eba74efe92d8277) 64) 0xfffc000f00000000) 64) 0xffc00f0000
def bigNat_26 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xa94bbdeee3cf1e33) 64) 0x9f7cf9eff24adfa0) 64) 0xfffc00000000003c) 64) 0xffc00003c0
def bigNat_27 : Nat := Nat.lor (Nat.shiftLeft (0xffc3ff0000fffc0) 64) 0x3fff0fc3f00c03
def bigNat_28 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x210000108004084) 64) 0x2001021004902008) 64) 0xf07c01f003f01fc0) 64) 0xfc07ff1c070340d
def bigNat_29 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x84400820410) 64) 0x208102260008020) 64) 0x7fc1f0fc001fc3) 64) 0xf0007f01fc70c431
def bigNat_30 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x54a552905534a969) 64) 0x44922444892d0057) 64) 0x7c01ff00001fc0) 64) 0x7f01c07f0401
def bigNat_31 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xa94aa52aa2491202) 64) 0x9964c98912425f80) 64) 0x7c01f000001ffc) 64) 0x7f01c07007c1
def bigNat_32 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x210000108004084) 64) 0x2001021004902008) 64) 0xff803e0003ffe000) 64) 0xfff80fe0380380e
def bigNat_33 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x84400820410) 64) 0x208102260008020) 64) 0xf83fe00fc0fe003) 64) 0xf03f800e3f80c832
def bigNat_34 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x54a552905534a969) 64) 0x44922444892d0057) 64) 0xf803e0f000fe000) 64) 0x3f800e038f0802
def bigNat_35 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xa94aa52aa2491202) 64) 0x9964c98912425f80) 64) 0xf803e00000fe03c) 64) 0x3f800e03800bc2

-- Adapted from the merged L_meta_10123 and L_meta_9181 of this repository (Apache-2.0) with the data of this graph.
-- The live-set notions (section Live) are those of the merged L_meta_9181 (which follows
-- L-meta-1449), Apache-2.0. The rest is new: AND and OR only, on the cells of a bipartite graph.

section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

def live (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

theorem compress {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero =>
    exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

theorem live_separates {ops : α → α → Finset α} {goal : α} (D : α → Prop)
    (hd : D goal) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live ops goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem first_live {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal (k + 1) s) :
    s = {goal} ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩
      · exact .inl done
      · exact .inr ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩
    · exact .inr step

end Live


-- AND and OR only. A word holds a wire's values on 128 pairs (a true cell, a false cell): bit i the
-- true cell of pair i, bit 128 + i its false cell. The target is 1 on every true cell and 0 on
-- every false cell.
abbrev W := BitVec 256
def ops (x y : W) : List W := [x &&& y, x ||| y]
-- the pairs a word has in the right order: 1 on the true cell, 0 on the false cell
def sep (x : W) : BitVec 128 := x.setWidth 128 &&& ~~~((x >>> 128).setWidth 128)
def cuts (ws : List W) : BitVec 128 := ws.foldr (fun w v => sep w ||| v) 0
def target : W := (0 : BitVec 128) ++ (-1 : BitVec 128)

abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

def differs (i : Fin 128) (w : W) : Prop :=
  w.getLsbD i.val = true ∧ w.getLsbD (128 + i.val) = false

theorem ops_differs (i : Fin 128) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  unfold differs at hd ⊢
  rcases hz with rfl | rfl
  · simp only [BitVec.getLsbD_and, Bool.and_eq_true, Bool.and_eq_false_iff] at hd
    obtain ⟨⟨ha, hb⟩, hf⟩ := hd
    rcases hf with hf | hf
    · exact .inl ⟨ha, hf⟩
    · exact .inr ⟨hb, hf⟩
  · simp only [BitVec.getLsbD_or, Bool.or_eq_true, Bool.or_eq_false_iff] at hd
    obtain ⟨ht, hfa, hfb⟩ := hd
    rcases ht with ht | ht
    · exact .inl ⟨ht, hfa⟩
    · exact .inr ⟨ht, hfb⟩

theorem sep_spec (a : W) (i : Fin 128) : (sep a).getLsbD i.val = true ↔ differs i a := by
  have hi : i.val < 128 := i.isLt
  simp [sep, differs, hi, Nat.add_comm]

theorem cuts_spec (ws : List W) (i : Fin 128) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih, sep_spec]
    simp

theorem cuts_full {g : W} (hg : g = target) {k : ℕ} {ws : List W}
    (h : live basicOps g k ws.toFinset) : cuts ws = -1 := by
  have hd : ∀ i, differs i g := by subst hg; unfold differs; decide +kernel
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (hd ⟨j,hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 128)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  rw [BitVec.and_comm a b, BitVec.or_comm a b]

def keepChoices (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {ws r : List W} {a b : W} {needed : Finset W}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v
    simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

theorem singleton_list {goal : W} {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc


-- The search, written for the checker's evaluator: words are plain
-- numbers, every loop is a recursor, and each state is rebuilt from closed numerals before the
-- search below it is asked for, so a state met twice is answered from the evaluator's own table.
noncomputable section Fast

def M60 : ℕ := bigNat_0
def P60 : ℕ := bigNat_1

def nsep (x : ℕ) : ℕ :=
  Nat.land (Nat.mod x P60) (Nat.sub M60 (Nat.mod (Nat.shiftRight x 128) P60))

def ncuts (ws : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (nsep w) ih) ws

def len (ws : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws

def nisGoal (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun w t _ => List.rec (motive := fun _ => Bool)
      (Nat.beq w M60) (fun _ _ _ => false) t) ws

-- force a word: the continuation receives a closed numeral
def frc (w : ℕ) (k : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (k Nat.zero) (fun m _ => k (Nat.succ m)) w

-- reverse `xs` onto `acc`, then continue
def revK (xs : List ℕ) (acc : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => List ℕ → Bool) (fun acc => k acc) (fun x _ ih acc => ih (x :: acc))
    xs acc

-- insert into an ascending list, then continue
def insK (w : ℕ) (l : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun k => k [w])
    (fun x xs ih k => Bool.rec (ih (fun l2 => k (x :: l2))) (k (w :: x :: xs)) (Nat.ble w x)) l k

def call (next : List ℕ → Bool) (c : List ℕ) : Bool := Bool.rec false true (next c)

def orB (x y : Bool) : Bool := Bool.rec y true x

-- no slack: both operands leave the live set
def one0 (next : List ℕ → Bool) (base : ℕ) (pre mid post : List ℕ) (w : ℕ) : Bool :=
  Bool.rec false
    (frc w (fun w2 => revK mid post (fun m => revK pre m (fun r =>
      insK w2 r (fun c => call next c)))))
    (Nat.beq (Nat.lor (nsep w) base) M60)

def pair0 (next : List ℕ → Bool) (a b _sa _sb base : ℕ) (pre mid post : List ℕ) : Bool :=
  orB (one0 next base pre mid post (Nat.land a b))
    (one0 next base pre mid post (Nat.lor a b))

-- with slack: an operand may stay
def oneG (next : List ℕ → Bool) (extra a b sa sb base : ℕ) (pre mid post : List ℕ) (w : ℕ) :
    Bool :=
  frc w (fun w2 => revK mid post (fun m => revK pre m (fun r =>
    orB (Bool.rec false (insK w2 r (fun c => call next c))
      (Nat.beq (Nat.lor (nsep w2) base) M60))
    (orB (Bool.rec false (insK a r (fun r1 => insK w2 r1 (fun c => call next c)))
      (Nat.beq (Nat.lor (Nat.lor (nsep w2) base) sa) M60))
    (orB (Bool.rec false (insK b r (fun r1 => insK w2 r1 (fun c => call next c)))
      (Nat.beq (Nat.lor (Nat.lor (nsep w2) base) sb) M60))
      (Bool.rec false
        (insK b r (fun r1 => insK a r1 (fun r2 => insK w2 r2 (fun c => call next c))))
        (Nat.ble 2 extra)))))))

def pairG (next : List ℕ → Bool) (extra a b sa sb base : ℕ) (pre mid post : List ℕ) : Bool :=
  orB (oneG next extra a b sa sb base pre mid post (Nat.land a b))
    (oneG next extra a b sa sb base pre mid post (Nat.lor a b))

-- the second operand runs over `rest`; `mid` holds the words between the operands, reversed
def innerAux (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) (a sa : ℕ)
    (pre : List ℕ) (preCut : ℕ) (rest mid : List ℕ) (midCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid midCut =>
      Bool.rec (ih (b :: mid) (Nat.lor midCut (nsep b))) true
        (P a b sa (nsep b) (Nat.lor (Nat.lor preCut midCut) (ncuts post)) pre mid post))
    rest mid midCut

-- the first operand runs over `ws`; `pre` holds the words before it, reversed
def outerAux (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) (ws pre : List ℕ)
    (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      Bool.rec (ih (a :: pre) (Nat.lor preCut (nsep a))) true
        (innerAux P a (nsep a) pre preCut rest [] 0))
    ws pre preCut

def stepF (k1 : ℕ) (next : List ℕ → Bool) (ws : List ℕ) : Bool :=
  Bool.rec
    (Bool.rec (outerAux (pairG next (Nat.sub (Nat.succ (Nat.succ k1)) (len ws))) ws [] 0)
      (outerAux (pair0 next) ws [] 0) (Nat.beq (len ws) (Nat.succ (Nat.succ k1))))
    true (nisGoal ws)

def nopt (k : ℕ) (ws : List ℕ) : Bool :=
  Nat.rec (motive := fun _ => List ℕ → Bool) (fun ws => nisGoal ws)
    (fun k1 ih ws => stepF k1 ih ws) k ws

-- the same in plain style, for the proofs and for the first step
def ins (w : ℕ) : List ℕ → List ℕ
  | [] => [w]
  | x :: xs => if Nat.ble w x = true then w :: x :: xs else x :: ins w xs

def cutR (l : List ℕ) : ℕ := l.foldr (fun x c => Nat.lor c (nsep x)) 0

def baseOf (pre mid post : List ℕ) : ℕ := Nat.lor (Nat.lor (cutR pre) (cutR mid)) (ncuts post)

def rOf (pre mid post : List ℕ) : List ℕ := pre.reverse ++ (mid.reverse ++ post)

def opsN (a b : ℕ) : List ℕ :=
  [Nat.land a b, Nat.lor a b]

abbrev Split := List ℕ × ℕ × List ℕ × ℕ × List ℕ

def innerS (pre : List ℕ) (a : ℕ) : List ℕ → List ℕ → List Split
  | [], _ => []
  | b :: post, mid => (pre, a, mid, b, post) :: innerS pre a post (b :: mid)

def outerS : List ℕ → List ℕ → List Split
  | [], _ => []
  | a :: rest, pre => innerS pre a rest [] ++ outerS rest (a :: pre)

def kids0 (base : ℕ) (r : List ℕ) (w : ℕ) : List (List ℕ) :=
  if Nat.beq (Nat.lor (nsep w) base) M60 = true then [ins w r] else []

def kidsG (extra a b sa sb base : ℕ) (r : List ℕ) (w : ℕ) : List (List ℕ) :=
  (if Nat.beq (Nat.lor (nsep w) base) M60 = true then [ins w r] else []) ++
  ((if Nat.beq (Nat.lor (Nat.lor (nsep w) base) sa) M60 = true then [ins w (ins a r)] else []) ++
  ((if Nat.beq (Nat.lor (Nat.lor (nsep w) base) sb) M60 = true then [ins w (ins b r)] else []) ++
   (if Nat.ble 2 extra = true then [ins w (ins a (ins b r))] else [])))

def kidsPair0 (t : Split) : List (List ℕ) :=
  (opsN t.2.1 t.2.2.2.1).flatMap (kids0 (baseOf t.1 t.2.2.1 t.2.2.2.2) (rOf t.1 t.2.2.1 t.2.2.2.2))

def kidsPairG (extra : ℕ) (t : Split) : List (List ℕ) :=
  (opsN t.2.1 t.2.2.2.1).flatMap
    (kidsG extra t.2.1 t.2.2.2.1 (nsep t.2.1) (nsep t.2.2.2.1) (baseOf t.1 t.2.2.1 t.2.2.2.2)
      (rOf t.1 t.2.2.1 t.2.2.2.2))

def kidsL (k1 : ℕ) (ws : List ℕ) : List (List ℕ) :=
  if Nat.beq (len ws) (Nat.succ (Nat.succ k1)) = true then (outerS ws []).flatMap kidsPair0
  else (outerS ws []).flatMap (kidsPairG (Nat.sub (Nat.succ (Nat.succ k1)) (len ws)))

theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl

theorem frc_eq (w : ℕ) (k : ℕ → Bool) : frc w k = k w := by
  cases w <;> rfl

theorem revK_eq (xs : List ℕ) : ∀ (acc : List ℕ) (k : List ℕ → Bool),
    revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro acc k; rfl
  | cons x xs ih =>
    intro acc k
    have e : revK (x :: xs) acc k = revK xs (x :: acc) k := rfl
    rw [e, ih]
    simp

theorem insK_eq (w : ℕ) (l : List ℕ) : ∀ k : List ℕ → Bool, insK w l k = k (ins w l) := by
  induction l with
  | nil => intro k; rfl
  | cons x xs ih =>
    intro k
    have e : insK w (x :: xs) k =
        Bool.rec (insK w xs (fun l2 => k (x :: l2))) (k (w :: x :: xs)) (Nat.ble w x) := rfl
    rw [e, brec, ih]
    by_cases h : Nat.ble w x = true <;> simp [ins, h]

theorem call_eq (next : List ℕ → Bool) (c : List ℕ) : call next c = next c := by
  unfold call
  cases next c <;> rfl

theorem orB_eq (x y : Bool) : orB x y = (x || y) := by
  cases x <;> rfl

theorem one0_eq (next : List ℕ → Bool) (base : ℕ) (pre mid post : List ℕ) (w : ℕ) :
    one0 next base pre mid post w = (kids0 base (rOf pre mid post) w).any next := by
  unfold one0 kids0 rOf
  rw [brec]
  generalize Nat.beq (Nat.lor (nsep w) base) M60 = c
  cases c <;> simp [frc_eq, revK_eq, insK_eq, call_eq]

theorem oneG_eq (next : List ℕ → Bool) (extra a b sa sb base : ℕ) (pre mid post : List ℕ)
    (w : ℕ) :
    oneG next extra a b sa sb base pre mid post w =
      (kidsG extra a b sa sb base (rOf pre mid post) w).any next := by
  unfold oneG kidsG rOf
  simp only [frc_eq, revK_eq, insK_eq, call_eq, orB_eq, brec, List.any_append]
  generalize Nat.beq (Nat.lor (nsep w) base) M60 = c1
  generalize Nat.beq (Nat.lor (Nat.lor (nsep w) base) sa) M60 = c2
  generalize Nat.beq (Nat.lor (Nat.lor (nsep w) base) sb) M60 = c3
  generalize Nat.ble 2 extra = c4
  cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> simp

theorem pair0_eq (next : List ℕ → Bool) (a b sa sb base : ℕ) (pre mid post : List ℕ) :
    pair0 next a b sa sb base pre mid post =
      ((opsN a b).flatMap (kids0 base (rOf pre mid post))).any next := by
  unfold pair0 opsN
  simp only [orB_eq, one0_eq, List.flatMap_cons, List.flatMap_nil, List.any_append,
    List.any_nil, Bool.or_false]

theorem pairG_eq (next : List ℕ → Bool) (extra a b sa sb base : ℕ) (pre mid post : List ℕ) :
    pairG next extra a b sa sb base pre mid post =
      ((opsN a b).flatMap (kidsG extra a b sa sb base (rOf pre mid post))).any next := by
  unfold pairG opsN
  simp only [orB_eq, oneG_eq, List.flatMap_cons, List.flatMap_nil, List.any_append,
    List.any_nil, Bool.or_false]

def HP (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) (t : Split) : Bool :=
  P t.2.1 t.2.2.2.1 (nsep t.2.1) (nsep t.2.2.2.1) (baseOf t.1 t.2.2.1 t.2.2.2.2)
    t.1 t.2.2.1 t.2.2.2.2

theorem innerAux_eq (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) (a : ℕ)
    (pre : List ℕ) : ∀ rest mid : List ℕ,
    innerAux P a (nsep a) pre (cutR pre) rest mid (cutR mid) =
      (innerS pre a rest mid).any (HP P) := by
  intro rest
  induction rest with
  | nil => intro mid; rfl
  | cons b post ih =>
    intro mid
    have e : innerAux P a (nsep a) pre (cutR pre) (b :: post) mid (cutR mid) =
        Bool.rec (innerAux P a (nsep a) pre (cutR pre) post (b :: mid)
            (Nat.lor (cutR mid) (nsep b)))
          true (P a b (nsep a) (nsep b) (Nat.lor (Nat.lor (cutR pre) (cutR mid)) (ncuts post))
            pre mid post) := rfl
    have c : Nat.lor (cutR mid) (nsep b) = cutR (b :: mid) := rfl
    rw [e, brec, c, ih]
    simp only [innerS, List.any_cons, HP, baseOf]
    cases P a b (nsep a) (nsep b) (Nat.lor (Nat.lor (cutR pre) (cutR mid)) (ncuts post))
      pre mid post <;> simp

theorem outerAux_eq (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) :
    ∀ ws pre : List ℕ, outerAux P ws pre (cutR pre) = (outerS ws pre).any (HP P) := by
  intro ws
  induction ws with
  | nil => intro pre; rfl
  | cons a rest ih =>
    intro pre
    have e : outerAux P (a :: rest) pre (cutR pre) =
        Bool.rec (outerAux P rest (a :: pre) (Nat.lor (cutR pre) (nsep a))) true
          (innerAux P a (nsep a) pre (cutR pre) rest [] 0) := rfl
    have c : Nat.lor (cutR pre) (nsep a) = cutR (a :: pre) := rfl
    have z : (0 : ℕ) = cutR [] := rfl
    rw [e, brec, c, ih, z, innerAux_eq]
    simp only [outerS, List.any_append]
    cases (innerS pre a rest []).any (HP P) <;> simp

theorem HP_pair0 (next : List ℕ → Bool) :
    HP (pair0 next) = fun t => (kidsPair0 t).any next := by
  funext t
  simp only [HP, pair0_eq, kidsPair0]

theorem HP_pairG (next : List ℕ → Bool) (extra : ℕ) :
    HP (pairG next extra) = fun t => (kidsPairG extra t).any next := by
  funext t
  simp only [HP, pairG_eq, kidsPairG]

theorem stepF_eq (k1 : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    stepF k1 next ws = (nisGoal ws || (kidsL k1 ws).any next) := by
  have z : (0 : ℕ) = cutR [] := rfl
  unfold stepF kidsL
  rw [brec, brec, z, outerAux_eq, outerAux_eq, HP_pair0, HP_pairG]
  cases nisGoal ws
  · cases Nat.beq (len ws) (Nat.succ (Nat.succ k1)) <;> simp [List.any_flatMap]
  · simp

theorem nopt_zero (ws : List ℕ) : nopt 0 ws = nisGoal ws := rfl

theorem nopt_succ (k : ℕ) (ws : List ℕ) :
    nopt (k + 1) ws = (nisGoal ws || (kidsL k ws).any (nopt k)) := by
  rw [← stepF_eq]
  rfl

end Fast

-- The numbers are the values of the bit-vector words; the plain-style children cover the live
-- steps of the bit-vector search.
noncomputable section Bridge

theorem beq_of_eq {a b : ℕ} (h : a = b) : Nat.beq a b = true := h ▸ Nat.beq_refl a

theorem negOne60 : (-1 : BitVec 128).toNat = M60 := by decide

theorem nsep_toNat (w : W) : nsep w.toNat = (sep w).toNat := by
  simp only [nsep, sep, BitVec.toNat_and, BitVec.toNat_not, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight]
  rfl

theorem ncuts_cons (w : ℕ) (ws : List ℕ) : ncuts (w :: ws) = Nat.lor (nsep w) (ncuts ws) := rfl

theorem cuts_cons (a : W) (l : List W) : cuts (a :: l) = sep a ||| cuts l := rfl

theorem ncuts_map (l : List W) : ncuts (l.map BitVec.toNat) = (cuts l).toNat := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, ncuts_cons, cuts_cons, BitVec.toNat_or, ih, nsep_toNat]
    rfl

theorem ncuts_append (l1 l2 : List ℕ) : ncuts (l1 ++ l2) = Nat.lor (ncuts l1) (ncuts l2) := by
  induction l1 with
  | nil =>
    have e : ncuts ([] : List ℕ) = 0 := rfl
    rw [List.nil_append, e]
    exact (Nat.zero_or _).symm
  | cons a l ih =>
    rw [List.cons_append, ncuts_cons, ih, ncuts_cons]
    exact (Nat.or_assoc _ _ _).symm

theorem cutR_eq (l : List ℕ) : cutR l = ncuts l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e : cutR (a :: l) = Nat.lor (cutR l) (nsep a) := rfl
    rw [e, ih, ncuts_cons]
    exact Nat.or_comm _ _

theorem ncuts_reverse (l : List ℕ) : ncuts l.reverse = ncuts l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e1 : ncuts [a] = nsep a ||| 0 := rfl
    have e2 : ncuts (a :: l) = nsep a ||| ncuts l := rfl
    rw [List.reverse_cons, ncuts_append, ih, e1, e2]
    change (ncuts l ||| (nsep a ||| 0)) = (nsep a ||| ncuts l)
    rw [Nat.or_zero, Nat.or_comm]

theorem baseOf_map (xs ys zs : List W) :
    baseOf (xs.map BitVec.toNat).reverse (ys.map BitVec.toNat).reverse (zs.map BitVec.toNat) =
      (cuts (xs ++ (ys ++ zs))).toNat := by
  rw [← ncuts_map, List.map_append, List.map_append, ncuts_append, ncuts_append]
  unfold baseOf
  rw [cutR_eq, cutR_eq, ncuts_reverse, ncuts_reverse]
  exact Nat.or_assoc _ _ _

theorem opsN_map (a b : W) : opsN a.toNat b.toNat = (ops a b).map BitVec.toNat := by
  simp only [opsN, ops, List.map_cons, List.map_nil, BitVec.toNat_and, BitVec.toNat_or]
  rfl

theorem len_eq (l : List ℕ) : len l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e : len (a :: l) = Nat.succ (len l) := rfl
    rw [e, ih]
    rfl

def insW (w : W) : List W → List W
  | [] => [w]
  | x :: xs => if Nat.ble w.toNat x.toNat = true then w :: x :: xs else x :: insW w xs

theorem insW_map (w : W) (l : List W) :
    (insW w l).map BitVec.toNat = ins w.toNat (l.map BitVec.toNat) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [insW, ins, List.map_cons]
    split_ifs
    · rfl
    · rw [List.map_cons, ih]

theorem insW_perm (w : W) (l : List W) : (insW w l).Perm (w :: l) := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih =>
    simp only [insW]
    split_ifs
    · exact .refl _
    · exact (ih.cons x).trans (.swap _ _ _)

theorem mem_innerS (pre : List ℕ) (a b : ℕ) (zs : List ℕ) : ∀ ys mid : List ℕ,
    (pre, a, ys.reverse ++ mid, b, zs) ∈ innerS pre a (ys ++ b :: zs) mid := by
  intro ys
  induction ys with
  | nil => intro mid; simp [innerS]
  | cons y ys ih =>
    intro mid
    simp only [List.cons_append, innerS, List.reverse_cons, List.append_assoc]
    exact List.mem_cons_of_mem _ (ih (y :: mid))

theorem mem_outerS (a b : ℕ) (ys zs : List ℕ) : ∀ xs pre : List ℕ,
    (xs.reverse ++ pre, a, ys.reverse, b, zs) ∈ outerS (xs ++ a :: (ys ++ b :: zs)) pre := by
  intro xs
  induction xs with
  | nil =>
    intro pre
    simp only [List.nil_append, List.reverse_nil, outerS]
    exact List.mem_append_left _ (by simpa using mem_innerS pre a b zs ys [])
  | cons x xs ih =>
    intro pre
    simp only [List.cons_append, outerS, List.reverse_cons, List.append_assoc]
    exact List.mem_append_right _ (ih (x :: pre))

theorem split_two {α : Type} {a b : α} {l : List α} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) :
    (∃ xs ys zs, l = xs ++ a :: (ys ++ b :: zs)) ∨ (∃ xs ys zs, l = xs ++ b :: (ys ++ a :: zs)) := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
  rcases List.mem_append.mp hb with h | h
  · obtain ⟨s1, s2, rfl⟩ := List.append_of_mem h
    exact .inr ⟨s1, s2, t, by simp⟩
  · rcases List.mem_cons.mp h with h | h
    · exact absurd h.symm hne
    · obtain ⟨t1, t2, rfl⟩ := List.append_of_mem h
      exact .inl ⟨s, t1, t2, rfl⟩

theorem nisGoal_goal {g : W} (hg : g = target) : nisGoal [g.toNat] = true := by
  subst hg
  decide +kernel

theorem mem_kids0 {base w : ℕ} {r : List ℕ} (h : Nat.beq (Nat.lor (nsep w) base) M60 = true) :
    ins w r ∈ kids0 base r w := by
  unfold kids0
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

theorem mem_kidsG1 {extra a b sa sb base w : ℕ} {r : List ℕ}
    (h : Nat.beq (Nat.lor (nsep w) base) M60 = true) :
    ins w r ∈ kidsG extra a b sa sb base r w := by
  unfold kidsG
  refine List.mem_append_left _ ?_
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

theorem mem_kidsG2 {extra a b sa sb base w : ℕ} {r : List ℕ}
    (h : Nat.beq (Nat.lor (Nat.lor (nsep w) base) sa) M60 = true) :
    ins w (ins a r) ∈ kidsG extra a b sa sb base r w := by
  unfold kidsG
  refine List.mem_append_right _ (List.mem_append_left _ ?_)
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

theorem mem_kidsG3 {extra a b sa sb base w : ℕ} {r : List ℕ}
    (h : Nat.beq (Nat.lor (Nat.lor (nsep w) base) sb) M60 = true) :
    ins w (ins b r) ∈ kidsG extra a b sa sb base r w := by
  unfold kidsG
  refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ ?_))
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

theorem mem_kidsG4 {extra a b sa sb base w : ℕ} {r : List ℕ} (h : Nat.ble 2 extra = true) :
    ins w (ins a (ins b r)) ∈ kidsG extra a b sa sb base r w := by
  unfold kidsG
  refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ ?_))
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

theorem mem_kidsL {k : ℕ} {wsN : List ℕ} {t : Split} {w : ℕ} {c : List ℕ}
    (ht : t ∈ outerS wsN []) (hw : w ∈ opsN t.2.1 t.2.2.2.1)
    (h0 : Nat.beq (len wsN) (Nat.succ (Nat.succ k)) = true →
      c ∈ kids0 (baseOf t.1 t.2.2.1 t.2.2.2.2) (rOf t.1 t.2.2.1 t.2.2.2.2) w)
    (hG : ¬ Nat.beq (len wsN) (Nat.succ (Nat.succ k)) = true →
      c ∈ kidsG (Nat.sub (Nat.succ (Nat.succ k)) (len wsN)) t.2.1 t.2.2.2.1 (nsep t.2.1)
        (nsep t.2.2.2.1) (baseOf t.1 t.2.2.1 t.2.2.2.2) (rOf t.1 t.2.2.1 t.2.2.2.2) w) :
    c ∈ kidsL k wsN := by
  unfold kidsL
  split_ifs with hd
  · exact List.mem_flatMap.mpr ⟨t, ht, List.mem_flatMap.mpr ⟨w, hw, h0 hd⟩⟩
  · exact List.mem_flatMap.mpr ⟨t, ht, List.mem_flatMap.mpr ⟨w, hw, hG hd⟩⟩

theorem guard1 {z : W} {r : List W} (h : cuts (z :: r) = -1) :
    Nat.beq (Nat.lor (nsep z.toNat) (cuts r).toNat) M60 = true := by
  rw [cuts_cons] at h
  have e := congrArg BitVec.toNat h
  rw [BitVec.toNat_or, ← nsep_toNat, negOne60] at e
  exact beq_of_eq e

theorem guard2 {z a : W} {r : List W} (h : cuts (z :: a :: r) = -1) :
    Nat.beq (Nat.lor (Nat.lor (nsep z.toNat) (cuts r).toNat) (nsep a.toNat)) M60 = true := by
  rw [cuts_cons, cuts_cons] at h
  have e := congrArg BitVec.toNat h
  rw [BitVec.toNat_or, BitVec.toNat_or, ← nsep_toNat, ← nsep_toNat, negOne60] at e
  refine beq_of_eq (Eq.trans ?_ e)
  change (nsep z.toNat ||| (cuts r).toNat ||| nsep a.toNat) =
    (nsep z.toNat ||| (nsep a.toNat ||| (cuts r).toNat))
  rw [Nat.or_assoc, Nat.or_comm (cuts r).toNat]

theorem child_of_split {g : W} (hg : g = target) {k : ℕ} {ws xs ys zs : List W}
    {a b z : W} {needed : Finset W} (hn : ws.Nodup)
    (hsplit : ws = xs ++ a :: (ys ++ b :: zs)) (hz : z ∈ basicOps a b) (hout : z ∉ ws.toFinset)
    (hs : ws.toFinset = insert a (insert b needed))
    (tail : live basicOps g k (insert z needed)) :
    ∃ cW : List W, cW.Nodup ∧ cW.length ≤ k + 1 ∧ live basicOps g k cW.toFinset ∧
      cW.map BitVec.toNat ∈ kidsL k (ws.map BitVec.toNat) := by
  have p1 : (xs ++ a :: (ys ++ b :: zs)).Perm (a :: (xs ++ (ys ++ b :: zs))) := List.perm_middle
  have p2 : (xs ++ (ys ++ b :: zs)).Perm (b :: (xs ++ (ys ++ zs))) := by
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_middle
  have perm : ws.Perm (a :: b :: (xs ++ (ys ++ zs))) := hsplit ▸ p1.trans (p2.cons a)
  obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hs
  have hznew : z ∉ kept := by
    intro hu
    apply hout
    rw [hs]
    exact Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
  have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
  have hl2 : live basicOps g k (z :: kept).toFinset := by
    simpa [hfin] using tail
  have hc := live_card hl2
  rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
  have hcut := cuts_full hg hl2
  have hlen2 := perm.length_eq
  simp only [List.length_cons] at hlen2
  have hmap : ws.map BitVec.toNat = xs.map BitVec.toNat ++
      a.toNat :: (ys.map BitVec.toNat ++ b.toNat :: zs.map BitVec.toNat) := by
    rw [hsplit]
    simp
  have ht := mem_outerS a.toNat b.toNat (ys.map BitVec.toNat) (zs.map BitVec.toNat)
    (xs.map BitVec.toNat) []
  rw [List.append_nil, ← hmap] at ht
  have hzN : z.toNat ∈ opsN a.toNat b.toNat := by
    rw [opsN_map]
    exact List.mem_map_of_mem (List.mem_toFinset.mp hz)
  have hr : rOf (xs.map BitVec.toNat).reverse (ys.map BitVec.toNat).reverse
      (zs.map BitVec.toNat) = (xs ++ (ys ++ zs)).map BitVec.toNat := by
    simp [rOf]
  have hbase := baseOf_map xs ys zs
  have hlenN : len (ws.map BitVec.toNat) = ws.length := by
    rw [len_eq, List.length_map]
  have live_of (cW : List W) (hp : cW.Perm (z :: kept)) :
      cW.Nodup ∧ cW.length ≤ k + 1 ∧ live basicOps g k cW.toFinset := by
    refine ⟨hp.nodup_iff.mpr hnd, ?_, ?_⟩
    · rw [hp.length_eq, List.length_cons]
      exact hc
    · have e : cW.toFinset = (z :: kept).toFinset := List.toFinset_eq_of_perm _ _ hp
      rw [e]
      exact hl2
  simp only [keepChoices, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · refine ⟨insW z (xs ++ (ys ++ zs)), (live_of _ (insW_perm _ _)).1, (live_of _ (insW_perm _ _)).2.1,
      (live_of _ (insW_perm _ _)).2.2, ?_⟩
    rw [insW_map]
    refine mem_kidsL ht hzN ?_ ?_
    · intro _
      simp only [hr, hbase]
      exact mem_kids0 (guard1 hcut)
    · intro _
      simp only [hr, hbase]
      exact mem_kidsG1 (guard1 hcut)
  · have hp : (insW z (insW a (xs ++ (ys ++ zs)))).Perm (z :: a :: (xs ++ (ys ++ zs))) :=
      (insW_perm _ _).trans ((insW_perm _ _).cons z)
    refine ⟨_, (live_of _ hp).1, (live_of _ hp).2.1, (live_of _ hp).2.2, ?_⟩
    rw [insW_map, insW_map]
    refine mem_kidsL ht hzN ?_ ?_
    · intro hd
      exfalso
      rw [hlenN] at hd
      have := Nat.eq_of_beq_eq_true hd
      simp only [List.length_cons] at hc
      omega
    · intro _
      simp only [hr, hbase]
      exact mem_kidsG2 (guard2 hcut)
  · have hp : (insW z (insW b (xs ++ (ys ++ zs)))).Perm (z :: b :: (xs ++ (ys ++ zs))) :=
      (insW_perm _ _).trans ((insW_perm _ _).cons z)
    refine ⟨_, (live_of _ hp).1, (live_of _ hp).2.1, (live_of _ hp).2.2, ?_⟩
    rw [insW_map, insW_map]
    refine mem_kidsL ht hzN ?_ ?_
    · intro hd
      exfalso
      rw [hlenN] at hd
      have := Nat.eq_of_beq_eq_true hd
      simp only [List.length_cons] at hc
      omega
    · intro _
      simp only [hr, hbase]
      exact mem_kidsG3 (guard2 hcut)
  · have hp : (insW z (insW a (insW b (xs ++ (ys ++ zs))))).Perm
        (z :: a :: b :: (xs ++ (ys ++ zs))) :=
      (insW_perm _ _).trans (((insW_perm _ _).trans ((insW_perm _ _).cons a)).cons z)
    refine ⟨_, (live_of _ hp).1, (live_of _ hp).2.1, (live_of _ hp).2.2, ?_⟩
    rw [insW_map, insW_map, insW_map]
    simp only [List.length_cons] at hc
    refine mem_kidsL ht hzN ?_ ?_
    · intro hd
      exfalso
      rw [hlenN] at hd
      have := Nat.eq_of_beq_eq_true hd
      omega
    · intro _
      simp only [hr]
      refine mem_kidsG4 ?_
      rw [hlenN]
      apply Nat.ble_eq_true_of_le
      change 2 ≤ k + 2 - ws.length
      omega

theorem child_exists {g : W} (hg : g = target) {k : ℕ} {ws : List W}
    (hn : ws.Nodup) (hl : live basicOps g (k + 1) ws.toFinset) :
    ws = [g] ∨ ∃ cW : List W, cW.Nodup ∧ cW.length ≤ k + 1 ∧ live basicOps g k cW.toFinset ∧
      cW.map BitVec.toNat ∈ kidsL k (ws.map BitVec.toNat) := by
  rcases first_live hl with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
  · exact .inl (singleton_list hn done)
  · right
    rcases split_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab with
      ⟨xs, ys, zs, e⟩ | ⟨xs, ys, zs, e⟩
    · exact child_of_split hg hn e hz hout hs tail
    · exact child_of_split hg hn e (ops_swap a b ▸ hz) hout
        (by rw [hs, Finset.insert_comm]) tail

theorem nopt_complete {g : W} (hg : g = target) : ∀ (k : ℕ) (ws : List W),
    ws.Nodup → live basicOps g k ws.toFinset → nopt k (ws.map BitVec.toNat) = true := by
  intro k
  induction k with
  | zero =>
    intro ws hn h
    have e := singleton_list hn h
    rw [e]
    exact nisGoal_goal hg
  | succ k ih =>
    intro ws hn hl
    rw [nopt_succ]
    rcases child_exists hg hn hl with e | ⟨cW, hcn, _, hcl, hmem⟩
    · rw [e]
      have := nisGoal_goal hg
      simp only [List.map_cons, List.map_nil, this, Bool.true_or]
    · have := ih cW hcn hcl
      rw [Bool.or_eq_true]
      exact .inr (List.any_eq_true.mpr ⟨_, hmem, this⟩)

-- the first step is laid out as a list, so that it can be checked in several parts
def rootsN (n : ℕ) (insN : List ℕ) : List (List ℕ) :=
  insN.sublists.filter (fun ws => Nat.ble ws.length (n + 1) && Nat.beq (ncuts ws) M60)

def allKids (m : ℕ) (insN : List ℕ) : List (List ℕ) := (rootsN (m + 1) insN).flatMap (kidsL m)

def isort (l : List ℕ) : List ℕ := l.foldr ins []

-- sort a list by insertion (every word forced), then continue
def sortK (l : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun k => k [])
    (fun x _ ih k => ih (fun s => frc x (fun x2 => insK x2 s k))) l k

theorem sortK_eq (l : List ℕ) : ∀ k : List ℕ → Bool, sortK l k = k (isort l) := by
  induction l with
  | nil => intro k; rfl
  | cons x xs ih =>
    intro k
    have e : sortK (x :: xs) k = sortK xs (fun s => frc x (fun x2 => insK x2 s k)) := rfl
    rw [e, ih, frc_eq, insK_eq]
    rfl

def isortW (l : List W) : List W := l.foldr insW []

theorem isortW_map (l : List W) :
    (isortW l).map BitVec.toNat = isort (l.map BitVec.toNat) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have e1 : isortW (x :: xs) = insW x (isortW xs) := rfl
    have e2 : isort (x.toNat :: xs.map BitVec.toNat) =
        ins x.toNat (isort (xs.map BitVec.toNat)) := rfl
    rw [List.map_cons, e1, e2, insW_map, ih]

theorem isortW_perm (l : List W) : (isortW l).Perm l := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih => exact (insW_perm x (isortW xs)).trans (ih.cons x)

-- a state of the first step, sorted, has no run below it
def dead (m : ℕ) (c : List ℕ) : Bool := sortK c (fun c2 => Bool.rec true false (nopt m c2))

theorem dead_eq (m : ℕ) (c : List ℕ) : dead m c = !nopt m (isort c) := by
  unfold dead
  rw [sortK_eq, brec]
  cases nopt m (isort c) <;> rfl

theorem refute (m : ℕ) (inputs : List W) (hnd : inputs.Nodup)
    (h0 : (rootsN (m + 1) (inputs.map BitVec.toNat)).all (fun ws => !nisGoal ws) = true)
    (hk : (allKids m (inputs.map BitVec.toNat)).all (dead m) = true) :
    ∀ t, t = target → build basicOps t (m + 1) inputs.toFinset → False := by
  intro g hg hb
  classical
  obtain ⟨s, hs, hl⟩ := compress hb
  let ws := inputs.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hnd2 : ws.Nodup := hnd.filter _
  have hl2 : live basicOps g (m + 1) ws.toFinset := eq.symm ▸ hl
  have sz := live_card hl2
  rw [List.toFinset_card_of_nodup hnd2] at sz
  have hroot : ws.map BitVec.toNat ∈ rootsN (m + 1) (inputs.map BitVec.toNat) := by
    unfold rootsN
    refine List.mem_filter.mpr ⟨List.mem_sublists.mpr ((List.filter_sublist).map _), ?_⟩
    rw [Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · apply Nat.ble_eq_true_of_le
      rw [List.length_map]
      exact sz
    · rw [ncuts_map, cuts_full hg hl2, negOne60]
      exact Nat.beq_refl _
  rcases child_exists hg hnd2 hl2 with e | ⟨cW, hcn, _, hcl, hmem⟩
  · have h1 := List.all_eq_true.mp h0 _ hroot
    rw [e] at h1
    have h2 := nisGoal_goal hg
    simp only [List.map_cons, List.map_nil, h2] at h1
    exact absurd h1 (by decide)
  · have hd := List.all_eq_true.mp hk _ (List.mem_flatMap.mpr ⟨_, hroot, hmem⟩)
    have hp := isortW_perm cW
    have e : (isortW cW).toFinset = cW.toFinset := List.toFinset_eq_of_perm _ _ hp
    have run := nopt_complete hg m (isortW cW) (hp.nodup_iff.mpr hcn) (e ▸ hcl)
    rw [isortW_map] at run
    rw [dead_eq, run] at hd
    exact absurd hd (by decide)

theorem all_chunk {α : Type} (p : α → Bool) (l : List α) (i n : ℕ)
    (h1 : ((l.drop i).take n).all p = true) (h2 : (l.drop (i + n)).all p = true) :
    (l.drop i).all p = true := by
  have e : (l.drop i).take n ++ l.drop (i + n) = l.drop i := by
    rw [← List.drop_drop]
    exact List.take_append_drop n (l.drop i)
  rw [← e, List.all_append, h1, h2]
  rfl

theorem all_first {α : Type} (p : α → Bool) (l : List α) (n : ℕ)
    (h1 : (l.take n).all p = true) (h2 : (l.drop n).all p = true) : l.all p = true := by
  have e : l.take n ++ l.drop n = l := List.take_append_drop n l
  rw [← e, List.all_append, h1, h2]
  rfl

theorem all_next {α : Type} (p : α → Bool) (l : List α) (i n j : ℕ) (hj : i + n = j)
    (h1 : ((l.drop i).take n).all p = true) (h2 : (l.drop j).all p = true) :
    (l.drop i).all p = true := by
  subst hj
  exact all_chunk p l i n h1 h2

end Bridge

-- A circuit of AND and OR gates of at most two inputs that is right on every sampled cell gives a
-- build of the target from the vertex words, with one step for a gate at most.
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def holds (av : Finset W) (z : W) : Prop :=
  z = 0 ∨ z = BitVec.allOnes 256 ∨ z ∈ av

theorem holds_insert {av : Finset W} {z a : W} (h : holds av z) : holds (insert a av) z := by
  rcases h with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (Finset.mem_insert_of_mem h))

def reachable (av : Finset W) (z : W) : Prop :=
  holds av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ w ∈ basicOps a b, holds (insert w av) z

theorem or_all (x : W) : x ||| BitVec.allOnes 256 = BitVec.allOnes 256 := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [BitVec.getElem_or, BitVec.getElem_allOnes, Bool.or_true]

theorem all_or (x : W) : BitVec.allOnes 256 ||| x = BitVec.allOnes 256 := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [BitVec.getElem_or, BitVec.getElem_allOnes, Bool.true_or]

theorem and_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x &&& y) := by
  rcases hx with rfl | rfl | ha
  · rw [show (0 : W) &&& y = 0 from BitVec.zero_and]
    exact .inl (.inl rfl)
  · rw [BitVec.allOnes_and]
    exact .inl hy
  rcases hy with rfl | rfl | hb
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]
    exact .inl (.inl rfl)
  · rw [BitVec.and_allOnes]
    exact .inl (.inr (.inr ha))
  by_cases h : x = y
  · subst h
    rw [BitVec.and_self]
    exact .inl (.inr (.inr ha))
  · exact .inr ⟨x, ha, y, hb, h, x &&& y, by simp [basicOps, ops],
      .inr (.inr (Finset.mem_insert_self _ _))⟩

theorem or_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x ||| y) := by
  rcases hx with rfl | rfl | ha
  · rw [show (0 : W) ||| y = y from BitVec.zero_or]
    exact .inl hy
  · rw [all_or]
    exact .inl (.inr (.inl rfl))
  rcases hy with rfl | rfl | hb
  · rw [show x ||| (0 : W) = x from BitVec.or_zero]
    exact .inl (.inr (.inr ha))
  · rw [or_all]
    exact .inl (.inr (.inl rfl))
  by_cases h : x = y
  · subst h
    rw [BitVec.or_self]
    exact .inl (.inr (.inr ha))
  · exact .inr ⟨x, ha, y, hb, h, x ||| y, by simp [basicOps, ops],
      .inr (.inr (Finset.mem_insert_self _ _))⟩

def bit (k : Fin 256) (z : W) : Bool := z[k.val]

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem read_bit (w : List W) (i : ℕ) (k : Fin 256) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

theorem bit_zero (k : Fin 256) : (0 : W)[k.val] = false := by
  change (0#256)[k.val] = false
  simp

theorem bit_ones (k : Fin 256) : (BitVec.allOnes 256)[k.val] = true := by
  rw [BitVec.getElem_allOnes]

def legal (g : Gate) : Prop := (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2

def action (w : List W) (g : Gate) : W := match g.op with
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) (BitVec.allOnes 256)
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

set_option maxRecDepth 5000 in
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 256) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, cap⟩ := hg
  change op = .and ∨ op = .or at hop
  change args.length ≤ 2 at cap
  rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at cap
  all_goals rcases hop with rfl | rfl <;>
    simp only [step, List.map_cons, List.map_nil, read_bit, List.map_append] <;>
    simp only [action, GateOp.eval, List.foldr_cons, List.foldr_nil, List.all_cons, List.all_nil,
      List.any_cons, List.any_nil, List.map_cons, List.map_nil, id_eq, Bool.and_true,
      Bool.or_false, bit, BitVec.getElem_and, BitVec.getElem_or, bit_zero k, bit_ones k]

theorem available_read {av : Finset W} {w : List W} (hw : ∀ u ∈ w, holds av u) (i : ℕ) :
    holds av (w.getD i 0) := by
  by_cases h : i < w.length
  · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
    exact .inl rfl

set_option maxRecDepth 5000 in
theorem gate_reach (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (g : Gate) (hg : legal g) : reachable av (action w g) := by
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, cap⟩ := hg
  change op = .and ∨ op = .or at hop
  change args.length ≤ 2 at cap
  rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at cap
  all_goals rcases hop with rfl | rfl <;> simp only [action, List.map_nil, List.map_cons,
    List.foldr_nil, List.foldr_cons,
    show ∀ x : W, x ||| (0 : W) = x from fun x => BitVec.or_zero,
    show ∀ x : W, x &&& BitVec.allOnes 256 = x from fun x => BitVec.and_allOnes]
  all_goals first
    | exact .inl (.inl rfl)
    | exact .inl (.inr (.inl rfl))
    | exact .inl (available_read hw _)
    | exact and_reach (available_read hw _) (available_read hw _)
    | exact or_reach (available_read hw _) (available_read hw _)

set_option maxRecDepth 4000 in
theorem compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k target) :
    build basicOps target gs.length av := by
  induction gs generalizing w av with
  | nil =>
    have hv : w.getD out 0 = target := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i, hi⟩
    have h := hv ▸ available_read hw out
    rcases h with zero | ones | mem
    · exact False.elim ((by decide : target ≠ 0) zero)
    · exact False.elim ((by decide : target ≠ BitVec.allOnes 256) ones)
    · exact mem
  | cons g gs ih =>
    let z := action w g
    have stepOK := action_spec w g (hg g (by simp))
    have nextEval : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false =
        bit k target := by
      intro k
      simpa only [List.foldl_cons, stepOK] using he k
    have tail := ih (fun t ht => hg t (by simp [ht])) (w ++ [z])
    have cont (A : Finset W) (hold : ∀ u ∈ w, holds A u) (new : holds A z) :=
      tail A (by
        intro u hu
        rcases List.mem_append.mp hu with hu | hu
        · exact hold u hu
        · exact (List.mem_singleton.mp hu) ▸ new) nextEval
    change build basicOps target (gs.length + 1) av
    rcases gate_reach w av hw g (hg g (by simp)) with existing | ⟨a, ha, b, hb, ne, new, op, rep⟩
    · exact Or.inl (cont av hw existing)
    · exact Or.inr ⟨a, ha, b, hb, ne, new, op,
        cont (insert new av) (fun u hu => holds_insert (hw u hu)) rep⟩

-- the vertex words, the cell of each of the 256 positions, and the graph
def inputs : List W := [bigNat_2, bigNat_3, bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_8, bigNat_9, bigNat_10, bigNat_11]

def cellU : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 0, 0, 2, 0, 3, 0, 1, 2, 3, 1, 1, 1, 2, 1, 3, 0, 1, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 1, 2, 2, 2, 3, 3, 3, 1, 2, 2, 2, 3, 3, 3, 1, 2, 2, 3, 3, 3, 1, 2, 2, 2, 3, 3, 2, 2, 3, 3, 0, 2, 2, 2, 3, 3, 3, 0, 2, 2, 2, 3, 3, 3, 0, 2, 2, 3, 3, 3, 0, 2, 2, 2, 3, 3, 2, 2, 3, 3, 0, 1, 3, 3, 3, 0, 1, 3, 3, 3, 0, 1, 3, 3, 0, 1, 2, 2, 2, 0, 1, 2, 2, 2, 0, 1, 2, 2]

def cellV : List ℕ := [0, 1, 2, 2, 3, 3, 5, 5, 5, 5, 0, 1, 2, 2, 3, 3, 4, 4, 4, 4, 0, 0, 0, 1, 1, 1, 3, 3, 3, 3, 0, 0, 0, 1, 1, 1, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 5, 5, 5, 5, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 3, 3, 3, 3, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 4, 4, 4, 2, 4, 3, 4, 5, 5, 5, 5, 5, 5, 2, 5, 3, 4, 5, 4, 4, 2, 4, 5, 2, 4, 5, 2, 4, 5, 3, 3, 4, 5, 3, 4, 5, 2, 3, 4, 5, 5, 2, 4, 5, 3, 4, 5, 5, 2, 4, 5, 3, 4, 5, 5, 4, 5, 3, 4, 5, 5, 2, 4, 5, 4, 5, 2, 4, 3, 4, 4, 2, 4, 5, 3, 4, 5, 4, 2, 4, 5, 3, 4, 5, 4, 4, 5, 3, 4, 5, 4, 2, 4, 5, 4, 5, 2, 5, 3, 5, 4, 5, 3, 4, 5, 4, 5, 3, 4, 5, 4, 5, 4, 5, 4, 5, 2, 4, 5, 4, 5, 2, 4, 5, 4, 5, 4, 5]

def uOf (k : Fin 256) : Fin 4 := Fin.ofNat 4 (cellU.getD k.val 0)

def vOf (k : Fin 256) : Fin 6 := Fin.ofNat 6 (cellV.getD k.val 0)

def graph : Fin 4 → Fin 6 → Bool := (fun (u : Fin 4) (v : Fin 6) => (1882095 : ℕ).testBit (6 * u.val + v.val))

set_option maxRecDepth 32000 in
theorem sample_inputs : ∀ k : Fin 256,
    inputs.map (bit k) = PEqualNP.Represents.oneEach (uOf k) (vOf k) := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem sample_target : ∀ k : Fin 256, graph (uOf k) (vOf k) = bit k target := by
  decide +kernel

theorem no_rep (s : ℕ) (impossible : build basicOps target s inputs.toFinset → False) :
    ¬ PEqualNP.Represents.RepSizeAtMost graph s := by
  rintro ⟨C, hmono, hsize, hrep⟩
  have hg : ∀ g ∈ C.gates, legal g := by
    intro g hgm
    obtain ⟨hop, hlen⟩ := hmono g hgm
    exact ⟨by simpa using hop, hlen⟩
  have he : ∀ k : Fin 256,
      (C.gates.foldl step (inputs.map (bit k))).getD C.output false = bit k target := by
    intro k
    have h := hrep (uOf k) (vOf k)
    rw [← sample_inputs k, sample_target k] at h
    exact h
  have run := compile C.gates C.output hg inputs inputs.toFinset
    (fun u hu => .inr (.inr (List.mem_toFinset.mpr hu))) he
  have lift : ∀ {a b : ℕ}, a ≤ b → build basicOps target a inputs.toFinset →
      build basicOps target b inputs.toFinset := by
    intro a b h hr
    induction h with
    | refl => exact hr
    | step _ ih => exact Or.inl ih
  exact impossible (lift hsize run)

-- No build of 11 steps reaches the target from the vertex words: no vertex word is the target,
-- and the search fails below every state of the first step.
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem roots_ok :
    (rootsN (10 + 1) (inputs.map BitVec.toNat)).all (fun ws => !nisGoal ws) = true := by
  decide +kernel

-- A kid of the first step with a large search below it: its children, refuted one level down, in parts.
theorem dead_split (k : ℕ) (c : List ℕ) (h0 : nisGoal (isort c) = false)
    (h : (kidsL k (isort c)).all (fun w => !nopt k w) = true) : dead (k + 1) c = true := by
  have hany : (kidsL k (isort c)).any (nopt k) = false := by
    rw [List.any_eq_false]
    intro x hx
    have := List.all_eq_true.mp h x hx
    simpa using this
  rw [dead_eq, nopt_succ, h0, hany]
  rfl

theorem one_part {p : List ℕ → Bool} (l : List (List ℕ)) (i : ℕ) (c : List ℕ)
    (e : (l.drop i).take 1 = [c]) (h : p c = true) : ((l.drop i).take 1).all p = true := by
  rw [e]; simp [h]

theorem one_last {p : List ℕ → Bool} (l : List (List ℕ)) (i : ℕ) (c : List ℕ)
    (e : l.drop i = [c]) (h : p c = true) : (l.drop i).all p = true := by
  rw [e]; simp [h]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_0 :
    ((allKids 10 (inputs.map BitVec.toNat)).take 6).all (dead 10) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_1 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 6).take 3).all (dead 10) = true := by
  decide +kernel

def kc_2 : List ℕ := [bigNat_6, bigNat_12, bigNat_3, bigNat_4, bigNat_5, bigNat_7, bigNat_8, bigNat_9, bigNat_10, bigNat_11]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem kc_2_at : ((allKids 10 (inputs.map BitVec.toNat)).drop 9).take 1 = [kc_2] := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_2_0 :
    ((kidsL 9 (isort kc_2)).take 18).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_2_1 :
    (((kidsL 9 (isort kc_2)).drop 18).take 26).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_2_2 :
    (((kidsL 9 (isort kc_2)).drop 44).take 21).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_2_3 :
    ((kidsL 9 (isort kc_2)).drop 65).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem part_2_kids : (kidsL 9 (isort kc_2)).all (fun w => !nopt 9 w) = true :=
  all_first (fun w => !nopt 9 w) (kidsL 9 (isort kc_2)) 18 part_2_0 (all_next (fun w => !nopt 9 w) (kidsL 9 (isort kc_2)) 18 26 44 rfl part_2_1 (all_next (fun w => !nopt 9 w) (kidsL 9 (isort kc_2)) 44 21 65 rfl part_2_2 part_2_3))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_2 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 9).take 1).all (dead 10) = true :=
  one_part (allKids 10 (inputs.map BitVec.toNat)) 9 kc_2 kc_2_at
    (dead_split 9 kc_2 (by decide +kernel) part_2_kids)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_3 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 10).take 2).all (dead 10) = true := by
  decide +kernel

def kc_4 : List ℕ := [bigNat_7, bigNat_13, bigNat_3, bigNat_4, bigNat_5, bigNat_6, bigNat_8, bigNat_9, bigNat_10, bigNat_11]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem kc_4_at : ((allKids 10 (inputs.map BitVec.toNat)).drop 12).take 1 = [kc_4] := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_4_0 :
    ((kidsL 9 (isort kc_4)).take 22).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_4_1 :
    (((kidsL 9 (isort kc_4)).drop 22).take 28).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_4_2 :
    ((kidsL 9 (isort kc_4)).drop 50).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem part_4_kids : (kidsL 9 (isort kc_4)).all (fun w => !nopt 9 w) = true :=
  all_first (fun w => !nopt 9 w) (kidsL 9 (isort kc_4)) 22 part_4_0 (all_next (fun w => !nopt 9 w) (kidsL 9 (isort kc_4)) 22 28 50 rfl part_4_1 part_4_2)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_4 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 12).take 1).all (dead 10) = true :=
  one_part (allKids 10 (inputs.map BitVec.toNat)) 12 kc_4 kc_4_at
    (dead_split 9 kc_4 (by decide +kernel) part_4_kids)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_5 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 13).take 6).all (dead 10) = true := by
  decide +kernel

def kc_6 : List ℕ := [bigNat_3, bigNat_14, bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_8, bigNat_9, bigNat_11]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem kc_6_at : ((allKids 10 (inputs.map BitVec.toNat)).drop 19).take 1 = [kc_6] := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_6_0 :
    ((kidsL 9 (isort kc_6)).take 4).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_6_1 :
    (((kidsL 9 (isort kc_6)).drop 4).take 26).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_6_2 :
    (((kidsL 9 (isort kc_6)).drop 30).take 29).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_6_3 :
    (((kidsL 9 (isort kc_6)).drop 59).take 25).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_6_4 :
    (((kidsL 9 (isort kc_6)).drop 84).take 12).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_6_5 :
    ((kidsL 9 (isort kc_6)).drop 96).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem part_6_kids : (kidsL 9 (isort kc_6)).all (fun w => !nopt 9 w) = true :=
  all_first (fun w => !nopt 9 w) (kidsL 9 (isort kc_6)) 4 part_6_0 (all_next (fun w => !nopt 9 w) (kidsL 9 (isort kc_6)) 4 26 30 rfl part_6_1 (all_next (fun w => !nopt 9 w) (kidsL 9 (isort kc_6)) 30 29 59 rfl part_6_2 (all_next (fun w => !nopt 9 w) (kidsL 9 (isort kc_6)) 59 25 84 rfl part_6_3 (all_next (fun w => !nopt 9 w) (kidsL 9 (isort kc_6)) 84 12 96 rfl part_6_4 part_6_5))))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_6 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 19).take 1).all (dead 10) = true :=
  one_part (allKids 10 (inputs.map BitVec.toNat)) 19 kc_6 kc_6_at
    (dead_split 9 kc_6 (by decide +kernel) part_6_kids)

def kc_7 : List ℕ := [bigNat_2, bigNat_3, bigNat_14, bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_8, bigNat_9, bigNat_11]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem kc_7_at : ((allKids 10 (inputs.map BitVec.toNat)).drop 20).take 1 = [kc_7] := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_7_0 :
    ((kidsL 9 (isort kc_7)).take 38).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_7_1 :
    ((kidsL 9 (isort kc_7)).drop 38).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem part_7_kids : (kidsL 9 (isort kc_7)).all (fun w => !nopt 9 w) = true :=
  all_first (fun w => !nopt 9 w) (kidsL 9 (isort kc_7)) 38 part_7_0 part_7_1

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_7 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 20).take 1).all (dead 10) = true :=
  one_part (allKids 10 (inputs.map BitVec.toNat)) 20 kc_7 kc_7_at
    (dead_split 9 kc_7 (by decide +kernel) part_7_kids)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_8 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 21).take 2).all (dead 10) = true := by
  decide +kernel

def kc_9 : List ℕ := [0x3c00000000000003c0, bigNat_2, bigNat_3, bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_8, bigNat_9, bigNat_10]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem kc_9_at : ((allKids 10 (inputs.map BitVec.toNat)).drop 23).take 1 = [kc_9] := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_9_0 :
    ((kidsL 9 (isort kc_9)).take 17).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_9_1 :
    (((kidsL 9 (isort kc_9)).drop 17).take 18).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_9_2 :
    (((kidsL 9 (isort kc_9)).drop 35).take 18).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_9_3 :
    ((kidsL 9 (isort kc_9)).drop 53).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem part_9_kids : (kidsL 9 (isort kc_9)).all (fun w => !nopt 9 w) = true :=
  all_first (fun w => !nopt 9 w) (kidsL 9 (isort kc_9)) 17 part_9_0 (all_next (fun w => !nopt 9 w) (kidsL 9 (isort kc_9)) 17 18 35 rfl part_9_1 (all_next (fun w => !nopt 9 w) (kidsL 9 (isort kc_9)) 35 18 53 rfl part_9_2 part_9_3))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_9 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 23).take 1).all (dead 10) = true :=
  one_part (allKids 10 (inputs.map BitVec.toNat)) 23 kc_9 kc_9_at
    (dead_split 9 kc_9 (by decide +kernel) part_9_kids)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_10 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 24).take 6).all (dead 10) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_11 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 30).take 3).all (dead 10) = true := by
  decide +kernel

def kc_12 : List ℕ := [bigNat_6, bigNat_2, bigNat_15, bigNat_4, bigNat_5, bigNat_7, bigNat_8, bigNat_9, bigNat_10, bigNat_11]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem kc_12_at : ((allKids 10 (inputs.map BitVec.toNat)).drop 33).take 1 = [kc_12] := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_0 :
    ((kidsL 9 (isort kc_12)).take 17).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_1 :
    (((kidsL 9 (isort kc_12)).drop 17).take 27).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_2 :
    (((kidsL 9 (isort kc_12)).drop 44).take 21).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_3 :
    ((kidsL 9 (isort kc_12)).drop 65).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem part_12_kids : (kidsL 9 (isort kc_12)).all (fun w => !nopt 9 w) = true :=
  all_first (fun w => !nopt 9 w) (kidsL 9 (isort kc_12)) 17 part_12_0 (all_next (fun w => !nopt 9 w) (kidsL 9 (isort kc_12)) 17 27 44 rfl part_12_1 (all_next (fun w => !nopt 9 w) (kidsL 9 (isort kc_12)) 44 21 65 rfl part_12_2 part_12_3))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 33).take 1).all (dead 10) = true :=
  one_part (allKids 10 (inputs.map BitVec.toNat)) 33 kc_12 kc_12_at
    (dead_split 9 kc_12 (by decide +kernel) part_12_kids)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 34).take 2).all (dead 10) = true := by
  decide +kernel

def kc_14 : List ℕ := [bigNat_7, bigNat_2, bigNat_16, bigNat_4, bigNat_5, bigNat_6, bigNat_8, bigNat_9, bigNat_10, bigNat_11]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem kc_14_at : ((allKids 10 (inputs.map BitVec.toNat)).drop 36).take 1 = [kc_14] := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_14_0 :
    ((kidsL 9 (isort kc_14)).take 20).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_14_1 :
    (((kidsL 9 (isort kc_14)).drop 20).take 29).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_14_2 :
    ((kidsL 9 (isort kc_14)).drop 49).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem part_14_kids : (kidsL 9 (isort kc_14)).all (fun w => !nopt 9 w) = true :=
  all_first (fun w => !nopt 9 w) (kidsL 9 (isort kc_14)) 20 part_14_0 (all_next (fun w => !nopt 9 w) (kidsL 9 (isort kc_14)) 20 29 49 rfl part_14_1 part_14_2)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_14 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 36).take 1).all (dead 10) = true :=
  one_part (allKids 10 (inputs.map BitVec.toNat)) 36 kc_14 kc_14_at
    (dead_split 9 kc_14 (by decide +kernel) part_14_kids)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_15 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 37).take 5).all (dead 10) = true := by
  decide +kernel

def kc_16 : List ℕ := [bigNat_17, bigNat_2, bigNat_3, bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_8, bigNat_9, bigNat_11]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem kc_16_at : ((allKids 10 (inputs.map BitVec.toNat)).drop 42).take 1 = [kc_16] := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_16_0 :
    ((kidsL 9 (isort kc_16)).take 15).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_16_1 :
    (((kidsL 9 (isort kc_16)).drop 15).take 19).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_16_2 :
    (((kidsL 9 (isort kc_16)).drop 34).take 19).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_16_3 :
    ((kidsL 9 (isort kc_16)).drop 53).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem part_16_kids : (kidsL 9 (isort kc_16)).all (fun w => !nopt 9 w) = true :=
  all_first (fun w => !nopt 9 w) (kidsL 9 (isort kc_16)) 15 part_16_0 (all_next (fun w => !nopt 9 w) (kidsL 9 (isort kc_16)) 15 19 34 rfl part_16_1 (all_next (fun w => !nopt 9 w) (kidsL 9 (isort kc_16)) 34 19 53 rfl part_16_2 part_16_3))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_16 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 42).take 1).all (dead 10) = true :=
  one_part (allKids 10 (inputs.map BitVec.toNat)) 42 kc_16 kc_16_at
    (dead_split 9 kc_16 (by decide +kernel) part_16_kids)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_17 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 43).take 3).all (dead 10) = true := by
  decide +kernel

def kc_18 : List ℕ := [bigNat_2, bigNat_18, bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_8, bigNat_9, bigNat_10]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem kc_18_at : ((allKids 10 (inputs.map BitVec.toNat)).drop 46).take 1 = [kc_18] := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_18_0 :
    ((kidsL 9 (isort kc_18)).take 4).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_18_1 :
    (((kidsL 9 (isort kc_18)).drop 4).take 26).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_18_2 :
    (((kidsL 9 (isort kc_18)).drop 30).take 29).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_18_3 :
    (((kidsL 9 (isort kc_18)).drop 59).take 25).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_18_4 :
    (((kidsL 9 (isort kc_18)).drop 84).take 12).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_18_5 :
    ((kidsL 9 (isort kc_18)).drop 96).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem part_18_kids : (kidsL 9 (isort kc_18)).all (fun w => !nopt 9 w) = true :=
  all_first (fun w => !nopt 9 w) (kidsL 9 (isort kc_18)) 4 part_18_0 (all_next (fun w => !nopt 9 w) (kidsL 9 (isort kc_18)) 4 26 30 rfl part_18_1 (all_next (fun w => !nopt 9 w) (kidsL 9 (isort kc_18)) 30 29 59 rfl part_18_2 (all_next (fun w => !nopt 9 w) (kidsL 9 (isort kc_18)) 59 25 84 rfl part_18_3 (all_next (fun w => !nopt 9 w) (kidsL 9 (isort kc_18)) 84 12 96 rfl part_18_4 part_18_5))))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_18 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 46).take 1).all (dead 10) = true :=
  one_part (allKids 10 (inputs.map BitVec.toNat)) 46 kc_18 kc_18_at
    (dead_split 9 kc_18 (by decide +kernel) part_18_kids)

def kc_19 : List ℕ := [bigNat_2, bigNat_3, bigNat_18, bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_8, bigNat_9, bigNat_10]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem kc_19_at : ((allKids 10 (inputs.map BitVec.toNat)).drop 47).take 1 = [kc_19] := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_19_0 :
    ((kidsL 9 (isort kc_19)).take 38).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_19_1 :
    ((kidsL 9 (isort kc_19)).drop 38).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem part_19_kids : (kidsL 9 (isort kc_19)).all (fun w => !nopt 9 w) = true :=
  all_first (fun w => !nopt 9 w) (kidsL 9 (isort kc_19)) 38 part_19_0 part_19_1

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_19 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 47).take 1).all (dead 10) = true :=
  one_part (allKids 10 (inputs.map BitVec.toNat)) 47 kc_19 kc_19_at
    (dead_split 9 kc_19 (by decide +kernel) part_19_kids)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_20 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 48).take 5).all (dead 10) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_21 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 53).take 1).all (dead 10) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_22 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 54).take 2).all (dead 10) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_23 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 56).take 1).all (dead 10) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_24 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 57).take 2).all (dead 10) = true := by
  decide +kernel

def kc_25 : List ℕ := [bigNat_2, bigNat_3, bigNat_5, bigNat_6, bigNat_7, bigNat_9, bigNat_10, bigNat_11, bigNat_19]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem kc_25_at : ((allKids 10 (inputs.map BitVec.toNat)).drop 59).take 1 = [kc_25] := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_25_0 :
    ((kidsL 9 (isort kc_25)).take 4).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_25_1 :
    (((kidsL 9 (isort kc_25)).drop 4).take 28).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_25_2 :
    (((kidsL 9 (isort kc_25)).drop 32).take 16).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_25_3 :
    (((kidsL 9 (isort kc_25)).drop 48).take 17).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_25_4 :
    (((kidsL 9 (isort kc_25)).drop 65).take 24).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_25_5 :
    ((kidsL 9 (isort kc_25)).drop 89).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem part_25_kids : (kidsL 9 (isort kc_25)).all (fun w => !nopt 9 w) = true :=
  all_first (fun w => !nopt 9 w) (kidsL 9 (isort kc_25)) 4 part_25_0 (all_next (fun w => !nopt 9 w) (kidsL 9 (isort kc_25)) 4 28 32 rfl part_25_1 (all_next (fun w => !nopt 9 w) (kidsL 9 (isort kc_25)) 32 16 48 rfl part_25_2 (all_next (fun w => !nopt 9 w) (kidsL 9 (isort kc_25)) 48 17 65 rfl part_25_3 (all_next (fun w => !nopt 9 w) (kidsL 9 (isort kc_25)) 65 24 89 rfl part_25_4 part_25_5))))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_25 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 59).take 1).all (dead 10) = true :=
  one_part (allKids 10 (inputs.map BitVec.toNat)) 59 kc_25 kc_25_at
    (dead_split 9 kc_25 (by decide +kernel) part_25_kids)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_26 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 60).take 1).all (dead 10) = true := by
  decide +kernel

def kc_27 : List ℕ := [bigNat_8, bigNat_2, bigNat_3, bigNat_5, bigNat_6, bigNat_7, bigNat_9, bigNat_10, bigNat_11, bigNat_19]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem kc_27_at : ((allKids 10 (inputs.map BitVec.toNat)).drop 61).take 1 = [kc_27] := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_27_0 :
    ((kidsL 9 (isort kc_27)).take 37).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_27_1 :
    ((kidsL 9 (isort kc_27)).drop 37).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem part_27_kids : (kidsL 9 (isort kc_27)).all (fun w => !nopt 9 w) = true :=
  all_first (fun w => !nopt 9 w) (kidsL 9 (isort kc_27)) 37 part_27_0 part_27_1

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_27 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 61).take 1).all (dead 10) = true :=
  one_part (allKids 10 (inputs.map BitVec.toNat)) 61 kc_27 kc_27_at
    (dead_split 9 kc_27 (by decide +kernel) part_27_kids)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_28 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 62).take 1).all (dead 10) = true := by
  decide +kernel

def kc_29 : List ℕ := [bigNat_20, bigNat_9, bigNat_2, bigNat_3, bigNat_5, bigNat_6, bigNat_7, bigNat_8, bigNat_10, bigNat_11]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem kc_29_at : ((allKids 10 (inputs.map BitVec.toNat)).drop 63).take 1 = [kc_29] := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_29_0 :
    ((kidsL 9 (isort kc_29)).take 15).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_29_1 :
    (((kidsL 9 (isort kc_29)).drop 15).take 19).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_29_2 :
    (((kidsL 9 (isort kc_29)).drop 34).take 24).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_29_3 :
    ((kidsL 9 (isort kc_29)).drop 58).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem part_29_kids : (kidsL 9 (isort kc_29)).all (fun w => !nopt 9 w) = true :=
  all_first (fun w => !nopt 9 w) (kidsL 9 (isort kc_29)) 15 part_29_0 (all_next (fun w => !nopt 9 w) (kidsL 9 (isort kc_29)) 15 19 34 rfl part_29_1 (all_next (fun w => !nopt 9 w) (kidsL 9 (isort kc_29)) 34 24 58 rfl part_29_2 part_29_3))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_29 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 63).take 1).all (dead 10) = true :=
  one_part (allKids 10 (inputs.map BitVec.toNat)) 63 kc_29 kc_29_at
    (dead_split 9 kc_29 (by decide +kernel) part_29_kids)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_30 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 64).take 3).all (dead 10) = true := by
  decide +kernel

def kc_31 : List ℕ := [bigNat_2, bigNat_3, bigNat_5, bigNat_6, bigNat_7, bigNat_8, bigNat_9, bigNat_11, bigNat_21]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem kc_31_at : ((allKids 10 (inputs.map BitVec.toNat)).drop 67).take 1 = [kc_31] := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_31_0 :
    ((kidsL 9 (isort kc_31)).take 12).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_31_1 :
    (((kidsL 9 (isort kc_31)).drop 12).take 36).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_31_2 :
    (((kidsL 9 (isort kc_31)).drop 48).take 41).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_31_3 :
    ((kidsL 9 (isort kc_31)).drop 89).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem part_31_kids : (kidsL 9 (isort kc_31)).all (fun w => !nopt 9 w) = true :=
  all_first (fun w => !nopt 9 w) (kidsL 9 (isort kc_31)) 12 part_31_0 (all_next (fun w => !nopt 9 w) (kidsL 9 (isort kc_31)) 12 36 48 rfl part_31_1 (all_next (fun w => !nopt 9 w) (kidsL 9 (isort kc_31)) 48 41 89 rfl part_31_2 part_31_3))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_31 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 67).take 1).all (dead 10) = true :=
  one_part (allKids 10 (inputs.map BitVec.toNat)) 67 kc_31 kc_31_at
    (dead_split 9 kc_31 (by decide +kernel) part_31_kids)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_32 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 68).take 4).all (dead 10) = true := by
  decide +kernel

def kc_33 : List ℕ := [bigNat_2, bigNat_3, bigNat_5, bigNat_6, bigNat_7, bigNat_8, bigNat_9, bigNat_10, bigNat_22]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem kc_33_at : ((allKids 10 (inputs.map BitVec.toNat)).drop 72).take 1 = [kc_33] := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_33_0 :
    ((kidsL 9 (isort kc_33)).take 12).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_33_1 :
    (((kidsL 9 (isort kc_33)).drop 12).take 36).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_33_2 :
    (((kidsL 9 (isort kc_33)).drop 48).take 42).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_33_3 :
    ((kidsL 9 (isort kc_33)).drop 90).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem part_33_kids : (kidsL 9 (isort kc_33)).all (fun w => !nopt 9 w) = true :=
  all_first (fun w => !nopt 9 w) (kidsL 9 (isort kc_33)) 12 part_33_0 (all_next (fun w => !nopt 9 w) (kidsL 9 (isort kc_33)) 12 36 48 rfl part_33_1 (all_next (fun w => !nopt 9 w) (kidsL 9 (isort kc_33)) 48 42 90 rfl part_33_2 part_33_3))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_33 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 72).take 1).all (dead 10) = true :=
  one_part (allKids 10 (inputs.map BitVec.toNat)) 72 kc_33 kc_33_at
    (dead_split 9 kc_33 (by decide +kernel) part_33_kids)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_34 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 73).take 4).all (dead 10) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_35 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 77).take 1).all (dead 10) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_36 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 78).take 2).all (dead 10) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_37 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 80).take 1).all (dead 10) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_38 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 81).take 1).all (dead 10) = true := by
  decide +kernel

def kc_39 : List ℕ := [bigNat_23, bigNat_8, bigNat_2, bigNat_3, bigNat_4, bigNat_6, bigNat_7, bigNat_9, bigNat_10, bigNat_11]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem kc_39_at : ((allKids 10 (inputs.map BitVec.toNat)).drop 82).take 1 = [kc_39] := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_39_0 :
    ((kidsL 9 (isort kc_39)).take 13).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_39_1 :
    (((kidsL 9 (isort kc_39)).drop 13).take 18).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_39_2 :
    (((kidsL 9 (isort kc_39)).drop 31).take 23).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_39_3 :
    ((kidsL 9 (isort kc_39)).drop 54).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem part_39_kids : (kidsL 9 (isort kc_39)).all (fun w => !nopt 9 w) = true :=
  all_first (fun w => !nopt 9 w) (kidsL 9 (isort kc_39)) 13 part_39_0 (all_next (fun w => !nopt 9 w) (kidsL 9 (isort kc_39)) 13 18 31 rfl part_39_1 (all_next (fun w => !nopt 9 w) (kidsL 9 (isort kc_39)) 31 23 54 rfl part_39_2 part_39_3))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_39 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 82).take 1).all (dead 10) = true :=
  one_part (allKids 10 (inputs.map BitVec.toNat)) 82 kc_39 kc_39_at
    (dead_split 9 kc_39 (by decide +kernel) part_39_kids)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_40 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 83).take 3).all (dead 10) = true := by
  decide +kernel

def kc_41 : List ℕ := [bigNat_24, bigNat_2, bigNat_3, bigNat_4, bigNat_6, bigNat_7, bigNat_8, bigNat_10, bigNat_11]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem kc_41_at : ((allKids 10 (inputs.map BitVec.toNat)).drop 86).take 1 = [kc_41] := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_41_0 :
    ((kidsL 9 (isort kc_41)).take 4).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_41_1 :
    (((kidsL 9 (isort kc_41)).drop 4).take 26).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_41_2 :
    (((kidsL 9 (isort kc_41)).drop 30).take 29).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_41_3 :
    (((kidsL 9 (isort kc_41)).drop 59).take 15).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_41_4 :
    (((kidsL 9 (isort kc_41)).drop 74).take 18).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_41_5 :
    ((kidsL 9 (isort kc_41)).drop 92).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem part_41_kids : (kidsL 9 (isort kc_41)).all (fun w => !nopt 9 w) = true :=
  all_first (fun w => !nopt 9 w) (kidsL 9 (isort kc_41)) 4 part_41_0 (all_next (fun w => !nopt 9 w) (kidsL 9 (isort kc_41)) 4 26 30 rfl part_41_1 (all_next (fun w => !nopt 9 w) (kidsL 9 (isort kc_41)) 30 29 59 rfl part_41_2 (all_next (fun w => !nopt 9 w) (kidsL 9 (isort kc_41)) 59 15 74 rfl part_41_3 (all_next (fun w => !nopt 9 w) (kidsL 9 (isort kc_41)) 74 18 92 rfl part_41_4 part_41_5))))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_41 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 86).take 1).all (dead 10) = true :=
  one_part (allKids 10 (inputs.map BitVec.toNat)) 86 kc_41 kc_41_at
    (dead_split 9 kc_41 (by decide +kernel) part_41_kids)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_42 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 87).take 1).all (dead 10) = true := by
  decide +kernel

def kc_43 : List ℕ := [bigNat_9, bigNat_24, bigNat_2, bigNat_3, bigNat_4, bigNat_6, bigNat_7, bigNat_8, bigNat_10, bigNat_11]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem kc_43_at : ((allKids 10 (inputs.map BitVec.toNat)).drop 88).take 1 = [kc_43] := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_43_0 :
    ((kidsL 9 (isort kc_43)).take 41).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_43_1 :
    ((kidsL 9 (isort kc_43)).drop 41).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem part_43_kids : (kidsL 9 (isort kc_43)).all (fun w => !nopt 9 w) = true :=
  all_first (fun w => !nopt 9 w) (kidsL 9 (isort kc_43)) 41 part_43_0 part_43_1

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_43 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 88).take 1).all (dead 10) = true :=
  one_part (allKids 10 (inputs.map BitVec.toNat)) 88 kc_43 kc_43_at
    (dead_split 9 kc_43 (by decide +kernel) part_43_kids)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_44 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 89).take 2).all (dead 10) = true := by
  decide +kernel

def kc_45 : List ℕ := [bigNat_2, bigNat_3, bigNat_25, bigNat_4, bigNat_6, bigNat_7, bigNat_8, bigNat_9, bigNat_11]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem kc_45_at : ((allKids 10 (inputs.map BitVec.toNat)).drop 91).take 1 = [kc_45] := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_45_0 :
    ((kidsL 9 (isort kc_45)).take 12).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_45_1 :
    (((kidsL 9 (isort kc_45)).drop 12).take 38).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_45_2 :
    (((kidsL 9 (isort kc_45)).drop 50).take 48).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_45_3 :
    ((kidsL 9 (isort kc_45)).drop 98).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem part_45_kids : (kidsL 9 (isort kc_45)).all (fun w => !nopt 9 w) = true :=
  all_first (fun w => !nopt 9 w) (kidsL 9 (isort kc_45)) 12 part_45_0 (all_next (fun w => !nopt 9 w) (kidsL 9 (isort kc_45)) 12 38 50 rfl part_45_1 (all_next (fun w => !nopt 9 w) (kidsL 9 (isort kc_45)) 50 48 98 rfl part_45_2 part_45_3))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_45 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 91).take 1).all (dead 10) = true :=
  one_part (allKids 10 (inputs.map BitVec.toNat)) 91 kc_45 kc_45_at
    (dead_split 9 kc_45 (by decide +kernel) part_45_kids)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_46 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 92).take 4).all (dead 10) = true := by
  decide +kernel

def kc_47 : List ℕ := [bigNat_2, bigNat_3, bigNat_26, bigNat_4, bigNat_6, bigNat_7, bigNat_8, bigNat_9, bigNat_10]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem kc_47_at : ((allKids 10 (inputs.map BitVec.toNat)).drop 96).take 1 = [kc_47] := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_47_0 :
    ((kidsL 9 (isort kc_47)).take 11).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_47_1 :
    (((kidsL 9 (isort kc_47)).drop 11).take 39).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_47_2 :
    (((kidsL 9 (isort kc_47)).drop 50).take 46).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_47_3 :
    ((kidsL 9 (isort kc_47)).drop 96).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem part_47_kids : (kidsL 9 (isort kc_47)).all (fun w => !nopt 9 w) = true :=
  all_first (fun w => !nopt 9 w) (kidsL 9 (isort kc_47)) 11 part_47_0 (all_next (fun w => !nopt 9 w) (kidsL 9 (isort kc_47)) 11 39 50 rfl part_47_1 (all_next (fun w => !nopt 9 w) (kidsL 9 (isort kc_47)) 50 46 96 rfl part_47_2 part_47_3))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_47 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 96).take 1).all (dead 10) = true :=
  one_part (allKids 10 (inputs.map BitVec.toNat)) 96 kc_47 kc_47_at
    (dead_split 9 kc_47 (by decide +kernel) part_47_kids)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_48 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 97).take 4).all (dead 10) = true := by
  decide +kernel

def kc_49 : List ℕ := [bigNat_27, bigNat_2, bigNat_3, bigNat_4, bigNat_5, bigNat_8, bigNat_9, bigNat_10, bigNat_11]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem kc_49_at : ((allKids 10 (inputs.map BitVec.toNat)).drop 101).take 1 = [kc_49] := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_49_0 :
    ((kidsL 9 (isort kc_49)).take 4).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_49_1 :
    (((kidsL 9 (isort kc_49)).drop 4).take 4).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_49_2 :
    (((kidsL 9 (isort kc_49)).drop 8).take 5).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_49_3 :
    (((kidsL 9 (isort kc_49)).drop 13).take 6).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_49_4 :
    (((kidsL 9 (isort kc_49)).drop 19).take 6).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_49_5 :
    (((kidsL 9 (isort kc_49)).drop 25).take 6).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_49_6 :
    (((kidsL 9 (isort kc_49)).drop 31).take 13).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_49_7 :
    (((kidsL 9 (isort kc_49)).drop 44).take 10).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_49_8 :
    (((kidsL 9 (isort kc_49)).drop 54).take 6).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_49_9 :
    (((kidsL 9 (isort kc_49)).drop 60).take 16).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_49_10 :
    (((kidsL 9 (isort kc_49)).drop 76).take 7).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_49_11 :
    (((kidsL 9 (isort kc_49)).drop 83).take 4).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_49_12 :
    (((kidsL 9 (isort kc_49)).drop 87).take 6).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_49_13 :
    (((kidsL 9 (isort kc_49)).drop 93).take 4).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_49_14 :
    (((kidsL 9 (isort kc_49)).drop 97).take 5).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_49_15 :
    (((kidsL 9 (isort kc_49)).drop 102).take 10).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_49_16 :
    ((kidsL 9 (isort kc_49)).drop 112).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem part_49_kids : (kidsL 9 (isort kc_49)).all (fun w => !nopt 9 w) = true :=
  all_first (fun w => !nopt 9 w) (kidsL 9 (isort kc_49)) 4 part_49_0 (all_next (fun w => !nopt 9 w) (kidsL 9 (isort kc_49)) 4 4 8 rfl part_49_1 (all_next (fun w => !nopt 9 w) (kidsL 9 (isort kc_49)) 8 5 13 rfl part_49_2 (all_next (fun w => !nopt 9 w) (kidsL 9 (isort kc_49)) 13 6 19 rfl part_49_3 (all_next (fun w => !nopt 9 w) (kidsL 9 (isort kc_49)) 19 6 25 rfl part_49_4 (all_next (fun w => !nopt 9 w) (kidsL 9 (isort kc_49)) 25 6 31 rfl part_49_5 (all_next (fun w => !nopt 9 w) (kidsL 9 (isort kc_49)) 31 13 44 rfl part_49_6 (all_next (fun w => !nopt 9 w) (kidsL 9 (isort kc_49)) 44 10 54 rfl part_49_7 (all_next (fun w => !nopt 9 w) (kidsL 9 (isort kc_49)) 54 6 60 rfl part_49_8 (all_next (fun w => !nopt 9 w) (kidsL 9 (isort kc_49)) 60 16 76 rfl part_49_9 (all_next (fun w => !nopt 9 w) (kidsL 9 (isort kc_49)) 76 7 83 rfl part_49_10 (all_next (fun w => !nopt 9 w) (kidsL 9 (isort kc_49)) 83 4 87 rfl part_49_11 (all_next (fun w => !nopt 9 w) (kidsL 9 (isort kc_49)) 87 6 93 rfl part_49_12 (all_next (fun w => !nopt 9 w) (kidsL 9 (isort kc_49)) 93 4 97 rfl part_49_13 (all_next (fun w => !nopt 9 w) (kidsL 9 (isort kc_49)) 97 5 102 rfl part_49_14 (all_next (fun w => !nopt 9 w) (kidsL 9 (isort kc_49)) 102 10 112 rfl part_49_15 part_49_16)))))))))))))))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_49 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 101).take 1).all (dead 10) = true :=
  one_part (allKids 10 (inputs.map BitVec.toNat)) 101 kc_49 kc_49_at
    (dead_split 9 kc_49 (by decide +kernel) part_49_kids)

def kc_50 : List ℕ := [bigNat_6, bigNat_27, bigNat_2, bigNat_3, bigNat_4, bigNat_5, bigNat_8, bigNat_9, bigNat_10, bigNat_11]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem kc_50_at : ((allKids 10 (inputs.map BitVec.toNat)).drop 102).take 1 = [kc_50] := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_50_0 :
    ((kidsL 9 (isort kc_50)).take 20).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_50_1 :
    (((kidsL 9 (isort kc_50)).drop 20).take 21).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_50_2 :
    (((kidsL 9 (isort kc_50)).drop 41).take 15).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_50_3 :
    (((kidsL 9 (isort kc_50)).drop 56).take 14).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_50_4 :
    ((kidsL 9 (isort kc_50)).drop 70).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem part_50_kids : (kidsL 9 (isort kc_50)).all (fun w => !nopt 9 w) = true :=
  all_first (fun w => !nopt 9 w) (kidsL 9 (isort kc_50)) 20 part_50_0 (all_next (fun w => !nopt 9 w) (kidsL 9 (isort kc_50)) 20 21 41 rfl part_50_1 (all_next (fun w => !nopt 9 w) (kidsL 9 (isort kc_50)) 41 15 56 rfl part_50_2 (all_next (fun w => !nopt 9 w) (kidsL 9 (isort kc_50)) 56 14 70 rfl part_50_3 part_50_4)))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_50 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 102).take 1).all (dead 10) = true :=
  one_part (allKids 10 (inputs.map BitVec.toNat)) 102 kc_50 kc_50_at
    (dead_split 9 kc_50 (by decide +kernel) part_50_kids)

def kc_51 : List ℕ := [bigNat_7, bigNat_27, bigNat_2, bigNat_3, bigNat_4, bigNat_5, bigNat_8, bigNat_9, bigNat_10, bigNat_11]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem kc_51_at : ((allKids 10 (inputs.map BitVec.toNat)).drop 103).take 1 = [kc_51] := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_51_0 :
    ((kidsL 9 (isort kc_51)).take 20).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_51_1 :
    (((kidsL 9 (isort kc_51)).drop 20).take 21).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_51_2 :
    (((kidsL 9 (isort kc_51)).drop 41).take 15).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_51_3 :
    (((kidsL 9 (isort kc_51)).drop 56).take 14).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_51_4 :
    ((kidsL 9 (isort kc_51)).drop 70).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem part_51_kids : (kidsL 9 (isort kc_51)).all (fun w => !nopt 9 w) = true :=
  all_first (fun w => !nopt 9 w) (kidsL 9 (isort kc_51)) 20 part_51_0 (all_next (fun w => !nopt 9 w) (kidsL 9 (isort kc_51)) 20 21 41 rfl part_51_1 (all_next (fun w => !nopt 9 w) (kidsL 9 (isort kc_51)) 41 15 56 rfl part_51_2 (all_next (fun w => !nopt 9 w) (kidsL 9 (isort kc_51)) 56 14 70 rfl part_51_3 part_51_4)))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_51 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 103).take 1).all (dead 10) = true :=
  one_part (allKids 10 (inputs.map BitVec.toNat)) 103 kc_51 kc_51_at
    (dead_split 9 kc_51 (by decide +kernel) part_51_kids)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_52 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 104).take 2).all (dead 10) = true := by
  decide +kernel

def kc_53 : List ℕ := [bigNat_6, bigNat_28, bigNat_2, bigNat_3, bigNat_4, bigNat_5, bigNat_7, bigNat_9, bigNat_10, bigNat_11]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem kc_53_at : ((allKids 10 (inputs.map BitVec.toNat)).drop 106).take 1 = [kc_53] := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_53_0 :
    ((kidsL 9 (isort kc_53)).take 17).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_53_1 :
    (((kidsL 9 (isort kc_53)).drop 17).take 28).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_53_2 :
    (((kidsL 9 (isort kc_53)).drop 45).take 21).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_53_3 :
    ((kidsL 9 (isort kc_53)).drop 66).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem part_53_kids : (kidsL 9 (isort kc_53)).all (fun w => !nopt 9 w) = true :=
  all_first (fun w => !nopt 9 w) (kidsL 9 (isort kc_53)) 17 part_53_0 (all_next (fun w => !nopt 9 w) (kidsL 9 (isort kc_53)) 17 28 45 rfl part_53_1 (all_next (fun w => !nopt 9 w) (kidsL 9 (isort kc_53)) 45 21 66 rfl part_53_2 part_53_3))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_53 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 106).take 1).all (dead 10) = true :=
  one_part (allKids 10 (inputs.map BitVec.toNat)) 106 kc_53 kc_53_at
    (dead_split 9 kc_53 (by decide +kernel) part_53_kids)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_54 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 107).take 2).all (dead 10) = true := by
  decide +kernel

def kc_55 : List ℕ := [bigNat_6, bigNat_29, bigNat_2, bigNat_3, bigNat_4, bigNat_5, bigNat_7, bigNat_8, bigNat_10, bigNat_11]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem kc_55_at : ((allKids 10 (inputs.map BitVec.toNat)).drop 109).take 1 = [kc_55] := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_55_0 :
    ((kidsL 9 (isort kc_55)).take 19).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_55_1 :
    (((kidsL 9 (isort kc_55)).drop 19).take 26).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_55_2 :
    (((kidsL 9 (isort kc_55)).drop 45).take 21).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_55_3 :
    ((kidsL 9 (isort kc_55)).drop 66).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem part_55_kids : (kidsL 9 (isort kc_55)).all (fun w => !nopt 9 w) = true :=
  all_first (fun w => !nopt 9 w) (kidsL 9 (isort kc_55)) 19 part_55_0 (all_next (fun w => !nopt 9 w) (kidsL 9 (isort kc_55)) 19 26 45 rfl part_55_1 (all_next (fun w => !nopt 9 w) (kidsL 9 (isort kc_55)) 45 21 66 rfl part_55_2 part_55_3))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_55 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 109).take 1).all (dead 10) = true :=
  one_part (allKids 10 (inputs.map BitVec.toNat)) 109 kc_55 kc_55_at
    (dead_split 9 kc_55 (by decide +kernel) part_55_kids)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_56 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 110).take 2).all (dead 10) = true := by
  decide +kernel

def kc_57 : List ℕ := [bigNat_6, bigNat_2, bigNat_3, bigNat_30, bigNat_4, bigNat_5, bigNat_7, bigNat_8, bigNat_9, bigNat_11]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem kc_57_at : ((allKids 10 (inputs.map BitVec.toNat)).drop 112).take 1 = [kc_57] := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_57_0 :
    ((kidsL 9 (isort kc_57)).take 53).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_57_1 :
    ((kidsL 9 (isort kc_57)).drop 53).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem part_57_kids : (kidsL 9 (isort kc_57)).all (fun w => !nopt 9 w) = true :=
  all_first (fun w => !nopt 9 w) (kidsL 9 (isort kc_57)) 53 part_57_0 part_57_1

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_57 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 112).take 1).all (dead 10) = true :=
  one_part (allKids 10 (inputs.map BitVec.toNat)) 112 kc_57 kc_57_at
    (dead_split 9 kc_57 (by decide +kernel) part_57_kids)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_58 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 113).take 2).all (dead 10) = true := by
  decide +kernel

def kc_59 : List ℕ := [bigNat_6, bigNat_2, bigNat_3, bigNat_31, bigNat_4, bigNat_5, bigNat_7, bigNat_8, bigNat_9, bigNat_10]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem kc_59_at : ((allKids 10 (inputs.map BitVec.toNat)).drop 115).take 1 = [kc_59] := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_59_0 :
    ((kidsL 9 (isort kc_59)).take 53).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_59_1 :
    ((kidsL 9 (isort kc_59)).drop 53).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem part_59_kids : (kidsL 9 (isort kc_59)).all (fun w => !nopt 9 w) = true :=
  all_first (fun w => !nopt 9 w) (kidsL 9 (isort kc_59)) 53 part_59_0 part_59_1

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_59 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 115).take 1).all (dead 10) = true :=
  one_part (allKids 10 (inputs.map BitVec.toNat)) 115 kc_59 kc_59_at
    (dead_split 9 kc_59 (by decide +kernel) part_59_kids)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_60 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 116).take 2).all (dead 10) = true := by
  decide +kernel

def kc_61 : List ℕ := [bigNat_7, bigNat_32, bigNat_2, bigNat_3, bigNat_4, bigNat_5, bigNat_6, bigNat_9, bigNat_10, bigNat_11]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem kc_61_at : ((allKids 10 (inputs.map BitVec.toNat)).drop 118).take 1 = [kc_61] := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_61_0 :
    ((kidsL 9 (isort kc_61)).take 22).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_61_1 :
    (((kidsL 9 (isort kc_61)).drop 22).take 28).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_61_2 :
    ((kidsL 9 (isort kc_61)).drop 50).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem part_61_kids : (kidsL 9 (isort kc_61)).all (fun w => !nopt 9 w) = true :=
  all_first (fun w => !nopt 9 w) (kidsL 9 (isort kc_61)) 22 part_61_0 (all_next (fun w => !nopt 9 w) (kidsL 9 (isort kc_61)) 22 28 50 rfl part_61_1 part_61_2)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_61 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 118).take 1).all (dead 10) = true :=
  one_part (allKids 10 (inputs.map BitVec.toNat)) 118 kc_61 kc_61_at
    (dead_split 9 kc_61 (by decide +kernel) part_61_kids)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_62 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 119).take 2).all (dead 10) = true := by
  decide +kernel

def kc_63 : List ℕ := [bigNat_7, bigNat_33, bigNat_2, bigNat_3, bigNat_4, bigNat_5, bigNat_6, bigNat_8, bigNat_10, bigNat_11]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem kc_63_at : ((allKids 10 (inputs.map BitVec.toNat)).drop 121).take 1 = [kc_63] := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_63_0 :
    ((kidsL 9 (isort kc_63)).take 21).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_63_1 :
    (((kidsL 9 (isort kc_63)).drop 21).take 26).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_63_2 :
    ((kidsL 9 (isort kc_63)).drop 47).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem part_63_kids : (kidsL 9 (isort kc_63)).all (fun w => !nopt 9 w) = true :=
  all_first (fun w => !nopt 9 w) (kidsL 9 (isort kc_63)) 21 part_63_0 (all_next (fun w => !nopt 9 w) (kidsL 9 (isort kc_63)) 21 26 47 rfl part_63_1 part_63_2)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_63 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 121).take 1).all (dead 10) = true :=
  one_part (allKids 10 (inputs.map BitVec.toNat)) 121 kc_63 kc_63_at
    (dead_split 9 kc_63 (by decide +kernel) part_63_kids)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_64 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 122).take 2).all (dead 10) = true := by
  decide +kernel

def kc_65 : List ℕ := [bigNat_7, bigNat_2, bigNat_3, bigNat_34, bigNat_4, bigNat_5, bigNat_6, bigNat_8, bigNat_9, bigNat_11]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem kc_65_at : ((allKids 10 (inputs.map BitVec.toNat)).drop 124).take 1 = [kc_65] := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_65_0 :
    ((kidsL 9 (isort kc_65)).take 53).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_65_1 :
    ((kidsL 9 (isort kc_65)).drop 53).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem part_65_kids : (kidsL 9 (isort kc_65)).all (fun w => !nopt 9 w) = true :=
  all_first (fun w => !nopt 9 w) (kidsL 9 (isort kc_65)) 53 part_65_0 part_65_1

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_65 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 124).take 1).all (dead 10) = true :=
  one_part (allKids 10 (inputs.map BitVec.toNat)) 124 kc_65 kc_65_at
    (dead_split 9 kc_65 (by decide +kernel) part_65_kids)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_66 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 125).take 2).all (dead 10) = true := by
  decide +kernel

def kc_67 : List ℕ := [bigNat_7, bigNat_2, bigNat_3, bigNat_35, bigNat_4, bigNat_5, bigNat_6, bigNat_8, bigNat_9, bigNat_10]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem kc_67_at : ((allKids 10 (inputs.map BitVec.toNat)).drop 127).take 1 = [kc_67] := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_67_0 :
    ((kidsL 9 (isort kc_67)).take 53).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_67_1 :
    ((kidsL 9 (isort kc_67)).drop 53).all (fun w => !nopt 9 w) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem part_67_kids : (kidsL 9 (isort kc_67)).all (fun w => !nopt 9 w) = true :=
  all_first (fun w => !nopt 9 w) (kidsL 9 (isort kc_67)) 53 part_67_0 part_67_1

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_67 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 127).take 1).all (dead 10) = true :=
  one_part (allKids 10 (inputs.map BitVec.toNat)) 127 kc_67 kc_67_at
    (dead_split 9 kc_67 (by decide +kernel) part_67_kids)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_68 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 128).take 7).all (dead 10) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_69 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 135).take 3).all (dead 10) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_70 :
    (((allKids 10 (inputs.map BitVec.toNat)).drop 138).take 3).all (dead 10) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_71 :
    ((allKids 10 (inputs.map BitVec.toNat)).drop 141).all (dead 10) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem kids_ok : (allKids 10 (inputs.map BitVec.toNat)).all (dead 10) = true :=
  all_first (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 6 part_0 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 6 3 9 rfl part_1 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 9 1 10 rfl part_2 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 10 2 12 rfl part_3 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 12 1 13 rfl part_4 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 13 6 19 rfl part_5 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 19 1 20 rfl part_6 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 20 1 21 rfl part_7 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 21 2 23 rfl part_8 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 23 1 24 rfl part_9 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 24 6 30 rfl part_10 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 30 3 33 rfl part_11 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 33 1 34 rfl part_12 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 34 2 36 rfl part_13 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 36 1 37 rfl part_14 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 37 5 42 rfl part_15 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 42 1 43 rfl part_16 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 43 3 46 rfl part_17 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 46 1 47 rfl part_18 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 47 1 48 rfl part_19 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 48 5 53 rfl part_20 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 53 1 54 rfl part_21 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 54 2 56 rfl part_22 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 56 1 57 rfl part_23 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 57 2 59 rfl part_24 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 59 1 60 rfl part_25 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 60 1 61 rfl part_26 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 61 1 62 rfl part_27 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 62 1 63 rfl part_28 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 63 1 64 rfl part_29 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 64 3 67 rfl part_30 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 67 1 68 rfl part_31 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 68 4 72 rfl part_32 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 72 1 73 rfl part_33 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 73 4 77 rfl part_34 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 77 1 78 rfl part_35 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 78 2 80 rfl part_36 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 80 1 81 rfl part_37 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 81 1 82 rfl part_38 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 82 1 83 rfl part_39 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 83 3 86 rfl part_40 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 86 1 87 rfl part_41 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 87 1 88 rfl part_42 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 88 1 89 rfl part_43 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 89 2 91 rfl part_44 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 91 1 92 rfl part_45 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 92 4 96 rfl part_46 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 96 1 97 rfl part_47 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 97 4 101 rfl part_48 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 101 1 102 rfl part_49 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 102 1 103 rfl part_50 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 103 1 104 rfl part_51 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 104 2 106 rfl part_52 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 106 1 107 rfl part_53 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 107 2 109 rfl part_54 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 109 1 110 rfl part_55 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 110 2 112 rfl part_56 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 112 1 113 rfl part_57 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 113 2 115 rfl part_58 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 115 1 116 rfl part_59 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 116 2 118 rfl part_60 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 118 1 119 rfl part_61 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 119 2 121 rfl part_62 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 121 1 122 rfl part_63 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 122 2 124 rfl part_64 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 124 1 125 rfl part_65 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 125 2 127 rfl part_66 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 127 1 128 rfl part_67 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 128 7 135 rfl part_68 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 135 3 138 rfl part_69 (all_next (dead 10) (allKids 10 (inputs.map BitVec.toNat)) 138 3 141 rfl part_70 part_71))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem main : ¬ PEqualNP.Represents.RepSizeAtMost graph 11 :=
  no_rep 11 (refute 10 inputs (by decide) roots_ok kids_ok target rfl)

end PEqualNP.Outside.L_meta_60833

theorem PEqualNP.Outside.L_meta_60833 : ¬ (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (1882095 : ℕ).testBit (6 * u.val + v.val)) 11) :=
  PEqualNP.Outside.L_meta_60833.main
