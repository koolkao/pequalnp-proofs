import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_115669

private def triv : List ℕ := [0, 0xFFFF, 0xAAAA, 0xCCCC, 0xF0F0, 0xFF00]
private def pool (S : List ℕ) : List ℕ := S ++ triv
private def cpl (a : ℕ) : ℕ := Nat.xor 0xFFFF a
private theorem land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
private theorem lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
private theorem cpl_eq (a : ℕ) : cpl a = 0xFFFF ^^^ a := rfl
private def pairOps (g : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: l => Nat.land g a :: Nat.lor g a :: pairOps g l
private def allPairs : List ℕ → List ℕ
  | [] => []
  | a :: l => pairOps a l ++ allPairs l
private def succM (S : List ℕ) : List ℕ := allPairs (pool S)
private def succN (S : List ℕ) : List ℕ := (pool S).map cpl

private def mem (t : ℕ) : List ℕ → Bool
  | [] => false
  | x :: l => Nat.beq x t || mem t l

private theorem mem_iff {t : ℕ} {l : List ℕ} : mem t l = true ↔ t ∈ l := by
  induction l with
  | nil => simp [mem]
  | cons x l ih =>
    show (Nat.beq x t || mem t l) = true ↔ _
    rw [Bool.or_eq_true, ih, List.mem_cons]
    refine or_congr_left ⟨fun h => (Nat.eq_of_beq_eq_true h).symm, fun h => ?_⟩
    rw [h]
    exact Nat.beq_refl x

private theorem mem_false {t : ℕ} {l : List ℕ} (h : (!mem t l) = true) : mem t l = false := by
  simpa using h

private theorem mem_pairOps {g h : ℕ} {l : List ℕ} :
    h ∈ pairOps g l ↔ ∃ a ∈ l, h = g &&& a ∨ h = g ||| a := by
  induction l with
  | nil => simp [pairOps]
  | cons x l ih => simp [pairOps, ih, or_assoc]

private theorem mem_allPairs {h : ℕ} {l : List ℕ} (hh : h ∈ allPairs l) :
    ∃ a ∈ l, ∃ c ∈ l, h = a &&& c ∨ h = a ||| c := by
  induction l with
  | nil => simp [allPairs] at hh
  | cons x l ih =>
    simp only [allPairs, List.mem_append] at hh
    rcases hh with hh | hh
    · obtain ⟨a, ha, h1⟩ := mem_pairOps.1 hh
      exact ⟨x, List.mem_cons_self, a, List.mem_cons_of_mem _ ha, h1⟩
    · obtain ⟨a, ha, c, hc, h1⟩ := ih hh
      exact ⟨a, List.mem_cons_of_mem _ ha, c, List.mem_cons_of_mem _ hc, h1⟩

private theorem op_mem {l : List ℕ} {a c : ℕ} (ha : a ∈ l) (hc : c ∈ l) :
    ((a &&& c) ∈ allPairs l ∨ (a &&& c) ∈ l) ∧ ((a ||| c) ∈ allPairs l ∨ (a ||| c) ∈ l) := by
  induction l with
  | nil => simp at ha
  | cons x l ih =>
    simp only [allPairs, List.mem_append]
    rcases List.mem_cons.1 ha with ha' | ha' <;> rcases List.mem_cons.1 hc with hc' | hc'
    · subst ha'; subst hc'
      simp
    · subst ha'
      exact ⟨Or.inl (Or.inl (mem_pairOps.2 ⟨c, hc', Or.inl rfl⟩)),
        Or.inl (Or.inl (mem_pairOps.2 ⟨c, hc', Or.inr rfl⟩))⟩
    · subst hc'
      exact ⟨Or.inl (Or.inl (mem_pairOps.2 ⟨a, ha', Or.inl (Nat.and_comm _ _)⟩)),
        Or.inl (Or.inl (mem_pairOps.2 ⟨a, ha', Or.inr (Nat.or_comm _ _)⟩))⟩
    · obtain ⟨h1, h2⟩ := ih ha' hc'
      exact ⟨h1.elim (fun h => Or.inl (Or.inr h)) (fun h => Or.inr (List.mem_cons_of_mem _ h)),
        h2.elim (fun h => Or.inl (Or.inr h)) (fun h => Or.inr (List.mem_cons_of_mem _ h))⟩

private def ofB : List Bool → ℕ
  | [] => 0
  | b :: l => Nat.bit b (ofB l)

private theorem testBit_ofB (l : List Bool) (i : ℕ) : (ofB l).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil => simp [ofB]
  | cons b l ih =>
    cases i with
    | zero => simp [ofB]
    | succ i => simp [ofB, Nat.testBit_bit_succ, ih]

private theorem ofB_lt (l : List Bool) : ofB l < 2 ^ l.length := by
  induction l with
  | nil => simp [ofB]
  | cons b l ih =>
    simp only [ofB, List.length_cons, pow_succ]
    cases b <;> simp [Nat.bit] <;> omega

private def permM (p : List ℕ) (m : ℕ) : ℕ := ofB (p.map m.testBit)

private theorem testBit_permM (p : List ℕ) (m i : ℕ) :
    (permM p m).testBit i = (p[i]?.map m.testBit).getD false := by
  simp [permM, testBit_ofB, List.getD_eq_getElem?_getD]

private theorem perm_and (p : List ℕ) (a c : ℕ) : permM p (a &&& c) = permM p a &&& permM p c := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, testBit_permM, testBit_permM, testBit_permM]
  cases p[i]? <;> simp [Nat.testBit_and]

private theorem perm_or (p : List ℕ) (a c : ℕ) : permM p (a ||| c) = permM p a ||| permM p c := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, testBit_permM, testBit_permM, testBit_permM]
  cases p[i]? <;> simp [Nat.testBit_or]

private theorem tF (i : ℕ) : (0xFFFF : ℕ).testBit i = decide (i < 16) := by
  have h : (0xFFFF : ℕ) = 2 ^ 16 - 1 := by norm_num
  rw [h, Nat.testBit_two_pow_sub_one]

private theorem perm_cpl (p : List ℕ) (h1 : p.length = 16) (h2 : ∀ j ∈ p, j < 16) (a : ℕ) :
    permM p (cpl a) = cpl (permM p a) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [cpl_eq, cpl_eq]
  rw [Nat.testBit_xor, testBit_permM, testBit_permM, tF]
  rcases hp : p[i]? with _ | j
  · have h3 : 16 ≤ i := by
      have h4 := List.getElem?_eq_none_iff.1 hp
      omega
    have h5 : ¬ i < 16 := by omega
    simp [h5]
  · have hj := h2 j (List.mem_of_getElem? hp)
    have hi : i < 16 := by
      have h4 := (List.getElem?_eq_some_iff.1 hp).1
      omega
    simp [Nat.testBit_xor, tF, hj, hi]

private def permF : List ℕ → ℕ → ℕ
  | [], _ => 0
  | j :: l, m => Nat.add (Nat.mod (Nat.shiftRight m j) 2) (Nat.mul 2 (permF l m))

private theorem permF_eq (p : List ℕ) (m : ℕ) : permF p m = permM p m := by
  induction p with
  | nil => rfl
  | cons j l ih =>
    show (m >>> j) % 2 + 2 * permF l m = Nat.bit (m.testBit j) (ofB (l.map m.testBit))
    rw [ih, Nat.bit_val, Nat.toNat_testBit, Nat.shiftRight_eq_div_pow]
    show _ = 2 * permM l m + _
    omega

private def lvc : List ℕ := [262147, 263170, 278530, 279555, 279617, 327682, 328707, 328961, 344067, 345093, 345155, 345347, 345410, 348161, 349187, 349250, 349442, 349507, 393218, 394243, 394753, 409603, 410629, 410691, 411139, 411202, 417793, 418819, 418882, 419330, 419395, 458755, 459781, 460035, 460291, 460546, 475141, 476167, 476229, 476421, 476485, 476677, 476741, 476933, 476996, 479235, 480261, 480325, 480517, 480582, 480595, 480771, 480836, 481028, 481093, 481106, 483331, 484357, 484421, 484611, 484676, 484869, 484934, 484963, 485124, 485189, 485218, 487426, 488453, 488516, 488708, 488773, 488786, 488964, 489029, 489058, 489219, 489285, 489299, 489315, 489329, 491521, 492547, 492802, 493058, 493315, 507907, 508933, 508995, 509189, 509252, 509445, 509508, 509702, 509765, 509827, 509890, 512002, 513029, 513092, 513284, 513349, 513362, 513540, 513603, 513797, 513861, 513875, 513922, 513987, 514001, 516098, 517125, 517188, 517380, 517443, 517636, 517701, 517730, 517893, 517957, 517987, 518018, 518083, 518113, 520195, 521222, 521285, 521477, 521541, 521555, 521733, 521797, 521827, 521989, 522055, 522069, 522085, 522099, 522115, 522181, 522195, 522211, 522226, 523267, 523330, 523522, 523587, 523601, 523778, 523843, 523873, 524035, 524101, 524115, 524131, 524146, 524161, 524227, 524242, 524258, 524275]

private theorem triv_chk : triv.all (fun t => [0, 1, 2, 3, 4, 5, 6, 7].all (fun m => !mem (t * 8 + m) lvc)) = true := by
  decide +kernel

private def perms : List (List ℕ) := [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
  [0, 1, 2, 3, 8, 9, 10, 11, 4, 5, 6, 7, 12, 13, 14, 15],
  [0, 1, 4, 5, 2, 3, 6, 7, 8, 9, 12, 13, 10, 11, 14, 15],
  [0, 1, 4, 5, 8, 9, 12, 13, 2, 3, 6, 7, 10, 11, 14, 15],
  [0, 1, 8, 9, 2, 3, 10, 11, 4, 5, 12, 13, 6, 7, 14, 15],
  [0, 1, 8, 9, 4, 5, 12, 13, 2, 3, 10, 11, 6, 7, 14, 15],
  [0, 2, 1, 3, 4, 6, 5, 7, 8, 10, 9, 11, 12, 14, 13, 15],
  [0, 2, 1, 3, 8, 10, 9, 11, 4, 6, 5, 7, 12, 14, 13, 15],
  [0, 2, 4, 6, 1, 3, 5, 7, 8, 10, 12, 14, 9, 11, 13, 15],
  [0, 2, 4, 6, 8, 10, 12, 14, 1, 3, 5, 7, 9, 11, 13, 15],
  [0, 2, 8, 10, 1, 3, 9, 11, 4, 6, 12, 14, 5, 7, 13, 15],
  [0, 2, 8, 10, 4, 6, 12, 14, 1, 3, 9, 11, 5, 7, 13, 15],
  [0, 4, 1, 5, 2, 6, 3, 7, 8, 12, 9, 13, 10, 14, 11, 15],
  [0, 4, 1, 5, 8, 12, 9, 13, 2, 6, 3, 7, 10, 14, 11, 15],
  [0, 4, 2, 6, 1, 5, 3, 7, 8, 12, 10, 14, 9, 13, 11, 15],
  [0, 4, 2, 6, 8, 12, 10, 14, 1, 5, 3, 7, 9, 13, 11, 15],
  [0, 4, 8, 12, 1, 5, 9, 13, 2, 6, 10, 14, 3, 7, 11, 15],
  [0, 4, 8, 12, 2, 6, 10, 14, 1, 5, 9, 13, 3, 7, 11, 15],
  [0, 8, 1, 9, 2, 10, 3, 11, 4, 12, 5, 13, 6, 14, 7, 15],
  [0, 8, 1, 9, 4, 12, 5, 13, 2, 10, 3, 11, 6, 14, 7, 15],
  [0, 8, 2, 10, 1, 9, 3, 11, 4, 12, 6, 14, 5, 13, 7, 15],
  [0, 8, 2, 10, 4, 12, 6, 14, 1, 9, 3, 11, 5, 13, 7, 15],
  [0, 8, 4, 12, 1, 9, 5, 13, 2, 10, 6, 14, 3, 11, 7, 15],
  [0, 8, 4, 12, 2, 10, 6, 14, 1, 9, 5, 13, 3, 11, 7, 15]]

private def Ok (d t : ℕ) : Prop := ∀ m, m < 8 → mem (t * 8 + m) lvc = true → m ≤ d

private theorem Ok_mono {d d' t : ℕ} (h : d ≤ d') (ho : Ok d t) : Ok d' t :=
  fun m hm hmem => (ho m hm hmem).trans h

private def Safe : ℕ → ℕ → Bool → List ℕ → Prop
  | 0, d, _, S => ∀ t ∈ S, Ok d t
  | k + 1, d, b, S => (∀ t ∈ S, Ok d t) ∧ (∀ g ∈ succM S, Safe k (d + 1) b (g :: S)) ∧
      (b = false → ∀ g ∈ succN S, Safe k (d + 1) true (g :: S))

private theorem Safe_ok : ∀ {k d : ℕ} {b : Bool} {S : List ℕ}, Safe k d b S → ∀ t ∈ S, Ok d t
  | 0, _, _, _, h => h
  | _ + 1, _, _, _, h => h.1

private def good (p : List ℕ) : Bool :=
  Nat.beq p.length 16 && p.all (fun j => Nat.blt j 16) && triv.all (fun t => mem (permF p t) triv) &&
    lvc.all (fun c => mem (permF p (c / 8) * 8 + c % 8) lvc)

private theorem triv_ok {d t : ℕ} (ht : t ∈ triv) : Ok d t := by
  intro m hm hmem
  have h1 := List.all_eq_true.1 triv_chk t ht
  have h2 : m ∈ [0, 1, 2, 3, 4, 5, 6, 7] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  have h3 := List.all_eq_true.1 h1 m h2
  rw [hmem] at h3
  exact absurd h3 (by decide)

private theorem good_spec {p : List ℕ} (h : good p = true) :
    p.length = 16 ∧ (∀ j ∈ p, j < 16) ∧ (∀ t ∈ triv, permM p t ∈ triv) ∧
      ∀ d t, Ok d (permM p t) → Ok d t := by
  simp only [good, Bool.and_eq_true, permF_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨Nat.eq_of_beq_eq_true h1, ?_, ?_, ?_⟩
  · intro j hj
    have h5 := List.all_eq_true.1 h2 j hj
    exact Eq.mp Nat.blt_eq h5
  · intro t ht
    exact mem_iff.1 (List.all_eq_true.1 h3 t ht)
  · intro d t ho m hm hmem
    apply ho m hm
    have h5 := List.all_eq_true.1 h4 (t * 8 + m) (mem_iff.1 hmem)
    have e1 : (t * 8 + m) / 8 = t := by omega
    have e2 : (t * 8 + m) % 8 = m := by omega
    rw [e1, e2] at h5
    exact h5

set_option maxRecDepth 100000 in
private theorem perms_good : perms.all good = true := by
  decide +kernel

private theorem transport (p : List ℕ) (hp : good p = true) :
    ∀ (k' k d d' : ℕ) (b b' : Bool) (S T : List ℕ), k' ≤ k → d ≤ d' → (b = true → b' = true) →
      (∀ a ∈ S, permM p a ∈ pool T) → Safe k d b T → Safe k' d' b' S := by
  obtain ⟨hlen, hlt, htriv, hok⟩ := good_spec hp
  have hall : ∀ (d d' : ℕ) (S T : List ℕ), d ≤ d' → (∀ a ∈ S, permM p a ∈ pool T) →
      (∀ t ∈ T, Ok d t) → ∀ a ∈ S, Ok d' a := by
    intro d d' S T hd hcov hT a ha
    apply hok
    rcases List.mem_append.1 (hcov a ha) with h | h
    · exact Ok_mono hd (hT _ h)
    · exact triv_ok h
  have hpool : ∀ (S T : List ℕ), (∀ a ∈ S, permM p a ∈ pool T) → ∀ a ∈ pool S, permM p a ∈ pool T := by
    intro S T hcov a ha
    rcases List.mem_append.1 ha with h | h
    · exact hcov a h
    · exact List.mem_append_right _ (htriv a h)
  intro k'
  induction k' with
  | zero =>
    intro k d d' b b' S T _ hd _ hcov hs
    exact hall d d' S T hd hcov (Safe_ok hs)
  | succ n ih =>
    intro k d d' b b' S T hk hd hb hcov hs
    obtain ⟨k0, rfl⟩ : ∃ k0, k = k0 + 1 := ⟨k - 1, by omega⟩
    obtain ⟨hT, hM, hN⟩ := hs
    refine ⟨hall d d' S T hd hcov hT, ?_, ?_⟩
    · intro g hg
      obtain ⟨a, ha, c, hc, hgc⟩ := mem_allPairs hg
      have ha' := hpool S T hcov a ha
      have hc' := hpool S T hcov c hc
      have hop := op_mem ha' hc'
      have hmem : permM p g ∈ allPairs (pool T) ∨ permM p g ∈ pool T := by
        rcases hgc with rfl | rfl
        · rw [perm_and]
          exact hop.1
        · rw [perm_or]
          exact hop.2
      rcases hmem with h | h
      · refine ih k0 (d + 1) (d' + 1) b b' (g :: S) (permM p g :: T) (by omega) (by omega) hb ?_ (hM _ h)
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hcov x hx)
      · refine ih (k0 + 1) d (d' + 1) b b' (g :: S) T (by omega) (by omega) hb ?_ ⟨hT, hM, hN⟩
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact h
        · exact hcov x hx
    · intro hb' g hg
      have hbf : b = false := by
        cases b
        · rfl
        · rw [hb rfl] at hb'
          exact absurd hb' (by decide)
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hg
      have ha' := hpool S T hcov a ha
      have h : permM p (cpl a) ∈ succN T := by
        rw [perm_cpl p hlen hlt]
        exact List.mem_map.2 ⟨_, ha', rfl⟩
      refine ih k0 (d + 1) (d' + 1) true true (cpl a :: S) (permM p (cpl a) :: T) (by omega) (by omega)
        (fun h => h) ?_ (hN hbf _ h)
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hcov x hx)

private def chkSucc (f : ℕ → ℕ → Bool) : List ℕ → ℕ → Bool
  | [], _ => true
  | g :: l, w => f g (w % 65536) && chkSucc f l (w / 65536)

private theorem chkSucc_spec {f : ℕ → ℕ → Bool} : ∀ {l : List ℕ} {w : ℕ}, chkSucc f l w = true →
    ∀ g ∈ l, ∃ c, f g c = true
  | [], _, _, g, hg => by simp at hg
  | x :: l, w, h, g, hg => by
    simp only [chkSucc, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hg with rfl | hg
    · exact ⟨_, h.1⟩
    · exact chkSucc_spec h.2 g hg

private def cov (next : List (List (List ℕ × Bool))) (L : List ℕ) (b' : Bool) (c : ℕ) : Bool :=
  match perms[c % 32]? with
  | none => false
  | some p =>
    match next[c / 4096]? with
    | none => false
    | some ch =>
      match ch[(c / 32) % 128]? with
      | none => false
      | some R => (!R.2 || b') && L.all (fun a => mem (permF p a) (pool R.1))

private theorem cov_sound {k d : ℕ} {next : List (List (List ℕ × Bool))} {L : List ℕ} {b' : Bool} {c : ℕ}
    (hnext : ∀ ch ∈ next, ∀ R ∈ ch, Safe k (d + 1) R.2 R.1)
    (h : cov next L b' c = true) : Safe k (d + 1) b' L := by
  unfold cov at h
  split at h
  · exact absurd h (by decide)
  · rename_i p hp
    split at h
    · exact absurd h (by decide)
    · rename_i ch hch
      split at h
      · exact absurd h (by decide)
      · rename_i R he
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', permF_eq] at h
        have hpg : good p = true := List.all_eq_true.1 perms_good p (List.mem_of_getElem? hp)
        refine transport p hpg k k (d + 1) (d + 1) R.2 b' L R.1 le_rfl le_rfl ?_ ?_
          (hnext ch (List.mem_of_getElem? hch) R (List.mem_of_getElem? he))
        · intro hb
          rcases h.1 with h1 | h1
          · rw [hb] at h1
            exact absurd h1 (by decide)
          · exact h1
        · intro a ha
          exact mem_iff.1 (List.all_eq_true.1 h.2 a ha)

private def chkA (bad : List ℕ) (next : List (List (List ℕ × Bool))) (r : (List ℕ × Bool) × ℕ × ℕ) : Bool :=
  r.1.1.all (fun t => !mem t bad) &&
    chkSucc (fun g c => cov next (g :: r.1.1) r.1.2 c) (succM r.1.1) r.2.1 &&
    (r.1.2 || chkSucc (fun g c => cov next (g :: r.1.1) true c) (succN r.1.1) r.2.2)

private theorem stepA (k d : ℕ) (bad : List ℕ) (next : List (List (List ℕ × Bool)))
    (A : List ((List ℕ × Bool) × ℕ × ℕ))
    (hbad : ∀ t, mem t bad = false → Ok d t)
    (hnext : ∀ ch ∈ next, ∀ R ∈ ch, Safe k (d + 1) R.2 R.1)
    (h : A.all (chkA bad next) = true) :
    ∀ R ∈ A.map (fun r => r.1), Safe (k + 1) d R.2 R.1 := by
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 he
  have h1 := List.all_eq_true.1 h r hr
  simp only [chkA, Bool.and_eq_true, Bool.or_eq_true] at h1
  obtain ⟨⟨hS, hM⟩, hN⟩ := h1
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    exact hbad t (mem_false (List.all_eq_true.1 hS t ht))
  · intro g hg
    obtain ⟨c, hc⟩ := chkSucc_spec hM g hg
    exact cov_sound hnext hc
  · intro hb g hg
    rcases hN with hN | hN
    · rw [hb] at hN
      exact absurd hN (by decide)
    · obtain ⟨c, hc⟩ := chkSucc_spec hN g hg
      exact cov_sound hnext hc

private theorem bad_sound {d : ℕ} {bad : List ℕ}
    (h : lvc.all (fun c => Nat.ble (c % 8) d || mem (c / 8) bad) = true) :
    ∀ t, mem t bad = false → Ok d t := by
  intro t ht m hm hmem
  have h5 := List.all_eq_true.1 h (t * 8 + m) (mem_iff.1 hmem)
  have e1 : (t * 8 + m) / 8 = t := by omega
  have e2 : (t * 8 + m) % 8 = m := by omega
  rw [e1, e2, ht, Bool.or_false] at h5
  exact Nat.le_of_ble_eq_true h5

private def tight (bad6 pl : List ℕ) (g : ℕ) : Bool :=
  bad6.all (fun T =>
    (!Nat.beq (Nat.land g T) T || pl.all (fun a => !Nat.beq (Nat.land g a) T)) &&
    (!Nat.beq (Nat.lor g T) T || pl.all (fun a => !Nat.beq (Nat.lor g a) T)))

private theorem tight_spec {bad6 pl : List ℕ} {g a h : ℕ} (hf : tight bad6 pl g = true) (ha : a ∈ pl)
    (hh : h = g &&& a ∨ h = g ||| a) : mem h bad6 = false := by
  rcases hm : mem h bad6 with _ | _
  · rfl
  · have h1 := List.all_eq_true.1 hf h (mem_iff.1 hm)
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', land_eq, lor_eq] at h1
    rcases hh with rfl | rfl
    · have h2 : g &&& (g &&& a) = g &&& a := by rw [← Nat.and_assoc, Nat.and_self]
      rw [h2, Nat.beq_refl] at h1
      rcases h1.1 with h3 | h3
      · exact absurd h3 (by decide)
      · have h4 := List.all_eq_true.1 h3 a ha
        simp only [Bool.not_eq_true'] at h4
        rw [Nat.beq_refl] at h4
        exact absurd h4 (by decide)
    · have h2 : g ||| (g ||| a) = g ||| a := by rw [← Nat.or_assoc, Nat.or_self]
      rw [h2, Nat.beq_refl] at h1
      rcases h1.2 with h3 | h3
      · exact absurd h3 (by decide)
      · have h4 := List.all_eq_true.1 h3 a ha
        simp only [Bool.not_eq_true'] at h4
        rw [Nat.beq_refl] at h4
        exact absurd h4 (by decide)

private def inner (bad6 pl : List ℕ) (b : Bool) (g : ℕ) : Bool :=
  (mem g pl || tight bad6 pl g) && (b || mem g pl || !mem (cpl g) bad6)

private def chkB (bad4 bad5 bad6 : List ℕ) (R : List ℕ × Bool) : Bool :=
  R.1.all (fun t => !mem t bad4) &&
    (allPairs (pool R.1)).all (fun g => !mem g bad5 && inner bad6 (pool R.1) R.2 g) &&
    (R.2 || ((pool R.1).map cpl).all (fun g => !mem g bad5 && inner bad6 (pool R.1) true g))

private theorem level5 {bad6 : List ℕ} (h6 : ∀ t, mem t bad6 = false → Ok 6 t) {S : List ℕ} {b : Bool}
    {g : ℕ} (hg5 : Ok 5 g) (hS5 : ∀ t ∈ S, Ok 5 t) (hM : ∀ h ∈ succM S, Ok 5 h)
    (hN : b = false → ∀ h ∈ succN S, Ok 5 h) (hin : inner bad6 (pool S) b g = true) :
    Safe 1 5 b (g :: S) := by
  have hall5 : ∀ t ∈ g :: S, Ok 5 t := by
    intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact hg5
    · exact hS5 t ht
  have hall6 : ∀ h, Ok 6 h → ∀ t ∈ h :: g :: S, Ok 6 t := by
    intro h hh t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact hh
    · exact Ok_mono (by omega) (hall5 t ht)
  have hP : ∀ t ∈ pool S, Ok 5 t := by
    intro t ht
    rcases List.mem_append.1 ht with h | h
    · exact hS5 t h
    · exact triv_ok h
  simp only [inner, Bool.or_eq_true, Bool.and_eq_true] at hin
  obtain ⟨hin1, hin2⟩ := hin
  refine ⟨hall5, ?_, ?_⟩
  · intro h hh
    apply hall6
    have hh' : h ∈ pairOps g (pool S) ++ allPairs (pool S) := hh
    rcases List.mem_append.1 hh' with h1 | h1
    · obtain ⟨a, ha, hga⟩ := mem_pairOps.1 h1
      rcases hin1 with hin | hin
      · have hgp := mem_iff.1 hin
        have hop := op_mem hgp ha
        have h2 : h ∈ allPairs (pool S) ∨ h ∈ pool S := by
          rcases hga with rfl | rfl
          · exact hop.1
          · exact hop.2
        rcases h2 with h2 | h2
        · exact Ok_mono (by omega) (hM h h2)
        · exact Ok_mono (by omega) (hP h h2)
      · exact h6 h (tight_spec hin ha hga)
    · exact Ok_mono (by omega) (hM h h1)
  · intro hb h hh
    apply hall6
    have hh' : h ∈ cpl g :: (pool S).map cpl := hh
    rcases List.mem_cons.1 hh' with rfl | h1
    · rcases hin2 with (hin | hin) | hin
      · rw [hb] at hin
        exact absurd hin (by decide)
      · exact Ok_mono (by omega) (hN hb _ (List.mem_map.2 ⟨g, mem_iff.1 hin, rfl⟩))
      · exact h6 _ (mem_false hin)
    · exact Ok_mono (by omega) (hN hb h h1)

private theorem chkB_sound {bad4 bad5 bad6 : List ℕ} (h4 : ∀ t, mem t bad4 = false → Ok 4 t)
    (h5 : ∀ t, mem t bad5 = false → Ok 5 t) (h6 : ∀ t, mem t bad6 = false → Ok 6 t) {R : List ℕ × Bool}
    (h : chkB bad4 bad5 bad6 R = true) : Safe 2 4 R.2 R.1 := by
  simp only [chkB, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨hS, hM⟩, hN⟩ := h
  have hS4 : ∀ t ∈ R.1, Ok 4 t := fun t ht => h4 t (mem_false (List.all_eq_true.1 hS t ht))
  have hS5 : ∀ t ∈ R.1, Ok 5 t := fun t ht => Ok_mono (by omega) (hS4 t ht)
  have hM' : ∀ g ∈ succM R.1, Ok 5 g ∧ inner bad6 (pool R.1) R.2 g = true := by
    intro g hg
    have h1 := List.all_eq_true.1 hM g hg
    simp only [Bool.and_eq_true] at h1
    exact ⟨h5 g (mem_false h1.1), h1.2⟩
  have hN' : R.2 = false → ∀ g ∈ succN R.1, Ok 5 g ∧ inner bad6 (pool R.1) true g = true := by
    intro hb g hg
    rcases hN with hN | hN
    · rw [hb] at hN
      exact absurd hN (by decide)
    · have h1 := List.all_eq_true.1 hN g hg
      simp only [Bool.and_eq_true] at h1
      exact ⟨h5 g (mem_false h1.1), h1.2⟩
  refine ⟨hS4, ?_, ?_⟩
  · intro g hg
    exact level5 h6 (hM' g hg).1 hS5 (fun h hh => (hM' h hh).1) (fun hb h hh => (hN' hb h hh).1)
      (hM' g hg).2
  · intro hb g hg
    exact level5 h6 (hN' hb g hg).1 hS5 (fun h hh => (hM' h hh).1) (fun hb' => absurd hb' (by decide))
      (hN' hb g hg).2

private def bad0 : List ℕ := [0x8000, 0x8080, 0x8800, 0x8880, 0x8888, 0xa000, 0xa080, 0xa0a0, 0xa800, 0xa880, 0xa888, 0xa8a0, 0xa8a8, 0xaa00, 0xaa80, 0xaa88, 0xaaa0, 0xaaa8, 0xc000, 0xc080, 0xc0c0, 0xc800, 0xc880, 0xc888, 0xc8c0, 0xc8c8, 0xcc00, 0xcc80, 0xcc88, 0xccc0, 0xccc8, 0xe000, 0xe080, 0xe0a0, 0xe0c0, 0xe0e0, 0xe800, 0xe880, 0xe888, 0xe8a0, 0xe8a8, 0xe8c0, 0xe8c8, 0xe8e0, 0xe8e8, 0xea00, 0xea80, 0xea88, 0xeaa0, 0xeaa8, 0xeaaa, 0xeac0, 0xeac8, 0xeae0, 0xeae8, 0xeaea, 0xec00, 0xec80, 0xec88, 0xeca0, 0xeca8, 0xecc0, 0xecc8, 0xeccc, 0xece0, 0xece8, 0xecec, 0xee00, 0xee80, 0xee88, 0xeea0, 0xeea8, 0xeeaa, 0xeec0, 0xeec8, 0xeecc, 0xeee0, 0xeee8, 0xeeea, 0xeeec, 0xeeee, 0xf000, 0xf080, 0xf0a0, 0xf0c0, 0xf0e0, 0xf800, 0xf880, 0xf888, 0xf8a0, 0xf8a8, 0xf8c0, 0xf8c8, 0xf8e0, 0xf8e8, 0xf8f0, 0xf8f8, 0xfa00, 0xfa80, 0xfa88, 0xfaa0, 0xfaa8, 0xfaaa, 0xfac0, 0xfac8, 0xfae0, 0xfae8, 0xfaea, 0xfaf0, 0xfaf8, 0xfafa, 0xfc00, 0xfc80, 0xfc88, 0xfca0, 0xfca8, 0xfcc0, 0xfcc8, 0xfccc, 0xfce0, 0xfce8, 0xfcec, 0xfcf0, 0xfcf8, 0xfcfc, 0xfe00, 0xfe80, 0xfe88, 0xfea0, 0xfea8, 0xfeaa, 0xfec0, 0xfec8, 0xfecc, 0xfee0, 0xfee8, 0xfeea, 0xfeec, 0xfeee, 0xfef0, 0xfef8, 0xfefa, 0xfefc, 0xfefe, 0xff80, 0xff88, 0xffa0, 0xffa8, 0xffaa, 0xffc0, 0xffc8, 0xffcc, 0xffe0, 0xffe8, 0xffea, 0xffec, 0xffee, 0xfff0, 0xfff8, 0xfffa, 0xfffc, 0xfffe]

set_option maxRecDepth 100000 in
private theorem hbad0 : ∀ t, mem t bad0 = false → Ok 0 t :=
  bad_sound (by decide +kernel)

private def bad1 : List ℕ := [0x8000, 0x8080, 0x8800, 0x8880, 0xa000, 0xa080, 0xa800, 0xa880, 0xa888, 0xa8a0, 0xa8a8, 0xaa80, 0xaa88, 0xaaa0, 0xaaa8, 0xc000, 0xc080, 0xc800, 0xc880, 0xc888, 0xc8c0, 0xc8c8, 0xcc80, 0xcc88, 0xccc0, 0xccc8, 0xe000, 0xe080, 0xe0a0, 0xe0c0, 0xe0e0, 0xe800, 0xe880, 0xe888, 0xe8a0, 0xe8a8, 0xe8c0, 0xe8c8, 0xe8e0, 0xe8e8, 0xea00, 0xea80, 0xea88, 0xeaa0, 0xeaa8, 0xeaaa, 0xeac0, 0xeac8, 0xeae0, 0xeae8, 0xeaea, 0xec00, 0xec80, 0xec88, 0xeca0, 0xeca8, 0xecc0, 0xecc8, 0xeccc, 0xece0, 0xece8, 0xecec, 0xee00, 0xee80, 0xee88, 0xeea0, 0xeea8, 0xeeaa, 0xeec0, 0xeec8, 0xeecc, 0xeee0, 0xeee8, 0xeeea, 0xeeec, 0xf080, 0xf0a0, 0xf0c0, 0xf0e0, 0xf800, 0xf880, 0xf888, 0xf8a0, 0xf8a8, 0xf8c0, 0xf8c8, 0xf8e0, 0xf8e8, 0xf8f0, 0xf8f8, 0xfa00, 0xfa80, 0xfa88, 0xfaa0, 0xfaa8, 0xfaaa, 0xfac0, 0xfac8, 0xfae0, 0xfae8, 0xfaea, 0xfaf0, 0xfaf8, 0xfc00, 0xfc80, 0xfc88, 0xfca0, 0xfca8, 0xfcc0, 0xfcc8, 0xfccc, 0xfce0, 0xfce8, 0xfcec, 0xfcf0, 0xfcf8, 0xfe00, 0xfe80, 0xfe88, 0xfea0, 0xfea8, 0xfeaa, 0xfec0, 0xfec8, 0xfecc, 0xfee0, 0xfee8, 0xfeea, 0xfeec, 0xfeee, 0xfef0, 0xfef8, 0xfefa, 0xfefc, 0xfefe, 0xff80, 0xff88, 0xffa0, 0xffa8, 0xffc0, 0xffc8, 0xffe0, 0xffe8, 0xffea, 0xffec, 0xffee, 0xfff8, 0xfffa, 0xfffc, 0xfffe]

set_option maxRecDepth 100000 in
private theorem hbad1 : ∀ t, mem t bad1 = false → Ok 1 t :=
  bad_sound (by decide +kernel)

private def bad2 : List ℕ := [0x8000, 0x8880, 0xa080, 0xa800, 0xa880, 0xa888, 0xa8a0, 0xaa80, 0xaaa8, 0xc080, 0xc800, 0xc880, 0xc888, 0xc8c0, 0xcc80, 0xccc8, 0xe000, 0xe080, 0xe0a0, 0xe0c0, 0xe800, 0xe880, 0xe888, 0xe8a0, 0xe8a8, 0xe8c0, 0xe8c8, 0xe8e0, 0xe8e8, 0xea00, 0xea80, 0xea88, 0xeaa0, 0xeaa8, 0xeaaa, 0xeac0, 0xeac8, 0xeae0, 0xeae8, 0xec00, 0xec80, 0xec88, 0xeca0, 0xeca8, 0xecc0, 0xecc8, 0xeccc, 0xece0, 0xece8, 0xee80, 0xee88, 0xeea0, 0xeea8, 0xeec0, 0xeec8, 0xeee0, 0xeee8, 0xeeea, 0xeeec, 0xf080, 0xf0e0, 0xf800, 0xf880, 0xf888, 0xf8a0, 0xf8a8, 0xf8c0, 0xf8c8, 0xf8e0, 0xf8e8, 0xf8f0, 0xfa80, 0xfa88, 0xfaa0, 0xfaa8, 0xfac0, 0xfac8, 0xfae0, 0xfae8, 0xfaea, 0xfaf8, 0xfc80, 0xfc88, 0xfca0, 0xfca8, 0xfcc0, 0xfcc8, 0xfce0, 0xfce8, 0xfcec, 0xfcf8, 0xfe00, 0xfe80, 0xfe88, 0xfea0, 0xfea8, 0xfeaa, 0xfec0, 0xfec8, 0xfecc, 0xfee0, 0xfee8, 0xfeea, 0xfeec, 0xfeee, 0xfef0, 0xfef8, 0xfefa, 0xfefc, 0xff80, 0xffa8, 0xffc8, 0xffe0, 0xffe8, 0xffea, 0xffec, 0xfff8, 0xfffe]

set_option maxRecDepth 100000 in
private theorem hbad2 : ∀ t, mem t bad2 = false → Ok 2 t :=
  bad_sound (by decide +kernel)

private def bad3 : List ℕ := [0xa880, 0xc880, 0xe080, 0xe800, 0xe880, 0xe888, 0xe8a0, 0xe8a8, 0xe8c0, 0xe8c8, 0xe8e0, 0xe8e8, 0xea80, 0xea88, 0xeaa0, 0xeaa8, 0xeac8, 0xeae0, 0xeae8, 0xec80, 0xec88, 0xeca8, 0xecc0, 0xecc8, 0xece0, 0xece8, 0xee80, 0xee88, 0xeea0, 0xeea8, 0xeec0, 0xeec8, 0xeee8, 0xf880, 0xf8a0, 0xf8a8, 0xf8c0, 0xf8c8, 0xf8e0, 0xf8e8, 0xfa80, 0xfa88, 0xfaa0, 0xfaa8, 0xfac0, 0xfae0, 0xfae8, 0xfc80, 0xfc88, 0xfca0, 0xfcc0, 0xfcc8, 0xfce0, 0xfce8, 0xfe80, 0xfe88, 0xfea0, 0xfea8, 0xfec0, 0xfec8, 0xfee0, 0xfee8, 0xfeea, 0xfeec, 0xfef8, 0xffe8]

set_option maxRecDepth 100000 in
private theorem hbad3 : ∀ t, mem t bad3 = false → Ok 3 t :=
  bad_sound (by decide +kernel)

private def bad4 : List ℕ := [0xa880, 0xc880, 0xe080, 0xe800, 0xe880, 0xe888, 0xe8a0, 0xe8a8, 0xe8c0, 0xe8c8, 0xe8e0, 0xea80, 0xea88, 0xeaa0, 0xeaa8, 0xeae8, 0xec80, 0xec88, 0xecc0, 0xecc8, 0xece8, 0xee80, 0xeea8, 0xeec8, 0xeee8, 0xf880, 0xf8a0, 0xf8c0, 0xf8e0, 0xf8e8, 0xfa80, 0xfaa8, 0xfae0, 0xfae8, 0xfc80, 0xfcc8, 0xfce0, 0xfce8, 0xfe80, 0xfe88, 0xfea0, 0xfea8, 0xfec0, 0xfec8, 0xfee0, 0xfee8, 0xfeea, 0xfeec, 0xfef8, 0xffe8]

set_option maxRecDepth 100000 in
private theorem hbad4 : ∀ t, mem t bad4 = false → Ok 4 t :=
  bad_sound (by decide +kernel)

private def bad5 : List ℕ := [0xe880, 0xeaa8, 0xecc8, 0xf8e0, 0xfe80, 0xfee8]

set_option maxRecDepth 100000 in
private theorem hbad5 : ∀ t, mem t bad5 = false → Ok 5 t :=
  bad_sound (by decide +kernel)

private def bad6 : List ℕ := [0xe880, 0xfee8]

set_option maxRecDepth 100000 in
private theorem hbad6 : ∀ t, mem t bad6 = false → Ok 6 t :=
  bad_sound (by decide +kernel)

private def B0 : List (List ℕ × Bool) := [([0x8000, 0x8080, 0x8888, 0xff80], false), ([0x8000, 0x8080, 0x8888, 0xf8f8], false), ([0x8000, 0x8080, 0x8800, 0x8888], false), ([0x8000, 0x8080, 0x8888, 0xff88], false), ([0x8000, 0x8080, 0x8888, 0xeeee], false), ([0x8000, 0x8080, 0x8888, 0xa0a0], false), ([0x8000, 0x8080, 0x8888, 0xfafa], false), ([0x8000, 0x8080, 0x8888, 0xaa00], false), ([0x8000, 0x8080, 0x8888, 0xffaa], false), ([0x8000, 0x8080, 0x8888, 0xf000], false), ([0x8000, 0x8080, 0x8888, 0xfff0], false), ([0x7fff, 0x8000, 0x8080, 0x8888], true), ([0x3fff, 0x8000, 0xc000, 0xc0c0], true), ([0xfff, 0x8000, 0xa000, 0xf000], true), ([0xff, 0x8000, 0x8800, 0xaa00], true), ([0xff, 0x8000, 0x8800, 0x8888], true), ([0xff, 0x8000, 0x8080, 0x8888], true), ([0x8080, 0x8880, 0x8888, 0xff80], false), ([0x8080, 0x8888, 0xff80, 0xff88], false), ([0x8080, 0x8888, 0xf8f8, 0xff80], false), ([0x8080, 0x8800, 0x8888, 0xf8f0], false), ([0x8080, 0x8888, 0xaa80, 0xff80], false), ([0x8080, 0x8888, 0xff80, 0xffaa], false), ([0x8080, 0x8888, 0xf080, 0xff80], false), ([0x8080, 0x8888, 0xff80, 0xfff0], false), ([0x8080, 0x8888, 0xeeee, 0xff80], false), ([0x8080, 0x8888, 0xa0a0, 0xff80], false), ([0x8080, 0x8888, 0xfafa, 0xff80], false), ([0x8080, 0x8888, 0xaa00, 0xff80], false), ([0x8080, 0x8888, 0xf000, 0xff80], false), ([0x3fff, 0xc000, 0xc0c0, 0xeaaa], true), ([0xfff, 0xa000, 0xeccc, 0xf000], true), ([0x7f, 0x8080, 0x8888, 0xff80], true), ([0xff, 0x8800, 0xaa00, 0xf8f0], true), ([0xff, 0x8800, 0x8888, 0xf8f0], true), ([0xff, 0x8080, 0x8888, 0xff80], true), ([0x8080, 0x8800, 0x8888, 0xf8f8], false), ([0x8080, 0x8888, 0xf8f8, 0xff88], false), ([0x8080, 0x8888, 0xa8a8, 0xf8f8], false), ([0x8080, 0x8888, 0xf8f8, 0xfafa], false), ([0x8080, 0x8888, 0xf800, 0xf8f8], false), ([0x8080, 0x8888, 0xf8f8, 0xfff8], false), ([0x8080, 0x8888, 0xeeee, 0xf8f8], false), ([0x8080, 0x8888, 0xa0a0, 0xecec], false), ([0x8080, 0x8888, 0xaa00, 0xf8f8], false), ([0x8080, 0x8888, 0xf8f8, 0xffaa], false), ([0x8080, 0x8888, 0xf000, 0xf8f8], false), ([0x8080, 0x8888, 0xf8f8, 0xfff0], false), ([0x3fff, 0xc000, 0xc0c0, 0xffc0], true), ([0xfff, 0xa000, 0xf000, 0xfaaa], true), ([0x3f, 0xc000, 0xc0c0, 0xffc0], true), ([0xff, 0x8800, 0xaa00, 0xeecc], true), ([0xff, 0x8800, 0x8888, 0xff88], true), ([0xff, 0x8080, 0x8888, 0xf8f8], true), ([0x8080, 0x8800, 0x8880, 0x8888], false), ([0x8080, 0x8800, 0x8888, 0xeeee], false), ([0x8080, 0x8800, 0x8888, 0xa0a0], false), ([0x8080, 0x8800, 0x8888, 0xfafa], false), ([0x8080, 0x8800, 0x8888, 0xf000], false), ([0x8080, 0x8800, 0x8888, 0xfff0], false), ([0x3fff, 0x8080, 0xc000, 0xc0c0], true), ([0xfff, 0xa000, 0xc000, 0xf000], true), ([0xff, 0x8800, 0xa000, 0xaa00], true), ([0xff, 0x8080, 0x8800, 0x8888], true), ([0x8080, 0x8888, 0xaa88, 0xff88], false), ([0x8080, 0x8888, 0xff88, 0xffaa], false), ([0x8080, 0x8888, 0xf080, 0xff88], false), ([0x8080, 0x8888, 0xff88, 0xfff8], false), ([0x8080, 0x8888, 0xeeee, 0xff88], false), ([0x8080, 0x8888, 0xa0a0, 0xff88], false), ([0x8080, 0x8888, 0xfafa, 0xff88], false), ([0x8080, 0x8888, 0xaa00, 0xff88], false), ([0x8080, 0x8888, 0xf000, 0xff88], false), ([0x8080, 0x8888, 0xff88, 0xfff0], false), ([0x3fff, 0xc000, 0xc0c0, 0xeaea], true), ([0xfff, 0xa000, 0xf000, 0xfccc], true), ([0x3f, 0x8080, 0xc0c0, 0xffc0], true), ([0xff, 0x8800, 0xaa00, 0xfaf0], true), ([0xff, 0x8800, 0x8888, 0xf8f8], true), ([0xff, 0x8080, 0x8888, 0xff88], true), ([0x8080, 0x8888, 0xe0e0, 0xeeee], false), ([0x8080, 0x8888, 0xeeee, 0xfefe], false), ([0x8080, 0x8888, 0xee00, 0xeeee], false), ([0x8080, 0x8888, 0xeeee, 0xffee], false), ([0x8080, 0x8888, 0xa0a0, 0xeeee], false), ([0x8080, 0x8888, 0xeeee, 0xfafa], false), ([0x8080, 0x8888, 0xaa00, 0xeeee], false), ([0x8080, 0x8888, 0xeeee, 0xffaa], false), ([0x8080, 0x8888, 0xeeee, 0xf000], false), ([0x8080, 0x8888, 0xeeee, 0xfff0], false), ([0x3fff, 0xc000, 0xc0c0, 0xfcfc], true), ([0xfff, 0xa000, 0xf000, 0xfff0], true), ([0xf, 0xa000, 0xf000, 0xfff0], true), ([0xff, 0x8800, 0xaa00, 0xffaa], true), ([0xff, 0x8800, 0x8888, 0xeeee], true), ([0xff, 0x8080, 0x8888, 0xeeee], true), ([0x8080, 0x8888, 0xa0a0, 0xa8a8], false), ([0x8080, 0x8888, 0xa0a0, 0xaa00], false), ([0x8080, 0x8888, 0xa0a0, 0xffaa], false), ([0x8080, 0x8888, 0xa0a0, 0xc0c0], false), ([0x8080, 0x8888, 0xa0a0, 0xfcfc], false), ([0x8080, 0x8888, 0xa0a0, 0xcc00], false), ([0x8080, 0x8888, 0xa0a0, 0xffcc], false), ([0x3fff, 0xc000, 0xc0c0, 0xcc00], true), ([0xfff, 0xa000, 0xa0a0, 0xf000], true), ([0xff, 0x8800, 0xaa00, 0xcc00], true), ([0xff, 0x8800, 0x8888, 0xaa00], true), ([0xff, 0x8080, 0x8888, 0xa0a0], true), ([0x8080, 0x8888, 0xa8a8, 0xfcfc], false), ([0x8080, 0x8888, 0xfafa, 0xfefe], false), ([0x8080, 0x8888, 0xfa00, 0xfafa], false), ([0x8080, 0x8888, 0xfafa, 0xfffa], false), ([0x8080, 0x8888, 0xaa00, 0xfafa], false), ([0x8080, 0x8888, 0xfafa, 0xffaa], false), ([0x8080, 0x8888, 0xfafa, 0xfcfc], false), ([0x8080, 0x8888, 0xaa00, 0xfcfc], false), ([0x8080, 0x8888, 0xfafa, 0xffcc], false), ([0x8080, 0x8888, 0xf000, 0xfafa], false), ([0x8080, 0x8888, 0xfafa, 0xfff0], false), ([0x3fff, 0xc000, 0xc0c0, 0xffcc], true), ([0xfff, 0xa000, 0xf000, 0xfafa], true), ([0xf, 0xa000, 0xa0a0, 0xfff0], true), ([0xff, 0x8800, 0xaa00, 0xffcc], true), ([0xff, 0x8800, 0xaa00, 0xeeee], true), ([0xff, 0x8800, 0x8888, 0xffaa], true), ([0xff, 0x8080, 0x8888, 0xfafa], true), ([0x8080, 0x8888, 0xaa00, 0xaa80], false), ([0x8080, 0x8888, 0xaa00, 0xaa88], false)]

set_option maxRecDepth 100000 in
private theorem chkB0 : B0.all (chkB bad4 bad5 bad6) = true := by decide +kernel

private def B1 : List (List ℕ × Bool) := [([0x8080, 0x8888, 0xaa00, 0xeecc], false), ([0x8080, 0x8800, 0xa0a0, 0xaa00], false), ([0x8080, 0x8888, 0xaa00, 0xfaf0], false), ([0x8080, 0x8888, 0xaa00, 0xffaa], false), ([0x8080, 0x8888, 0xaa00, 0xcc00], false), ([0x8080, 0x8888, 0xaa00, 0xffcc], false), ([0x8080, 0x8888, 0xaa00, 0xf000], false), ([0x8080, 0x8888, 0xaa00, 0xfff0], false), ([0x3fff, 0x8888, 0xc000, 0xc0c0], true), ([0xfff, 0xa000, 0xc0c0, 0xf000], true), ([0xfff, 0x8080, 0xa0a0, 0xf000], true), ([0xff, 0x8800, 0xaa00, 0xf000], true), ([0xff, 0x8800, 0xa0a0, 0xaa00], true), ([0xff, 0x8800, 0x8888, 0xa0a0], true), ([0xff, 0x8080, 0x8888, 0xaa00], true), ([0x8080, 0x8888, 0xaa88, 0xffcc], false), ([0x8080, 0x8888, 0xffaa, 0xffee], false), ([0x8080, 0x8888, 0xf0a0, 0xffaa], false), ([0x8080, 0x8888, 0xffaa, 0xfffa], false), ([0x8080, 0x8888, 0xffaa, 0xffcc], false), ([0x8080, 0x8888, 0xf000, 0xffaa], false), ([0x8080, 0x8888, 0xffaa, 0xfff0], false), ([0x3fff, 0xc000, 0xc0c0, 0xeeee], true), ([0xfff, 0xa000, 0xf000, 0xfcfc], true), ([0xf, 0x8080, 0xa0a0, 0xfff0], true), ([0xff, 0x8800, 0xaa00, 0xfff0], true), ([0xff, 0x8800, 0xaa00, 0xfafa], true), ([0xff, 0x8800, 0x8888, 0xfafa], true), ([0xff, 0x8080, 0x8888, 0xffaa], true), ([0x8080, 0x8888, 0xf000, 0xf080], false), ([0x8080, 0x8888, 0xf000, 0xf888], false), ([0x8080, 0x8800, 0xa0a0, 0xcc00], false), ([0x8080, 0x8888, 0xf000, 0xfaaa], false), ([0x8080, 0x8888, 0xf000, 0xfff0], false), ([0x3fff, 0x8888, 0xc000, 0xf000], true), ([0xfff, 0x8888, 0xa000, 0xf000], true), ([0xfff, 0x8080, 0x8888, 0xf000], true), ([0xff, 0x8800, 0xa0a0, 0xcc00], true), ([0xff, 0x8800, 0x8888, 0xf000], true), ([0xff, 0x8080, 0x8888, 0xf000], true), ([0x8080, 0x8880, 0x8888, 0xfff0], false), ([0x8080, 0x8888, 0xfff0, 0xfff8], false), ([0x8080, 0x8888, 0xaaa0, 0xfff0], false), ([0x8080, 0x8888, 0xfff0, 0xfffa], false), ([0x3fff, 0xc000, 0xc0c0, 0xffaa], true), ([0xfff, 0xa000, 0xeeee, 0xf000], true), ([0xf, 0x8080, 0x8888, 0xfff0], true), ([0xff, 0x8800, 0xaa00, 0xfcfc], true), ([0xff, 0x8800, 0x8888, 0xfff0], true), ([0xff, 0x8080, 0x8888, 0xfff0], true), ([0x88, 0x77ff, 0x8800, 0x8888], true), ([0x2aaa, 0x3fff, 0xc000, 0xc0c0], true), ([0x3fff, 0xbfff, 0xc000, 0xc0c0], true), ([0xaaa, 0x5fff, 0xa000, 0xa0a0], true), ([0xaaa, 0x5fff, 0xa000, 0xf000], true), ([0xfff, 0xa000, 0xafff, 0xf000], true), ([0xaaa, 0xfff, 0xa000, 0xf000], true), ([0xaaa, 0xfff, 0xc000, 0xf000], true), ([0xfff, 0xa000, 0xcfff, 0xf000], true), ([0xaa, 0x55ff, 0x8800, 0xaa00], true), ([0xff, 0x8800, 0x88ff, 0xaa00], true), ([0xff, 0x8800, 0xaa00, 0xaaff], true), ([0xaa, 0xff, 0x8800, 0xaa00], true), ([0xaa, 0xff, 0x8800, 0xcc00], true), ([0xff, 0x8800, 0xaa00, 0xccff], true), ([0xaa, 0xff, 0xc000, 0xcc00], true), ([0xff, 0x8800, 0xaa00, 0xf0ff], true), ([0xff, 0x8800, 0x8888, 0x88ff], true), ([0x88, 0xff, 0x8800, 0x8888], true), ([0xaa, 0xff, 0x8800, 0x8888], true), ([0xff, 0x8800, 0x8888, 0xaaff], true), ([0xaa, 0xff, 0xc000, 0xc0c0], true), ([0xff, 0x8800, 0x8888, 0xf0ff], true), ([0x80, 0xff, 0x8080, 0x8888], true), ([0xff, 0x8080, 0x80ff, 0x8888], true), ([0x88, 0xff, 0x8080, 0x8888], true), ([0xff, 0x8080, 0x8888, 0x88ff], true), ([0xaa, 0xff, 0x8080, 0x8888], true), ([0xff, 0x8080, 0x8888, 0xaaff], true), ([0xaa, 0xff, 0x8080, 0xc0c0], true), ([0xff, 0x8080, 0x8888, 0xf0ff], true), ([0x8888, 0xf888, 0xf8f8, 0xff88], false), ([0x8888, 0xf8f8, 0xff88, 0xfff8], false), ([0x8888, 0xa8a8, 0xf8f8, 0xff88], false), ([0x8888, 0xf8f8, 0xfafa, 0xff88], false), ([0x8888, 0xf080, 0xf8f8, 0xff88], false), ([0x8888, 0xeeee, 0xf8f8, 0xff88], false), ([0x8888, 0xa0a0, 0xecec, 0xffa0], false), ([0x8888, 0xf000, 0xf8f8, 0xff88], false), ([0x8888, 0xf8f8, 0xff88, 0xfff0], false), ([0xfff, 0xf000, 0xfaaa, 0xfccc], true), ([0x3f, 0xc0c0, 0xeaea, 0xffc0], true), ([0xff, 0xaa00, 0xeecc, 0xfaf0], true), ([0xff, 0x8888, 0xf8f8, 0xff88], true), ([0x8888, 0xa8a8, 0xecec, 0xf8f8], false), ([0x8888, 0xa0a0, 0xa8a8, 0xecec], false), ([0x8880, 0xa0a0, 0xaaa0, 0xffa0], false), ([0x8888, 0xa8a8, 0xf8f8, 0xffa8], false), ([0x8888, 0xa8a8, 0xf8f8, 0xfafa], false), ([0x8888, 0xa8a8, 0xc8c8, 0xf8f8], false), ([0x8888, 0xa8a8, 0xf8f8, 0xfcfc], false), ([0x8888, 0xa8a8, 0xf800, 0xf8f8], false), ([0x8888, 0xa8a8, 0xf8f8, 0xfff8], false), ([0x8888, 0xa8a8, 0xeeee, 0xf8f8], false), ([0x8888, 0xa0a0, 0xaa88, 0xff88], false), ([0x8888, 0xa8a8, 0xf8f8, 0xffaa], false), ([0x8888, 0xa0a0, 0xc8c8, 0xf8f8], false), ([0x8888, 0xa0a0, 0xcc88, 0xff88], false), ([0x8888, 0xa8a8, 0xf8f8, 0xffcc], false), ([0x8888, 0xa8a8, 0xf000, 0xf8f8], false), ([0x8888, 0xa8a8, 0xf8f8, 0xfff0], false), ([0xfff, 0xf000, 0xf0a0, 0xfaaa], true), ([0x3ff, 0xcc00, 0xfc00, 0xfcf0], true), ([0x3f, 0xc0c0, 0xccc0, 0xffc0], true), ([0xff, 0xaa00, 0xee00, 0xeecc], true), ([0xff, 0xaa00, 0xaa88, 0xeecc], true), ([0xff, 0x8888, 0xaa88, 0xff88], true), ([0xff, 0x8888, 0xa8a8, 0xf8f8], true), ([0x8888, 0xf8f8, 0xfafa, 0xfcfc], false), ([0x8888, 0xf080, 0xff88, 0xffaa], false), ([0x8888, 0xf8f8, 0xfafa, 0xfff8], false), ([0x8888, 0xf8f8, 0xfafa, 0xfefe], false), ([0x8888, 0xf0a0, 0xff88, 0xffaa], false), ([0x8888, 0xf8f8, 0xfafa, 0xfffa], false), ([0x8888, 0xeeee, 0xf8f8, 0xfafa], false), ([0x8888, 0xa0a0, 0xecec, 0xeeee], false), ([0x8888, 0xa0a0, 0xff88, 0xffaa], false), ([0x8888, 0xf8f8, 0xfafa, 0xffaa], false)]

set_option maxRecDepth 100000 in
private theorem chkB1 : B1.all (chkB bad4 bad5 bad6) = true := by decide +kernel

private def B2 : List (List ℕ × Bool) := [([0x8888, 0xa0a0, 0xecec, 0xfcfc], false), ([0x8888, 0xa0a0, 0xff88, 0xffcc], false), ([0x8888, 0xf8f8, 0xfafa, 0xffcc], false), ([0x8888, 0xf000, 0xf8f8, 0xfafa], false), ([0x8888, 0xf8f8, 0xfafa, 0xfff0], false), ([0xfff, 0xf000, 0xfaaa, 0xfafa], true), ([0x3f, 0xc0c0, 0xffc0, 0xffcc], true), ([0xf, 0xa0a0, 0xffa0, 0xfff0], true), ([0xff, 0xaa00, 0xeecc, 0xffcc], true), ([0xff, 0xaa00, 0xeecc, 0xeeee], true), ([0xff, 0x8888, 0xff88, 0xffaa], true), ([0xff, 0x8888, 0xf8f8, 0xfafa], true), ([0x8888, 0xf080, 0xf888, 0xff88], false), ([0x8880, 0xa0a0, 0xcc80, 0xffa0], false), ([0x8888, 0xf080, 0xfaaa, 0xff88], false), ([0x8888, 0xa888, 0xf000, 0xfccc], false), ([0x8888, 0xf080, 0xff80, 0xff88], false), ([0x8888, 0xf080, 0xff88, 0xfff8], false), ([0x8888, 0xeeee, 0xf080, 0xff88], false), ([0x8888, 0xa0a0, 0xcc80, 0xffa0], false), ([0x8888, 0xf080, 0xfafa, 0xff88], false), ([0x8888, 0xa0a0, 0xec00, 0xecec], false), ([0x8888, 0xf080, 0xff88, 0xfff0], false), ([0xfff, 0xa888, 0xf000, 0xfccc], true), ([0x7ff, 0x8888, 0xf800, 0xf8f8], true), ([0x3f, 0xaa80, 0xc0c0, 0xffc0], true), ([0xff, 0xa888, 0xf000, 0xfccc], true), ([0xff, 0x8888, 0xf800, 0xf8f8], true), ([0xff, 0x8888, 0xf080, 0xff88], true), ([0x8888, 0xaaa8, 0xf8f8, 0xfff8], false), ([0x8888, 0xf8f8, 0xfff8, 0xfffa], false), ([0x8888, 0xeeee, 0xf8f8, 0xfff8], false), ([0x8888, 0xa0a0, 0xecec, 0xffec], false), ([0x8888, 0xa0a0, 0xff88, 0xfff8], false), ([0x8888, 0xf8f8, 0xffaa, 0xfff8], false), ([0x8888, 0xf000, 0xf8f8, 0xfff8], false), ([0x8888, 0xf8f8, 0xfff0, 0xfff8], false), ([0xfff, 0xf000, 0xfaaa, 0xfeee], true), ([0x3f, 0xc0c0, 0xffc0, 0xffea], true), ([0x7, 0x8888, 0xf8f8, 0xfff8], true), ([0xff, 0xaa00, 0xeecc, 0xfefc], true), ([0xff, 0x8888, 0xff88, 0xfff8], true), ([0xff, 0x8888, 0xf8f8, 0xfff8], true), ([0x8888, 0xe8e8, 0xeeee, 0xf8f8], false), ([0x8888, 0xeeee, 0xf8f8, 0xfefe], false), ([0x8888, 0xe0e0, 0xeeee, 0xf8f8], false), ([0x8888, 0xe0e0, 0xeeee, 0xff88], false), ([0x8888, 0xeeee, 0xf8f8, 0xffee], false), ([0x8888, 0xa0a0, 0xecec, 0xfafa], false), ([0x8888, 0xa0a0, 0xeeee, 0xff88], false), ([0x8888, 0xeeee, 0xf8f8, 0xffaa], false), ([0x8888, 0xeeee, 0xf000, 0xf8f8], false), ([0x8888, 0xeeee, 0xf8f8, 0xfff0], false), ([0xfff, 0xf000, 0xfaaa, 0xfff0], true), ([0xf, 0xf000, 0xfaaa, 0xfff0], true), ([0x3f, 0xc0c0, 0xfcfc, 0xffc0], true), ([0xff, 0xaa00, 0xeecc, 0xffaa], true), ([0xff, 0x8888, 0xeeee, 0xff88], true), ([0xff, 0x8888, 0xeeee, 0xf8f8], true), ([0x8888, 0xa0a0, 0xecec, 0xf8f8], false), ([0x8888, 0xa0a0, 0xecec, 0xff88], false), ([0x8888, 0xa0a0, 0xaa00, 0xecec], false), ([0x8888, 0xa0a0, 0xecec, 0xffaa], false), ([0x8888, 0xa0a0, 0xc0c0, 0xeaea], false), ([0x8888, 0xa0a0, 0xcc00, 0xecec], false), ([0x8888, 0xa0a0, 0xecec, 0xffcc], false), ([0x8888, 0xa0a0, 0xcc00, 0xf8f8], false), ([0x8888, 0xa0a0, 0xecec, 0xfff0], false), ([0xfff, 0xa0a0, 0xf000, 0xffa0], true), ([0xfff, 0xa0a0, 0xf000, 0xfaaa], true), ([0x3f, 0xc0c0, 0xcc00, 0xffc0], true), ([0xff, 0xaa00, 0xcc00, 0xeeaa], true), ([0xff, 0x8888, 0xaa00, 0xff88], true), ([0xff, 0x8888, 0xaa00, 0xeecc], true), ([0xff, 0x8888, 0xa0a0, 0xecec], true), ([0x8888, 0xa0a0, 0xa8a8, 0xff88], false), ([0x8880, 0x8888, 0xa0a0, 0xffa0], false), ([0x8888, 0xa0a0, 0xff88, 0xffa8], false), ([0x8888, 0xa0a0, 0xff88, 0xffa0], false), ([0x8888, 0xa0a0, 0xeeee, 0xffa0], false), ([0x8888, 0xa0a0, 0xc0c0, 0xff88], false), ([0x8888, 0xa0a0, 0xfcfc, 0xff88], false), ([0x8888, 0xa0a0, 0xcc00, 0xfcf0], false), ([0x8888, 0xa0a0, 0xff88, 0xfff0], false), ([0xfff, 0xa0a0, 0xf000, 0xfccc], true), ([0xfff, 0xa0a0, 0xecec, 0xf000], true), ([0x3f, 0x8888, 0xc0c0, 0xffc0], true), ([0xff, 0xaa00, 0xcc00, 0xfaf0], true), ([0xff, 0x8888, 0xaa00, 0xfaf0], true), ([0xff, 0x8888, 0xaa00, 0xf8f8], true), ([0xff, 0x8888, 0xa0a0, 0xff88], true), ([0x8888, 0xf8a8, 0xf8f8, 0xffaa], false), ([0x8888, 0xf8f8, 0xffaa, 0xfffa], false), ([0x8888, 0xa8a8, 0xfcfc, 0xff88], false), ([0x8888, 0xf8f8, 0xffaa, 0xffee], false), ([0x8888, 0xf0a0, 0xf8f8, 0xffaa], false), ([0x8888, 0xf8f8, 0xffaa, 0xffcc], false), ([0x8888, 0xf000, 0xf8f8, 0xffaa], false), ([0x8888, 0xf8f8, 0xffaa, 0xfff0], false), ([0xfff, 0xf000, 0xfaaa, 0xfcfc], true), ([0x3f, 0xc0c0, 0xeeee, 0xffc0], true), ([0xf, 0xa0a0, 0xecec, 0xfff0], true), ([0xff, 0xaa00, 0xeecc, 0xfff0], true), ([0xff, 0xaa00, 0xeecc, 0xfafa], true), ([0xff, 0x8888, 0xfafa, 0xff88], true), ([0xff, 0x8888, 0xf8f8, 0xffaa], true), ([0x8000, 0x8888, 0xf000, 0xf8f8], false), ([0x8888, 0xf000, 0xf888, 0xf8f8], false), ([0x8888, 0xf000, 0xf8f8, 0xfaaa], false), ([0x8888, 0xeeee, 0xf000, 0xfaaa], false), ([0xfff, 0x8888, 0xf000, 0xfaaa], true), ([0xfff, 0x8888, 0xf000, 0xf8f8], true), ([0x3f, 0xaa00, 0xc0c0, 0xffc0], true), ([0xff, 0x8888, 0xf000, 0xfaaa], true), ([0xff, 0x8888, 0xf000, 0xff88], true), ([0xff, 0x8888, 0xf000, 0xf8f8], true), ([0x8880, 0x8888, 0xf8f8, 0xfff0], false), ([0x8888, 0xf8f0, 0xf8f8, 0xfff0], false), ([0x8888, 0xaaa0, 0xf8f8, 0xfff0], false), ([0x8888, 0xf8f8, 0xfff0, 0xfffa], false), ([0xfff, 0xeeee, 0xf000, 0xfaaa], true), ([0x3f, 0xc0c0, 0xffaa, 0xffc0], true), ([0xf, 0x8888, 0xf8f8, 0xfff0], true), ([0xff, 0xaa00, 0xeecc, 0xfcfc], true), ([0xff, 0x8888, 0xff88, 0xfff0], true), ([0xff, 0x8888, 0xf8f8, 0xfff0], true), ([0xaaa, 0xfff, 0xf000, 0xfaaa], true), ([0xfff, 0xafff, 0xf000, 0xfaaa], true)]

set_option maxRecDepth 100000 in
private theorem chkB2 : B2.all (chkB bad4 bad5 bad6) = true := by decide +kernel

private def B3 : List (List ℕ × Bool) := [([0xaaa, 0xfff, 0xf000, 0xfccc], true), ([0xfff, 0xafff, 0xf000, 0xfccc], true), ([0xaa, 0x55ff, 0xaa00, 0xeecc], true), ([0x3f, 0xc0c0, 0xc0ff, 0xffc0], true), ([0x2a, 0x3f, 0xc0c0, 0xffc0], true), ([0x3f, 0xaabf, 0xc0c0, 0xffc0], true), ([0xa, 0x5f, 0xa0a0, 0xffa0], true), ([0x3f, 0xc0c0, 0xccff, 0xffc0], true), ([0x3f, 0xc0c0, 0xff3f, 0xffc0], true), ([0xff, 0xaa00, 0xaaff, 0xeecc], true), ([0xaa, 0xff, 0xcc00, 0xeeaa], true), ([0xff, 0xaa00, 0xeecc, 0xeeff], true), ([0xaa, 0xff, 0xaa00, 0xeecc], true), ([0xff, 0xaa00, 0xccff, 0xeecc], true), ([0xaa, 0xff, 0xcc00, 0xfcf0], true), ([0xff, 0xaa00, 0xccff, 0xfaf0], true), ([0x88, 0xff, 0x8888, 0xff88], true), ([0xff, 0x8888, 0x88ff, 0xff88], true), ([0xaa, 0xff, 0x8888, 0xff88], true), ([0xff, 0x8888, 0xaaff, 0xff88], true), ([0xaa, 0xff, 0xc0c0, 0xffc0], true), ([0xff, 0x8888, 0xf0ff, 0xff88], true), ([0x88, 0xff, 0x8888, 0xf8f8], true), ([0xff, 0x8888, 0x88ff, 0xf8f8], true), ([0xea, 0xff, 0xc0c0, 0xeaea], true), ([0xff, 0x8888, 0xf8f8, 0xf8ff], true), ([0xaa, 0xff, 0x8888, 0xf8f8], true), ([0xff, 0x8888, 0xaaff, 0xf8f8], true), ([0xaa, 0xff, 0xc0c0, 0xeaea], true), ([0xff, 0x8888, 0xf0ff, 0xf8f8], true), ([0x8888, 0xe0e0, 0xe8e8, 0xeeee], false), ([0x8888, 0xa0a0, 0xc8c8, 0xfafa], false), ([0x8888, 0xe0e0, 0xeaea, 0xeeee], false), ([0x8880, 0xaaa0, 0xf000, 0xfff0], false), ([0x8888, 0xe0e0, 0xeeee, 0xffe0], false), ([0x8888, 0xe0e0, 0xeeee, 0xfefe], false), ([0x8888, 0xe0e0, 0xee00, 0xeeee], false), ([0x8888, 0xe0e0, 0xeeee, 0xffee], false), ([0x8888, 0xe0e0, 0xeeee, 0xfafa], false), ([0x8888, 0xa0a0, 0xee00, 0xeeee], false), ([0x8888, 0xe0e0, 0xeeee, 0xffaa], false), ([0x8888, 0xaaa0, 0xf000, 0xfff0], false), ([0x8888, 0xe0e0, 0xeeee, 0xfff0], false), ([0xfff, 0xaaa0, 0xf000, 0xfff0], true), ([0x3ff, 0xc0c0, 0xfc00, 0xfcfc], true), ([0xf, 0xaaa0, 0xf000, 0xfff0], true), ([0xff, 0xaa00, 0xcc88, 0xffaa], true), ([0xff, 0x8888, 0xee00, 0xeeee], true), ([0xff, 0x8888, 0xe0e0, 0xeeee], true), ([0x8888, 0xeeee, 0xfefe, 0xffee], false), ([0x8888, 0xeeee, 0xf0e0, 0xffee], false), ([0x8888, 0xeeee, 0xfefe, 0xfffe], false), ([0x8888, 0xa0a0, 0xeeee, 0xfefe], false), ([0x8888, 0xeeee, 0xfafa, 0xfefe], false), ([0x8888, 0xa0a0, 0xeeee, 0xffee], false), ([0x8888, 0xeeee, 0xfafa, 0xffee], false), ([0x8888, 0xeeee, 0xf000, 0xfefe], false), ([0x8888, 0xeeee, 0xfefe, 0xfff0], false), ([0xfff, 0xf000, 0xfff0, 0xfffa], true), ([0xf, 0xf000, 0xfff0, 0xfffa], true), ([0x3, 0xc0c0, 0xfcfc, 0xfffc], true), ([0xff, 0xaa00, 0xffaa, 0xffee], true), ([0xff, 0x8888, 0xeeee, 0xffee], true), ([0xff, 0x8888, 0xeeee, 0xfefe], true), ([0x8888, 0xa0a0, 0xa8a8, 0xeeee], false), ([0x8888, 0xa0a0, 0xeeee, 0xfafa], false), ([0x8888, 0xa0a0, 0xaa00, 0xeeee], false), ([0x8888, 0xa0a0, 0xeeee, 0xffaa], false), ([0x8888, 0xa0a0, 0xc0c0, 0xeeee], false), ([0x8888, 0xa0a0, 0xeeee, 0xfcfc], false), ([0x8888, 0xa0a0, 0xcc00, 0xeeee], false), ([0x8888, 0xa0a0, 0xeeee, 0xffcc], false), ([0x8888, 0xa0a0, 0xcc00, 0xfafa], false), ([0x8888, 0xa0a0, 0xeeee, 0xfff0], false), ([0xfff, 0xa0a0, 0xf000, 0xfff0], true), ([0xfff, 0xa0a0, 0xf000, 0xfafa], true), ([0xf, 0xa0a0, 0xf000, 0xfff0], true), ([0xff, 0xaa00, 0xcc00, 0xffaa], true), ([0xff, 0x8888, 0xaa00, 0xffaa], true), ([0xff, 0x8888, 0xaa00, 0xeeee], true), ([0xff, 0x8888, 0xa0a0, 0xeeee], true), ([0x8888, 0xeaea, 0xeeee, 0xfafa], false), ([0x8888, 0xa8a8, 0xeeee, 0xfcfc], false), ([0x8888, 0xeeee, 0xf0a0, 0xffaa], false), ([0x8888, 0xeeee, 0xfafa, 0xfffa], false), ([0x8888, 0xeeee, 0xfafa, 0xffaa], false), ([0x8888, 0xeeee, 0xfafa, 0xfcfc], false), ([0x8888, 0xeeee, 0xfafa, 0xffcc], false), ([0x8888, 0xeeee, 0xf000, 0xfafa], false), ([0x8888, 0xeeee, 0xfafa, 0xfff0], false), ([0xfff, 0xf000, 0xfafa, 0xfff0], true), ([0xf, 0xf000, 0xfafa, 0xfff0], true), ([0xf, 0xa0a0, 0xfafa, 0xfff0], true), ([0xff, 0xaa00, 0xffaa, 0xffcc], true), ([0xff, 0xaa00, 0xeeee, 0xffaa], true), ([0xff, 0x8888, 0xeeee, 0xffaa], true), ([0xff, 0x8888, 0xeeee, 0xfafa], true), ([0x8000, 0x8888, 0xeeee, 0xf000], false), ([0x8888, 0xeeee, 0xf000, 0xf888], false), ([0x8880, 0x8888, 0xf000, 0xfff0], false), ([0x8888, 0xeeee, 0xf000, 0xfeee], false), ([0x8888, 0xeeee, 0xf000, 0xfff0], false), ([0xfff, 0x8888, 0xf000, 0xfff0], true), ([0xf, 0x8888, 0xf000, 0xfff0], true), ([0xfff, 0x8888, 0xeeee, 0xf000], true), ([0xff, 0x8888, 0xf000, 0xfff0], true), ([0xff, 0x8888, 0xeeee, 0xf000], true), ([0x8880, 0x8888, 0xeeee, 0xfff0], false), ([0x8888, 0xeeee, 0xfff0, 0xfff8], false), ([0x8888, 0xeee0, 0xeeee, 0xfff0], false), ([0x8888, 0xeeee, 0xfff0, 0xfffe], false), ([0x8888, 0xaaa0, 0xeeee, 0xfff0], false), ([0x8888, 0xeeee, 0xfff0, 0xfffa], false), ([0xfff, 0xeeee, 0xf000, 0xfff0], true), ([0xf, 0xeeee, 0xf000, 0xfff0], true), ([0xf, 0x8888, 0xeeee, 0xfff0], true), ([0xff, 0xaa00, 0xfcfc, 0xffaa], true), ([0xff, 0x8888, 0xeeee, 0xfff0], true), ([0xff0, 0xfff, 0xf000, 0xfff0], true), ([0xaaa, 0xfff, 0xf000, 0xfff0], true), ([0xfff, 0xafff, 0xf000, 0xfff0], true), ([0xaa, 0x55ff, 0xaa00, 0xffaa], true), ([0xf, 0xf000, 0xf00f, 0xfff0], true), ([0xa, 0xf, 0xf000, 0xfff0], true), ([0xf, 0xaaaf, 0xf000, 0xfff0], true), ([0xf, 0xf000, 0xf0ff, 0xfff0], true), ([0xff, 0xaa00, 0xaaff, 0xffaa], true), ([0xaa, 0xff, 0xaa00, 0xffaa], true)]

set_option maxRecDepth 100000 in
private theorem chkB3 : B3.all (chkB bad4 bad5 bad6) = true := by decide +kernel

private def B4 : List (List ℕ × Bool) := [([0xaa, 0xff, 0xcc00, 0xffcc], true), ([0xff, 0xaa00, 0xccff, 0xffaa], true), ([0x88, 0xff, 0x8888, 0xeeee], true), ([0xff, 0x8888, 0x88ff, 0xeeee], true), ([0xee, 0xff, 0x8888, 0xeeee], true), ([0xff, 0x8888, 0xeeee, 0xeeff], true), ([0xaa, 0xff, 0x8888, 0xeeee], true), ([0xff, 0x8888, 0xaaff, 0xeeee], true), ([0xaa, 0xff, 0xc0c0, 0xfcfc], true), ([0xff, 0x8888, 0xeeee, 0xf0ff], true), ([0x8880, 0xa0a0, 0xaa00, 0xaaa0], false), ([0x8888, 0xa0a0, 0xa8a8, 0xffa8], false), ([0x8888, 0xa0a0, 0xa8a8, 0xaa00], false), ([0x8888, 0xa0a0, 0xa8a8, 0xffaa], false), ([0x8888, 0xa0a0, 0xa8a8, 0xc0c0], false), ([0x8888, 0xa0a0, 0xa8a8, 0xfcfc], false), ([0x8888, 0xa0a0, 0xa8a8, 0xcc00], false), ([0x8888, 0xa0a0, 0xa8a8, 0xffcc], false), ([0xfff, 0xa0a0, 0xf000, 0xf0a0], true), ([0x3ff, 0xcc00, 0xf000, 0xfc00], true), ([0xff, 0xaa00, 0xcc00, 0xee00], true), ([0xff, 0x8888, 0xaa00, 0xaa88], true), ([0xff, 0x8888, 0xa0a0, 0xa8a8], true), ([0x8888, 0xa0a0, 0xaa00, 0xc0c0], false), ([0x8888, 0xa0a0, 0xaa00, 0xfcfc], false), ([0xfff, 0xa0a0, 0xc0c0, 0xf000], true), ([0xff, 0xaa00, 0xcc00, 0xf000], true), ([0xff, 0x8888, 0xa0a0, 0xaa00], true), ([0x8888, 0xa0a0, 0xcc88, 0xffaa], false), ([0x8888, 0xa0a0, 0xffaa, 0xffee], false), ([0x8888, 0xa0a0, 0xc0c0, 0xffaa], false), ([0x8888, 0xa0a0, 0xfcfc, 0xffaa], false), ([0x8888, 0xa0a0, 0xcc00, 0xfcfc], false), ([0x8888, 0xa0a0, 0xffaa, 0xffcc], false), ([0xfff, 0xa0a0, 0xf000, 0xfcfc], true), ([0xf, 0xa0a0, 0xc0c0, 0xfff0], true), ([0xff, 0xaa00, 0xcc00, 0xfff0], true), ([0xff, 0x8888, 0xaa00, 0xfafa], true), ([0xff, 0x8888, 0xa0a0, 0xffaa], true), ([0xfff, 0xa0a0, 0xaa00, 0xf000], true), ([0xff, 0x8888, 0xaa00, 0xcc00], true), ([0xff, 0x8888, 0xa0a0, 0xc0c0], true), ([0x8888, 0xa0a0, 0xfcfc, 0xfefe], false), ([0x8888, 0xa0a0, 0xfc00, 0xfcfc], false), ([0x8888, 0xa0a0, 0xfcfc, 0xfffc], false), ([0x8888, 0xa0a0, 0xfcfc, 0xffcc], false), ([0xfff, 0xa0a0, 0xf000, 0xffaa], true), ([0xf, 0xa0a0, 0xaa00, 0xfff0], true), ([0xff, 0xaa00, 0xcc00, 0xeeee], true), ([0xff, 0x8888, 0xaa00, 0xffcc], true), ([0xff, 0x8888, 0xa0a0, 0xfcfc], true), ([0x8000, 0x8888, 0xa0a0, 0xcc00], false), ([0x8888, 0xa0a0, 0xcc00, 0xeca0], false), ([0x8888, 0xa0a0, 0xcc00, 0xf000], false), ([0x8888, 0xa0a0, 0xcc00, 0xfff0], false), ([0xfff, 0xa0a0, 0xcc00, 0xf000], true), ([0xfff, 0x8888, 0xa0a0, 0xf000], true), ([0xff, 0x8888, 0xaa00, 0xf000], true), ([0xff, 0x8888, 0xa0a0, 0xcc00], true), ([0x8880, 0x8888, 0xa0a0, 0xfff0], false), ([0x8888, 0xa0a0, 0xffcc, 0xffec], false), ([0x8888, 0xa0a0, 0xaa88, 0xffcc], false), ([0x8888, 0xa0a0, 0xffcc, 0xffee], false), ([0x8888, 0xa0a0, 0xccc0, 0xfff0], false), ([0x8888, 0xa0a0, 0xffcc, 0xfffc], false), ([0x8888, 0xa0a0, 0xffcc, 0xfff0], false), ([0xfff, 0xa0a0, 0xf000, 0xffcc], true), ([0xfff, 0xa0a0, 0xeeee, 0xf000], true), ([0xf, 0x8888, 0xa0a0, 0xfff0], true), ([0xff, 0xaa00, 0xcc00, 0xfafa], true), ([0xff, 0x8888, 0xaa00, 0xfff0], true), ([0xff, 0x8888, 0xaa00, 0xfcfc], true), ([0xff, 0x8888, 0xa0a0, 0xffcc], true), ([0x88, 0x33ff, 0x8888, 0xcc00], true), ([0xfff, 0xa0a0, 0xafff, 0xf000], true), ([0xaaa, 0xfff, 0xa0a0, 0xf000], true), ([0xaaa, 0xfff, 0xc0c0, 0xf000], true), ([0xfff, 0xa0a0, 0xcfff, 0xf000], true), ([0xaa, 0x55ff, 0x8888, 0xaa00], true), ([0xaa, 0x55ff, 0xaa00, 0xcc00], true), ([0xff, 0xaa00, 0xaaff, 0xcc00], true), ([0xaa, 0xff, 0xaa00, 0xcc00], true), ([0xaa, 0xff, 0xcc00, 0xf000], true), ([0xff, 0xaa00, 0xcc00, 0xf0ff], true), ([0x88, 0xff, 0x8888, 0xaa00], true), ([0xff, 0x8888, 0x88ff, 0xaa00], true), ([0xff, 0x8888, 0xaa00, 0xaaff], true), ([0xaa, 0xff, 0x8888, 0xaa00], true), ([0xaa, 0xff, 0x8888, 0xcc00], true), ([0xff, 0x8888, 0xaa00, 0xccff], true), ([0xaa, 0xff, 0xc0c0, 0xcc00], true), ([0xff, 0x8888, 0xaa00, 0xf0ff], true), ([0x88, 0xff, 0x8888, 0xa0a0], true), ([0xff, 0x8888, 0x88ff, 0xa0a0], true), ([0xaa, 0xff, 0x8888, 0xa0a0], true), ([0xff, 0x8888, 0xa0a0, 0xaaff], true), ([0xaa, 0xff, 0x8888, 0xc0c0], true), ([0xff, 0x8888, 0xa0a0, 0xccff], true), ([0x8888, 0xa8a8, 0xecec, 0xfcfc], false), ([0x8880, 0xa0a0, 0xaaa0, 0xfff0], false), ([0x8888, 0xa8a8, 0xfcfc, 0xffa8], false), ([0x8888, 0xa8a8, 0xfcfc, 0xfefe], false), ([0x8888, 0xa8a8, 0xfc00, 0xfcfc], false), ([0x8888, 0xa8a8, 0xfcfc, 0xfffc], false), ([0x8888, 0xa8a8, 0xfafa, 0xfcfc], false), ([0x8888, 0xa8a8, 0xfcfc, 0xffaa], false), ([0x8888, 0xa8a8, 0xfcfc, 0xffcc], false), ([0x8888, 0xa8a8, 0xf000, 0xfcfc], false), ([0x8888, 0xa8a8, 0xfcfc, 0xfff0], false), ([0xfff, 0xf000, 0xf0a0, 0xffaa], true), ([0x3ff, 0xcc00, 0xfc00, 0xfcfc], true), ([0xf, 0xa0a0, 0xaaa0, 0xfff0], true), ([0xff, 0xaa00, 0xee00, 0xeeee], true), ([0xff, 0xaa00, 0xaa88, 0xffcc], true), ([0xff, 0x8888, 0xaa88, 0xffcc], true), ([0xff, 0x8888, 0xa8a8, 0xfcfc], true), ([0x8888, 0xf0a0, 0xffaa, 0xffee], false), ([0x8888, 0xfafa, 0xfefe, 0xfffa], false), ([0x8888, 0xf0e0, 0xffaa, 0xffee], false), ([0x8888, 0xfafa, 0xfefe, 0xfffe], false), ([0x8888, 0xfafa, 0xfefe, 0xffaa], false), ([0x8888, 0xfafa, 0xfcfc, 0xfefe], false), ([0x8888, 0xfafa, 0xfefe, 0xffcc], false), ([0x8888, 0xf000, 0xfafa, 0xfefe], false), ([0x8888, 0xfafa, 0xfefe, 0xfff0], false), ([0xfff, 0xf000, 0xfafa, 0xfffa], true), ([0xf, 0xa0a0, 0xfff0, 0xfffa], true), ([0x3, 0xc0c0, 0xffcc, 0xfffc], true)]

set_option maxRecDepth 100000 in
private theorem chkB4 : B4.all (chkB bad4 bad5 bad6) = true := by decide +kernel

private def B5 : List (List ℕ × Bool) := [([0xff, 0xaa00, 0xffcc, 0xffee], true), ([0xff, 0xaa00, 0xeeee, 0xffee], true), ([0xff, 0x8888, 0xffaa, 0xffee], true), ([0xff, 0x8888, 0xfafa, 0xfefe], true), ([0x8888, 0xf0a0, 0xf8a8, 0xffaa], false), ([0x8888, 0xf0a0, 0xfaaa, 0xffaa], false), ([0x8880, 0xa0a0, 0xccc0, 0xfff0], false), ([0x8888, 0xf0a0, 0xfcec, 0xffaa], false), ([0x8888, 0xf0a0, 0xffa0, 0xffaa], false), ([0x8888, 0xf0a0, 0xffaa, 0xfffa], false), ([0x8888, 0xf0a0, 0xfafa, 0xffaa], false), ([0x8888, 0xf0a0, 0xfcfc, 0xffaa], false), ([0x8888, 0xf0a0, 0xffaa, 0xffcc], false), ([0x8888, 0xf0a0, 0xffaa, 0xfff0], false), ([0xfff, 0xa8a8, 0xf000, 0xfcfc], true), ([0x3ff, 0x8888, 0xfc00, 0xfcfc], true), ([0xf, 0xa0a0, 0xccc0, 0xfff0], true), ([0xff, 0xaa00, 0xccc0, 0xfff0], true), ([0xff, 0xa8a8, 0xcc00, 0xfcfc], true), ([0xff, 0x8888, 0xfa00, 0xfafa], true), ([0xff, 0x8888, 0xf0a0, 0xffaa], true), ([0x8888, 0xaaa8, 0xfcfc, 0xfffc], false), ([0x8888, 0xfafa, 0xfffa, 0xfffe], false), ([0x8888, 0xfafa, 0xffaa, 0xfffa], false), ([0x8888, 0xfafa, 0xfcfc, 0xfffa], false), ([0x8888, 0xfafa, 0xffcc, 0xfffa], false), ([0x8888, 0xfafa, 0xfff0, 0xfffa], false), ([0xfff, 0xf000, 0xfafa, 0xfefe], true), ([0xf, 0xa0a0, 0xfff0, 0xfffc], true), ([0x3, 0x8888, 0xfcfc, 0xfffc], true), ([0xff, 0xaa00, 0xffcc, 0xfffc], true), ([0xff, 0xaa00, 0xeeee, 0xfefe], true), ([0xff, 0x8888, 0xffaa, 0xfffa], true), ([0xff, 0x8888, 0xfafa, 0xfffa], true), ([0x8888, 0xfaaa, 0xfafa, 0xffaa], false), ([0x8888, 0xfafa, 0xfcfc, 0xffaa], false), ([0x8888, 0xf000, 0xfafa, 0xfcfc], false), ([0x8888, 0xfafa, 0xffaa, 0xfff0], false), ([0xfff, 0xf000, 0xfafa, 0xfcfc], true), ([0xf, 0xa0a0, 0xfcfc, 0xfff0], true), ([0xff, 0xaa00, 0xffcc, 0xfff0], true), ([0xff, 0xaa00, 0xeeee, 0xfafa], true), ([0xff, 0x8888, 0xfafa, 0xffaa], true), ([0x8888, 0xfafa, 0xfcfc, 0xfff0], false), ([0xfff, 0xf000, 0xfafa, 0xffaa], true), ([0xf, 0xa0a0, 0xffaa, 0xfff0], true), ([0xff, 0xaa00, 0xeeee, 0xffcc], true), ([0xff, 0x8888, 0xffaa, 0xffcc], true), ([0xff, 0x8888, 0xfafa, 0xfcfc], true), ([0x8888, 0xfac8, 0xfafa, 0xffcc], false), ([0x8888, 0xfafa, 0xffcc, 0xfffe], false), ([0x8888, 0xf000, 0xfafa, 0xffcc], false), ([0x8888, 0xfafa, 0xffcc, 0xfff0], false), ([0xfff, 0xf000, 0xfafa, 0xffcc], true), ([0xf, 0xa0a0, 0xeeee, 0xfff0], true), ([0xff, 0xaa00, 0xeeee, 0xfff0], true), ([0xff, 0x8888, 0xfafa, 0xffcc], true), ([0x8000, 0x8888, 0xf000, 0xfafa], false), ([0x8888, 0xf000, 0xf888, 0xfafa], false), ([0xfff, 0x8888, 0xf000, 0xfafa], true), ([0xf, 0xa0a0, 0xcc00, 0xfff0], true), ([0xff, 0x8888, 0xf000, 0xffaa], true), ([0xff, 0x8888, 0xf000, 0xfafa], true), ([0x8880, 0x8888, 0xfafa, 0xfff0], false), ([0x8888, 0xfafa, 0xfff0, 0xfff8], false), ([0x8888, 0xfaf0, 0xfafa, 0xfff0], false), ([0x8888, 0xaaa0, 0xfafa, 0xfff0], false), ([0x8888, 0xaaa0, 0xfcfc, 0xfff0], false), ([0x8888, 0xfafa, 0xfff0, 0xfffc], false), ([0xfff, 0xeeee, 0xf000, 0xfafa], true), ([0xf, 0xa0a0, 0xffcc, 0xfff0], true), ([0xf, 0x8888, 0xfafa, 0xfff0], true), ([0xff, 0xaa00, 0xfcfc, 0xffcc], true), ([0xff, 0xaa00, 0xeeee, 0xfcfc], true), ([0xff, 0x8888, 0xffaa, 0xfff0], true), ([0xff, 0x8888, 0xfafa, 0xfff0], true), ([0xafa, 0xfff, 0xf000, 0xfafa], true), ([0xaaa, 0xfff, 0xf000, 0xfafa], true), ([0xfff, 0xafff, 0xf000, 0xfafa], true), ([0xaaa, 0xfff, 0xf000, 0xfcfc], true), ([0xfff, 0xafff, 0xf000, 0xfcfc], true), ([0xaa, 0x55ff, 0xaa00, 0xeeee], true), ([0xaa, 0x55ff, 0xaa00, 0xffcc], true), ([0xf, 0xa0a0, 0xa0af, 0xfff0], true), ([0xa, 0xf, 0xa0a0, 0xfff0], true), ([0xf, 0xa0a0, 0xaaaf, 0xfff0], true), ([0xa, 0xf, 0xc0c0, 0xfff0], true), ([0xf, 0xa0a0, 0xcccf, 0xfff0], true), ([0xf, 0xa0a0, 0xf0ff, 0xfff0], true), ([0xf, 0xa0a0, 0xff0f, 0xfff0], true), ([0xff, 0xaa00, 0xaaff, 0xffcc], true), ([0xaa, 0xff, 0xcc00, 0xffaa], true), ([0xaa, 0xff, 0xaa00, 0xffcc], true), ([0xff, 0xaa00, 0xccff, 0xffcc], true), ([0xaa, 0xff, 0xcc00, 0xfff0], true), ([0xff, 0xaa00, 0xccff, 0xfff0], true), ([0xff, 0xaa00, 0xaaff, 0xeeee], true), ([0xee, 0xff, 0xaa00, 0xeeee], true), ([0xff, 0xaa00, 0xeeee, 0xeeff], true), ([0xaa, 0xff, 0xaa00, 0xeeee], true), ([0xaa, 0xff, 0xcc00, 0xeeee], true), ([0xff, 0xaa00, 0xccff, 0xeeee], true), ([0xaa, 0xff, 0xcc00, 0xfcfc], true), ([0xff, 0xaa00, 0xccff, 0xfafa], true), ([0x88, 0xff, 0x8888, 0xffaa], true), ([0xff, 0x8888, 0x88ff, 0xffaa], true), ([0xaa, 0xff, 0x8888, 0xffaa], true), ([0xff, 0x8888, 0xaaff, 0xffaa], true), ([0xaa, 0xff, 0x8888, 0xffcc], true), ([0xff, 0x8888, 0xaaff, 0xffcc], true), ([0xaa, 0xff, 0xc0c0, 0xffcc], true), ([0xff, 0x8888, 0xf0ff, 0xffaa], true), ([0x88, 0xff, 0x8888, 0xfafa], true), ([0xff, 0x8888, 0x88ff, 0xfafa], true), ([0xee, 0xff, 0xa0a0, 0xeeee], true), ([0xff, 0x8888, 0xfafa, 0xfaff], true), ([0xaa, 0xff, 0x8888, 0xfafa], true), ([0xff, 0x8888, 0xaaff, 0xfafa], true), ([0xaa, 0xff, 0x8888, 0xfcfc], true), ([0xff, 0x8888, 0xaaff, 0xfcfc], true), ([0xaa, 0xff, 0xc0c0, 0xeeee], true), ([0xff, 0x8888, 0xf0ff, 0xfafa], true), ([0x8000, 0x8888, 0xf000, 0xf888], false), ([0x7fff, 0x8000, 0x8888, 0xf000], true), ([0xfff, 0x8000, 0x8888, 0xf000], true), ([0xff, 0x8000, 0x8888, 0xf000], true), ([0x8888, 0xa888, 0xf000, 0xf888], false), ([0xfff, 0x8888, 0xf000, 0xf888], true)]

set_option maxRecDepth 100000 in
private theorem chkB5 : B5.all (chkB bad4 bad5 bad6) = true := by decide +kernel

private def B6 : List (List ℕ × Bool) := [([0x777, 0x8888, 0xf000, 0xf888], true), ([0xff, 0x8888, 0xf000, 0xf888], true), ([0x888, 0xfff, 0x8888, 0xf000], true), ([0xfff, 0x8888, 0x8fff, 0xf000], true), ([0xaaa, 0xfff, 0x8888, 0xf000], true), ([0xfff, 0x8888, 0xafff, 0xf000], true), ([0xaa, 0x55ff, 0xaa00, 0xc0c0], true), ([0x88, 0xff, 0x8888, 0xf000], true), ([0xff, 0x8888, 0x88ff, 0xf000], true), ([0xff, 0x8888, 0xf000, 0xf0ff], true), ([0xaa, 0xff, 0x8888, 0xf000], true), ([0xff, 0x8888, 0xaaff, 0xf000], true), ([0xaa, 0xff, 0xaa00, 0xc0c0], true), ([0x8880, 0x8888, 0xf8f0, 0xfff0], false), ([0x8880, 0x8888, 0xfff0, 0xfff8], false), ([0x8880, 0x8888, 0xaaa0, 0xfff0], false), ([0x8880, 0x8888, 0xfff0, 0xfffa], false), ([0x1fff, 0xe000, 0xeeee, 0xf000], true), ([0xfff, 0xe000, 0xeeee, 0xf000], true), ([0xf, 0x8880, 0x8888, 0xfff0], true), ([0xff, 0xa800, 0xaa00, 0xfcfc], true), ([0xff, 0x8880, 0x8888, 0xfff0], true), ([0x8888, 0xaaa0, 0xfff0, 0xfff8], false), ([0x8888, 0xfff0, 0xfff8, 0xfffa], false), ([0x8888, 0xaaa8, 0xfff0, 0xfff8], false), ([0xfff, 0xeeee, 0xf000, 0xfeee], true), ([0xf, 0x8888, 0xfff0, 0xfff8], true), ([0x7, 0x8888, 0xfff0, 0xfff8], true), ([0xff, 0xaa00, 0xfcfc, 0xfefc], true), ([0xff, 0x8888, 0xfff0, 0xfff8], true), ([0x8888, 0xaaa0, 0xaaa8, 0xfff0], false), ([0x8888, 0xaaa0, 0xeeec, 0xfff0], false), ([0x8888, 0xaaa0, 0xfaf0, 0xfff0], false), ([0x8888, 0xaaa0, 0xfff0, 0xfffa], false), ([0x8888, 0xaaa0, 0xccc0, 0xfff0], false), ([0x8888, 0xaaa0, 0xfff0, 0xfffc], false), ([0xfff, 0xe0e0, 0xeeee, 0xf000], true), ([0x3ff, 0xaa00, 0xfc00, 0xfcfc], true), ([0xf, 0x8888, 0xaaa0, 0xfff0], true), ([0xff, 0xaa00, 0xfc00, 0xfcfc], true), ([0xff, 0xa8a8, 0xaa00, 0xfcfc], true), ([0xff, 0x8888, 0xaaa0, 0xfff0], true), ([0x8888, 0xfff0, 0xfffa, 0xfffc], false), ([0x8888, 0xaaa8, 0xfff0, 0xfffc], false), ([0x8888, 0xfff0, 0xfffa, 0xfffe], false), ([0xfff, 0xeeee, 0xf000, 0xfefe], true), ([0xf, 0x8888, 0xfff0, 0xfffa], true), ([0x3, 0x8888, 0xfff0, 0xfffc], true), ([0xff, 0xaa00, 0xfcfc, 0xfffc], true), ([0xff, 0xaa00, 0xfcfc, 0xfefe], true), ([0xff, 0x8888, 0xfff0, 0xfffa], true), ([0xeee, 0xfff, 0xeeee, 0xf000], true), ([0xfff, 0xeeee, 0xefff, 0xf000], true), ([0xaaa, 0xfff, 0xeeee, 0xf000], true), ([0xfff, 0xafff, 0xeeee, 0xf000], true), ([0xaa, 0x55ff, 0xaa00, 0xfcfc], true), ([0x8, 0xf, 0x8888, 0xfff0], true), ([0xf, 0x8888, 0x888f, 0xfff0], true), ([0xa, 0xf, 0x8888, 0xfff0], true), ([0xf, 0x8888, 0xaaaf, 0xfff0], true), ([0xf, 0x8888, 0xf0ff, 0xfff0], true), ([0xff, 0xaa00, 0xaaff, 0xfcfc], true), ([0xee, 0xff, 0xeeee, 0xf000], true), ([0xff, 0xaa00, 0xfcfc, 0xfcff], true), ([0xaa, 0xff, 0xaa00, 0xfcfc], true), ([0xaa, 0xff, 0xcc00, 0xfafa], true), ([0xff, 0xaa00, 0xccff, 0xfcfc], true), ([0x88, 0xff, 0x8888, 0xfff0], true), ([0xff, 0x8888, 0x88ff, 0xfff0], true), ([0xaa, 0xff, 0xc0c0, 0xffaa], true), ([0xaa, 0xff, 0x8888, 0xfff0], true), ([0xff, 0x8888, 0xaaff, 0xfff0], true), ([0xff, 0x8888, 0xf0ff, 0xfff0], true), ([0x888, 0xaaa, 0xfff, 0xf000], true), ([0xaaa, 0xfff, 0xceee, 0xf000], true), ([0x88, 0x22aa, 0x33ff, 0xcc00], true), ([0xaaa, 0xfff, 0xafff, 0xf000], true), ([0xaaa, 0xccc, 0xfff, 0xf000], true), ([0xaaa, 0xfff, 0xcfff, 0xf000], true), ([0xaa, 0x44cc, 0x55ff, 0xaa00], true), ([0xfff, 0xafff, 0xcfff, 0xf000], true), ([0xaa, 0x55ff, 0xaa00, 0xddff], true), ([0xfff, 0x8aaa, 0xcfff, 0xf000], true), ([0xfff, 0xafff, 0xefff, 0xf000], true), ([0xfff, 0xa0f0, 0xafff, 0xf000], true), ([0x88, 0xaa, 0x55ff, 0xaa00], true), ([0xaa, 0x55ff, 0xaa00, 0xccee], true), ([0xaa, 0x5500, 0x55ff, 0xaa00], true), ([0xaa, 0xff, 0xaa00, 0xaaff], true), ([0xaa, 0xff, 0xcc00, 0xccff], true), ([0xff, 0xaa00, 0xaaff, 0xccff], true), ([0xff, 0x88aa, 0xcc00, 0xccff], true), ([0xff, 0xaa00, 0xaaff, 0xeeff], true), ([0x88, 0xaa, 0xff, 0xaa00], true), ([0xaa, 0xff, 0xaa00, 0xccee], true), ([0xaa, 0xcc, 0xff, 0xaa00], true), ([0xaa, 0xff, 0xaa00, 0xccff], true), ([0xaa, 0xff, 0xcc00, 0xccaa], true), ([0x88, 0xaa, 0xff, 0xcc00], true), ([0xaa, 0xff, 0xcc00, 0xccee], true), ([0x88, 0xaa, 0xff, 0xf000], true), ([0xaa, 0xff, 0xcc00, 0xf0fa], true), ([0xaa, 0xff, 0xaaff, 0xcc00], true), ([0xaa, 0xcc, 0xff, 0xf000], true), ([0xaa, 0xff, 0xcc00, 0xf0ff], true), ([0xff, 0xaa00, 0xccff, 0xf0ff], true), ([0xff, 0xaa00, 0xccff, 0xeeff], true), ([0xff, 0x88aa, 0xaa00, 0xccff], true), ([0xff, 0x88aa, 0xccff, 0xf000], true), ([0xff, 0xaa00, 0xccff, 0xfcff], true), ([0x80, 0x88, 0xff, 0x8888], true), ([0x88, 0xff, 0x8888, 0xf0f8], true), ([0x88, 0xff, 0x8888, 0x88ff], true), ([0x88, 0xaa, 0xff, 0x8888], true), ([0x88, 0xff, 0x8888, 0xaaff], true), ([0x88, 0xf0, 0xff, 0x8888], true), ([0x88, 0xff, 0x8888, 0xf0ff], true), ([0xaa, 0xff, 0x8888, 0x88ff], true), ([0xff, 0x8888, 0x88ff, 0xaaff], true), ([0xaa, 0xff, 0xc0c0, 0xc0ff], true), ([0xff, 0x8888, 0x88ff, 0xf0ff], true), ([0xff, 0x8888, 0x88aa, 0x88ff], true), ([0xff, 0x80aa, 0xc0c0, 0xc0ff], true), ([0xff, 0x8888, 0x88ff, 0xf8ff], true), ([0xaa, 0xff, 0x8888, 0x88aa], true), ([0xaa, 0xff, 0x8888, 0xccee], true), ([0x88, 0xaa, 0xff, 0xa0a0], true), ([0xaa, 0xff, 0x8888, 0xf0fa], true)]

set_option maxRecDepth 100000 in
private theorem chkB6 : B6.all (chkB bad4 bad5 bad6) = true := by decide +kernel

private def B7 : List (List ℕ × Bool) := [([0xaa, 0xff, 0x8888, 0xaaff], true), ([0xaa, 0xcc, 0xff, 0x8888], true), ([0xaa, 0xff, 0x8888, 0xccff], true), ([0xaa, 0xcc, 0xff, 0xa0a0], true), ([0xaa, 0xff, 0x8888, 0xf0ff], true), ([0xff, 0x8888, 0xaaff, 0xccff], true), ([0xaa, 0xff, 0xc0c0, 0xccff], true), ([0xff, 0x8888, 0xaaff, 0xf0ff], true), ([0xff, 0x8888, 0x88aa, 0xccff], true), ([0xff, 0x8888, 0xaaff, 0xeeff], true), ([0xff, 0x8888, 0xa0f0, 0xaaff], true), ([0xff, 0x8888, 0xaaff, 0xfaff], true), ([0x80, 0xaa, 0xff, 0xc0c0], true), ([0xaa, 0xff, 0xc0c0, 0xc0ea], true), ([0x88, 0xaa, 0xff, 0xc0c0], true), ([0xaa, 0xff, 0xc0c0, 0xccee], true), ([0xaa, 0xff, 0xaaff, 0xc0c0], true), ([0xff, 0x8088, 0x8888, 0xf0ff], true), ([0xff, 0x8888, 0xf0ff, 0xf8ff], true), ([0xff, 0x8888, 0xa0aa, 0xf0ff], true), ([0xff, 0x8888, 0xf0ff, 0xfaff], true), ([0xa8a8, 0xecec, 0xf8f8, 0xfcfc], false), ([0x8880, 0xaaa0, 0xfaf0, 0xfff0], false), ([0xa8a8, 0xecec, 0xfcfc, 0xffa8], false), ([0xa8a8, 0xecec, 0xeeee, 0xfcfc], false), ([0xa8a8, 0xc8c8, 0xf8f8, 0xfafa], false), ([0xa888, 0xf0c0, 0xfccc, 0xffcc], false), ([0xa8a8, 0xecec, 0xfcfc, 0xffec], false), ([0xa8a8, 0xecec, 0xfcfc, 0xfefe], false), ([0xa8a8, 0xecec, 0xfc00, 0xfcfc], false), ([0xa8a8, 0xecec, 0xfcfc, 0xfffc], false), ([0xa8a8, 0xecec, 0xfafa, 0xfcfc], false), ([0xa8a8, 0xecec, 0xfcfc, 0xffaa], false), ([0xa8a8, 0xecec, 0xfcfc, 0xffcc], false), ([0xa8a8, 0xecec, 0xfcfc, 0xfff0], false), ([0x3ff, 0xfc00, 0xfccc, 0xfcfc], true), ([0x3f, 0xccc0, 0xffc0, 0xfff0], true), ([0xf, 0xaaa0, 0xfaf0, 0xfff0], true), ([0xff, 0xee00, 0xeeaa, 0xeeee], true), ([0xff, 0xaa88, 0xff88, 0xffcc], true), ([0xff, 0xaa88, 0xeecc, 0xffcc], true), ([0xff, 0xa8a8, 0xecec, 0xfcfc], true), ([0x8080, 0x8880, 0xaaa0, 0xfff0], false), ([0x8880, 0xaaa0, 0xf8f0, 0xfff0], false), ([0x8880, 0xaaa0, 0xeeec, 0xfff0], false), ([0x8880, 0xaaa0, 0xfff0, 0xfffa], false), ([0x8880, 0xaaa0, 0xccc0, 0xfff0], false), ([0x8880, 0xaaa0, 0xfff0, 0xfffc], false), ([0x8880, 0xaaa0, 0xeeee, 0xfff0], false), ([0x8880, 0xaaa0, 0xfafa, 0xfff0], false), ([0x8880, 0xaaa0, 0xfcfc, 0xfff0], false), ([0x1fff, 0xe000, 0xe0e0, 0xeeee], true), ([0x3ff, 0xa800, 0xfc00, 0xfcfc], true), ([0xf, 0x8880, 0xaaa0, 0xfff0], true), ([0xff, 0xa800, 0xfc00, 0xfcfc], true), ([0xff, 0xa800, 0xa8a8, 0xfcfc], true), ([0xff, 0x8880, 0xaaa0, 0xfff0], true), ([0xa8a8, 0xfca8, 0xfcfc, 0xffa8], false), ([0xa8a8, 0xfcfc, 0xffa8, 0xfffc], false), ([0xa8a8, 0xfcfc, 0xfefe, 0xffa8], false), ([0xa8a8, 0xfc00, 0xfcfc, 0xfeaa], false), ([0xa8a8, 0xaaa8, 0xfcfc, 0xffa8], false), ([0xa8a8, 0xfcfc, 0xffa8, 0xffaa], false), ([0xa8a8, 0xcc88, 0xfcf8, 0xffaa], false), ([0xa8a8, 0xfcfc, 0xffa8, 0xffec], false), ([0xa8a8, 0xeeee, 0xfcfc, 0xffa8], false), ([0xa8a8, 0xfcfc, 0xffa8, 0xffcc], false), ([0x3ff, 0xfc00, 0xfcfc, 0xfeaa], true), ([0xf, 0xaaa0, 0xeeec, 0xfff0], true), ([0x1f, 0xe0e0, 0xeeee, 0xffe0], true), ([0xff, 0xee00, 0xeeee, 0xfef0], true), ([0xff, 0xaa88, 0xfaf8, 0xffcc], true), ([0xff, 0xa8a8, 0xfcfc, 0xffa8], true), ([0xa8a8, 0xfc00, 0xfcfc, 0xfefe], false), ([0xa8a8, 0xfcfc, 0xfefe, 0xfffc], false), ([0xa8a8, 0xfcfc, 0xfe00, 0xfefe], false), ([0xa8a8, 0xfcfc, 0xfefe, 0xfffe], false), ([0xa8a8, 0xeeee, 0xfcfc, 0xfefe], false), ([0xa8a8, 0xfcfc, 0xfefe, 0xffaa], false), ([0xa8a8, 0xfcfc, 0xfefe, 0xffcc], false), ([0x3ff, 0xfc00, 0xfcfc, 0xfffc], true), ([0xf, 0xaaa0, 0xfff0, 0xfffa], true), ([0x3, 0xccc0, 0xfff0, 0xfffc], true), ([0xff, 0xee00, 0xeeee, 0xffee], true), ([0xff, 0xaa88, 0xffcc, 0xffee], true), ([0xff, 0xa8a8, 0xfcfc, 0xfefe], true), ([0xa8a8, 0xfc00, 0xfca8, 0xfcfc], false), ([0xa8a8, 0xeeee, 0xfc00, 0xfcfc], false), ([0xa8a8, 0xfc00, 0xfcfc, 0xffaa], false), ([0x3ff, 0xa8a8, 0xfc00, 0xfcfc], true), ([0xf, 0xaaa0, 0xccc0, 0xfff0], true), ([0xff, 0xa8a8, 0xfc00, 0xfcfc], true), ([0xff, 0xaa88, 0xf0c0, 0xffcc], true), ([0xa8a8, 0xaaa8, 0xfcfc, 0xfffc], false), ([0xa8a8, 0xfcfc, 0xfffc, 0xfffe], false), ([0xa8a8, 0xeeee, 0xfcfc, 0xfffc], false), ([0xa8a8, 0xfcfc, 0xffaa, 0xfffc], false), ([0xa8a8, 0xfcfc, 0xffcc, 0xfffc], false), ([0x3ff, 0xfc00, 0xfcfc, 0xfefe], true), ([0xf, 0xaaa0, 0xfff0, 0xfffc], true), ([0x3, 0xa8a8, 0xfcfc, 0xfffc], true), ([0xff, 0xee00, 0xeeee, 0xfefe], true), ([0xff, 0xaa88, 0xffcc, 0xfffc], true), ([0xff, 0xa8a8, 0xfcfc, 0xfffc], true), ([0xa8a8, 0xc8c8, 0xfafa, 0xfcfc], false), ([0xa8a8, 0xccc0, 0xfcfc, 0xfff0], false), ([0xa8a8, 0xeeee, 0xfcfc, 0xffee], false), ([0xa8a8, 0xeeee, 0xfafa, 0xfcfc], false), ([0xa8a8, 0xeeee, 0xfcfc, 0xffaa], false), ([0xa8a8, 0xeeee, 0xfcfc, 0xffcc], false), ([0xa8a8, 0xeeee, 0xfcfc, 0xfff0], false), ([0x3ff, 0xfc00, 0xfcfc, 0xffcc], true), ([0xf, 0xf0a0, 0xffaa, 0xfff0], true), ([0xf, 0xaaa0, 0xfafa, 0xfff0], true), ([0xff, 0xee00, 0xeeee, 0xffaa], true), ([0xff, 0xaa88, 0xffaa, 0xffcc], true), ([0xff, 0xaa88, 0xeeee, 0xffcc], true), ([0xff, 0xa8a8, 0xeeee, 0xfcfc], true), ([0xa8a8, 0xfca8, 0xfcfc, 0xffaa], false), ([0xa8a8, 0xfcfc, 0xffaa, 0xfffe], false), ([0xa8a8, 0xcc88, 0xfcfc, 0xffaa], false), ([0xa8a8, 0xfcfc, 0xffaa, 0xffee], false), ([0xa8a8, 0xfcfc, 0xffaa, 0xffcc], false), ([0x3ff, 0xfc00, 0xfcfc, 0xffaa], true), ([0xf, 0xaaa0, 0xeeee, 0xfff0], true), ([0xf, 0xe0e0, 0xeeee, 0xfff0], true), ([0xff, 0xee00, 0xeeee, 0xfff0], true), ([0xff, 0xaa88, 0xfafa, 0xffcc], true)]

set_option maxRecDepth 100000 in
private theorem chkB7 : B7.all (chkB bad4 bad5 bad6) = true := by decide +kernel

private def B8 : List (List ℕ × Bool) := [([0xff, 0xa8a8, 0xfcfc, 0xffaa], true), ([0xa888, 0xa8a8, 0xfcfc, 0xffcc], false), ([0xa8a8, 0xfcfc, 0xffcc, 0xffec], false), ([0xa8a8, 0xfccc, 0xfcfc, 0xffcc], false), ([0xa8a8, 0xaa88, 0xfcfc, 0xffcc], false), ([0xa8a8, 0xfcfc, 0xffcc, 0xffee], false), ([0xa8a8, 0xfcfc, 0xffcc, 0xfff0], false), ([0x3ff, 0xeeee, 0xfc00, 0xfcfc], true), ([0xf, 0xaaa0, 0xfcfc, 0xfff0], true), ([0xf, 0xa8a8, 0xfcfc, 0xfff0], true), ([0xff, 0xee00, 0xeeee, 0xfafa], true), ([0xff, 0xaa88, 0xffcc, 0xfff0], true), ([0xff, 0xaa88, 0xfcfc, 0xffcc], true), ([0xff, 0xa8a8, 0xfcfc, 0xffcc], true), ([0xee, 0x11ff, 0xee00, 0xeeee], true), ([0x2aa, 0x3ff, 0xfc00, 0xfcfc], true), ([0x3ff, 0xabff, 0xfc00, 0xfcfc], true), ([0xaa, 0x5ff, 0xfa00, 0xfafa], true), ([0x3ff, 0xcfff, 0xfc00, 0xfcfc], true), ([0xa, 0x555f, 0xaaa0, 0xfff0], true), ([0xf, 0xaaa0, 0xaaaf, 0xfff0], true), ([0xa, 0xf, 0xaaa0, 0xfff0], true), ([0xa, 0xf, 0xccc0, 0xfff0], true), ([0xf, 0xaaa0, 0xcccf, 0xfff0], true), ([0xf, 0xaaa0, 0xf0ff, 0xfff0], true), ([0xff, 0xee00, 0xeeee, 0xeeff], true), ([0xee, 0xff, 0xee00, 0xeeee], true), ([0xaa, 0xff, 0xee00, 0xeeee], true), ([0xff, 0xaaff, 0xee00, 0xeeee], true), ([0xaa, 0xff, 0xfc00, 0xfcfc], true), ([0xff, 0xaaff, 0xfc00, 0xfcfc], true), ([0x88, 0xff, 0xaa88, 0xffcc], true), ([0xff, 0xaa88, 0xaaff, 0xffcc], true), ([0xaa, 0xff, 0xcc88, 0xffaa], true), ([0xaa, 0xff, 0xaa88, 0xffcc], true), ([0xff, 0xaa88, 0xccff, 0xffcc], true), ([0xaa, 0xff, 0xccc0, 0xfff0], true), ([0xff, 0xaa88, 0xf0ff, 0xffcc], true), ([0xa8, 0xff, 0xa8a8, 0xfcfc], true), ([0xff, 0xa8a8, 0xa8ff, 0xfcfc], true), ([0xee, 0xff, 0xe0e0, 0xeeee], true), ([0xff, 0xa8a8, 0xfcfc, 0xfcff], true), ([0xaa, 0xff, 0xa8a8, 0xfcfc], true), ([0xff, 0xa8a8, 0xaaff, 0xfcfc], true), ([0xaa, 0xff, 0xc8c8, 0xfafa], true), ([0xff, 0xa8a8, 0xccff, 0xfcfc], true), ([0xeeee, 0xfeee, 0xfefe, 0xffee], false), ([0xeeee, 0xfefe, 0xffee, 0xfffe], false), ([0xaaa8, 0xfcfc, 0xfefe, 0xfffc], false), ([0xeeee, 0xfafa, 0xfefe, 0xffee], false), ([0xeeee, 0xfefe, 0xffee, 0xfff0], false), ([0xf, 0xfff0, 0xfffa, 0xfffc], true), ([0x3, 0xfcfc, 0xfefe, 0xfffc], true), ([0xff, 0xffaa, 0xffee, 0xfffa], true), ([0xff, 0xeeee, 0xfefe, 0xffee], true), ([0xaaa8, 0xfcfc, 0xfefc, 0xfffc], false), ([0xaaa8, 0xeeec, 0xfcfc, 0xfffc], false), ([0xaaa8, 0xeeec, 0xfff0, 0xfffc], false), ([0xaaa8, 0xfcfc, 0xfffc, 0xfffe], false), ([0xaaa8, 0xeeee, 0xfcfc, 0xfffc], false), ([0xaaa8, 0xeeee, 0xfff0, 0xfffc], false), ([0xaaa8, 0xfcfc, 0xffcc, 0xfffc], false), ([0x1ff, 0xeeee, 0xfe00, 0xfefe], true), ([0xf, 0xaaa8, 0xfff0, 0xfffc], true), ([0x3, 0xaaa8, 0xfcfc, 0xfffc], true), ([0xff, 0xeeee, 0xfe00, 0xfefe], true), ([0xff, 0xaaa8, 0xffcc, 0xfffc], true), ([0xff, 0xaaa8, 0xfcfc, 0xfffc], true), ([0xeeee, 0xfafa, 0xfefe, 0xfffe], false), ([0xeeee, 0xfafa, 0xffee, 0xfffe], false), ([0xeeee, 0xfefe, 0xfff0, 0xfffe], false), ([0xf, 0xfff0, 0xfffa, 0xfffe], true), ([0x3, 0xfcfc, 0xfffc, 0xfffe], true), ([0x1, 0xeeee, 0xfefe, 0xfffe], true), ([0xff, 0xffaa, 0xffee, 0xfffe], true), ([0xff, 0xeeee, 0xffee, 0xfffe], true), ([0xff, 0xeeee, 0xfefe, 0xfffe], true), ([0xeaea, 0xeeee, 0xfafa, 0xfefe], false), ([0xeeee, 0xfafa, 0xfefe, 0xffaa], false), ([0xeeee, 0xfafa, 0xfcfc, 0xfefe], false), ([0xeeee, 0xfafa, 0xfefe, 0xffcc], false), ([0xf, 0xfafa, 0xfff0, 0xfffa], true), ([0x3, 0xfcfc, 0xffcc, 0xfffc], true), ([0xff, 0xffaa, 0xffcc, 0xffee], true), ([0xff, 0xeeee, 0xffaa, 0xffee], true), ([0xff, 0xeeee, 0xfafa, 0xfefe], true), ([0xeaea, 0xeeee, 0xfafa, 0xffee], false), ([0xeeea, 0xeeee, 0xfafa, 0xfffa], false), ([0xeeee, 0xfafa, 0xffee, 0xfffa], false), ([0xeeee, 0xfafa, 0xfcfc, 0xffee], false), ([0xeeee, 0xfafa, 0xffcc, 0xfffa], false), ([0xf, 0xfafa, 0xfff0, 0xfffc], true), ([0xf, 0xfafa, 0xfefe, 0xfff0], true), ([0x3, 0xeeee, 0xfcfc, 0xfffc], true), ([0xff, 0xffaa, 0xffcc, 0xfffa], true), ([0xff, 0xeeee, 0xffaa, 0xfffa], true), ([0xff, 0xeeee, 0xfefe, 0xffaa], true), ([0xff, 0xeeee, 0xfafa, 0xffee], true), ([0xeee0, 0xeeee, 0xfefe, 0xfff0], false), ([0xeeea, 0xeeee, 0xfff0, 0xfffa], false), ([0xeeee, 0xfefe, 0xfff0, 0xfffa], false), ([0xf, 0xeeee, 0xfff0, 0xfffa], true), ([0x3, 0xeeee, 0xfff0, 0xfffc], true), ([0xf, 0xeeee, 0xfefe, 0xfff0], true), ([0xff, 0xeeee, 0xfff0, 0xfffa], true), ([0xff, 0xeeee, 0xffee, 0xfff0], true), ([0xff, 0xeeee, 0xfefe, 0xfff0], true), ([0xa, 0xf, 0xfff0, 0xfffa], true), ([0xf, 0xaaaf, 0xfff0, 0xfffa], true), ([0xa, 0xf, 0xfff0, 0xfffc], true), ([0xf, 0xaaaf, 0xfff0, 0xfffc], true), ([0xf, 0xf0ff, 0xfff0, 0xfffa], true), ([0x3, 0xfcfc, 0xfcff, 0xfffc], true), ([0x2, 0x3, 0xfcfc, 0xfffc], true), ([0x3, 0xaaab, 0xfcfc, 0xfffc], true), ([0x3, 0xcccf, 0xfcfc, 0xfffc], true), ([0x3, 0xcccf, 0xfff0, 0xfffc], true), ([0xaa, 0xff, 0xffaa, 0xffee], true), ([0xee, 0xff, 0xffaa, 0xffee], true), ([0xff, 0xaaff, 0xffaa, 0xffee], true), ([0xaa, 0xff, 0xffcc, 0xffee], true), ([0xff, 0xaaff, 0xffcc, 0xffee], true), ([0xaa, 0xff, 0xffcc, 0xfffc], true), ([0xff, 0xaaff, 0xffcc, 0xfffc], true), ([0xee, 0xff, 0xeeee, 0xffee], true), ([0xff, 0xeeee, 0xeeff, 0xffee], true), ([0xaa, 0xff, 0xeeee, 0xffee], true), ([0xff, 0xaaff, 0xeeee, 0xffee], true)]

set_option maxRecDepth 100000 in
private theorem chkB8 : B8.all (chkB bad4 bad5 bad6) = true := by decide +kernel

private def B9 : List (List ℕ × Bool) := [([0xaa, 0xff, 0xfcfc, 0xfffc], true), ([0xff, 0xaaff, 0xfcfc, 0xfffc], true), ([0xee, 0xff, 0xeeee, 0xfefe], true), ([0xff, 0xeeee, 0xeeff, 0xfefe], true), ([0xfe, 0xff, 0xeeee, 0xfefe], true), ([0xff, 0xeeee, 0xfefe, 0xfeff], true), ([0xaa, 0xff, 0xeeee, 0xfefe], true), ([0xff, 0xaaff, 0xeeee, 0xfefe], true), ([0xaa, 0xff, 0xfcfc, 0xfefe], true), ([0xff, 0xaaff, 0xfcfc, 0xfefe], true), ([0xa888, 0xfccc, 0xfcfc, 0xffcc], false), ([0xeaea, 0xeeee, 0xfafa, 0xffea], false), ([0xeaea, 0xeeee, 0xfafa, 0xffaa], false), ([0xeaea, 0xeeee, 0xfafa, 0xfcfc], false), ([0xeaea, 0xeeee, 0xfafa, 0xffcc], false), ([0x3f, 0xffc0, 0xffcc, 0xfff0], true), ([0xf, 0xfaf0, 0xfafa, 0xfff0], true), ([0xff, 0xff88, 0xffaa, 0xffcc], true), ([0xff, 0xeeaa, 0xeeee, 0xffaa], true), ([0xff, 0xeaea, 0xeeee, 0xfafa], true), ([0xeeee, 0xfafa, 0xfcfc, 0xffaa], false), ([0xf, 0xfafa, 0xfcfc, 0xfff0], true), ([0xff, 0xffaa, 0xffcc, 0xfff0], true), ([0xff, 0xeeee, 0xfafa, 0xffaa], true), ([0xf, 0xfafa, 0xffaa, 0xfff0], true), ([0xff, 0xeeee, 0xffaa, 0xffcc], true), ([0xff, 0xeeee, 0xfafa, 0xfcfc], true), ([0xeee0, 0xeeee, 0xfafa, 0xfff0], false), ([0xeeee, 0xfafa, 0xffcc, 0xfffe], false), ([0xeeee, 0xfafa, 0xffcc, 0xfff0], false), ([0xf, 0xfafa, 0xffcc, 0xfff0], true), ([0xf, 0xeeee, 0xfafa, 0xfff0], true), ([0xff, 0xeeee, 0xffaa, 0xfff0], true), ([0xff, 0xeeee, 0xfafa, 0xffcc], true), ([0xa, 0xf, 0xfafa, 0xfff0], true), ([0xf, 0xfafa, 0xfaff, 0xfff0], true), ([0xf, 0xaaaf, 0xfafa, 0xfff0], true), ([0xa, 0xf, 0xfcfc, 0xfff0], true), ([0xf, 0xaaaf, 0xfcfc, 0xfff0], true), ([0xf, 0xf0ff, 0xfafa, 0xfff0], true), ([0xf, 0xf0ff, 0xffaa, 0xfff0], true), ([0xaa, 0xff, 0xffaa, 0xffcc], true), ([0xff, 0xaaff, 0xffaa, 0xffcc], true), ([0xaa, 0xff, 0xffcc, 0xfff0], true), ([0xff, 0xaaff, 0xffcc, 0xfff0], true), ([0xee, 0xff, 0xeeee, 0xffaa], true), ([0xff, 0xeeee, 0xeeff, 0xffaa], true), ([0xaa, 0xff, 0xeeee, 0xffaa], true), ([0xff, 0xaaff, 0xeeee, 0xffaa], true), ([0xaa, 0xff, 0xeeee, 0xffcc], true), ([0xff, 0xaaff, 0xeeee, 0xffcc], true), ([0xaa, 0xff, 0xfcfc, 0xffcc], true), ([0xff, 0xaaff, 0xfcfc, 0xffcc], true), ([0xee, 0xff, 0xeeee, 0xfafa], true), ([0xff, 0xeeee, 0xeeff, 0xfafa], true), ([0xaa, 0xff, 0xeeee, 0xfafa], true), ([0xff, 0xaaff, 0xeeee, 0xfafa], true), ([0xaa, 0xff, 0xeeee, 0xfcfc], true), ([0xff, 0xaaff, 0xeeee, 0xfcfc], true), ([0xeee0, 0xeeea, 0xeeee, 0xfff0], false), ([0xeee0, 0xeeee, 0xfff0, 0xfffe], false), ([0x357, 0xfca8, 0xfcfc, 0xffaa], true), ([0xf, 0xeee0, 0xeeee, 0xfff0], true), ([0xff, 0xeee0, 0xeeee, 0xfff0], true), ([0xf, 0xeeee, 0xfff0, 0xfffe], true), ([0x1, 0xeeee, 0xfff0, 0xfffe], true), ([0xff, 0xeeee, 0xfff0, 0xfffe], true), ([0xe, 0xf, 0xeeee, 0xfff0], true), ([0xf, 0xeeee, 0xeeef, 0xfff0], true), ([0xa, 0xf, 0xeeee, 0xfff0], true), ([0xf, 0xaaaf, 0xeeee, 0xfff0], true), ([0xf, 0xeeee, 0xf0ff, 0xfff0], true), ([0xee, 0xff, 0xeeee, 0xfff0], true), ([0xff, 0xeeee, 0xeeff, 0xfff0], true), ([0xaa, 0xff, 0xfcfc, 0xffaa], true), ([0xaa, 0xff, 0xeeee, 0xfff0], true), ([0xff, 0xaaff, 0xeeee, 0xfff0], true), ([0xff, 0xaaff, 0xfcfc, 0xffaa], true), ([0x8, 0xa, 0xf, 0xfff0], true), ([0xa, 0xf, 0xccce, 0xfff0], true), ([0xa, 0xf, 0xf0fa, 0xfff0], true), ([0xa, 0xf, 0xaaaf, 0xfff0], true), ([0xa, 0xc, 0xf, 0xfff0], true), ([0xa, 0xf, 0xcccf, 0xfff0], true), ([0xa, 0xf, 0xf0ff, 0xfff0], true), ([0xf, 0xaaaf, 0xcccf, 0xfff0], true), ([0xf, 0xaaaf, 0xf0ff, 0xfff0], true), ([0xf, 0x888a, 0xcccf, 0xfff0], true), ([0xf, 0xaaaf, 0xeeef, 0xfff0], true), ([0xf, 0xaaaf, 0xfaff, 0xfff0], true), ([0xf, 0xf0ff, 0xff0f, 0xfff0], true), ([0xf, 0xa0aa, 0xf0ff, 0xfff0], true), ([0xf, 0xf0ff, 0xfaff, 0xfff0], true), ([0x88, 0xaa, 0xff, 0xffaa], true), ([0xaa, 0xff, 0xccee, 0xffaa], true), ([0xaa, 0xff, 0xaaff, 0xffaa], true), ([0xaa, 0xcc, 0xff, 0xffaa], true), ([0xaa, 0xff, 0xccff, 0xffaa], true), ([0xaa, 0xff, 0xccff, 0xffcc], true), ([0xff, 0xaaff, 0xccff, 0xffaa], true), ([0xff, 0x88aa, 0xccff, 0xffcc], true), ([0xff, 0xaaff, 0xeeff, 0xffaa], true), ([0x88, 0xaa, 0xff, 0xffcc], true), ([0xaa, 0xff, 0xccee, 0xffcc], true), ([0x88, 0xaa, 0xff, 0xfff0], true), ([0xaa, 0xff, 0xccee, 0xfff0], true), ([0xaa, 0xff, 0xaaff, 0xffcc], true), ([0xaa, 0xcc, 0xff, 0xfff0], true), ([0xaa, 0xff, 0xccff, 0xfff0], true), ([0xff, 0xaaff, 0xccff, 0xfff0], true), ([0xff, 0xaacc, 0xaaff, 0xffcc], true), ([0xff, 0x88aa, 0xccff, 0xffaa], true), ([0xff, 0xaaff, 0xeeff, 0xffcc], true), ([0xff, 0x88aa, 0xccff, 0xfff0], true), ([0xff, 0xaaff, 0xeeff, 0xfff0], true), ([0xaa, 0xee, 0xff, 0xeeee], true), ([0xee, 0xff, 0xaaee, 0xeeee], true), ([0xa8, 0xfc, 0xff, 0xfcfc], true), ([0xee, 0xff, 0xeeee, 0xf0fe], true), ([0xee, 0xff, 0xeeee, 0xeeff], true), ([0xee, 0xff, 0xaaff, 0xeeee], true), ([0xaa, 0xfc, 0xff, 0xfcfc], true), ([0xee, 0xff, 0xeeee, 0xf0ff], true), ([0xaa, 0xff, 0xeeee, 0xeeff], true), ([0xff, 0xaaff, 0xeeee, 0xeeff], true), ([0xaa, 0xff, 0xfcfc, 0xfcff], true), ([0xff, 0xaaff, 0xfcfc, 0xfcff], true), ([0xff, 0xa8aa, 0xfcfc, 0xfcff], true)]

set_option maxRecDepth 100000 in
private theorem chkB9 : B9.all (chkB bad4 bad5 bad6) = true := by decide +kernel

private def B10 : List (List ℕ × Bool) := [([0xff, 0xeeee, 0xeeff, 0xfeff], true), ([0x88, 0xaa, 0xff, 0xeeee], true), ([0xaa, 0xff, 0xccee, 0xeeee], true), ([0x88, 0xaa, 0xff, 0xfafa], true), ([0xaa, 0xff, 0xccee, 0xfafa], true), ([0xaa, 0xff, 0xaaff, 0xeeee], true), ([0xaa, 0xcc, 0xff, 0xeeee], true), ([0xaa, 0xff, 0xccff, 0xeeee], true), ([0xaa, 0xcc, 0xff, 0xfafa], true), ([0xaa, 0xff, 0xccff, 0xfafa], true), ([0xff, 0xaaff, 0xccff, 0xeeee], true), ([0xaa, 0xff, 0xccff, 0xfcfc], true), ([0xff, 0xaaff, 0xccff, 0xfafa], true), ([0xff, 0xaaee, 0xaaff, 0xeeee], true), ([0xff, 0x88aa, 0xccff, 0xeeee], true), ([0xff, 0x88aa, 0xccff, 0xfcfc], true), ([0xff, 0xaaff, 0xeeee, 0xfaff], true), ([0xa8, 0xaa, 0xff, 0xfcfc], true), ([0xaa, 0xff, 0xfcfc, 0xfcfe], true), ([0x88, 0xaa, 0xff, 0xfcfc], true), ([0xaa, 0xff, 0xccee, 0xfcfc], true), ([0xaa, 0xff, 0xaaff, 0xfcfc], true), ([0xff, 0xa8fc, 0xaaff, 0xfcfc], true), ([0xff, 0xaaff, 0xfcfc, 0xfeff], true), ([0xff, 0x88aa, 0xccff, 0xfafa], true), ([0xff, 0xaaff, 0xeeff, 0xfcfc], true), ([0x80, 0x88, 0xaa, 0xff], true), ([0x88, 0xaa, 0xff, 0xf0f8], true), ([0x88, 0xaa, 0xff, 0xff88], true), ([0x88, 0xaa, 0xff, 0xccee], true), ([0x88, 0xa0, 0xaa, 0xff], true), ([0x88, 0xaa, 0xff, 0xf0fa], true), ([0x88, 0xaa, 0xff, 0xaaff], true), ([0x88, 0xaa, 0xcc, 0xff], true), ([0x88, 0xaa, 0xff, 0xccff], true), ([0x88, 0xaa, 0xf0, 0xff], true), ([0x88, 0xaa, 0xff, 0xf0ff], true), ([0xaa, 0xff, 0xccee, 0xf0fa], true), ([0xaa, 0xee, 0xff, 0xccee], true), ([0xaa, 0xff, 0xccee, 0xccff], true), ([0xaa, 0xff, 0xaaff, 0xccee], true), ([0xaa, 0xcc, 0xff, 0xaaee], true), ([0xaa, 0xcc, 0xff, 0xf0fa], true), ([0xaa, 0xff, 0xccee, 0xf0ff], true), ([0xaa, 0xff, 0x88aa, 0xccee], true), ([0xaa, 0xff, 0xc0c8, 0xf0fa], true), ([0xaa, 0xff, 0xccee, 0xfcfe], true), ([0xaa, 0xff, 0xccee, 0xffee], true), ([0xaa, 0xcc, 0xff, 0xaaff], true), ([0xaa, 0xff, 0xaaff, 0xccff], true), ([0xaa, 0xff, 0x88cc, 0xaaff], true), ([0xaa, 0xff, 0xaaff, 0xeeff], true), ([0xaa, 0xcc, 0xee, 0xff], true), ([0xaa, 0xcc, 0xf0, 0xff], true), ([0xaa, 0xcc, 0xff, 0xf0ff], true), ([0xaa, 0xff, 0xccff, 0xf0ff], true), ([0xaa, 0xff, 0x88aa, 0xccff], true), ([0xaa, 0xff, 0xccff, 0xeeff], true), ([0xaa, 0xff, 0xc0cc, 0xf0ff], true), ([0xaa, 0xff, 0xccff, 0xfcff], true), ([0xff, 0xaaff, 0xccff, 0xf0ff], true), ([0xff, 0x88ff, 0xaaff, 0xccff], true), ([0xff, 0xaaff, 0xccff, 0xeeff], true), ([0xff, 0x88aa, 0xaaff, 0xccff], true), ([0xff, 0x88aa, 0xccff, 0xf0ff], true), ([0xff, 0xaaff, 0xccff, 0xfaff], true), ([0xff, 0x88aa, 0x88ff, 0xccff], true), ([0xff, 0x88aa, 0xccee, 0xccff], true), ([0xff, 0x8088, 0xa0aa, 0xf0ff], true), ([0xff, 0x88aa, 0xccff, 0xf8fa], true), ([0xff, 0x8800, 0x88aa, 0xccff], true), ([0xff, 0x88aa, 0xccff, 0xeeff], true), ([0xff, 0x88aa, 0xc0f0, 0xccff], true), ([0xff, 0x88aa, 0xccff, 0xfcff], true), ([0xff, 0xaaff, 0xeeff, 0xfaff], true), ([0xff, 0xa8aa, 0xccff, 0xfcff], true), ([0xff, 0xaaff, 0xeeff, 0xfeff], true), ([0xff, 0xaaff, 0xee00, 0xeeff], true)]

set_option maxRecDepth 100000 in
private theorem chkB10 : B10.all (chkB bad4 bad5 bad6) = true := by decide +kernel

private def N4 : List (List (List ℕ × Bool)) := [B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10]

private theorem safe4 : ∀ ch ∈ N4, ∀ R ∈ ch, Safe 2 4 R.2 R.1 := by
  intro ch hch
  simp only [N4, List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fun e he => chkB_sound hbad4 hbad5 hbad6 (List.all_eq_true.1 chkB0 e he)
  · exact fun e he => chkB_sound hbad4 hbad5 hbad6 (List.all_eq_true.1 chkB1 e he)
  · exact fun e he => chkB_sound hbad4 hbad5 hbad6 (List.all_eq_true.1 chkB2 e he)
  · exact fun e he => chkB_sound hbad4 hbad5 hbad6 (List.all_eq_true.1 chkB3 e he)
  · exact fun e he => chkB_sound hbad4 hbad5 hbad6 (List.all_eq_true.1 chkB4 e he)
  · exact fun e he => chkB_sound hbad4 hbad5 hbad6 (List.all_eq_true.1 chkB5 e he)
  · exact fun e he => chkB_sound hbad4 hbad5 hbad6 (List.all_eq_true.1 chkB6 e he)
  · exact fun e he => chkB_sound hbad4 hbad5 hbad6 (List.all_eq_true.1 chkB7 e he)
  · exact fun e he => chkB_sound hbad4 hbad5 hbad6 (List.all_eq_true.1 chkB8 e he)
  · exact fun e he => chkB_sound hbad4 hbad5 hbad6 (List.all_eq_true.1 chkB9 e he)
  · exact fun e he => chkB_sound hbad4 hbad5 hbad6 (List.all_eq_true.1 chkB10 e he)

private def A3_0 : List ((List ℕ × Bool) × ℕ × ℕ) := [(([0x8000, 0x8080, 0x8888], false), 298697107317314550358427570496782441041379994440662759497155346669094010041899826533625079761345350138497913986953293132942567841164726328092354021255036525183685213024651223557941439149193701872408924114951736263651720874922492408918655492573155560762218176551295660207245719378524644714567010909033514563042343222329572686060978069223354925056, 174227069394041902318369902315876293673312),
  (([0x8080, 0x8888, 0xff80], false), 716876430272439618910611576503392362191273929370645513747680570114610070318400541512229381409937833207658104647876824917251467911879777416193692545604684028465064802327717812070735712947382924036608843824869305493337382462708070496973322076122151312083280024620623461437718822720930589321500237535740581839803250374648686618077174779111559659520, 381121905446633935114870853130115135570898),
  (([0x8080, 0x8888, 0xf8f8], false), 1403878090784636290717959028045827300997407176261197494495748575811082112006237045671563929512782416253243320742389030139986201412071552474793868788639118397867024357547467604773331909566713798054054207413821718175065989520118473192816340182505895526462549051653023330350906672531638039909205206454389755590048810112659236567151101741034488463392, 577127539601721124080567321877094411011602),
  (([0x8080, 0x8800, 0x8888], false), 1762315166503984997062321310124075264261439586469298506377672922139096779375498717195121081418761067558062356308930018727466375787944846902264098837776488313041938999047517272921266716310671835066248903982195457060964362108225431522843132301838429762846518847741685173385600521358497840880810650196456955475506576632674862969677595542509269811264, 686019724732804375395672294991426312996754),
  (([0x8080, 0x8888, 0xff88], false), 2180491754801027445747385048797755761919620535148258172731341594551201666198766611558976617754650119372376955445292067943362492819993980491740619181768548645571411291263931814881909498092721831577385297001434982864695677435265167588134285571523336816775444584626662438215489897215357966750860668086865866952481731186138665985608345579185009328224, 860246788936847063698012390521237014579538),
  (([0x8080, 0x8888, 0xeeee], false), 2658407855801596104112877731817482484888108263965535401683528128234417311184355335569608309739681123003008869391988675044806518737298031943227346494636399926081777243333248078990998289396638975952675430479051150207485264232253703126310079685047958320983357371394840716898069991705006329555368489240530643368061049721444672515396549381606103580800, 1034474019296924565000919285498229048740690),
  (([0x8080, 0x8888, 0xa0a0], false), 3048581547612196110411978583448782280563519656700317098915681367161235609943651599269025962285089258565406143663979041196511795346254864582602546518467342072757319447148439097526851735464129797097614344626055537613040508024001568500569835789122121563383825630287542215478582705731693279163903474188810068092759201853659725064894975688143089434784, 1165144442069517992178703491738317318262002),
  (([0x8080, 0x8888, 0xfafa], false), 3524630788788192961054801013007118650329554276906467801664246930574300883517256285836467311211525270175121990178048131447121688658074327648186931540612849786768126258267066968553795146425315547601494607029746914577414378736297328511401313970282365496523004608972164738959183974078316311329727288511025661713482306044457761374065776926025146433728, 1361150076222069841258317274013954844135154),
  (([0x8080, 0x8888, 0xaa00], false), 4032416646056962389408216105492887590078072546830971012003840878418392154219130535796722914406947969244472140681895390703508218461818449172822347892972921901265575691017158581943326609736935563646152445460921676562236995514382988576096568991527621263258517913534013344873436094748961346686596811245321374017972284943502563673093884075708168274144, 1546266508479652186392618955875884664361234),
  (([0x8080, 0x8888, 0xffaa], false), 4450593234395947634225291049260728593996127473422887812827257567334666045605270967570863144286349245721816726052668560480060597101745872846377664570219478958066155577132511433192881143008293833845771124004941468286410473728777388552978497681536178092793318551794199243625298070520733811248401627975553304964110047534231656781385334339425670267136, 1698715335044720000032736277082932406915794),
  (([0x8080, 0x8888, 0xf000], false), 4808961488867083117265744237670891008707840897140317570523952994628614300552690843727276747306401421403746398017430526495194278393312416772640385401130638052713653013364793372820335426526595152062713291010432004228320452946886814199092247403352068495434861515316191798026350932666637312663462108496436025833146781618757002469747049173252021682464, 1818496555918065609742993026367036641514582),
  (([0x8080, 0x8888, 0xfff0], false), 298766385240066612832429949324225549205315737149625006278661899384873241956361970111187163626359265573767081750256117867747413595571288287464931371536085570826966427210860375858807773257284625667657534736874350726934938643042091929661137717187911403974010347298715155424835089336397012115155168971738181860148575110606561758139809218062870118720, 1927388574892321759178833638970519672853906),
  (([0x3fff, 0xc000, 0xc0c0], true), 3556360568340619663742128389513514430151572459870851440268836794896977152467856820459223071201827644438572390286942019484194878028693272262832333614948097207424124774431347802686511516759483054539519310133020033039759069912225852168876777778736135604621266263957873892907376986996948842957483761108060688889252148020051247139298312255778088031816, 0),
  (([0xfff, 0xa000, 0xf000], true), 2718189755401682842326313066346659798396453684219408812615756109480595941495307520834694387349701970810160038517252531348244197506292247477627725715414168422538635307884177607725699498124064295814894313309664867808761816779126385202818544149639060500438890241019252455013313386218882218734466435833591604129327193204567297035883190579920925365984, 0),
  (([0xff, 0x8800, 0xaa00], true), 4570066334432342782101990421133688036236499853511507204039800921107086402613063258075373184734539176736994875936136933286410475293664423615783897078312049147022928353941644002074369926893651766936837811222821930981725191295424662509501137851065309276363789578869520321055860773619000063281375601107930383239185853116465636406795907154558742173568, 0),
  (([0xff, 0x8800, 0x8888], true), 5257072552493360459507397441856253088801656572870331830537083692834650438871547573128466602533687117983282625350370811495043043367437612233825028774541394908451170831745161484853339119678632338145487041262295679458012569140490019800527200993240964858434747020334753264853602383289963771119194946042235184807139561242269542844888679373203893655648, 0),
  (([0xff, 0x8080, 0x8888], true), 5286942309018880930689946420606532958067244750351037981085417808691735054899484312158380125778946437959239075518818692928097385629420805853904425932360954585982743099346587228970122679911380508966942431189637010502046227688691164733738567239274271021759151186676978584844445526164625687697610693194878341054855042114983009753959943250951664572704, 0),
  (([0x8888, 0xf8f8, 0xff88], false), 6481736663451684755225713574835782719218521902965299282554231365159821258373645759166667910122211128676204448804213637911062941190385927204238634230805280899180569538291343544715056981272562895273997240371920003721840582971738750882462612697889224894102296252236039480913560283766647741099174743278367632176586681824351504049443048280993013171360, 2406513624538569700776709291430179576617808),
  (([0x8888, 0xa8a8, 0xf8f8], false), 7109001545979506716899649877272873851842124577939190541089777213151759165108850629427653543283728214911710616414145578132948423668623793485383076622970662850303024864853657174967176364178944132417132373337275400902959891298466959744241993679154268986105149678814941581053378998540342058803603484051693463118148448126930887946539064615716064855232, 2667854303922651101044581454371470641012208),
  (([0x8888, 0xf8f8, 0xfafa], false), 7766136184797914238191880646572707328236124172300620487469150171814439667402503658923697943458801977090947828854877381831968467061164528035365888015560164707386807689470285710147149121727588907964037825563285417998616546577045657350362548933972646221560439858830700423900797485152718303937949084670897621844178712736060041154544220304021953447136, 2907416745667757665335857070658192470581424),
  (([0x8888, 0xf080, 0xff88], false), 8303789291444775746449314331607465663778792162806457912986386645720119452821380033880789201901802346814798406253134706272436338579161562295687705962753052172370047876667931154640293300631355724053476468872421307534469176601669860453595401129633458311420722308837391282508446155149136749843972928942617835347546814028582174020645588849087790188608, 3092533177926370024955224898750666940424944),
  (([0x8888, 0xf8f8, 0xfff8], false), 8721968386716901872075069868464748517244749001223260995930472398909454790737401731462877229111241840804878047872612341834432607399168040847439615628452399984861144322340255549932901011119395604681439797221260189359557252920552529303137943433100461645617776725355171459354349384300591007449373461761209256837664441786217105169463146593530748601632, 3244982004490407862795902301395406705271984),
  (([0x8888, 0xeeee, 0xf8f8], false), 9199884487675743705727426626591945440939421331256307385597966414549118855353862412455165088553381634965094157224359143556958010956642587461425553665445002658482551414644241581953534478560596156037247968099976964311205791997673352895553005656621358157363667845331554459101620898479050011383494855495357975244222525079323945997540533003633792386368, 3419209234850485364098809196372458868844208),
  (([0x8888, 0xa0a0, 0xecec], false), 9647930860808938702905391575030323111440261920456471711302426414714491632331343003486992656828979865412628853274094658400131938411795869392868744800765111722588263064869422397695275704974082378137249675789863262235240861295624130489790860181434592021764385193979919654028179192946970358803067722452527561312618606260821767418537311093561126552928, 3593436465210562826716089863681166986061968),
  (([0x8888, 0xa0a0, 0xff88], false), 10125847117882136220371662969021699430344503843425064058476064975231931905445382748826939976994956640659014874846685563907246425935421872149953063369496804175312858611552854672973526059481266399555688213025181223563773063241951512822565687840780274192876703641433723513338018422756032806421284370343450322463552967204764805828052786957535261231264, 3767663695570640328033754379097060785400464),
  (([0x8888, 0xf8f8, 0xffaa], false), 10573893277931108525242142381668025413710046536649000340494766412555743830828783252210959880189372906248695254660399537831003254985803967528757780094732057490920805323769400891348562405777723273588060431841227575039955528623890140128694754642714213769739226146617425532089600539979009294610615890029296736779640132171181667143269521893083339294112, 3931001724033212985490508866750105894661232),
  (([0x8888, 0xf000, 0xf8f8], false), 10917394336000166145848833947101244214151305889636638800641455671405203908777011054467974720133790118512608990761384171418769962522441678152550825168798585072850139716631489441229534274084244991069554693646030368430958204166215469529180264963877960089737170502643611755742179030213271782509995243208080551527271695221403698154480676869000052878656, 4039893743009291438461301583739678346980816),
  (([0x8888, 0xf8f8, 0xfff0], false), 11111546384668376463491678931716181128846179142881642482532210457646933751182634203101759741113971466148274226951609440143883208528888804779801666316480709072764462908827845427339257654478697088778732483316439310281131303904165312912118856623578709114032525937416476427058554456332005838575270257036882689560854443372211460671784037791767325585024, 4148785761983309900997060507459066732359440),
  (([0xfff, 0xf000, 0xfaaa], true), 9229787971250768965008345972039725567128828593293464856798647119443250703436813242693459915783589831399908723232185442489438591730258392964398464529669457589132999972902958090979978388678488587114787456206805034829092328657383594278693872791006553301754442911528165837178204670360177067707331064785002365475588849867923775169481116698689916645312, 0),
  (([0x3f, 0xc0c0, 0xffc0], true), 7827772182208779991789532309177208235246343879138532055633708719053559233409624080299576653992328933473177917434580639429506542233942980147402135592707637577171108162906626305388975488797244028136969116527756716418366777952951735879727230565114642497998210812349717917777699141424929757006039199128434557295892375365022093050474596075645024874592, 0),
  (([0xff, 0xaa00, 0xeecc], true), 10693365950245601307430517130762236797637616055080169524776242610366779113078912503560625341581429288683318551057266155596707013117996802884508948752205558320975645445236962047831012679161980549552493427013151391876052029153275151020457049529372060761625002549325751172281627827232578859171861540341426937434828024503128915874219619292561652330784, 0),
  (([0xff, 0x8888, 0xff88], true), 11350502839287417463870175140440800850394682419719079529499386113363219392958782897761371950588850317530706553427289197941549219655801808512536790857572118971401938711387978016574644423215680429194325695908875940543203495387569668849714059944124915933311882860274522137199757488187372584213800971464872040221289359041458618321141979786050894049792, 0),
  (([0xff, 0x8888, 0xf8f8], true), 11380372596251068692256504671684449998804960221853731952863432347586749614536689564890761015593185576824130818247810694366731554076850267521904843174729317237704177279181411629481751186567888610922188742059095667959479775656940408972620861773373511000292579260685048511560263847149429655923983632437243879081545404587227312179307787339562494210752, 0),
  (([0x8888, 0xe0e0, 0xeeee], false), 12724515960131880372579268284241983919654650777079291273504049898841249999996034422371886664432043977536402271572928487289223528528509616425503734847246325244351323873703986373625675651421605665761987320241353172308588048084370597244433554604200916468009054871358116884806052532408850286639317758930887104927269839983041771578846354069740547213824, 4704135058756056936225825631865352366470512),
  (([0x8888, 0xeeee, 0xfefe], false), 13172562076896333775973006389523728161011862275628307380145619120536107609918240901554722913108610955826864585665242805482898903202579305447250575571275111026392337235712734893562769831602628266413994345452595409428525142580220653302872361369729701796499122390841563561734010170351959218887962255600714215832641888171865700764548448906685097970208, 4867473087218629593697337739957372254697296),
  (([0x8888, 0xa0a0, 0xeeee], false), 13650478206339239060008621542331256381456075120925355190838801696453899018414012045498193502743050359930350080844993389584331391245487474158950322359447913136668952824667067322694473728058859388021295804826006091491156379526696999489013502286579976211453282219241811162697640647199602203402060275123445679263637349152300203648542724711692202150528, 5052589519476211900147193803786146963667280),
  (([0x8888, 0xeeee, 0xfafa], false), 14128394278812494557209272340549029833891020133367250885047106550608979829326847254052815424509447684756806768566390906568160621048681211693430629374514193630391122529337529426260712132700688615797385429968459050768822239507998417422402788668776091811995734495665893470946947292006984865101968769299125410395761918205192821738484571594619642448544, 5226816749836289401450100698763096048548688),
  (([0x8888, 0xeeee, 0xf000], false), 14486829987148577835675111487363726756454560395846790299435551530473029148918981718354045358902028069978056046745003327940713393572142197296959870975705375969452003814833996658163717912601844779786103081710812369533742021276361839594956050288415712627201495239428316285869930312414283030464051590958649633512293604342621886955865593982495085313056, 5335708934968402667468094295786808446827728),
  (([0x8888, 0xeeee, 0xfff0], false), 14666047613434657966663590368564041165583303650341048052395222570796441174286629672386450452208993127812575830390880565439401764485520011792618649869791235537976947324591243995258845487679771378299232845843325114293491684881091492616803396916273033654412086709110390089826943661772773168237550480626096204426698291053024782750909691676032495533408, 5455490155839925973835248006391237696306736),
  (([0xfff, 0xf000, 0xfff0], true), 14994617667390453502697224666185916927381825743680112463419665351571390564563143776229162325695276014083982166473839758253620928151664949999234520323705871161730705171501498948237905451034501505142342956118678483976453165866299594535439885130533828967402956652564658733660690737017746136169970641798206154370597136333246545507859511675662010171072, 0),
  (([0xf, 0xf000, 0xfff0], true), 15114096692609300283469970075690533444693418475163426983899334603401678166312098626486616339055625185625647496970798065121505826056602753269212720134238547229354681344539122710100933726696335755316541117258044459198970597891462964738861471541667648153336905141547475014711011770356994478411489240463566196163923107407947829110519826973927812382528, 0),
  (([0xff, 0xaa00, 0xffaa], true), 14249733327294705692232569068838553232949427107157311556151173782054927126832473457216457882549077604399633847492190869647056632049292512921967250349905125563097856450169321055532124902719611743979085604942837887942113990189295608576957934694746301324787363109947548059771724461294059165830093663631300139358858321854402206546431474442485375188928, 0),
  (([0xff, 0x8888, 0xeeee], true), 14964742897659116968897465512383141917582251337106885410806113637466251883786307614426365777179333311298869304532602012805671284141380816877337753554244771494931698391329286923826667752004771248944854132374081792258692771953295898286088852612823952850859531038023053668146925703496446039195084362021738741252143855369452575824677746713803574231104, 0),
  (([0x8888, 0xa0a0, 0xa8a8], false), 15802967491951287546527804138941679985906760979525716497356672099341412008511466072971704489371592272960384980768672552483279337524757398475027397879939267222344471226046977225972602499819292502581476410919819031856905476273743939084661529153168231096585264533075101903392998193075867813672118329087975463382543342493886543113404598002280743046144, 5814833652304086308237995230015577312084560),
  (([0x8888, 0xa0a0, 0xaa00], false), 16012989216005466086718789209078165986166241367077745730479056105724252564500172556575192598719970976225235072782533058446067817615928848753108415016774819788503060748264971625068805618050801898619294782827583262492990599917138301876184140747056944298801578567636235766046990524680941444433479408987090803385152856335141537748320512207961158847520, 5869279827947645340396126268705044192445232),
  (([0x8888, 0xa0a0, 0xffaa], false), 16280883749580845627026470932631491473449632228710250869512845160678093163978346528082562872857510368382282757275539577428213544010897770531030244579062883925925665442867090820853458521789233672383597973946437110137316178636150676681307776848369469744336885152835758363418106248792060311871474163798564791613844259529509097686694225523503032962112, 5989060882664163809541492429810054292194384),
  (([0x8888, 0xa0a0, 0xc0c0], false), 16200605888210191233523241759506378506055906677137152155071144896268471809879476406237360565568277134716017455064442558159420160190396763035765410972540932269476137807510538535174001030224766076140052794200322124202393890166852983381705430727280334093824051606077658902218830808753650474609009020148339686476768514481521339558008221953606950063200, 6021728488356678379721893322950756774069488),
  (([0x8888, 0xa0a0, 0xfcfc], false), 16639315199396984038794759783713353913443927966441894638719045033873586552528356670116208053055673783714788949373605980088790786170039062038119202661831150804104287332251127255535599670068606551737109506395649791686840329428779450945100644285587022261474802161056293118631358959492094710421448051328233809360290816895621644803089784449749988936832, 6119731305434221935519410482064715703535056),
  (([0x8888, 0xa0a0, 0xcc00], false), 16906281614886151797580604179323547943803886299059554486236541419212268061270848842811327133656715997593954687185158306159634103188162996844859360675634049132493395215004690833603417953584371435672352053914444708832515017580025124221262428292558777066315714584590454347771715766481392970317676104497064379292021374888244462950674323860053553056928, 6206845117921541351598086833018363414464240),
  (([0x8888, 0xa0a0, 0xffcc], false), 17234844402547504399444810770670148761016148138346675005446245457549969539486760459241827493434830196359960108218881596560957243191868980413659609843395711721034468912670973711498620436493992813645976719016581978678131975082479063282222828494123331314779230100174558292864675038667736206206705843782847160648008645059205509555545610859392813501632, 6359293747176793159925193716697756825438288),
  (([0xfff, 0xa0a0, 0xf000], true), 13680406301975230873241531260236892816579105943498456396197411763755591980102843959710470284918907296221370201179246630337219373326450179303522239727100298423418450000660059439713841419464282540452869738864108637026023892482607467204289222351742592799916926046519135451754295855141956528704930642763225264797711502174775351634262404112605459269922, 0),
  (([0xff, 0xaa00, 0xcc00], true), 16368621899543038073507566349044778419050080532919941458596108151404946373669427712171761230627185454463077870108278745816455950315411180213104833328482341652686666682709696837572154860228661158551623558791130456223579219317357944088722211085479625208111235971285948973063320297792977821072094397011341979914420100917255541580128599486486986902016, 0),
  (([0xff, 0x8888, 0xaa00], true), 17384192247230192529063841471451800448242058575776936124309712063823775236943501693210689262414333673179522624446686695676896032859370367608249192461840288059399597458012470332516279739912409936974233044229143388452757651164921780204992434998493410719385240211993041699905768079742044134198379238319308205811642184463532600796516794936072618396288, 0),
  (([0xff, 0x8888, 0xa0a0], true), 17445798163995673240826768846379878384675695315529774873340197240730155446733140661610472769927313403145350422347661078818377190837823764425189610004128735767834096927408008010859364202177084075203466209235106164902350567635147603597889521042961364666813109252319429623600798832832066761395337070310891367833950524748852773829414339052214788574080, 0),
  (([0x8888, 0xa8a8, 0xfcfc], false), 18519248456371847323986132213978332413823972941045738807804555131966350257345013853669822923040034978037620275223602130235833112717223595453723463659335150747442750354423634519782972498335406849456467505236248890132495029413355498598141113115207076333286951437999994900536748945064084999045149133780261464728287529486468263501492992031297997114752, 6827529428769501444678711381656546080804272),
  (([0x8888, 0xfafa, 0xfefe], false), 18997164557330691068589411078587549628432038693857838403154208528723956283165073263581796980899065167954535967200714380480217706088991204388869782411224902943614099543866387697534595727022618737341450195009774855892237696728506935061643769764012727565939500442729946849824510563328384153910771744625420582042123858339984318775237650413460423445920, 7001756659129578945981618276633581063917488),
  (([0x8888, 0xf0a0, 0xffaa], false), 19504935602102331861637734951075786819104205120347102726171286411661209777287846317109836805695916767836378756626367820024244334564543923820824564916811835952623516785298838549714680840449639951052578369435983871807892249647630505146494918401149764457101883191159127132609186978764528701052214475069688710792492027934165786041367335011938780320288, 7186873091387953572761723270485940577456592),
  (([0x8888, 0xfafa, 0xfffa], false), 19893243801439460561061905696864768419033364440229507544112852123606309724341754010938062341167613589721503332700091952439462919125938243908259396676348217379370098942499995597834367005458289825226508695073153054776619568758641222772072395595236952518114699197451217530999437877009060250776720277488437791829538573387026593908194369040801408749024, 7328432716054724260924642492817552121156464),
  (([0x8888, 0xfafa, 0xffaa], false), 20221824793922612583787633257941729087131676038611023783979055254471557970802112987540842622591622598667030857894134717836191160663952229201453240895092425334377288527298529671095256144915546331184962457016121221305508872191337226501033772765127708529534477267855588147100842694757635184967906099113621650274065215025251515401409514051438494354976, 7426435699288302668408942983864495609894096),
  (([0x8888, 0xfafa, 0xfcfc], false), 20401040369240720203703252198953481281996357961668746276241278375025824943834105448305937287167305934559996576603832280812177205604892302028551013458990897315000459943537503019801114149752501106776281515371543816263922903968643989071388723170712779787384141430335614096901015851877200207409991922695255216354653371309352119263120822497918589079104, 7491770744517296957082961438212941784176016),
  (([0x8888, 0xfafa, 0xffcc], false), 20669870906694742757060559571490214739178075762147300211120061043621836553023595689685107595107265817206296382805079223053620738405467795112846381685116133308165396592538140537547660246621881549444980383291044621761321766504196449381744819336612586751973391354604664457948858454885807782106526729336211443898224051593150976903719598490252239441536, 7578884557007151674362684552787140859811504),
  (([0x8888, 0xf000, 0xfafa], false), 14113562178180849990232046483753483160301501518350124279112374408749221461633050511158085082017340980143057381172321000019292073613068628679524606328997722871585154139072616416151364205164798564264123069619567757113622219983491148996655978023835967256992349295875339611036833554246049063449730287693066340769720555470479301883259579779367068260128, 7644219571088465387937267301818755555809136),
  (([0x8888, 0xfafa, 0xfff0], false), 20998333630965976221212583002708402222934107320294086032239588341031560655622897210815754784218514236963055601054637175692595676196775022480052875994790920741487173140624180679686796115642947297641453037196425657191547028029152601896072658860069185994956853636120853472903912847758675766080955662428521449084880568822926106737656511322179367884768, 7785779195749927702192683993980308250319024),
  (([0xfff, 0xf000, 0xfafa], true), 14158374788612954780992110388319247025432792982798040526346345864484536382193856920085911514440098544957024862426486090497077788742371215690951837851268371755883977964281211636774218390111949362832356752082138569299816371105089998569550479568854269920789936656930859997841592652190628847383417938273697522847136297497296834992106444646261914098048, 0),
  (([0xf, 0xa0a0, 0xfff0], true), 21595713944646551119687666411380313656749324994966644389197560028904171695187470150106841881788717323863920506757518248024980364489606501707558462355978804579801163054475725207428701218431127762847714214718187485873710731630764006308983769326912881521164614878213483854846442177063467670010226065321079650187903042125325970362539314696335248087648, 0),
  (([0xff, 0xaa00, 0xffcc], true), 20311374158029034035039653506076218089179487959531581155366764543325946757578283478944856358092621708949858893616758514719373996731592687926895532149891794157003690596014119519373872140364483726294394241154115908368777246751297083940113735999546870101937925699379300636151514491807498185972446800269798596132374191638348093527987629113797181987648, 0),
  (([0xff, 0xaa00, 0xeeee], true), 20759428706116055492141773912507984176440257943034423667931819588123934572909317468256475383484189002311309366249478189840236883089461160923990191608278975393118439709196645126485199129987730433118456537680269279674040917378276328542131748900225677794180887300406018239037626166470592279640988267690647109403682591269686195871837824298314163575808, 0),
  (([0xff, 0x8888, 0xffaa], true), 21327000080098897693510249247982136420148923347532553544296399137707759159777613875838990513486241333377708197112799254254564055560439303498773373301821996275394029855261113964094021251116969531348044211503711854307834027670151149177217334977497724208909187711392159382148939322577793883744429771575827626794833986678618981831141026113830600596736, 0),
  (([0xff, 0x8888, 0xfafa], true), 21356869836464463444308245891010106141453665789996160482305353391801264546799912898215112760747465636491379481925168617924966533787135283183407687876942966349411859978976046550989148907272199617990973725999725289683077396148909536278773319741332243901531939017347472168774163217940873027761081733046276410724879349984517140069476880658191402163712, 0),
  (([0x8000, 0x8888, 0xf000], false), 14382415508034807142313215060277636374263991749758484211704252960996458898532400642188010434222104594335610561095702538263517651232450205554044993695100166940692424980719228340232025668817191165927853722915696817958389213858336590505234413841803368141590634996966548517155605569536368104581406037050572743396389813755332199282799830517138478620480, 8330239456784770061153619029356837621227360),
  (([0x8888, 0xf000, 0xf888], false), 14412284808575378470041280557789053615866202650855129531414470143200952718415904727273365548706619328225702634282443673124626169942448451688766174189616333233260870218644535305603292956297401545473171167765701873946732445594214554811665081607805141004445412708250871603215372969063882773862496501240673171585146755575146379252912935830250087014208, 8373796264374789436479198176896691841556464),
  (([0xfff, 0x8888, 0xf000], true), 14516831006604842234035060069512336318536477510334406986729486569587581540026092864978931292663571342940343335981494763052799903317694833553745407892570436772688264693684557040355627840624819556586282977277680856309655856571300399572438566115700808593011692983781649715967968751613112273091700362531985129047110613838274985876619299684145763999808, 0),
  (([0xff, 0x8888, 0xf000], true), 14606441187066165619817678166402281192268220320113511888917508496279954391739442259215911055422288438293323535857337729363652892506835882608546097077801140900461549319518952124694049028993726969308746193133223971771690622104436270534090373917672256088992977185514979016085778232943237133543104309729774964576967186191761995345799843815112409374944, 0),
  (([0x8880, 0x8888, 0xfff0], false), 5018262631137285034011018056425087472196991930206512551383491660325009911683108863507369838920890358153403897879861891453058047003510577503228438486758190921156083737002152418125182563271358367965439121112537415574533988270671850636808804266060820710081532105189632819391987086297101126289011703829784373694305084537330214400919804436819340170496, 8591580302321320997086278173189520579650096),
  (([0x8888, 0xfff0, 0xfff8], false), 23358013842438948217215011901746437269783976736583270024653334547965856970183095201724716651488178351359233338792681639950682184300437858230138825057975473526752766087210819591426747421218702312184072261021254163409277809876021281254094344347569151803943503602078381456312725631953283030937262278062610946008261405564746264262897035607683740230080, 8678693917501359748099883626249816706671408),
  (([0x8888, 0xaaa0, 0xfff0], false), 23387856024715425688434197993101597180453072803625682003004940024519851959545262770917506388378250017984231594371124948430487218949733743327081844066741647447567110260209360502631214458086084063623787003640715674130925632582877574651709647677014675769580128861521718661225662517750432960569933262025984055216217197093090010599925627478862997774816, 8809364340271417835391585146018666306430096),
  (([0x8888, 0xfff0, 0xfffa], false), 23417732389682323439283458868064297319022542545065719448203598079671680498007467852827159530425697428779147261951956061046465569906411741937069678111762701252763734759938035200598616692519417989615541982782265108158573739572680521821394587637341746131407074705569420558973875113211405451100635884103795015274144867332950797369097489101512176067072, 8907367157348961429874728532800922038855088),
  (([0xfff, 0xeeee, 0xf000], true), 14845415645242630407518067924740235510430833288080422978290368628485680684434104086712504918886304986926047987676533589722332092461533504162345366047171378864435236230601604703017234377685013272353648639625480785498444754555358014014698158003899798664515876263682494883427169950464192730749971157679498260215972373931698706021901421942782700840544, 0),
  (([0xf, 0x8888, 0xfff0], true), 24612525604322923984593549071989943915046619496963666480591768274213166483780392423660731657917449774328637431567022726857672619736926647544782583975408754567057059032247402027300922523603571445647542203947804714021519694148036978185284501402252218352177261415255507653061430541663702560712139467702605441988225765818119263332527439382075079157504, 0),
  (([0xff, 0xaa00, 0xfcfc], true), 21269073789079633789733193114102510350997660693435972337101969535505031337721899598617762202905526665553010757829705197262340884668854831430175022004226871807250865662544951915678974202862712894632251887845951046580065180289080798961119898203507891516608753422983681754640450350771983821504305786874230975927675556714140633452439303546258782709664, 0),
  (([0xff, 0x8888, 0xfff0], true), 24941088821752066969459454771644424501846141576617347844652949546383243737456429757936512233027452498745309065987520730285378406411089459195824721932345468399284288943764035448790111323208927990612402687514128100759522298070979335897033883547009957880727596295945247809055133373806739600790634034421278505672759079779342105210210569812902068381792, 0),
  (([0xaaa, 0xfff, 0xf000], true), 15024432277303875294637874644599004412999697634982340028775331561628974926949834016171191477877244872047717780903114210710599130300026942391407209981589296349169442845791746984248666770251153189218095045393424744660666351209244365144149753840552770132778996423957595371504042187984069766708877911288702262484957424455407713140793334864679719153600, 0),
  (([0xfff, 0xafff, 0xf000], true), 15054512143287051179169491842680815188672553002198922340806981498329340563114555142060094560231624150039106137592114594221635500837985300860193020978254027980837385399861281656895882585253887242579661221071316174982714060194459612077150316488889552285233352582921629265830398114624156479427633381172398892551700338030226892915702481510189676652928, 0),
  (([0xaa, 0x55ff, 0xaa00], true), 21567771209750986076206326760023661098242175306846663398281351845460087749772933280463794991894936605913064255777929954090992475287223362973237738143812333700309430325293032732982401110006744309811119940706142330358506493358176593576674544175382645216997134231925579727992445843966978152462121066971776274318655799231164012847852150133218177215136, 0),
  (([0xff, 0xaa00, 0xaaff], true), 21806726069844912242084525326209736146309185431565456646924006530296446220232930001930418547799946357771594814382161648512664206579181972167071031092328110879785076790376054894185083054760126435370624268483361713107573909151553162612037403374692626313509249969165579271814860867227309566796742572560078069284327696847028141110452069313841836616448, 0),
  (([0xaa, 0xff, 0xaa00], true), 21866465126695411078301624189197238817134533662478596095049879808751145790081316359894356958313381690546628426679601385605867422317695315866837367950598913037823875122718728407015006723092358375461316489605378643030431471536552703853767158852424085813807312674388828634740205904292151146976887974256504931662323633583765549263320441173311884389280, 0),
  (([0xaa, 0xff, 0xcc00], true), 21924337322233106418285040718789650013984366411439398734919934225961198783242467147518688324058570860543657647637500267789286112562876754702731480245399048399414934454009149896539957000572470517849452885538177100252193245716532711862843477331284652500351831888902202134979712529022771258315692911661639339116006598009672369726027592529745809533984, 0),
  (([0xff, 0xaa00, 0xccff], true), 21954207108558577207906948816849337637496943741883439843283211679252578604992489296495057019965076688718267772305430662127655307566935376852076804388339361486377525132943295441644044249430193460339950090014469306509301776865208123901756247502076468581404992487235855396551283818188391926872543969747635315213096774633994655786572813133795062475584, 0),
  (([0x88, 0xff, 0x8888], true), 24941219171996601155876835175385050987154478983376521563661903048219974930059891207252085262464833486652666726526523320064548925872389170747524373999767438258586505538554614595291626272767793146328687165423367646743094167147780508058460221213343892903577000351186983984499894207860461600887793038616224993535723008622513860880700535311358612237760, 0),
  (([0xff, 0x8888, 0x88ff], true), 24971088928306528770481321886287844658595576809573059376892141203280705245171452956665290520152355513115063800596959515258666152713093423291337306663439531005301700454416295980201211511909376781662947116078888635517042750547117077764593792684310948969648658462912285938607571303566031624050593998450109444168771977757562183047877365149578796494336, 0),
  (([0xaa, 0xff, 0x8888], true), 25030828440932034607795816296861556095467974577816844526713108621871362594686493367471906867833904552898532536330208211514448963040435085428850581337937072179426141334017975457048302128170335040474524342183691440320254621255531674929245701071183231508424825769528771811869965393811148577014942573688528126479547220982623077925299842631399020457504, 0),
  (([0xff, 0x8888, 0xaaff], true), 25060698197241962242297254121518832715413957476661759131508696647379638692050471807098241581441237625081558869182902040915273464318976340768323713743864826382785384925685174750754032303057390813778771440936638422340833990333992703682875051378854473681811259262712617777478384612509113523193074826667203100498791586166816601330717692008187278945856, 0),
  (([0xaa, 0xff, 0xc0c0], true), 22404116638349900603706601596264222572656721965836905964901911179314245142178799422163598393326548351661813622634025233567099576740539941626696852496045914886993634680237341768792712967466032115279635274737102056112462823391218245741965550681807358673045290009933960914041577636964062373087048760413916213039559863236731199838732418209535963984256, 0),
  (([0xff, 0x8888, 0xf0ff], true), 25090566586252079557448092838438823685994839350655538676396344035570081781127986480466942550849209796129208211850133798427828105929560020311268327834974254480051714050557781867925094624061299561470809203189434939453693955924520110225977742602340967423460047405426275936779860564691718851253138785498573291319151252043874498191630901343818388369024, 0),
  (([0xa8a8, 0xecec, 0xfcfc], false), 27778745069151902127269073569169233106064611244816882370358736787910418655228880596547899931245504858574216060295697479685448251428738059921476585187932756786461356736093604147547901313465919913710624909246642234063549135049136283688048927771592557210935159899387193509695536550820211933849003255527846412887028737489062297184541061403813070523456, 10203182016996003032707428334409344517108853),
  (([0x8880, 0xaaa0, 0xfff0], false), 28017593962933299308948455618543275770130351453747768707838487376576031624890501599634735961938282224901310606833827947895839919483296906588213355279549561981381897127918527989823048135930311663745097565067198044123032877596430757311955903959645986193737062190524767548173136965672318442359115241939522375585545553702883674270176589723959100994880, 10366520211614610503372536917289938656523888),
  (([0xa8a8, 0xfcfc, 0xffa8], false), 28736429061971130678420016441257582719879691120903000700292117349646479201327492742492242771117038183112963301328686676431866199037775061631299830039466714912588624515175423498056300684649715904380438550667770786716485335540526838499778993596349065326145246347643523629227763363416678827661365363833261268972500296132956593892369271349140319652992, 10540747275821188531367930023949612286769269),
  (([0xa8a8, 0xfcfc, 0xfefe], false), 29124730880537269345330481021068748882616757474989053075548699914552003930593092074301795007943012603783663731720582870116170469240131874183674317078821218645233703068971364886484314444693303413650997594622704146453573146122415137994003987164775414887193571977775078293534379956868976197374522455931763245043742371801022119372234639374669194480800, 10682306900488751501176652558271739423128085),
  (([0xa8a8, 0xfc00, 0xfcfc], false), 29383271161113661952379225036234594004543569783846615016256537952551602591508610699281047388657482439773223609852350980524996423466472506606955102736858637665060967184935845649642203483932493064305487061011687272622835226846917216774289971495102167874668688300290068611665103873235656919158539107399178114136424716896586166286817264673902567650756, 10747642444185850204867548786930068385463093),
  (([0xa8a8, 0xfcfc, 0xfffc], false), 29662368719111067081439075913967607845877735585011718327459984627617766184763294248492670108913822046025961926792481415540031777630478134313969666762368379367659963775137548782156011335679763584445006707461918510391586379482666304899763254733963014517624664445736474407918316694303872258071542155370962669058378653541481950716919905910827769679072, 10878312534643838690142939331836122040138837),
  (([0xa8a8, 0xeeee, 0xfcfc], false), 30048814189082096934315774430849383405543313235891904220435906560780324832387763846743655177715943691466046104647992556182094933090021241409470269736120497831200501030054638941628374147081871114125530589629117582829327803553465290662189517740728355435912689059038425068350772774935586525513561239731483943293040620679889602761819925721131593513536, 11030761361206371163808428243938228466384373),
  (([0xa8a8, 0xfcfc, 0xffaa], false), 30409111715320544660527013586882683084563704330514610657063385444489557656273470938129745450721745980869556382944868358687396541271269811155545084948414721621686173500418491546708487470154654714741913473239790068296512507287784729137296440845116602101627889150503104747206144079184134506733343130319393853087985874532386736202318480121333102431520, 11150542582081459785928989613595361217380213),
  (([0xa8a8, 0xfcfc, 0xffcc], false), 30765676946258612593670250365592819750814078589326490968143135004625640699795637243268355725046802062702285503676747938481082102447346627866601606721499553929086293888239088363955920374358397011432617123089854361092444015024126369973092542651389115360719966264545707817555172471553851956358700753078694557347238738838323417855260830845834780246048, 11292102206746487416091883522192245076033781),
  (([0x3ff, 0xfc00, 0xfcfc], true), 30080535992663832418024659294590367434228527758163452854432876444637696199189492335162013967122354101247466571940253718667537329435563158216489401933600969028561104948590065368059021232295919025632590694082501446255408413450972745538875134273050021072439117380609118840265167195469418687981210765811125685721817109147744770667716071731795153420744, 0),
  (([0xf, 0xaaa0, 0xfff0], true), 31183745289327035533994441201643739836735874959691234644255079122402763837140938623117248232840077746854969917995756296777313362974175506313522483213058569949286379935903401941344073968772686415109909066855102953020998134981843977287589605195575947283495311162163711948502521923403837666128359731271092004238537854105557796083070525956695378657920, 0),
  (([0xff, 0xee00, 0xeeee], true), 30526793129165736945218397499264855604241616101162835616875101656961448801266976270126858417218591067341221309503452204475605089312927985307272173602411739087803890289998553998223855943234752846751235685420514210383573737540707599272508559381334403279148517897106579231726223992426769074362159460157288869774041501927217979312241202015717354930976, 0),
  (([0xff, 0xaa88, 0xffcc], true), 30915025671010938872379491156637124832310190792500251988355975559661811072684309585742305273093524072488050947483550999252211274519511421572127858525914013514701398051161447884118947532508420515387652781479833969051829866109836883878776968792646142165550262867956939044734097285749957744103992455300453731288199876822155290878120107667941694145504, 0),
  (([0xff, 0xa8a8, 0xfcfc], true), 30976631416577799214110102645034124697493016949752140153624761805675121112950475179186498038703849874550843736397278026268373762342018290856250326290999130683597265618236438385939310427881129024518403736391545698361963743421966373050171808311606156931954244730130569438245421762595503412512242582295450168367821394945050169850776819384416458540224, 0),
  (([0xeeee, 0xfefe, 0xffee], false), 32079998181631396110228499833669112357217242958079636342058612607783575785468257184219415721753581047582490644005359329596131950354556203782700717125126583477064424886821966642484762152121763378154116753235325528071214310760925310463305633533066620547872149903593401212856776304368719507538293950247285088381037555282077422652832765628325288507724, 11738559650700220864833017410932108237637232),
  (([0xaaa8, 0xfcfc, 0xfffc], false), 32410345280382332256094029264890634956534219377568055624924804443946271374811079659875637780665655050540207576104003556931752146118768496171934187593313116926418047312179570576122798226459069405150288334913282180581553950592579665137981781099093885594857435035305080932880218135570715992560370026764323838279294044161831032730807176117279550110624, 11880119109214284322852033727019446366930889),
  (([0xeeee, 0xfefe, 0xfffe], false), 32677385103981536618062976113704741196390222999564669613006090104045001264980639367720166467885885475038587118919034128697238662140277356895853337898365897999957449196133867993751185235537448194313659260652779855133156684027502456323011147295969626983259683392108900819599181342819809329430586548796827401281736756424289564312856264689157155879308, 11978121926289292616124316532589223872727280),
  (([0xeeee, 0xfafa, 0xfefe], false), 32977878398350015614622501453240962219858711417230862373926831978922133741280935996893915354769691517897399354445704541316651827676713252365617137758039664184633788133350258276964513545859290498255725962994601990674067404666102084902868564900634045677688290291340584518101999411458189770724791791380768990961148861644661084735516956147964935440800, 12076124743369371511883254030515359246354992),
  (([0xeeee, 0xfafa, 0xffee], false), 33276590546000665105695151386980029998088644447764978144847001556932604647652865387402047972812913240287864823564224081812787606987816137686067764348500782954008686717164659662700847959624768404455957586567453642784401625297945972033968365344084060660813606082069317981279071917771470848431365326336872381701188694100190839255574317577417848294080, 12206795166136894297979221530021653352450928),
  (([0xeeee, 0xfefe, 0xfff0], false), 33513581495952915052559898874155344389042103807124406103813687115190497262105034296181170005649729224697714851101739970600293546341192551390164055678633988619933812619586800327488537983577951375968902581818148552273823868454316185068252187675387248739505697896360068047761243202406377192903160221308393359589294646950845245932123603776702492216384, 12304797983215467906938576490770989841812656),
  (([0xf, 0xfff0, 0xfffa], true), 33782380817101207116532373690322751614073000135155552718343062570548843091932406451322482413968177479284743207326274534280654111403596663123748409371388277147943759308450270559367170178878120179150918381474686797135753504324047125256033962800310802854412888958299893818055923668240984379790596728175457140307593372823456624058275006849604661579104, 0),
  (([0x3, 0xfcfc, 0xfffc], true), 33037604508502234425681373061115000058208542263923782594605097841359334301475845864155440350357948176290999179259815155972413836463232963307550981920020630653587068020113992375968979897971572063947517847368736392574545965266543639613313663646397889848669975601413317598820956367086239926006556787211225190439687636719682993506989085653774846955008, 0),
  (([0xff, 0xffaa, 0xffee], true), 33396050371947766183376172284938860208720073718072231179006529106718712274313145752662507844059980152990964195047100710699376071415835546495747788411785321585517608634361769406314573374245504475487237252475881181399814757018307122876757719993352963129443518834823983074883829915179098147283980231077677422378598774564538898158295323066597950656160, 0),
  (([0xff, 0xeeee, 0xffee], true), 33722812388868475647221681916767884980916903234352978283096976907416794806368724641846107965914739677661256778964147053709327207211402655527713364306308449173811458259136696922341161445848067488000524157346681739370610050757253985535110219317523942457663676990173099920372120246570579868151165835347365604937401403299164273064763027268167266242432, 0),
  (([0xff, 0xeeee, 0xfefe], true), 33752682145254905712356284315950485085892588916327216520298342539948979085505163813818484217127581698877144317200843934954086565856148518737018086854856696547716447103124446371215907263997747539662265092794952630785889205930506573774255280319732192510747673072678617146710300496435013430331239854473577045777913124671915873739081457316598321811520, 0),
  (([0xeaea, 0xeeee, 0xfafa], false), 34829792806870330681250309142016779693789689415033272920211015704500094407395443079212141511298536695420627784851126918827746512013321540641171641916616212122140116188557145573143536961147669002974150125828837945622600567935859129177399302463160397918689268806482155625577027472133449450028973231469239495454242120899297263596642852370662826603270, 12751255261014671829322996327558366639460853),
  (([0xeeee, 0xfafa, 0xffaa], false), 35009931998829810215736325931091484769504369324125874693872937152314429983243865472652676079905405253972737313944188466927996010415679683019728391352564562235083769235239942234615342156798096344313611681905984381741857128130990769754073332013310339521850288982503842416884243509112820252437572257855402770451292981219169749539773461209399779430784, 12794812234760726017793065967876209463956144),
  (([0xeeee, 0xfafa, 0xfcfc], false), 35018330004989838202783068108534949403166987718837792470536397483624293941639559865423070200109716637251734767950456218227821357940606325429911667685817153258268567789909312185295349308968306953515145227294661769195006773677984572892616661674890911623650687366591194416085686497272036201847845035132040744931708285050657582557861874280764977222048, 12827479674297205774972900061569764970631952),
  (([0xeeee, 0xfafa, 0xffcc], false), 35275959558589574283995965284420706146430940202757025482764025075666803452778563247937435835900178196143388134131329573415143732882908706196835051103482266470222123858442555747238282198967255178113804420065613246861655358292290193158637068778111320084611846165797919913407545177401476077467827115767911884460673309037163687823627075799428949381568, 12903704284887020308534555397970178091946960),
  (([0xf, 0xfafa, 0xfff0], true), 35425206931533962509376323234204609316812276938616759525319001789974667573362576729153340452507637542224491677331366339010686848534733554794724140226580273206226161820699584005341260985348884969245775324368020812953176482187990464515754438774662921370318054610629854379225469785385301338587104978049595926129794632230499066453845037773571181548608, 0),
  (([0xff, 0xffaa, 0xffcc], true), 35066868928838583773513848487356601555689474432489058111292790973844621178303621849286134253636238644736308651548384503471096148706159470224534794203058889339251537525570241423323672846693331956423251060930640227186535685513813923816135123618204922103416374141671228851671315041448325830332837525256485710674569016858454538658293172236570171839776, 0),
  (([0xff, 0xeeee, 0xffaa], true), 35365576518682902647935697475676845287829986588258878335186717386432651056127296645934531108317122181947916523759571874127664234058838860320380547064021804002339337318152966059411954475547545518050689995438667162058840478960435071353246378010679471516378193402898747167182192229631856812392527236660398767689962315605437734538895165085218206946720, 0),
  (([0xff, 0xeeee, 0xfafa], true), 35397313106324865486673233318655726699489599363458738081990407416264610616027551568432314010414168246554236893439773639347610656544741171201342877903932322799285866786420075745861215941656309663754606126238807798867681144670786549946938287376032238104589804774264923818372682740055322203722637984876597988368421719115710544597728719477305314940576, 0),
  (([0xeee0, 0xeeee, 0xfff0], false), 30290495918390657895578137430876127249750687348466154287101407776052675411907212477906740689118541111018910475044205930776099900269614541898928129294041197672995272207191619042971308371046354761953551478560996003522963678053244040303681763925151471253362950359415094246293261332129389095922277211738912203906949954361446278303007050252724312702659, 13230380310661949785430085282691689839892387)]

set_option maxRecDepth 100000 in
private theorem chkA3_0 : A3_0.all (chkA bad3 N4) = true := by decide +kernel

private def A3_1 : List ((List ℕ × Bool) × ℕ × ℕ) := [(([0xeeee, 0xfff0, 0xfffe], false), 36201817632898707353450974968900544613974596715018643785790848974488062125573123572284785425879540242086378832508974426426093036330418371151979793063145631663132566572972576592066423305868808628835675007786707723209137853708608311586346878972393320587260496599801894537063875984844248279109651038677654333945670490910238727382333679635514334943104, 13263047916354464317041094656146410603321360),
  (([0xf, 0xeeee, 0xfff0], true), 36410904331846983386139761121538533034488078970053828547654880333103469619330102521116462407028298939381849995990700867010545751563934077451779784208249602145048794952522543753908280986029452794476484683646361313669365256082201145036139667995399527964507935549050427957132523868874781930883511849614176775055322821246422487691405544314131770808416, 0),
  (([0xff, 0xeeee, 0xfff0], true), 36560251916974025496682804295319044749953548564133679566177941742175721563187272289913388307375383761233279525695960359281500748200484083402928434014921016517077955698742771485148065597440950878271176819638070040884109763591961099798659189483008367348203255358647717688724889760791520907926408941131698170459352440425207489052442444676793240688896, 0),
  (([0xa, 0xf, 0xfff0], true), 33782409986853343791734453852437157149824675467531155693047729818396711812210533246109261579723803735793035935623357153070950551133943815959570588935114637402836814968250354582992086203557357197616273391280997381868388310065178614678712983263528733614505126089233853697531937535899966292467865907958945900611607852875237874807151531331971130101088, 0),
  (([0xf, 0xaaaf, 0xfff0], true), 36829079097058561473440614218911108835497156487028905157898281498100684759894421259149112037424886569254620812744803171556978233501729002913119793928828048801621709832755373876302088930073576371407998768720198873491791857819730071196315163872128370734412384356527534713311134688787922276739034769925161880228833512481200908820727202665851263162912, 0),
  (([0xf, 0xf0ff, 0xfff0], true), 36918687454443763787735731113897385957324046801564230647853703904908073994462499529670627061523510734044323354989434166153590263781441958648680832144737865541324290259308435229677567173148355392689040355712827107741976412811769753895774553306734219441503879338092098537746162139833230187152097927013349297813093192085545456192596725215123495492224, 0),
  (([0xaa, 0xff, 0xffaa], true), 35636275572069926473963004419952942955869749590985952077036844623115001438683995414069747231521145855120425951544335222157319705371315933896569702647121228641048034490679974204646287101545913157549402071118593189277809718608660015961183724695465481432384819251226609708631900134914425924787610730076084264206932540573245956098630774503046939450272, 0),
  (([0xff, 0xaaff, 0xffaa], true), 35666145926577134341110056156181783856591912413711016107450094122072689612797563997337698303514432773746228038913138187411532842982293837717533831083016720333185638766389953723023054098794631358964130017526648425757565320047397719508878987466664504797811093108580997003863733705015405862019607243779008764080866058246847848171496298825794942180320, 0),
  (([0xaa, 0xff, 0xffcc], true), 35694148709586078311968824213487117680252703404490587914819042125714618559110021264360474428832090664529379701633837012720487779758590911556358554055892307486596839842474537754157509709143588871308125789384228033866319857825088531508818879353105048617727622695150710991012133759247976835279961935199635737784238206616031493225612946922257195769024, 0),
  (([0xff, 0xaaff, 0xffcc], true), 35724018608283506821894633945998912094758221513842151925074614796996200695308859465371023662948915995759597616567602588390916105170253219256619829515729774301725958343625936569402963113085294238754485015266787659407621054425748548262559044445184278209562675007020749018503064148232693486587332114214702011296820114999799295162405375258884185693222, 0),
  (([0xee, 0xff, 0xeeee], true), 36560402150038504365366006915763695666998999163902063912464404166692015297671865830813260818600547504176874286932173297285892728291427622869488549359313630871890492751733489647541999442104559143107721895008555461698490501030009677721871795116169151782791017964212037308888857029718297734169098451491446072585957026893437138784460236284017927822944, 0),
  (([0xff, 0xeeee, 0xeeff], true), 36590272077261940587549151583232462144125152444398418215418034924460404322570466839014710788496725574581046671151196102840555988990004588538594764452018064364388888426068047247166025387101912165666765632686597593298480378767552217026868925307378973998376676826864191932679929699899806009050495372550721318393935312804201102195026142600712761155296, 0),
  (([0xaa, 0xff, 0xeeee], true), 36650011447459522479094453394455587975593042771314898339459735153444348947923760660398656616725292305114384638579566374381293647758097104049254827704826725254002592833750928825129977006630702823825915260959520263865912577605818696456062058962467624583264638348782771189485854449834514362791368200103545748848245202760710471647820242296998646030368, 0),
  (([0xff, 0xaaff, 0xeeee], true), 36679881346197373953244772849841876362853914628438087047818503650362228991256563616528038256699368581156220907437377104803434864966026838676527625924942975492205256826392088551188353972960022510074890465087201961709073047472651850869734660771353051714389423012370730788633515885052156662844194946728482504761633163903677926016773168027189219729152, 0),
  (([0xaa, 0xff, 0xfcfc], true), 35934973590938559013100129544669397841734759204083931854288846679361840174922777422310483032271741767581746470683931068984183460471544043983993386552715931195806897638122411322831682911058051776163370055911159628593530242263343994839237999395582715173402282416007250695438153709121838244591850482395978048569403387068276380259891069245303965131296, 0),
  (([0xff, 0xaaff, 0xfcfc], true), 35964843489676410487211992571928051218659289500436835913923725055350526450452595869635837594658818391385860512750521133452060628001062651793344442233224725451924614132882732094300825971932066511155778775364523132682767337165592363332203010384693062967572639087761364530079310894031810941077311728236921636972221538949357493892679996132873508265800, 0),
  (([0x88, 0xaa, 0xff], true), 37516237086744894272657723239888682918768299419191275036752202827917574082877199687346691307613507602038101746711013853261770072739421875199890099007940964076033165014787965840383187769876042322515787713293875920451238456320318150080336591270164040743726630626363146391237084021868472854653667215156837469708875069777274979931610936752321207509824, 0),
  (([0xaa, 0xff, 0xccee], true), 37546106871540406655191986276628437617074327678290267743843392819544191519070789221379919514391044496275241709231652304997547875509880078350198738037466550610990518080483718589545919301224382410002908656392168942766465546073008386859500331135074017391197417384224968811760858183896893572797266572099923819084489888691229372534888107642606632084384, 0),
  (([0xaa, 0xff, 0xaaff], true), 37577843459147594504789373913672226896540509551803023729827093445936674882484118723534716039818535140351112828819505015140838507324477912161910202353234342937259802672847910726537148746339135353153615672536207764039158695246306080653917070941130927905954445691588610010039468203362348525379380859066452750467463363214981953041810908186088197628928, 0),
  (([0xaa, 0xcc, 0xff], true), 37605846355613390070012624910039789751829348628365567688958003848622752208366373093488824668450028057958011836138542427655309319471866030338549135698734023463355848738124176586039003993017022523090552963160656163134486844291451531750447907387806586274872083228669163812629186226921201924312426694203544366427227844831886239719969522461184157066272, 0),
  (([0xaa, 0xff, 0xccff], true), 37635716140414552211714209086362737576336910533764441335392003647140716172478384345094185170389675075207744497156526693601424995130093226437817301349210696738002191070298565380318487292929112046888685277360887674688284198084971015707819084887794259935628959707196741049608811263468122549837594072724145166357251894223141488804739222359204958348352, 0),
  (([0xff, 0xaaff, 0xccff], true), 37665586039153707652452719555544670173214173771539205857871600900778531719174800738327701664405946815063376365022656416838389444096856849833210513884553996407617434042613800887844849261333135359733087106022026515246217419255917522664239402757741979587392299453191625089452803413952849670207761583743584551554094664281106892905412465993205365646880, 0),
  (([0xff, 0x88aa, 0xccff], true), 37785064437688385446171409552500114782321681177568080369159205710467094145916557682728089658237937213709862049742272345129893377345878526769371724409348904884856502090277997876559312224651108477396887922492566302363003817906700571416543952209419396485300781208549448520668458980954982142948733714439205051195263589939951639195095338223020223276800, 0),
  (([0xff, 0xaaff, 0xeeff], true), 37814934364988322547061156070943346761522701868301502819836538431427346557540547006618168223362886262763220405016288658822094503709048507521776606261820642412063145124836567909065723026055884244890369850157142624764665343963072503139791692938906807211727097085199482592912375517402967430015487196753581799011875217874946897598327505213038151116384, 0)]

set_option maxRecDepth 100000 in
private theorem chkA3_1 : A3_1.all (chkA bad3 N4) = true := by decide +kernel

private def N3 : List (List (List ℕ × Bool)) := [A3_0.map (fun r => r.1), A3_1.map (fun r => r.1)]

private theorem safe3 : ∀ ch ∈ N3, ∀ R ∈ ch, Safe 3 3 R.2 R.1 := by
  intro ch hch
  simp only [N3, List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl
  · exact stepA 2 3 bad3 N4 A3_0 hbad3 safe4 chkA3_0
  · exact stepA 2 3 bad3 N4 A3_1 hbad3 safe4 chkA3_1

private def A2_0 : List ((List ℕ × Bool) × ℕ × ℕ) := [(([0x8080, 0x8888], false), 2837558815903593400772486504054421052252752486411279157469097023671992961281651540285755749614879860296899485332476797511615450845670390369364815848061020195218542685952056758133957285106980526458106513729910261161712213539495143636050032320653613535264673328451813376, 2658494100861235081762236058286686610),
  (([0x8888, 0xf8f8], false), 6964922818977685229651449337134616140474098083780698890398284796629806366736396957037212275708877160787637819316617284208364688234362401935135259681749307577806553442376249053910231349011793571815672981647086833937753949982878686680227282840542587899741255868962832448, 5316990657869253595304368623511012240),
  (([0x8888, 0xeeee], false), 9802485571093000221646049658443404543923952220410801687738210457540175098468539541360957204260022139583846673405809126207531449312013291296359961267482398697546229256892274425679824892919985272266571844094175109669628183000393436824891946010216146097175473144616452256, 6978553541339151839266245801694725360),
  (([0x8888, 0xa0a0], false), 12656170838946676436976735923560077358791409161920999183274966590903764896076312825923320172451724314735905430524800929822597842880944972019513084672180753412507242967944868275699607764394561988964904114719437959619657951300410893026309244737058611747678165160635138240, 8806267388980963520568470836911670864),
  (([0x8888, 0xfafa], false), 15993531575690990603173770221424802926325106365717239030961318069573522050621334938402527190421836149341030466348869460317933141003532120275718189670905942518144493907649867352645371555786936237873045761073600650278500381780026331037409262181650243052631495283673399520, 11298607911137294660482860204904024048),
  (([0x8888, 0xf000], false), 9673633370810432805899664598340925977015855220936678820981057625138522706315624567470975563840852880388264584847127831459435079334916047851116187754122051492420961550285354440384687691501076979568338344867156753521572038465570134183004290267425016158263249910290712736, 11963234585783588952452857658530072816),
  (([0x8888, 0xfff0], false), 18830958531793097321192758830769609247762580315125948929966442883286356976462540811307824771046766344786633628011303423723602922654203816989968399880420485279588376714147949243548444944180439386192693780487356447090823244067748051074041502800159591227428811760316975392, 13292482864233195809498524689977313712),
  (([0xfff, 0xf000], true), 10060615075188982325571454591349952509394014535331456482249319239135834084713024216575660430091481622328828269074682839810456181104281340422023422884271738440162071652471261814063365561221981729156267727560510810791975336592147234015255766564152665930891385494459910688, 0),
  (([0xff, 0xaa00], true), 16783483672707975499049679284453198155374204285972864238155053921272469952328908807901302842700620986048289404046596822174685408503275749948960213217211198499356865150884600646246027956754652626800220268392851410243918731666794475467809549787280908560756513364926007936, 0),
  (([0xff, 0x8888], true), 20636788525793047914868417821425664356437424770484562674237925589482286977067088437816236625458751273851729185917419678318637211117051171873013665910893405381932182278284634183690654402163744492647139557193965134488551977726550432854839697663452106241704204993585744640, 0),
  (([0xa8a8, 0xfcfc], false), 26327888696629503378947924374478141820222616684229927985757684719782652542604694066134129237223375645416808629083646149589887247876281175720401167621265518200376200306952158448842722550465444150931899521233984583045124828908089758141626694158599099786455465796619470528, 17778693268883026004144720883157830901),
  (([0xeeee, 0xfefe], false), 29149364603977915701766680580928328878287586455440970700885194457018512688547899098165784288600633012869888722853964254510983250354381673302989301717902842796802372412783216738899863297384848981281592545711109169454797862992809333928496506656105107778704316436522470444, 19606409651787353106355577029294952016),
  (([0xeeee, 0xfafa], false), 31487038595058341334724764811965430831986728802528587002482638633501809017197562836515987676313899403354202315000488600619089573586198187580271994436777925257220858775259606468194940418888027438101326666685425270427854585875834717040895264806348751299617600363519020768, 20935657930330047989540087764804570992),
  (([0xeeee, 0xfff0], false), 32760603429182002746539212838797434039745122431781037705530644240297305485046472668008922982800482767137945179731679790989396650573319173693209544825059778189001862036737430368374618241459685646429655768221233227160194718787460190601272155740446215784811469747393662944, 21600284604937656064500210544672772144),
  (([0xf, 0xfff0], true), 33792434589512256718244072313916401566992079169324101560341800003261390643972829041340786510798291686421069117078490839941295037834457962370377412506650782909477484166018186520122618534450629553049731649923300343778967622595398205618242185740347572184881979979078832224, 0),
  (([0xff, 0xffaa], true), 32002962539530963859566300577651874323565710021200406169620830149783192132153256899069068011405820213161138083528477913428324217979704933487376479969917075070993517153257146269549432688032463883581156748734526652344365732197000127152872276867460664788366013846071021760, 0),
  (([0xff, 0xeeee], true), 33534633259575626518142962669901431082282787917843125620411752142998814765747696941423354364623104379712454141247092653210922548838333985424827477637761112271617079796269695661192524418625823479879186960830682252480109025865201792724336737954790305043653455475957043520, 0),
  (([0xaa, 0xff], true), 35098519736713831817821686971178605852183457569185941109336646146700611085236412014403840161197848904050329894824353274263293205795254217378349451971054821061704245121228612660682162278090233217174177235034499084279805013670722815053612567855954387025139859891704304128, 0),
  (([0xff, 0xaaff], true), 35356481216937519958535695841791247435419257297675738193436688429085309808624695581184529813822159313250740658627845658749494872841350586959348032224587038304739800042451466025025568451994231588198624593497820147014047617736280611983651075192245040643520140468262277696, 0)]

set_option maxRecDepth 100000 in
private theorem chkA2_0 : A2_0.all (chkA bad2 N3) = true := by decide +kernel

private def N2 : List (List (List ℕ × Bool)) := [A2_0.map (fun r => r.1)]

private theorem safe2 : ∀ ch ∈ N2, ∀ R ∈ ch, Safe 4 2 R.2 R.1 := by
  intro ch hch
  simp only [N2, List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl
  · exact stepA 3 2 bad2 N3 A2_0 hbad2 safe3 chkA2_0

private def A1_0 : List ((List ℕ × Bool) × ℕ × ℕ) := [(([0x8888], false), 57409518796662998715070867133203278194675167030785889685081827562448685274907832820497508150734581809586307923177811557222728050512678505121867234978851991937389899599071949628611795846357940705427456, 22818060188447779160731749974256),
  (([0xeeee], false), 124386658074528069056983475341698157573236577827405800453204493092771031573735179980978517869943251111051935346425874070909999809527491068776015827005126052556101635424577157948352874449348221683368268, 40565439395158718182952402682320),
  (([0xff], true), 147111244059632005542015515547116331339471272072601643145047932984607868026957779811228240578703136704991963295106765663653601050187904212272542658017233027376759275746907296971504511280727806676304416, 0)]

set_option maxRecDepth 100000 in
private theorem chkA1_0 : A1_0.all (chkA bad1 N2) = true := by decide +kernel

private def N1 : List (List (List ℕ × Bool)) := [A1_0.map (fun r => r.1)]

private theorem safe1 : ∀ ch ∈ N1, ∀ R ∈ ch, Safe 5 1 R.2 R.1 := by
  intro ch hch
  simp only [N1, List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl
  · exact stepA 4 1 bad1 N2 A1_0 hbad1 safe2 chkA1_0

private def A0_0 : List ((List ℕ × Bool) × ℕ × ℕ) := [(([], false), 2286448556386369803323059382527599955640639244437109836885643192061052142966322067080396749298313530914299444116093793134233880566449058086912, 77372451512560195274276864)]

set_option maxRecDepth 100000 in
private theorem chkA0_0 : A0_0.all (chkA bad0 N1) = true := by decide +kernel

private def N0 : List (List (List ℕ × Bool)) := [A0_0.map (fun r => r.1)]

private theorem safe0 : ∀ ch ∈ N0, ∀ R ∈ ch, Safe 6 0 R.2 R.1 := by
  intro ch hch
  simp only [N0, List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl
  · exact stepA 5 0 bad0 N1 A0_0 hbad0 safe1 chkA0_0

private theorem safe_root : Safe 6 0 false [] :=
  safe0 _ List.mem_cons_self ([], false) (List.mem_map.2 ⟨_, List.mem_cons_self, rfl⟩)

private def isAO : GateOp → Bool
  | .and => true
  | .or => true
  | _ => false

private def pt (r : ℕ) : Fin 4 → Bool := fun i => r.testBit i
private def inp (r : ℕ) : List Bool := [r.testBit 0, r.testBit 1, r.testBit 2, r.testBit 3]
private def idx (x : Fin 4 → Bool) : ℕ := ofB [x 0, x 1, x 2, x 3]
private def r16 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

private theorem mem_r16 {r : ℕ} (h : r < 16) : r ∈ r16 := by
  simp only [r16, List.mem_cons, List.not_mem_nil, or_false]
  omega

private theorem ofFn_pt (r : ℕ) : List.ofFn (pt r) = inp r := by
  simp [List.ofFn_succ, pt, inp]

private theorem pt_idx (x : Fin 4 → Bool) : pt (idx x) = x := by
  funext i
  show (ofB [x 0, x 1, x 2, x 3]).testBit i = x i
  rw [testBit_ofB]
  fin_cases i <;> rfl

private theorem idx_lt (x : Fin 4 → Bool) : idx x < 16 := by
  have h := ofB_lt [x 0, x 1, x 2, x 3]
  simpa [idx] using h

private def wOK (w : ℕ × List Gate × ℕ) : Bool :=
  w.2.1.all (fun g => isAO g.op && Nat.ble g.inputs.length 2) && Nat.ble w.2.1.length 7 &&
    r16.all (fun r => Circuit.eval ⟨w.2.1, w.2.2⟩ (inp r) == w.1.testBit r)

private def isMonoB (M : ℕ) : Bool :=
  r16.all (fun r => !M.testBit r || [1, 2, 4, 8].all (fun e => M.testBit (r ||| e)))

private def lowMono (lo : ℕ) : Bool :=
  [0, 1, 2, 3, 4, 5, 6, 7].all (fun r => !lo.testBit r || [1, 2, 4].all (fun e => lo.testBit (r ||| e)))

private def compChk (keys : List ℕ) : Bool :=
  (List.range 256).all (fun lo => !lowMono lo || (List.range 256).all (fun hi =>
    !isMonoB (hi * 256 + lo) || mem (hi * 256 + lo) keys))

private theorem wOK_spec {w : ℕ × List Gate × ℕ} (h : wOK w = true) {f : (Fin 4 → Bool) → Bool}
    (hrep : ∀ r < 16, w.1.testBit r = f (pt r)) :
    PEqualNP.MetaComplexity.Monotone2 ⟨w.2.1, w.2.2⟩ ∧ w.2.1.length ≤ 7 ∧
      ∀ x : Fin 4 → Bool, Circuit.eval ⟨w.2.1, w.2.2⟩ (List.ofFn x) = f x := by
  simp only [wOK, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨?_, Nat.le_of_ble_eq_true h2, ?_⟩
  · intro g hg
    have h4 := List.all_eq_true.1 h1 g hg
    simp only [Bool.and_eq_true] at h4
    refine ⟨?_, Nat.le_of_ble_eq_true h4.2⟩
    have h5 := h4.1
    cases hop : g.op <;> rw [hop] at h5 <;> simp [isAO] at h5 ⊢
  · intro x
    have h4 := List.all_eq_true.1 h3 (idx x) (mem_r16 (idx_lt x))
    have h5 : Circuit.eval ⟨w.2.1, w.2.2⟩ (inp (idx x)) = w.1.testBit (idx x) := by simpa using h4
    rw [← ofFn_pt, pt_idx] at h5
    rw [h5, hrep _ (idx_lt x), pt_idx]

private theorem mono_spec {f : (Fin 4 → Bool) → Bool} (hf : Monotone f) {M : ℕ}
    (hrep : ∀ r < 16, M.testBit r = f (pt r)) : isMonoB M = true := by
  apply List.all_eq_true.2
  intro r hr
  have hr16 : r < 16 := by
    simp only [r16, List.mem_cons, List.not_mem_nil, or_false] at hr
    omega
  rcases hb : M.testBit r with _ | _
  · rfl
  · simp only [Bool.not_true, Bool.false_or]
    apply List.all_eq_true.2
    intro e he
    have he' : e = 1 ∨ e = 2 ∨ e = 4 ∨ e = 8 := by simpa using he
    have hlt : r ||| e < 16 := by
      have h16 : (16 : ℕ) = 2 ^ 4 := by norm_num
      rw [h16]
      apply Nat.or_lt_two_pow
      · omega
      · rcases he' with rfl | rfl | rfl | rfl <;> norm_num
    rw [hrep _ hlt]
    rw [hrep _ hr16] at hb
    have hle : pt r ≤ pt (r ||| e) := by
      intro i
      show r.testBit i ≤ (r ||| e).testBit i
      rw [Nat.testBit_or]
      exact Bool.left_le_or _ _
    have h1 := hf hle
    rw [hb] at h1
    exact le_antisymm le_top h1

private theorem low_spec {M : ℕ} (hmono : isMonoB M = true) : lowMono (M % 256) = true := by
  have h256 : (256 : ℕ) = 2 ^ 8 := by norm_num
  apply List.all_eq_true.2
  intro r hr
  have hr8 : r < 8 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    omega
  rcases hb : (M % 256).testBit r with _ | _
  · rfl
  · simp only [Bool.not_true, Bool.false_or]
    apply List.all_eq_true.2
    intro e he
    have he' : e = 1 ∨ e = 2 ∨ e = 4 := by simpa using he
    have hlt : r ||| e < 2 ^ 3 := by
      apply Nat.or_lt_two_pow
      · omega
      · rcases he' with rfl | rfl | rfl <;> norm_num
    rw [h256, Nat.testBit_mod_two_pow] at hb ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb ⊢
    refine ⟨by omega, ?_⟩
    have h1 := List.all_eq_true.1 hmono r (mem_r16 (by omega))
    rw [hb.2] at h1
    simp only [Bool.not_true, Bool.false_or] at h1
    exact List.all_eq_true.1 h1 e (by rcases he' with rfl | rfl | rfl <;> simp)

private theorem comp_spec {keys : List ℕ} (h0 : compChk keys = true) {M : ℕ} (hM : M < 65536)
    (hmono : isMonoB M = true) : M ∈ keys := by
  have h5 := List.all_eq_true.1 h0 (M % 256) (List.mem_range.2 (by omega))
  rw [low_spec hmono] at h5
  simp only [Bool.not_true, Bool.false_or] at h5
  have h6 := List.all_eq_true.1 h5 (M / 256) (List.mem_range.2 (by omega))
  have e : M / 256 * 256 + M % 256 = M := by omega
  rw [e, hmono] at h6
  exact mem_iff.1 (by simpa using h6)

private def fan (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

private def nots (gs : List Gate) : ℕ := (gs.filter (fun g => g.op.eval [true] = false)).length

private def gmask (ws : List ℕ) (g : Gate) : ℕ :=
  match g.op, g.inputs with
  | .and, [] => 0xFFFF
  | .and, [i] => ws.getD i 0
  | .and, i :: j :: _ => ws.getD i 0 &&& ws.getD j 0
  | .or, [] => 0
  | .or, [i] => ws.getD i 0
  | .or, i :: j :: _ => ws.getD i 0 ||| ws.getD j 0
  | .not, [] => 0xFFFF
  | .not, i :: _ => cpl (ws.getD i 0)
  | _, _ => 0

private theorem gmask_spec {g : Gate} (hfan : fan g) (ws : List ℕ) (wl : List Bool) (r : ℕ)
    (hr : r < 16) (h : ∀ i, wl.getD i false = (ws.getD i 0).testBit r) :
    g.op.eval (g.inputs.map fun i => wl.getD i false) = (gmask ws g).testBit r := by
  obtain ⟨op, ins⟩ := g
  obtain ⟨hop, hlen⟩ := hfan
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  have hF : (0xFFFF : ℕ).testBit r = true := by rw [tF]; simpa using hr
  have h' : ∀ i : ℕ, wl[i]?.getD false = (ws[i]?.getD 0).testBit r := by
    simpa [List.getD_eq_getElem?_getD] using h
  rcases ins with _ | ⟨i, _ | ⟨j, _ | ⟨l, t⟩⟩⟩
  · rcases hop with rfl | rfl | rfl <;> simp [gmask, GateOp.eval, hF]
  · rcases hop with rfl | rfl | rfl <;> simp [gmask, GateOp.eval, hF, h', cpl_eq, Nat.testBit_xor]
  · rcases hop with rfl | rfl | rfl <;>
      simp [gmask, GateOp.eval, hF, h', cpl_eq, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or]
  · exact absurd hlen (by simp)

private theorem getD_pool {ws S : List ℕ} (hws : ∀ w ∈ ws, w ∈ pool S) (i : ℕ) :
    ws.getD i 0 ∈ pool S := by
  rw [List.getD_eq_getElem?_getD]
  rcases hi : ws[i]? with _ | w
  · exact List.mem_append_right _ (by simp [triv])
  · exact hws w (List.mem_of_getElem? hi)

private theorem gmask_class {g : Gate} (hfan : fan g) {ws S : List ℕ} (hws : ∀ w ∈ ws, w ∈ pool S) :
    gmask ws g ∈ pool S ∨ (nots [g] = 0 ∧ gmask ws g ∈ succM S) ∨ (nots [g] = 1 ∧ gmask ws g ∈ succN S) := by
  obtain ⟨op, ins⟩ := g
  obtain ⟨hop, hlen⟩ := hfan
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  have h0 : (0 : ℕ) ∈ pool S := List.mem_append_right _ (by simp [triv])
  have hF : (0xFFFF : ℕ) ∈ pool S := List.mem_append_right _ (by simp [triv])
  rcases ins with _ | ⟨i, _ | ⟨j, t⟩⟩
  · rcases hop with rfl | rfl | rfl
    · exact Or.inl hF
    · exact Or.inl h0
    · exact Or.inl hF
  · rcases hop with rfl | rfl | rfl
    · exact Or.inl (getD_pool hws i)
    · exact Or.inl (getD_pool hws i)
    · exact Or.inr (Or.inr ⟨by simp [nots, GateOp.eval], List.mem_map.2 ⟨_, getD_pool hws i, rfl⟩⟩)
  · have hop2 := op_mem (getD_pool hws i) (getD_pool hws j)
    rcases hop with rfl | rfl | rfl
    · rcases hop2.1 with h | h
      · exact Or.inr (Or.inl ⟨by simp [nots, GateOp.eval], h⟩)
      · exact Or.inl h
    · rcases hop2.2 with h | h
      · exact Or.inr (Or.inl ⟨by simp [nots, GateOp.eval], h⟩)
      · exact Or.inl h
    · exact Or.inr (Or.inr ⟨by simp [nots, GateOp.eval], List.mem_map.2 ⟨_, getD_pool hws i, rfl⟩⟩)

private theorem nots_cons (g : Gate) (gs : List Gate) : nots (g :: gs) = nots [g] + nots gs := by
  simp only [nots, List.filter_cons, List.filter_nil]
  split <;> simp
  omega

private theorem triv_lt {t : ℕ} (h : t ∈ triv) : t < 65536 := by
  simp only [triv, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem pool_lt {S : List ℕ} (hS : ∀ a ∈ S, a < 65536) : ∀ a ∈ pool S, a < 65536 := by
  intro a ha
  rcases List.mem_append.1 ha with h | h
  · exact hS a h
  · exact triv_lt h

private theorem sim : ∀ (gs : List Gate) (ws : List ℕ) (wl : ℕ → List Bool) (S : List ℕ) (k d : ℕ)
    (b : Bool), (∀ g ∈ gs, fan g) → nots gs ≤ 1 → (b = true → nots gs = 0) →
    (∀ r < 16, (wl r).length = ws.length) →
    (∀ r < 16, ∀ i, (wl r).getD i false = (ws.getD i 0).testBit r) →
    (∀ w ∈ ws, w ∈ pool S) → (∀ a ∈ S, a < 65536) → gs.length ≤ k → Safe k d b S →
    ∃ (ws' S' : List ℕ) (d' : ℕ), d' ≤ d + gs.length ∧
      (∀ r < 16, ∀ i, ((gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
        (wl r)).getD i false = (ws'.getD i 0).testBit r)) ∧
      (∀ w ∈ ws', w ∈ pool S') ∧ (∀ a ∈ S', a < 65536) ∧ ∀ t ∈ S', Ok d' t := by
  intro gs
  induction gs with
  | nil =>
    intro ws wl S k d b _ _ _ _ hrep hws hS _ hsafe
    exact ⟨ws, S, d, by simp, hrep, hws, hS, Safe_ok hsafe⟩
  | cons g gs ih =>
    intro ws wl S k d b hfan hn hb hlen hrep hws hS hk hsafe
    have hfg := hfan g List.mem_cons_self
    have hfan' : ∀ g' ∈ gs, fan g' := fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')
    rw [nots_cons] at hn hb
    have hlen' : ∀ r < 16, (wl r ++ [g.op.eval (g.inputs.map fun i => (wl r).getD i false)]).length =
        (ws ++ [gmask ws g]).length := by
      intro r hr
      simp [hlen r hr]
    have hrep' : ∀ r < 16, ∀ i, (wl r ++ [g.op.eval (g.inputs.map fun i => (wl r).getD i false)]).getD i false =
        ((ws ++ [gmask ws g]).getD i 0).testBit r := by
      intro r hr i
      have hl := hlen r hr
      rcases lt_or_ge i ws.length with hi | hi
      · rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ hi]
        exact hrep r hr i
      · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ hi, hl]
        rcases hj : i - ws.length with _ | j
        · simpa using gmask_spec hfg ws (wl r) r hr (hrep r hr)
        · simp
    have hk' : gs.length ≤ k - 1 := by
      simp only [List.length_cons] at hk
      omega
    simp only [List.foldl_cons, List.length_cons]
    rcases gmask_class hfg hws with hc | ⟨hn0, hc⟩ | ⟨hn1, hc⟩
    · have hws' : ∀ w ∈ ws ++ [gmask ws g], w ∈ pool S := by
        intro w hw
        rcases List.mem_append.1 hw with h | h
        · exact hws w h
        · rw [List.mem_singleton.1 h]
          exact hc
      obtain ⟨ws', S', d', hd, h1, h2, h3, h4⟩ := ih (ws ++ [gmask ws g]) _ S k d b hfan' (by omega)
        (fun h => by have := hb h; omega) hlen' hrep' hws' hS (by omega) hsafe
      exact ⟨ws', S', d', by omega, h1, h2, h3, h4⟩
    · obtain ⟨k0, rfl⟩ : ∃ k0, k = k0 + 1 := ⟨k - 1, by simp only [List.length_cons] at hk; omega⟩
      have hws' : ∀ w ∈ ws ++ [gmask ws g], w ∈ pool (gmask ws g :: S) := by
        intro w hw
        rcases List.mem_append.1 hw with h | h
        · exact List.mem_cons_of_mem _ (hws w h)
        · rw [List.mem_singleton.1 h]
          exact List.mem_cons_self
      have hS' : ∀ a ∈ gmask ws g :: S, a < 65536 := by
        intro a ha
        rcases List.mem_cons.1 ha with rfl | ha
        · obtain ⟨x, hx, y, hy, hxy⟩ := mem_allPairs hc
          have hx' := pool_lt hS x hx
          have hy' := pool_lt hS y hy
          have h16 : (65536 : ℕ) = 2 ^ 16 := by norm_num
          rcases hxy with h | h
          · rw [h, h16]
            exact Nat.and_lt_two_pow _ (by rw [← h16]; exact hy')
          · rw [h, h16]
            exact Nat.or_lt_two_pow (by rw [← h16]; exact hx') (by rw [← h16]; exact hy')
        · exact hS a ha
      obtain ⟨ws', S', d', hd, h1, h2, h3, h4⟩ := ih (ws ++ [gmask ws g]) _ (gmask ws g :: S) k0 (d + 1) b
        hfan' (by omega) (fun h => by have := hb h; omega) hlen' hrep' hws' hS' (by omega)
        (hsafe.2.1 _ hc)
      exact ⟨ws', S', d', by omega, h1, h2, h3, h4⟩
    · obtain ⟨k0, rfl⟩ : ∃ k0, k = k0 + 1 := ⟨k - 1, by simp only [List.length_cons] at hk; omega⟩
      have hbf : b = false := by
        cases b
        · rfl
        · have := hb rfl
          omega
      have hws' : ∀ w ∈ ws ++ [gmask ws g], w ∈ pool (gmask ws g :: S) := by
        intro w hw
        rcases List.mem_append.1 hw with h | h
        · exact List.mem_cons_of_mem _ (hws w h)
        · rw [List.mem_singleton.1 h]
          exact List.mem_cons_self
      have hS' : ∀ a ∈ gmask ws g :: S, a < 65536 := by
        intro a ha
        rcases List.mem_cons.1 ha with rfl | ha
        · obtain ⟨x, hx, hxy⟩ := List.mem_map.1 hc
          have hx' := pool_lt hS x hx
          have h16 : (65536 : ℕ) = 2 ^ 16 := by norm_num
          rw [← hxy, cpl_eq, h16]
          exact Nat.xor_lt_two_pow (by norm_num) (by rw [← h16]; exact hx')
        · exact hS a ha
      obtain ⟨ws', S', d', hd, h1, h2, h3, h4⟩ := ih (ws ++ [gmask ws g]) _ (gmask ws g :: S) k0 (d + 1) true
        hfan' (by omega) (fun _ => by omega) hlen' hrep' hws' hS' (by omega)
        (hsafe.2.2 hbf _ hc)
      exact ⟨ws', S', d', by omega, h1, h2, h3, h4⟩

private def Wt : List (ℕ × List Gate × ℕ) := [(0x0, [], 4),
  (0xffff, [⟨.and, []⟩], 4),
  (0xaaaa, [], 0),
  (0xcccc, [], 1),
  (0xf0f0, [], 2),
  (0xff00, [], 3)]

private def W : List (ℕ × List Gate × ℕ) := [(0x8000, [⟨.and, [2, 3]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [0, 5]⟩], 6),
  (0x8080, [⟨.and, [0, 1]⟩, ⟨.and, [2, 4]⟩], 5),
  (0x8800, [⟨.and, [0, 1]⟩, ⟨.and, [3, 4]⟩], 5),
  (0x8880, [⟨.or, [2, 3]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [4, 5]⟩], 6),
  (0x8888, [⟨.and, [0, 1]⟩], 4),
  (0xa000, [⟨.and, [0, 2]⟩, ⟨.and, [3, 4]⟩], 5),
  (0xa080, [⟨.or, [1, 3]⟩, ⟨.and, [0, 2]⟩, ⟨.and, [4, 5]⟩], 6),
  (0xa0a0, [⟨.and, [0, 2]⟩], 4),
  (0xa800, [⟨.or, [1, 2]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [4, 5]⟩], 6),
  (0xa880, [⟨.or, [1, 2]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [5, 7]⟩], 8),
  (0xa888, [⟨.and, [2, 3]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [0, 5]⟩], 6),
  (0xa8a0, [⟨.and, [1, 3]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [0, 5]⟩], 6),
  (0xa8a8, [⟨.or, [1, 2]⟩, ⟨.and, [0, 4]⟩], 5),
  (0xaa00, [⟨.and, [0, 3]⟩], 4),
  (0xaa80, [⟨.and, [1, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [0, 5]⟩], 6),
  (0xaa88, [⟨.or, [1, 3]⟩, ⟨.and, [0, 4]⟩], 5),
  (0xaaa0, [⟨.or, [2, 3]⟩, ⟨.and, [0, 4]⟩], 5),
  (0xaaa8, [⟨.or, [1, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [0, 5]⟩], 6),
  (0xc000, [⟨.and, [1, 2]⟩, ⟨.and, [3, 4]⟩], 5),
  (0xc080, [⟨.or, [0, 3]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [4, 5]⟩], 6),
  (0xc0c0, [⟨.and, [1, 2]⟩], 4),
  (0xc800, [⟨.or, [0, 2]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [4, 5]⟩], 6),
  (0xc880, [⟨.or, [0, 2]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [5, 7]⟩], 8),
  (0xc888, [⟨.and, [2, 3]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [1, 5]⟩], 6),
  (0xc8c0, [⟨.and, [0, 3]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [1, 5]⟩], 6),
  (0xc8c8, [⟨.or, [0, 2]⟩, ⟨.and, [1, 4]⟩], 5),
  (0xcc00, [⟨.and, [1, 3]⟩], 4),
  (0xcc80, [⟨.and, [0, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [1, 5]⟩], 6),
  (0xcc88, [⟨.or, [0, 3]⟩, ⟨.and, [1, 4]⟩], 5),
  (0xccc0, [⟨.or, [2, 3]⟩, ⟨.and, [1, 4]⟩], 5),
  (0xccc8, [⟨.or, [0, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [1, 5]⟩], 6),
  (0xe000, [⟨.or, [0, 1]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [4, 5]⟩], 6),
  (0xe080, [⟨.or, [0, 1]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [5, 7]⟩], 8),
  (0xe0a0, [⟨.and, [1, 3]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [2, 5]⟩], 6),
  (0xe0c0, [⟨.and, [0, 3]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [2, 5]⟩], 6),
  (0xe0e0, [⟨.or, [0, 1]⟩, ⟨.and, [2, 4]⟩], 5),
  (0xe800, [⟨.or, [0, 1]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [5, 7]⟩], 8),
  (0xe880, [⟨.or, [1, 2]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [4, 9]⟩], 10),
  (0xe888, [⟨.or, [0, 1]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [4, 7]⟩], 8),
  (0xe8a0, [⟨.or, [0, 2]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [4, 7]⟩], 8),
  (0xe8a8, [⟨.and, [0, 2]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [6, 7]⟩], 8),
  (0xe8c0, [⟨.or, [1, 2]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [4, 7]⟩], 8),
  (0xe8c8, [⟨.and, [1, 2]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [6, 7]⟩], 8),
  (0xe8e0, [⟨.and, [2, 1]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [6, 7]⟩], 8),
  (0xe8e8, [⟨.or, [0, 2]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [4, 6]⟩], 7),
  (0xea00, [⟨.and, [1, 2]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [3, 5]⟩], 6),
  (0xea80, [⟨.or, [0, 3]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [4, 7]⟩], 8),
  (0xea88, [⟨.and, [0, 3]⟩, ⟨.and, [3, 2]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [6, 7]⟩], 8),
  (0xeaa0, [⟨.and, [0, 3]⟩, ⟨.and, [3, 1]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [6, 7]⟩], 8),
  (0xeaa8, [⟨.and, [1, 2]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [6, 8]⟩], 9),
  (0xeaaa, [⟨.and, [2, 3]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [0, 5]⟩], 6),
  (0xeac0, [⟨.and, [1, 2]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [4, 5]⟩], 6),
  (0xeac8, [⟨.or, [1, 3]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [5, 6]⟩], 7),
  (0xeae0, [⟨.or, [2, 3]⟩, ⟨.and, [2, 1]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [5, 6]⟩], 7),
  (0xeae8, [⟨.or, [0, 2]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [4, 7]⟩], 8),
  (0xeaea, [⟨.and, [1, 2]⟩, ⟨.or, [0, 4]⟩], 5),
  (0xec00, [⟨.and, [0, 2]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [3, 5]⟩], 6),
  (0xec80, [⟨.or, [1, 3]⟩, ⟨.and, [0, 2]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [4, 7]⟩], 8),
  (0xec88, [⟨.and, [1, 3]⟩, ⟨.and, [3, 2]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [6, 7]⟩], 8),
  (0xeca0, [⟨.and, [1, 3]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [4, 5]⟩], 6),
  (0xeca8, [⟨.or, [1, 2]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [5, 6]⟩], 7),
  (0xecc0, [⟨.and, [1, 3]⟩, ⟨.and, [3, 0]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [6, 7]⟩], 8),
  (0xecc8, [⟨.and, [0, 2]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [6, 8]⟩], 9),
  (0xeccc, [⟨.and, [2, 3]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [1, 5]⟩], 6),
  (0xece0, [⟨.or, [2, 3]⟩, ⟨.and, [2, 0]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [5, 6]⟩], 7),
  (0xece8, [⟨.or, [1, 2]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [4, 7]⟩], 8),
  (0xecec, [⟨.and, [0, 2]⟩, ⟨.or, [1, 4]⟩], 5),
  (0xee00, [⟨.or, [0, 1]⟩, ⟨.and, [3, 4]⟩], 5),
  (0xee80, [⟨.and, [3, 1]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [6, 7]⟩], 8),
  (0xee88, [⟨.or, [0, 3]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [4, 6]⟩], 7),
  (0xeea0, [⟨.or, [3, 2]⟩, ⟨.and, [3, 1]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [5, 6]⟩], 7),
  (0xeea8, [⟨.or, [0, 3]⟩, ⟨.or, [3, 2]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [4, 7]⟩], 8),
  (0xeeaa, [⟨.and, [1, 3]⟩, ⟨.or, [0, 4]⟩], 5),
  (0xeec0, [⟨.or, [3, 2]⟩, ⟨.and, [3, 0]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [5, 6]⟩], 7),
  (0xeec8, [⟨.or, [1, 3]⟩, ⟨.or, [3, 2]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [4, 7]⟩], 8),
  (0xeecc, [⟨.and, [0, 3]⟩, ⟨.or, [1, 4]⟩], 5),
  (0xeee0, [⟨.or, [2, 3]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [4, 5]⟩], 6),
  (0xeee8, [⟨.or, [0, 1]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [5, 7]⟩], 8),
  (0xeeea, [⟨.or, [2, 3]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [0, 5]⟩], 6),
  (0xeeec, [⟨.or, [2, 3]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [1, 5]⟩], 6),
  (0xeeee, [⟨.or, [0, 1]⟩], 4),
  (0xf000, [⟨.and, [2, 3]⟩], 4),
  (0xf080, [⟨.and, [0, 1]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [2, 5]⟩], 6),
  (0xf0a0, [⟨.or, [0, 3]⟩, ⟨.and, [2, 4]⟩], 5),
  (0xf0c0, [⟨.or, [1, 3]⟩, ⟨.and, [2, 4]⟩], 5),
  (0xf0e0, [⟨.or, [0, 1]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [2, 5]⟩], 6),
  (0xf800, [⟨.and, [0, 1]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [3, 5]⟩], 6),
  (0xf880, [⟨.or, [2, 3]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [4, 7]⟩], 8),
  (0xf888, [⟨.and, [2, 3]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [4, 5]⟩], 6),
  (0xf8a0, [⟨.and, [2, 3]⟩, ⟨.and, [3, 1]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [6, 7]⟩], 8),
  (0xf8a8, [⟨.or, [2, 1]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [5, 6]⟩], 7),
  (0xf8c0, [⟨.and, [2, 3]⟩, ⟨.and, [3, 0]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [6, 7]⟩], 8),
  (0xf8c8, [⟨.or, [2, 0]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [5, 6]⟩], 7),
  (0xf8e0, [⟨.and, [0, 1]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [6, 8]⟩], 9),
  (0xf8e8, [⟨.or, [2, 1]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [4, 7]⟩], 8),
  (0xf8f0, [⟨.and, [1, 3]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [2, 5]⟩], 6),
  (0xf8f8, [⟨.and, [0, 1]⟩, ⟨.or, [2, 4]⟩], 5),
  (0xfa00, [⟨.or, [0, 2]⟩, ⟨.and, [3, 4]⟩], 5),
  (0xfa80, [⟨.and, [3, 2]⟩, ⟨.and, [2, 1]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [6, 7]⟩], 8),
  (0xfa88, [⟨.or, [3, 1]⟩, ⟨.and, [3, 2]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [5, 6]⟩], 7),
  (0xfaa0, [⟨.or, [0, 3]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [4, 6]⟩], 7),
  (0xfaa8, [⟨.or, [0, 3]⟩, ⟨.or, [3, 1]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [4, 7]⟩], 8),
  (0xfaaa, [⟨.and, [2, 3]⟩, ⟨.or, [0, 4]⟩], 5),
  (0xfac0, [⟨.or, [3, 1]⟩, ⟨.and, [3, 0]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [5, 6]⟩], 7),
  (0xfac8, [⟨.or, [1, 3]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [4, 5]⟩], 6),
  (0xfae0, [⟨.or, [2, 3]⟩, ⟨.or, [3, 1]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [4, 7]⟩], 8),
  (0xfae8, [⟨.or, [0, 2]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [5, 7]⟩], 8),
  (0xfaea, [⟨.or, [1, 3]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [0, 5]⟩], 6),
  (0xfaf0, [⟨.and, [0, 3]⟩, ⟨.or, [2, 4]⟩], 5),
  (0xfaf8, [⟨.or, [1, 3]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [2, 5]⟩], 6),
  (0xfafa, [⟨.or, [0, 2]⟩], 4),
  (0xfc00, [⟨.or, [1, 2]⟩, ⟨.and, [3, 4]⟩], 5),
  (0xfc80, [⟨.and, [3, 2]⟩, ⟨.and, [2, 0]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [6, 7]⟩], 8),
  (0xfc88, [⟨.or, [3, 0]⟩, ⟨.and, [3, 2]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [5, 6]⟩], 7),
  (0xfca0, [⟨.or, [3, 0]⟩, ⟨.and, [3, 1]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [5, 6]⟩], 7),
  (0xfca8, [⟨.or, [1, 2]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [4, 5]⟩], 6),
  (0xfcc0, [⟨.or, [1, 3]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [4, 6]⟩], 7),
  (0xfcc8, [⟨.or, [1, 3]⟩, ⟨.or, [3, 0]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [4, 7]⟩], 8),
  (0xfccc, [⟨.and, [2, 3]⟩, ⟨.or, [1, 4]⟩], 5),
  (0xfce0, [⟨.or, [2, 3]⟩, ⟨.or, [3, 0]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [4, 7]⟩], 8),
  (0xfce8, [⟨.or, [1, 2]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [5, 7]⟩], 8),
  (0xfcec, [⟨.or, [0, 3]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [1, 5]⟩], 6),
  (0xfcf0, [⟨.and, [1, 3]⟩, ⟨.or, [2, 4]⟩], 5),
  (0xfcf8, [⟨.or, [0, 3]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [2, 5]⟩], 6),
  (0xfcfc, [⟨.or, [1, 2]⟩], 4),
  (0xfe00, [⟨.or, [0, 1]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [3, 5]⟩], 6),
  (0xfe80, [⟨.and, [0, 1]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [6, 8]⟩], 9),
  (0xfe88, [⟨.or, [3, 1]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [4, 7]⟩], 8),
  (0xfea0, [⟨.or, [3, 2]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [4, 7]⟩], 8),
  (0xfea8, [⟨.or, [0, 3]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [5, 7]⟩], 8),
  (0xfeaa, [⟨.or, [1, 2]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [0, 5]⟩], 6),
  (0xfec0, [⟨.or, [3, 2]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [4, 7]⟩], 8),
  (0xfec8, [⟨.or, [1, 3]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [5, 7]⟩], 8),
  (0xfecc, [⟨.or, [0, 2]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [1, 5]⟩], 6),
  (0xfee0, [⟨.or, [2, 3]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [5, 7]⟩], 8),
  (0xfee8, [⟨.or, [2, 3]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [8, 9]⟩], 10),
  (0xfeea, [⟨.and, [1, 3]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [0, 7]⟩], 8),
  (0xfeec, [⟨.and, [0, 3]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [1, 7]⟩], 8),
  (0xfeee, [⟨.and, [2, 3]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [0, 5]⟩], 6),
  (0xfef0, [⟨.or, [0, 1]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [2, 5]⟩], 6),
  (0xfef8, [⟨.and, [0, 3]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [2, 7]⟩], 8),
  (0xfefa, [⟨.and, [1, 3]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [0, 5]⟩], 6),
  (0xfefc, [⟨.and, [0, 3]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [1, 5]⟩], 6),
  (0xfefe, [⟨.or, [1, 2]⟩, ⟨.or, [0, 4]⟩], 5),
  (0xff80, [⟨.and, [1, 2]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [3, 5]⟩], 6),
  (0xff88, [⟨.and, [0, 1]⟩, ⟨.or, [3, 4]⟩], 5),
  (0xffa0, [⟨.and, [0, 2]⟩, ⟨.or, [3, 4]⟩], 5),
  (0xffa8, [⟨.or, [1, 2]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [3, 5]⟩], 6),
  (0xffaa, [⟨.or, [0, 3]⟩], 4),
  (0xffc0, [⟨.and, [1, 2]⟩, ⟨.or, [3, 4]⟩], 5),
  (0xffc8, [⟨.or, [0, 2]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [3, 5]⟩], 6),
  (0xffcc, [⟨.or, [1, 3]⟩], 4),
  (0xffe0, [⟨.or, [0, 1]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [3, 5]⟩], 6),
  (0xffe8, [⟨.and, [0, 2]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [3, 7]⟩], 8),
  (0xffea, [⟨.and, [1, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [0, 5]⟩], 6),
  (0xffec, [⟨.and, [0, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [1, 5]⟩], 6),
  (0xffee, [⟨.or, [1, 3]⟩, ⟨.or, [0, 4]⟩], 5),
  (0xfff0, [⟨.or, [2, 3]⟩], 4),
  (0xfff8, [⟨.and, [0, 1]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [2, 5]⟩], 6),
  (0xfffa, [⟨.or, [2, 3]⟩, ⟨.or, [0, 4]⟩], 5),
  (0xfffc, [⟨.or, [2, 3]⟩, ⟨.or, [1, 4]⟩], 5),
  (0xfffe, [⟨.or, [0, 1]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [3, 5]⟩], 6)]

private def keys : List ℕ := [0x0, 0xffff, 0xaaaa, 0xcccc, 0xf0f0, 0xff00, 0x8000, 0x8080, 0x8800, 0x8880, 0x8888, 0xa000, 0xa080, 0xa0a0, 0xa800, 0xa880, 0xa888, 0xa8a0, 0xa8a8, 0xaa00, 0xaa80, 0xaa88, 0xaaa0, 0xaaa8, 0xc000, 0xc080, 0xc0c0, 0xc800, 0xc880, 0xc888, 0xc8c0, 0xc8c8, 0xcc00, 0xcc80, 0xcc88, 0xccc0, 0xccc8, 0xe000, 0xe080, 0xe0a0, 0xe0c0, 0xe0e0, 0xe800, 0xe880, 0xe888, 0xe8a0, 0xe8a8, 0xe8c0, 0xe8c8, 0xe8e0, 0xe8e8, 0xea00, 0xea80, 0xea88, 0xeaa0, 0xeaa8, 0xeaaa, 0xeac0, 0xeac8, 0xeae0, 0xeae8, 0xeaea, 0xec00, 0xec80, 0xec88, 0xeca0, 0xeca8, 0xecc0, 0xecc8, 0xeccc, 0xece0, 0xece8, 0xecec, 0xee00, 0xee80, 0xee88, 0xeea0, 0xeea8, 0xeeaa, 0xeec0, 0xeec8, 0xeecc, 0xeee0, 0xeee8, 0xeeea, 0xeeec, 0xeeee, 0xf000, 0xf080, 0xf0a0, 0xf0c0, 0xf0e0, 0xf800, 0xf880, 0xf888, 0xf8a0, 0xf8a8, 0xf8c0, 0xf8c8, 0xf8e0, 0xf8e8, 0xf8f0, 0xf8f8, 0xfa00, 0xfa80, 0xfa88, 0xfaa0, 0xfaa8, 0xfaaa, 0xfac0, 0xfac8, 0xfae0, 0xfae8, 0xfaea, 0xfaf0, 0xfaf8, 0xfafa, 0xfc00, 0xfc80, 0xfc88, 0xfca0, 0xfca8, 0xfcc0, 0xfcc8, 0xfccc, 0xfce0, 0xfce8, 0xfcec, 0xfcf0, 0xfcf8, 0xfcfc, 0xfe00, 0xfe80, 0xfe88, 0xfea0, 0xfea8, 0xfeaa, 0xfec0, 0xfec8, 0xfecc, 0xfee0, 0xfee8, 0xfeea, 0xfeec, 0xfeee, 0xfef0, 0xfef8, 0xfefa, 0xfefc, 0xfefe, 0xff80, 0xff88, 0xffa0, 0xffa8, 0xffaa, 0xffc0, 0xffc8, 0xffcc, 0xffe0, 0xffe8, 0xffea, 0xffec, 0xffee, 0xfff0, 0xfff8, 0xfffa, 0xfffc, 0xfffe]

private theorem keys_eq : keys = (Wt ++ W).map (fun w => w.1) := by
  decide +kernel

private theorem lvc_eq : lvc = W.map (fun w => w.1 * 8 + w.2.1.length) := by
  decide +kernel

private theorem Wt_ok : Wt.all (fun w => wOK w && Nat.ble w.2.1.length 1 && mem w.1 triv) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem W_ok : W.all wOK = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem comp0 : compChk keys = true := by decide +kernel

private theorem inp_rep : ∀ r < 16, ∀ i,
    (inp r).getD i false = (([0xAAAA, 0xCCCC, 0xF0F0, 0xFF00] : List ℕ).getD i 0).testBit r := by
  intro r hr i
  rcases i with _ | _ | _ | _ | i
  · interval_cases r <;> rfl
  · interval_cases r <;> rfl
  · interval_cases r <;> rfl
  · interval_cases r <;> rfl
  · simp [inp]

private theorem finish {f : (Fin 4 → Bool) → Bool} (hf : Monotone f) {M : ℕ} (hM : M < 65536)
    (hrep : ∀ r < 16, M.testBit r = f (pt r)) {s : ℕ} (hs1 : M ∈ triv → 1 ≤ s)
    (hs2 : ∀ m, m < 8 → mem (M * 8 + m) lvc = true → m ≤ s) :
    ∃ C : Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧
      ∀ x : Fin 4 → Bool, C.eval (List.ofFn x) = f x := by
  have hk : M ∈ keys := comp_spec comp0 hM (mono_spec hf hrep)
  rw [keys_eq] at hk
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hk
  rcases List.mem_append.1 hw with h | h
  · have h1 := List.all_eq_true.1 Wt_ok w h
    simp only [Bool.and_eq_true] at h1
    obtain ⟨hm, _, hc⟩ := wOK_spec h1.1.1 hrep
    refine ⟨⟨w.2.1, w.2.2⟩, hm, ?_, hc⟩
    have h2 := hs1 (mem_iff.1 h1.2)
    have h3 := Nat.le_of_ble_eq_true h1.1.2
    show w.2.1.length ≤ s
    omega
  · have h1 := List.all_eq_true.1 W_ok w h
    obtain ⟨hm, hl, hc⟩ := wOK_spec h1 hrep
    refine ⟨⟨w.2.1, w.2.2⟩, hm, ?_, hc⟩
    have h2 : mem (w.1 * 8 + w.2.1.length) lvc = true := by
      apply mem_iff.2
      rw [lvc_eq]
      exact List.mem_map.2 ⟨w, h, rfl⟩
    show w.2.1.length ≤ s
    exact hs2 _ (by omega) h2

private theorem main : ∀ (f : (Fin 4 → Bool) → Bool) (s : ℕ), Monotone f →
  (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ s ∧
    (C.gates.filter (fun g => g.op.eval [true] = false)).length ≤ 1 ∧
    ∀ x : Fin 4 → Bool, C.eval (List.ofFn x) = f x) →
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧
    ∀ x : Fin 4 → Bool, C.eval (List.ofFn x) = f x := by
  intro f s hf ⟨C, hfan, hsz, hnot, hC⟩
  have hsz' : C.gates.length ≤ s := hsz
  by_cases h0 : C.gates = []
  · refine ⟨C, ?_, hsz, hC⟩
    intro g hg
    rw [h0] at hg
    simp at hg
  have hpos : 1 ≤ C.gates.length := by
    rcases hg : C.gates with _ | ⟨g, t⟩
    · exact absurd hg h0
    · simp
  rcases le_or_gt C.gates.length 6 with hle | hgt
  · obtain ⟨ws', S', d', hd, h1, h2, h3, h4⟩ := sim C.gates [0xAAAA, 0xCCCC, 0xF0F0, 0xFF00] inp [] 6 0
      false hfan hnot (fun h => absurd h (by decide)) (fun r _ => rfl) inp_rep
      (fun w hw => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)) (by simp) hle safe_root
    have hrepM : ∀ r < 16, (ws'.getD C.output 0).testBit r = f (pt r) := by
      intro r hr
      have h5 := hC (pt r)
      rw [ofFn_pt] at h5
      rw [← h5]
      exact (h1 r hr C.output).symm
    have hmem := getD_pool h2 C.output
    refine finish hf (pool_lt h3 _ hmem) hrepM (fun _ => by omega) ?_
    intro m hm hmm
    rcases List.mem_append.1 hmem with h | h
    · have h6 := h4 _ h m hm hmm
      omega
    · have h6 := triv_ok (d := 0) h m hm hmm
      omega
  · have hM : ofB (r16.map (fun r => f (pt r))) < 65536 := by
      have h5 := ofB_lt (r16.map (fun r => f (pt r)))
      simpa [r16] using h5
    refine finish hf hM ?_ (fun _ => by omega) (fun m hm _ => by omega)
    intro r hr
    rw [testBit_ofB]
    interval_cases r <;> rfl

end PEqualNP.Outside.L_meta_115669

theorem PEqualNP.Outside.L_meta_115669 : ∀ (f : (Fin 4 → Bool) → Bool) (s : ℕ), Monotone f →
  (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ s ∧
    (C.gates.filter (fun g => g.op.eval [true] = false)).length ≤ 1 ∧
    ∀ x : Fin 4 → Bool, C.eval (List.ofFn x) = f x) →
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧
    ∀ x : Fin 4 → Bool, C.eval (List.ofFn x) = f x :=
  PEqualNP.Outside.L_meta_115669.main
