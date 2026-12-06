import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25537
open UniformTemplate

private theorem mask_bits (k : Nat) (p : Nat → Bool) (i : Nat) :
    (maskOf k p).testBit i = true ↔ i < k ∧ p i = true := by
  induction k with
  | zero => simp [maskOf]
  | succ k ih =>
    simp only [maskOf, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at *
    split <;> rename_i h
    · rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
      simp only [Bool.or_eq_true, decide_eq_true_eq, ih]
      by_cases he : k = i
      · subst i
        simp [h]
      · constructor
        · rintro (⟨hk,hp⟩ | heq)
          · exact ⟨by omega,hp⟩
          · omega
        · rintro ⟨hk,hp⟩
          exact Or.inl ⟨by omega,hp⟩
    · rw [ih]
      have ne : i = k → p i ≠ true := fun he => he ▸ h
      grind

private abbrev Pred := Nat → Nat → Nat → Prop

private def Valid (j : Nat) (s : List Rule) := ∀ d, wfAux 2 d true j s = true

private theorem valid_cat {j : Nat} {s t : List Rule} (a : Valid j s)
    (b : Valid (j + s.length) t) : Valid j (s ++ t) := by
  induction s generalizing j with
  | nil => simpa using b
  | cons v s ih =>
    intro d
    have h := a d
    simp only [List.cons_append, wfAux, Bool.and_eq_true] at h ⊢
    refine ⟨h.1, ih (fun d => ?_) (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using b) d⟩
    exact (Bool.and_eq_true_iff.mp (a d)).2

private def At (s : List Rule) (i : Nat) (p : Pred) :=
  (1 ≤ i ∧ i ≤ s.length) ∧ ∀ n m prv t, 0 < n →
    ((getRel (round n 2 m s prv) i).testBit t = true ↔ t < n^2 ∧ p n m t)

private theorem fold_more (n m : Nat) (prv cur : List Nat) (s : List Rule) :
    ∃ a : List Nat, s.foldl (fun c v => c ++ [evalRule n 2 m prv c v]) cur = cur ++ a ∧
      a.length = s.length := by
  induction s generalizing cur with
  | nil => exact ⟨[], by simp⟩
  | cons v s ih =>
    obtain ⟨a, h, ha⟩ := ih (cur ++ [evalRule n 2 m prv cur v])
    exact ⟨_ :: a, by simpa using h, by simp [ha]⟩

private theorem round_len (n m : Nat) (prv : List Nat) (s : List Rule) :
    (round n 2 m s prv).length = s.length := by
  obtain ⟨a,h,ha⟩ := fold_more n m prv [] s
  simpa [UniformTemplate.round,h] using ha

private theorem keep {s : List Rule} {i : Nat} {p : Pred} (h : At s i p) (a : List Rule) :
    At (s ++ a) i p := by
  refine ⟨⟨h.1.1, by have := h.1.2; simp; omega⟩, ?_⟩
  intro n m prv t hn
  obtain ⟨b,hb,_⟩ := fold_more n m prv (round n 2 m s prv) a
  have hr : round n 2 m (s ++ a) prv = round n 2 m s prv ++ b := by
    simpa only [UniformTemplate.round, List.foldl_append] using hb
  rw [hr, getRel, List.getD_append]
  · exact h.2 n m prv t hn
  · rw [round_len]
    have := h.1
    omega

private theorem last_rule (s : List Rule) (v : Rule) (n m : Nat) (prv : List Nat) :
    getRel (round n 2 m (s ++ [v]) prv) (s.length+1) =
      evalRule n 2 m prv (round n 2 m s prv) v := by
  simp only [getRel, UniformTemplate.round, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.add_sub_cancel,
    List.getD_eq_getElem?_getD]
  change ((round n 2 m s prv ++ [_])[s.length]?).getD 0 = _
  rw [List.getElem?_append_right (by rw [round_len]), round_len]
  simp

private def Can (p : Pred) := ∀ s : List Rule, ∃ a : List Rule,
    Valid s.length a ∧ At (s ++ a) (s ++ a).length p

private theorem push (s : List Rule) (v : Rule) (p : Pred)
    (h : ∀ n m prv t, 0 < n →
      ((evalRule n 2 m prv (round n 2 m s prv) v).testBit t = true ↔ t < n^2 ∧ p n m t)) :
    At (s ++ [v]) (s ++ [v]).length p := by
  simp only [List.length_append, List.length_singleton]
  exact ⟨⟨by omega, by simp⟩, fun n m prv t hn => by rw [last_rule]; exact h n m prv t hn⟩

private theorem unary {p q : Pred} (hp : Can p) (op : Nat → Rule)
    (hv : ∀ j, 0 < j → Valid j [op j])
    (hs : ∀ s, At s s.length p → ∀ n m prv t, 0 < n →
      ((evalRule n 2 m prv (round n 2 m s prv) (op s.length)).testBit t = true ↔
        t < n^2 ∧ q n m t)) : Can q := by
  intro s
  obtain ⟨a, va, ha⟩ := hp s
  let b := s ++ a
  refine ⟨a ++ [op b.length], valid_cat va (by simpa [b] using hv b.length ha.1.1), ?_⟩
  simpa only [b, List.append_assoc] using push b (op b.length) q (hs b ha)

private theorem binary {p q u : Pred} (hp : Can p) (hq : Can q) (op : Nat → Nat → Rule)
    (hv : ∀ i j, 0 < i → i ≤ j → Valid j [op i j])
    (hs : ∀ s i, At s i p → At s s.length q → ∀ n m prv t, 0 < n →
      ((evalRule n 2 m prv (round n 2 m s prv) (op i s.length)).testBit t = true ↔
        t < n^2 ∧ u n m t)) : Can u := by
  intro s
  obtain ⟨a, va, ha⟩ := hp s
  let b := s ++ a
  obtain ⟨c, vc, hc⟩ := hq b
  let f := b ++ c
  have hk := keep ha c
  let v := op b.length f.length
  refine ⟨a ++ c ++ [v], valid_cat (valid_cat va (by simpa [b] using vc)) ?_, ?_⟩
  · simpa [b,f,v,Nat.add_assoc] using hv b.length f.length hk.1.1 hk.1.2
  · simpa only [b,f,List.append_assoc] using push f v u (hs f b.length hk hc)

private theorem equiv {p q : Pred} (h : Can p)
    (e : ∀ n m t, 0 < n → t < n^2 → (p n m t ↔ q n m t)) : Can q := by
  intro s
  obtain ⟨a,v,h⟩ := h s
  refine ⟨a,v,h.1,?_⟩
  intro n m prv t hn
  rw [h.2 n m prv t hn]
  exact and_congr_right (e n m t hn)

private theorem conj {p q : Pred} (a : Can p) (b : Can q) :
    Can (fun n m t => p n m t ∧ q n m t) := by
  apply binary a b Rule.and
  · intro i j hi hij d
    simp [wfAux,show 1 ≤ i from hi,hij, show 1 ≤ j by omega]
  · intro s i h k n m prv t hn
    simp only [evalRule, Nat.testBit_and, Bool.and_eq_true, h.2 n m prv t hn, k.2 n m prv t hn]
    tauto

private theorem neg {p : Pred} (a : Can p) : Can (fun n m t => ¬p n m t) := by
  apply unary a Rule.not
  · intro j hj d
    simp [wfAux,show 1 ≤ j from hj]
  · intro s h n m prv t hn
    simp only [evalRule,Nat.testBit_xor,Nat.testBit_two_pow_sub_one]
    have hc := h.2 n m prv t hn
    by_cases ht : t < n^2 <;> cases heq : (getRel (round n 2 m s prv) s.length).testBit t <;>
      simp_all

private theorem disj {p q : Pred} (a : Can p) (b : Can q) :
    Can (fun n m t => p n m t ∨ q n m t) := by
  apply binary a b Rule.or
  · intro i j hi hij d
    simp [wfAux,show 1 ≤ i from hi,hij, show 1 ≤ j by omega]
  · intro s i h k n m prv t hn
    simp only [evalRule,Nat.testBit_or,Bool.or_eq_true,h.2 n m prv t hn,k.2 n m prv t hn]
    tauto

private theorem atom (v : Rule) (p : Pred)
    (hv : ∀ j, Valid j [v])
    (h : ∀ n m prv cur t, (evalRule n 2 m prv cur v).testBit t = true ↔ t < n^2 ∧ p n m t) :
    Can p := fun s => ⟨[v], hv _, push s v p (fun n m prv t _ => h n m prv _ t)⟩

private theorem topP : Can (fun _ _ _ => True) := by
  apply atom (.eq 1 1)
  · intro j d
    simp [wfAux]
  · intro n m prv cur t
    simp [evalRule,mask_bits]

private theorem ltP (a b : Nat) (ha : a = 1 ∨ a = 2) (hb : b = 1 ∨ b = 2) :
    Can (fun n _ t => dig n t a < dig n t b) := by
  apply atom (.lt a b)
  · intro j d
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [wfAux]
  · intro n m prv cur t
    simp [evalRule,mask_bits]

private theorem edgeP : Can (fun n m t => adj m (dig n t 1) (dig n t 2) = true) := by
  apply atom (.E 1 2)
  · intro j d
    simp [wfAux]
  · intro n m prv cur t
    simp [evalRule,mask_bits]

private theorem digits {n t : Nat} (hn : 0 < n) (ht : t < n^2) :
    dig n t 1 = t % n ∧ dig n t 2 = t / n := by
  have h : t / n < n := (Nat.div_lt_iff_lt_mul hn).2 (by simpa [pow_two] using ht)
  simp [dig,Nat.mod_eq_of_lt h]

private theorem coded {n x y : Nat} (hx : x < n) (hy : y < n) :
    x + n*y < n^2 ∧ dig n (x+n*y) 1 = x ∧ dig n (x+n*y) 2 = y := by
  have h : x + n*y < n^2 := by
    have := Nat.mul_le_mul_left n (show y+1 ≤ n by omega)
    rw [Nat.mul_add] at this
    rw [pow_two]
    omega
  rw [(digits (by omega) h).1,(digits (by omega) h).2,Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt hx,Nat.mod_eq_of_lt hx]
  exact ⟨h,rfl,by simp⟩

private theorem replace_digits {n t v a : Nat} (hn : 0 < n) (ht : t < n^2)
    (hv : v < n) (ha : a = 1 ∨ a = 2) :
    let w := setDig n t a v
    w < n^2 ∧ dig n w a = v ∧ dig n w (3-a) = dig n t (3-a) := by
  have hd := digits hn ht
  have hx := Nat.mod_lt t hn
  have hy : t / n < n := (Nat.div_lt_iff_lt_mul hn).2 (by simpa [pow_two] using ht)
  have splitT := Nat.mod_add_div t n
  rcases ha with rfl | rfl
  · have hw : setDig n t 1 v = v + n*(t/n) := by
      simp only [setDig,hd.1,Nat.sub_self,pow_zero,Nat.mul_one]
      omega
    simpa [hw,hd.2] using coded hv hy
  · have hw : setDig n t 2 v = t%n + n*v := by
      simp only [setDig,hd.2,show 2-1 = 1 by decide,pow_one]
      rw [Nat.mul_comm (t/n),Nat.mul_comm v]
      omega
    have hh := coded hx hv
    exact ⟨hw ▸ hh.1,hw ▸ hh.2.2,by rw [hw]; exact hh.2.1.trans hd.1.symm⟩

private theorem existsP {p : Pred} (hp : Can p) (a : Nat) (ha : a = 1 ∨ a = 2) :
    Can (fun n m t => ∃ v < n, p n m (setDig n t a v)) := by
  apply unary hp (.ex a)
  · intro j hj d
    rcases ha with rfl | rfl <;> simp [wfAux,show 1 ≤ j from hj]
  · intro s h n m prv t hn
    simp only [evalRule,mask_bits,List.any_eq_true,List.mem_range,h.2 n m prv _ hn]
    apply and_congr_right
    intro ht
    exact exists_congr fun v => and_congr_right fun hv =>
      and_iff_right (replace_digits hn ht hv ha).1

private theorem threshold (k a : Nat) (ha : a = 1 ∨ a = 2) :
    Can (fun n _ t => k ≤ dig n t a) := by
  induction k generalizing a with
  | zero => exact equiv topP (by simp)
  | succ k ih =>
    let b := 3-a
    have hb : b = 1 ∨ b = 2 := by dsimp [b]; omega
    have he : 3-b = a := by dsimp [b]; omega
    apply equiv (existsP (conj (ih b hb) (ltP b a hb ha)) b hb)
    intro n m t hn ht
    have hu (v) (hv : v < n) := replace_digits hn ht hv hb
    simp only [he] at hu
    constructor
    · rintro ⟨v,hv,hk,hl⟩
      rw [(hu v hv).2.1,(hu v hv).2.2] at *
      omega
    · intro hk
      have hd : dig n t a < n := Nat.mod_lt _ hn
      have hv : k < n := by omega
      exact ⟨k,hv,by rw [(hu k hv).2.1],by rw [(hu k hv).2.1,(hu k hv).2.2]; omega⟩

private theorem equalP (k a : Nat) (ha : a = 1 ∨ a = 2) : Can (fun n _ t => dig n t a = k) :=
  equiv (conj (threshold k a ha) (neg (threshold (k+1) a ha))) (by
    intro n m t _ _
    omega)

private theorem someP (k : Nat) (p : Nat → Pred) (h : ∀ i, Can (p i)) :
    Can (fun n m t => ∃ i < k, p i n m t) := by
  induction k with
  | zero => exact equiv (neg topP) (by simp)
  | succ k ih =>
    apply equiv (disj ih (h k))
    intro n m t _ _
    exact (Nat.exists_lt_succ_right).symm

private theorem allP (k : Nat) (p : Nat → Pred) (h : ∀ i, Can (p i)) :
    Can (fun n m t => ∀ i < k, p i n m t) := by
  apply equiv (neg (someP k _ (fun i => neg (h i))))
  simp

private theorem belowP (k : Nat) : Can (fun n _ _ => k < n) := by
  apply equiv (existsP (equalP k 1 (Or.inl rfl)) 1 (Or.inl rfl))
  intro n m t hn ht
  constructor
  · rintro ⟨v,hv,h⟩
    rw [(replace_digits hn ht hv (Or.inl rfl)).2.1] at h
    exact h ▸ hv
  · intro h
    exact ⟨k,h,(replace_digits hn ht h (Or.inl rfl)).2.1⟩

private theorem sizeP (k : Nat) : Can (fun n _ _ => n = k+1) := by
  apply equiv (conj (belowP k) (neg (belowP (k+1))))
  intro n m t _ _
  omega

private theorem selected (i j : Nat) : Can (fun n m _ => i < n ∧ j < n ∧ adj m i j = true) := by
  have h := conj (conj (equalP i 1 (Or.inl rfl)) (equalP j 2 (Or.inr rfl))) edgeP
  apply equiv (existsP (existsP h 2 (Or.inr rfl)) 1 (Or.inl rfl))
  intro n m t hn ht
  let z (x y : Nat) := setDig n (setDig n t 1 x) 2 y
  change (∃ x < n, ∃ y < n, (dig n (z x y) 1 = i ∧ dig n (z x y) 2 = j) ∧
    adj m (dig n (z x y) 1) (dig n (z x y) 2) = true) ↔ _
  have hz (x y : Nat) (hx : x < n) (hy : y < n) :
      dig n (z x y) 1 = x ∧ dig n (z x y) 2 = y := by
    have h1 := replace_digits hn ht hx (a := 1) (Or.inl rfl)
    have h2 := replace_digits hn h1.1 hy (a := 2) (Or.inr rfl)
    exact ⟨h2.2.2.trans h1.2.1,h2.2.1⟩
  constructor
  · rintro ⟨x,hx,y,hy,⟨hi,hj⟩,hm⟩
    obtain ⟨h1,h2⟩ := hz x y hx hy
    rw [h1] at hi
    rw [h2] at hj
    rw [h1,h2] at hm
    exact ⟨hi ▸ hx,hj ▸ hy,hi ▸ hj ▸ hm⟩
  · rintro ⟨hi,hj,hm⟩
    obtain ⟨h1,h2⟩ := hz i j hi hj
    exact ⟨i,hi,j,hj,⟨h1,h2⟩,by rwa [h1,h2]⟩

private theorem pairP (c i j : Nat) : Can (fun n m _ =>
    ¬ (i < n ∧ j < n ∧ adj m i j = true ∧ dig 3 c (i+1) = dig 3 c (j+1))) := by
  by_cases h : dig 3 c (i+1) = dig 3 c (j+1)
  · apply equiv (neg (selected i j))
    simp [h]
  · exact equiv topP (by simp [h])

private theorem classifier (N : Nat) : Can (fun n m _ => n ≤ N ∧ threeCol n m = true) := by
  apply equiv (someP N _ (fun k => conj (sizeP k) (someP (3^(k+1)) _ (fun c =>
    allP (k+1) _ (fun i => allP (k+1) _ (fun j => pairP c i j))))))
  intro n m t hn _
  simp only [threeCol,List.any_eq_true,List.all_eq_true,List.mem_range,Bool.not_eq_true',
    Bool.and_eq_false_iff,beq_eq_false_iff_ne]
  constructor
  · rintro ⟨k,hk,rfl,c,hc,h⟩
    refine ⟨by omega,c,hc,?_⟩
    intro i hi j hj
    specialize h i hi j hj
    cases he : adj m i j <;> simp_all
  · rintro ⟨hnN,c,hc,h⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    refine ⟨k,by omega,rfl,c,hc,?_⟩
    intro i hi j hj
    specialize h i hi j hj
    cases he : adj m i j <;> simp_all

private theorem solve (N : Nat) : ∃ rules : List Rule, WellFormed 2 true rules = true ∧
    rightTo N 2 rules = true := by
  obtain ⟨a,va,h⟩ := classifier N []
  simp only [List.nil_append,List.length_nil] at va h
  have hpos := h.1.1
  refine ⟨a,?_,?_⟩
  · cases a with
    | nil => simp at hpos
    | cons v vs => exact Bool.and_eq_true_iff.mpr ⟨rfl,va _⟩
  · simp only [rightTo,List.all_eq_true,List.mem_range,beq_iff_eq]
    intro k hk m _
    let n := k+1
    have hn : 0 < n := by dsimp [n]; omega
    have hnN : n ≤ N := hk
    have hr (prv : List Nat) (t : Nat) := h.2 n m prv t hn
    have hit (j : Nat) (hj : 0 < j) (prv : List Nat) :
        ∃ z, iter n 2 m a j prv = round n 2 m a z := by
      induction j generalizing prv with
      | zero => omega
      | succ j ih =>
        cases j with
        | zero => exact ⟨_,rfl⟩
        | succ j => exact ih (by omega) _
    obtain ⟨z,hz⟩ := hit (a.length * n^2) (Nat.mul_pos hpos (pow_pos hn _)) (a.map fun _ => 0)
    change (getRel (iter n 2 m a _ _) a.length == 2^(n^2)-1) = threeCol n m
    rw [hz,Bool.eq_iff_iff,beq_iff_eq]
    constructor
    · intro he
      have ht := (hr z 0).1 (by rw [he,Nat.testBit_two_pow_sub_one]; simp [Nat.zero_lt_of_lt hn])
      exact ht.2.2
    · intro hc
      apply Nat.eq_of_testBit_eq
      intro t
      rw [Bool.eq_iff_iff,hr,Nat.testBit_two_pow_sub_one]
      simp [hc,hnN]

end PEqualNP.Outside.L_lib_25537

theorem PEqualNP.Outside.L_lib_25537 : ∀ N : ℕ, ∃ rules : List PEqualNP.UniformTemplate.Rule, PEqualNP.UniformTemplate.WellFormed 2 true rules = true ∧ PEqualNP.UniformTemplate.rightTo N 2 rules = true := by
  exact PEqualNP.Outside.L_lib_25537.solve
