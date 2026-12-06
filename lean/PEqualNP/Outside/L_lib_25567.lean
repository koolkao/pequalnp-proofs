import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25567

open UniformTemplate

private theorem encode (n : ℕ) (f : ℕ → Fin 3) :
    ∃ c < 3 ^ n, ∀ i < n, dig 3 c (i+1) = (f i).val := by
  induction n generalizing f with
  | zero => exact ⟨0, by decide, by simp⟩
  | succ n ih =>
    obtain ⟨c, hc, hd⟩ := ih (fun i => f (i+1))
    have h := (f 0).isLt
    refine ⟨(f 0).val + 3*c, ?_, ?_⟩
    · rw [pow_succ]
      omega
    · intro i hi
      cases i with
      | zero => simp [dig, Nat.mod_eq_of_lt h]
      | succ i =>
        have hh := hd i (by omega)
        simp only [dig, Nat.add_one_sub_one] at hh ⊢
        rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide),
          Nat.div_eq_of_lt h, Nat.zero_add]
        exact hh

private theorem color_iff (n m : ℕ) : threeCol n m = true ↔
    ∃ f : ℕ → Fin 3, ∀ u v, u < n → v < n → adj m u v = true → f u ≠ f v := by
  simp only [threeCol, List.any_eq_true, List.all_eq_true, List.mem_range,
    Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  constructor
  · rintro ⟨c, _, h⟩
    let f (i : ℕ) : Fin 3 := ⟨dig 3 c (i+1), Nat.mod_lt _ (by decide)⟩
    refine ⟨f, ?_⟩
    intro u v hu hv he eq
    have hh := h u hu v hv
    simp [he] at hh
    exact hh (congrArg Fin.val eq)
  · rintro ⟨f, hf⟩
    obtain ⟨c, hc, hd⟩ := encode n f
    refine ⟨c, hc, ?_⟩
    intro u hu v hv
    cases he : adj m u v with
    | false => simp
    | true =>
      have h := hf u v hu hv he
      simpa [hd u hu, hd v hv] using (fun e => h (Fin.val_injective e) : (f u).val ≠ (f v).val)

private def bit (a b : Fin 3) : ZMod 2 := if b = a + 1 then 0 else 1

private theorem bit_rule : ∀ a b c : Fin 3, a ≠ b → b ≠ c → a ≠ c →
    bit a b = bit b c ∧ bit a c = bit a b + 1 := by decide

private def sign (b : ZMod 2) : ZMod 3 := if b = 0 then 1 else -1

private theorem sign_rule : ∀ x y z : ZMod 2, x = y → z = x+1 →
    sign x + sign y + -sign z = 0 := by decide

private def form (t : ℕ → ℕ → ZMod 2) (a b : ℕ) : ZMod 3 :=
  if a < b then sign (t a b) else if b < a then -sign (t b a) else 0

private theorem skew (t : ℕ → ℕ → ZMod 2) (a b : ℕ) : form t b a = -form t a b := by
  rcases lt_trichotomy a b with h | rfl | h <;> simp [form, *, Nat.not_lt_of_ge, le_of_lt]

private theorem adj_sym (m a b : ℕ) : adj m a b = adj m b a := by
  simp [adj, pairIdx, min_comm a b, max_comm a b, bne_comm]

private def total {V : Type} (s : V → V → ZMod 3) (w : Nat → V) (k : Nat) :=
  ∑ i ∈ Finset.range k, s (w i) (w (i+1))

private def weight {V : Type} {G : SimpleGraph V} (s : V → V → ZMod 3) {u v : V} :
    G.Walk u v → ZMod 3
  | .nil => 0
  | .cons (u := x) (v := y) _ p => s x y + weight s p

private theorem weight_total {V : Type} {G : SimpleGraph V} (s : V → V → ZMod 3)
    {u v : V} (p : G.Walk u v) : weight s p = total s p.getVert p.length := by
  induction p with
  | nil => simp [total,weight]
  | cons h p ih =>
    simp [weight,total,Finset.sum_range_succ',ih,add_comm (s _ _)]

private theorem weight_append {V : Type} {G : SimpleGraph V} (s : V → V → ZMod 3)
    {u v z : V} (p : G.Walk u v) (q : G.Walk v z) :
    weight s (p.append q) = weight s p + weight s q := by
  induction p with
  | nil => simp [weight]
  | cons h p ih => simp [weight,ih,add_assoc]

private theorem weight_rev {V : Type} {G : SimpleGraph V} (s : V → V → ZMod 3)
    (hs : ∀ u v, G.Adj u v → s u v = -s v u) {u v : V} (p : G.Walk u v) :
    weight s p.reverse = -weight s p := by
  induction p with
  | nil => simp [weight]
  | cons h p ih =>
    rw [SimpleGraph.Walk.reverse_cons,weight_append,ih]
    simp only [weight]
    have hh := hs _ _ h
    rw [hh]
    abel

private theorem potential {V : Type} (G : SimpleGraph V) (s : V → V → ZMod 3)
    (hs : ∀ u v, G.Adj u v → s u v = -s v u)
    (hc : ∀ u (p : G.Walk u u), weight s p = 0) :
    ∃ col : V → ZMod 3, ∀ u v, G.Adj u v → col u = col v → s u v = 0 := by
  classical
  let R : Setoid V := {
    r := fun x y => Nonempty (G.Walk x y)
    iseqv := ⟨fun _ => ⟨.nil⟩, fun ⟨p⟩ => ⟨p.reverse⟩, fun ⟨p⟩ ⟨q⟩ => ⟨p.append q⟩⟩ }
  let c (x : V) := Quotient.mk R x
  have path (x : V) : Nonempty (G.Walk (c x).out x) := Quotient.exact (Quotient.out_eq (c x))
  let p (x : V) := (path x).some
  refine ⟨fun x => weight s (p x), ?_⟩
  intro u v huv he
  have same : c u = c v := Quotient.sound (show Nonempty (G.Walk u v) from ⟨huv.toWalk⟩)
  have cmp {x y : V} (q : G.Walk x u) (t : G.Walk y v) (e : x = y)
      (h : weight s q = weight s t) : s u v = 0 := by
    subst y
    have hloop := hc x (q.append (.cons huv t.reverse))
    rw [weight_append, weight, weight_rev s hs, h] at hloop
    linear_combination hloop
  exact cmp (p u) (p v) (congrArg Quotient.out same) he

private theorem all_triangles {n m : ℕ} {t : ℕ → ℕ → ZMod 2}
    (ht : ∀ a b c, a < b → b < c → c < n → adj m a b = true → adj m b c = true →
      adj m a c = true → t a b = t b c ∧ t a c = t a b + 1)
    (a b c : ℕ) (ha : a < n) (hb : b < n) (hc : c < n)
    (hab : adj m a b = true) (hbc : adj m b c = true) (hac : adj m a c = true) :
    form t a b + form t b c + form t c a = 0 := by
  let C (x y z : ℕ) := form t x y + form t y z + form t z x = 0
  have rot {x y z} (h : C x y z) : C y z x := by
    unfold C at *
    linear_combination h
  have rev {x y z} (h : C x y z) : C z y x := by
    unfold C at *
    rw [skew t y z, skew t x y, skew t z x]
    linear_combination -h
  have sorted {x y z} (hxy : x < y) (hyz : y < z) (hz : z < n)
      (exy : adj m x y = true) (eyz : adj m y z = true) (exz : adj m x z = true) :
      C x y z := by
    obtain ⟨h1, h2⟩ := ht x y z hxy hyz hz exy eyz exz
    have hxz := lt_trans hxy hyz
    simpa [C, form, hxy, hyz, hxz, Nat.not_lt_of_ge hxz.le] using sign_rule _ _ _ h1 h2
  have ne {x y} (e : adj m x y = true) : x ≠ y := by
    rintro rfl
    simp [adj] at e
  have h₁ := ne hab
  have h₂ := ne hbc
  have h₃ := ne hac
  change C a b c
  rcases (show a < b ∧ b < c ∨ b < c ∧ c < a ∨ c < a ∧ a < b ∨
      c < b ∧ b < a ∨ a < c ∧ c < b ∨ b < a ∧ a < c by omega) with h|h|h|h|h|h
  · apply sorted h.1 h.2
    all_goals assumption
  · apply rot ∘ rot
    apply sorted h.1 h.2
    all_goals first | assumption | rwa [adj_sym]
  · apply rot
    apply sorted h.1 h.2
    all_goals first | assumption | rwa [adj_sym]
  · apply rev
    apply sorted h.1 h.2
    all_goals first | assumption | rwa [adj_sym]
  · apply rot ∘ rot ∘ rev
    apply sorted h.1 h.2
    all_goals first | assumption | rwa [adj_sym]
  · apply rot ∘ rev
    apply sorted h.1 h.2
    all_goals first | assumption | rwa [adj_sym]

end PEqualNP.Outside.L_lib_25567

theorem PEqualNP.Outside.L_lib_25567 : ∀ n m : ℕ,
  (∀ s : ℕ → ℕ → ZMod 3, (∀ x y : ℕ, s y x = - s x y) →
    (∀ a b c : ℕ, a < n → b < n → c < n →
      PEqualNP.UniformTemplate.adj m a b = true → PEqualNP.UniformTemplate.adj m b c = true →
      PEqualNP.UniformTemplate.adj m a c = true → s a b + s b c + s c a = 0) →
    ∀ (L : ℕ) (w : ℕ → ℕ), w L = w 0 →
      (∀ i : ℕ, i < L → w i < n ∧ w (i + 1) < n ∧ PEqualNP.UniformTemplate.adj m (w i) (w (i + 1)) = true) →
      ∑ i ∈ Finset.range L, s (w i) (w (i + 1)) = 0) →
  (PEqualNP.UniformTemplate.threeCol n m = true ↔
    ∃ t : ℕ → ℕ → ZMod 2, ∀ a b c : ℕ, a < b → b < c → c < n →
      PEqualNP.UniformTemplate.adj m a b = true → PEqualNP.UniformTemplate.adj m b c = true →
      PEqualNP.UniformTemplate.adj m a c = true → t a b = t b c ∧ t a c = t a b + 1) := by
  intro n m hclosed
  rw [PEqualNP.Outside.L_lib_25567.color_iff]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨fun a b => PEqualNP.Outside.L_lib_25567.bit (f a) (f b), ?_⟩
    intro a b c hab hbc hc eab ebc eac
    exact PEqualNP.Outside.L_lib_25567.bit_rule _ _ _ (hf _ _ (by omega) (by omega) eab)
      (hf _ _ (by omega) hc ebc) (hf _ _ (by omega) hc eac)
  · rintro ⟨t, ht⟩
    let G : SimpleGraph ℕ := {
      Adj := fun u v => u < n ∧ v < n ∧ PEqualNP.UniformTemplate.adj m u v = true
      symm := ⟨fun {u v} h => ⟨h.2.1, h.1, (PEqualNP.Outside.L_lib_25567.adj_sym m u v) ▸ h.2.2⟩⟩
      loopless := ⟨fun u h => by simpa [PEqualNP.UniformTemplate.adj] using h.2.2⟩ }
    have loop (u : ℕ) (p : G.Walk u u) : PEqualNP.Outside.L_lib_25567.weight (PEqualNP.Outside.L_lib_25567.form t) p = 0 := by
      rw [PEqualNP.Outside.L_lib_25567.weight_total]
      exact hclosed (PEqualNP.Outside.L_lib_25567.form t) (PEqualNP.Outside.L_lib_25567.skew t) (PEqualNP.Outside.L_lib_25567.all_triangles ht) p.length p.getVert
        (by simp) (fun _ hi => p.adj_getVert_succ hi)
    obtain ⟨f, hf⟩ := PEqualNP.Outside.L_lib_25567.potential G (PEqualNP.Outside.L_lib_25567.form t) (fun u v _ => PEqualNP.Outside.L_lib_25567.skew t v u) loop
    refine ⟨f, ?_⟩
    intro u v hu hv he eq
    have hz := hf u v ⟨hu, hv, he⟩ eq
    have hne : u ≠ v := by
      rintro rfl
      simp [PEqualNP.UniformTemplate.adj] at he
    have nz : ∀ b : ZMod 2, PEqualNP.Outside.L_lib_25567.sign b ≠ 0 := by decide
    rcases lt_or_gt_of_ne hne with h | h
    · exact nz _ (by simpa [PEqualNP.Outside.L_lib_25567.form, h] using hz)
    · exact nz _ (by simpa [PEqualNP.Outside.L_lib_25567.form, h, Nat.not_lt_of_ge h.le] using hz)
