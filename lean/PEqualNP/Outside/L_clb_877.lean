import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_877

open CircuitLowerBounds

private theorem idx_lt {i j n : ℕ} (h : i < j) (hn : j < n) :
    j.choose 2 + i < n.choose 2 := by
  have ht : (j+1).choose 2 = j + j.choose 2 := by
    simpa using Nat.choose_succ_succ j 1
  have : (j+1).choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 hn
  omega

private def Clique (n k : ℕ) (x : List Bool) :=
  ∃ S : Finset ℕ, S ⊆ Finset.range n ∧ S.card = k ∧
    ∀ i ∈ S, ∀ j ∈ S, i < j → x.getD (j.choose 2 + i) false = true

private theorem clique_iff (n k : ℕ) (x : List Bool) : Clique n k x ↔
    ∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
      x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true := by
  constructor
  · rintro ⟨S, hS, hc, he⟩
    have hb : ∀ i ∈ S, i < n := fun i hi => Finset.mem_range.mp (hS hi)
    refine ⟨S.attachFin hb, by simpa using hc, ?_⟩
    intro i hi j hj hij
    simpa only [Nat.choose_two_right] using
      he i ((Finset.mem_attachFin hb).mp hi) j ((Finset.mem_attachFin hb).mp hj) hij
  · rintro ⟨S, hc, he⟩
    refine ⟨S.map Fin.valEmbedding, ?_, by simpa using hc, ?_⟩
    · intro i hi
      obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hi
      exact Finset.mem_range.mpr v.isLt
    · intro i hi j hj hij
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hi
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hj
      exact (Nat.choose_two_right (w : ℕ)) ▸ he v hv w hw hij

private def pad (M N : ℕ) (x : List Bool) := x ++ List.replicate (N-M) true

private theorem padLen {M N} {x : List Bool} (hx : x.length = M) (h : M ≤ N) :
    (pad M N x).length = N := by simp [pad, hx, Nat.add_sub_of_le h]

private theorem padHigh {M N i} {x : List Bool} (hx : x.length = M) (hi : M ≤ i) (hj : i < N) :
    (pad M N x).getD i false = true := by
  simp [pad, List.getD_eq_getElem?_getD, List.getElem?_append, hx, Nat.not_lt.mpr hi,
    show i-M < N-M by omega]

private theorem padClique {n m k : ℕ} (hm : m ≤ n) (hk : k = 3 + (n-m))
    {x : List Bool} (hx : x.length = m.choose 2) :
    Clique n k (pad (m.choose 2) (n.choose 2) x) ↔ Clique m 3 x := by
  let E := Finset.range n \ Finset.range m
  have hE : E.card = n-m := by
    simp [E, Finset.card_sdiff_of_subset (Finset.range_mono hm)]
  constructor
  · rintro ⟨S, hb, hc, he⟩
    have hcount := Finset.card_sdiff_add_card_inter S E
    have hcap : (S ∩ E).card ≤ E.card := Finset.card_le_card Finset.inter_subset_right
    obtain ⟨T, hT, ht⟩ := Finset.exists_subset_card_eq (s := S \ E) (n := 3) (by omega)
    have hsmall : T ⊆ Finset.range m := by
      intro a ha
      obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.mp (hT ha)
      exact of_not_not fun h => h₂ (Finset.mem_sdiff.mpr ⟨hb h₁,h⟩)
    refine ⟨T,hsmall,ht,?_⟩
    intro i hi j hj hij
    have hp := he i (Finset.mem_sdiff.mp (hT hi)).1 j (Finset.mem_sdiff.mp (hT hj)).1 hij
    rwa [pad, List.getD_append _ _ _ _ (hx ▸ idx_lt hij (Finset.mem_range.mp (hsmall hj)))] at hp
  · rintro ⟨T, hb, hc, he⟩
    have hd : Disjoint T E := Finset.disjoint_left.mpr fun _ ha h => (Finset.mem_sdiff.mp h).2 (hb ha)
    have hbig : T ∪ E ⊆ Finset.range n := Finset.union_subset
      (hb.trans (Finset.range_mono hm)) Finset.sdiff_subset
    refine ⟨T ∪ E,hbig,by rw [Finset.card_union_of_disjoint hd, hE, hc, hk],?_⟩
    intro i hi j hj hij
    by_cases hjm : j < m
    · have hmem : ∀ a ∈ T ∪ E, a < m → a ∈ T := by
        intro a ha h
        exact (Finset.mem_union.mp ha).resolve_right fun p =>
          (Finset.mem_sdiff.mp p).2 (Finset.mem_range.mpr h)
      rw [pad, List.getD_append _ _ _ _ (hx ▸ idx_lt hij hjm)]
      exact he i (hmem i hi (lt_trans hij hjm)) j (hmem j hj hjm) hij
    · apply padHigh hx _ (idx_lt hij (Finset.mem_range.mp (hbig hj)))
      have := Nat.choose_le_choose 2 (Nat.le_of_not_gt hjm)
      omega

private theorem noEmpty (m : ℕ) : ¬Clique m 3 (List.replicate (m.choose 2) false) := by
  rintro ⟨S, hS, hc, he⟩
  obtain ⟨a, ha, b, hb, hn⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
  rcases lt_or_gt_of_ne hn with h | h
  · have := he a ha b hb h
    rw [List.getD_replicate false (idx_lt h (Finset.mem_range.mp (hS hb)))] at this
    contradiction
  · have := he b hb a ha h
    rw [List.getD_replicate false (idx_lt h (Finset.mem_range.mp (hS ha)))] at this
    contradiction

private abbrev Wire := Sum Bool ℕ

private def readWire {α : Type} (c : Bool → α) (f : ℕ → α) : Wire → α := Sum.elim c f

private def wireNum : Wire → Option ℕ
  | .inr j => some j
  | .inl _ => none

private def op (b : Bool) : GateOp := if b then .and else .or

private def spec (b : Bool) (l : List Wire) : Gate :=
  if Sum.inl (!b) ∈ l then ⟨op (!b), []⟩ else ⟨op b, l.filterMap wireNum⟩

private def mode (g : Gate) := match g.op with
  | .and => true
  | _ => false

private def rewire (r : ℕ → Wire) (g : Gate) := spec (mode g) (g.inputs.map r)

private theorem mode_ok {g : Gate} (h : g.op = .and ∨ g.op = .or) : op (mode g) = g.op := by
  rcases h with h | h <;> simp [mode, h, op]

private theorem allowed (r : ℕ → Wire) (g : Gate) :
    (rewire r g).op = .and ∨ (rewire r g).op = .or := by
  unfold rewire spec
  split <;> simp [op]

private theorem eval_op (b : Bool) (l : List Bool) :
    (op b).eval l = b ↔ ∀ a ∈ l, a = b := by
  cases b <;> simp [op, GateOp.eval]

private theorem mem_nums (l : List Wire) (i : ℕ) :
    i ∈ l.filterMap wireNum ↔ Sum.inr i ∈ l := by
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨w, hw, h⟩
    cases w with
    | inl _ => contradiction
    | inr j => cases h; exact hw
  · exact fun h => ⟨_, h, rfl⟩

private theorem eval_spec (b : Bool) (l : List Wire) (f : ℕ → Bool) :
    (spec b l).op.eval ((spec b l).inputs.map f) = (op b).eval (l.map (readWire id f)) := by
  have eqb (u v : Bool) (h : (u = b ↔ v = b)) : u = v := by
    cases b <;> cases u <;> cases v <;> simp_all
  apply eqb
  rw [eval_op]
  by_cases hk : Sum.inl (!b) ∈ l
  · have hbad : ¬∀ a ∈ l.map (readWire id f), a = b := by
      intro h
      have hb := h _ (List.mem_map_of_mem (f := readWire id f) hk)
      cases b <;> contradiction
    cases b <;> simp_all [spec, op, GateOp.eval]
  · simp only [spec, hk, ↓reduceIte, eval_op, List.forall_mem_map, mem_nums]
    constructor
    · intro h w hw
      cases w with
      | inr j => exact h j hw
      | inl v =>
        change v = b
        cases v <;> cases b <;> simp_all
    · exact fun h j hj => h (.inr j) hj

private def bv (v : List Bool) (g : Gate) := g.op.eval (g.inputs.map fun i => v.getD i false)
private def dv (v : List ℕ) (g : Gate) := (g.inputs.map fun i => v.getD i 0).foldr max 0 + 1

private theorem simVal {r : ℕ → Wire} {s t : List Bool}
    (h : ∀ i, readWire id (fun j => s.getD j false) (r i) = t.getD i false)
    {g : Gate} (hg : g.op = .and ∨ g.op = .or) : bv s (rewire r g) = bv t g := by
  unfold bv rewire
  rw [eval_spec, mode_ok hg, List.map_map]
  congr 1
  exact List.map_congr_left fun i _ => h i

private theorem maxBound (l : List ℕ) (d : ℕ) : l.foldr max 0 ≤ d ↔ ∀ v ∈ l, v ≤ d := by
  induction l with
  | nil => simp
  | cons v l ih => simp [ih]

private theorem simDepth {r : ℕ → Wire} {s t : List ℕ}
    (h : ∀ i, readWire (fun _ => 0) (fun j => s.getD j 0) (r i) ≤ t.getD i 0)
    (g : Gate) : dv s (rewire r g) ≤ dv t g := by
  apply Nat.succ_le_succ
  apply (maxBound _ _).2
  simp only [List.forall_mem_map]
  intro j hj
  unfold rewire spec at hj
  split at hj
  · contradiction
  · obtain ⟨i, hi, he⟩ := List.mem_map.mp ((mem_nums _ _).mp hj)
    have hh := h i
    rw [he] at hh
    exact le_trans hh ((maxBound _ _).1 le_rfl _ (List.mem_map_of_mem (f := fun p => t.getD p 0) hi))

private def route (M N i : ℕ) : Wire :=
  if i < M then .inr i else if i < N then .inl true else
  if i < N+M then .inr (M + (i-N)) else if i < 2*N then .inl false else
  .inr (2*M + (i-2*N))

private theorem routeAt {M N : ℕ} (hm : M ≤ N) (t : ℕ) :
    route M N (2*N+t) = .inr (2*M+t) := by
  simp [route, show ¬2*N+t < M by omega, show ¬2*N+t < N by omega,
    show ¬2*N+t < N+M by omega, show ¬2*N+t < 2*N by omega]

private theorem routeInv {M N : ℕ} (i t : ℕ)
    (h : route M N i = .inr (2*M+t)) : i = 2*N+t := by
  unfold route at h
  split_ifs at h <;> simp_all <;> omega

private theorem readApp {α} (s t : List α) (d : α) (i : ℕ) :
    (s++t).getD i d = if i < s.length then s.getD i d else t.getD (i-s.length) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  split <;> rfl

private theorem readLast {α} (s : List α) (a d : α) (i : ℕ) :
    (s++[a]).getD i d = if i = s.length then a else s.getD i d := by
  rcases lt_trichotomy i s.length with h | h | h
  · rw [List.getD_append _ _ _ _ h]
    simp only [h.ne, ↓reduceIte]
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ h.le]
    simp [h.ne']

private def agrees {α : Type} (R : α → α → Prop) (c : Bool → α) (d : α)
    (M N : ℕ) (s t : List α) :=
  ∀ i, R (readWire c (fun j => s.getD j d) (route M N i)) (t.getD i d)

private theorem agreesStep {α : Type} {R : α → α → Prop} {c : Bool → α} {d : α}
    {M N p : ℕ} (hm : M ≤ N) {s t : List α} (hs : s.length = 2*M+p) (ht : t.length = 2*N+p)
    (h : agrees R c d M N s t) {a b : α} (hab : R a b) :
    agrees R c d M N (s++[a]) (t++[b]) := by
  intro i
  rw [readLast, ht]
  by_cases hi : i = 2*N+p
  · subst i
    simp [routeAt hm, readWire, hs, hab]
  · simp only [hi, ↓reduceIte]
    have H := h i
    cases he : route M N i with
    | inl v =>
      rw [he] at H
      exact H
    | inr j =>
      rw [he] at H
      have hj : j ≠ 2*M+p := fun hj => hi (routeInv i p (hj ▸ he))
      simpa only [readWire, Sum.elim_inr, readLast, hs, hj, ↓reduceIte] using H

private def run {α : Type} (f : List α → Gate → α) (gs : List Gate) (s : List α) :=
  gs.foldl (fun w g => w ++ [f w g]) s

private theorem simRun {α : Type} {R : α → α → Prop} {c : Bool → α} {d : α}
    {M N : ℕ} (hm : M ≤ N) (f : List α → Gate → α)
    (step : ∀ {s t : List α}, agrees R c d M N s t → ∀ g : Gate, (g.op = .and ∨ g.op = .or) →
      R (f s (rewire (route M N) g)) (f t g))
    (gs : List Gate) (hg : ∀ g ∈ gs, g.op = .and ∨ g.op = .or)
    {p : ℕ} {s t : List α} (hs : s.length = 2*M+p) (ht : t.length = 2*N+p)
    (h : agrees R c d M N s t) :
    agrees R c d M N (run f (gs.map (rewire (route M N))) s) (run f gs t) := by
  induction gs generalizing p s t with
  | nil => exact h
  | cons g gs ih =>
    apply ih (fun u hu => hg u (List.mem_cons_of_mem _ hu)) (p := p+1)
    · simp [hs, Nat.add_assoc]
    · simp [ht, Nat.add_assoc]
    · exact agreesStep hm hs ht h (step h g (hg g (by simp)))

private def dual (x : List Bool) := x ++ x.map (!·)

private theorem dualLen {x : List Bool} {M : ℕ} (hx : x.length = M) :
    (dual x).length = 2*M := by simp [dual, hx, two_mul]

private theorem dualRead {x : List Bool} {M : ℕ} (hx : x.length = M) (i : ℕ) :
    (dual x).getD i false =
      if i < M then x.getD i false else if i < 2*M then !(x.getD (i-M) false) else false := by
  by_cases hi : i < M
  · rw [dual, readApp, hx]
    simp only [hi, ↓reduceIte]
  · by_cases hj : i < 2*M
    · have hh : i-M < x.length := by omega
      rw [dual, readApp, hx]
      simp only [hi, hj, ↓reduceIte]
      rw [List.getD_eq_getElem _ _ hh, List.getD_eq_getElem _ _ (by simpa using hh)]
      simp
    · rw [List.getD_eq_default _ _ (by rw [dualLen hx]; omega)]
      simp [hi, hj]

private theorem baseVal {M N : ℕ} (hm : M ≤ N) {x : List Bool} (hx : x.length = M) :
    agrees Eq id false M N (dual x) (dual (pad M N x)) := by
  intro i
  rw [dualRead (padLen hx hm)]
  by_cases ha : i < M
  · have hb : i < N := by omega
    simp only [route, ha, hb, ↓reduceIte, readWire, Sum.elim_inr, dualRead hx]
    exact (List.getD_append _ _ _ _ (hx ▸ ha)).symm
  by_cases hb : i < N
  · simp only [route, ha, hb, ↓reduceIte, readWire, Sum.elim_inl, id_eq]
    exact (padHigh hx (by omega) hb).symm
  by_cases hc : i < N+M
  · have hd : i < 2*N := by omega
    have he : ¬M+(i-N) < M := by omega
    have hf : M+(i-N) < 2*M := by omega
    simp only [route, ha, hb, hc, hd, ↓reduceIte, readWire, Sum.elim_inr, dualRead hx,
      he, hf, Nat.add_sub_cancel_left]
    rw [pad, List.getD_append _ _ _ _ (by omega)]
  by_cases hd : i < 2*N
  · simp only [route, ha, hb, hc, hd, ↓reduceIte, readWire, Sum.elim_inl, id_eq]
    rw [padHigh hx (by omega) (by omega)]
    rfl
  · have he : ¬2*M+(i-2*N) < M := by omega
    have hf : ¬2*M+(i-2*N) < 2*M := by omega
    simp only [route, ha, hb, hc, hd, ↓reduceIte, readWire, Sum.elim_inr, dualRead hx, he, hf]

private theorem baseDepth (M N : ℕ) :
    agrees (· ≤ ·) (fun _ => 0) 0 M N (List.replicate (2*M) 0) (List.replicate (2*N) 0) := by
  intro i
  cases route M N i <;> simp [readWire]

private def small (C : Circuit) (M N j : ℕ) : Circuit := ⟨C.gates.map (rewire (route M N)), j⟩

private theorem smallVal {M N : ℕ} (hm : M ≤ N) (C : Circuit)
    (hg : ∀ g ∈ C.gates, g.op = .and ∨ g.op = .or) {x : List Bool} (hx : x.length = M) :
    readWire id (fun i => ((small C M N 0).wires (dual x)).getD i false)
      (route M N C.output) = C.eval (dual (pad M N x)) := by
  apply simRun hm bv (fun h g hg' => simVal (g := g) h hg') C.gates hg (p := 0)
    (by simpa only [Nat.add_zero] using dualLen hx)
    (by simpa only [Nat.add_zero] using dualLen (padLen hx hm)) (baseVal hm hx)

private theorem smallDepth {M N : ℕ} (hm : M ≤ N) (C : Circuit)
    (hg : ∀ g ∈ C.gates, g.op = .and ∨ g.op = .or) (j : ℕ)
    (hj : route M N C.output = .inr j) :
    (small C M N j).depth (2*M) ≤ C.depth (2*N) := by
  have h := simRun hm dv (R := (· ≤ ·)) (c := fun _ => 0) (d := 0)
    (fun h g _ => simDepth h g) C.gates hg (p := 0)
    (by simp : (List.replicate (2*M) 0).length = 2*M+0)
    (by simp : (List.replicate (2*N) 0).length = 2*N+0) (baseDepth M N) C.output
  rw [hj] at h
  exact h

private theorem full (m : ℕ) (hm : 3 ≤ m) : Clique m 3 (List.replicate (m.choose 2) true) := by
  refine ⟨Finset.range 3, Finset.range_mono hm, Finset.card_range _, ?_⟩
  intro i _ j hj hij
  exact List.getD_replicate true (idx_lt hij (lt_of_lt_of_le (Finset.mem_range.mp hj) hm))

end PEqualNP.Outside.L_clb_877

theorem PEqualNP.Outside.L_clb_877 : (∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), 3 ≤ n →
  (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) →
  C.depth (2 * n.choose 2) ≤ 3 →
  (∀ x : List Bool, x.length = n.choose 2 →
    (C.eval (x ++ x.map (fun b => !b)) = true ↔
      ∃ S : Finset (Fin n), S.card = 3 ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
        x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) →
  c * (n : ℝ) ^ 2 ≤ (C.size : ℝ)) →
∃ c : ℝ, 0 < c ∧ ∀ (n k : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), 3 ≤ k → k ≤ n →
  (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) →
  C.depth (2 * n.choose 2) ≤ 3 →
  (∀ x : List Bool, x.length = n.choose 2 →
    (C.eval (x ++ x.map (fun b => !b)) = true ↔
      ∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
        x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) →
  c * ((n - k + 3 : ℕ) : ℝ) ^ 2 ≤ (C.size : ℝ) := by
  open PEqualNP.Outside.L_clb_877 in
    rintro ⟨c, hpos, lower⟩
    refine ⟨c, hpos, ?_⟩
    intro n k C hk hn hg hd hdec
    let m := n-k+3
    have hm : m ≤ n := by dsimp [m]; omega
    have hthree : 3 ≤ m := by dsimp [m]; omega
    let M := m.choose 2
    let N := n.choose 2
    have hMN : M ≤ N := Nat.choose_le_choose 2 hm
    have specAll (x : List Bool) (hx : x.length = M) :
        readWire id (fun i => ((small C M N 0).wires (dual x)).getD i false)
          (route M N C.output) = true ↔ Clique m 3 x := by
      rw [smallVal hMN C hg hx]
      refine (hdec (pad M N x) (padLen hx hMN)).trans ((clique_iff n k _).symm.trans ?_)
      exact padClique hm (by dsimp [m]; omega) hx
    cases he : route M N C.output with
    | inl b =>
      cases b with
      | false =>
        have h := (specAll (List.replicate M true) (by simp)).2 (full m hthree)
        rw [he] at h
        contradiction
      | true =>
        have h := specAll (List.replicate M false) (by simp)
        rw [he] at h
        exact (noEmpty m (h.mp rfl)).elim
    | inr j =>
      have H := lower m (small C M N j) hthree (by
        intro g h
        obtain ⟨g', _, rfl⟩ := List.mem_map.mp h
        exact allowed _ _) ((smallDepth hMN C hg j he).trans hd) (by
        intro x hx
        have h := specAll x hx
        rw [he] at h
        exact h.trans (clique_iff m 3 x))
      simpa only [small, PEqualNP.CircuitLowerBounds.Circuit.size, List.length_map] using H
