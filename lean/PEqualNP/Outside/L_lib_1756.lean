import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1756_aux

def Mat {V : Type} (E : V → V → Prop) (S : Finset V) :=
  ∃ f : V → V, ∀ x ∈ S, f x ∈ S ∧ f (f x) = x ∧ E x (f x)

theorem remove {V : Type} [DecidableEq V] {E : V → V → Prop} {S : Finset V}
    {f : V → V} (hf : ∀ x ∈ S, f x ∈ S ∧ f (f x) = x ∧ E x (f x)) (x) (hx : x ∈ S) :
    Mat E ((S.erase x).erase (f x)) := by
  refine ⟨f, fun i hi => ?_⟩
  simp only [Finset.mem_erase] at hi ⊢
  obtain ⟨h1,h2,h3⟩ := hf i hi.2.2
  have h := hf x hx
  grind

theorem extend {V : Type} [DecidableEq V] {E : V → V → Prop} {S : Finset V}
    {i j : V} (hij : i ≠ j) (hi : i ∉ S) (hj : j ∉ S) (e1 : E i j) (e2 : E j i)
    (h : Mat E S) : Mat E (insert i (insert j S)) := by
  obtain ⟨f,hf⟩ := h
  let g := fun x => if x=i then j else if x=j then i else f x
  refine ⟨g,?_⟩
  intro x hx
  simp only [Finset.mem_insert] at hx
  rcases hx with rfl|rfl|hx
  · simp [g,Ne.symm hij,e1]
  · simp [g,hij,Ne.symm hij,e2]
  · obtain ⟨h1,h2,h3⟩ := hf _ hx
    have hxi : x ≠ i := fun he => hi (he ▸ hx)
    have hxj : x ≠ j := fun he => hj (he ▸ hx)
    have hfi : f x ≠ i := fun he => hi (he ▸ h1)
    have hfj : f x ≠ j := fun he => hj (he ▸ h1)
    simp [g,hxi,hxj,hfi,hfj,h1,h2,h3]

theorem augment {V : Type} [DecidableEq V] (E : V → V → Prop) (irr : ∀ x, ¬E x x)
    (A B : Finset V) (hAB : A ⊆ B) (hA : Mat E A) (hB : Mat E B) (x : V)
    (hx : x ∈ B) (hxA : x ∉ A) :
    ∃ y ∈ B, y ∉ A ∧ y ≠ x ∧ Mat E (insert x (insert y A)) := by
  classical
  induction A using Finset.strongInductionOn generalizing B x with
  | _ A ih =>
    obtain ⟨f,hf⟩ := hA
    obtain ⟨g,hg⟩ := hB
    obtain ⟨hyB,hyx,hex⟩ := hg x hx
    have hxy : x ≠ g x := by intro he; exact irr x (by simpa only [← he] using hex)
    have hey : E (g x) x := by simpa [hyx] using (hg (g x) hyB).2.2
    by_cases hy : g x ∈ A
    · obtain ⟨hzA,hzy,heyz⟩ := hf (g x) hy
      have hyz : g x ≠ f (g x) := by intro he; exact irr (g x) (by simpa only [← he] using heyz)
      have hzx : f (g x) ≠ x := fun he => hxA (he ▸ hzA)
      let A' := (A.erase (g x)).erase (f (g x))
      let B' := (B.erase x).erase (g x)
      have hass : A' ⊂ A := (Finset.erase_subset _ _).trans_ssubset (Finset.erase_ssubset hy)
      have hs : A' ⊆ B' := by
        intro i hi
        simp [A',B'] at hi ⊢
        grind
      have hz : f (g x) ∈ B' := by simp [B',Ne.symm hyz,hzx,hAB hzA]
      obtain ⟨t,ht,htA,htz,hm⟩ := ih A' hass B' hs (remove hf _ hy) (remove hg _ hx)
        _ hz (by simp [A'])
      simp [B'] at ht
      have hta : t ∉ A := by simp [A',htz,ht.1] at htA; exact htA
      refine ⟨t,ht.2.2,hta,ht.2.1,?_⟩
      have hh := extend hxy (S := insert (f (g x)) (insert t A'))
        (by simp [A',Ne.symm hzx,Ne.symm ht.2.1,hxA])
        (by simp [A',hyz,Ne.symm ht.1]) hex hey hm
      convert hh using 1
      ext i
      simp only [Finset.mem_insert,A',Finset.mem_erase]
      grind
    · exact ⟨g x,hyB,hy,hxy.symm,extend hxy hxA hy hex hey ⟨f,hf⟩⟩

def col (d t : ℕ) := Fin.ofNat 3 (2*t) - Fin.ofNat 3 d

def active {d h : ℕ} (S : Finset (Fin d)) (x : Fin d ⊕ Fin h) :=
  Sum.elim (fun i => i ∈ S) (fun _ => True) x

def bit (L : Fin 3 → Bool) (k : Fin 5) := (List.ofFn L ++ [true,false]).getD k.val false

def Matches {d h : ℕ} (lab : (Fin d ⊕ Fin h) → (Fin d ⊕ Fin h) → Fin 5)
    (L : Fin 3 → Bool) (S : Finset (Fin d))
    (f : {x // active S x} → {x // active S x}) :=
  ∀ x, f (f x) = x ∧ bit L (lab x.val (f x).val) = true

def Works (d : ℕ) (p : Fin 2) (h : ℕ) :=
  ∃ lab : (Fin d ⊕ Fin h) → (Fin d ⊕ Fin h) → Fin 5,
    (∀ u v, lab u v = lab v u) ∧ (∀ u, lab u u = 4) ∧
    (∀ i j : Fin d, lab (Sum.inl i) (Sum.inl j) = 4) ∧
    ∀ (L : Fin 3 → Bool) (S : Finset (Fin d)),
      Nat.card {f // Matches lab L S f} =
        if S.card % 2 = p.val ∧ L (col d S.card) = true then 1 else 0

noncomputable def verts {d h : ℕ} (S : Finset (Fin d)) : Finset (Fin d ⊕ Fin h) := by
  classical exact Finset.univ.filter (active S)

theorem mv {d h : ℕ} (S : Finset (Fin d)) (x : Fin d ⊕ Fin h) :
    x ∈ verts S ↔ active S x := by classical simp [verts]

theorem match_iff {d h : ℕ} (lab : (Fin d ⊕ Fin h) → (Fin d ⊕ Fin h) → Fin 5)
    (L : Fin 3 → Bool) (S : Finset (Fin d)) :
    Nonempty {f // Matches lab L S f} ↔ Mat (fun i j => bit L (lab i j) = true) (verts S) := by
  classical
  constructor
  · rintro ⟨⟨f,hf⟩⟩
    let g (x : Fin d ⊕ Fin h) := if hx : active S x then (f ⟨x,hx⟩).val else x
    refine ⟨g, fun x hx => ?_⟩
    obtain hx := (mv S x).mp hx
    have hh := hf ⟨x,hx⟩
    simp only [g,dite_eq_left hx,dite_eq_left (f _).property]
    exact ⟨(mv _ _).mpr (f _).property, congrArg Subtype.val hh.1,hh.2⟩
  · rintro ⟨f,hf⟩
    let g (x : {x // active S x}) : {x // active S x} :=
      ⟨f x.val,(mv S _).mp (hf x.val ((mv S _).mpr x.property)).1⟩
    exact ⟨⟨g, fun x => ⟨Subtype.ext (hf x.val ((mv S _).mpr x.property)).2.1,
      (hf x.val ((mv S _).mpr x.property)).2.2⟩⟩⟩

theorem bit_four (L : Fin 3 → Bool) : bit L 4 = false := by
  simp [bit,List.ofFn_succ,List.getD]

theorem necessity {d h : ℕ} (p : Fin 2) (hw : Works d p h) : d ≤ p.val+3 := by
  classical
  by_contra! hd
  obtain ⟨lab,_,hloop,_,hh⟩ := hw
  obtain ⟨B,_,hB⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin d)))
    (n := p.val+4) (by simp; omega)
  obtain ⟨A,hAB,hA⟩ := Finset.exists_subset_card_eq (s := B) (n := p.val) (by omega)
  let L := fun z : Fin 3 => decide (z ≠ col d (p.val+2))
  have hf (x y : ℕ) (hh : 2*x%3 ≠ 2*y%3) : col d x ≠ col d y := by
    simp only [col,ne_eq,sub_left_inj]
    intro he
    exact hh (congrArg Fin.val he)
  have hLo : L (col d p.val) = true := by
    apply decide_eq_true
    apply hf; omega
  have hHi : L (col d (p.val+4)) = true := by
    apply decide_eq_true
    apply hf; omega
  let E := fun (i j : Fin d ⊕ Fin h) => bit L (lab i j) = true
  have hm (S : Finset (Fin d)) (hs : S.card % 2 = p.val) (hl : L (col d S.card) = true) :
      Mat E (verts S) := by
    apply (match_iff _ _ _).mp
    have he := hh L S
    rw [ite_eq_left ⟨hs,hl⟩] at he
    exact Nat.card_pos_iff.mp (by omega : 0 < Nat.card {f // Matches lab L S f}) |>.1
  have hab : (verts A : Finset (Fin d ⊕ Fin h)) ⊆ verts B := by
    intro x hx
    rw [mv] at hx ⊢
    rcases x with i|i
    · exact hAB hx
    · trivial
  obtain ⟨i,hi,hia⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := A) (t := B) (by omega)
  have hma := hm A (by rw [hA]; omega) (hA ▸ hLo)
  have hmb := hm B (by rw [hB]; omega) (hB ▸ hHi)
  obtain ⟨y,hy,hyA,hyi,hmat⟩ := augment E (fun x => by simp [E,hloop,bit_four]) (verts A) (verts B) hab hma hmb (Sum.inl i)
    ((mv B _).mpr hi) (fun hh => hia ((mv A _).mp hh))
  rcases y with j|j
  · have hja : j ∉ A := fun h => hyA ((mv A _).mpr h)
    have hij : i ≠ j := fun he => hyi (by rw [he])
    let S := insert i (insert j A)
    have hcard : S.card = p.val+2 := by simp [S,Finset.card_insert_of_notMem,hij,hia,hja,hA]
    have hverts : verts S = insert (Sum.inl i) (insert (Sum.inl j) (verts A : Finset (Fin d ⊕ Fin h))) := by
      ext x
      rcases x with u|u <;> simp [S, mv, active]
    have hne := (match_iff lab L S).mpr (hverts ▸ hmat)
    have hpos := Nat.card_pos_iff.mpr ⟨hne,inferInstance⟩
    have hc := hh L S
    rw [hcard] at hc
    simp [L] at hc
  · exact hyA ((mv A _).mpr trivial)

abbrev N (d h : ℕ) := Fin d ⊕ Fin h

def ports {d h : ℕ} (g : Fin h → N d h) := Finset.univ.filter (fun i => ∃ j, g j = Sum.inl i)

def pool {d h : ℕ} (lab : N d h → N d h → Fin 5) : Finset (Fin h → N d h) :=
  Finset.univ.filter (fun g => (∀ j k, g j = g k → j=k) ∧
    (∀ j k, g j = Sum.inr k → g k = Sum.inr j) ∧ ∀ j, lab (Sum.inr j) (g j) ≠ 4)

def usable {d h : ℕ} (lab : N d h → N d h → Fin 5) (L : Fin 3 → Bool) (S : Finset (Fin d)) :=
  (pool lab).filter (fun g => ports g = S ∧ ∀ j, bit L (lab (Sum.inr j) (g j)) = true)

theorem enumerate {d h : ℕ} (lab : N d h → N d h → Fin 5)
    (sym : ∀ u v, lab u v = lab v u) (hport : ∀ i j, lab (Sum.inl i) (Sum.inl j) = 4)
    (L : Fin 3 → Bool) (S : Finset (Fin d)) :
    Nat.card {f // Matches lab L S f} = (usable lab L S).card := by
  classical
  let T := {x : N d h // active S x}
  let u (j : Fin h) : T := ⟨Sum.inr j,trivial⟩
  let enc (f : {f // Matches lab L S f}) (j : Fin h) : N d h := (f.val (u j)).val
  have finj (f : {f // Matches lab L S f}) : Function.Injective f.val :=
    (show Function.Involutive f.val from fun x => (f.property x).1).injective
  have partner (f : {f // Matches lab L S f}) (i : Fin d) (hi : i ∈ S) :
      ∃ j : Fin h, f.val ⟨Sum.inl i,hi⟩ = u j := by
    generalize hv : f.val ⟨Sum.inl i,hi⟩ = v
    obtain ⟨x,hx⟩ := v
    cases x with
    | inr j => exact ⟨j,rfl⟩
    | inl k =>
      have hh := (f.property ⟨Sum.inl i,hi⟩).2
      rw [hv] at hh
      simp [hport,bit_four] at hh
  have hok (f : {f // Matches lab L S f}) : enc f ∈ usable lab L S := by
    simp only [usable,pool,Finset.mem_filter,Finset.mem_univ,true_and]
    refine ⟨⟨?_,?_,?_⟩,?_,fun j => (f.property (u j)).2⟩
    · intro i j he
      have hx : f.val (u i) = f.val (u j) := Subtype.ext he
      have hv := congrArg Subtype.val (finj f hx)
      exact Sum.inr.inj hv
    · intro i j he
      have hx : f.val (u i) = u j := Subtype.ext he
      have hh := (f.property (u i)).1
      rw [hx] at hh
      exact congrArg Subtype.val hh
    · intro j he
      have hh := (f.property (u j)).2
      change bit L (lab (Sum.inr j) (enc f j)) = true at hh
      simp [he,bit_four] at hh
    · ext i
      simp only [ports,Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨j,hj⟩
        have hh := (f.val (u j)).property
        change active S (enc f j) at hh
        rwa [hj] at hh
      · intro hi
        obtain ⟨j,hj⟩ := partner f i hi
        have hh := (f.property ⟨Sum.inl i,hi⟩).1
        rw [hj] at hh
        exact ⟨j,congrArg Subtype.val hh⟩
  let F (f : {f // Matches lab L S f}) : ↥(usable lab L S) := ⟨enc f,hok f⟩
  suffices Function.Bijective F by
    simpa using Nat.card_congr (Equiv.ofBijective F this)
  constructor
  · intro f f' he
    have heq (j) : f.val (u j) = f'.val (u j) :=
      Subtype.ext (congrFun (congrArg Subtype.val he) j)
    apply Subtype.ext
    funext x
    obtain ⟨i,hi⟩ := x
    cases i with
    | inr j => exact heq j
    | inl i =>
      obtain ⟨j,hj⟩ := partner f i hi
      rw [hj]
      apply finj f'
      rw [← heq, ← hj, (f.property _).1, (f'.property _).1]
  · rintro ⟨g,hg⟩
    simp only [usable,pool,Finset.mem_filter,Finset.mem_univ,true_and] at hg
    obtain ⟨⟨hinj,hrec,_⟩,hS,hbit⟩ := hg
    have hm (i) : i ∈ S ↔ ∃ j, g j = Sum.inl i := by rw [← hS]; simp [ports]
    let mate (i : Fin d) (hi : i ∈ S) := Classical.choose ((hm i).mp hi)
    have hmate (i) (hi) : g (mate i hi) = Sum.inl i := Classical.choose_spec ((hm i).mp hi)
    have hgact (j) : active S (g j) := by
      cases hj : g j with
      | inl i => exact (hm i).mpr ⟨j,hj⟩
      | inr k => trivial
    let f : T → T
      | ⟨Sum.inr j,_⟩ => ⟨g j,hgact j⟩
      | ⟨Sum.inl i,hi⟩ => u (mate i hi)
    have hf : Matches lab L S f := by
      rintro ⟨i,hi⟩
      cases i with
      | inl i =>
        constructor
        · exact Subtype.ext (hmate i hi)
        · change bit L (lab (Sum.inl i) (Sum.inr (mate i hi))) = true
          rw [sym, ← hmate i hi]
          exact hbit _
      | inr j =>
        refine ⟨?_,hbit j⟩
        change f ⟨g j,hgact j⟩ = _
        generalize he : (⟨g j,hgact j⟩ : T) = x
        obtain ⟨k,hk⟩ := x
        have hv := congrArg Subtype.val he
        cases k with
        | inr k => exact Subtype.ext (hrec j k hv)
        | inl i =>
          have hj := hinj (mate i hk) j ((hmate i hk).trans hv.symm)
          apply Subtype.ext
          exact congrArg Sum.inr hj
    exact ⟨⟨f,hf⟩,rfl⟩

def colorIdx (d s : ℕ) : Fin 5 := ⟨(col d s).val,by omega⟩

def label (d h : ℕ) (p : Fin 2) : N d h → N d h → Fin 5
  | Sum.inl _, Sum.inl _ => 4
  | Sum.inr j, Sum.inr k =>
    if j=k then 4 else if p=0 then colorIdx d 0 else
      if j.val=2 ∨ k.val=2 then colorIdx d 1 else 4
  | Sum.inl i, Sum.inr j | Sum.inr j, Sum.inl i =>
    if p=0 then
      if i.val=j.val ∨ i.val=2 then (if j.val=0 then colorIdx d 2 else 3) else 4
    else if j.val=2 then (if 2 ≤ i.val then colorIdx d 3 else 4)
    else if i.val % 2 = j.val then 3 else 4

theorem label_sym {d h : ℕ} (p : Fin 2) (u v : N d h) :
    label d h p u v = label d h p v u := by
  cases u <;> cases v <;> simp [label,eq_comm,or_comm]

def Test (d h : ℕ) (p : Fin 2) :=
  ∀ (L : Fin 3 → Bool) (S : Finset (Fin d)),
    (usable (label d h p) L S).card =
      if S.card % 2 = p.val ∧ L (col d S.card) = true then 1 else 0

theorem make (d h : ℕ) (p : Fin 2) (ht : Test d h p) : Works d p h := by
  refine ⟨label d h p,label_sym p,?_,fun _ _ => rfl,?_⟩
  · intro u
    cases u <;> simp [label]
  · intro L S
    rw [enumerate _ (label_sym p) (fun _ _ => rfl)]
    exact ht L S

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
theorem test4 : Test 4 3 1 := by
  unfold Test
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
theorem small {d : ℕ} (p : Fin 2) (hd : d ≤ p.val+3) : ∃ h ≤ 5, Works d p h := by
  fin_cases p
  · change d ≤ 3 at hd
    refine ⟨2, by decide, make d 2 0 ?_⟩
    interval_cases d <;> unfold Test <;> decide
  · change d ≤ 4 at hd
    refine ⟨3, by decide, make d 3 1 ?_⟩
    interval_cases d <;> first | exact test4 | unfold Test; decide

end PEqualNP.Outside.L_lib_1756_aux

theorem PEqualNP.Outside.L_lib_1756 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (d : Nat) (p : Fin 2),
  let col := fun t : Nat => Fin.ofNat 3 (2*t) - Fin.ofNat 3 d
  let works := fun (h : Nat) =>
    let N := Fin d ⊕ Fin h
    ∃ lab : N → N → Fin 5,
      (∀ u v, lab u v = lab v u) ∧ (∀ u, lab u u = 4) ∧
      (∀ i j : Fin d, lab (Sum.inl i) (Sum.inl j) = 4) ∧
      ∀ (L : Fin 3 → Bool) (S : Finset (Fin d)),
        let active := fun x : N => Sum.elim (fun i => i ∈ S) (fun _ => True) x
        let T := {x : N // active x}
        let bits := List.ofFn L ++ [true, false]
        let pm := fun (f : T → T) => ∀ x, f (f x) = x ∧
          bits.getD (lab x.val (f x).val).val false = true
        Nat.card {f // pm f} =
          if S.card % 2 = p.val ∧ L (col S.card) = true then 1 else 0
  (d ≤ p.val+3 → ∃ h ≤ 5, works h) ∧ ((∃ h, works h) → d ≤ p.val+3) := by
  intro d p col works
  have hh : works = L_lib_1756_aux.Works d p := by
    funext h
    dsimp only [works, col, L_lib_1756_aux.Works, L_lib_1756_aux.Matches,
      L_lib_1756_aux.active, L_lib_1756_aux.bit,L_lib_1756_aux.col]
    congr!
    funext x y
    split
    · exact (ite_eq_left (by assumption)).symm
    · exact (ite_eq_right (by assumption)).symm
  rw [hh]
  exact ⟨L_lib_1756_aux.small p,fun ⟨_,hw⟩ => L_lib_1756_aux.necessity p hw⟩
