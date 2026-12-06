import Mathlib.Combinatorics.Hall.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_715

variable {m : ℕ}
private abbrev PM (z : Finset (Fin m × Fin m)) :=
  ∃ s : Equiv.Perm (Fin m), ∀ k, (k, s k) ∈ z

private abbrev Arc (s : Equiv.Perm (Fin m)) (z : Finset (Fin m × Fin m)) (u v : Fin m) :=
  (u, s v) ∈ z

private abbrev Path (s : Equiv.Perm (Fin m)) (z : Finset (Fin m × Fin m)) :=
  Relation.ReflTransGen (Arc s z)

private def Cut (s : Equiv.Perm (Fin m)) (z : Finset (Fin m × Fin m)) (t : Fin m)
    (W : Fin m → Prop) := W t ∧ ∀ u v, W u → Arc s z u v → W v ∧ v ≠ t

private theorem cut_iff {s : Equiv.Perm (Fin m)} {z : Finset (Fin m × Fin m)} {t : Fin m}
    (hd : ∀ k, k ≠ t → Arc s z k k) :
    ¬ PM z ↔ ∃ W, Cut s z t W := by
  classical
  let f (k : Fin m) := Finset.univ.filter (fun c => (k,c) ∈ z)
  have hf (u c : Fin m) : c ∈ f u ↔ (u,c) ∈ z := by simp [f]
  have hall : PM z ↔ ∀ S : Finset (Fin m), S.card ≤ (S.biUnion f).card := by
    rw [Finset.all_card_le_biUnion_card_iff_exists_injective]
    constructor
    · rintro ⟨p,hp⟩
      exact ⟨p, p.injective, fun u => (hf _ _).2 (hp u)⟩
    · rintro ⟨p,hp,h⟩
      exact ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp hp),
        fun u => (hf _ _).1 (h u)⟩
  rw [hall]
  constructor
  · intro h
    push Not at h
    obtain ⟨S,hS⟩ := h
    have sub : (S.erase t).image s ⊆ S.biUnion f := by
      intro c hc
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hk
      exact Finset.mem_biUnion.mpr ⟨k,hmem,(hf _ _).2 (hd _ hne)⟩
    have hcard := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ s.injective] at hcard
    have ht : t ∈ S := by
      by_contra hn
      rw [Finset.erase_eq_of_notMem hn] at hcard
      omega
    have he := Finset.card_erase_add_one ht
    have eq := Finset.eq_of_subset_of_card_le sub (by
      rw [Finset.card_image_of_injective _ s.injective]
      omega)
    refine ⟨(· ∈ S),ht,?_⟩
    intro u v hu huv
    have hv : s v ∈ S.biUnion f := Finset.mem_biUnion.mpr ⟨u,hu,(hf _ _).2 huv⟩
    rw [← eq] at hv
    obtain ⟨k,hk,hkv⟩ := Finset.mem_image.mp hv
    have := s.injective hkv
    subst k
    exact ⟨(Finset.mem_erase.mp hk).2,(Finset.mem_erase.mp hk).1⟩
  · rintro ⟨W,ht,hw⟩ h
    let S := Finset.univ.filter W
    have hs (k : Fin m) : k ∈ S ↔ W k := by simp [S]
    have sub : S.biUnion f ⊆ (S.erase t).image s := by
      intro c hc
      obtain ⟨u,hu,huc⟩ := Finset.mem_biUnion.mp hc
      have hv := hw u (s.symm c) ((hs _).1 hu) (by simpa [Arc] using (hf _ _).1 huc)
      exact Finset.mem_image.mpr ⟨_, Finset.mem_erase.mpr ⟨hv.2,(hs _).2 hv.1⟩,
        s.apply_symm_apply c⟩
    have hc := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ s.injective] at hc
    have := Finset.card_erase_add_one ((hs _).2 ht)
    have := h S
    omega

private theorem stays {s : Equiv.Perm (Fin m)} {z : Finset (Fin m × Fin m)} {a b : Fin m}
    {W : Fin m → Prop} (hw : ∀ u v, W u → Arc s z u v → W v)
    (h : Path s z a b) (ha : W a) : W b := by
  induction h with
  | refl => exact ha
  | tail _ e ih => exact hw _ _ ih e

private theorem path_rect {s : Equiv.Perm (Fin m)} {y : Finset (Fin m × Fin m)} {t : Fin m}
    (hd : ∀ k, k ≠ t → Arc s y k k) (hn : ¬ PM y) :
    ∀ u v, PM (insert (u,s v) y) ↔ Path s y t u ∧ Path s y v t := by
  classical
  obtain ⟨W,ht,hw⟩ := (cut_iff hd).mp hn
  have forward {a} (h : Path s y t a) := stays (fun k j hk e => (hw k j hk e).1) h ht
  have escape {a} (h : W a ∧ a ≠ t) (p : Path s y a t) : False :=
    (stays (W := fun k => W k ∧ k ≠ t) (fun k j hk e => hw k j hk.1 e) p h).2 rfl
  have sep {a b} (ha : Path s y t a) (e : Arc s y a b) (hb : Path s y b t) : False :=
    escape (hw a b (forward ha) e) hb
  intro u v
  let z := insert (u,s v) y
  have dz (k) (hk : k ≠ t) : Arc s z k k := Finset.mem_insert_of_mem (hd k hk)
  have splitArc {a b} (h : Arc s z a b) : (a = u ∧ b = v) ∨ Arc s y a b := by
    simpa [Arc,z] using h
  constructor
  · intro pm
    have noc (P : Fin m → Prop) (hc : Cut s z t P) : False :=
      (cut_iff dz).mpr ⟨P,hc⟩ pm
    constructor
    · by_contra hu
      apply noc (Path s y t)
      refine ⟨.refl,?_⟩
      intro a b ha e
      rcases splitArc e with ⟨rfl,rfl⟩ | old
      · exact (hu ha).elim
      · exact ⟨ha.tail old,fun eq => by subst b; exact sep ha old .refl⟩
    · by_contra hv
      apply noc (fun a => a = t ∨ ¬ Path s y a t)
      refine ⟨Or.inl rfl,?_⟩
      intro a b ha e
      have nb : ¬ Path s y b t := by
        intro p
        rcases splitArc e with ⟨rfl,rfl⟩ | old
        · exact hv p
        · rcases ha with rfl | na
          · exact sep .refl old p
          · exact na (p.head old)
      exact ⟨Or.inr nb,fun eq => by subst b; exact nb .refl⟩
  · rintro ⟨hu,hv⟩
    by_contra no
    obtain ⟨P,hP,hcl⟩ := (cut_iff dz).mp no
    have step (a b) (ha : P a) (e : Arc s y a b) : P b ∧ b ≠ t :=
      hcl a b ha (Finset.mem_insert_of_mem e)
    have pu := stays (fun a b ha e => (step a b ha e).1) hu hP
    have pv := hcl u v pu (Finset.mem_insert_self ..)
    exact (stays (W := fun k => P k ∧ k ≠ t) (fun a b ha e => step a b ha.1 e) hv pv).2 rfl

private theorem diagonal {s : Equiv.Perm (Fin m)} {x y : Finset (Fin m × Fin m)}
    {i : Fin m × Fin m} (hx : ∀ k, (k,s k) ∈ x) (hn : ¬ PM y) (hd : x \ y = {i}) :
    s i.1 = i.2 ∧ ∀ k, k ≠ i.1 → Arc s y k k := by
  have only (k) (h : (k,s k) ∉ y) : (k,s k) = i := by
    have hm := Finset.mem_sdiff.mpr ⟨hx k,h⟩
    rw [hd] at hm
    exact Finset.mem_singleton.mp hm
  constructor
  · by_contra ne
    apply hn
    refine ⟨s,fun k => ?_⟩
    by_contra h
    have he := only k h
    exact ne (by rw [← he])
  · intro k hk
    by_contra h
    exact hk (congrArg Prod.fst (only k h))

private theorem cover {s : Equiv.Perm (Fin m)} {x y : Finset (Fin m × Fin m)}
    {t : Fin m} {g : ℕ} (hcount : (y \ x).card = g + 1)
    (sep : ∀ a b, Path s y t a → Arc s y a b → Path s y b t → False) :
    ∃ R Q : Finset (Fin m), (∀ r ∈ R, Path s y t r) ∧ (∀ q ∈ Q, Path s y q t) ∧
      t ∈ R ∧ t ∈ Q ∧ R.card + Q.card ≤ g + 3 ∧
      (∀ a, Path s y t a → ∃ r ∈ R, Path s x r a) ∧
      ∀ w, Path s y w t → ∃ q ∈ Q, Path s x w q := by
  classical
  let D := y \ x
  let E := D.filter (fun e => Path s y t e.1)
  let F := D.filter (fun e => Path s y (s.symm e.2) t)
  let R := insert t (E.image (fun e => s.symm e.2))
  let Q := insert t (F.image Prod.fst)
  have hr : t ∈ R := Finset.mem_insert_self ..
  have hq : t ∈ Q := Finset.mem_insert_self ..
  refine ⟨R,Q,?_,?_,hr,hq,?_,?_,?_⟩
  · intro r h
    rcases Finset.mem_insert.mp h with rfl | hi
    · exact .refl
    · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨hd,hp⟩ := Finset.mem_filter.mp he
      exact hp.tail (by simpa [Arc] using (Finset.mem_sdiff.mp hd).1)
  · intro q h
    rcases Finset.mem_insert.mp h with rfl | hi
    · exact .refl
    · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨hd,hp⟩ := Finset.mem_filter.mp he
      exact hp.head (by simpa [Arc] using (Finset.mem_sdiff.mp hd).1)
  · have dis : Disjoint E F := by
      apply Finset.disjoint_left.mpr
      intro e he hf
      obtain ⟨hd,ha⟩ := Finset.mem_filter.mp he
      apply sep e.1 (s.symm e.2) ha _ (Finset.mem_filter.mp hf).2
      simpa [Arc] using (Finset.mem_sdiff.mp hd).1
    have sub : E ∪ F ⊆ D := Finset.union_subset (Finset.filter_subset ..) (Finset.filter_subset ..)
    have hc := Finset.card_le_card sub
    rw [Finset.card_union_of_disjoint dis] at hc
    have rbound : R.card ≤ E.card + 1 :=
      (Finset.card_insert_le ..).trans (Nat.add_le_add_right Finset.card_image_le 1)
    have qbound : Q.card ≤ F.card + 1 :=
      (Finset.card_insert_le ..).trans (Nat.add_le_add_right Finset.card_image_le 1)
    change D.card = g + 1 at hcount
    omega
  · intro a p
    induction p with
    | refl => exact ⟨t,hr,.refl⟩
    | @tail a b p e ih =>
      by_cases h : Arc s x a b
      · obtain ⟨r,hm,pr⟩ := ih
        exact ⟨r,hm,pr.tail h⟩
      · have he : (a,s b) ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨e,h⟩,p⟩
        exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨(a,s b),he,s.symm_apply_apply b⟩),.refl⟩
  · intro w p
    induction p using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨t,hq,.refl⟩
    | @head a b e p ih =>
      by_cases h : Arc s x a b
      · obtain ⟨q,hm,pq⟩ := ih
        exact ⟨q,hm,pq.head h⟩
      · have he : (a,s b) ∈ F := Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨e,h⟩,by simpa using p⟩
        exact ⟨a,Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(a,s b),he,rfl⟩),.refl⟩

private theorem solveRow (m g : ℕ) (x y : Finset (Fin m × Fin m)) (i : Fin m × Fin m)
    (hx : PM x) (hy : ¬ PM y) (hd : x \ y = {i}) (hg : (y \ x).card = g + 1) :
  ∃ A B : Finset (Fin m),
    (∀ e : Fin m × Fin m, e ∉ y →
      ((∃ σ : Equiv.Perm (Fin m), ∀ k : Fin m, (k, σ k) ∈ insert e y) ↔ (e.1 ∈ A ∧ e.2 ∈ B))) ∧
    (∀ e ∈ y, ¬ (e.1 ∈ A ∧ e.2 ∈ B)) ∧
    (∀ e ∈ x, e.1 ∈ A → e.2 ∈ B → e = i) ∧
    ∀ σ : Equiv.Perm (Fin m), (∀ k : Fin m, (k, σ k) ∈ x) →
      σ i.1 = i.2 ∧
      (∀ a ∈ A, Relation.ReflTransGen (fun u v : Fin m => (u, σ v) ∈ x) a i.1 → a = i.1) ∧
      ∃ R Q : Finset (Fin m), R ⊆ A ∧ (∀ q ∈ Q, σ q ∈ B) ∧ i.1 ∈ R ∧ i.1 ∈ Q ∧
        R.card + Q.card ≤ g + 3 ∧
        (∀ a ∈ A, ∃ r ∈ R, Relation.ReflTransGen (fun u v : Fin m => (u, σ v) ∈ x) r a) ∧
        ∀ w : Fin m, σ w ∈ B → ∃ q ∈ Q, Relation.ReflTransGen (fun u v : Fin m => (u, σ v) ∈ x) w q := by
  classical
  let A := Finset.univ.filter (fun a => PM (insert (a,i.2) y))
  let B := Finset.univ.filter (fun c => PM (insert (i.1,c) y))
  have describe (s : Equiv.Perm (Fin m)) (hs : ∀ k, (k,s k) ∈ x) :
      (∀ a, a ∈ A ↔ Path s y i.1 a) ∧ (∀ w, s w ∈ B ↔ Path s y w i.1) := by
    obtain ⟨hi,hdiag⟩ := diagonal hs hy hd
    have rect := path_rect hdiag hy
    constructor
    · intro a
      simp only [A,Finset.mem_filter,Finset.mem_univ,true_and,← hi,rect]
      exact and_iff_left Relation.ReflTransGen.refl
    · intro w
      simp only [B,Finset.mem_filter,Finset.mem_univ,true_and,rect]
      exact and_iff_right Relation.ReflTransGen.refl
  obtain ⟨s,hs⟩ := hx
  obtain ⟨ha,hb⟩ := describe s hs
  have rect := path_rect (diagonal hs hy hd).2 hy
  have allRect (u c : Fin m) : PM (insert (u,c) y) ↔ u ∈ A ∧ c ∈ B := by
    simpa only [s.apply_symm_apply] using
      (rect u (s.symm c)).trans (and_congr (ha u).symm (hb (s.symm c)).symm)
  have emptyRect (e : Fin m × Fin m) (h : e ∈ y) (p : e.1 ∈ A ∧ e.2 ∈ B) : False := by
    have pm := (allRect e.1 e.2).2 p
    exact hy (by simpa only [Prod.eta,Finset.insert_eq_of_mem h] using pm)
  refine ⟨A,B,fun e _ => allRect e.1 e.2,emptyRect,?_,?_⟩
  · intro e he hA hB
    have hm := Finset.mem_sdiff.mpr ⟨he,fun hy' => emptyRect e hy' ⟨hA,hB⟩⟩
    rw [hd] at hm
    exact Finset.mem_singleton.mp hm
  · intro p hp
    obtain ⟨left,right⟩ := describe p hp
    obtain ⟨hi,hdiag⟩ := diagonal hp hy hd
    have sep (a b) (pa : Path p y i.1 a) (arc : Arc p y a b) (pb : Path p y b i.1) :=
      emptyRect (a,p b) arc ⟨(left a).2 pa,(right b).2 pb⟩
    refine ⟨hi,?_,?_⟩
    · intro a hA hpath
      by_contra hne
      have step (k j) (hk : Path p y i.1 k ∧ k ≠ i.1) (e : Arc p x k j) :
          Path p y i.1 j ∧ j ≠ i.1 := by
        have ey : Arc p y k j := by
          by_contra hn
          have hm := Finset.mem_sdiff.mpr ⟨e,hn⟩
          rw [hd] at hm
          exact hk.2 (congrArg Prod.fst (Finset.mem_singleton.mp hm))
        exact ⟨hk.1.tail ey,fun eq => by subst j; exact sep k _ hk.1 ey .refl⟩
      exact (stays (W := fun k => Path p y i.1 k ∧ k ≠ i.1) step hpath
        ⟨(left _).1 hA,hne⟩).2 rfl
    · obtain ⟨R,Q,hR,hQ,hr,hq,hc,fr,fq⟩ := cover hg sep
      exact ⟨R,Q,fun a h => (left a).2 (hR a h),fun q h => (right q).2 (hQ q h),
        hr,hq,hc,fun a h => fr a ((left a).1 h),fun w h => fq w ((right w).1 h)⟩

end PEqualNP.Outside.L_clb_715

theorem PEqualNP.Outside.L_clb_715 : ∀ (m g : ℕ) (x y : Finset (Fin m × Fin m)) (i : Fin m × Fin m),
  (∃ σ : Equiv.Perm (Fin m), ∀ k : Fin m, (k, σ k) ∈ x) →
  ¬ (∃ σ : Equiv.Perm (Fin m), ∀ k : Fin m, (k, σ k) ∈ y) →
  x \ y = {i} → (y \ x).card = g + 1 →
  ∃ A B : Finset (Fin m),
    (∀ e : Fin m × Fin m, e ∉ y →
      ((∃ σ : Equiv.Perm (Fin m), ∀ k : Fin m, (k, σ k) ∈ insert e y) ↔ (e.1 ∈ A ∧ e.2 ∈ B))) ∧
    (∀ e ∈ y, ¬ (e.1 ∈ A ∧ e.2 ∈ B)) ∧
    (∀ e ∈ x, e.1 ∈ A → e.2 ∈ B → e = i) ∧
    ∀ σ : Equiv.Perm (Fin m), (∀ k : Fin m, (k, σ k) ∈ x) →
      σ i.1 = i.2 ∧
      (∀ a ∈ A, Relation.ReflTransGen (fun u v : Fin m => (u, σ v) ∈ x) a i.1 → a = i.1) ∧
      ∃ R Q : Finset (Fin m), R ⊆ A ∧ (∀ q ∈ Q, σ q ∈ B) ∧ i.1 ∈ R ∧ i.1 ∈ Q ∧
        R.card + Q.card ≤ g + 3 ∧
        (∀ a ∈ A, ∃ r ∈ R, Relation.ReflTransGen (fun u v : Fin m => (u, σ v) ∈ x) r a) ∧
        ∀ w : Fin m, σ w ∈ B → ∃ q ∈ Q, Relation.ReflTransGen (fun u v : Fin m => (u, σ v) ∈ x) w q := by
  exact PEqualNP.Outside.L_clb_715.solveRow
