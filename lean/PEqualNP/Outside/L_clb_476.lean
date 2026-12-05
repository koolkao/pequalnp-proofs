import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_476

open PEqualNP.CircuitLowerBounds
open Finset
open scoped BigOperators

abbrev Term (q : ℕ) := Finset (Fin q)
abbrev Family (q : ℕ) := Finset (Term q)
abbrev Colour (q c : ℕ) := Fin q → Fin c

def Narrow {q : ℕ} (F : Family q) (l : ℕ) : Prop :=
  ∀ X ∈ F, X.card ≤ l

def Clean {q c : ℕ} (χ : Colour q c) (X : Term q) : Prop :=
  ∀ i ∈ X, ∀ j ∈ X, χ i = χ j → i = j

def Plus {q : ℕ} (F : Family q) (K : Term q) : Prop :=
  ∃ X ∈ F, X ⊆ K

def Minus {q c : ℕ} (F : Family q) (χ : Colour q c) : Prop :=
  ∃ X ∈ F, Clean χ X

def extensions {q : ℕ} (F : Family q) (A : Term q) : Family q :=
  F.filter fun X => A ⊆ X

theorem mem_exts {q : ℕ} {F : Family q} {A X : Term q} :
    X ∈ extensions F A ↔ X ∈ F ∧ A ⊆ X := by
  simp only [extensions, Finset.mem_filter]

def pool (q k : ℕ) : Family q :=
  (Finset.univ : Term q).powersetCard k

theorem mem_pool {q k : ℕ} {K : Term q} :
    K ∈ pool q k ↔ K.card = k := by
  simp [pool, Finset.mem_powersetCard]

theorem clean_sub {q c : ℕ} {χ : Colour q c} {A B : Term q}
    (hAB : A ⊆ B) (hB : Clean χ B) : Clean χ A := by
  intro i hi j hj he
  exact hB i (hAB hi) j (hAB hj) he

theorem clean_pair {q c : ℕ} (χ : Colour q c) {a b : Fin q}
    (hab : a ≠ b) : Clean χ {a,b} ↔ χ a ≠ χ b := by
  classical
  simp only [Clean, Finset.mem_insert, Finset.mem_singleton]
  grind

private theorem pair_subset {q : ℕ} {i j : Fin q} {X : Term q}
    (hi : i ∈ X) (hj : j ∈ X) : ({i,j} : Term q) ⊆ X := by
  intro z hz
  rcases Finset.mem_insert.mp hz with he | hs
  · exact he ▸ hi
  · exact (Finset.mem_singleton.mp hs) ▸ hj

private theorem countCover {α β : Type*} [DecidableEq α]
    (A : Finset α) (I : Finset β) (f : β → Finset α) (w u : ℕ)
    (hc : ∀ x ∈ A, ∃ i ∈ I, x ∈ f i)
    (hb : ∀ i ∈ I, w * (f i).card ≤ u) :
    w * A.card ≤ I.card * u := by
  classical
  have hs : A ⊆ I.biUnion f := by
    intro x hx
    exact Finset.mem_biUnion.mpr (hc x hx)
  have hu : (I.biUnion f).card ≤ ∑ i ∈ I, (f i).card := by
    first | exact Finset.card_biUnion_le | exact?
  calc
    w * A.card ≤ w * (I.biUnion f).card :=
      Nat.mul_le_mul_left w (Finset.card_le_card hs)
    _ ≤ w * ∑ i ∈ I, (f i).card := Nat.mul_le_mul_left w hu
    _ = ∑ i ∈ I, w * (f i).card := by rw [Finset.mul_sum]
    _ ≤ ∑ _i ∈ I, u := Finset.sum_le_sum hb
    _ = _ := by simp

private theorem unionBound {α : Type*} [DecidableEq α]
    (a : ℕ) (X Y : Finset α) :
    a * (X ∪ Y).card ≤ a * X.card + a * Y.card := by
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left a (Finset.card_union_le X Y)

private theorem injCount {α β : Type*}
    (A : Finset α) (B : Finset β) (f : α → β)
    (hm : ∀ x ∈ A, f x ∈ B)
    (hi : ∀ x ∈ A, ∀ y ∈ A, f x = f y → x = y) :
    A.card ≤ B.card := by
  classical
  let g : ↥A → ↥B := fun x => ⟨f x.val, hm x.val x.property⟩
  have hg : Function.Injective g := by
    intro x y hxy
    apply Subtype.ext
    exact hi x.val x.property y.val y.property (congrArg Subtype.val hxy)
  simpa using Fintype.card_le_of_injective g hg

private theorem freshSwapCount {q k : ℕ} (A : Term q) (u : Fin q)
    (huA : u ∉ A) :
    q * (extensions (pool q k) (insert u A)).card ≤
      k * (extensions (pool q k) A).card := by
  classical
  let E := extensions (pool q k) (insert u A)
  let H := extensions (pool q k) A
  let sw (v : Fin q) (K : Term q) := K.map (Equiv.swap u v).toEmbedding
  have smem (v z : Fin q) (K : Term q) :
      z ∈ sw v K ↔ Equiv.swap u v z ∈ K := by
    constructor
    · intro hz
      obtain ⟨y, hy, he⟩ := Finset.mem_map.mp hz
      change Equiv.swap u v y = z at he
      subst z
      simpa using hy
    · intro hz
      exact Finset.mem_map.mpr ⟨Equiv.swap u v z, hz, by simp⟩
  let f : Term q × Fin q → Sigma (fun _ : Term q => Fin q) :=
    fun x => ⟨sw x.2 x.1, x.2⟩
  have h := injCount (E ×ˢ (Finset.univ : Term q))
      (H.sigma fun K => K) f (by
        rintro ⟨K,v⟩ hx
        have hK := mem_exts.mp (Finset.mem_product.mp hx).1
        have hu : u ∈ K := hK.2 (Finset.mem_insert_self u A)
        have hs : A ⊆ sw v K := by
          intro z hz
          apply (smem v z K).mpr
          have hzu : z ≠ u := by
            intro he
            exact huA (he ▸ hz)
          by_cases hzv : z = v
          · subst z
            simpa using hu
          · simpa [Equiv.swap_apply_def, hzu, hzv] using
              hK.2 (Finset.mem_insert_of_mem hz)
        apply Finset.mem_sigma.mpr
        refine ⟨mem_exts.mpr ⟨mem_pool.mpr ?_, hs⟩, (smem v v K).mpr ?_⟩
        · change (sw v K).card = k
          simpa [sw] using mem_pool.mp hK.1
        · simpa using hu) (by
        rintro ⟨K,v⟩ hx ⟨J,w⟩ hy he
        have hv : v = w := congrArg
          (fun s : Sigma (fun _ : Term q => Fin q) => s.2) he
        subst w
        have hK : sw v K = sw v J := congrArg Sigma.fst he
        have hKJ : K = J := by
          ext z
          have hh := Iff.of_eq (congrArg (fun T => Equiv.swap u v z ∈ T) hK)
          simpa [smem] using hh
        subst J
        rfl)
  have hSigma : (H.sigma fun K => K).card = H.card * k := by
    rw [Finset.card_sigma]
    calc
      ∑ K ∈ H, K.card = ∑ _K ∈ H, k := by
        apply Finset.sum_congr rfl
        intro K hK
        exact mem_pool.mp (mem_exts.mp hK).1
      _ = _ := by simp
  rw [hSigma] at h
  simpa [E, H, Nat.mul_comm] using h

private theorem plusCount {q k : ℕ} (hk : 0 < k) (U : Term q) :
    (q / k) ^ U.card * (extensions (pool q k) U).card ≤ (pool q k).card := by
  classical
  induction U using Finset.induction_on with
  | empty => simp [extensions]
  | @insert u U hu ih =>
    let z := (extensions (pool q k) (insert u U)).card
    let y := (extensions (pool q k) U).card
    have hs : q * z ≤ k * y := freshSwapCount U u hu
    have hd : (q / k) * k ≤ q := Nat.div_mul_le_self q k
    have hmul : k * ((q / k) * z) ≤ k * y := by
      calc
        k * ((q / k) * z) = ((q / k) * k) * z := by ring
        _ ≤ q * z := Nat.mul_le_mul_right z hd
        _ ≤ k * y := hs
    have hone : (q / k) * z ≤ y := by
      by_contra! hgt
      exact (not_lt_of_ge hmul) (Nat.mul_lt_mul_of_pos_left hgt hk)
    rw [Finset.card_insert_of_notMem hu, pow_succ, Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ hone).trans ih

private def put {q c : ℕ} (χ : Colour q c) (i : Fin q) (v : Fin c) :
    Colour q c := fun j => if j = i then v else χ j

private theorem collisionCount {q c : ℕ} (B : Finset (Colour q c))
    (i j : Fin q) (hij : i ≠ j)
    (hs : ∀ χ ∈ B, ∀ v, put χ i v ∈ B) :
    c * (B.filter fun χ => χ i = χ j).card ≤ B.card := by
  classical
  let A := B.filter fun χ => χ i = χ j
  have hh := injCount (A ×ˢ (Finset.univ : Finset (Fin c))) B
    (fun x => put x.1 i x.2) (by
      rintro ⟨χ,v⟩ hx
      exact hs χ (Finset.mem_filter.mp (Finset.mem_product.mp hx).1).1 v) (by
      rintro ⟨χ,v⟩ hx ⟨ψ,w⟩ hy he
      have hx' := (Finset.mem_filter.mp (Finset.mem_product.mp hx).1).2
      have hy' := (Finset.mem_filter.mp (Finset.mem_product.mp hy).1).2
      have hoff (z : Fin q) (hz : z ≠ i) : χ z = ψ z := by
        simpa [put, hz] using congrFun he z
      have hχ : χ = ψ := by
        funext z
        by_cases hz : z = i
        · subst z
          exact hx'.trans ((hoff j hij.symm).trans hy'.symm)
        · exact hoff z hz
      have hv : v = w := by simpa [put] using congrFun he i
      exact Prod.ext hχ hv)
  simpa [A, Nat.mul_comm] using hh

section

open scoped Classical

private theorem halve {q c l : ℕ} (hc : 0 < c) (hcl : l * (l-1) ≤ c)
    (B : Finset (Colour q c)) (A X : Term q) (hx : X.card ≤ l)
    (ha : ∀ χ ∈ B, Clean χ A)
    (hs : ∀ χ ∈ B, ∀ i ∈ X, i ∉ A → ∀ v, put χ i v ∈ B) :
    2 * (B.filter fun χ => ¬ Clean χ X).card ≤ B.card := by
  classical
  let I := X.powersetCard 2
  let bad (R : Term q) := B.filter fun χ => ¬ Clean χ R
  have hcover : ∀ χ ∈ bad X, ∃ R ∈ I, χ ∈ bad R := by
    intro χ hχ
    obtain ⟨hb, hn⟩ := Finset.mem_filter.mp hχ
    by_contra hnone
    apply hn
    intro i hi j hj he
    by_contra hne
    apply hnone
    refine ⟨{i,j}, Finset.mem_powersetCard.mpr ⟨pair_subset hi hj, by simp [hne]⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨hb, fun hh => (clean_pair χ hne).mp hh he⟩
  have hpair : ∀ R ∈ I, c * (bad R).card ≤ B.card := by
    intro R hR
    obtain ⟨hr, hn⟩ := Finset.mem_powersetCard.mp hR
    obtain ⟨i,j,hij,he⟩ := Finset.card_eq_two.mp hn
    subst R
    have hi : i ∈ X := hr (by simp)
    have hj : j ∈ X := hr (by simp)
    by_cases hia : i ∈ A
    · by_cases hja : j ∈ A
      · have hempty : bad {i,j} = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro χ hχ
          obtain ⟨hb,hh⟩ := Finset.mem_filter.mp hχ
          apply hh
          exact clean_sub (pair_subset hia hja) (ha χ hb)
        simp [hempty]
      · have hh := collisionCount B j i hij.symm
            (fun χ hχ v => hs χ hχ j hj hja v)
        simpa [bad, clean_pair _ hij, eq_comm] using hh
    · have hh := collisionCount B i j hij
          (fun χ hχ v => hs χ hχ i hi hia v)
      simpa [bad, clean_pair _ hij] using hh
  have hcount := countCover (bad X) I bad c B.card hcover hpair
  have hI : 2 * I.card ≤ c := by
    have h1 := Nat.mul_le_mul hx (Nat.sub_le_sub_right hx 1)
    have h2 : I.card = X.card * (X.card - 1) / 2 := by
      simp [I, Nat.choose_two_right]
    omega
  have hmul : c * (2 * (bad X).card) ≤ c * B.card := by
    calc
      c * (2 * (bad X).card) = 2 * (c * (bad X).card) := by ring
      _ ≤ 2 * (I.card * B.card) := Nat.mul_le_mul_left 2 hcount
      _ = (2 * I.card) * B.card := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hI
  by_contra! hgt
  exact (not_lt_of_ge hmul) (Nat.mul_lt_mul_of_pos_left hgt hc)

end

def Separated {q : ℕ} (A : Term q) (B : Family q) : Prop :=
  ∀ X ∈ B, ∀ Y ∈ B, X ≠ Y → ∀ i ∈ X, i ∈ Y → i ∈ A

private noncomputable def stain {q : ℕ} (c : ℕ) (A : Term q) (B : Family q) :
    Finset (Colour q c) := by
  classical
  exact Finset.univ.filter fun χ => Clean χ A ∧ ∀ X ∈ B, ¬ Clean χ X

private theorem mem_stain {q c : ℕ} {A : Term q} {B : Family q}
    {χ : Colour q c} :
    χ ∈ stain c A B ↔ Clean χ A ∧ ∀ X ∈ B, ¬ Clean χ X := by
  classical
  simp [stain]

private theorem stainCount {q c l : ℕ} (hc : 0 < c) (hcl : l * (l-1) ≤ c)
    (A : Term q) (B : Family q) (hw : Narrow B l) (hs : Separated A B) :
    2 ^ B.card * (stain c A B).card ≤ c ^ q := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    have hh := Finset.card_le_univ (stain c A (∅ : Family q))
    simpa using hh
  | @insert X B hx ih =>
    have hsub : B ⊆ insert X B := Finset.subset_insert X B
    have hb := ih (fun Y hy => hw Y (hsub hy))
        (fun Y hy Z hz => hs Y (hsub hy) Z (hsub hz))
    let E := stain c A B
    have he : 2 * (E.filter fun χ => ¬ Clean χ X).card ≤ E.card := by
      apply halve hc hcl E A X (hw X (by simp))
      · intro χ hχ
        exact (mem_stain.mp hχ).1
      · intro χ hχ i hi hia v
        obtain ⟨ha,hf⟩ := mem_stain.mp hχ
        have same (Y : Term q) (hiy : i ∉ Y) (Z : Clean (put χ i v) Y) :
            Clean χ Y := by
          intro a hya b hyb hab
          have hai : a ≠ i := fun h => hiy (h ▸ hya)
          have hbi : b ≠ i := fun h => hiy (h ▸ hyb)
          exact Z a hya b hyb (by simpa [put, hai, hbi] using hab)
        apply mem_stain.mpr
        constructor
        · intro a hya b hyb hab
          have hai : a ≠ i := fun h => hia (h ▸ hya)
          have hbi : b ≠ i := fun h => hia (h ▸ hyb)
          exact ha a hya b hyb (by simpa [put, hai, hbi] using hab)
        · intro Y hY hclean
          have hxy : X ≠ Y := fun h => hx (h.symm ▸ hY)
          have hiy : i ∉ Y := fun h =>
            hia (hs X (by simp) Y (hsub hY) hxy i hi h)
          exact hf Y hY (same Y hiy hclean)
    have hE : stain c A (insert X B) = E.filter fun χ => ¬ Clean χ X := by
      ext χ
      simp only [E, Finset.mem_filter, mem_stain, Finset.forall_mem_insert]
      tauto
    rw [Finset.card_insert_of_notMem hx, pow_succ, Nat.mul_assoc, hE]
    exact (Nat.mul_le_mul_left _ he).trans hb

private theorem packCore {q l p r : ℕ} (hl : 0 < l) (hp : 0 < p)
    (F : Family q) (A : Term q) (hw : Narrow F l)
    (hd : (l*p)^(r+1) < (extensions F A).card)
    (hs : ∀ i ∉ A, (extensions F (insert i A)).card ≤ (l*p)^r) :
    ∃ B ⊆ extensions F A, B.card = p ∧ Separated A B := by
  classical
  suffices go : ∀ n ≤ p, ∃ B ⊆ extensions F A, B.card = n ∧ Separated A B by
    exact go p le_rfl
  intro n
  induction n with
  | zero =>
    intro hn
    exact ⟨∅, Finset.empty_subset _, rfl, by simp [Separated]⟩
  | succ n ih =>
    intro hn
    obtain ⟨B,hB,hcard,hsep⟩ := ih (by omega)
    let H := B.biUnion fun X => X \ A
    have hH : H.card ≤ n*l := by
      have hh := countCover H B (fun X => X \ A) 1 l
        (fun i hi => Finset.mem_biUnion.mp hi) (by
          intro X hX
          simpa using (Finset.card_le_card (Finset.sdiff_subset :
            X \ A ⊆ X)).trans (hw X (mem_exts.mp (hB hX)).1))
      simpa [hcard] using hh
    let G := H.biUnion fun i => extensions F (insert i A)
    have hG : G.card ≤ H.card * (l*p)^r := by
      have hh := countCover G H (fun i => extensions F (insert i A)) 1
        ((l*p)^r) (fun X hX => Finset.mem_biUnion.mp hX) (by
          intro i hi
          obtain ⟨Y,hY,hiY⟩ := Finset.mem_biUnion.mp hi
          simpa using hs i (Finset.mem_sdiff.mp hiY).2)
      simpa using hh
    have hn' : n*l+1 ≤ l*p := by
      have hh := Nat.mul_le_mul_right l hn
      rw [Nat.succ_mul, Nat.mul_comm p l] at hh
      omega
    have hmpos : 0 < (l*p)^r := pow_pos (Nat.mul_pos hl hp) r
    have hsmall : (insert A G).card ≤ (l*p)^(r+1) := by
      calc
        (insert A G).card ≤ G.card+1 := Finset.card_insert_le _ _
        _ ≤ (n*l)*(l*p)^r+1 := by
          have hh := Nat.mul_le_mul_right ((l*p)^r) hH
          omega
        _ ≤ (n*l+1)*(l*p)^r := by rw [Nat.add_mul, one_mul]; omega
        _ ≤ (l*p)*(l*p)^r := Nat.mul_le_mul_right _ hn'
        _ = _ := by rw [pow_succ, Nat.mul_comm]
    have hnew : ∃ X ∈ extensions F A, X ∉ insert A G := by
      by_contra! hnone
      have hh := Finset.card_le_card (show extensions F A ⊆ insert A G from hnone)
      omega
    obtain ⟨X,hX,hfresh⟩ := hnew
    have hxa : X ≠ A := fun he => hfresh (he ▸ Finset.mem_insert_self A G)
    have hnotG : X ∉ G := fun h => hfresh (Finset.mem_insert_of_mem h)
    have havoid {i : Fin q} (hi : i ∈ X) (hH' : i ∈ H) : False := by
      apply hnotG
      apply Finset.mem_biUnion.mpr
      refine ⟨i,hH',mem_exts.mpr ⟨(mem_exts.mp hX).1, ?_⟩⟩
      exact Finset.insert_subset hi (mem_exts.mp hX).2
    have hxb : X ∉ B := by
      intro hmem
      apply hxa
      apply Finset.Subset.antisymm _ (mem_exts.mp hX).2
      intro i hi
      by_contra hia
      exact havoid hi (Finset.mem_biUnion.mpr ⟨X,hmem,Finset.mem_sdiff.mpr ⟨hi,hia⟩⟩)
    refine ⟨insert X B, Finset.insert_subset hX hB, by simp [hxb,hcard], ?_⟩
    intro Y hY Z hZ hyz i hiY hiZ
    rcases Finset.mem_insert.mp hY with heY | hy
    · subst Y
      rcases Finset.mem_insert.mp hZ with heZ | hz
      · exact False.elim (hyz heZ.symm)
      · by_contra hia
        exact havoid hiY (Finset.mem_biUnion.mpr ⟨Z,hz,Finset.mem_sdiff.mpr ⟨hiZ,hia⟩⟩)
    · rcases Finset.mem_insert.mp hZ with heZ | hz
      · subst Z
        by_contra hia
        exact havoid hiZ (Finset.mem_biUnion.mpr ⟨Y,hy,Finset.mem_sdiff.mpr ⟨hiY,hia⟩⟩)
      · exact hsep Y hy Z hz hyz i hiY hiZ

private theorem findFlower {q l p : ℕ} (hl : 0 < l) (hp : 0 < p)
    (F : Family q) (hw : Narrow F l) (hd : (l*p)^l < F.card) :
    ∃ A : Term q, ∃ B ⊆ extensions F A, B.card = p ∧ Separated A B := by
  classical
  have go : ∀ r (A : Term q), A.card+r = l →
      (l*p)^r < (extensions F A).card →
      ∃ C : Term q, ∃ B ⊆ extensions F C, B.card = p ∧ Separated C B := by
    intro r
    induction r with
    | zero =>
      intro A ha he
      have hsub : extensions F A ⊆ {A} := by
        intro X hX
        obtain ⟨hx,hax⟩ := mem_exts.mp hX
        have hle : X.card ≤ A.card := by simpa using (hw X hx).trans (by omega : l ≤ A.card)
        have heq : A = X := Finset.eq_of_subset_of_card_le hax hle
        simp [heq]
      have hh := Finset.card_le_card hsub
      simp at he hh
      omega
    | succ r ih =>
      intro A ha he
      by_cases hex : ∃ i ∉ A, (l*p)^r < (extensions F (insert i A)).card
      · obtain ⟨i,hi,hlarge⟩ := hex
        apply ih (insert i A) _ hlarge
        rw [Finset.card_insert_of_notMem hi]
        omega
      · have hs : ∀ i ∉ A, (extensions F (insert i A)).card ≤ (l*p)^r := by
          intro i hi
          exact le_of_not_gt (fun hh => hex ⟨i,hi,hh⟩)
        exact ⟨A, packCore hl hp F A hw he hs⟩
  apply go l ∅ (by simp)
  simpa [extensions] using hd

private def Reduced {q c : ℕ} (F G : Family q) (N : Finset (Colour q c))
    (l p : ℕ) : Prop :=
  Narrow G l ∧ G.card ≤ (l*p)^l ∧
  2^p * N.card ≤ F.card * c^q ∧
  (∀ K, Plus F K → Plus G K) ∧
  (∀ χ, χ ∉ N → Minus G χ → Minus F χ)

private theorem compress {q c l p : ℕ} (hl : 0 < l) (hp : 2 ≤ p)
    (hc : 0 < c) (hcl : l*(l-1) ≤ c) (F : Family q) (hw : Narrow F l) :
    ∃ G N, Reduced F G (N : Finset (Colour q c)) l p := by
  classical
  suffices go : ∀ n (H : Family q), H.card = n → Narrow H l →
      ∃ G N, Reduced H G (N : Finset (Colour q c)) l p by
    exact go F.card F rfl hw
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H hn hwidth
    by_cases hcard : H.card ≤ (l*p)^l
    · exact ⟨H,∅,hwidth,hcard,by simp,fun _ h => h,fun _ _ h => h⟩
    · obtain ⟨A,B,hB,hpB,hsep⟩ :=
        findFlower hl (by omega : 0 < p) H hwidth (lt_of_not_ge hcard)
      have hsub : B ⊆ H := by
        intro X hx
        exact (mem_exts.mp (hB hx)).1
      have hA (X) (hx : X ∈ B) : A ⊆ X := (mem_exts.mp (hB hx)).2
      have hbpos : 0 < B.card := by omega
      obtain ⟨X,hX⟩ := Finset.card_pos.mp hbpos
      let J := insert A (H \ B)
      have hjw : Narrow J l := by
        intro Y hy
        rcases Finset.mem_insert.mp hy with he | hrest
        · subst Y
          exact (Finset.card_le_card (hA X hX)).trans (hwidth X (hsub hX))
        · exact hwidth Y (Finset.mem_sdiff.mp hrest).1
      have hjlt : J.card < n := by
        have h1 := Finset.card_insert_le A (H \ B)
        have h2 := Finset.card_sdiff_of_subset hsub
        have h3 := Finset.card_le_card hsub
        change (insert A (H \ B)).card < n
        omega
      obtain ⟨G,N,hgw,hgm,hcost,hplus,hminus⟩ := ih J.card hjlt J rfl hjw
      let E := stain c A B
      have hE : 2^p * E.card ≤ c^q := by
        simpa only [hpB] using
          stainCount hc hcl A B (fun Y hy => hwidth Y (hsub hy)) hsep
      refine ⟨G,N ∪ E,hgw,hgm,?_,?_,?_⟩
      · calc
          2^p * (N ∪ E).card ≤ 2^p*N.card + 2^p*E.card := unionBound _ _ _
          _ ≤ J.card*c^q + c^q := Nat.add_le_add hcost hE
          _ = (J.card+1)*c^q := by ring
          _ ≤ H.card*c^q := Nat.mul_le_mul_right _ (by omega)
      · intro K hk
        obtain ⟨Y,hy,hyK⟩ := hk
        apply hplus
        by_cases hYB : Y ∈ B
        · exact ⟨A,Finset.mem_insert_self _ _,(hA Y hYB).trans hyK⟩
        · exact ⟨Y,Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hy,hYB⟩),hyK⟩
      · intro χ hχ hg
        have hnχ : χ ∉ N := fun h => hχ (Finset.mem_union_left _ h)
        obtain ⟨Y,hy,hclean⟩ := hminus χ hnχ hg
        rcases Finset.mem_insert.mp hy with he | hrest
        · subst Y
          by_contra hfail
          apply hχ
          apply Finset.mem_union_right
          apply mem_stain.mpr
          exact ⟨hclean, fun Z hz hf => hfail ⟨Z,hsub hz,hf⟩⟩
        · exact ⟨Y,(Finset.mem_sdiff.mp hrest).1,hclean⟩

structure Params where
  q : ℕ
  k : ℕ
  l : ℕ
  c : ℕ
  p : ℕ

namespace Params

def M (d : Params) := (d.l*d.p)^d.l
def W (d : Params) := (d.q/d.k)^d.l

structure Regular (d : Params) : Prop where
  hk : 0 < d.k
  hkq : d.k ≤ d.q
  hl : 2 ≤ d.l
  hp : 2 ≤ d.p
  hc : 0 < d.c
  hcl : d.l*(d.l-1) ≤ d.c

private theorem Mtwo (d : Params) (h : Regular d) : 2 ≤ d.M := by
  have hl := h.hl
  have hp := h.hp
  have hb : 2 ≤ d.l*d.p := by nlinarith
  have hh : (d.l*d.p)^1 ≤ (d.l*d.p)^d.l :=
    Nat.pow_le_pow_right (by omega) (by omega)
  change 2 ≤ (d.l*d.p)^d.l
  exact hb.trans (by simpa only [pow_one] using hh)

structure Loss (d : Params) where
  pos : Family d.q
  neg : Finset (Colour d.q d.c)

def zeroLoss (d : Params) : Loss d := ⟨∅,∅⟩

noncomputable def merge {d : Params} (e u : Loss d) : Loss d := by
  classical
  exact ⟨e.pos ∪ u.pos, e.neg ∪ u.neg⟩

def Cost {d : Params} (e : Loss d) (t : ℕ) : Prop :=
  d.W*e.pos.card ≤ t*(pool d.q d.k).card ∧ 2^d.p*e.neg.card ≤ t*d.c^d.q

private theorem addCost {d : Params} {e u : Loss d} {s t : ℕ}
    (he : Cost e s) (hu : Cost u t) : Cost (merge e u) (s+t) := by
  classical
  constructor
  · exact (unionBound d.W e.pos u.pos).trans (by
      rw [Nat.add_mul]
      exact Nat.add_le_add he.1 hu.1)
  · exact (unionBound (2^d.p) e.neg u.neg).trans (by
      rw [Nat.add_mul]
      exact Nat.add_le_add he.2 hu.2)

structure Signal (d : Params) where
  fam : Family d.q
  pos : Term d.q → Bool
  neg : Colour d.q d.c → Bool

def Good {d : Params} (e : Loss d) (a : Signal d) : Prop :=
  Narrow a.fam d.l ∧ a.fam.card ≤ d.M ∧
  (∀ K ∈ pool d.q d.k, K ∉ e.pos → a.pos K = true → Plus a.fam K) ∧
  (∀ χ, χ ∉ e.neg → Minus a.fam χ → a.neg χ = true)

private theorem weaken {d : Params} {e : Loss d} (u : Loss d)
    {a : Signal d} (h : Good e a) : Good (merge e u) a := by
  classical
  exact ⟨h.1,h.2.1,
    fun K hK hn => h.2.2.1 K hK (fun he => hn (Finset.mem_union_left _ he)),
    fun χ hn => h.2.2.2 χ (fun he => hn (Finset.mem_union_left _ he))⟩

private def bop (a x y : Bool) : Bool :=
  if a then x && y else x || y

private def joinP (a : Bool) (P Q : Prop) : Prop :=
  if a then P ∧ Q else P ∨ Q

private theorem bop_true (a x y : Bool) :
    bop a x y = true ↔ joinP a (x = true) (y = true) := by
  cases a <;> cases x <;> cases y <;> simp [bop, joinP]

private theorem join_mono (a : Bool) {P Q R S : Prop}
    (hp : P → R) (hq : Q → S) : joinP a P Q → joinP a R S := by
  cases a <;> simp only [joinP, Bool.false_eq_true, if_false, if_true]
  · exact Or.imp hp hq
  · exact And.imp hp hq

private theorem rawGate (d : Params) (h : Regular d) (a : Bool)
    (F G : Family d.q) (hf : Narrow F d.l) (hg : Narrow G d.l)
    (hfM : F.card ≤ d.M) (hgM : G.card ≤ d.M) :
    ∃ R : Family d.q, ∃ E : Family d.q,
      Narrow R d.l ∧ R.card ≤ d.M^2 ∧
      d.W*E.card ≤ d.M^2*(pool d.q d.k).card ∧
      (∀ K ∈ pool d.q d.k, K ∉ E →
        joinP a (Plus F K) (Plus G K) → Plus R K) ∧
      (∀ χ : Colour d.q d.c, Minus R χ →
        joinP a (Minus F χ) (Minus G χ)) := by
  classical
  cases a with
  | false =>
    refine ⟨F ∪ G,∅,?_,?_,by simp,?_,?_⟩
    · intro X hX
      exact (Finset.mem_union.mp hX).elim (hf X) (hg X)
    · have htwo := Mtwo d h
      have hsum := Finset.card_union_le F G
      have hh := Nat.mul_le_mul_right d.M htwo
      nlinarith
    · intro K hK hE hpass
      rcases (show Plus F K ∨ Plus G K from hpass) with ⟨X,hX,hs⟩ | ⟨X,hX,hs⟩
      · exact ⟨X,Finset.mem_union_left _ hX,hs⟩
      · exact ⟨X,Finset.mem_union_right _ hX,hs⟩
    · intro χ hpass
      obtain ⟨X,hX,hc⟩ := hpass
      rcases Finset.mem_union.mp hX with hF | hG
      · exact Or.inl ⟨X,hF,hc⟩
      · exact Or.inr ⟨X,hG,hc⟩
  | true =>
    let T := (F ×ˢ G).image fun z => z.1 ∪ z.2
    let R := T.filter fun X => X.card ≤ d.l
    let H := T.filter fun X => d.l < X.card
    let E := H.biUnion fun X => extensions (pool d.q d.k) X
    have hT : T.card ≤ d.M^2 := by
      calc
        T.card ≤ (F ×ˢ G).card := Finset.card_image_le
        _ ≤ d.M^2 := by
          rw [Finset.card_product, pow_two]
          exact Nat.mul_le_mul hfM hgM
    have hH : H.card ≤ d.M^2 := (Finset.card_filter_le _ _).trans hT
    have hb : 0 < d.q / d.k := Nat.div_pos h.hkq h.hk
    refine ⟨R,E,(fun X hX => (Finset.mem_filter.mp hX).2),
      (Finset.card_filter_le _ _).trans hT,?_,?_,?_⟩
    · have hh := countCover E H (fun X => extensions (pool d.q d.k) X)
          d.W (pool d.q d.k).card (fun K hK => Finset.mem_biUnion.mp hK) (by
            intro X hX
            have hlarge := (Finset.mem_filter.mp hX).2
            have hpow : d.W ≤ (d.q/d.k)^X.card :=
              Nat.pow_le_pow_right hb (by omega)
            exact (Nat.mul_le_mul_right _ hpow).trans (plusCount h.hk X))
      exact hh.trans (Nat.mul_le_mul_right _ hH)
    · intro K hk hE hpass
      obtain ⟨⟨X,hX,hx⟩,⟨Y,hY,hy⟩⟩ :=
        (show Plus F K ∧ Plus G K from hpass)
      have ht : X ∪ Y ∈ T := Finset.mem_image.mpr
        ⟨(X,Y),Finset.mem_product.mpr ⟨hX,hY⟩,rfl⟩
      have hs : X ∪ Y ⊆ K := Finset.union_subset hx hy
      have hsize : (X ∪ Y).card ≤ d.l := by
        by_contra! hgt
        exact hE (Finset.mem_biUnion.mpr ⟨X ∪ Y,
          Finset.mem_filter.mpr ⟨ht,hgt⟩, mem_exts.mpr ⟨hk,hs⟩⟩)
      exact ⟨X ∪ Y,Finset.mem_filter.mpr ⟨ht,hsize⟩,hs⟩
    · intro χ hpass
      obtain ⟨U,hU,hc⟩ := hpass
      obtain ⟨⟨X,Y⟩,hxy,he⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hU).1
      change X ∪ Y = U at he
      subst U
      obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
      exact And.intro ⟨X,hx,clean_sub Finset.subset_union_left hc⟩
        ⟨Y,hy,clean_sub Finset.subset_union_right hc⟩

private def combined {d : Params} (a : Bool) (F : Family d.q)
    (x y : Signal d) : Signal d :=
  ⟨F,fun K => bop a (x.pos K) (y.pos K),
     fun χ => bop a (x.neg χ) (y.neg χ)⟩

private theorem combine {d : Params} (h : Regular d) (a : Bool)
    (e : Loss d) (x y : Signal d) (hx : Good e x) (hy : Good e y) :
    ∃ F u, Cost u (d.M^2) ∧ Good (merge e u) (combined a F x y) := by
  classical
  obtain ⟨R,E,hr,hrM,hE,hrp,hrn⟩ :=
    rawGate d h a x.fam y.fam hx.1 hy.1 hx.2.1 hy.2.1
  obtain ⟨F,N,hf,hM,hN,hp,hn⟩ :=
    compress (by have hh := h.hl; omega) h.hp h.hc h.hcl R hr
  let u : Loss d := ⟨E,N⟩
  refine ⟨F,u,⟨hE,hN.trans (Nat.mul_le_mul_right _ hrM)⟩,hf,hM,?_,?_⟩
  · intro K hK hnot hv
    have hne : K ∉ e.pos := fun hh => hnot (Finset.mem_union_left _ hh)
    have hnu : K ∉ E := fun hh => hnot (Finset.mem_union_right _ hh)
    apply hp
    apply hrp K hK hnu
    exact join_mono a (hx.2.2.1 K hK hne) (hy.2.2.1 K hK hne)
      ((bop_true _ _ _).mp hv)
  · intro χ hnot hpass
    have hne : χ ∉ e.neg := fun hh => hnot (Finset.mem_union_left _ hh)
    have hnu : χ ∉ N := fun hh => hnot (Finset.mem_union_right _ hh)
    apply (bop_true _ _ _).mpr
    exact join_mono a (hx.2.2.2 χ hne) (hy.2.2.2 χ hne)
      (hrn χ (hn χ hnu hpass))

private def constSig (d : Params) (a : Bool) : Signal d :=
  ⟨if a then {∅} else ∅,fun _ => a,fun _ => a⟩

private theorem constGood {d : Params} (h : Regular d) (e : Loss d) (a : Bool) :
    Good e (constSig d a) := by
  have htwo := Mtwo d h
  cases a <;>
    simp [Good, constSig, Narrow, Plus, Minus, Clean] <;> omega

private theorem readGood {α : Type*} {P : α → Prop} (xs : List α) (z : α)
    (hz : P z) (hx : ∀ x ∈ xs, P x) (i : ℕ) : P (xs.getD i z) := by
  induction xs generalizing i with
  | nil => simpa [List.getD] using hz
  | cons x xs ih =>
    cases i with
    | zero => simpa [List.getD] using hx x (by simp)
    | succ i =>
      simpa [List.getD] using ih (fun y hy => hx y (by simp [hy])) i

private theorem mapRead {α β : Type*} (f : α → β) (xs : List α) (i : ℕ) (z : α) :
    f (xs.getD i z) = (xs.map f).getD i (f z) := by
  induction xs generalizing i with
  | nil => simp [List.getD]
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

private def opOf : Bool → GateOp
  | true => GateOp.and
  | false => GateOp.or

private theorem padEval (a : Bool) (xs : List Bool) (hlen : xs.length ≤ 2) :
    bop a (xs.getD 0 a) (xs.getD 1 a) = (opOf a).eval xs := by
  cases xs with
  | nil => cases a <;> rfl
  | cons x xs =>
    cases xs with
    | nil => cases a <;> cases x <;> rfl
    | cons y xs =>
      cases xs with
      | nil => cases a <;> cases x <;> cases y <;> rfl
      | cons z zs => simp at hlen

private def step (w : List Bool) (g : Gate) :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem simulation {d : Params} (h : Regular d) (o : ℕ) (gs : List Gate)
    (hgs : ∀ g ∈ gs, (∃ a, g.op = opOf a) ∧ g.inputs.length ≤ 2)
    (w : List (Signal d)) (e : Loss d) (t : ℕ)
    (hw : ∀ x ∈ w, Good e x) (he : Cost e t) :
    ∃ z : Signal d, ∃ u : Loss d,
      Good u z ∧ Cost u (t + gs.length*d.M^2) ∧
      (∀ K, z.pos K = (gs.foldl step (w.map fun x => x.pos K)).getD o false) ∧
      (∀ χ, z.neg χ = (gs.foldl step (w.map fun x => x.neg χ)).getD o false) := by
  classical
  induction gs generalizing w e t with
  | nil =>
    let z := w.getD o (constSig d false)
    refine ⟨z,e,readGood w _ (constGood h e false) hw o,by simpa using he,?_,?_⟩
    · intro K
      exact mapRead (fun x : Signal d => x.pos K) w o _
    · intro χ
      exact mapRead (fun x : Signal d => x.neg χ) w o _
  | cons g gs ih =>
    obtain ⟨⟨a,ha⟩,hlen⟩ := hgs g (by simp)
    let args := g.inputs.map fun i => w.getD i (constSig d false)
    have hargs : ∀ x ∈ args, Good e x := by
      intro x hx
      obtain ⟨i,hi,heq⟩ := List.mem_map.mp hx
      subst x
      exact readGood w _ (constGood h e false) hw i
    let x := args.getD 0 (constSig d a)
    let y := args.getD 1 (constSig d a)
    obtain ⟨F,u,hu,hz⟩ := combine h a e x y
      (readGood args _ (constGood h e a) hargs 0)
      (readGood args _ (constGood h e a) hargs 1)
    let z := combined a F x y
    have hw' : ∀ s ∈ w ++ [z], Good (merge e u) s := by
      intro s hs
      rcases List.mem_append.mp hs with ho | hn
      · exact weaken u (hw s ho)
      · have hh : s = z := by simpa using hn
        exact hh ▸ hz
    have project (f : Signal d → Bool)
        (hf : ∀ b, f (constSig d b) = b)
        (hzf : f z = bop a (f x) (f y)) :
        (w ++ [z]).map f = step (w.map f) g := by
      have hmap : args.map f = g.inputs.map fun i => (w.map f).getD i false := by
        simp only [args, List.map_map]
        apply congrArg (fun v : ℕ → Bool => g.inputs.map v)
        funext i
        simpa [Function.comp_def, hf] using mapRead f w i (constSig d false)
      have hv : f z = g.op.eval (g.inputs.map fun i => (w.map f).getD i false) := by
        have hlen' : (args.map f).length ≤ 2 := by simpa [args] using hlen
        rw [hzf]
        dsimp only [x,y]
        rw [mapRead f args 0 (constSig d a), mapRead f args 1 (constSig d a),
          hf a, padEval a (args.map f) hlen', ← ha, hmap]
      simp [step,hv]
    obtain ⟨s,v,hs,hcost,hp,hn⟩ := ih
      (fun g' hg' => hgs g' (by simp [hg'])) (w ++ [z]) (merge e u)
      (t+d.M^2) hw' (addCost he hu)
    refine ⟨s,v,hs,?_,?_,?_⟩
    · have hh : t + (g::gs).length*d.M^2 = (t+d.M^2)+gs.length*d.M^2 := by
        simp only [List.length_cons, Nat.add_mul, one_mul]
        omega
      rwa [hh]
    · intro K
      simpa only [project (fun b => b.pos K) (fun _ => rfl) rfl,
        List.foldl_cons] using hp K
    · intro χ
      simpa only [project (fun b => b.neg χ) (fun _ => rfl) rfl,
        List.foldl_cons] using hn χ

end Params

def tri (n : ℕ) := n*(n-1)/2

private theorem tri_succ (n : ℕ) : tri (n+1) = tri n+n := by
  cases n with
  | zero => decide
  | succ n =>
    change ((n+1+1)*(n+1))/2 = ((n+1)*n)/2+(n+1)
    have he : (n+1+1)*(n+1) = (n+1)*n+2*(n+1) := by ring
    rw [he]
    omega

private theorem tri_mono {a b : ℕ} (hab : a ≤ b) : tri a ≤ tri b := by
  exact Nat.div_le_div_right (Nat.mul_le_mul hab (Nat.sub_le_sub_right hab 1))

private theorem row_lt {i j b : ℕ} (hij : i < j) (hjb : j < b) :
    tri j + i < tri b := by
  have hh := tri_mono (show j+1 ≤ b from hjb)
  rw [tri_succ] at hh
  omega

private def code {q : ℕ} (z : Fin q × Fin q) : ℕ := tri z.2.val + z.1.val

private theorem code_inj {q : ℕ} {z w : Fin q × Fin q}
    (hz : z.1 < z.2) (hw : w.1 < w.2) (he : code z = code w) : z = w := by
  have hz' : z.1.val < z.2.val := hz
  have hw' : w.1.val < w.2.val := hw
  dsimp only [code] at he
  have hj : z.2.val = w.2.val := by
    rcases lt_trichotomy z.2.val w.2.val with hlt | heq | hgt
    · have hh := row_lt hz' hlt
      omega
    · exact heq
    · have hh := row_lt hw' hgt
      omega
  rw [hj] at he
  exact Prod.ext (Fin.ext (Nat.add_left_cancel he)) (Fin.ext hj)

noncomputable def inputFam (q i : ℕ) : Family q := by
  classical
  exact if h : ∃ z : Fin q × Fin q, z.1 < z.2 ∧ code z = i
    then {{h.choose.1,h.choose.2}} else ∅

private theorem pairFam {q : ℕ} (i j : Fin q) (hij : i < j) :
    inputFam q (tri j.val+i.val) = {{i,j}} := by
  classical
  unfold inputFam
  split
  next h =>
    have he : h.choose = (i,j) :=
      code_inj h.choose_spec.1 hij h.choose_spec.2
    rw [he]
  next h => exact False.elim (h ⟨(i,j),hij,rfl⟩)

noncomputable def positiveBits {q : ℕ} (K : Term q) : Fin (tri q) → Bool := by
  classical
  exact fun i => decide (Plus (inputFam q i.val) K)

noncomputable def negativeBits {q c : ℕ} (χ : Colour q c) : Fin (tri q) → Bool := by
  classical
  exact fun i => decide (Minus (inputFam q i.val) χ)

private theorem readFn {n : ℕ} (f : Fin n → Bool) (i : Fin n) :
    (List.ofFn f).getD i.val false = f i := by
  simp [List.getD, i.isLt]

theorem positiveEdge {q : ℕ} (K : Term q) (i j : Fin q)
    (hi : i ∈ K) (hj : j ∈ K) (hij : i.val < j.val) :
    (List.ofFn (positiveBits K)).getD (tri j.val+i.val) false = true := by
  classical
  let t : Fin (tri q) := ⟨tri j.val+i.val,row_lt hij j.isLt⟩
  rw [show tri j.val+i.val = t.val from rfl, readFn]
  simp [positiveBits,t,pairFam i j hij,Plus,pair_subset hi hj]

theorem negativeEdge {q c : ℕ} (χ : Colour q c) (i j : Fin q)
    (hij : i.val < j.val) :
    (List.ofFn (negativeBits χ)).getD (tri j.val+i.val) false = decide (χ i ≠ χ j) := by
  classical
  let t : Fin (tri q) := ⟨tri j.val+i.val,row_lt hij j.isLt⟩
  rw [show tri j.val+i.val = t.val from rfl, readFn]
  have hne : i ≠ j := ne_of_lt (show i < j from hij)
  simp [negativeBits,t,pairFam i j hij,Minus,clean_pair χ hne]

private noncomputable def leaf (d : Params) (i : Fin (tri d.q)) : Params.Signal d :=
  ⟨inputFam d.q i.val,fun K => positiveBits K i,fun χ => negativeBits χ i⟩

private theorem leafGood (d : Params) (h : Params.Regular d) (i : Fin (tri d.q)) :
    Params.Good (Params.zeroLoss d) (leaf d i) := by
  classical
  have htwo := Params.Mtwo d h
  refine ⟨?_,?_,?_,?_⟩
  · change Narrow (inputFam d.q i.val) d.l
    unfold inputFam
    split
    next he =>
      intro X hX
      have hh := Finset.mem_singleton.mp hX
      subst X
      have hc := Finset.card_insert_le he.choose.1 ({he.choose.2} : Term d.q)
      have hl := h.hl
      simp only [Finset.card_singleton] at hc
      omega
    next he => simp [Narrow]
  · change (inputFam d.q i.val).card ≤ d.M
    unfold inputFam
    split <;> simp <;> omega
  · intro K hK hnot hpass
    simpa [leaf,positiveBits] using hpass
  · intro χ hnot hpass
    simpa [leaf,negativeBits] using hpass

private theorem circuitRep (d : Params) (h : Params.Regular d) (D : Circuit)
    (hm : PEqualNP.MetaComplexity.Monotone2 D) :
    ∃ z : Params.Signal d, ∃ e : Params.Loss d,
      Params.Good e z ∧ Params.Cost e (D.size*d.M^2) ∧
      (∀ K, z.pos K = D.eval (List.ofFn (positiveBits K))) ∧
      (∀ χ, z.neg χ = D.eval (List.ofFn (negativeBits χ))) := by
  classical
  let w := List.ofFn (leaf d)
  have hw : ∀ x ∈ w, Params.Good (Params.zeroLoss d) x := by
    intro x hx
    obtain ⟨i,he⟩ := List.mem_ofFn.mp hx
    subst x
    exact leafGood d h i
  have hgs : ∀ g ∈ D.gates, (∃ a, g.op = Params.opOf a) ∧ g.inputs.length ≤ 2 := by
    intro g hg
    obtain ⟨hop,hlen⟩ := hm g hg
    have hor : g.op = GateOp.and ∨ g.op = GateOp.or := by simpa using hop
    exact ⟨hor.elim (fun he => ⟨true,he⟩) (fun he => ⟨false,he⟩),hlen⟩
  obtain ⟨z,e,hz,he,hp,hn⟩ := Params.simulation h D.output D.gates hgs w
    (Params.zeroLoss d) 0 hw (by simp [Params.Cost,Params.zeroLoss])
  have hstep : Params.step = fun (ws : List Bool) (g : Gate) =>
      ws ++ [g.op.eval (g.inputs.map fun i => ws[i]?.getD false)] := by
    funext ws g
    simp [Params.step, List.getD]
  refine ⟨z,e,hz,by simpa [Circuit.size] using he,?_,?_⟩
  · intro K
    simpa [w,leaf,List.map_ofFn,Circuit.eval,Circuit.wires,hstep,
      Function.comp_def] using hp K
  · intro χ
    simpa [w,leaf,List.map_ofFn,Circuit.eval,Circuit.wires,hstep,
      Function.comp_def] using hn χ

private theorem incompatible (d : Params) (h : Params.Regular d) (D : Circuit)
    (hm : PEqualNP.MetaComplexity.Monotone2 D) (S : Finset (Colour d.q d.c))
    (hS : 8*S.card ≤ 3*d.c^d.q)
    (hp : ∀ K ∈ pool d.q d.k, D.eval (List.ofFn (positiveBits K)) = true)
    (hn : ∀ χ ∉ S, D.eval (List.ofFn (negativeBits χ)) = false)
    (ht : D.size*d.M^2 < d.W) (ht' : 8*(D.size*d.M^2) < 2^d.p) : False := by
  classical
  obtain ⟨z,e,hz,he,hpos,hneg⟩ := circuitRep d h D hm
  let P := pool d.q d.k
  let T := d.c^d.q
  have hPc : 0 < P.card := by
    simpa [P,pool] using (Nat.choose_pos h.hkq)
  have hTc : 0 < T := pow_pos h.hc _
  have hE : e.pos.card < P.card := by
    by_contra! hbad
    have hh := Nat.mul_le_mul_left d.W hbad
    have hh' := Nat.mul_lt_mul_of_pos_right ht hPc
    have hcost := he.1
    change d.W*e.pos.card ≤ D.size*d.M^2*P.card at hcost
    omega
  have hex : ∃ K ∈ P, K ∉ e.pos := by
    by_contra! hsub
    exact (not_le_of_gt hE) (Finset.card_le_card (show P ⊆ e.pos from hsub))
  obtain ⟨K,hK,hok⟩ := hex
  obtain ⟨X,hX,hXK⟩ := hz.2.2.1 K hK hok ((hpos K).trans (hp K hK))
  let U : Finset (Colour d.q d.c) := Finset.univ
  let B := U.filter fun χ => ¬ Clean χ X
  have hU : U.card = T := by simp [U,T]
  have hB : 2*B.card ≤ T := by
    rw [← hU]
    apply halve h.hc h.hcl U ∅ X (hz.1 X hX)
    · intro χ hχ
      simp [Clean]
    · intro χ hχ i hi hiA v
      exact Finset.mem_univ _
  have hN : 8*e.neg.card < T := by
    have hh := Nat.mul_le_mul_left 8 he.2
    have hh' := Nat.mul_lt_mul_of_pos_right ht' hTc
    have hp2 : 0 < 2^d.p := by positivity
    by_contra! hbad
    have hh'' := Nat.mul_le_mul_left (2^d.p) hbad
    change 8*(2^d.p*e.neg.card) ≤ 8*(D.size*d.M^2*T) at hh
    nlinarith only [hh,hh',hh'']
  have hsub : U ⊆ B ∪ (S ∪ e.neg) := by
    intro χ hχ
    by_cases hclean : Clean χ X
    · by_cases hs : χ ∈ S
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ hs)
      · by_cases hne : χ ∈ e.neg
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ hne)
        · have hv := hz.2.2.2 χ hne ⟨X,hX,hclean⟩
          have hf := (hneg χ).trans (hn χ hs)
          rw [hf] at hv
          contradiction
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hχ,hclean⟩)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le B (S ∪ e.neg)
  have h3 := Finset.card_union_le S e.neg
  change 8*S.card ≤ 3*T at hS
  omega

theorem floorBound (q k l c : ℕ) (D : Circuit)
    (hl : 2 ≤ l) (hcl : l*(l-1) ≤ c)
    (hm : PEqualNP.MetaComplexity.Monotone2 D) (S : Finset (Colour q c))
    (hS : 8*S.card ≤ 3*c^q)
    (hp : ∀ K ∈ pool q k, D.eval (List.ofFn (positiveBits K)) = true)
    (hn : ∀ χ ∉ S, D.eval (List.ofFn (negativeBits χ)) = false) :
    (q / (4*k*l^4*(Nat.log 2 q+1)^2))^l ≤ D.size := by
  classical
  have hlpos : 0 < l := by omega
  by_cases hk0 : k = 0
  · subst k
    simp [Nat.zero_pow hlpos]
  have hk : 0 < k := by omega
  let L := Nat.log 2 q+1
  let p := 2*l*L
  let m := l*p
  let a := q/(4*k*l^4*L^2)
  let d : Params := ⟨q,k,l,c,p⟩
  have hL : 0 < L := Nat.succ_pos _
  have hp2 : 2 ≤ p := by
    dsimp [p]
    have hh := Nat.mul_le_mul_left (2*l) (show 1 ≤ L by omega)
    omega
  have hm2 : 2 ≤ m := by dsimp [m]; nlinarith
  have hden : 4*k*l^4*L^2 = k*m^2 := by dsimp [m,p]; ring
  by_contra hfloor
  have hsmall : D.size < a^l := lt_of_not_ge hfloor
  have ha : 0 < a := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [he, Nat.zero_pow hlpos] at hsmall
    exact (Nat.not_lt_zero _) hsmall
  have hprod : a*(k*m^2) ≤ q := by
    have hh := Nat.div_mul_le_self q (4*k*l^4*L^2)
    change a*(4*k*l^4*L^2) ≤ q at hh
    rwa [hden] at hh
  have hbase : a*m^2 ≤ q/k := by
    apply (Nat.le_div_iff_mul_le hk).mpr
    calc
      a*m^2*k = a*(k*m^2) := by ring
      _ ≤ q := hprod
  have hmpos : 0 < m^2 := pow_pos (by omega) _
  have hkq : k ≤ q := by
    have h1 := Nat.mul_le_mul_left k (show 1 ≤ m^2 by omega)
    have h2 := Nat.mul_le_mul_right (k*m^2) (show 1 ≤ a by omega)
    omega
  have hcost : D.size*d.M^2 < d.W := by
    have hM : 0 < d.M^2 := by
      change 0 < (m^l)^2
      positivity
    calc
      D.size*d.M^2 < a^l*d.M^2 := Nat.mul_lt_mul_of_pos_right hsmall hM
      _ = (a*m^2)^l := by
        change a^l*(m^l)^2 = (a*m^2)^l
        rw [mul_pow a (m^2) l, ← pow_mul m l 2, ← pow_mul m 2 l,
          Nat.mul_comm l 2]
      _ ≤ _ := Nat.pow_le_pow_left hbase l
  have hq : q < 2^L := by
    dsimp [L]
    first | exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) q | exact?
  have hq2 : 2 ≤ q := by
    have hh := Nat.mul_le_mul_left m (show 1 ≤ m by omega)
    have h1 := Nat.mul_le_mul_right (m^2) (show 1 ≤ k by omega)
    have h2 := Nat.mul_le_mul_right (k*m^2) (show 1 ≤ a by omega)
    rw [← pow_two] at hh
    omega
  have hL2 : 2 ≤ L := by
    by_contra! hbad
    have he : L = 1 := by omega
    rw [he,pow_one] at hq
    omega
  have hlL : 3 ≤ L*l := by nlinarith
  have h8 : 8 ≤ 2^(L*l) := by
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hlL
  have hW : d.W ≤ 2^(L*l) := by
    change (q/k)^l ≤ _
    rw [pow_mul]
    exact Nat.pow_le_pow_left ((Nat.div_le_self q k).trans hq.le) l
  have hnegcost : 8*(D.size*d.M^2) < 2^p := by
    calc
      8*(D.size*d.M^2) < 8*d.W := Nat.mul_lt_mul_of_pos_left hcost (by decide)
      _ ≤ 2^(L*l)*2^(L*l) := Nat.mul_le_mul h8 hW
      _ = 2^p := by rw [← pow_add]; congr 1 <;> dsimp [p] <;> ring
  have hc : 0 < c := by
    have hh : 0 < l*(l-1) := Nat.mul_pos hlpos (by omega)
    omega
  have hr : Params.Regular d := ⟨hk,hkq,hl,hp2,hc,hcl⟩
  exact incompatible d hr D hm S hS hp hn hcost hnegcost

end PEqualNP.Outside.L_clb_476

theorem PEqualNP.Outside.L_clb_476 :
∀ (q k l c : ℕ) (D : PEqualNP.CircuitLowerBounds.Circuit),
  2 ≤ l → l * (l - 1) ≤ c →
  PEqualNP.MetaComplexity.Monotone2 D →
  (∀ x : Fin (q * (q - 1) / 2) → Bool,
    (∃ K : Finset (Fin q), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) →
      (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) →
    D.eval (List.ofFn x) = true) →
  (∃ S : Finset (Fin q → Fin c), 8 * S.card ≤ 3 * c ^ q ∧
    ∀ χ : Fin q → Fin c, χ ∉ S → ∀ x : Fin (q * (q - 1) / 2) → Bool,
      (∀ i j : Fin q, (i : ℕ) < (j : ℕ) →
        (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = decide (χ i ≠ χ j)) →
      D.eval (List.ofFn x) = false) →
  (q / (4 * k * l ^ 4 * (Nat.log 2 q + 1) ^ 2)) ^ l ≤ D.size := by
  intro q k l c D hl hcl hm hp hn
  obtain ⟨S,hS,hr⟩ := hn
  apply PEqualNP.Outside.L_clb_476.floorBound q k l c D hl hcl hm S hS
  · intro K hK
    apply hp
    refine ⟨K,PEqualNP.Outside.L_clb_476.mem_pool.mp hK,?_⟩
    intro i hi j hj hij
    exact PEqualNP.Outside.L_clb_476.positiveEdge K i j hi hj hij
  · intro χ hχ
    apply hr χ hχ
    intro i j hij
    exact PEqualNP.Outside.L_clb_476.negativeEdge χ i j hij
