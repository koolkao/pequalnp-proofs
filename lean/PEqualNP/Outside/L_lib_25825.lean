import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25825

private abbrev Asn := ℕ → Bool
private abbrev Form := ℕ → List ℕ
private def valB (A : Asn) (l : ℕ) := A (l / 2) != (l % 2 == 1)
private def Mix (K : List ℕ) (A : Asn) := ∃ l ∈ K, ∃ t ∈ K, valB A l ≠ valB A t
private def Has (K : List ℕ) (v : ℕ) := ∃ l ∈ K, l / 2 = v
private def Mono (K : List ℕ) (A : Asn) (b : Bool) := ∀ l ∈ K, valB A l = b
private def Uns (K : Form) (S : Finset ℕ) := ¬ ∃ A, ∀ c ∈ S, Mix (K c) A
private def rename (f : ℕ → ℕ) (l : ℕ) := 2 * f (l / 2) + l % 2

private theorem var_ren (f : ℕ → ℕ) (l : ℕ) : rename f l / 2 = f (l / 2) := by
  unfold rename
  omega
private theorem sign_ren (f : ℕ → ℕ) (l : ℕ) : rename f l % 2 = l % 2 := by
  unfold rename
  omega
private theorem val_ren (f : ℕ → ℕ) (A : Asn) (l : ℕ) :
    valB A (rename f l) = valB (A ∘ f) l := by simp [valB, var_ren, sign_ren]
private theorem val_flip (A : Asn) (l : ℕ) :
    valB (fun v => !(A v)) l = !(valB A l) := by
  simp only [valB, Bool.not_bne]
private theorem mix_flip {K : List ℕ} {A : Asn} (h : Mix K A) : Mix K (fun v => !(A v)) := by
  obtain ⟨l, hl, t, ht, hd⟩ := h
  exact ⟨l, hl, t, ht, by simp only [val_flip]; intro e; exact hd (by simpa using congrArg Bool.not e)⟩
private theorem mono_no {K : List ℕ} {A : Asn} {b : Bool} (h : Mono K A b) : ¬ Mix K A := by
  rintro ⟨l, hl, t, ht, ne⟩
  exact ne ((h l hl).trans (h t ht).symm)
private theorem minCore (K : Form) (S : Finset ℕ) (h : Uns K S) :
    ∃ M ⊆ S, Uns K M ∧ ∀ c ∈ M, ∃ A, ∀ d ∈ M, d ≠ c → Mix (K d) A := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases he : ∃ c ∈ S, Uns K (S.erase c)
    · obtain ⟨c,hc,hu⟩ := he
      obtain ⟨M,hm,hh⟩ := ih _ (Finset.erase_ssubset hc) hu
      exact ⟨M,hm.trans (Finset.erase_subset _ _),hh⟩
    · refine ⟨S, Finset.Subset.rfl, h, ?_⟩
      intro c hc
      have hh : ¬ Uns K (S.erase c) := fun hh => he ⟨c,hc,hh⟩
      unfold Uns at hh
      obtain ⟨A,hA⟩ := Classical.not_not.mp hh
      exact ⟨A,fun d hd hn => hA d (Finset.mem_erase.mpr ⟨hn,hd⟩)⟩

private def Vars (K : Form) (M : Finset ℕ) :=
  M.biUnion fun c => (K c).toFinset.image (fun l => l / 2)
private theorem mem_vars {K : Form} {M : Finset ℕ} {v : ℕ} :
    v ∈ Vars K M ↔ ∃ c ∈ M, Has (K c) v := by simp [Vars, Has]
private def Match (K : Form) (M : Finset ℕ) (r : ℕ → ℕ) :=
  Set.InjOn r (↑M : Set ℕ) ∧ ∀ c ∈ M, Has (K c) (r c)

private theorem square (K : Form) (M : Finset ℕ) (r : ℕ → ℕ) (hr : Match K M r)
    (hu : Uns K M) (hm : ∀ c ∈ M, ∃ A, ∀ d ∈ M, d ≠ c → Mix (K d) A) :
    (Vars K M).card = M.card := by
  classical
  let V := Vars K M
  have sub : M.image r ⊆ V := by
    intro x hx
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hx
    exact mem_vars.mpr ⟨c,hc,hr.2 c hc⟩
  suffices V ⊆ M.image r by
    rw [show Vars K M = M.image r from Finset.Subset.antisymm this sub, Finset.card_image_of_injOn hr.1]
  intro x hx
  by_contra hn
  let ok (D : Finset ℕ) (A : Asn) := ∀ c ∈ M, r c ∈ D →
    ∃ l ∈ K c, l / 2 ∈ D ∧ ∃ t ∈ K c, t / 2 ∈ D ∧ valB A l ≠ valB A t
  let pool := V.powerset.filter fun D => x ∈ D ∧ ∃ A, ok D A
  have start : ({x} : Finset ℕ) ∈ pool := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hx), by simp, fun _ => false, ?_⟩
    intro c hc hd
    exact (hn (Finset.mem_image.mpr ⟨c,hc,Finset.mem_singleton.mp hd⟩)).elim
  obtain ⟨D,hD,hmax⟩ := pool.exists_max_image Finset.card ⟨_,start⟩
  obtain ⟨hDV,hxD,A,hA⟩ := Finset.mem_filter.mp hD
  have closed (c) (hc : c ∈ M) (l) (hl : l ∈ K c) (hd : l / 2 ∈ D) : r c ∈ D := by
    by_contra hnD
    obtain ⟨t,ht,het⟩ := hr.2 c hc
    let B : Asn := Function.update A (r c) ((!(valB A l)) != (t % 2 == 1))
    have keep (u : ℕ) (huD : u / 2 ∈ D) : valB B u = valB A u := by
      have ne : u / 2 ≠ r c := fun e => hnD (e ▸ huD)
      simp [valB,B,Function.update_of_ne ne]
    have opposite : valB B t = !(valB A l) := by simp [valB, B, het]
    have hp : insert (r c) D ∈ pool := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset (sub (Finset.mem_image_of_mem r hc)) (Finset.mem_powerset.mp hDV)), Finset.mem_insert_of_mem hxD, B, ?_⟩
      intro d hdM hrd
      rcases Finset.mem_insert.mp hrd with he | hold
      · have eq := hr.1 (show d ∈ M from hdM) (show c ∈ M from hc) he
        subst d
        exact ⟨l,hl,Finset.mem_insert_of_mem hd,t,ht,by simp [het],by simp [keep l hd,opposite]⟩
      · obtain ⟨a,ha,haD,b,hb,hbD,ne⟩ := hA d hdM hold
        exact ⟨a,ha,Finset.mem_insert_of_mem haD,b,hb,Finset.mem_insert_of_mem hbD,by simpa only [keep a haD,keep b hbD] using ne⟩
    have hle := hmax _ hp
    rw [Finset.card_insert_of_notMem hnD] at hle
    omega
  obtain ⟨c,hc,t,ht,he⟩ := mem_vars.mp hx
  obtain ⟨B,hB⟩ := hm c hc
  apply hu
  refine ⟨fun v => if v ∈ D then A v else B v, ?_⟩
  intro d hd
  by_cases rd : r d ∈ D
  · obtain ⟨a,ha,haD,b,hb,hbD,ne⟩ := hA d hd rd
    exact ⟨a,ha,b,hb,by simpa [valB,haD,hbD] using ne⟩
  · have out (a) (ha : a ∈ K d) : a / 2 ∉ D := fun hin => rd (closed d hd a ha hin)
    have dc : d ≠ c := by
      rintro rfl
      exact out t ht (he ▸ hxD)
    obtain ⟨a,ha,b,hb,ne⟩ := hB d hd dc
    exact ⟨a,ha,b,hb,by simpa [valB,out a ha,out b hb] using ne⟩

private abbrev node (T : List (List ℕ)) (i : ℕ) := T.getD i []
private abbrev fld (T : List (List ℕ)) (i k : ℕ) := (node T i).getD k 0
private abbrev tag (T : List (List ℕ)) (i : ℕ) := fld T i 0
private abbrev ebit (T : List (List ℕ)) (i : ℕ) := fld T i 1 == 1
private abbrev child (T : List (List ℕ)) (i : ℕ) (b : Bool) :=
  if b then fld T i 2 else fld T i 1
private def Edge (T : List (List ℕ)) (i j : ℕ) :=
  i < T.length ∧ (node T i).length = 3 ∧ (j = fld T i 1 ∨ j = fld T i 2)
private abbrev Down (T : List (List ℕ)) := Relation.ReflTransGen (Edge T)
private def Ordered (T : List (List ℕ)) :=
  (∀ i j, Edge T i j → i < j ∧ j < T.length) ∧
  (∀ i j k, Edge T i k → Edge T j k → i = j)
private theorem down_le {T} (ht : Ordered T) {i j} (h : Down T i j) : i ≤ j := by
  induction h with
  | refl => rfl
  | tail _ e ih => exact ih.trans (ht.1 _ _ e).1.le
private theorem separate {T} (ht : Ordered T) {i a b} (ea : Edge T i a) (eb : Edge T i b)
    (ne : a ≠ b) {k} (ha : Down T a k) : ¬ Down T b k := by
  induction ha with
  | refl =>
    intro hb
    rcases hb.cases_tail with he | ⟨p,hp,ep⟩
    · exact ne he
    · have := ht.2 _ _ _ ea ep
      have := down_le ht hp
      have := (ht.1 _ _ eb).1
      omega
  | tail hp ep ih =>
    intro hb
    rcases hb.cases_tail with rfl | ⟨q,hq,eq⟩
    · have := ht.2 _ _ _ eb ep
      have := down_le ht hp
      have := (ht.1 _ _ ea).1
      omega
    · exact ih (ht.2 _ _ _ eq ep ▸ hq)

private def Ag (P : Finset ℕ) (b A : Asn) := ∀ j ∈ P, A j = b j
private def Cover (T Cl : List (List ℕ)) (i : ℕ) (P : Finset ℕ) (b : Asn)
    (S : Finset ℕ) (K : Form) :=
  S.Nonempty ∧
  (∀ c ∈ S, Down T i c ∧ c < T.length ∧ (node T c).length = 2 ∧ tag T c < Cl.length ∧
    (K c).map (rename (tag T)) = node Cl (tag T c)) ∧
  (∀ A, Ag P b A → ∃ c ∈ S, Mono (K c) A (ebit T c)) ∧
  (∀ o ∈ S, ∃ r, Match K (S.erase o) r ∧ ∀ c ∈ S.erase o, Down T i (r c))
private theorem upCover {T Cl i j P b S K} (e : Edge T i j) (h : Cover T Cl j P b S K) :
    Cover T Cl i P b S K := by
  obtain ⟨hne,hl,hm,hr⟩ := h
  refine ⟨hne,fun c hc => ⟨(hl c hc).1.head e,(hl c hc).2⟩,hm,?_⟩
  intro o ho
  obtain ⟨r,hr,hd⟩ := hr o ho
  exact ⟨r,hr,fun c hc => (hd c hc).head e⟩

private theorem mergeMatch {T : List (List ℕ)} {i a b : ℕ} (ht : Ordered T)
    (ea : Edge T i a) (eb : Edge T i b) (ne : a ≠ b)
    {L R : Finset ℕ} {K : Form} 
    (left : ∀ o ∈ L, ∃ r, Match K (L.erase o) r ∧ ∀ c ∈ L.erase o, Down T a (r c))
    (right : ∀ o ∈ R, ∃ r, Match K (R.erase o) r ∧ ∀ c ∈ R.erase o, Down T b (r c))
    {w} (hw : w ∈ R) (hwv : Has (K w) i) {o} (ho : o ∈ L) :
    ∃ r, Match K ((L ∪ R).erase o) r ∧ ∀ c ∈ (L ∪ R).erase o, Down T i (r c) := by
  classical
  obtain ⟨f,hf,df⟩ := left o ho
  obtain ⟨g,hg,dg⟩ := right w hw
  let r (c : ℕ) := if c ∈ L then f c else if c = w then i else g c
  have specs (c) (hc : c ∈ (L ∪ R).erase o) :
      (c ∈ L.erase o ∧ r c = f c) ∨ (c = w ∧ r c = i) ∨ (c ∈ R.erase w ∧ r c = g c) := by
    obtain ⟨co,cu⟩ := Finset.mem_erase.mp hc
    by_cases h : c ∈ L
    · exact Or.inl ⟨Finset.mem_erase.mpr ⟨co,h⟩,by simp [r,h]⟩
    · by_cases e : c = w
      · subst c
        exact Or.inr (Or.inl ⟨rfl,by simp [r,h]⟩)
      · exact Or.inr (Or.inr ⟨Finset.mem_erase.mpr ⟨e,(Finset.mem_union.mp cu).resolve_left h⟩,by simp [r,h,e]⟩)
  have fi (c) (hc : c ∈ L.erase o) : i < f c := (ht.1 _ _ ea).1.trans_le (down_le ht (df c hc))
  have gi (c) (hc : c ∈ R.erase w) : i < g c := (ht.1 _ _ eb).1.trans_le (down_le ht (dg c hc))
  have fg (c d) (hc : c ∈ L.erase o) (hd : d ∈ R.erase w) : f c ≠ g d := by
    intro eq
    exact separate ht ea eb ne (df c hc) (eq ▸ dg d hd)
  refine ⟨r,⟨?_,?_⟩,?_⟩
  · intro c hc d hd he
    rcases specs c hc with ⟨h1,e1⟩ | ⟨h1,e1⟩ | ⟨h1,e1⟩ <;>
      rcases specs d hd with ⟨h2,e2⟩ | ⟨h2,e2⟩ | ⟨h2,e2⟩ <;> rw [e1,e2] at he
    · exact hf.1 h1 h2 he
    · exact ((fi _ h1).ne' he).elim
    · exact (fg _ _ h1 h2 he).elim
    · exact ((fi _ h2).ne he).elim
    · exact h1.trans h2.symm
    · exact ((gi _ h2).ne he).elim
    · exact (fg _ _ h2 h1 he.symm).elim
    · exact ((gi _ h1).ne' he).elim
    · exact hg.1 h1 h2 he
  · intro c hc
    rcases specs c hc with ⟨h,e⟩ | ⟨h,e⟩ | ⟨h,e⟩ <;> rw [e]
    · exact hf.2 c h
    · exact h ▸ hwv
    · exact hg.2 c h
  · intro c hc
    rcases specs c hc with ⟨h,e⟩ | ⟨_,e⟩ | ⟨h,e⟩ <;> rw [e]
    · exact (df c h).head ea
    · exact (dg c h).head eb

private theorem agStep {P : Finset ℕ} {b A : Asn} {i : ℕ} {z : Bool} (h : Ag P b A)
    (hz : A i = z) : Ag (insert i P) (Function.update b i z) A := by
  intro j hj
  by_cases e : j = i
  · subst j
    simpa using hz
  · simpa [Function.update_of_ne e] using h j ((Finset.mem_insert.mp hj).resolve_left e)

private theorem dropSide {T Cl i j P b S K z} (edge : Edge T i j) (fresh : i ∉ P)
    (h : Cover T Cl j (insert i P) (Function.update b i z) S K)
    (unusedAt : ¬ ∃ c ∈ S, Has (K c) i) : Cover T Cl i P b S K := by
  obtain ⟨hn,hl,ha,hr⟩ := upCover edge h
  refine ⟨hn,hl,?_,hr⟩
  intro A hA
  let B := Function.update A i z
  have hp : Ag P b B := by
    intro j hj
    have ne : j ≠ i := fun e => fresh (e ▸ hj)
    simpa [B,Function.update_of_ne ne] using hA j hj
  obtain ⟨c,hc,hm⟩ := ha B (agStep hp (by simp [B]))
  refine ⟨c,hc,fun l hl => ?_⟩
  have ne : l / 2 ≠ i := fun e => unusedAt ⟨c,hc,l,hl,e⟩
  simpa [valB,B,Function.update_of_ne ne] using hm l hl

private theorem match_congr {S : Finset ℕ} {K F : Form} (h : ∀ c ∈ S, K c = F c)
    {o : ℕ} {r : ℕ → ℕ} (hm : Match K (S.erase o) r) : Match F (S.erase o) r :=
  ⟨hm.1, fun c hc => h c (Finset.mem_of_mem_erase hc) ▸ hm.2 c hc⟩

private theorem branch {T Cl i a d P b L R K J} (ht : Ordered T)
    (ea : Edge T i a) (ed : Edge T i d) (ne : a ≠ d) (fresh : i ∉ P)
    (hl : Cover T Cl a (insert i P) (Function.update b i false) L K)
    (hr : Cover T Cl d (insert i P) (Function.update b i true) R J) :
    ∃ S F, Cover T Cl i P b S F := by
  classical
  by_cases el : ∃ c ∈ L, Has (K c) i
  swap
  · exact ⟨L,K,dropSide ea fresh hl el⟩
  by_cases er : ∃ c ∈ R, Has (J c) i
  swap
  · exact ⟨R,J,dropSide ed fresh hr er⟩
  obtain ⟨u,hu,uv⟩ := el
  obtain ⟨v,hv,vv⟩ := er
  let F c := if c ∈ L then K c else J c
  have fl (c) (hc : c ∈ L) : F c = K c := by simp [F,hc]
  have fr (c) (hc : c ∈ R) : F c = J c := by
    have hn : c ∉ L := fun h => separate ht ea ed ne (hl.2.1 c h).1 (hr.2.1 c hc).1
    simp [F,hn]
  refine ⟨L ∪ R,F,hl.1.mono Finset.subset_union_left,?_,?_,?_⟩
  · intro c hc
    rcases Finset.mem_union.mp hc with h | h
    · rw [fl c h]
      exact ⟨(hl.2.1 c h).1.head ea,(hl.2.1 c h).2⟩
    · rw [fr c h]
      exact ⟨(hr.2.1 c h).1.head ed,(hr.2.1 c h).2⟩
  · intro A hA
    cases he : A i with
    | false =>
      obtain ⟨c,hc,h⟩ := hl.2.2.1 A (agStep hA he)
      exact ⟨c,Finset.mem_union_left _ hc,fl c hc ▸ h⟩
    | true =>
      obtain ⟨c,hc,h⟩ := hr.2.2.1 A (agStep hA he)
      exact ⟨c,Finset.mem_union_right _ hc,fr c hc ▸ h⟩
  · have lm (o) (ho : o ∈ L) := hl.2.2.2 o ho
    have rm (o) (ho : o ∈ R) := hr.2.2.2 o ho
    have ml (o) (ho : o ∈ L) : ∃ r, Match F (L.erase o) r ∧ ∀ c ∈ L.erase o, Down T a (r c) := by
      obtain ⟨r,h,hd⟩ := lm o ho
      exact ⟨r,match_congr (fun c hc => (fl c hc).symm) h,hd⟩
    have mr (o) (ho : o ∈ R) : ∃ r, Match F (R.erase o) r ∧ ∀ c ∈ R.erase o, Down T d (r c) := by
      obtain ⟨r,h,hd⟩ := rm o ho
      exact ⟨r,match_congr (fun c hc => (fr c hc).symm) h,hd⟩
    intro o ho
    rcases Finset.mem_union.mp ho with h | h
    · exact mergeMatch ht ea ed ne ml mr hv (fr v hv ▸ vv) h
    · rw [Finset.union_comm]
      exact mergeMatch ht ed ea ne.symm mr ml hu (fl u hu ▸ uv) h

private def Shape (T : List (List ℕ)) := ∀ i, i < T.length → (node T i).length = 2 ∨
  ((node T i).length = 3 ∧ i < fld T i 1 ∧ fld T i 1 < fld T i 2 ∧ fld T i 2 < T.length)
private def Arr (T : List (List ℕ)) (A : Asn) (i : ℕ) :=
  ∀ R : ℕ → Prop, R 0 → (∀ j, R j → (node T j).length = 3 → R (child T j (A (tag T j)))) → R i
private def Finds (T Cl : List (List ℕ)) :=
  ∀ A i, i < T.length → (node T i).length = 2 → Arr T A i →
    tag T i < Cl.length ∧ Mono (node Cl (tag T i)) A (ebit T i)
private def Fits (T : List (List ℕ)) (P : Finset ℕ) (b B : Asn) :=
  ∀ j ∈ P, B (tag T j) = b j
private def ContextAt (T : List (List ℕ)) (i : ℕ) (P : Finset ℕ) (b : Asn) :=
  (∀ j ∈ P, j < i) ∧ (∃ B, Fits T P b B) ∧ (∀ B, Fits T P b B → Arr T B i)

private theorem arrStep {T A i z} (h : Arr T A i) (h3 : (node T i).length = 3)
    (hz : A (tag T i) = z) : Arr T A (child T i z) := by
  intro R h0 hs
  exact hz ▸ hs i (h R h0 hs) h3

private theorem sides {T : List (List ℕ)} {i : ℕ} (hi : i < T.length) (h3 : (node T i).length = 3)
    (z : Bool) : Edge T i (child T i z) := by
  refine ⟨hi,h3,?_⟩
  cases z <;> simp [child]

private theorem addQuery {T i P b} (ht : Ordered T) (hi : i < T.length) (ctx : ContextAt T i P b)
    (h3 : (node T i).length = 3) (hn : ¬ ∃ j ∈ P, tag T j = tag T i) (z : Bool) :
    ContextAt T (child T i z) (insert i P) (Function.update b i z) := by
  have lt := (ht.1 _ _ (sides hi h3 z)).1
  obtain ⟨before,⟨B,hB⟩,reach⟩ := ctx
  have neq (j) (hj : j ∈ P) : j ≠ i := (before j hj).ne
  have nt (j) (hj : j ∈ P) : tag T j ≠ tag T i := fun e => hn ⟨j,hj,e⟩
  refine ⟨?_,⟨Function.update B (tag T i) z,?_⟩,?_⟩
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl | h
    · exact lt
    · exact (before j h).trans lt
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl | h
    · simp
    · simpa only [Function.update_of_ne (nt j h),Function.update_of_ne (neq j h)] using hB j h
  · intro A hA
    have hp : Fits T P b A := by
      intro j hj
      simpa [Function.update_of_ne (neq j hj)] using hA j (Finset.mem_insert_of_mem hj)
    exact arrStep (reach A hp) h3 (by simpa using hA i (Finset.mem_insert_self ..))

private theorem leafInfo {T Cl i P b} (finds : Finds T Cl) (hi : i < T.length)
    (h2 : (node T i).length = 2) (ctx : ContextAt T i P b) :
    tag T i < Cl.length ∧
    ∀ l ∈ node Cl (tag T i), ∃ j ∈ P, tag T j = l / 2 ∧ (b j != (l % 2 == 1)) = ebit T i := by
  obtain ⟨_,⟨B,hB⟩,reach⟩ := ctx
  have cert := finds B i hi h2 (reach B hB)
  refine ⟨cert.1,?_⟩
  intro l hl
  have yes := cert.2 l hl
  by_cases he : ∃ j ∈ P, tag T j = l / 2
  · obtain ⟨j,hj,eq⟩ := he
    exact ⟨j,hj,eq, by simpa only [valB, ← eq, hB j hj] using yes⟩
  · let C := Function.update B (l / 2) (!(B (l / 2)))
    have hC : Fits T P b C := by
      intro j hj
      have ne : tag T j ≠ l / 2 := fun e => he ⟨j,hj,e⟩
      simpa only [C, Function.update_of_ne ne] using hB j hj
    have no := (finds C i hi h2 (reach C hC)).2 l hl
    have eq : valB C l = !(valB B l) := by simp [C,valB,Bool.not_bne]
    rw [eq, yes] at no
    simp at no

private theorem oneLeaf {T Cl i P b} (finds : Finds T Cl) (hi : i < T.length)
    (h2 : (node T i).length = 2) (ctx : ContextAt T i P b) :
    ∃ S K, Cover T Cl i P b S K := by
  classical
  obtain ⟨valid,info⟩ := leafInfo finds hi h2 ctx
  let pick (v : ℕ) := if h : ∃ j ∈ P, tag T j = v then h.choose else 0
  let F := node Cl (tag T i)
  have spec (l) (hl : l ∈ F) : pick (l / 2) ∈ P ∧ tag T (pick (l / 2)) = l / 2 := by
    obtain ⟨j,hj,he,_⟩ := info l hl
    have ex : ∃ j ∈ P, tag T j = l / 2 := ⟨j,hj,he⟩
    unfold pick
    split <;> rename_i h
    · exact h.choose_spec
    · exact (h ex).elim
  let K := F.map (rename pick)
  have back : K.map (rename (tag T)) = F := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id F]
    apply List.map_congr_left
    intro l hl
    change 2 * tag T (rename pick l / 2) + rename pick l % 2 = l
    rw [var_ren,sign_ren,(spec l hl).2]
    omega
  refine ⟨{i},fun _ => K,Finset.singleton_nonempty _,?_,?_,?_⟩
  · intro c hc
    obtain rfl := Finset.mem_singleton.mp hc
    exact ⟨.refl,hi,h2,valid,back⟩
  · intro A hA
    refine ⟨i,Finset.mem_singleton_self _,?_⟩
    intro t ht
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp ht
    obtain ⟨B,hB⟩ := ctx.2.1
    have bv := (finds B i hi h2 (ctx.2.2 B hB)).2 l hl
    have sp := spec l hl
    have hh := hB _ sp.1
    rw [sp.2] at hh
    rw [val_ren]
    simpa only [valB,Function.comp_apply,hA _ sp.1,← hh] using bv
  · intro o ho
    obtain rfl := Finset.mem_singleton.mp ho
    refine ⟨id,⟨fun _ _ _ _ h => h,?_⟩,?_⟩ <;> simp

private theorem build {T Cl : List (List ℕ)} (ht : Ordered T) (shape : Shape T) (finds : Finds T Cl)
    (i : ℕ) (hi : i < T.length) (P : Finset ℕ) (b : Asn) (ctx : ContextAt T i P b) :
    ∃ S K, Cover T Cl i P b S K := by
  rcases shape i hi with h2 | ⟨h3,_,hlt,_⟩
  · exact oneLeaf finds hi h2 ctx
  have ed (z : Bool) := sides hi h3 z
  have inc (z : Bool) := ht.1 _ _ (ed z)
  by_cases repeated : ∃ j ∈ P, tag T j = tag T i
  · obtain ⟨j,hj,eq⟩ := repeated
    let z := b j
    have next : ContextAt T (child T i z) P b :=
      ⟨fun k hk => (ctx.1 k hk).trans (inc z).1,ctx.2.1,fun A hA =>
        arrStep (ctx.2.2 A hA) h3 (eq ▸ hA j hj)⟩
    obtain ⟨S,K,h⟩ := build ht shape finds _ (inc z).2 P b next
    exact ⟨S,K,upCover (ed z) h⟩
  · have side (z : Bool) : ∃ S K, Cover T Cl (child T i z) (insert i P) (Function.update b i z) S K :=
      build ht shape finds _ (inc z).2 _ _ (addQuery ht hi ctx h3 repeated z)
    obtain ⟨L,K,hl⟩ := side false
    obtain ⟨R,J,hr⟩ := side true
    exact branch ht (ed false) (ed true) hlt.ne (fun h => (ctx.1 i h).false) hl hr
termination_by T.length - i
decreasing_by all_goals apply Nat.sub_lt_sub_left <;> first | exact (inc _).1 | exact hi

private theorem anchorMatch {T Cl : List (List ℕ)} {i : ℕ} {b : Asn} {S : Finset ℕ} {K : Form}
    (ht : Ordered T) (hi : 0 < i) (h : Cover T Cl i {0} b S K)
    (positive : ∀ c, c < Cl.length → 0 < (node Cl c).length)
    (hm : ∀ c ∈ S, ∃ A, ∀ d ∈ S, d ≠ c → Mix (K d) A) : ∃ r, Match K S r := by
  classical
  have uses : ∃ c ∈ S, Has (K c) 0 := by
    by_contra no
    obtain ⟨o,ho⟩ := h.1
    obtain ⟨A,hA⟩ := hm o ho
    obtain ⟨_,_,_,hd,back⟩ := h.2.1 o ho
    have len := positive _ hd
    rw [← back,List.length_map] at len
    let t := (K o)[0]'len
    have htmem : t ∈ K o := List.getElem_mem len
    have poss : ∃ B : Asn, valB B t ≠ ebit T o ∧ ∀ d ∈ S, d ≠ o → Mix (K d) B := by
      by_cases eq : valB A t = ebit T o
      · refine ⟨fun v => !(A v),?_,fun d hd hn => mix_flip (hA d hd hn)⟩
        rw [val_flip, eq]
        exact Bool.not_ne_self _
      · exact ⟨A,eq,hA⟩
    obtain ⟨B,bt,hB⟩ := poss
    let C := Function.update B 0 (b 0)
    have ag : Ag {0} b C := by
      intro j hj
      obtain rfl := Finset.mem_singleton.mp hj
      simp [C]
    obtain ⟨d,hd,mono⟩ := h.2.2.1 C ag
    have orig : Mono (K d) B (ebit T d) := by
      intro l hl
      have ne : l / 2 ≠ 0 := fun e => no ⟨d,hd,l,hl,e⟩
      simpa only [valB,C,Function.update_of_ne ne] using mono l hl
    by_cases eq : d = o
    · subst d
      exact bt (orig t htmem)
    · exact mono_no orig (hB d hd eq)
  obtain ⟨o,ho,occ⟩ := uses
  obtain ⟨r,hr,dr⟩ := h.2.2.2 o ho
  have pos (c) (hc : c ∈ S.erase o) : r c ≠ 0 := (hi.trans_le (down_le ht (dr c hc))).ne'
  let f (c : ℕ) := if c = o then 0 else r c
  refine ⟨f,?_,?_⟩
  · intro x hx y hy eq
    by_cases ex : x = o <;> by_cases ey : y = o
    · exact ex.trans ey.symm
    · exact ((pos y (Finset.mem_erase.mpr ⟨ey,hy⟩)) (by simpa [f,ex,ey] using eq.symm)).elim
    · exact ((pos x (Finset.mem_erase.mpr ⟨ex,hx⟩)) (by simpa [f,ex,ey] using eq)).elim
    · exact hr.1 (Finset.mem_erase.mpr ⟨ex,hx⟩) (Finset.mem_erase.mpr ⟨ey,hy⟩) (by simpa [f,ex,ey] using eq)
  · intro c hc
    by_cases ec : c = o
    · subst c
      simpa [f] using occ
    · simpa [f,ec] using hr.2 c (Finset.mem_erase.mpr ⟨ec,hc⟩)

private theorem core {T Cl : List (List ℕ)} {i : ℕ} {b : Asn} {S : Finset ℕ} {K : Form}
    (ht : Ordered T) (hi : 0 < i) (h : Cover T Cl i {0} b S K)
    (positive : ∀ c, c < Cl.length → 0 < (node Cl c).length) :
    ∃ M ⊆ S, Uns K M ∧ (∀ c ∈ M, ∃ A, ∀ d ∈ M, d ≠ c → Mix (K d) A) ∧ (Vars K M).card = M.card := by
  classical
  have uns : Uns K S := by
    rintro ⟨A,hA⟩
    have contra (B : Asn) (hb : B 0 = b 0) (hB : ∀ c ∈ S, Mix (K c) B) : False := by
      have ag : Ag {0} b B := fun j hj => Finset.mem_singleton.mp hj ▸ hb
      obtain ⟨c,hc,mono⟩ := h.2.2.1 B ag
      exact mono_no mono (hB c hc)
    by_cases eq : A 0 = b 0
    · exact contra A eq hA
    · apply contra (fun v => !(A v)) _ (fun c hc => mix_flip (hA c hc))
      cases he : A 0 <;> cases hj : b 0 <;> simp_all
  obtain ⟨M,sub,hu,hm⟩ := minCore K S uns
  refine ⟨M,sub,hu,hm,?_⟩
  suffices ∃ r, Match K M r by
    obtain ⟨r,hr⟩ := this
    exact square K M r hr hu hm
  by_cases eq : M = S
  · subst M
    exact anchorMatch ht hi h positive hm
  · obtain ⟨o,ho,hn⟩ : ∃ o ∈ S, o ∉ M := by
      by_contra! no
      exact eq (Finset.Subset.antisymm sub no)
    obtain ⟨r,hr,_⟩ := h.2.2.2 o ho
    have ss : M ⊆ S.erase o := fun c hc => Finset.mem_erase.mpr ⟨fun e => hn (e ▸ hc),sub hc⟩
    exact ⟨r,hr.1.mono ss,fun c hc => hr.2 c (ss hc)⟩

private def leaves (T : List (List ℕ)) := (Finset.range T.length).filter fun i => (node T i).length = 2

private theorem small {T Cl : List (List ℕ)} (ht : Ordered T) (shape : Shape T) (root : 0 < T.length)
    (finds : Finds T Cl) (positive : ∀ c, c < Cl.length → 0 < (node Cl c).length) :
    ∃ (M : Finset ℕ) (K : Form), Uns K M ∧ (∀ c ∈ M, ∃ A, ∀ d ∈ M, d ≠ c → Mix (K d) A) ∧
      (Vars K M).card = M.card ∧
      (∀ c ∈ M, tag T c < Cl.length ∧ (K c).map (rename (tag T)) = node Cl (tag T c)) ∧
      2 * M.card ≤ (leaves T).card := by
  classical
  let b : Asn := fun _ => false
  have ctx : ContextAt T 0 ∅ b :=
    ⟨by simp,⟨b,by simp [Fits]⟩,fun _ _ _ h0 _ => h0⟩
  rcases shape 0 root with h2 | ⟨h3,_,lt,_⟩
  · obtain ⟨hd,info⟩ := leafInfo finds root h2 ctx
    have pos := positive _ hd
    obtain ⟨j,hj,_⟩ := info _ (List.getElem_mem (l := node Cl (tag T 0)) pos)
    exact (Finset.notMem_empty j hj).elim
  have ed (z : Bool) := sides root h3 z
  have side (z : Bool) : ∃ S K, Cover T Cl (child T 0 z) {0} (Function.update b 0 z) S K := by
    have ctx' := addQuery ht root ctx h3 (by simp) z
    exact build ht shape finds _ (ht.1 _ _ (ed z)).2 _ _ ctx'
  obtain ⟨L,K,hl⟩ := side false
  obtain ⟨R,J,hr⟩ := side true
  have dis : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    intro c hc hd
    exact separate ht (ed false) (ed true) lt.ne (hl.2.1 c hc).1 (hr.2.1 c hd).1
  have incl : L ∪ R ⊆ leaves T := by
    intro c hc
    rcases Finset.mem_union.mp hc with h | h
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hl.2.1 c h).2.1,(hl.2.1 c h).2.2.1⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hr.2.1 c h).2.1,(hr.2.1 c h).2.2.1⟩
  have bound := Finset.card_le_card incl
  rw [Finset.card_union_of_disjoint dis] at bound
  have chosen : ∃ (z : Bool) (S : Finset ℕ) (F : Form), Cover T Cl (child T 0 z) {0} (Function.update b 0 z) S F ∧
      2 * S.card ≤ (leaves T).card := by
    by_cases hs : L.card ≤ R.card
    · exact ⟨false,L,K,hl,by omega⟩
    · exact ⟨true,R,J,hr,by omega⟩
  obtain ⟨z,S,F,h,cnt⟩ := chosen
  obtain ⟨M,sub,hu,hm,he⟩ := core ht (ht.1 _ _ (ed z)).1 h positive
  have le := Finset.card_le_card sub
  exact ⟨M,F,hu,hm,he,fun c hc => (h.2.1 c (sub hc)).2.2.2,by omega⟩

private def Idx (F : List (List ℕ)) (A : Asn) (c : ℕ) :=
  ∃ p : ℕ, p < (node F c).length ∧ ∃ q : ℕ, q < (node F c).length ∧
    valB A ((node F c).getD p 0) ≠ valB A ((node F c).getD q 0)
private theorem memD (K : List ℕ) (p : ℕ) (h : p < K.length) : K.getD p 0 ∈ K := by
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h
private theorem findD {K : List ℕ} {l : ℕ} (hl : l ∈ K) : ∃ p < K.length, K.getD p 0 = l := by
  obtain ⟨p,hp,eq⟩ := List.mem_iff_getElem.mp hl
  exact ⟨p,hp,by rwa [List.getD_eq_getElem _ _ hp]⟩
private theorem idx_iff {F A c} : Idx F A c ↔ Mix (node F c) A := by
  constructor
  · rintro ⟨p,hp,q,hq,ne⟩
    exact ⟨_,memD _ _ hp,_,memD _ _ hq,ne⟩
  · rintro ⟨l,hl,t,ht,ne⟩
    obtain ⟨p,hp,ep⟩ := findD hl
    obtain ⟨q,hq,eq⟩ := findD ht
    exact ⟨p,hp,q,hq,by rwa [ep,eq]⟩

private theorem mix_ren {K : List ℕ} {A : Asn} {f : ℕ → ℕ} :
    Mix (K.map (rename f)) A ↔ Mix K (A ∘ f) := by
  constructor
  · rintro ⟨l,hl,t,ht,ne⟩
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hl
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ht
    exact ⟨a,ha,b,hb,by simpa only [val_ren] using ne⟩
  · rintro ⟨a,ha,b,hb,ne⟩
    exact ⟨_,List.mem_map_of_mem ha,_,List.mem_map_of_mem hb,by simpa only [val_ren] using ne⟩

private def ImageLit (f : ℕ → ℕ) (l : ℕ) :=
  2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2
private def Packed (Cl T : List (List ℕ)) := ∃ (C : List (List ℕ)) (f : ℕ → ℕ),
  (((∀ c, c < C.length → ∀ p, p < (node C c).length → (node C c).getD p 0 / 2 < C.length) ∧
   (∀ v, v < C.length → ∃ c < C.length, ∃ p < (node C c).length, (node C c).getD p 0 / 2 = v)) ∧
   (¬ ∃ A : Asn, ∀ c, c < C.length → Idx C A c) ∧
   (∀ c, c < C.length → ∃ A : Asn, ∀ d, d < C.length → d ≠ c → Idx C A d) ∧
   (∀ c, c < C.length → ∃ d < Cl.length, (node C c).map (ImageLit f) = node Cl d)) ∧
  2 * C.length ≤ (leaves T).card

private theorem pack {Cl T : List (List ℕ)} {M : Finset ℕ} {K : Form} (hu : Uns K M)
    (hm : ∀ c ∈ M, ∃ A, ∀ d ∈ M, d ≠ c → Mix (K d) A) (he : (Vars K M).card = M.card)
    (back : ∀ c ∈ M, tag T c < Cl.length ∧ (K c).map (rename (tag T)) = node Cl (tag T c))
    (size : 2 * M.card ≤ (leaves T).card) : Packed Cl T := by
  classical
  let V := Vars K M
  let rows := M.orderIsoOfFin rfl
  let vs := V.orderIsoOfFin he
  let code (v : ℕ) := if h : v ∈ V then ((vs.symm ⟨v,h⟩ : Fin M.card) : ℕ) else 0
  let dec (j : ℕ) := if h : j < M.card then (vs ⟨j,h⟩).1 else 0
  have bound (v) (hv : v ∈ V) : code v < M.card := by
    unfold code
    split
    · exact Fin.isLt _
    · contradiction
  have dc (v) (hv : v ∈ V) : dec (code v) = v := by
    simp only [dec,code,dite_eq_left hv,dite_eq_left (vs.symm ⟨v,hv⟩).isLt,Fin.eta,OrderIso.apply_symm_apply]
  have cd (v) (hv : v < M.card) : code (dec v) = v := by
    simp only [dec,dite_eq_left hv,code,dite_eq_left (vs ⟨v,hv⟩).property,Subtype.coe_eta,OrderIso.symm_apply_apply]
  have dm (v) (hv : v < M.card) : dec v ∈ V := by
    simpa only [dec,dite_eq_left hv] using (vs ⟨v,hv⟩).property
  let C := List.ofFn fun j : Fin M.card => (K (rows j).1).map (rename code)
  have len : C.length = M.card := List.length_ofFn
  have row (j : Fin M.card) : node C j.val = (K (rows j).1).map (rename code) := by
    rw [node,List.getD_eq_getElem _ _ (by rw [len]; exact j.isLt)]
    exact List.getElem_ofFn _
  have occ {d l} (hd : d ∈ M) (hl : l ∈ K d) : l / 2 ∈ V := mem_vars.mpr ⟨d,hd,l,hl,rfl⟩
  let f (v : ℕ) := 2 * tag T (dec v)
  refine ⟨C,f,⟨⟨?_,?_⟩,?_,?_,?_⟩,len ▸ size⟩
  · intro c hc p hp
    let j : Fin M.card := ⟨c,len ▸ hc⟩
    have mem := memD _ p hp
    rw [row j] at mem
    obtain ⟨l,hl,eq⟩ := List.mem_map.mp mem
    rw [row j,← eq,var_ren,len]
    exact bound _ (occ (rows j).property hl)
  · intro v hv
    have hvm : v < M.card := len ▸ hv
    obtain ⟨d,hd,l,hl,eq⟩ := mem_vars.mp (dm v hvm)
    let j := rows.symm ⟨d,hd⟩
    have ej : (rows j).1 = d := by simp [j]
    have mem : rename code l ∈ node C j.val := by
      rw [row j,ej]
      exact List.mem_map_of_mem hl
    obtain ⟨p,hp,ep⟩ := findD mem
    exact ⟨j.val,by rw [len]; exact j.isLt,p,hp,by rw [ep,var_ren,eq,cd v hvm]⟩
  · rintro ⟨A,hA⟩
    apply hu
    refine ⟨A ∘ code,?_⟩
    intro d hd
    let j := rows.symm ⟨d,hd⟩
    have h := idx_iff.mp (hA j.val (by rw [len]; exact j.isLt))
    rw [row j,show (rows j).1 = d by simp [j]] at h
    exact mix_ren.mp h
  · intro c hc
    let j : Fin M.card := ⟨c,len ▸ hc⟩
    obtain ⟨B,hB⟩ := hm (rows j).1 (rows j).property
    refine ⟨B ∘ dec,?_⟩
    intro d hd hn
    let k : Fin M.card := ⟨d,len ▸ hd⟩
    have neq : (rows k).1 ≠ (rows j).1 := by
      intro eq
      exact hn (congrArg Fin.val (rows.injective (Subtype.ext eq)))
    obtain ⟨a,ha,t,ht,ne⟩ := hB _ (rows k).property neq
    apply idx_iff.mpr
    rw [row k]
    apply mix_ren.mpr
    refine ⟨a,ha,t,ht,?_⟩
    simpa only [valB,Function.comp_apply,dc _ (occ (rows k).property ha),dc _ (occ (rows k).property ht)] using ne
  · intro c hc
    let j : Fin M.card := ⟨c,len ▸ hc⟩
    obtain ⟨valid,orig⟩ := back _ (rows j).property
    refine ⟨_,valid,?_⟩
    rw [row j,List.map_map,← orig]
    apply List.map_congr_left
    intro l hl
    change 2 * ((2 * tag T (dec (rename code l / 2))) / 2) +
      ((2 * tag T (dec (rename code l / 2))) % 2 + rename code l % 2) % 2 =
      2 * tag T (l / 2) + l % 2
    rw [var_ren,sign_ren,dc _ (occ (rows j).property hl)]
    omega

private theorem finish {T Cl : List (List ℕ)} (positive : ∀ c, c < Cl.length → 0 < (node Cl c).length)
    (tree : 0 < T.length ∧ Shape T ∧
      ∀ i j : ℕ, i < j → j < T.length → (node T i).length = 3 → (node T j).length = 3 →
        fld T i 1 ≠ fld T j 1 ∧ fld T i 1 ≠ fld T j 2 ∧ fld T i 2 ≠ fld T j 1 ∧ fld T i 2 ≠ fld T j 2)
    (finds : ∀ (A : Asn) i, i < T.length → (node T i).length = 2 → Arr T A i →
      tag T i < Cl.length ∧ ∀ p < (node Cl (tag T i)).length,
        valB A ((node Cl (tag T i)).getD p 0) = ebit T i) : Packed Cl T := by
  have distinct {i j k} (lt : i < j) (ei : Edge T i k) (ej : Edge T j k) : False := by
    obtain ⟨e11,e12,e21,e22⟩ := tree.2.2 i j lt ej.1 ei.2.1 ej.2.1
    rcases ei.2.2 with h | h <;> rcases ej.2.2 with e | e <;> first | exact e11 (h.symm.trans e) | exact e12 (h.symm.trans e) | exact e21 (h.symm.trans e) | exact e22 (h.symm.trans e)
  have ht : Ordered T := by
    constructor
    · intro i j ed
      obtain h | ⟨_,ha,hb,hc⟩ := tree.2.1 i ed.1
      · have := ed.2.1
        omega
      · rcases ed.2.2 with rfl | rfl <;> omega
    · intro i j k ei ej
      rcases lt_trichotomy i j with h | h | h
      · exact (distinct h ei ej).elim
      · exact h
      · exact (distinct h ej ei).elim
  have hf : Finds T Cl := by
    intro A i hi h2 reach
    obtain ⟨valid,h⟩ := finds A i hi h2 reach
    refine ⟨valid,?_⟩
    intro l hl
    obtain ⟨p,hp,eq⟩ := findD hl
    exact eq ▸ h p hp
  obtain ⟨_,_,hu,hm,he,back,size⟩ := small ht tree.2.1 tree.1 hf positive
  exact pack hu hm he back size

end PEqualNP.Outside.L_lib_25825

theorem PEqualNP.Outside.L_lib_25825 : ∀ (Cl T : List (List ℕ)),
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  let minl : List (List ℕ) → Prop := fun F =>
    ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
  let img : (ℕ → ℕ) → ℕ → ℕ := fun f l => 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2
  let onto : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f =>
    ∀ c : ℕ, c < Cp.length → ∃ d : ℕ, d < F.length ∧ (Cp.getD c []).map (img f) = F.getD d []
  let sq : List (List ℕ) → Prop := fun F =>
    (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
    (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)
  let fold : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f => sq Cp ∧ bad Cp ∧ minl Cp ∧ onto Cp F f
  let leafs : ℕ := ((Finset.range T.length).filter (fun i => (T.getD i []).length = 2)).card
  let nx : (ℕ → Bool) → ℕ → ℕ := fun A i =>
    if A ((T.getD i []).getD 0 0) then (T.getD i []).getD 2 0 else (T.getD i []).getD 1 0
  let tree : Prop :=
    0 < T.length ∧
    (∀ i : ℕ, i < T.length → ((T.getD i []).length = 2 ∨ ((T.getD i []).length = 3 ∧ i < (T.getD i []).getD 1 0 ∧
       (T.getD i []).getD 1 0 < (T.getD i []).getD 2 0 ∧ (T.getD i []).getD 2 0 < T.length))) ∧
    (∀ i j : ℕ, i < j → j < T.length → (T.getD i []).length = 3 → (T.getD j []).length = 3 →
       ((T.getD i []).getD 1 0 ≠ (T.getD j []).getD 1 0 ∧ (T.getD i []).getD 1 0 ≠ (T.getD j []).getD 2 0 ∧
        (T.getD i []).getD 2 0 ≠ (T.getD j []).getD 1 0 ∧ (T.getD i []).getD 2 0 ≠ (T.getD j []).getD 2 0))
  let finds : Prop :=
    ∀ (A : ℕ → Bool) (i : ℕ), i < T.length → (T.getD i []).length = 2 →
      (∀ R : ℕ → Prop, R 0 → (∀ j : ℕ, R j → (T.getD j []).length = 3 → R (nx A j)) → R i) →
      ((T.getD i []).getD 0 0 < Cl.length ∧
       ∀ p : ℕ, p < (Cl.getD ((T.getD i []).getD 0 0) []).length →
         (A ((Cl.getD ((T.getD i []).getD 0 0) []).getD p 0 / 2) != ((Cl.getD ((T.getD i []).getD 0 0) []).getD p 0 % 2 == 1)) =
           ((T.getD i []).getD 1 0 == 1))
  (∀ c : ℕ, c < Cl.length → 0 < (Cl.getD c []).length) →
  tree → finds →
  ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ 2 * Cp.length ≤ leafs := by
  intro Cl T naeL bad minl img onto sq fold leafs nx tree finds positive ht hf
  exact PEqualNP.Outside.L_lib_25825.finish positive ht hf
