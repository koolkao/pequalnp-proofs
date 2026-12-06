import PEqualNP.Defs
import Mathlib.Analysis.SpecialFunctions.Exp

namespace PEqualNP.Outside.L_lib_3150_aux

abbrev K := ZMod 3
abbrev Input (n : Nat) := Fin n → Bool
abbrev Mask (n : Nat) := Finset (Fin n)
abbrev Fn (n : Nat) := Input n → K

def sign (b : Bool) : K := if b then -1 else 1
def chi {n} (S : Mask n) (x : Input n) := ∏ i ∈ S, sign (x i)
def sym {n} (S T : Mask n) := S \ T ∪ T \ S
def coeff {n} (f : Fn n) (S : Mask n) := ∑ x, f x * chi S x

theorem chi_empty {n} : chi (∅ : Mask n) = 1 := by ext x; simp [chi]

theorem chi_mul {n} (S T : Mask n) : chi S * chi T = chi (sym S T) := by
  funext x
  have allform (A : Mask n) : chi A x = ∏ i : Fin n, if i ∈ A then sign (x i) else 1 := by
    simp [chi]
  simp only [Pi.mul_apply,allform,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases a : i ∈ S <;> by_cases b : i ∈ T <;> cases h : x i <;> simp [sym,a,b,sign]

theorem sum_chi {n} (S : Mask n) (ne : S.Nonempty) : ∑ x, chi S x = 0 := by
  classical
  obtain ⟨i,hi⟩ := ne
  let flip (x : Input n) := Function.update x i (!(x i))
  have flipi (x) : flip x i = !(x i) := by simp [flip]
  have neg (x) : chi S (flip x) = -chi S x := by
    have e : ∏ j ∈ S.erase i, sign (flip x j) = ∏ j ∈ S.erase i, sign (x j) := by
      apply Finset.prod_congr rfl
      intro j hj
      simp [flip,(Finset.mem_erase.mp hj).1]
    unfold chi
    rw [← Finset.prod_erase_mul _ _ hi, ← Finset.prod_erase_mul S (fun j => sign (x j)) hi,e,flipi]
    cases x i <;> simp [sign]
  apply Finset.sum_involution (fun x _ => flip x)
  · intro x _
    rw [neg,add_neg_cancel]
  · intro x _ _ e
    have h := congrFun e i
    rw [flipi] at h
    cases hx : x i <;> simp [hx] at h
  · simp
  · intro x _
    funext j
    by_cases h : j = i <;> simp [flip,h]

theorem orth {n} {S T : Mask n} (h : S ≠ T) : coeff (chi S) T = 0 := by
  have hn : (sym S T).Nonempty := by
    by_contra! e
    apply h
    ext i
    have := Finset.ext_iff.mp e i
    simp [sym] at this
    tauto
  have e := congrFun (chi_mul S T)
  simpa only [coeff,← e,Pi.mul_apply] using sum_chi (sym S T) hn

def span {n} (A : Finset (Mask n)) : Submodule K (Fn n) :=
  Submodule.span K (chi '' (A : Set (Mask n)))

theorem atom {n} {A : Finset (Mask n)} {S} (h : S ∈ A) : chi S ∈ span A :=
  Submodule.subset_span ⟨S,h,rfl⟩

theorem widen {n} {A B : Finset (Mask n)} (h : A ⊆ B) : span A ≤ span B :=
  Submodule.span_mono (Set.image_mono h)

theorem prod_span {n} {A B : Finset (Mask n)} {f g} (hf : f ∈ span A) (hg : g ∈ span B) :
    f*g ∈ span (Finset.image₂ sym A B) := by
  let M := span (Finset.image₂ sym A B)
  apply Submodule.span_induction₂ (p := fun f g _ _ => f*g ∈ M) _ _ _ _ _ _ _ hf hg
  · rintro _ _ ⟨S,hS,rfl⟩ ⟨T,hT,rfl⟩
    rw [chi_mul]
    exact atom (Finset.mem_image₂.mpr ⟨S,hS,T,hT,rfl⟩)
  · simp
  · simp
  · intro a b z _ _ _ ha hb
    simpa [add_mul] using M.add_mem ha hb
  · intro a b z _ _ _ hb hz
    simpa [mul_add] using M.add_mem hb hz
  · intro c a b _ _ h
    simpa [smul_mul_assoc] using M.smul_mem c h
  · intro c a b _ _ h
    simpa [mul_smul_comm] using M.smul_mem c h

theorem fourier_le {n} {A : Finset (Mask n)} {f : Fn n} (h : f ∈ span A) :
    (Finset.univ.filter (fun S => coeff f S ≠ 0)).card ≤ A.card := by
  apply Finset.card_le_card
  intro T ht
  by_contra hT
  apply (Finset.mem_filter.mp ht).2
  apply Submodule.span_induction (p := fun g _ => coeff g T = 0) _ _ _ _ h
  · rintro _ ⟨S,hS,rfl⟩
    apply orth
    exact fun eq => hT (eq ▸ hS)
  · simp [coeff]
  · intro a b _ _ ha hb
    simpa [coeff,add_mul,Finset.sum_add_distrib] using congrArg₂ (· + ·) ha hb
  · intro c a _ ha
    simpa [coeff,smul_eq_mul,mul_assoc,← Finset.mul_sum] using congrArg (c * ·) ha

theorem affine (f : K → K) (h : Function.Bijective f) :
    ∃ b : Bool, ∀ s, f s = sign b * s + f 0 := by
  have H : ∀ g : K → K, Function.Injective g →
      ∃ b : Bool, ∀ s : K, g s = sign b * s + g 0 := by decide
  exact H f h.injective

theorem quad (f : K → K) : ∃ a b c : K, ∀ s, f s = a + b*s + c*(s*s) := by
  have H : ∀ g : K → K, ∀ s, g s = g 0 + (g 2-g 1)*s + (2*(g 1+g 2-2*g 0))*(s*s) := by decide
  exact ⟨_,_,_,H f⟩

theorem bit_span {n} {A : Finset (Mask n)} (e : ∅ ∈ A) {i : Fin n} (k : {i} ∈ A)
    (c : Bool → K) : (fun x : Input n => c (x i)) ∈ span A := by
  have eq : (fun x : Input n => c (x i)) = (2*(c false+c true)) • chi ∅ +
      (2*(c false-c true)) • chi {i} := by
    funext x
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,chi,Finset.prod_empty,Finset.prod_singleton]
    cases x i <;> simp [sign] <;> ring_nf <;> simp [show (4 : K) = 1 by decide]
  rw [eq]
  exact (span A).add_mem ((span A).smul_mem _ (atom e)) ((span A).smul_mem _ (atom k))

theorem advance {n} (i : Fin n) (next : Bool → K → K) (bij : ∀ b, Function.Bijective (next b))
    {A : Finset (Mask n)} {s : Fn n} (e : ∅ ∈ A) (hs : s ∈ span A) :
    ∃ B : Finset (Mask n), ∅ ∈ B ∧ B.card ≤ A.card+1 ∧
      (fun x => next (x i) (s x)) ∈ span B := by
  classical
  choose d hd using fun b => affine (next b) (bij b)
  by_cases same : d false = d true
  · let B := insert ({i} : Mask n) A
    have ee : ∅ ∈ B := Finset.mem_insert_of_mem e
    refine ⟨B,ee,Finset.card_insert_le ..,?_⟩
    have eq : (fun x => next (x i) (s x)) = sign (d false) • s + (fun x => next (x i) 0) := by
      funext x
      rw [hd]
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      cases x i <;> simp [same]
    rw [eq]
    exact (span B).add_mem ((span B).smul_mem _ (widen (Finset.subset_insert ..) hs))
      (bit_span ee (Finset.mem_insert_self ..) (fun z => next z 0))
  · let C := Finset.image₂ sym ({ {i} } : Finset (Mask n)) A
    let B := insert (∅ : Mask n) C
    have ci : {i} ∈ C := Finset.mem_image₂.mpr ⟨{i},by simp,∅,e,by simp [sym]⟩
    have leC : C.card ≤ A.card := by simpa [C] using Finset.card_image₂_le sym ({ {i} } : Finset (Mask n)) A
    have eq : (fun x => next (x i) (s x)) =
        sign (d false) • (chi {i} * s) + (fun x => next (x i) 0) := by
      funext x
      rw [hd]
      simp only [Pi.add_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul,chi,Finset.prod_singleton]
      cases hx : x i <;> cases ha : d false <;> cases hb : d true <;> simp [sign,ha,hb] at same ⊢
    have eB : ∅ ∈ B := Finset.mem_insert_self ..
    refine ⟨B,eB,(Finset.card_insert_le ..).trans (by omega),?_⟩
    rw [eq]
    exact (span B).add_mem ((span B).smul_mem _ (widen (Finset.subset_insert ..)
      (prod_span (atom (Finset.mem_singleton_self _)) hs)))
      (bit_span eB (Finset.mem_insert_of_mem ci) (fun z => next z 0))

def Cost {n} (f : Fn n) (c : Nat) := ∃ A : Finset (Mask n), A.card ≤ c ∧ f ∈ span A

theorem cost_mono {n} {f : Fn n} {c d} (h : Cost f c) (le : c ≤ d) : Cost f d :=
  h.imp fun _ ⟨b,m⟩ => ⟨b.trans le,m⟩

theorem cost_add {n} {f g : Fn n} {c d} (h : Cost f c) (k : Cost g d) : Cost (f+g) (c+d) := by
  obtain ⟨A,a,p⟩ := h
  obtain ⟨B,b,q⟩ := k
  exact ⟨A ∪ B,(Finset.card_union_le ..).trans (Nat.add_le_add a b),
    (span _).add_mem (widen Finset.subset_union_left p) (widen Finset.subset_union_right q)⟩

theorem cost_mul {n} {f g : Fn n} {c d} (h : Cost f c) (k : Cost g d) : Cost (f*g) (c*d) := by
  obtain ⟨A,a,p⟩ := h
  obtain ⟨B,b,q⟩ := k
  exact ⟨_,(Finset.card_image₂_le ..).trans (Nat.mul_le_mul a b),prod_span p q⟩

theorem cost_scale {n} {f : Fn n} {c} (h : Cost f c) (z : K) : Cost (z • f) c :=
  h.imp fun A ⟨a,b⟩ => ⟨a,(span A).smul_mem _ b⟩

theorem cost_atom {n} (S : Mask n) : Cost (chi S) 1 :=
  ⟨{S},by simp,atom (Finset.mem_singleton_self _)⟩

theorem constant_span {n} {A : Finset (Mask n)} (e : ∅ ∈ A) (a : K) : (fun _ : Input n => a) ∈ span A := by
  have h := (span A).smul_mem a (atom e)
  convert! h using 1
  ext x
  simp [chi]

def bv (b : Bool) : K := if b then 1 else 0

def segment {n} (f : Fn n) (l H : Nat) :=
  ∃ (s : Fn n) (d : K) (M : Mask n) (b : Input n → Bool) (A : Finset (Mask n)),
    ∅ ∈ A ∧ A.card ≤ l+1 ∧ s ∈ span A ∧ Cost (fun x => bv (b x)) H ∧
    ∀ x, f x = s x + bv (b x) * (d * chi M x)

theorem begin_seg {n} (s : K) : segment (fun _ : Input n => s) 0 0 := by
  exact ⟨_,0,∅,fun _ => false,{∅},by simp,by simp,constant_span (Finset.mem_singleton_self _) s,
    ⟨∅,by simp,(span _).zero_mem⟩,fun _ => by simp [bv]⟩

theorem good_seg {n} {f : Fn n} {l H} (sg : segment f l H) (i : Fin n) (g : Bool → K → K)
    (bij : ∀ b, Function.Bijective (g b)) : segment (fun x => g (x i) (f x)) (l+1) H := by
  obtain ⟨s,d,M,b,A,e,a,hs,hb,eq⟩ := sg
  obtain ⟨B,ee,cb,mem⟩ := advance i g bij e hs
  choose z hz using fun b => affine (g b) (bij b)
  have algebra (x) : g (x i) (f x) = g (x i) (s x) + bv (b x)*(d*(sign (z (x i))*chi M x)) := by
    rw [hz (x i) (f x),hz (x i) (s x),eq]
    ring
  by_cases same : z false = z true
  · refine ⟨_,d*sign (z false),M,b,B,ee,by omega,mem,hb,?_⟩
    intro x
    dsimp only
    rw [algebra]
    cases x i <;> simp [same,mul_assoc]
  · refine ⟨_,d*sign (z false),sym {i} M,b,B,ee,by omega,mem,hb,?_⟩
    intro x
    dsimp only
    rw [algebra,← chi_mul]
    change _ = _ + _ * ((d*sign (z false))*(chi {i} x*chi M x))
    simp only [chi,Finset.prod_singleton]
    cases x i <;> cases h1 : z false <;> cases h2 : z true <;> simp [sign,h1,h2] at same ⊢

theorem charge {n} {f : Fn n} {l H} (sg : segment f l H) (accept : K → Bool) :
    Cost (fun x => bv (accept (f x))) ((l+3)*(l+3)+(l+3)*H) := by
  obtain ⟨s,d,M,b,A,e,a,hs,hb,eq⟩ := sg
  obtain ⟨c0,c1,c2,q⟩ := quad (fun j => bv (accept j))
  let δ := d • chi M
  let B := Finset.image₂ sym A A
  have sub : A ⊆ B := fun j hj => Finset.mem_image₂.mpr ⟨∅,e,j,hj,by simp [sym]⟩
  let base := c0 • chi ∅ + c1 • s + c2 • (s*s)
  have bcost : Cost base ((l+3)*(l+3)) :=
    ⟨B,(Finset.card_image₂_le ..).trans (Nat.mul_le_mul (by omega) (by omega)),
      (span B).add_mem ((span B).add_mem ((span B).smul_mem _ (atom (sub e)))
      ((span B).smul_mem _ (widen sub hs))) ((span B).smul_mem _ (prod_span hs hs))⟩
  let gain := c1 • δ + (2*c2) • (δ*s) + (c2*d*d) • (chi (∅ : Mask n))
  have dcost : Cost δ 1 := cost_scale (cost_atom _) d
  have gcost : Cost gain (l+3) := by
    apply cost_mono (cost_add (cost_add (cost_scale dcost _) (cost_scale (cost_mul dcost ⟨A,a,hs⟩) _))
      (cost_scale (cost_atom _) _))
    omega
  have uu : chi M * chi M = 1 := by rw [chi_mul]; simpa [sym] using (chi_empty (n := n))
  have express : (fun x => bv (accept (f x))) = base + gain * (fun x => bv (b x)) := by
    funext x
    have sq : chi M x * chi M x = 1 := congrFun uu x
    rw [q,eq]
    simp only [base,gain,δ,Pi.add_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul,chi_empty,Pi.one_apply]
    cases b x <;> simp [bv]; linear_combination (norm := ring) c2*d*d*sq
  rw [express]
  exact cost_add bcost (cost_mul gcost hb)

theorem reset_seg {n} {f : Fn n} {l H} (sg : segment f l H) (g : K → K)
    (bad : ¬Function.Bijective g) : segment (fun x => g (f x)) 0 ((l+3)*(l+3)+(l+3)*H) := by
  classical
  have small : ∀ q : K → K, ¬ Function.Injective q → ∃ a b : K, ∀ s, q s = a ∨ q s = b := by decide
  obtain ⟨a,b,h⟩ := small g (fun hh => bad (Finite.injective_iff_bijective.mp hh))
  let test (s : K) := decide (g s ≠ a)
  refine ⟨_,b-a,∅,fun x => test (f x),{∅},by simp,by simp,constant_span (Finset.mem_singleton_self _) a,
    charge sg test,?_⟩
  intro x
  rcases h (f x) with ha | hb
  · simp [test,bv,ha]
  · by_cases ha : b = a <;> simp [test,bv,hb,ha,chi]

theorem amort {a H j P t : Nat} (pos : 0 < P) (bound : a ≤ t+3) (h : H ≤ j*P*(t+3)) :
    a*a+a*H ≤ (j+1)*(a*P)*(t+3) := by
  have h1 : a*a ≤ a*P*(t+3) := Nat.mul_le_mul (by simpa using Nat.mul_le_mul_left a pos) bound
  have h2 := Nat.mul_le_mul_left a h
  nlinarith only [h1,h2]

def run {n t} (pos : Fin t → Fin n) (start : K) (next : Fin t → Bool → K → K)
    (L : List (Fin t)) (x : Input n) := L.foldl (fun a j => next j (x (pos j)) a) start

theorem segments {n t} (pos : Fin t → Fin n) (start : K) (g : Fin t → Bool → K → K)
    (bad : Finset (Fin t))
    (how : ∀ j, (∀ b, Function.Bijective (g j b)) ∨
      (j ∈ bad ∧ g j true = g j false ∧ ¬Function.Bijective (g j false)))
    (L : List (Fin t)) (len : L.length ≤ t) :
    ∃ (A : List Nat) (l H : Nat), segment (run pos start g L) l H ∧
      A.length ≤ (L.filter (fun j => decide (j ∈ bad))).length ∧
      A.sum + l ≤ L.length + 3*A.length ∧ l ≤ L.length ∧
      0 < A.prod ∧ H ≤ A.length*A.prod*(t+3) := by
  classical
  have step (L : List (Fin t)) (j : Fin t) : run pos start g (L ++ [j]) =
      fun x => g j (x (pos j)) (run pos start g L x) := by funext x; simp [run,List.foldl_append]
  induction L using List.reverseRecOn with
  | nil => exact ⟨[],0,0,begin_seg start,by simp,by simp,by simp,by simp,by simp⟩
  | append_singleton L j ih =>
    simp only [List.length_append,List.length_singleton] at len ⊢
    obtain ⟨A,l,H,sg,al,sa,ll,pr,bc⟩ := ih (by omega)
    rcases how j with h | ⟨hb,same,ng⟩
    · refine ⟨A,l+1,H,?_,?_,by omega,by omega,pr,bc⟩
      · simpa only [step] using good_seg sg (pos j) (g j) h
      · simp [List.filter_append]
        omega
    · refine ⟨(l+3)::A,0,(l+3)*(l+3)+(l+3)*H,?_,?_,?_,by omega,?_,?_⟩
      · have fixed (b : Bool) : g j b = g j false := by cases b <;> simp [same]
        simpa only [step,fixed] using reset_seg sg (g j false) ng
      · simp [List.filter_append,hb]
        omega
      · simp
        omega
      · exact Nat.mul_pos (by omega) pr
      · exact amort pr (by omega) bc

theorem list_amgm (A : List Nat) (hs : A.sum > 0) :
    A.prod * A.length^A.length ≤ A.sum^A.length := by
  let z : ℝ := (A.length : ℝ)/A.sum
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have est (B : List Nat) : (B.prod : ℝ)*z^B.length ≤ Real.exp ((B.sum : ℝ)*z-B.length) := by
    induction B with
    | nil => simp
    | cons a B ih =>
      simp only [List.prod_cons,List.length_cons,List.sum_cons,Nat.cast_add,Nat.cast_mul,Nat.cast_one,pow_succ]
      have ha := Real.add_one_le_exp ((a : ℝ)*z-1)
      have hb : (a : ℝ)*z ≤ Real.exp ((a : ℝ)*z-1) := by linarith
      have h := mul_le_mul hb ih (by positivity) (Real.exp_pos _).le
      rw [← Real.exp_add] at h
      convert h using 1 <;> ring_nf
  have nz : (A.sum : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hs
  have eq : (A.sum : ℝ)*z = A.length := by dsimp [z]; field_simp
  have h := est A
  rw [eq,sub_self,Real.exp_zero] at h
  dsimp [z] at h
  rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity),one_mul] at h
  exact_mod_cast h

theorem aggregate {t k : Nat} (A : List Nat) (hA : A.length ≤ k+1) (sum : A.sum ≤ t+3*A.length) :
    (A.length*A.prod*(t+3)) * (k+2)^(k+2) ≤ (k+1)*(2*t+3*(k+2))^(k+2) := by
  let pad := k+1-A.length
  let L := (t+3)::(A ++ List.replicate pad 3)
  have length : L.length = k+2 := by simp [L,pad]; omega
  have total : L.sum ≤ 2*t+3*(k+2) := by
    simp [L,pad,List.sum_replicate]
    omega
  have ps : L.sum > 0 := by simp [L]
  have prod : A.prod*(t+3) ≤ L.prod := by
    simp [L,List.prod_replicate]
    have powpos : 0 < 3^pad := by positivity
    nlinarith [Nat.mul_le_mul_left (A.prod*(t+3)) powpos]
  have h := list_amgm L ps
  rw [length] at h
  have h1 := (Nat.mul_le_mul_right ((k+2)^(k+2)) prod).trans (h.trans (Nat.pow_le_pow_left total _))
  simpa only [Nat.mul_assoc] using Nat.mul_le_mul hA h1

theorem fixed_bound {n t k} (pos : Fin t → Fin n) (start : K) (g : Fin t → Bool → K → K)
    (accept : K → Bool) (bad : Finset (Fin t)) (hk : bad.card ≤ k)
    (how : ∀ j, (∀ b, Function.Bijective (g j b)) ∨
      (j ∈ bad ∧ g j true = g j false ∧ ¬Function.Bijective (g j false))) :
    Cost (fun x => bv (accept (run pos start g (List.finRange t) x)))
      (((k+1)*(2*t+3*(k+2))^(k+2))/((k+2)^(k+2))) := by
  classical
  obtain ⟨A,l,H,sg,al,sa,ll,pr,bc⟩ := segments pos start g bad how (List.finRange t) (by simp)
  have hc : ((List.finRange t).filter (fun j => decide (j ∈ bad))).length = bad.card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange t).filter _),List.toFinset_filter]
    simp
  rw [hc] at al
  simp only [List.length_finRange] at sa ll
  apply cost_mono (charge sg accept)
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  have le := amort (a := l+3) pr (by omega) bc
  have agg := aggregate (k := k) (t := t) ((l+3)::A) (by simp; omega) (by simp; omega)
  exact (Nat.mul_le_mul_right _ le).trans agg

theorem cost_sum {n} {ι : Type} (I : Finset ι) (f : ι → Fn n) (c : Nat)
    (h : ∀ i ∈ I, Cost (f i) c) : Cost (∑ i ∈ I, f i) (I.card*c) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨∅,by simp,by simp⟩
  | @insert i s hi ih =>
    have a := h _ (Finset.mem_insert_self ..)
    have b := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    simpa [hi,Nat.add_mul,Nat.add_comm] using cost_add a b

theorem cost_prod {n} {ι : Type} (I : Finset ι) (f : ι → Fn n) (c : Nat)
    (h : ∀ i ∈ I, Cost (f i) c) : Cost (∏ i ∈ I, f i) (c^I.card) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa [chi_empty] using cost_atom (∅ : Mask n)
  | @insert i s hi ih =>
    have a := h _ (Finset.mem_insert_self ..)
    have b := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    simpa [hi,pow_succ,Nat.mul_comm] using cost_mul a b

theorem run_eq {n t} (pos : Fin t → Fin n) (start : K) (g f : Fin t → Bool → K → K)
    (L : List (Fin t)) (x : Input n) (e : ∀ j, g j (x (pos j)) = f j (x (pos j))) :
    run pos start g L x = run pos start f L x := by
  induction L using List.reverseRecOn with
  | nil => rfl
  | append_singleton L j ih =>
    simp only [run,List.foldl_append,List.foldl_cons,List.foldl_nil] at ih ⊢
    rw [e,ih]

open Classical in
theorem full {n t k} (pos : Fin t → Fin n) (start : K) (next : Fin t → Bool → K → K)
    (accept : K → Bool) (bad : Finset (Fin t)) (hk : bad.card ≤ k)
    (outside : ∀ j ∉ bad, ∀ b, Function.Bijective (next j b)) :
    (Finset.univ.filter (fun S : Mask n =>
      coeff (fun x => bv (accept (run pos start next (List.finRange t) x))) S ≠ 0)).card *
        (k+2)^(k+2) ≤ 4^k*(k+1)*(2*t+3*(k+2))^(k+2) := by
  classical
  let C := ((k+1)*(2*t+3*(k+2))^(k+2))/((k+2)^(k+2))
  let J := {j : Fin t // j ∈ bad}
  let W := J → Bool
  let g (w : W) (j : Fin t) (b : Bool) := if h : j ∈ bad then next j (w ⟨j,h⟩) else next j b
  let out (w : W) (x : Input n) := bv (accept (run pos start (g w) (List.finRange t) x))
  have oc (w : W) : Cost (out w) C := by
    apply fixed_bound pos start (g w) accept bad hk
    intro j
    by_cases hj : j ∈ bad
    · by_cases h : Function.Bijective (next j (w ⟨j,hj⟩))
      · exact Or.inl (fun b => by simpa [g,hj] using h)
      · exact Or.inr ⟨hj,by simp [g,hj],by simpa [g,hj] using h⟩
    · exact Or.inl fun b => by simpa [g,hj] using outside j hj b
  let test (w : W) (j : J) (x : Input n) := bv (decide (x (pos j.val) = w j))
  let gate (w : W) := ∏ j : J, test w j
  have gc (w : W) : Cost (gate w) (2^bad.card) := by
    have tc (j : J) : Cost (test w j) 2 := by
      let A : Finset (Mask n) := {∅,{pos j.val}}
      refine ⟨A,(Finset.card_insert_le ..).trans (by simp),?_⟩
      exact bit_span (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        (fun b => bv (decide (b = w j)))
    simpa [gate,J] using cost_prod (Finset.univ : Finset J) (test w) 2 (fun j _ => tc j)
  have valgate (w : W) (x : Input n) : gate w x = if w = (fun j => x (pos j.val)) then 1 else 0 := by
    change (∏ j : J, test w j) x = _
    rw [Finset.prod_apply]
    split_ifs with h
    · subst w
      simp [test,bv]
    · obtain ⟨j,hj⟩ : ∃ j : J, w j ≠ x (pos j.val) := Function.ne_iff.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [test,bv,hj.symm])
  have decomp : (fun x => bv (accept (run pos start next (List.finRange t) x))) =
      ∑ w : W, gate w * out w := by
    funext x
    simp only [Finset.sum_apply,Pi.mul_apply,valgate,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    apply congrArg (fun a => bv (accept a))
    apply run_eq
    intro j
    by_cases h : j ∈ bad <;> simp [g,h]
  have cs := cost_sum (Finset.univ : Finset W) (fun w => gate w * out w) (2^bad.card*C)
    (fun w _ => cost_mul (gc w) (oc w))
  rw [← decomp] at cs
  obtain ⟨A,ac,rep⟩ := cs
  have cardW : (Finset.univ : Finset W).card = 2^bad.card := by simp [W,J]
  rw [cardW] at ac
  have finalle := (fourier_le rep).trans ac
  have power : 2^bad.card * 2^bad.card ≤ 4^k := by
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_right (by decide) hk
  have bnd : C*((k+2)^(k+2)) ≤ (k+1)*(2*t+3*(k+2))^(k+2) := Nat.div_mul_le_self .. 
  calc
    _ ≤ (2^bad.card*(2^bad.card*C))*((k+2)^(k+2)) := Nat.mul_le_mul_right _ finalle
    _ = (2^bad.card*2^bad.card)*(C*((k+2)^(k+2))) := by ring
    _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul power bnd

end PEqualNP.Outside.L_lib_3150_aux

theorem PEqualNP.Outside.L_lib_3150 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n t k : Nat) (pos : Fin t → Fin n) (start : ZMod 3)
  (next : Fin t → Bool → ZMod 3 → ZMod 3) (accept : ZMod 3 → Bool),
  let bad := (Finset.univ : Finset (Fin t)).filter
    (fun j => ∃ z : Bool, ¬ Function.Bijective (next j z))
  let out := fun (x : Fin n → Bool) =>
    accept ((List.finRange t).foldl (fun a j => next j (x (pos j)) a) start)
  let coeff := fun (S : Finset (Fin n)) =>
    ∑ x : Fin n → Bool, (if out x then (1 : ZMod 3) else 0) *
      ∏ i ∈ S, (if x i then (-1 : ZMod 3) else 1)
  let support := (Finset.univ : Finset (Finset (Fin n))).filter (fun S => coeff S ≠ 0)
  let D := k+2
  bad.card ≤ k → support.card * D^D ≤ 4^k*(k+1)*(2*t+3*D)^D := by
  open PEqualNP.Outside.L_lib_3150_aux in
    classical
    dsimp only
    intro n t k pos start next accept bound
    let bad := Finset.univ.filter (fun j : Fin t => ∃ z : Bool, ¬Function.Bijective (next j z))
    have hk : bad.card ≤ k := by convert! bound using 1; congr!
    have outside (j) (hj : j ∉ bad) (b) : Function.Bijective (next j b) := by
      by_contra h
      exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,b,h⟩)
    have h := full pos start next accept bad hk outside
    unfold coeff bv run chi sign at h
    convert! h using 0; congr!
