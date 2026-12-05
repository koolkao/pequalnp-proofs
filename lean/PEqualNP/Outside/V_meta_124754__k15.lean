import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket
namespace PEqualNP.Outside.V_meta_124754__k15_aux
open Nat (land lor xor beq ble shiftRight)
lemma ac:(false=true)=False:=Bool.false_eq_true
lemma ad(a b:Bool):((a||b)=true)=(a=true∨b=true):=Bool.or_eq_true a b
lemma ae{a b:Bool}:((a&&b)=true)↔(a=true∧b=true):=Bool.and_eq_true_iff
lemma af(a b:Bool):((a&&b)=true)=(a=true∧b=true):=Bool.and_eq_true a b
lemma ag:(!true)=false:=rfl
lemma ah:(!false)=true:=rfl
lemma ai(b:Bool):(true&&b)=b:=Bool.true_and b
lemma aj(b:Bool):(false&&b)=false:=Bool.false_and b
lemma ak(b:Bool):(true||b)=true:=Bool.true_or b
lemma al(b:Bool):(false||b)=b:=Bool.false_or b
lemma an(b:Bool):(b&&true)=b:=Bool.and_true b
lemma ao{α:Type*}{l1 l2:List α}{p:α→Bool}:(l1++l2).any p=(l1.any p||l2.any p):=List.any_append
lemma ap(x y i:ℕ):(x&&&y).testBit i=(x.testBit i&&y.testBit i):=Nat.testBit_and x y i
lemma aq(x y i:ℕ):(x|||y).testBit i=(x.testBit i||y.testBit i):=Nat.testBit_or x y i
lemma ar{x y:ℕ}(h:∀i,x.testBit i=y.testBit i):x=y:=Nat.eq_of_testBit_eq h
lemma au(n i:ℕ):(2^n-1).testBit i=decide (i<n):=Nat.testBit_two_pow_sub_one n i
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α->α->Finset α) (uop:α->Finset α) (goal:α)
def j3:ℕ->ℕ->Finset α->Prop
 | 0,_,av=>goal ∈ av
 | k+1,nu,av=>j3 k nu av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,j3 k nu (insert z av)) \/
   (0 < nu/\∃ a ∈ av,∃ z ∈ uop a,j3 k (nu - 1) (insert z av))
def k8:ℕ->ℕ->Finset α->Finset α->Prop
 | 0,_,av0,av=>av ⊆ av0
 | u+1,un,av0,av=>k8 u un av0 av \/
   (∃ a ∈ av0,∃ b ∈ av0,a≠b/\∃ z ∈ bop a b,k8 u un (insert z av0) av) \/
   (0 < un/\∃ a ∈ av0,∃ z ∈ uop a,k8 u (un - 1) (insert z av0) av)
def Cj (isU:Bool) (A:Finset α) (z:α):Prop :=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def p9 (isU:Bool) (s:Finset α) (z:α) (s':Finset α):Prop :=
 ∃ A e:Finset α,Cj bop uop isU A z/\z ∉ s/\s=A ∪ e/\s'=insert z e
def i1:ℕ->List α->Finset α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (p9 bop uop false s z s'/\i1 nu zs s') \/
   (0 < nu/\p9 bop uop true s z s'/\i1 (nu - 1) zs s')
variable {bop uop goal}
theorem A0 {k nu1 nu2:ℕ} {av:Finset α} (h:j3 bop uop goal k nu1 av) (e:nu1 <= nu2) :
  j3 bop uop goal k nu2 av:=by
 induction k generalizing nu1 nu2 av with
 | zero=>exact h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,f,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip e)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,f,z,hz,ih tail e⟩)
  . exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
theorem J3 {k n nu1 nu2:ℕ} {av:Finset α} (h:j3 bop uop goal k nu1 av)
  (f:k <= n) (e:nu1 <= nu2):j3 bop uop goal n nu2 av:=by
 have h1:j3 bop uop goal k nu2 av:=A0 h e
 induction f with
 | refl=>exact h1
 | step _ ih=>exact Or.inl ih
theorem B6 {k nu:ℕ} {av1 av2:Finset α} (h:j3 bop uop goal k nu av1) (e:av1 ⊆ av2) :
  j3 bop uop goal k nu av2:=by
 induction k generalizing nu av1 av2 with
 | zero=>exact e h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,i,z,hz,tail⟩ | ⟨f,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip e)
  . exact Or.inr (Or.inl ⟨a,e ha,b,e hb,i,z,hz,ih tail (Finset.insert_subset_insert z e)⟩)
  . exact Or.inr (Or.inr ⟨f,a,e ha,z,hz,ih tail (Finset.insert_subset_insert z e)⟩)
theorem P3 {u un:ℕ} {av0 av1 av2:Finset α}
  (h:k8 bop uop u un av0 av1) (e:av2 ⊆ av1):k8 bop uop u un av0 av2:=by
 induction u generalizing un av0 with
 | zero=>exact e.trans h
 | succ u ih =>
  rcases h with skip | ⟨a,ha,b,hb,i,z,hz,tail⟩ | ⟨f,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,i,z,hz,ih tail⟩)
  . exact Or.inr (Or.inr ⟨f,a,ha,z,hz,ih tail⟩)
theorem Bh {u un m mn:ℕ} {av0 av:Finset α}
  (hr:k8 bop uop u un av0 av) (hb:j3 bop uop goal m mn av) :
  j3 bop uop goal (u+m) (un+mn) av0:=by
 induction u generalizing un av0 with
 | zero=>simpa using A0 (B6 hb hr) (Nat.le_add_left mn un)
 | succ u ih =>
  rw [Nat.succ_add];rcases hr with skip | ⟨a,ha,b,hb',f,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb',f,z,hz,ih tail⟩)
  . have e:un - 1+mn=un+mn - 1:=by omega
    exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,e ▸ ih tail⟩)
theorem At {u un:ℕ} {av0 av:Finset α} (h:k8 bop uop u un av0 av) :
 k8 bop uop (u+1) un av0 av:=Or.inl h
theorem Av {u un:ℕ} {av0 av:Finset α} (h:k8 bop uop u un av0 av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (i:a≠b) (hz:z ∈ bop a b) :
  k8 bop uop (u+1) un av0 (insert z av):=by
 induction u generalizing un av0 with
 | zero =>
  exact Or.inr (Or.inl ⟨a,h ha,b,h hb,i,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,f,w,hw,tail⟩ | ⟨e,x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,f,w,hw,ih tail⟩)
  . exact Or.inr (Or.inr ⟨e,x,hx,w,hw,ih tail⟩)
theorem Aw {u un:ℕ} {av0 av:Finset α} (h:k8 bop uop u un av0 av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  k8 bop uop (u+1) (un+1) av0 (insert z av):=by
 induction u generalizing un av0 with
 | zero =>
  exact Or.inr (Or.inr ⟨Nat.zero_lt_succ un,a,h ha,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,e,w,hw,tail⟩ | ⟨hpos,x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,e,w,hw,ih tail⟩)
  . have f:(un - 1)+1=un:=by omega
    exact Or.inr (Or.inr ⟨Nat.zero_lt_succ un,x,hx,w,hw,by simpa [f] using ih tail⟩)
theorem Ar {u un:ℕ} {av0 s s':Finset α} {z:α} {isU:Bool}
  (hr:k8 bop uop u un av0 s) (hs:p9 bop uop isU s z s') :
  k8 bop uop (u+1) (un+isU.toNat) av0 s':=by
 rcases hs with ⟨A,h,i,_,e,rfl⟩;have f:h ⊆ s:=e ▸ Finset.subset_union_right
 cases isU with
 | false =>
  rcases i with ⟨a,b,j,rfl,hz⟩;have ha:a ∈ s:=e ▸ Finset.mem_union_left _ (by simp);have hb:b ∈ s:=e ▸ Finset.mem_union_left _ (by simp);simpa using P3 (Av hr ha hb j hz) (Finset.insert_subset_insert z f)
 | true =>
  rcases i with ⟨a,rfl,hz⟩;have ha:a ∈ s:=e ▸ Finset.mem_union_left _ (by simp);simpa using P3 (Aw hr ha hz) (Finset.insert_subset_insert z f)
theorem As {nu1 nu2:ℕ} {zs:List α} {s:Finset α}
  (h:i1 bop uop goal nu1 zs s) (i:nu1 <= nu2) :
  i1 bop uop goal nu2 zs s:=by
 induction zs generalizing nu1 nu2 s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨f,e⟩ | ⟨hpos,f,e⟩⟩
  . exact ⟨s',Or.inl ⟨f,ih e i⟩⟩
  . exact ⟨s',Or.inr ⟨by omega,f,ih e (by omega)⟩⟩
theorem Be {k nu:ℕ} {av:Finset α} (h:j3 bop uop goal k nu av) :
  ∃ zs:List α,zs.length <= k/\∃ s ⊆ av,i1 bop uop goal nu zs s:=by
 induction k generalizing nu av with
 | zero=>exact ⟨[],Nat.le_refl 0,{goal},Finset.singleton_subset_iff.mpr h,rfl⟩
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,o,z,hz,tail⟩ | ⟨n,a,ha,z,hz,tail⟩
  . obtain ⟨zs,f,s,hs,l⟩:=ih skip;exact ⟨zs,Nat.le_succ_of_le f,s,hs,l⟩
  . obtain ⟨zs,f,t,ht,l⟩:=ih tail
    by_cases sub:t ⊆ av
    . exact ⟨zs,Nat.le_succ_of_le f,t,sub,l⟩
    . have j:z ∈ t:=by
       by_contra hn;apply sub;intro u hu
       rcases Finset.mem_insert.mp (ht hu) with rfl | ok
       . exact False.elim (hn hu)
       . exact ok
      have i:z ∉ av:=fun hh=>sub ((Finset.insert_eq_of_mem hh) ▸ ht);let e:=t.erase z
      have m:e ⊆ av:=by
       intro u hu;have hu':=Finset.mem_erase.mp hu;exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
      let s:Finset α:=({a,b}:Finset α) ∪ e;have hs:s ⊆ av:=Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) m
      refine ⟨z::zs,Nat.succ_le_succ f,s,hs,insert z e,
       Or.inl ⟨⟨{a,b},e,⟨a,b,o,rfl,hz⟩,fun hm=>i (hs hm),rfl,rfl⟩,?_⟩⟩
      simpa [e,Finset.insert_erase j] using l
  . obtain ⟨zs,f,t,ht,l⟩:=ih tail
    by_cases sub:t ⊆ av
    . exact ⟨zs,Nat.le_succ_of_le f,t,sub,As l (by omega)⟩
    . have j:z ∈ t:=by
       by_contra hn;apply sub;intro u hu
       rcases Finset.mem_insert.mp (ht hu) with rfl | ok
       . exact False.elim (hn hu)
       . exact ok
      have i:z ∉ av:=fun hh=>sub ((Finset.insert_eq_of_mem hh) ▸ ht);let e:=t.erase z
      have m:e ⊆ av:=by
       intro u hu;have hu':=Finset.mem_erase.mp hu;exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
      let s:Finset α:={a} ∪ e;have hs:s ⊆ av:=Finset.union_subset (Finset.singleton_subset_iff.mpr ha) m
      refine ⟨z::zs,Nat.succ_le_succ f,s,hs,insert z e,
       Or.inr ⟨n,⟨{a},e,⟨a,rfl,hz⟩,fun hm=>i (hs hm),rfl,rfl⟩,?_⟩⟩
      simpa [e,Finset.insert_erase j] using l
theorem Am {nu:ℕ} {zs:List α} {s:Finset α} (h:i1 bop uop goal nu zs s) :
  j3 bop uop goal zs.length nu s:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;rw [h];exact Finset.mem_singleton_self goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,f,k,_,e,rfl⟩,j⟩ | ⟨l,⟨A,f,k,_,e,rfl⟩,j⟩⟩
  . have hb:=ih j;have i:insert z f ⊆ insert z s:=Finset.insert_subset_insert z (e ▸ Finset.subset_union_right);rcases k with ⟨a,b,m,rfl,hz⟩
    exact Or.inr (Or.inl ⟨a,e ▸ Finset.mem_union_left _ (by simp),
     b,e ▸ Finset.mem_union_left _ (by simp),m,z,hz,B6 hb i⟩)
  . have hb:=ih j;have i:insert z f ⊆ insert z s:=Finset.insert_subset_insert z (e ▸ Finset.subset_union_right);rcases k with ⟨a,rfl,hz⟩;exact Or.inr (Or.inr ⟨l,a,e ▸ Finset.mem_union_left _ (by simp),z,hz,B6 hb i⟩)
theorem m8 {nu:ℕ} {zs:List α} {s:Finset α} (h:i1 bop uop goal nu zs s) :
  s.card <= zs.length+1:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;simp [h]
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,⟨a,b,_,rfl,_⟩,f,rfl,rfl⟩,j⟩ |
            ⟨_,⟨A,e,⟨a,rfl,_⟩,f,rfl,rfl⟩,j⟩⟩
  . have i:z ∉ e:=fun hm=>f (Finset.mem_union_right _ hm);have ht:=ih j;rw [Finset.card_insert_of_notMem i] at ht;have hu:=Finset.card_union_le ({a,b}:Finset α) e;have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1;simp only [List.length_cons];omega
  . have i:z ∉ e:=fun hm=>f (Finset.mem_union_right _ hm);have ht:=ih j;rw [Finset.card_insert_of_notMem i] at ht;have hu:=Finset.card_union_le ({a}:Finset α) e;simp only [Finset.card_singleton,List.length_cons] at hu ⊢;omega
theorem Qs (D:α->Prop) (hd:D goal)
  (j:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  (i:∀ a,∀ z ∈ uop a,D z->D a)
  {nu:ℕ} {zs:List α} {s:Finset α} (h:i1 bop uop goal nu zs s):∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,f,⟨a,b,_,rfl,hz⟩,_,rfl,rfl⟩,e⟩ |
            ⟨_,⟨A,f,⟨a,rfl,hz⟩,_,rfl,rfl⟩,e⟩⟩
  . obtain ⟨w,hw,hD⟩:=ih e;rcases Finset.mem_insert.mp hw with rfl | hw
    . rcases j a b w hz hD with ha | hb
      . exact ⟨a,Finset.mem_union_left _ (by simp),ha⟩
      . exact ⟨b,Finset.mem_union_left _ (by simp),hb⟩
    . exact ⟨w,Finset.mem_union_right _ hw,hD⟩
  . obtain ⟨w,hw,hD⟩:=ih e;rcases Finset.mem_insert.mp hw with rfl | hw
    . exact ⟨a,Finset.mem_union_left _ (by simp),i a w hz hD⟩
    . exact ⟨w,Finset.mem_union_right _ hw,hD⟩
theorem Qt (D:α->Prop) (hd:D goal)
  (f:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {zs:List α} {s:Finset α} (h:i1 bop uop goal 0 zs s):∃ w ∈ s,D w:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,⟨a,b,_,rfl,hz⟩,_,rfl,rfl⟩,i⟩ | ⟨e,_,_⟩⟩
  . obtain ⟨w,hw,hD⟩:=ih i;rcases Finset.mem_insert.mp hw with rfl | hw
    . rcases f a b w hz hD with ha | hb
      . exact ⟨a,Finset.mem_union_left _ (by simp),ha⟩
      . exact ⟨b,Finset.mem_union_left _ (by simp),hb⟩
    . exact ⟨w,Finset.mem_union_right _ hw,hD⟩
  . exact absurd e (Nat.not_lt_zero 0)
theorem P8 (D:α->Prop) (hd:D goal)
  (k:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {nu:ℕ} {zs:List α} {s:Finset α} (h:i1 bop uop goal nu zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,⟨a,b,_,rfl,hz⟩,f,rfl,rfl⟩,j⟩ |
            ⟨_,⟨A,e,⟨a,rfl,_⟩,f,rfl,rfl⟩,j⟩⟩
  . have i:z ∉ e:=fun hm=>f (Finset.mem_union_right _ hm);have ht:=m8 j;rw [Finset.card_insert_of_notMem i] at ht;have hu:=Finset.card_union_le ({a,b}:Finset α) e;have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1
    have hcard':(insert z e).card=zs.length+1:=by
     rw [Finset.card_insert_of_notMem i];simp only [List.length_cons] at hc;omega
    obtain ⟨w,hw,hD⟩:=ih j hcard';rcases Finset.mem_insert.mp hw with rfl | hw
    . rcases k a b w hz hD with ha | hb
      . exact ⟨a,Finset.mem_union_left _ (by simp),ha⟩
      . exact ⟨b,Finset.mem_union_left _ (by simp),hb⟩
    . exact ⟨w,Finset.mem_union_right _ hw,hD⟩
  . have i:z ∉ e:=fun hm=>f (Finset.mem_union_right _ hm);have ht:=m8 j;rw [Finset.card_insert_of_notMem i] at ht;have hu:=Finset.card_union_le ({a}:Finset α) e;simp only [Finset.card_singleton,List.length_cons] at hu hc;omega
end Live
section Por
variable (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ) (goal:ℕ)
def E8 (isU:Bool) (ls:ℕ) (s:Finset ℕ) (z:ℕ) (s':Finset ℕ):Prop :=
 ∃ A e:Finset ℕ,Cj bop uop isU A z/\(ls=0\/ls ∈ A\/ls < z) /\
  z ∉ s/\s=A ∪ e/\s'=insert z e
def l8:ℕ->ℕ->List ℕ->Finset ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (E8 bop uop false ls s z s'/\l8 nu z zs s') \/
   (0 < nu/\E8 bop uop true ls s z s'/\l8 (nu - 1) z zs s')
variable {bop uop goal}
theorem m7 {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ} (h:l8 bop uop goal nu ls zs s) :
  i1 bop uop goal nu zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,i,_,hz,hs,hs'⟩,f⟩ | ⟨j,⟨A,e,i,_,hz,hs,hs'⟩,f⟩⟩
  . exact ⟨s',Or.inl ⟨⟨A,e,i,hz,hs,hs'⟩,ih f⟩⟩
  . exact ⟨s',Or.inr ⟨j,⟨A,e,i,hz,hs,hs'⟩,ih f⟩⟩
theorem Qy {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ}
  (h:l8 bop uop goal nu ls zs s) (hc:s.card=zs.length+1) :
  l8 bop uop goal 0 ls zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,k,l,f,hs,rfl⟩,j⟩ | ⟨_,⟨A,e,k,_,f,hs,rfl⟩,j⟩⟩
  . have i:z ∉ e:=fun hm=>f (hs ▸ Finset.mem_union_right _ hm);have ht:=m8 (m7 j);rw [Finset.card_insert_of_notMem i] at ht;rcases k with ⟨a,b,m,rfl,hz⟩;have hu:=Finset.card_union_le ({a,b}:Finset ℕ) e;have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1
    have hcard':(insert z e).card=zs.length+1:=by
     rw [Finset.card_insert_of_notMem i];rw [hs] at hc;simp only [List.length_cons] at hc;omega
    exact ⟨insert z e,Or.inl ⟨⟨{a,b},e,⟨a,b,m,rfl,hz⟩,l,f,hs,rfl⟩,ih j hcard'⟩⟩
  . have i:z ∉ e:=fun hm=>f (hs ▸ Finset.mem_union_right _ hm);have ht:=m8 (m7 j);rw [Finset.card_insert_of_notMem i] at ht;rcases k with ⟨a,rfl,_⟩;have hu:=Finset.card_union_le ({a}:Finset ℕ) e;rw [hs] at hc;simp only [Finset.card_singleton,List.length_cons] at hu hc;omega
lemma Rw {isU1 isU2:Bool} {s0 s1 g8:Finset ℕ} {z1 z2:ℕ}
  (h1:p9 bop uop isU1 s0 z1 s1) (h2:p9 bop uop isU2 s1 z2 g8)
  (v:¬ E8 bop uop isU2 z1 s1 z2 g8) :
  (∃ s' ⊆ s0,p9 bop uop isU1 s' z1 g8) \/
  (z2 < z1/\∃ sm,p9 bop uop isU2 s0 z2 sm/\p9 bop uop isU1 sm z1 g8):=by
 rcases h1 with ⟨A1,r1,t,k,hs0,hs1⟩;rcases h2 with ⟨A2,r2,s,j,hs1',u⟩;have z:z1≠z2:=fun he=>j (hs1 ▸ he ▸ Finset.mem_insert_self _ _)
 have o:¬ (z1=0\/z1 ∈ A2\/z1 < z2):=fun hc =>
  v ⟨A2,r2,s,hc,j,hs1',u⟩
 have i:z1 ∉ A2:=fun hm=>o (Or.inr (Or.inl hm))
 have z0:z2 < z1:=by
  have hle:z2 <= z1:=Nat.le_of_not_lt (fun h=>o (Or.inr (Or.inr h)));omega
 have q:z1 ∈ r2:=by
  have hm:z1 ∈ A2 ∪ r2:=hs1' ▸ hs1 ▸ Finset.mem_insert_self _ _;exact (Finset.mem_union.mp hm).resolve_left i
 let Q:=r2.erase z1;have r:z1 ∉ Q:=Finset.notMem_erase z1 r2;have f:r2=insert z1 Q:=(Finset.insert_erase q).symm;have n:z1 ∉ r1:=fun hm=>k (hs0 ▸ Finset.mem_union_right _ hm)
 have e:r1=A2 ∪ Q:=by
  ext x
  have y:x ∈ insert z1 r1<->x ∈ insert z1 (A2 ∪ Q):=by
   have:insert z1 r1=A2 ∪ insert z1 Q:=by rw [<- hs1,hs1',<- f]
   rw [this,Finset.union_insert]
  by_cases hx:x=z1
  . subst hx;simp [n,i,r]
  . simpa [Finset.mem_insert,hx] using y
 by_cases m:z2 ∈ s0
 . left;have l:z2 ∉ r1:=fun hm=>j (hs1 ▸ Finset.mem_insert_of_mem hm);have p:z2 ∈ A1:=(Finset.mem_union.mp (hs0 ▸ m)).resolve_right l;refine ⟨A1 ∪ Q,?_,A1,insert z2 Q,t,?_,?_,?_⟩
   . rw [hs0,e];exact Finset.union_subset_union_right Finset.subset_union_right
   . intro hm;exact k (hs0 ▸ (Finset.union_subset_union_right (e ▸ Finset.subset_union_right)) hm)
   . ext x;simp only [Finset.mem_union,Finset.mem_insert];constructor
     . rintro (h | h)
       . exact Or.inl h
       . exact Or.inr (Or.inr h)
     . rintro (h | rfl | h)
       . exact Or.inl h
       . exact Or.inl p
       . exact Or.inr h
   . rw [u,f,Finset.insert_comm]
 . right
   refine ⟨z0,insert z2 (A1 ∪ Q),
    ⟨A2,A1 ∪ Q,s,m,?_,rfl⟩,
    ⟨A1,insert z2 Q,t,?_,?_,?_⟩⟩
   . rw [hs0,e];ext x;simp only [Finset.mem_union];tauto
   . intro hm;rcases Finset.mem_insert.mp hm with he | hm'
     . exact z he
     . exact k (hs0 ▸ (Finset.union_subset_union_right (e ▸ Finset.subset_union_right)) hm')
   . rw [Finset.union_insert]
   . rw [u,f,Finset.insert_comm]
def C2:List ℕ->List ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\C2 xs ys)
 | _,_=>False
lemma Qx (pfx:List ℕ) {xs ys:List ℕ} (h:C2 xs ys) :
  C2 (pfx++xs) (pfx++ys):=by
 induction pfx with
 | nil=>exact h
 | cons a pfx ih=>exact Or.inr ⟨rfl,ih⟩
lemma Si:∀ (t:ℕ) (P:List ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ C2 ys xs:=by
 intro t;induction t with
 | zero =>
  intro P ⟨xs,f,hP⟩;have hx:xs=[]:=List.eq_nil_of_length_eq_zero f;subst hx;exact ⟨[],rfl,hP,fun ys j _=>by rw [List.eq_nil_of_length_eq_zero j];exact id⟩
 | succ t ih =>
  intro P n
  classical
  have e:∃ a:ℕ,∃ tl:List ℕ,tl.length=t/\P (a::tl):=by
   rcases n with ⟨xs,f,hP⟩
   cases xs with
   | nil=>simp at f
   | cons a tl=>exact ⟨a,tl,Nat.succ.inj f,hP⟩
  let a0:=Nat.find e;have ha0:∃ tl:List ℕ,tl.length=t/\P (a0::tl):=Nat.find_spec e;obtain ⟨tl0,i,k,h⟩:=ih (fun tl=>P (a0::tl)) ha0;refine ⟨a0::tl0,by simp [i],k,fun ys j m l=>?_⟩
  cases ys with
  | nil=>simp at j
  | cons b yt =>
   rcases l with hlt | ⟨rfl,hlex'⟩
   . exact Nat.find_min e hlt ⟨yt,Nat.succ.inj j,m⟩
   . exact h yt (Nat.succ.inj j) m hlex'
def q7 (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ):ℕ->List ℕ->Finset ℕ->Finset ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (p9 bop uop false s0 z sm/\q7 bop uop un zs sm s) \/
   (0 < un/\p9 bop uop true s0 z sm/\q7 bop uop (un - 1) zs sm s)
lemma Ri {u1 u2:ℕ} {p q:List ℕ} {s0 s1 g8:Finset ℕ}
  (h1:q7 bop uop u1 p s0 s1) (h2:q7 bop uop u2 q s1 g8) :
  q7 bop uop (u1+u2) (p++q) s0 g8:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,e⟩ | ⟨hpos,hs,e⟩⟩
  . exact ⟨sm,Or.inl ⟨hs,ih e⟩⟩
  . have f:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,Or.inr ⟨by omega,hs,f ▸ ih e⟩⟩
lemma Rx {un:ℕ} {isU:Bool} {p:List ℕ} {s0 s1 g8:Finset ℕ} {z:ℕ}
  (h1:q7 bop uop un p s0 s1) (h2:p9 bop uop isU s1 z g8) :
  q7 bop uop (un+isU.toNat) (p++[z]) s0 g8:=by
 apply Ri h1
 cases isU with
 | false=>exact ⟨g8,Or.inl ⟨h2,rfl,rfl⟩⟩
 | true=>exact ⟨g8,Or.inr ⟨Nat.zero_lt_one,h2,rfl,rfl⟩⟩
lemma Qm {u1 u2:ℕ} {p q:List ℕ} {s0 s1:Finset ℕ}
  (h1:q7 bop uop u1 p s0 s1) (h2:i1 bop uop goal u2 q s1) :
  i1 bop uop goal (u1+u2) (p++q) s0:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,e⟩ | ⟨hpos,hs,e⟩⟩
  . exact ⟨sm,Or.inl ⟨hs,ih e⟩⟩
  . have f:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,Or.inr ⟨by omega,hs,f ▸ ih e⟩⟩
lemma Qu {un:ℕ} {p:List ℕ} {av0 s0 s:Finset ℕ}
  (j:s0 ⊆ av0) (h:q7 bop uop un p s0 s) :
  k8 bop uop p.length un av0 s:=by
 have go:∀ (p:List ℕ) (u un0 un1:ℕ) (s1 g8:Finset ℕ),
   k8 bop uop u un0 av0 s1->q7 bop uop un1 p s1 g8 ->
   k8 bop uop (u+p.length) (un0+un1) av0 g8:=by
  intro p;induction p with
  | nil =>
   intro u un0 un1 s1 g8 hr e;rcases e with ⟨rfl,rfl⟩;simpa using hr
  | cons z p ih =>
   intro u un0 un1 s1 g8 hr e;rcases e with ⟨sm,⟨i,f⟩ | ⟨hpos,i,f⟩⟩
   . have hr':=Ar hr i;have res:=ih (u+1) un0 un1 sm g8 (by simpa using hr') f;simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
   . have hr':=Ar hr i;have res:=ih (u+1) (un0+1) (un1 - 1) sm g8 (by simpa using hr') f;have k:(un0+1)+(un1 - 1)=un0+un1:=by omega
     rw [k] at res;simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
 simpa using go p 0 0 un s0 s j h
lemma Qo:∀ (L:List ℕ) (un:ℕ) (z1:ℕ) (s_cur s:Finset ℕ),
  q7 bop uop un (L++[z1]) s_cur s ->
  ∃ (isU1:Bool) (u_prev:ℕ) (s_prev:Finset ℕ),
   u_prev+isU1.toNat=un/\q7 bop uop u_prev L s_cur s_prev/\p9 bop uop isU1 s_prev z1 s:=by
 intro L;induction L with
 | nil =>
  intro un z1 s_cur s hr;simp only [List.nil_append] at hr;rcases hr with ⟨sm,⟨hs1,rfl,rfl⟩ | ⟨k,hs1,h0,rfl⟩⟩
  . exact ⟨false,0,s_cur,rfl,⟨rfl,rfl⟩,hs1⟩
  . exact ⟨true,0,s_cur,by simp only [Bool.toNat_true];omega,⟨rfl,rfl⟩,hs1⟩
 | cons u us ihp =>
  intro un z1 s_cur s hr;rcases hr with ⟨sm,⟨j,e⟩ | ⟨k,j,e⟩⟩
  . obtain ⟨isU1,u_prev,s_prev,h,f,i⟩:=ihp un z1 sm s e;exact ⟨isU1,u_prev,s_prev,h,⟨sm,Or.inl ⟨j,f⟩⟩,i⟩
  . obtain ⟨isU1,u_prev,s_prev,h,f,i⟩:=ihp (un - 1) z1 sm s e;exact ⟨isU1,u_prev+1,s_prev,by omega,⟨sm,Or.inr ⟨Nat.zero_lt_succ _,j,by simpa using f⟩⟩,i⟩
lemma Rg {nu_tot t:ℕ} {av0 s0:Finset ℕ} {full_zs:List ℕ} (hs0:s0 ⊆ av0)
  (q:∀ zs,zs.length < t->∀ s ⊆ av0,¬ i1 bop uop goal nu_tot zs s)
  (p:∀ ys,ys.length=t->(∃ s' ⊆ av0,i1 bop uop goal nu_tot ys s')->¬ C2 ys full_zs) :
  ∀ (sfx:List ℕ) (pfx:List ℕ) (un_pfx nu_sfx:ℕ) (s:Finset ℕ),
   un_pfx+nu_sfx <= nu_tot ->
   pfx++sfx=full_zs ->
   full_zs.length=t ->
   q7 bop uop un_pfx pfx s0 s ->
   i1 bop uop goal nu_sfx sfx s ->
   l8 bop uop goal nu_sfx (pfx.getLastD 0) sfx s:=by
 intro sfx;induction sfx with
 | nil=>intro pfx un_pfx nu_sfx s _ _ _ _ zb;exact zb
 | cons z2 sfx ih =>
  intro pfx un_pfx nu_sfx s hsum f l n zb
  have mk_step:∀ (isU2:Bool) (nu_tl:ℕ) (s_next:Finset ℕ),
    isU2.toNat+nu_tl <= nu_sfx ->
    p9 bop uop isU2 s z2 s_next ->
    i1 bop uop goal nu_tl sfx s_next ->
    E8 bop uop isU2 (pfx.getLastD 0) s z2 s_next /\
    l8 bop uop goal nu_tl z2 sfx s_next:=by
   intro isU2 nu_tl s_next hnu2 i e
   have zd:E8 bop uop isU2 (pfx.getLastD 0) s z2 s_next:=by
    cases z0:pfx.reverse with
    | nil =>
     have hp:pfx=[]:=List.reverse_eq_nil_iff.mp z0;subst hp;rcases i with ⟨A,zi,zo,hz,hs,hs'⟩;exact ⟨A,zi,zo,Or.inl rfl,hz,hs,hs'⟩
    | cons z1 prev_rev =>
     have hp:pfx=prev_rev.reverse++[z1]:=by
      have:=congrArg List.reverse z0;simpa using this
     have zg:pfx.getLastD 0=z1:=by rw [hp];simp
     rw [zg]
     by_contra zm
     obtain ⟨isU1,u_prev,s_prev,hu_eq,k,zj⟩ :=
      Qo prev_rev.reverse un_pfx z1 s0 s (hp ▸ n)
     rcases Rw zj i zm with ⟨s',hs'sub,h⟩ | ⟨zp,sm,v,u⟩
     . have zc:k8 bop uop prev_rev.reverse.length u_prev av0 s' :=
        P3 (Qu hs0 k) hs'sub
       have m:i1 bop uop goal (isU1.toNat+nu_tl) (z1::sfx) s':=by
        cases isU1 with
        | false=>exact ⟨s_next,Or.inl ⟨h,by simpa using e⟩⟩
        | true=>exact ⟨s_next,Or.inr ⟨by simp only [Bool.toNat_true];omega,h,by simpa using e⟩⟩
       have zh:j3 bop uop goal (1+sfx.length) (isU1.toNat+nu_tl) s':=by
        simpa [Nat.add_comm] using Am m
       have z:j3 bop uop goal (prev_rev.reverse.length+(1+sfx.length)) nu_tot av0 :=
        A0 (Bh zc zh) (by omega)
       obtain ⟨zs',hzs'_le,s_w,zk,za⟩:=Be z
       have zf:zs'.length < t:=by
        rw [<- f,hp] at l;simp only [List.length_append,List.length_cons,List.length_nil] at l;omega
       exact q zs' zf s_w zk za
     . let ys:=prev_rev.reverse++(z2::z1::sfx)
       have o:i1 bop uop goal (isU2.toNat+(isU1.toNat+nu_tl)) (z2::z1::sfx) s_prev:=by
        have h1:i1 bop uop goal (isU1.toNat+nu_tl) (z1::sfx) sm:=by
         cases isU1 with
         | false=>exact ⟨s_next,Or.inl ⟨u,by simpa using e⟩⟩
         | true=>exact ⟨s_next,Or.inr ⟨by simp only [Bool.toNat_true];omega,u,by simpa using e⟩⟩
        cases isU2 with
        | false=>exact ⟨sm,Or.inl ⟨v,by simpa using h1⟩⟩
        | true=>exact ⟨sm,Or.inr ⟨by simp only [Bool.toNat_true];omega,v,by simpa using h1⟩⟩
       have y:i1 bop uop goal nu_tot ys s0 :=
        As (Qm k o) (by omega)
       have x:ys.length=t:=by
        rw [<- f,hp] at l;simp only [ys,List.length_append,List.length_cons,List.length_nil] at l ⊢;omega
       have zn:C2 ys full_zs:=by
        have zq:full_zs=prev_rev.reverse++(z1::z2::sfx):=by rw [<- f,hp];simp
        rw [zq];exact Qx prev_rev.reverse (Or.inl zp)
       exact p ys x ⟨s0,hs0,y⟩ zn
   have hreach':q7 bop uop (un_pfx+isU2.toNat) (pfx++[z2]) s0 s_next:=Rx n i;have heq':(pfx++[z2])++sfx=full_zs:=by simpa [List.append_assoc] using f
   have hlast':(pfx++[z2]).getLastD 0=z2:=by simp
   have j:=ih (pfx++[z2]) (un_pfx+isU2.toNat) nu_tl s_next (by omega) heq' l hreach' e;rw [hlast'] at j;exact ⟨zd,j⟩
  rcases zb with ⟨s_next,⟨i,e⟩ | ⟨zl,i,e⟩⟩
  . obtain ⟨ze,r⟩:=mk_step false nu_sfx s_next (by simp) i e;exact ⟨s_next,Or.inl ⟨ze,r⟩⟩
  . obtain ⟨ze,r⟩:=mk_step true (nu_sfx - 1) s_next (by simp;omega) i e;exact ⟨s_next,Or.inr ⟨zl,ze,r⟩⟩
theorem Sa {k nu:ℕ} {av0:Finset ℕ} (h:j3 bop uop goal k nu av0) :
  ∃ zs:List ℕ,zs.length <= k/\∃ s ⊆ av0,l8 bop uop goal nu 0 zs s:=by
 classical
 obtain ⟨zs0,q,s0,hs0,m⟩:=Be h
 have l:∃ t:ℕ,∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,i1 bop uop goal nu zs s :=
  ⟨zs0.length,zs0,rfl,s0,hs0,m⟩
 let t:=Nat.find l;have o:t <= k:=le_trans (Nat.find_min' l ⟨zs0,rfl,s0,hs0,m⟩) q;have j:∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,i1 bop uop goal nu zs s:=Nat.find_spec l
 have f:∀ zs,zs.length < t->∀ s ⊆ av0,¬ i1 bop uop goal nu zs s:=by
  intro zs r s hs n;exact Nat.find_min l r ⟨zs,rfl,s,hs,n⟩
 obtain ⟨zs,e,⟨s,hs,n⟩,i⟩ :=
  Si t (fun xs=>∃ s ⊆ av0,i1 bop uop goal nu xs s) j
 refine ⟨zs,e ▸ o,s,hs,?_⟩;have p:=Rg hs f i zs [] 0 nu s (by omega) rfl e ⟨rfl,rfl⟩ n;simpa using p
end Por
section Lists
theorem Uf {β:Type} (L:List β) (f:β->Bool) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw [<- List.take_append_drop c (L.drop s),List.all_append,h1,h2'];rfl
theorem l4 {β:Type} {L:List β} {f:β->Bool} {s c:ℕ}
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true :=
 Uf L f s c h1 h2
theorem a3 {α:Type} {P:α->Prop}:∀ x ∈ ([]:List α),P x:=fun _ h=>nomatch h
theorem Tx {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=fun _ h=>(List.mem_cons.mp h).elim (fun e=>e ▸ ha) (hl _)
theorem I4 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:List α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=List.toFinset_card_of_nodup hn;rw [hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma Ce {α:Type} {a b:α} {ws:List α} (ha:a ∈ ws) (hb:b ∈ ws) (f:a≠b) :
  ∃ l0 l1 e,ws=l0++(a::(l1++(b::e)))\/ws=l0++(b::(l1++(a::e))):=by
 induction ws with
 | nil=>simp at ha
 | cons x xs ih =>
  simp only [List.mem_cons] at ha hb;rcases ha with rfl | ha'
  . rcases hb with rfl | hb'
    . exact absurd rfl f
    . obtain ⟨l1,e,rfl⟩:=List.append_of_mem hb';exact ⟨[],l1,e,Or.inl rfl⟩
  . rcases hb with rfl | hb'
    . obtain ⟨l1,e,rfl⟩:=List.append_of_mem ha';exact ⟨[],l1,e,Or.inr rfl⟩
    . obtain ⟨l0,l1,e,h | h⟩:=ih ha' hb'
      . exact ⟨x::l0,l1,e,Or.inl (by simp [h])⟩
      . exact ⟨x::l0,l1,e,Or.inr (by simp [h])⟩
end Lists
section BitPacked
lemma i2 (a b:ℕ):land a b=a&&&b:=rfl
lemma g9 (a b:ℕ):lor a b=a|||b:=rfl
lemma q8 (a b:ℕ):xor a b=a^^^b:=rfl
theorem d6 {α:Type} (f t:α) (c:Bool) :
  (Bool.rec (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c <;> rfl
def b6 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma J8 (x l:ℕ):b6 x l=(x/64^l) % 64:=by
 unfold b6;have f:(63:ℕ)=2^6 - 1:=by decide
 have e:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,<- Nat.pow_mul]
 rw [Nat.shiftRight_eq_div_pow,f,Nat.and_two_pow_sub_one_eq_mod,e]
lemma n1 (x:ℕ):b6 x 0=x % 64:=by rw [J8];simp
lemma n0 (x l:ℕ):b6 x (l+1)=b6 (x/64) l:=by
 rw [J8,J8,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm]
lemma u0 (x y l:ℕ):b6 (x&&&y) l=b6 x l&&&b6 y l:=by
 unfold b6;apply ar;intro r;simp only [ap,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma p8 (x y l:ℕ):b6 (x|||y) l=b6 x l|||b6 y l:=by
 unfold b6;apply ar;intro r;simp only [ap,aq,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma P4:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b6 x l+b6 y l < 64) ->
  x+y < 64^L/\∀ l < L,b6 (x+y) l=b6 x l+b6 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have m:x=0:=by simp at hx;omega
  have k:y=0:=by simp at hy;omega
  subst m k;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy e;have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx);have hy':y/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy);have h0:x % 64+y % 64 < 64:=by simpa [n1] using e 0 (Nat.zero_lt_succ L)
  have f:∀ l < L,b6 (x/64) l+b6 (y/64) l < 64:=fun l hl=>by
   simpa [n0] using e (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',h⟩:=ih (x/64) (y/64) hx' hy' f;have j:(x+y)/64=x/64+y/64:=by omega
  have i:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw [Nat.pow_succ,Nat.mul_comm]
    omega
  . cases l with
    | zero=>rw [n1,n1,n1,i]
    | succ l=>rw [n0,n0,n0,j];exact h l (Nat.lt_of_succ_lt_succ hl)
lemma k6:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b6 y l <= b6 x l) ->
  x - y < 64^L/\∀ l < L,b6 (x - y) l=b6 x l - b6 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have o:x=0:=by simp at hx;omega
  have n:y=0:=by simp at hy;omega
  subst o n;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy j;have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx);have hy':y/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy);have h0:y % 64 <= x % 64:=by simpa [n1] using j 0 (Nat.zero_lt_succ L)
  have e:∀ l < L,b6 (y/64) l <= b6 (x/64) l:=fun l hl=>by
   simpa [n0] using j (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',f⟩:=ih (x/64) (y/64) hx' hy' e
  have hge_div:y/64 <= x/64:=by
   by_contra p
   have q:x/64 < y/64:=Nat.lt_of_not_le p
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,b6 b l <= b6 a l)->b <= a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h;have ha':a/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using ha);have hb':b/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hb);have hhd:b % 64 <= a % 64:=by simpa [n1] using h 0 (Nat.zero_lt_succ k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa [n0] using h (l+1) (Nat.succ_lt_succ hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' e) (Nat.not_le_of_gt q)
  have m:(x - y)/64=x/64 - y/64:=by omega
  have i:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw [n1,n1,n1,i]
  | succ l=>rw [n0,n0,n0,m];exact f l (Nat.lt_of_succ_lt_succ hl)
def g1:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*g1 L
def k3 (K:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*k3 K rest
lemma x6:∀ (L x:ℕ),x < 64^L ->
  (x&&&g1 L=g1 L<->∀ l < L,32 <= b6 x l):=by
 intro L;induction L with
 | zero =>
  intro x hx;have j:x=0:=by simp at hx;omega
  subst j;simp [g1]
 | succ L ih =>
  intro x hx;have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx)
  have f:∀ a b:ℕ,(a&&&b=b)<->(a % 64&&&b % 64=b % 64/\(a/64)&&&(b/64)=b/64):=by
   intro a b;constructor
   . intro h;constructor
     . apply ar;intro r;have e:(64:ℕ)=2^6:=by decide
       rw [ap,e,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
       by_cases hr:r < 6
       . simp only [hr,decide_true,ai];rw [<- ap,h]
       . simp [hr]
     . apply ar;intro r;have e:(64:ℕ)=2^6:=by decide
       rw [ap,e,Nat.testBit_div_two_pow,Nat.testBit_div_two_pow,<- ap,h]
   . rintro ⟨hlo,hhi⟩
     apply ar;intro r
     by_cases hr:r < 6
     . have e:(64:ℕ)=2^6:=by decide
       have h1:=congrArg (fun n=>n.testBit r) hlo;rw [ap,e,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow] at h1;simp only [hr,decide_true,ai] at h1;rw [ap];exact h1
     . have e:(64:ℕ)=2^6:=by decide
       have hr':r=(r - 6)+6:=by omega
       have h1:=congrArg (fun n=>n.testBit (r - 6)) hhi;rw [ap,e,Nat.testBit_div_two_pow,Nat.testBit_div_two_pow] at h1;rw [hr',ap];exact h1
  rw [f];unfold g1;have hm:(32+64*g1 L) % 64=32:=by omega
  have hd:(32+64*g1 L)/64=g1 L:=by omega
  rw [hm,hd,ih (x/64) hx'];have i:∀ v < 64,(v&&&32=32<->32 <= v):=by decide
  rw [i (x % 64) (Nat.mod_lt x (by decide))];constructor
  . rintro ⟨h0,k⟩ l hl
    cases l with
    | zero=>rw [n1];exact h0
    | succ l=>rw [n0];exact k l (Nat.lt_of_succ_lt_succ hl)
  . intro h;exact ⟨by simpa [n1] using h 0 (Nat.zero_lt_succ L),
     fun l hl=>by simpa [n0] using h (l+1) (Nat.succ_lt_succ hl)⟩
lemma I7 (K:ℕ) (lanes:List (ℕ×ℕ))
  (hK:K <= 30) (i:∀ p ∈ lanes,1 <= p.2/\p.2 <= 19+K) :
  k3 K lanes < 64^lanes.length /\
  ∀ l < lanes.length,b6 (k3 K lanes) l=32+K - (lanes.getD l (0,0)).2:=by
 induction lanes with
 | nil=>exact ⟨by simp [k3],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  have hp:=i p (by simp);obtain ⟨hlt,f⟩:=ih (fun q hq=>i q (List.mem_cons_of_mem _ hq));have hval:32+K - p.2 < 64:=by omega
  unfold k3;refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];omega
  . cases l with
    | zero=>rw [n1];simp only [List.getD_cons_zero];omega
    | succ l =>
     rw [n0];have h:((32+K - p.2)+64*k3 K e)/64=k3 K e:=by omega
     rw [h];simpa [List.getD_cons_succ] using f l (Nat.lt_of_succ_lt_succ hl)
lemma r7 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma S3 {u v:ℕ} (hu:u <= 1) (hv:v <= 1):(u|||v) <= 1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma K0 {u v:ℕ} (hu:u <= 1) (hv:v <= 1):(u&&&v) <= 1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma Sn {x y:ℕ} (hx:x <= 1) (hy:y <= 1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Rp {aa ab ba bb:ℕ} (h1:aa <= 1) (h2:ab <= 1) (h3:ba <= 1) (h4:bb <= 1) :
  ((aa|||ab)&&&(ba|||bb)) <= ((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Rz {aa ab ba bb:ℕ} (h1:aa <= 1) (h2:ab <= 1) (h3:ba <= 1) (h4:bb <= 1) :
  ((aa|||ab)&&&(ba|||bb)) <= ((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma So {u v x y:ℕ} (h1:u <= 1) (h2:v <= 1) (h3:x <= 1) (h4:y <= 1) :
  ((u|||x)|||(v&&&y)) <= 1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Su {u v x y:ℕ} (h1:u <= 1) (h2:v <= 1) (h3:x <= 1) (h4:y <= 1) :
  ((u&&&x)|||(v|||y)) <= 1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma r3 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have e:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,<- Nat.pow_mul]
 rw [e] at hx hy ⊢;exact Nat.or_lt_two_pow hx hy
def m2:ℕ->ℕ
 | 0=>0
 | n+1=>1+64*m2 n
lemma Bg (L:ℕ):m2 L < 64^L:=by
 induction L with
 | zero=>decide
 | succ L ih =>
  unfold m2;rw [Nat.pow_succ,Nat.mul_comm];omega
lemma I2 (L l:ℕ) (hl:l < L):b6 (m2 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L ih =>
  unfold m2
  cases l with
  | zero=>rw [n1];omega
  | succ l =>
   rw [n0];have e:(1+64*m2 L)/64=m2 L:=by omega
   rw [e];exact ih l (Nat.lt_of_succ_lt_succ hl)
lemma Qn (L:ℕ):g1 L=32*m2 L:=by
 induction L with
 | zero=>rfl
 | succ L ih =>
  unfold g1 m2;rw [ih];omega
lemma Rr (L:ℕ):shiftRight (g1 L) 5=m2 L:=by
 change (g1 L)>>>5=m2 L;rw [Nat.shiftRight_eq_div_pow,Qn];have e:(2:ℕ)^5=32:=by decide
 rw [e,Nat.mul_div_cancel_left _ (by decide)]
lemma J5 (x y l:ℕ):b6 (x^^^y) l=b6 x l^^^b6 y l:=by
 unfold b6;apply ar;intro r;simp only [ap,Nat.testBit_xor,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma Bp {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x^^^y < 64^L:=by
 have e:64^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,<- Nat.pow_mul]
 rw [e] at hx hy ⊢;exact Nat.xor_lt_two_pow hx hy
lemma Az:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b6 x l=b6 y l)->x=y:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;simp at hx hy;omega
 | succ L ih =>
  intro x y hx hy e;have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx);have hy':y/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy);have h0:x % 64=y % 64:=by simpa [n1] using e 0 (Nat.zero_lt_succ L)
  have hdiv:x/64=y/64:=ih (x/64) (y/64) hx' hy' (fun l hl=>by
   simpa [n0] using e (l+1) (Nat.succ_lt_succ hl))
  omega
lemma Sv {aa ab ba bb:ℕ} (h1:aa <= 1) (h2:ab <= 1) (h3:ba <= 1) (h4:bb <= 1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(aa&&&(1^^^(ba|||bb)))|||(ba&&&(1^^^(aa|||ab)))
  d <= 1/\d+((aa|||ab)&&&(ba|||bb))=(aa|||ba)|||(ab&&&bb):=by
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h3 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma Tc {aa ab ba bb:ℕ} (h1:aa <= 1) (h2:ab <= 1) (h3:ba <= 1) (h4:bb <= 1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(ab&&&(1^^^(ba|||bb)))|||(bb&&&(1^^^(aa|||ab)))
  d <= 1/\d+((aa|||ab)&&&(ba|||bb))=(aa&&&ba)|||(ab|||bb):=by
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h3 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma Q6 (a b:ℕ):a <= a|||b:=by
 have go:∀ k x y:ℕ,x < 2^k->y < 2^k->(x|||y)=x+(y&&&(x^^^(x|||y))):=by
  intro k;induction k with
  | zero=>intro x y hx hy;simp at hx hy;subst hx hy;rfl
  | succ k ih =>
   intro x y hx hy;have hx':x/2 < 2^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx);have hy':y/2 < 2^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy);have hih:=ih (x/2) (y/2) hx' hy'
   have hd1:(x|||y)/2=(x/2)|||(y/2):=by
    apply ar;intro r;simp only [Nat.testBit_div_two,aq]
   have hd2:(y&&&(x^^^(x|||y)))/2=(y/2)&&&((x/2)^^^((x/2)|||(y/2))):=by
    apply ar;intro r;simp only [Nat.testBit_div_two,ap,Nat.testBit_xor,aq]
   have h1:∀ n:ℕ,n % 2=(n.testBit 0).toNat:=by
    intro n;rw [Nat.testBit_zero];rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
   have hm:(x|||y) % 2=x % 2+(y&&&(x^^^(x|||y))) % 2:=by
    rw [h1,h1,h1,aq,ap,Nat.testBit_xor,aq]
    cases x.testBit 0 <;> cases y.testBit 0 <;> decide
   omega
 have e:max a b < 2^(max a b+1) :=
  Nat.lt_trans (Nat.lt_succ_self (max a b)) (Nat.lt_two_pow_self)
 have h:=go (max a b+1) a b
  (lt_of_le_of_lt (le_max_left a b) e)
  (lt_of_le_of_lt (le_max_right a b) e)
 omega
lemma Q3 (a b:ℕ):a&&&b <= a:=by
 have h:a=(a&&&b)|||a:=by
  apply ar;intro r;simp only [aq,ap]
  cases a.testBit r <;> cases b.testBit r <;> rfl
 conv_rhs=>rw [h]
 exact Q6 (a&&&b) a
lemma Ba (a b:ℕ):a&&&b <= b:=by
 rw [Nat.and_comm];exact Q3 b a
end BitPacked
section MaskOps
def e3 (M a b:ℕ):Finset ℕ:=({a&&&b,a|||b}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def e9 (M a:ℕ):Finset ℕ:=({M^^^a}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def j0 (M:ℕ) (av:Finset ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma Cb (M a b:ℕ):e3 M a b=e3 M b a:=by
 simp [e3,Nat.and_comm,Nat.or_comm,Finset.pair_comm]
lemma q6 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply ar;intro r;simp only [ap]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma r4 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply ar;intro r;simp only [ap,aq]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma E9 {M M':ℕ} (e:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply ar;intro r;have hm:=congrArg (fun n=>n.testBit r) e;simp only [ap,Nat.testBit_xor] at hm ⊢;revert hm;cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma x9 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply ar;intro r;have hm:=congrArg (fun n=>n.testBit r) h;simp only [ap,aq] at hm ⊢;revert hm;cases x.testBit r <;> cases M.testBit r <;> simp
lemma Ax {M M':ℕ} (av:Finset ℕ) {a b z:ℕ}
  (ha:j0 M' av (a&&&M')) (hb:j0 M' av (b&&&M'))
  (hz:z ∈ e3 M a b) :
  j0 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ e3 M' a' b'):=by
 simp only [e3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 by_cases h0:z&&&M'=0
 . exact Or.inl (Or.inl h0)
 . by_cases h1:z&&&M'=M'
   . exact Or.inl (Or.inr (Or.inl h1))
   . rcases hz.1 with rfl | rfl
     . rw [q6] at h0 h1 ⊢;rcases ha with ha0 | ha1 | f
       . simp [ha0] at h0
       . left;rw [ha1,Nat.and_comm,q6];simpa [Nat.and_self] using hb
       . rcases hb with hb0 | hb1 | e
         . simp [hb0] at h0
         . left;rw [hb1,Nat.and_assoc,Nat.and_self];exact Or.inr (Or.inr f)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.and_self];exact Or.inr (Or.inr e)
           . exact Or.inr ⟨a&&&M',f,b&&&M',e,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
     . rw [r4] at h0 h1 ⊢;rcases ha with ha0 | ha1 | f
       . left;rw [ha0,Nat.zero_or];exact hb
       . rw [ha1,Nat.or_comm,x9 (by rw [Nat.and_assoc,Nat.and_self])] at h1;exact absurd rfl h1
       . rcases hb with hb0 | hb1 | e
         . left;rw [hb0,Nat.or_zero];exact Or.inr (Or.inr f)
         . rw [hb1,x9 (by rw [Nat.and_assoc,Nat.and_self])] at h1;exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.or_self];exact Or.inr (Or.inr e)
           . exact Or.inr ⟨a&&&M',f,b&&&M',e,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
lemma Ay {M M':ℕ} (e:M'&&&M=M') (av:Finset ℕ) {a z:ℕ}
  (ha:j0 M' av (a&&&M')) (hz:z ∈ e9 M a) :
  j0 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ e9 M' a'):=by
 simp only [e9,Finset.mem_filter,Finset.mem_singleton] at hz;rcases hz with ⟨rfl,_⟩;rw [E9 e];rcases ha with ha0 | ha1 | f
 . left;right;left;simp [ha0]
 . left;left;simp [ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact Or.inl (Or.inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact Or.inl (Or.inr (Or.inl h1))
     . exact Or.inr ⟨a&&&M',f,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,h0,h1⟩⟩
def e8 (M' w:ℕ):Bool:=decide (w&&&M'=0\/w&&&M'=M')
lemma r8 (M' w:ℕ):e8 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold e8;simp
theorem Ak {M M' target:ℕ} (za:M'&&&M=M')
  (ze:target&&&M'≠0) (zd:target&&&M'≠M') :
  ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ) (av:Finset ℕ),
   i1 (e3 M) (e9 M) target nu zs s ->
   (∀ w ∈ s,j0 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>e8 M' w=true)).card <= zs.length /\
    j3 (e3 M') (e9 M') (target&&&M') m nu av:=by
 intro zs;induction zs with
 | nil =>
  intro nu s av z1 o;change s={target} at z1;subst z1
  have zg:e8 M' target=false:=by
   cases h:e8 M' target
   . rfl
   . rcases (r8 M' target).mp h with h0 | h1
     . exact absurd h0 ze
     . exact absurd h1 zd
  have zh:({target}:Finset ℕ).filter (fun w=>e8 M' w=true)=∅:=by
   ext x;simp only [Finset.mem_filter,Finset.mem_singleton,Finset.notMem_empty,iff_false,not_and]
   rintro rfl;simp [zg]
  refine ⟨0,by simp [zh],?_⟩;rcases o target (Finset.mem_singleton_self _) with h0 | h1 | hm
  . exact absurd h0 ze
  . exact absurd h1 zd
  . exact hm
 | cons z zs ih =>
  intro nu s av z1 o
  rcases z1 with ⟨s',⟨⟨A,e,⟨a,b,hab,rfl,hz⟩,y,hs,rfl⟩,v⟩ |
            ⟨zf,⟨A,e,⟨a,rfl,hz⟩,y,hs,rfl⟩,v⟩⟩
  . have zb:z ∉ e:=fun hm=>y (hs ▸ Finset.mem_union_right _ hm)
    have f:∀ w ∈ e,j0 M' av (w&&&M'):=fun w hw =>
     o w (hs ▸ Finset.mem_union_right _ hw)
    have r:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp);have z2:b ∈ s:=hs ▸ Finset.mem_union_left _ (by simp);have l:=o a r;have q:=o b z2
    have i:(s.filter (fun w=>e8 M' w=true)).card <=
      (e.filter (fun w=>e8 M' w=true)).card +
      (if e8 M' a=true then 1 else 0)+(if e8 M' b=true then 1 else 0):=by
     rw [hs,Finset.filter_union]
     have hu:=Finset.card_union_le (({a,b}:Finset ℕ).filter (fun w=>e8 M' w=true))
      (e.filter (fun w=>e8 M' w=true))
     have hpair:(({a,b}:Finset ℕ).filter (fun w=>e8 M' w=true)).card <=
       (if e8 M' a=true then 1 else 0)+(if e8 M' b=true then 1 else 0):=by
      rw [Finset.filter_insert,Finset.filter_singleton]
      split_ifs
      . exact le_trans (Finset.card_insert_le _ _) (by simp)
      . simp
      . simp
      . simp
     omega
    have hcard_s':((insert z e).filter (fun w=>e8 M' w=true)).card =
      (e.filter (fun w=>e8 M' w=true)).card+(if e8 M' z=true then 1 else 0):=by
     rw [Finset.filter_insert]
     split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>zb (Finset.mem_filter.mp hm).1)]
     . simp
    have t:e8 M' a=true->e8 M' b=true->e8 M' z=true:=by
     intro k n;rw [r8] at k n ⊢;simp only [e3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz;rcases hz.1 with rfl | rfl
     . rw [q6];rcases k with h1 | h1 <;> rcases n with h2 | h2 <;> simp [h1,h2]
     . rw [r4];rcases k with h1 | h1 <;> rcases n with h2 | h2 <;> simp [h1,h2]
    by_cases u:e8 M' a=true\/e8 M' b=true\/e8 M' z=true
    . have j:j0 M' av (z&&&M'):=by
       rcases u with k | n | z0
       . rcases (r8 M' a).mp k with h0 | h1
         . simp only [e3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz;rcases hz.1 with rfl | rfl
           . rw [q6,h0];left;simp
           . rw [r4,h0,Nat.zero_or];exact q
         . simp only [e3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz;rcases hz.1 with rfl | rfl
           . rw [q6,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact q
           . rw [r4,h1,Nat.or_comm,x9 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (r8 M' b).mp n with h0 | h1
         . simp only [e3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz;rcases hz.1 with rfl | rfl
           . rw [q6,h0];left;simp
           . rw [r4,h0,Nat.or_zero];exact l
         . simp only [e3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz;rcases hz.1 with rfl | rfl
           . rw [q6,h1,Nat.and_assoc,Nat.and_self];exact l
           . rw [r4,h1,x9 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (r8 M' z).mp z0 with h0 | h1
         . exact Or.inl h0
         . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z e,j0 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
      obtain ⟨m',hm',hb'⟩:=ih nu (insert z e) av v hinv';refine ⟨m',?_,hb'⟩;simp only [List.length_cons]
      cases k:e8 M' a <;> cases n:e8 M' b
      . simp only [k,n,ac,↓reduceIte] at i hcard_s';omega
      . simp only [k,n,ac,↓reduceIte] at i hcard_s';omega
      . simp only [k,n,ac,↓reduceIte] at i hcard_s';omega
      . have z0:=t k n;simp only [k,n,z0,↓reduceIte] at i hcard_s';omega
    . push Not at u
      obtain ⟨k,n,z0⟩:=u;have hfa':e8 M' a=false:=Bool.eq_false_iff.mpr k;have hfb':e8 M' b=false:=Bool.eq_false_iff.mpr n;have hfz':e8 M' z=false:=Bool.eq_false_iff.mpr z0;simp only [hfa',hfb',hfz',ac,↓reduceIte,Nat.add_zero] at i hcard_s';rcases Ax av l q hz with j | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z e,j0 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z e) av v hinv';exact ⟨m',by simp only [List.length_cons];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z e,j0 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases Finset.mem_insert.mp hw with rfl | hw'
         . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
         . rcases f w hw' with h0 | h1 | hm
           . exact Or.inl h0
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z e) (insert (z&&&M') av) v hinv'
        exact ⟨m'+1,by simp only [List.length_cons];omega,
         Or.inr (Or.inl ⟨a',ha',b',hb',hab',z&&&M',hz',hbm'⟩)⟩
  . have zb:z ∉ e:=fun hm=>y (hs ▸ Finset.mem_union_right _ hm)
    have f:∀ w ∈ e,j0 M' av (w&&&M'):=fun w hw =>
     o w (hs ▸ Finset.mem_union_right _ hw)
    have r:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp);have l:=o a r;have zc:z=M^^^a:=(Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
    have p:e8 M' z=e8 M' a:=by
     rw [zc,Bool.eq_iff_iff,r8,r8,E9 za];constructor
     . rintro (h0 | h1)
       . right;have:=congrArg (M'^^^·) h0;simpa [<- Nat.xor_assoc] using this
       . left;have:=congrArg (M'^^^·) h1;simpa [<- Nat.xor_assoc] using this
     . rintro (h0 | h1)
       . right;simp [h0]
       . left;simp [h1]
    have i:(s.filter (fun w=>e8 M' w=true)).card <=
      (e.filter (fun w=>e8 M' w=true)).card+(if e8 M' a=true then 1 else 0):=by
     rw [hs,Finset.filter_union,Finset.filter_singleton]
     have hu:=Finset.card_union_le (if e8 M' a=true then {a} else ∅)
      (e.filter (fun w=>e8 M' w=true))
     split_ifs at hu ⊢ <;> simp only [Finset.card_singleton,Finset.card_empty] at hu <;> omega
    have hcard_s':((insert z e).filter (fun w=>e8 M' w=true)).card =
      (e.filter (fun w=>e8 M' w=true)).card+(if e8 M' a=true then 1 else 0):=by
     rw [Finset.filter_insert,p]
     split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>zb (Finset.mem_filter.mp hm).1)]
     . simp
    by_cases k:e8 M' a=true
    . have j:j0 M' av (z&&&M'):=by
       rcases (r8 M' z).mp (p ▸ k) with h0 | h1
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z e,j0 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
      obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z e) av v hinv';exact ⟨m',by simp only [List.length_cons];omega,A0 hb' (by omega)⟩
    . rcases Ay za av l hz with j | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z e,j0 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z e) av v hinv';exact ⟨m',by simp only [List.length_cons];omega,A0 hb' (by omega)⟩
      . have hinv':∀ w ∈ insert z e,j0 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases Finset.mem_insert.mp hw with rfl | hw'
         . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
         . rcases f w hw' with h0 | h1 | hm
           . exact Or.inl h0
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z e) (insert (z&&&M') av) v hinv'
        exact ⟨m'+1,by simp only [List.length_cons];omega,
         Or.inr (Or.inr ⟨zf,a',ha',z&&&M',hz',hb'⟩)⟩
end MaskOps
section Encoding
def u8:List Bool->ℕ
 | []=>0
 | b::l=>b.toNat+2*u8 l
theorem R7 (l:List Bool) (i:ℕ):(u8 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp [u8]
 | cons b l ih =>
  cases i with
  | zero=>simp only [u8,Nat.testBit_zero,List.getD_cons_zero];cases b <;> simp
  | succ i =>
   rw [Nat.testBit_add_one,List.getD_cons_succ,<- ih i];congr 1;simp only [u8];cases b
   . simp
   . simp;omega
lemma L1 (w p:ℕ):beq (land w (Nat.pow 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases hb:w.testBit p
 . simp only [ah,beq_iff_eq];apply ar;intro k;rw [Nat.testBit_and,Nat.testBit_two_pow];by_cases hk:p=k
   . subst hk;simp [hb]
   . simp [hk]
 . simp only [ag,beq_eq_false_iff_ne];intro h0;have:=congrArg (·.testBit p) h0;rw [Nat.testBit_and,Nat.testBit_two_pow] at this;simp [hb] at this
def q5 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (Nat.add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (beq (land w (Nat.pow 2 pq.1)) 0)) pairs
def q4 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (Nat.add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (beq (land w (Nat.pow 2 pq.2)) 0)) pairs
lemma kC (pairs:List (ℕ×ℕ)) (w:ℕ):q5 pairs w=u8 (pairs.map fun pq=>w.testBit pq.1):=by
 induction pairs with
 | nil=>rfl
 | cons pq tl ih =>
  change Bool.rec (motive:=fun _=>ℕ) (Nat.add 1 (Nat.mul 2 (q5 tl w))) (Nat.mul 2 (q5 tl w)) (beq (land w (Nat.pow 2 pq.1)) 0)=_;rw [L1,ih,List.map_cons,u8];cases w.testBit pq.1 <;> simp
lemma kB (pairs:List (ℕ×ℕ)) (w:ℕ):q4 pairs w=u8 (pairs.map fun pq=>w.testBit pq.2):=by
 induction pairs with
 | nil=>rfl
 | cons pq tl ih =>
  change Bool.rec (motive:=fun _=>ℕ) (Nat.add 1 (Nat.mul 2 (q4 tl w))) (Nat.mul 2 (q4 tl w)) (beq (land w (Nat.pow 2 pq.2)) 0)=_;rw [L1,ih,List.map_cons,u8];cases w.testBit pq.2 <;> simp
lemma Bn {α:Type} (l:List α) (f:α->Bool) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];by_cases h:r < l.length <;> simp [h]
lemma p7 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (q5 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].1 else false:=by
 rw [kC,R7,Bn]
lemma p6 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (q4 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].2 else false:=by
 rw [kB,R7,Bn]
lemma Ut (pairs:List (ℕ×ℕ)) (a b:ℕ):q5 pairs (a&&&b)=q5 pairs a&&&q5 pairs b:=by
 apply ar;intro r;rw [ap,p7,p7,p7]
 split_ifs <;> simp
lemma Vw (pairs:List (ℕ×ℕ)) (a b:ℕ):q5 pairs (a|||b)=q5 pairs a|||q5 pairs b:=by
 apply ar;intro r;rw [aq,p7,p7,p7]
 split_ifs <;> simp
lemma Uk (pairs:List (ℕ×ℕ)) (a b:ℕ):q4 pairs (a&&&b)=q4 pairs a&&&q4 pairs b:=by
 apply ar;intro r;rw [ap,p6,p6,p6]
 split_ifs <;> simp
lemma Uz (pairs:List (ℕ×ℕ)) (a b:ℕ):q4 pairs (a|||b)=q4 pairs a|||q4 pairs b:=by
 apply ar;intro r;rw [aq,p6,p6,p6]
 split_ifs <;> simp
lemma Uu {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.1=true) (a:ℕ) :
  q5 pairs (M^^^a)=(2^pairs.length - 1)^^^q5 pairs a:=by
 apply ar;intro r;rw [Nat.testBit_xor,au,p7,p7]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
lemma Ul {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.2=true) (a:ℕ) :
  q4 pairs (M^^^a)=(2^pairs.length - 1)^^^q4 pairs a:=by
 apply ar;intro r;rw [Nat.testBit_xor,au,p6,p6]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
def F2 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 (cells.filter fun b=>M.testBit b&&target.testBit b).flatMap fun p =>
  (cells.filter fun b=>M.testBit b&&!target.testBit b).map fun q=>(p,q)
def R9 (pq:ℕ×ℕ):Bool :=
 beq (pq.1/6) (pq.2/6)||beq (pq.1 % 6) (pq.2 % 6)
def t0 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&target.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!target.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>R9 (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!R9 (p,q)).map fun q=>(p,q))
lemma Q2 (M target:ℕ) (cells:List ℕ) (pq:ℕ×ℕ) :
  pq ∈ t0 M target cells<->pq ∈ F2 M target cells:=by
 simp only [t0,F2,List.mem_append,List.mem_flatMap,List.mem_map,List.mem_filter];constructor
 . rintro (⟨p,hp,q,⟨hq,_⟩,rfl⟩ | ⟨p,hp,q,⟨hq,_⟩,rfl⟩)
   . exact ⟨p,hp,q,hq,rfl⟩
   . exact ⟨p,hp,q,hq,rfl⟩
 . rintro ⟨p,hp,q,hq,rfl⟩
   cases ha:R9 (p,q)
   . right;exact ⟨p,hp,q,⟨hq,by simp [ha]⟩,rfl⟩
   . left;exact ⟨p,hp,q,⟨hq,ha⟩,rfl⟩
lemma R2 (M target:ℕ) (cells:List ℕ) :
  ∀ pq ∈ t0 M target cells,
   M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=by
 intro pq e;rw [Q2] at e;simp only [F2,List.mem_flatMap,List.mem_map,List.mem_filter,af,Bool.not_eq_true'] at e;rcases e with ⟨p,⟨_,j,h⟩,q,⟨_,i,f⟩,rfl⟩;exact ⟨j,h,i,f⟩
end Encoding
structure J where
 tt:ℕ
 lo:ℕ
 hi:ℕ
 s0:ℕ
 s1:ℕ
 a0:ℕ
 a:ℕ
 b:ℕ
 c:ℕ
 nc:ℕ
 deriving DecidableEq
structure g6 where
 ls:ℕ
 pz:ℕ
 ws:List J
 deriving DecidableEq
inductive m1 where
 | nil:m1
 | cons:J->ℕ->m1->m1
inductive d8 where
 | nil:d8
 | cons:J->ℕ->ℕ->d8->d8
section FastEval
def d9 (n:ℕ) (f:ℕ->Bool):Bool:=f n
def I1 {α:Type} (n:ℕ) (f:ℕ->α):α:=f n
theorem a6 (n:ℕ) (f:ℕ->Bool):d9 n f=f n:=rfl
theorem z3 {α:Type} (n:ℕ) (f:ℕ->α):I1 n f=f n:=rfl
def c0 (x y:Bool):Bool:=Bool.rec (motive:=fun _=>Bool) y true x
theorem d4 (x y:Bool):c0 x y=(x||y):=by cases x <;> rfl
lemma f6 {c t:Bool} (h:Bool.rec (motive:=fun _=>Bool) false t c=true) :
 c=true/\t=true:=by cases c <;> simp_all
lemma g7 {c t:Bool} (hc:c=true) (ht:t=true) :
 Bool.rec (motive:=fun _=>Bool) false t c=true:=by rw [hc];exact ht
def h7 (ls a b s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) true false (ble s ls))
    true (beq b ls))
   true (beq a ls))
  true (beq ls 0)
def y9 (ls a s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (ble s ls))
   true (beq a ls))
  true (beq ls 0)
theorem Uv (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):h7 ls a b s=true:=by
 unfold h7;simp only [d6];rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . subst h;simp [Nat.beq_eq]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
theorem Ua (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):y9 ls a s=true:=by
 unfold y9;simp only [d6];rcases h with rfl | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
theorem m9 (ls a b s:ℕ):h7 ls a b s=true<->ls=0\/a=ls\/b=ls\/ls < s:=by
 unfold h7;simp only [d6]
 by_cases h0:beq ls 0=true
 . simp [h0,Nat.beq_eq.mp h0]
 . simp only [h0,ac,↓reduceIte];have h0':ls≠0:=fun he=>h0 (Nat.beq_eq.mpr he)
   by_cases ha:beq a ls=true
   . simp [ha,Nat.beq_eq.mp ha]
   . simp only [ha,ac,↓reduceIte];have ha':a≠ls:=fun he=>ha (Nat.beq_eq.mpr he)
     by_cases hb:beq b ls=true
     . simp [hb,Nat.beq_eq.mp hb]
     . simp only [hb,ac,↓reduceIte];have hb':b≠ls:=fun he=>hb (Nat.beq_eq.mpr he)
       cases e:ble s ls
       . have f:ls < s:=by
          by_contra hge
          have:ble s ls=true:=Nat.ble_eq.mpr (by omega);rw [this] at e;cases e
         simp [h0',ha',hb',f]
       . have hle:s <= ls:=Nat.ble_eq.mp e;simp [h0',ha',hb',show ¬ ls < s by omega]
def e1 (d:Bool) (w:J):ℕ:=Bool.rec (motive:=fun _=>ℕ) w.s0 w.s1 d
def b8 (d:Bool) (ws:List J):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor (e1 d w) ih) ws
theorem y6 (d:Bool):b8 d []=0:=rfl
theorem m3 (d:Bool) (w:J) (ws:List J):b8 d (w::ws)=(e1 d w)|||b8 d ws:=rfl
theorem y0 (d:Bool) (l1 l2:List J):b8 d (l1++l2)=b8 d l1|||b8 d l2:=by
 induction l1 with
 | nil=>simp [y6]
 | cons x xs ih=>simp [m3,ih,Nat.or_assoc]
theorem Q8 (d:Bool) (l:List J):b8 d l.reverse=b8 d l:=by
 induction l with
 | nil=>rfl
 | cons x xs ih=>rw [List.reverse_cons,y0,ih,m3,m3,y6,Nat.or_zero,Nat.or_comm]
theorem k7 (d:Bool) (ws:List J) (r:ℕ) :
  (b8 d ws).testBit r=ws.any (fun w=>(e1 d w).testBit r):=by
 induction ws with
 | nil=>simp [y6]
 | cons w ws ih=>simp [m3,ih]
def b5 (ws:List J):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s0 ih) ws
def a7 (ws:List J):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s1 ih) ws
def C6 (d:Bool):List J->List ℕ
 | []=>[]
 | _::tl =>
  let e:=C6 d tl
  match tl,e with
  | [],_=>[0]
  | w2::_,g8::_=>lor (e1 d w2) g8::e
  | _,[]=>[0]
theorem Ti (d:Bool):∀ ws:List J,
  C6 d ws=match ws with | []=>[] | _::tl=>b8 d tl::C6 d tl:=by
 intro ws;induction ws with
 | nil=>rfl
 | cons _ tl ih =>
  cases tl with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold C6
   simp only [ih];rfl
theorem l7 (ws:List J):b5 ws=b8 false ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s0 (b5 ws)=lor w.s0 (b8 false ws);rw [ih]
theorem k4 (ws:List J):a7 ws=b8 true ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s1 (a7 ws)=lor w.s1 (b8 true ws);rw [ih]
def q3:List J->m1
 | []=>.nil
 | w::tl=>.cons w (b5 tl) (q3 tl)
def e2:List J->d8
 | []=>.nil
 | w::tl=>.cons w (a7 tl) (b5 tl) (e2 tl)
noncomputable def C1 (l:m1):List J :=
 m1.rec (motive:=fun _=>List J) [] (fun w _ _ ih=>w::ih) l
noncomputable def e7 (l:d8):List J :=
 d8.rec (motive:=fun _=>List J) [] (fun w _ _ _ ih=>w::ih) l
theorem Q1 (ws:List J):C1 (q3 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::C1 (q3 tl)=w::tl;rw [ih]
theorem i6 (ws:List J):e7 (e2 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::e7 (e2 tl)=w::tl;rw [ih]
def K7 (ws:List J) (k:ℕ->d8->Bool):Bool :=
 List.rec (motive:=fun _=>(ℕ->ℕ->d8->Bool)->Bool)
  (fun k=>k 0 0 .nil)
  (fun w _ ih k =>
   ih fun suf0 suf1 tl =>
    let nsuf0:=lor w.s0 suf0;
    let nsuf1:=lor w.s1 suf1;
     k nsuf0 nsuf1 (.cons w suf1 suf0 tl))
  ws (fun suf0 _ l2=>k suf0 l2)
theorem Cd (ws:List J) (k:ℕ->d8->Bool) :
  K7 ws k=k (b5 ws) (e2 ws):=by
 have go:∀ (l:List J) (k2:ℕ->ℕ->d8->Bool),
   List.rec (motive:=fun _=>(ℕ->ℕ->d8->Bool)->Bool)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun suf0 suf1 tl =>
      let nsuf0:=lor w.s0 suf0;
      let nsuf1:=lor w.s1 suf1;
       k nsuf0 nsuf1 (.cons w suf1 suf0 tl))
    l k2=k2 (b5 l) (a7 l) (e2 l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;change _=_;rw [ih];simp only [a6];rfl
 exact go ws (fun suf0 _ l2=>k suf0 l2)
def K6 (ws:List J) (k:ℕ->m1->Bool):Bool :=
 List.rec (motive:=fun _=>(ℕ->m1->Bool)->Bool)
  (fun k=>k 0 .nil)
  (fun w _ ih k=>ih fun suf0 tl=>let ns:=lor w.s0 suf0;k ns (.cons w suf0 tl))
  ws k
theorem K1 (ws:List J):∀ k,K6 ws k=k (b5 ws) (q3 ws):=by
 induction ws with
 | nil=>intro _;rfl
 | cons w tl ih=>intro k;change K6 tl _=_;rw [ih];simp only [a6];rfl
def f1:List J->ℕ
 | []=>0
 | w::tl=>w.s1|||f1 tl
def f7:List J->ℕ
 | []=>0
 | w::tl=>(w.s1&&&f1 tl)|||f7 tl
lemma J4 (l1 l2:List J):f1 (l1++l2)=f1 l1|||f1 l2:=by
 induction l1 with
 | nil=>simp [f1]
 | cons w tl ih=>simp [f1,ih,Nat.or_assoc]
lemma R6 (l1 l2:List J):f7 (l1++l2)=(f1 l1&&&f1 l2)|||f7 l1|||f7 l2:=by
 induction l1 with
 | nil=>simp [f1,f7]
 | cons w tl ih =>
  simp only [List.cons_append,f7,f1,J4,ih];apply ar;intro r;simp only [aq,ap]
  cases w.s1.testBit r <;> cases (f1 tl).testBit r <;> cases (f1 l2).testBit r <;> cases (f7 tl).testBit r <;> cases (f7 l2).testBit r <;> rfl
lemma R3 (l:List J):f1 l.reverse=f1 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw [List.reverse_cons,J4,ih];simp [f1,Nat.or_comm]
lemma Bv (l:List J):f7 l.reverse=f7 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih =>
  rw [List.reverse_cons,R6,R3,ih];simp only [f1,f7,Nat.or_zero,Nat.and_zero];rw [Nat.and_comm,Nat.or_comm]
lemma Bw (ws:List J) (r:ℕ) :
  (f1 ws).testBit r=ws.any (fun w=>w.s1.testBit r):=by
 induction ws with
 | nil=>simp [f1]
 | cons w tl ih=>simp [f1,ih]
lemma I5 (ws:List J) (r:ℕ) :
  (f7 ws).testBit r=false ->
   ∀ w1 ∈ ws,∀ w2 ∈ ws,w1.s1.testBit r=true->w2.s1.testBit r=true->w1=w2:=by
 induction ws with
 | nil=>intro _ _ h;cases h
 | cons w tl ih =>
  intro h w1 f w2 e h1 h2;simp only [f7,aq,ap,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at h;rcases List.mem_cons.mp f with rfl | hw1' <;> rcases List.mem_cons.mp e with rfl | hw2'
  . rfl
  . exfalso
    have hs:(f1 tl).testBit r=true:=by
     rw [Bw,List.any_eq_true];exact ⟨w2,hw2',h2⟩
    rcases h.1 with ha | hb
    . rw [h1] at ha;cases ha
    . rw [hs] at hb;cases hb
  . exfalso
    have hs:(f1 tl).testBit r=true:=by
     rw [Bw,List.any_eq_true];exact ⟨w1,hw1',h1⟩
    rcases h.1 with ha | hb
    . rw [h2] at ha;cases ha
    . rw [hs] at hb;cases hb
  . exact ih h.2 w1 hw1' w2 hw2' h1 h2
def v9 (ws:List J) (s d:ℕ) (k:ℕ->ℕ->Bool):Bool :=
 List.rec (motive:=fun _=>ℕ->ℕ->Bool) (fun s d=>k s d)
  (fun w _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1)))
  ws s d
lemma A3 (ws:List J):∀ s d k,
  v9 ws s d k=k (s|||f1 ws) (d|||(s&&&f1 ws)|||f7 ws):=by
 induction ws with
 | nil=>intro s d k;simp [v9,f1,f7]
 | cons w tl ih =>
  intro s d k;change v9 tl (lor s w.s1) (lor d (land s w.s1)) k=_;rw [ih];congr 1
  . simp only [f1,g9,Nat.or_assoc]
  . simp only [f1,f7,g9,i2];apply ar;intro r;simp only [aq,ap]
    cases s.testBit r <;> cases w.s1.testBit r <;> cases d.testBit r <;> cases (f1 tl).testBit r <;> cases (f7 tl).testBit r <;> rfl
noncomputable def R8 (ws:d8) (s d:ℕ) (k:ℕ->ℕ->Bool):Bool :=
 d8.rec (motive:=fun _=>ℕ->ℕ->Bool) (fun s d=>k s d)
  (fun w _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1)))
  ws s d
lemma Bu (ws:d8):∀ s d k,R8 ws s d k=v9 (e7 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def C4 (once:ℕ) (w:J):Bool :=
 beq (land once w.s0) 0||beq (land once w.a0) 0
def w4 (once:ℕ) (w:J):ℕ :=
 if beq (land once w.s0) 0 then
  (if beq (land once w.a0) 0 then w.s1 else w.a0)
 else w.s0
def m5 (once:ℕ):List J->ℕ
 | []=>0
 | w::tl=>w4 once w|||m5 once tl
lemma Q4 (once:ℕ) (l1 l2:List J) :
  m5 once (l1++l2)=m5 once l1|||m5 once l2:=by
 induction l1 with
 | nil=>simp [m5]
 | cons w tl ih=>simp [m5,ih,Nat.or_assoc]
lemma Bd (once:ℕ) (l:List J):m5 once l.reverse=m5 once l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw [List.reverse_cons,Q4,ih];simp [m5,Nat.or_comm]
lemma Sd (once:ℕ) (ws:List J) (r:ℕ) :
  (m5 once ws).testBit r=ws.any (fun w=>(w4 once w).testBit r):=by
 induction ws with
 | nil=>simp [m5]
 | cons w tl ih=>simp [m5,ih]
def q1 (once:ℕ) (ws:List J) (cov:ℕ) (k:ℕ->Bool):Bool :=
 List.rec (motive:=fun _=>ℕ->Bool) k
  (fun w _ ih cov =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) false (ih (lor cov w.s0)) (beq (land once w.a0) 0))
    (Bool.rec (motive:=fun _=>Bool) (ih (lor cov w.a0)) (ih (lor cov w.s1)) (beq (land once w.a0) 0))
    (beq (land once w.s0) 0))
  ws cov
lemma R4 (once:ℕ) (ws:List J):∀ cov k,
  q1 once ws cov k=(ws.all (C4 once)&&k (cov|||m5 once ws)):=by
 induction ws with
 | nil=>intro cov k;simp [q1,m5]
 | cons w tl ih =>
  intro cov k
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) false (q1 once tl (lor cov w.s0) k) (beq (land once w.a0) 0))
   (Bool.rec (motive:=fun _=>Bool) (q1 once tl (lor cov w.a0) k) (q1 once tl (lor cov w.s1) k) (beq (land once w.a0) 0))
   (beq (land once w.s0) 0)=_
  simp only [d6,ih,List.all_cons,C4,w4,m5,g9,Nat.or_assoc]
  cases beq (land once w.s0) 0 <;> cases beq (land once w.a0) 0 <;> simp
noncomputable def y5 (once:ℕ) (ws:d8) (cov:ℕ) (k:ℕ->Bool):Bool :=
 d8.rec (motive:=fun _=>ℕ->Bool) k
  (fun w _ _ _ ih cov =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) false (ih (lor cov w.s0)) (beq (land once w.a0) 0))
    (Bool.rec (motive:=fun _=>Bool) (ih (lor cov w.a0)) (ih (lor cov w.s1)) (beq (land once w.a0) 0))
    (beq (land once w.s0) 0))
  ws cov
lemma Bt (once:ℕ) (ws:d8):∀ cov k,y5 once ws cov k=q1 once (e7 ws) cov k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro cov k
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) false (y5 once tl (lor cov w.s0) k) (beq (land once w.a0) 0))
   (Bool.rec (motive:=fun _=>Bool) (y5 once tl (lor cov w.a0) k) (y5 once tl (lor cov w.s1) k) (beq (land once w.a0) 0))
   (beq (land once w.s0) 0)=_
  simp only [ih];rfl
def q2 (m60:ℕ) (ws:List J):Bool :=
 v9 ws 0 0 fun _ d =>
  let once:=xor m60 d;
   q1 once ws 0 fun cov=>beq cov m60
lemma R5 (m60:ℕ) (ws:List J) :
  q2 m60 ws=(ws.all (C4 (m60^^^f7 ws))&&beq (m5 (m60^^^f7 ws) ws) m60):=by
 unfold q2;rw [A3,R4];simp [q8]
noncomputable def B5 (m60 zs0 zs1 za0:ℕ) (e:J) (h i:List J) (f:d8):Bool :=
 v9 h (lor zs1 e.s1) (land zs1 e.s1) fun s1 d1 =>
 v9 i s1 d1 fun g8 d2 =>
 R8 f g8 d2 fun _ d3 =>
 let once:=xor m60 d3;
  let go (cov0:ℕ):Bool :=
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) false
     (q1 once h (lor cov0 e.s0) fun c1 =>
      q1 once i c1 fun c2 =>
      y5 once f c2 fun c3=>beq c3 m60)
     (beq (land once e.a0) 0))
    (Bool.rec (motive:=fun _=>Bool)
     (q1 once h (lor cov0 e.a0) fun c1 =>
      q1 once i c1 fun c2 =>
      y5 once f c2 fun c3=>beq c3 m60)
     (q1 once h (lor cov0 e.s1) fun c1 =>
      q1 once i c1 fun c2 =>
      y5 once f c2 fun c3=>beq c3 m60)
     (beq (land once e.a0) 0))
    (beq (land once e.s0) 0)
  Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) false (go zs0) (beq (land once za0) 0))
   (Bool.rec (motive:=fun _=>Bool) (go za0) (go zs1) (beq (land once za0) 0))
   (beq (land once zs0) 0)
noncomputable def J0 (m60 zs0 zs1 za0:ℕ) (f h:List J) (e:d8):Bool :=
 v9 f zs1 0 fun s1 d1 =>
 v9 h s1 d1 fun g8 d2 =>
 R8 e g8 d2 fun _ d3 =>
  let once:=xor m60 d3;
   let go (cov0:ℕ):Bool :=
    q1 once f cov0 fun c1 =>
    q1 once h c1 fun c2 =>
    y5 once e c2 fun c3=>beq c3 m60
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) false (go zs0) (beq (land once za0) 0))
    (Bool.rec (motive:=fun _=>Bool) (go za0) (go zs1) (beq (land once za0) 0))
    (beq (land once zs0) 0)
def v0 (m60 e zs0 za0 ks0 ka0:ℕ):Bool :=
 let O9:=lor e zs0;
  c0 (beq (lor O9 ks0) m60)
  (c0 (beq (lor O9 ka0) m60)
   (let o1:=lor e za0;
    c0 (beq (lor o1 ks0) m60)
      (beq (lor o1 ka0) m60)))
def g3 (f h e:List J):List J:=f.reverse++(h.reverse++e)
lemma x5 (m60:ℕ) (nw e:J) (h i:List J) (f:d8) :
  B5 m60 nw.s0 nw.s1 nw.a0 e h i f =
   q2 m60 (nw::e::g3 h i (e7 f)):=by
 unfold B5;rw [A3,A3,Bu,A3,R5]
 have j :
   ((((land nw.s1 e.s1|||(lor nw.s1 e.s1&&&f1 h)|||f7 h) |||
    ((lor nw.s1 e.s1|||f1 h)&&&f1 i)|||f7 i) |||
    (((lor nw.s1 e.s1|||f1 h)|||f1 i)&&&f1 (e7 f))|||f7 (e7 f))) =
   f7 (nw::e::g3 h i (e7 f)):=by
  simp only [g3,f7,f1,R6,J4,Bv,R3,i2,g9];apply ar;intro r;simp only [aq,ap]
  cases nw.s1.testBit r <;> cases e.s1.testBit r <;> cases (f1 h).testBit r <;>
  cases (f7 h).testBit r <;> cases (f1 i).testBit r <;> cases (f7 i).testBit r <;>
  cases (f1 (e7 f)).testBit r <;> cases (f7 (e7 f)).testBit r <;> rfl
 rw [show xor m60 _=m60^^^f7 (nw::e::g3 h i (e7 f)) from congrArg (m60^^^·) j]
 set once:=m60^^^f7 (nw::e::g3 h i (e7 f))
 simp only [d6,Bt,R4,g3,List.all_cons,List.all_append,List.all_reverse,
  C4,w4,m5,Q4,Bd,g9,Nat.or_assoc,Bool.and_assoc]
 cases beq (land once nw.s0) 0 <;> cases beq (land once nw.a0) 0 <;>
 cases beq (land once e.s0) 0 <;> cases beq (land once e.a0) 0 <;>
 simp [Nat.or_assoc]
lemma I6 (m60:ℕ) (nw:J) (f h:List J) (e:d8) :
  J0 m60 nw.s0 nw.s1 nw.a0 f h e =
   q2 m60 (nw::g3 f h (e7 e)):=by
 unfold J0;rw [A3,A3,Bu,A3,R5]
 have i :
   ((((0|||(nw.s1&&&f1 f)|||f7 f) |||
    ((nw.s1|||f1 f)&&&f1 h)|||f7 h) |||
    (((nw.s1|||f1 f)|||f1 h)&&&f1 (e7 e))|||f7 (e7 e))) =
   f7 (nw::g3 f h (e7 e)):=by
  simp only [g3,f7,f1,R6,J4,Bv,R3,i2,g9];apply ar;intro r;simp only [aq,ap,Nat.zero_testBit]
  cases nw.s1.testBit r <;> cases (f1 f).testBit r <;> cases (f7 f).testBit r <;>
  cases (f1 h).testBit r <;> cases (f7 h).testBit r <;>
  cases (f1 (e7 e)).testBit r <;> cases (f7 (e7 e)).testBit r <;> rfl
 rw [show xor m60 _=m60^^^f7 (nw::g3 f h (e7 e)) from congrArg (m60^^^·) i]
 set once:=m60^^^f7 (nw::g3 f h (e7 e))
 simp only [d6,Bt,R4,g3,List.all_cons,List.all_append,List.all_reverse,
  C4,w4,m5,Q4,Bd,g9,Nat.or_assoc,Bool.and_assoc]
 cases beq (land once nw.s0) 0 <;> cases beq (land once nw.a0) 0 <;>
 simp [Nat.or_assoc]
def A7 (z:ℕ) (ws:List J):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun x _ ih=>Bool.rec (motive:=fun _=>Bool) ih true (beq z x.tt))
  ws
theorem Vx (z:ℕ) (ws:List J):A7 z ws=(ws.map J.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change Bool.rec (motive:=fun _=>Bool) (A7 z xs) true (beq z x.tt)=_;rw [d6,ih,List.map_cons,List.contains_cons];have hq:beq z x.tt=(z==x.tt):=rfl;rw [hq];cases z==x.tt <;> simp
def r5 (e z:ℕ) (ws:List J):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (A7 z ws))
   false (beq z e))
  false (beq z 0)
def j6 (z:ℕ) (ws:List J):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool) true false (A7 z ws))
  false (beq z 0)
def j7 (e z:ℕ) (ws:List J):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool) true false (A7 z ws))
  false (beq z e)
theorem Bo {e z:ℕ} {ws:List J} (h0:z≠0) (h1:z≠e) (hm:z ∉ ws.map J.tt) :
  r5 e z ws=true:=by
 unfold r5;simp only [d6,Vx]
 have b0:beq z 0=false:=by
  cases h:beq z 0
  . rfl
  . exact absurd (Nat.beq_eq.mp h) h0
 have b1:beq z e=false:=by
  cases h:beq z e
  . rfl
  . exact absurd (Nat.beq_eq.mp h) h1
 have bm:(ws.map J.tt).contains z=false:=by
  cases h:(ws.map J.tt).contains z
  . rfl
  . exact absurd (List.contains_iff_mem.mp h) hm
 simp only [b0,b1,bm,ac,↓reduceIte]
theorem Qv {e z:ℕ} {ws:List J} (h:r5 e z ws=true) :
  j6 z ws=true:=by
 unfold r5 at h;unfold j6;simp only [d6] at h ⊢
 cases h0:beq z 0 <;> cases h1:beq z e <;> cases hm:A7 z ws <;> simp_all
theorem Rc {e z:ℕ} {ws:List J} (h:r5 e z ws=true) :
  j7 e z ws=true:=by
 unfold r5 at h;unfold j7;simp only [d6] at h ⊢
 cases h0:beq z 0 <;> cases h1:beq z e <;> cases hm:A7 z ws <;> simp_all
def d7 (xs acc:List J) (k:List J->Bool):Bool :=
 List.rec (motive:=fun _=>List J->Bool) (fun acc=>k acc)
  (fun x _ ih acc=>ih (x::acc)) xs acc
theorem j5 (xs:List J):∀ acc k,d7 xs acc k=k (xs.reverse++acc):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro acc k;change d7 xs (x::acc) k=_;rw [ih];simp
def s5 (target:ℕ) (ws:List J):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool) (beq a.tt target) (fun _ _ _=>false) t) ws
theorem Bz (target:ℕ) (ws:List J):s5 target ws=(ws.map J.tt==[target]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp [s5];rfl
  | cons _ _=>simp [s5]
def t1 (nb:Bool) (target e:ℕ) (ws:List J):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (c0 (beq a.tt target) (Bool.rec (motive:=fun _=>Bool) false (beq a.tt e) nb))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (c0 (beq (land a.tt b.tt) target) (beq (lor a.tt b.tt) target))
    (fun _ _ _=>false) t2)
   t)
  ws
def w6 (nb:Bool) (f target e:ℕ) (ws:List J):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (c0 (beq a.tt target) (Bool.rec (motive:=fun _=>Bool) false (beq a.tt e) nb))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (let ab:=land a.tt b.tt;
     let aob:=lor a.tt b.tt;
      c0 (beq a.tt target)
      (c0 (beq b.tt target)
      (c0 (beq ab target)
      (c0 (beq aob target)
       (Bool.rec (motive:=fun _=>Bool) false
        (c0 (beq ab e)
        (c0 (beq aob e)
         (let na:=xor f a.tt;
         let nbw:=xor f b.tt;
          c0 (beq (land na b.tt) target)
          (c0 (beq (lor na b.tt) target)
          (c0 (beq (land a.tt nbw) target)
             (beq (lor a.tt nbw) target))))))
        nb)))))
    (fun c t3 _=>List.rec (motive:=fun _=>Bool)
     (let ab:=land a.tt b.tt;
      let aob:=lor a.tt b.tt;
       c0 (beq a.tt target)
       (c0 (beq b.tt target)
       (c0 (beq c.tt target)
       (c0 (beq (land ab c.tt) target)
       (c0 (beq (lor aob c.tt) target)
       (c0 (beq (lor ab c.tt) target)
       (c0 (beq (land aob c.tt) target)
       (c0 (beq (lor (land a.tt c.tt) b.tt) target)
       (c0 (beq (land (lor a.tt c.tt) b.tt) target)
       (c0 (beq (lor (land b.tt c.tt) a.tt) target)
         (beq (land (lor b.tt c.tt) a.tt) target)))))))))))
     (fun _ _ _=>false) t3)
    t2)
   t)
  ws
def f8 (ws:List J):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun _ _ ih=>Nat.succ ih) ws
theorem u6 (ws:List J):f8 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change f8 _+1=_+1;rw [ih]
def g4 (e tt zlo zhi zs0 zs1 za0:ℕ) (a b:J) (k:J->Bool):Bool :=
 let x:=lor a.a b.a;
 let y:=land a.b b.b;
 let zc:=lor x y;
 let znc:=xor e zc;
  k ⟨tt,zlo,zhi,zs0,zs1,za0,x,y,zc,znc⟩
def g5 (e tt zlo zhi zs0 zs1 za0:ℕ) (a b:J) (k:J->Bool):Bool :=
 let x:=land a.a b.a;
 let y:=lor a.b b.b;
 let zc:=lor x y;
 let znc:=xor e zc;
  k ⟨tt,zlo,zhi,zs0,zs1,za0,x,y,zc,znc⟩
def A5 (k m60 e i ls pz:ℕ) (allowKeep:Bool) (h:ℕ->ℕ->List J->Bool) (ws:List J) :
  List J->List J->Bool :=
 fun rem f =>
  List.rec (motive:=fun _=>List J->Bool) (fun _=>false)
   (fun a j ih f =>
    c0
     (Bool.rec (motive:=fun _=>Bool) false
      (let tt:=xor k a.tt;
       Bool.rec (motive:=fun _=>Bool) false
        (let pz0:=Nat.sub pz a.c;
         Bool.rec (motive:=fun _=>Bool) false
          (Bool.rec (motive:=fun _=>Bool) false
           (let baseZ0:=lor (lor (b5 f) (b5 j)) a.a0;
            let zlo:=xor m60 a.lo;
            let zhi:=xor m60 a.hi;
             d7 f j fun r =>
              let nw:J:=⟨tt,zlo,zhi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
              c0
               (Bool.rec (motive:=fun _=>Bool) false (h tt pz0 (nw::r)) (beq baseZ0 m60))
               (Bool.rec (motive:=fun _=>Bool) false
                (let pza:=Nat.sub pz0 a.c;
                 Bool.rec (motive:=fun _=>Bool) false
                  (Bool.rec (motive:=fun _=>Bool) false (h tt pza (nw::a::r)) (beq (lor baseZ0 a.s0) m60))
                  (beq (land pza e) e))
                allowKeep))
           (r5 k tt ws))
          (beq (land pz0 e) e))
        (y9 ls a.tt tt))
      (beq (lor i a.s1) m60))
     (ih (a::f)))
   rem f
noncomputable def E7 (m60 f e pz:ℕ) (i:ℕ->ℕ->List J->Bool) (ws:List J)
  (a b:J) (pm0 suf0:ℕ) (j k:List J) (h:m1) (tt:ℕ):Bool :=
 let pz0:=Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc));
  Bool.rec (motive:=fun _=>Bool) false
   (let zlo:=land a.lo b.lo;
    let zhi:=land a.hi b.hi;
    let zs1:=xor zlo zhi;
    let zs0:=land zlo zs1;
     Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool) false
       (let za0:=xor zs1 zs0;
        g4 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
         d7 k (C1 h) fun m=>d7 j m fun r=>i tt pz0 (nw::r))
       (j6 tt ws))
      (beq (lor (lor pm0 suf0) zs0) m60))
   (beq (land pz0 f) f)
noncomputable def F0 (j m60 f e pz:ℕ) (i:ℕ->ℕ->List J->Bool) (ws:List J)
  (a b:J) (pm0 suf0:ℕ) (k l:List J) (h:m1) (tt:ℕ):Bool :=
 let pz0:=Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc));
  Bool.rec (motive:=fun _=>Bool) false
   (let zlo:=lor a.lo b.lo;
    let zhi:=lor a.hi b.hi;
    let zs1:=xor zlo zhi;
    let zs0:=land zlo zs1;
     Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool) false
       (let za0:=xor zs1 zs0;
        g5 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
         d7 l (C1 h) fun m=>d7 k m fun r=>i tt pz0 (nw::r))
       (j7 j tt ws))
      (beq (lor (lor pm0 suf0) zs0) m60))
   (beq (land pz0 f) f)
noncomputable def F1 (m m60 h e ls pz:ℕ) (j:ℕ->ℕ->List J->Bool) (ws:List J)
  (rem:m1) (f:List J) (pre0:ℕ):Bool :=
 m1.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun a _ l ih f pre0 =>
   c0
    (m1.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
     (fun b suf0 i ih2 k pm0 =>
      c0 (let tt:=land a.tt b.tt;Bool.rec (motive:=fun _=>Bool) false (E7 m60 h e pz j ws a b pm0 suf0 f k i tt) (h7 ls a.tt b.tt tt))
      (c0 (let tt:=lor a.tt b.tt;Bool.rec (motive:=fun _=>Bool) false (F0 m m60 h e pz j ws a b pm0 suf0 f k i tt) (h7 ls a.tt b.tt tt))
       (ih2 (b::k) (lor pm0 b.s0))))
     l [] pre0)
    (ih (a::f) (lor pre0 a.s0)))
  rem f pre0
noncomputable def B9 (q m60 e f j sz pz:ℕ) (i:ℕ->ℕ->List J->Bool) (ws:List J)
  (n:Bool) (a b:J) (pm0 suf0:ℕ) (o p:List J) (l:m1) (tt pz0 zlo zhi:ℕ):Bool :=
 let zs1:=xor zlo zhi;
 let zs0:=land zlo zs1;
 let h:=lor (lor pm0 suf0) zs0;
  let mkC (k:J->List J->Bool):Bool :=
   Bool.rec (motive:=fun _=>Bool) false
    (let za0:=xor zs1 zs0;
     Bool.rec (motive:=fun _=>Bool)
      (g4 f tt zlo zhi zs0 zs1 za0 a b fun nw =>
       d7 p (C1 l) fun m=>d7 o m fun r=>k nw r)
      (g5 f tt zlo zhi zs0 zs1 za0 a b fun nw =>
       d7 p (C1 l) fun m=>d7 o m fun r=>k nw r)
      n)
    (Bool.rec (motive:=fun _=>Bool) (j6 tt ws) (j7 q tt ws) n)
  c0 (Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>i tt pz0 (nw::r)) (beq h m60))
  (c0
   (Bool.rec (motive:=fun _=>Bool) false
    (let pza:=Nat.sub pz0 a.c;
     Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>i tt pza (nw::a::r)) (beq (land pza e) e))
    (beq (lor h a.s0) m60))
  (c0
   (Bool.rec (motive:=fun _=>Bool) false
    (let pzb:=Nat.sub pz0 b.c;
     Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>i tt pzb (nw::b::r)) (beq (land pzb e) e))
    (beq (lor h b.s0) m60))
   (Bool.rec (motive:=fun _=>Bool) false
    (let pzab:=Nat.sub (Nat.sub pz0 a.c) b.c;
     Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>i tt pzab (nw::a::b::r)) (beq (land pzab e) e))
    (ble (Nat.succ sz) j))))
noncomputable def J6 (l m60 e f h sz ls pz:ℕ) (k:ℕ->ℕ->List J->Bool) (ws:List J)
  (rem:m1) (i:List J) (pre0:ℕ):Bool :=
 m1.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun a _ n ih i pre0 =>
   c0
    (m1.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
     (fun b suf0 j ih2 m pm0 =>
      c0
       (let tt:=land a.tt b.tt;
        Bool.rec (motive:=fun _=>Bool) false
         (let pz0:=Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc));
          Bool.rec (motive:=fun _=>Bool) false
           (let zlo:=land a.lo b.lo;let zhi:=land a.hi b.hi;
            B9 l m60 e f h sz pz k ws false a b pm0 suf0 i m j tt pz0 zlo zhi)
           (beq (land pz0 e) e))
         (h7 ls a.tt b.tt tt))
      (c0
       (let tt:=lor a.tt b.tt;
        Bool.rec (motive:=fun _=>Bool) false
         (let pz0:=Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc));
          Bool.rec (motive:=fun _=>Bool) false
           (let zlo:=lor a.lo b.lo;let zhi:=lor a.hi b.hi;
            B9 l m60 e f h sz pz k ws true a b pm0 suf0 i m j tt pz0 zlo zhi)
           (beq (land pz0 e) e))
         (h7 ls a.tt b.tt tt))
       (ih2 (b::m) (lor pm0 b.s0))))
     n [] pre0)
    (ih (a::i) (lor pre0 a.s0)))
  rem i pre0
noncomputable def A4 (ls:ℕ)
  (j k:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d8->ℕ->Bool)
  (l2:d8):Bool :=
 let inFree (a:J) (e:List J) (rem:d8) (pre1 pre0:ℕ):Bool :=
  d8.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 f ih h pm1 pm0 =>
    c0 (let tt:=land a.tt b.tt;j a b pm1 suf1 pm0 suf0 e h f tt)
    (c0 (let tt:=lor a.tt b.tt;k a b pm1 suf1 pm0 suf0 e h f tt)
     (ih (b::h) (lor pm1 b.s1) (lor pm0 b.s0))))
   rem [] pre1 pre0
 let inLt (a:J) (e:List J) (rem:d8) (pre1 pre0:ℕ):Bool :=
  d8.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 f ih h pm1 pm0 =>
    c0
     (Bool.rec (motive:=fun _=>Bool)
      (let tt:=lor a.tt b.tt;
       Bool.rec (motive:=fun _=>Bool) (k a b pm1 suf1 pm0 suf0 e h f tt) false (ble tt ls))
      (c0 (let tt:=land a.tt b.tt;j a b pm1 suf1 pm0 suf0 e h f tt)
         (let tt:=lor a.tt b.tt;k a b pm1 suf1 pm0 suf0 e h f tt))
      (beq b.tt ls))
     (ih (b::h) (lor pm1 b.s1) (lor pm0 b.s0)))
   rem [] pre1 pre0
 let inGt (a:J) (e:List J) (rem:d8) (pre1 pre0:ℕ):Bool :=
  d8.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 f ih h pm1 pm0 =>
    c0
     (Bool.rec (motive:=fun _=>Bool)
      (Bool.rec (motive:=fun _=>Bool)
       (let tt:=land a.tt b.tt;
        Bool.rec (motive:=fun _=>Bool) (j a b pm1 suf1 pm0 suf0 e h f tt) false (ble tt ls))
       false (ble b.tt ls))
      (let tt:=land a.tt b.tt;j a b pm1 suf1 pm0 suf0 e h f tt)
      (beq b.tt ls))
    (c0 (let tt:=lor a.tt b.tt;k a b pm1 suf1 pm0 suf0 e h f tt)
     (ih (b::h) (lor pm1 b.s1) (lor pm0 b.s0))))
   rem [] pre1 pre0
 let inLtNE (a:J) (e:List J) (rem:d8) (pre1 pre0:ℕ):Bool :=
  d8.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 f ih h pm1 pm0 =>
    c0
     (let tt:=lor a.tt b.tt;
      Bool.rec (motive:=fun _=>Bool) (k a b pm1 suf1 pm0 suf0 e h f tt) false (ble tt ls))
     (ih (b::h) (lor pm1 b.s1) (lor pm0 b.s0)))
   rem [] pre1 pre0
 let inGtNE (a:J) (e:List J) (rem:d8) (pre1 pre0:ℕ):Bool :=
  d8.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 f ih h pm1 pm0 =>
    c0
     (Bool.rec (motive:=fun _=>Bool)
      (let tt:=land a.tt b.tt;
       Bool.rec (motive:=fun _=>Bool) (j a b pm1 suf1 pm0 suf0 e h f tt) false (ble tt ls))
      false (ble b.tt ls))
    (c0 (let tt:=lor a.tt b.tt;k a b pm1 suf1 pm0 suf0 e h f tt)
     (ih (b::h) (lor pm1 b.s1) (lor pm0 b.s0))))
   rem [] pre1 pre0
 Bool.rec (motive:=fun _=>Bool)
  (d8.rec (motive:=fun _=>Bool) false
   (fun a _ _ i _ =>
    Bool.rec (motive:=fun _=>Bool)
     (d8.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
      (fun a _ _ i ih e pre1 pre0 =>
       c0
        (Bool.rec (motive:=fun _=>Bool)
         (Bool.rec (motive:=fun _=>Bool)
          (inGt a e i pre1 pre0) (inLt a e i pre1 pre0) (ble a.tt ls))
         (inFree a e i pre1 pre0)
         (beq a.tt ls))
        (ih (a::e) (lor pre1 a.s1) (lor pre0 a.s0)))
      l2 [] 0 0)
     (c0 (inFree a [] i 0 0)
      (d8.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
       (fun a2 _ _ l ih e pre1 pre0 =>
        c0
         (Bool.rec (motive:=fun _=>Bool)
          (inGtNE a2 e l pre1 pre0) (inLtNE a2 e l pre1 pre0) (ble a2.tt ls))
         (ih (a2::e) (lor pre1 a2.s1) (lor pre0 a2.s0)))
       i [a] a.s1 a.s0))
     (beq a.tt ls))
   l2)
  (d8.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun a _ _ i ih e pre1 pre0 =>
    c0 (inFree a e i pre1 pre0) (ih (a::e) (lor pre1 a.s1) (lor pre0 a.s0)))
   l2 [] 0 0)
  (beq ls 0)
noncomputable def F9 (q m60 h e p ls pz:ℕ) (k:ℕ->ℕ->List J->Bool) (ws:List J) (l2:d8):Bool :=
 let bOneG (l:Bool) (a b:J) (pm1 suf1:ℕ) (i j:List J) (f:d8) (tt pz0 zlo zhi:ℕ):Bool :=
  let zs1:=xor zlo zhi;
  let n:=lor pm1 suf1;
  let o:=lor n zs1;
   c0
    (Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (let zs0:=land zlo zs1;
       let za0:=xor zs1 zs0;
        Bool.rec (motive:=fun _=>Bool)
         (g4 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
          d7 j (e7 f) fun m=>d7 i m fun r=>k tt pz0 (nw::r))
         (g5 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
          d7 j (e7 f) fun m=>d7 i m fun r=>k tt pz0 (nw::r))
         l)
      (Bool.rec (motive:=fun _=>Bool) (j6 tt ws) (j7 q tt ws) l))
     (beq o m60))
   (c0
    (Bool.rec (motive:=fun _=>Bool) false
     (let pza:=Nat.sub pz0 a.c;
      Bool.rec (motive:=fun _=>Bool) false
       (let zs0:=land zlo zs1;
        let za0:=xor zs1 zs0;
         Bool.rec (motive:=fun _=>Bool) false
          (Bool.rec (motive:=fun _=>Bool) false
           (Bool.rec (motive:=fun _=>Bool) false
            (Bool.rec (motive:=fun _=>Bool)
             (g4 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
              d7 j (e7 f) fun m=>d7 i m fun r=>k tt pza (nw::a::r))
             (g5 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
              d7 j (e7 f) fun m=>d7 i m fun r=>k tt pza (nw::a::r))
             l)
            (Bool.rec (motive:=fun _=>Bool) (j6 tt ws) (j7 q tt ws) l))
           (B5 m60 zs0 zs1 za0 a i j f))
          (v0 m60 n zs0 za0 a.s0 a.a0))
       (beq (land pza h) h))
     (beq (lor o a.s1) m60))
   (c0
    (Bool.rec (motive:=fun _=>Bool) false
     (let pzb:=Nat.sub pz0 b.c;
      Bool.rec (motive:=fun _=>Bool) false
       (let zs0:=land zlo zs1;
        let za0:=xor zs1 zs0;
         Bool.rec (motive:=fun _=>Bool) false
          (Bool.rec (motive:=fun _=>Bool) false
           (Bool.rec (motive:=fun _=>Bool) false
            (Bool.rec (motive:=fun _=>Bool)
             (g4 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
              d7 j (e7 f) fun m=>d7 i m fun r=>k tt pzb (nw::b::r))
             (g5 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
              d7 j (e7 f) fun m=>d7 i m fun r=>k tt pzb (nw::b::r))
             l)
            (Bool.rec (motive:=fun _=>Bool) (j6 tt ws) (j7 q tt ws) l))
           (B5 m60 zs0 zs1 za0 b i j f))
          (v0 m60 n zs0 za0 b.s0 b.a0))
       (beq (land pzb h) h))
     (beq (lor o b.s1) m60))
    (Bool.rec (motive:=fun _=>Bool) false
     (let zs0:=land zlo zs1;
      Bool.rec (motive:=fun _=>Bool) false
       (let pzab:=Nat.sub (Nat.sub pz0 a.c) b.c;
        Bool.rec (motive:=fun _=>Bool) false
         (Bool.rec (motive:=fun _=>Bool) false
          (let za0:=xor zs1 zs0;
           Bool.rec (motive:=fun _=>Bool)
            (g4 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
             d7 j (e7 f) fun m=>d7 i m fun r=>k tt pzab (nw::a::b::r))
            (g5 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
             d7 j (e7 f) fun m=>d7 i m fun r=>k tt pzab (nw::a::b::r))
            l)
          (Bool.rec (motive:=fun _=>Bool) (j6 tt ws) (j7 q tt ws) l))
         (beq (land pzab h) h))
       (beq (lor p zs0) m60))
     (beq (lor p zs1) m60))))
 let s (a b:J) (pm1 suf1 _ _:ℕ) (i j:List J) (f:d8) (tt:ℕ):Bool :=
  let pz0:=Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc));
   Bool.rec (motive:=fun _=>Bool) false
    (let zlo:=land a.lo b.lo;
     let zhi:=land a.hi b.hi;
      bOneG false a b pm1 suf1 i j f tt pz0 zlo zhi)
    (beq (land pz0 h) h)
 let t (a b:J) (pm1 suf1 _ _:ℕ) (i j:List J) (f:d8) (tt:ℕ):Bool :=
  let pz0:=Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc));
   Bool.rec (motive:=fun _=>Bool) false
    (let zlo:=lor a.lo b.lo;
     let zhi:=lor a.hi b.hi;
      bOneG true a b pm1 suf1 i j f tt pz0 zlo zhi)
    (beq (land pz0 h) h)
 A4 ls s t l2
noncomputable def F8 (o m60 h e ls pz:ℕ) (k:ℕ->ℕ->List J->Bool) (ws:List J) (l2:d8):Bool :=
 let bOneG (l:Bool) (a b:J) (pm1 suf1 pm0 suf0:ℕ) (i j:List J) (f:d8) (tt pz0 zlo zhi:ℕ):Bool :=
  let zs1:=xor zlo zhi;
  let zs0:=land zlo zs1;
  let base0:=lor (lor pm0 suf0) zs0;
   c0
    (let n:=lor pm1 suf1;
     Bool.rec (motive:=fun _=>Bool) false
      (let za0:=xor zs1 zs0;
       Bool.rec (motive:=fun _=>Bool) false
        (Bool.rec (motive:=fun _=>Bool) false
         (Bool.rec (motive:=fun _=>Bool) false
          (Bool.rec (motive:=fun _=>Bool)
           (g4 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
            d7 j (e7 f) fun m=>d7 i m fun r=>k tt pz0 (nw::r))
           (g5 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
            d7 j (e7 f) fun m=>d7 i m fun r=>k tt pz0 (nw::r))
           l)
          (Bool.rec (motive:=fun _=>Bool) (j6 tt ws) (j7 o tt ws) l))
         (J0 m60 zs0 zs1 za0 i j f))
        (c0 (beq (lor n zs0) m60) (beq (lor n za0) m60)))
      (beq (lor n zs1) m60))
   (c0
    (Bool.rec (motive:=fun _=>Bool) false
     (let pza:=Nat.sub pz0 a.c;
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool) false
        (let za0:=xor zs1 zs0;
         Bool.rec (motive:=fun _=>Bool)
          (g4 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           d7 j (e7 f) fun m=>d7 i m fun r=>k tt pza (nw::a::r))
          (g5 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           d7 j (e7 f) fun m=>d7 i m fun r=>k tt pza (nw::a::r))
          l)
        (Bool.rec (motive:=fun _=>Bool) (j6 tt ws) (j7 o tt ws) l))
       (beq (land pza h) h))
     (beq (lor base0 a.s0) m60))
    (Bool.rec (motive:=fun _=>Bool) false
     (let pzb:=Nat.sub pz0 b.c;
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool) false
        (let za0:=xor zs1 zs0;
         Bool.rec (motive:=fun _=>Bool)
          (g4 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           d7 j (e7 f) fun m=>d7 i m fun r=>k tt pzb (nw::b::r))
          (g5 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           d7 j (e7 f) fun m=>d7 i m fun r=>k tt pzb (nw::b::r))
          l)
        (Bool.rec (motive:=fun _=>Bool) (j6 tt ws) (j7 o tt ws) l))
       (beq (land pzb h) h))
     (beq (lor base0 b.s0) m60)))
 let p (a b:J) (pm1 suf1 pm0 suf0:ℕ) (i j:List J) (f:d8) (tt:ℕ):Bool :=
  let pz0:=Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc));
   Bool.rec (motive:=fun _=>Bool) false
    (let zlo:=land a.lo b.lo;let zhi:=land a.hi b.hi;
     bOneG false a b pm1 suf1 pm0 suf0 i j f tt pz0 zlo zhi)
    (beq (land pz0 h) h)
 let q (a b:J) (pm1 suf1 pm0 suf0:ℕ) (i j:List J) (f:d8) (tt:ℕ):Bool :=
  let pz0:=Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc));
   Bool.rec (motive:=fun _=>Bool) false
    (let zlo:=lor a.lo b.lo;let zhi:=lor a.hi b.hi;
     bOneG true a b pm1 suf1 pm0 suf0 i j f tt pz0 zlo zhi)
    (beq (land pz0 h) h)
 A4 ls p q l2
noncomputable def G0 (s m60 e h ls pz:ℕ) (chkS4:Bool) (i:ℕ->ℕ->List J->Bool) (ws:List J) (l2:d8):Bool :=
 let bOneG (o:Bool) (a b:J) (pm1 suf1:ℕ) (l n:List J) (f:d8) (tt pz0 zlo zhi:ℕ):Bool :=
  let zs1:=xor zlo zhi;
  let j:=lor (lor pm1 suf1) zs1;
   let mkC (k:J->List J->Bool):Bool :=
    Bool.rec (motive:=fun _=>Bool) false
     (let zs0:=land zlo zs1;
      let za0:=xor zs1 zs0;
       Bool.rec (motive:=fun _=>Bool)
        (g4 h tt zlo zhi zs0 zs1 za0 a b fun nw =>
         d7 n (e7 f) fun m=>d7 l m fun r=>k nw r)
        (g5 h tt zlo zhi zs0 zs1 za0 a b fun nw =>
         d7 n (e7 f) fun m=>d7 l m fun r=>k nw r)
        o)
     (Bool.rec (motive:=fun _=>Bool) (j6 tt ws) (j7 s tt ws) o)
   c0 (Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>i tt pz0 (nw::r)) (beq j m60))
   (c0
    (Bool.rec (motive:=fun _=>Bool) false
     (let pza:=Nat.sub pz0 a.c;
      Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>i tt pza (nw::a::r)) (beq (land pza e) e))
     (beq (lor j a.s1) m60))
   (c0
    (Bool.rec (motive:=fun _=>Bool) false
     (let pzb:=Nat.sub pz0 b.c;
      Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>i tt pzb (nw::b::r)) (beq (land pzb e) e))
     (beq (lor j b.s1) m60))
    (let pzab:=Nat.sub (Nat.sub pz0 a.c) b.c;
     Bool.rec (motive:=fun _=>Bool) false
      (mkC fun nw r =>
       Bool.rec (motive:=fun _=>Bool)
        (i tt pzab (nw::a::b::r))
        (Bool.rec (motive:=fun _=>Bool) false (i tt pzab (nw::a::b::r)) (q2 m60 (nw::a::b::r)))
        chkS4)
      (beq (land pzab e) e))))
 let p (a b:J) (pm1 suf1 _ _:ℕ) (l n:List J) (f:d8) (tt:ℕ):Bool :=
  let pz0:=Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc));
   Bool.rec (motive:=fun _=>Bool) false
    (let zlo:=land a.lo b.lo;let zhi:=land a.hi b.hi;
     bOneG false a b pm1 suf1 l n f tt pz0 zlo zhi)
    (beq (land pz0 e) e)
 let q (a b:J) (pm1 suf1 _ _:ℕ) (l n:List J) (f:d8) (tt:ℕ):Bool :=
  let pz0:=Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc));
   Bool.rec (motive:=fun _=>Bool) false
    (let zlo:=lor a.lo b.lo;let zhi:=lor a.hi b.hi;
     bOneG true a b pm1 suf1 l n f tt pz0 zlo zhi)
    (beq (land pz0 e) e)
 A4 ls p q l2
noncomputable def J9 (k target m60 i f nk:ℕ)
  (h:ℕ->ℕ->List J->Bool) (ls pz:ℕ) (ws:List J):Bool :=
 let sz:=f8 ws;
  let e:=Nat.succ nk;
   c0 (s5 target ws)
    (Bool.rec (motive:=fun _=>Bool) false
     (K6 ws fun j l0 =>
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool)
        (J6 k m60 i f e sz ls pz h ws l0 [] 0)
        (F1 k m60 i f ls pz h ws l0 [] 0)
        (beq sz (Nat.succ e)))
       (beq j m60))
     (ble sz (Nat.succ e)))
noncomputable def K2 (j target m60 i h nk:ℕ)
  (k next1:ℕ->ℕ->List J->Bool) (ls pz:ℕ) (ws:List J):Bool :=
 let sz:=f8 ws;
  let f:=Nat.succ nk;
   c0 (s5 target ws)
    (Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool)
      (Bool.rec (motive:=fun _=>Bool)
       (Bool.rec (motive:=fun _=>Bool)
        (K7 ws fun e l2 =>
         c0 (G0 j m60 i h ls pz (beq (Nat.succ (Nat.succ sz)) f) next1 ws l2)
           (A5 j m60 i e ls pz true k ws ws []))
        (K7 ws fun e l2 =>
         c0 (F9 j m60 i h e ls pz next1 ws l2)
           (A5 j m60 i e ls pz true k ws ws []))
        (beq (Nat.succ sz) f))
       (K7 ws fun e l2 =>
        c0 (F8 j m60 i h ls pz next1 ws l2)
          (A5 j m60 i e ls pz false k ws ws []))
       (beq sz f))
      (K6 ws fun e l0 =>
       Bool.rec (motive:=fun _=>Bool) false
        (F1 j m60 i h ls pz k ws l0 [] 0)
        (beq e m60))
      (beq sz (Nat.succ f)))
     (ble sz (Nat.succ f)))
noncomputable def u4 (i target f m60 h:ℕ) :
  ℕ->(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool) :=
 let e:=shiftRight h 5;
  Nat.rec (motive:=fun _=>(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool))
   (fun _ _ ws=>s5 target ws,fun _ _ ws=>s5 target ws)
   (fun k ih =>
    Nat.rec (motive:=fun _=>(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool))
     (fun _ _ ws=>t1 false target f ws,fun _ _ ws=>t1 true target f ws)
     (fun k1 _ =>
      Nat.rec (motive:=fun _=>(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool))
       (fun _ _ ws=>w6 false i target f ws,fun _ _ ws=>w6 true i target f ws)
       (fun k2 _ =>
        Prod.rec (motive:=fun _=>(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool))
         (fun ih0 ih1 =>
          (J9 i target m60 h e (Nat.succ (Nat.succ k2)) ih0,
           K2 i target m60 h e (Nat.succ (Nat.succ k2)) ih0 ih1))
         ih)
       k1)
     k)
noncomputable def i9 (h target e m60 f:ℕ) (k:ℕ) (nb:Bool) (ls pz:ℕ) (ws:List J):Bool :=
 if nb then (u4 h target e m60 f k).2 ls pz ws
 else (u4 h target e m60 f k).1 ls pz ws
theorem I8 (f target h m60 e k:ℕ) :
  u4 f target h m60 e (k+3) =
   (J9 f target m60 e (shiftRight e 5) (k+2)
    (u4 f target h m60 e (k+2)).1,
    K2 f target m60 e (shiftRight e 5) (k+2)
    (u4 f target h m60 e (k+2)).1
    (u4 f target h m60 e (k+2)).2):=by
 rfl
def y8 (m60:ℕ) (chkT chkS:Bool) (ls pz:ℕ) (c:List J):List g6 :=
 if chkT then (if beq (b8 false c) m60 then [⟨ls,pz,c⟩] else [])
 else if chkS then (if q2 m60 c then [⟨ls,pz,c⟩] else [])
 else [⟨ls,pz,c⟩]
def j1 (l m60 f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List J)
  (a b:J) (sa sb pmCut:ℕ) (r k:List J) (h:Bool):List g6 :=
 let tt:=if h then lor a.tt b.tt else land a.tt b.tt
 if !h7 ls a.tt b.tt tt then [] else
 let pz0:=if h then Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))
       else Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc))
 if !beq (land pz0 f) f then [] else
 if !(if h then j7 l tt ws else j6 tt ws) then [] else
 let x:=if h then land a.a b.a else lor a.a b.a
 let y:=if h then lor a.b b.b else land a.b b.b
 let zc:=lor x y
 let j:=shiftRight f 5
 let znc:=xor j zc
 let zlo:=if h then lor a.lo b.lo else land a.lo b.lo
 let zhi:=if h then lor a.hi b.hi else land a.hi b.hi
 let zs1:=xor zlo zhi
 let zs0:=land zlo zs1
 let za0:=xor zs1 zs0
 let nw:J:=⟨tt,zlo,zhi,zs0,zs1,za0,x,y,zc,znc⟩
 let other:=lor pmCut (b8 d k)
 let i:=lor other (if d then zs1 else zs0)
 (if ble (Nat.sub sz 1) e&&beq i m60 &&
   (!(d&&beq sz e)||(beq (lor other zs0) m60||beq (lor other za0) m60))
  then y8 m60 false (d&&beq sz e) tt pz0 (nw::r) else []) ++
 (let pza:=Nat.sub pz0 a.c
  if ble sz e&&beq (land pza f) f &&
   ((d&&beq sz e)||beq (lor i sa) m60) &&
   (!(d&&beq (Nat.succ sz) e)||v0 m60 other zs0 za0 a.s0 a.a0)
  then y8 m60 (d&&beq sz e) (d&&beq (Nat.succ sz) e) tt pza (nw::a::r) else []) ++
 (let pzb:=Nat.sub pz0 b.c
  if ble sz e&&beq (land pzb f) f &&
   ((d&&beq sz e)||beq (lor i sb) m60) &&
   (!(d&&beq (Nat.succ sz) e)||v0 m60 other zs0 za0 b.s0 b.a0)
  then y8 m60 (d&&beq sz e) (d&&beq (Nat.succ sz) e) tt pzb (nw::b::r) else []) ++
 (let pzab:=Nat.sub (Nat.sub pz0 a.c) b.c
  if ble (Nat.succ sz) e&&beq (land pzab f) f
  then y8 m60 (d&&beq (Nat.succ sz) e) (d&&beq (Nat.succ (Nat.succ sz)) e) tt pzab (nw::a::b::r) else [])
def j2 (i m60 f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List J) (a:J) (sa:ℕ) (j:List J) :
  List J->List J->ℕ->List g6
 | [],_,_=>[]
 | b::h,k,pmCut =>
  let sb:=e1 d b
  let r:=g3 j k h
  j1 i m60 f d e sz ls pz ws a b sa sb pmCut r h false ++
  j1 i m60 f d e sz ls pz ws a b sa sb pmCut r h true ++
  j2 i m60 f d e sz ls pz ws a sa j h (b::k) (lor pmCut sb)
def i0 (h m60 f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List J):List J->List J->ℕ->List g6
 | [],_,_=>[]
 | a::rest,i,preCut =>
  let sa:=e1 d a
  j2 h m60 f d e sz ls pz ws a sa i rest [] preCut ++
  i0 h m60 f d e sz ls pz ws rest (a::i) (lor preCut sa)
def B8 (i m60 e:ℕ) (f sz ls pz:ℕ) (ws:List J) (a:J) (h:ℕ) (r j:List J):List g6 :=
 let tt:=xor i a.tt
 if !y9 ls a.tt tt then [] else
 let pz0:=Nat.sub pz a.c
 if !beq (land pz0 e) e then [] else
 if !r5 i tt ws then [] else
 let zlo:=xor m60 a.lo
 let zhi:=xor m60 a.hi
 let nw:J:=⟨tt,zlo,zhi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
 let baseZ0:=lor (lor h (b8 false j)) a.a0
 (if ble sz f&&beq baseZ0 m60 then [⟨tt,pz0,nw::r⟩] else []) ++
 (let pza:=Nat.sub pz0 a.c
  if ble (Nat.succ sz) f&&beq (land pza e) e&&beq (lor baseZ0 a.s0) m60
  then [⟨tt,pza,nw::a::r⟩] else [])
def t4 (i m60 h:ℕ) (f sz ls pz:ℕ) (ws:List J):List J->List J->ℕ->List g6
 | [],_,_=>[]
 | a::post,j,e =>
  B8 i m60 h f sz ls pz ws a e (j.reverse++post) post ++
  t4 i m60 h f sz ls pz ws post (a::j) (lor e a.s0)
def m0 (h m60 f nk:ℕ) (p:Bool×g6):List (Bool×g6) :=
 let sz:=f8 p.2.ws
 let e:=Nat.succ nk
 if !p.1||beq sz (Nat.succ e) then
  if beq (b8 false p.2.ws) m60 then
   (i0 h m60 f false e sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
  else []
 else
  (i0 h m60 f true e sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(true,s)) ++
  (t4 h m60 f e sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
lemma j9 {α:Type} (c:Bool) (l:List α) (f:α->Bool) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c <;> simp
lemma k0 (m60:ℕ) (chkT chkS:Bool) (ls pz:ℕ) (c:List J) (f:g6->Bool) :
  (y8 m60 chkT chkS ls pz c).any f =
   if chkT then (beq (b8 false c) m60&&f ⟨ls,pz,c⟩)
   else if chkS then (q2 m60 c&&f ⟨ls,pz,c⟩)
   else f ⟨ls,pz,c⟩:=by
 unfold y8;cases chkT <;> cases chkS <;> cases beq (b8 false c) m60 <;> cases q2 m60 c <;> simp
lemma I3 (nw a b:J) (f h e:List J) :
  b8 false (nw::a::b::g3 f h e) =
   lor (b5 (f.reverse++a::(h.reverse++b::e))) nw.s0:=by
 simp only [g3,l7,m3,y0,Q8,e1,d6,g9];apply ar;intro r;simp only [aq]
 cases nw.s0.testBit r <;> cases a.s0.testBit r <;> cases b.s0.testBit r <;>
 cases (b8 false f).testBit r <;> cases (b8 false h).testBit r <;> cases (b8 false e).testBit r <;> rfl
lemma x7 (nw a:J) (f h e:List J) :
  b8 false (nw::a::g3 f h e) =
   lor (lor (lor (lor (b5 f) (b5 h)) (b5 e)) nw.s0) a.s0:=by
 simp only [g3,l7,m3,y0,Q8,e1,d6,g9];apply ar;intro r;simp only [aq]
 cases nw.s0.testBit r <;> cases a.s0.testBit r <;>
 cases (b8 false f).testBit r <;> cases (b8 false h).testBit r <;> cases (b8 false e).testBit r <;> rfl
theorem Ry (p m60 f e ls pz:ℕ) (m:ℕ->ℕ->List J->Bool)
  (ws:List J) (a b:J) (pm0:ℕ) (n o i:List J) :
  (Bool.rec (motive:=fun _=>Bool) false
   (E7 m60 f (shiftRight f 5) pz m ws a b pm0 (b5 i) n o (q3 i) (land a.tt b.tt))
   (h7 ls a.tt b.tt (land a.tt b.tt))) =
  (j1 p m60 f false e (Nat.succ e) ls pz ws a b a.s0 b.s0 pm0 (g3 n o i) i false).any
   (fun s=>m s.ls s.pz s.ws):=by
 unfold E7 g4 j1 g3;simp only [a6,d6,j5,Q1,l7,k0,aj,ac,↓reduceIte];have l:ble (Nat.sub (Nat.succ e) 1) e=true:=Nat.ble_eq.mpr (by change e.succ - 1 <= e;omega)
 have k:ble (Nat.succ e) e=false:=by
  cases h:ble (Nat.succ e) e
  . rfl
  . have:=Nat.ble_eq.mp h;omega
 have j:ble (Nat.succ (Nat.succ e)) e=false:=by
  cases h:ble (Nat.succ (Nat.succ e)) e
  . rfl
  . have:=Nat.ble_eq.mp h;omega
 cases h7 ls a.tt b.tt (land a.tt b.tt)
 . simp
 . simp only [↓reduceIte,ag,ac]
   cases beq (land (Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc))) f) f
   . simp
   . simp only [↓reduceIte,ag,ac]
     cases j6 (land a.tt b.tt) ws
     . simp [l,k,j]
     . simp only [↓reduceIte,ag,ac,l,k,j,
        ai,aj,ah,ak,al,an,
        ao,List.any_nil,Bool.or_false,j9,k0]
       cases beq (lor (lor pm0 (b8 false i)) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) m60 <;> simp
theorem Sf (m m60 f e ls pz:ℕ) (n:ℕ->ℕ->List J->Bool)
  (ws:List J) (a b:J) (pm0:ℕ) (o p i:List J) :
  (Bool.rec (motive:=fun _=>Bool) false
   (F0 m m60 f (shiftRight f 5) pz n ws a b pm0 (b5 i) o p (q3 i) (lor a.tt b.tt))
   (h7 ls a.tt b.tt (lor a.tt b.tt))) =
  (j1 m m60 f false e (Nat.succ e) ls pz ws a b a.s0 b.s0 pm0 (g3 o p i) i true).any
   (fun s=>n s.ls s.pz s.ws):=by
 unfold F0 g5 j1 g3;simp only [a6,d6,j5,Q1,l7,k0,aj,ac,↓reduceIte];have l:ble (Nat.sub (Nat.succ e) 1) e=true:=Nat.ble_eq.mpr (by change e.succ - 1 <= e;omega)
 have k:ble (Nat.succ e) e=false:=by
  cases h:ble (Nat.succ e) e
  . rfl
  . have:=Nat.ble_eq.mp h;omega
 have j:ble (Nat.succ (Nat.succ e)) e=false:=by
  cases h:ble (Nat.succ (Nat.succ e)) e
  . rfl
  . have:=Nat.ble_eq.mp h;omega
 cases h7 ls a.tt b.tt (lor a.tt b.tt)
 . simp
 . simp only [↓reduceIte,ag,ac]
   cases beq (land (Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))) f) f
   . simp
   . simp only [↓reduceIte,ag,ac]
     cases j7 m (lor a.tt b.tt) ws
     . simp [l,k,j]
     . simp only [↓reduceIte,ag,ac,l,k,j,
        ai,aj,ah,ak,al,an,
        ao,List.any_nil,Bool.or_false,j9,k0]
       cases beq (lor (lor pm0 (b8 false i)) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) m60 <;> simp
theorem I9 (k m60 e f ls pz:ℕ) (h:ℕ->ℕ->List J->Bool) (ws:List J) :
  ∀ rem i pre0,
   F1 k m60 e (shiftRight e 5) ls pz h ws (q3 rem) i pre0 =
    (i0 k m60 e false f (Nat.succ f) ls pz ws rem i pre0).any (fun s=>h s.ls s.pz s.ws):=by
 have m:∀ a i rem l pm0,
   m1.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
    (fun b suf0 j ih2 l pm0 =>
     c0 (d9 (land a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) false (E7 m60 e (shiftRight e 5) pz h ws a b pm0 suf0 i l j tt) (h7 ls a.tt b.tt tt))
     (c0 (d9 (lor a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) false (F0 k m60 e (shiftRight e 5) pz h ws a b pm0 suf0 i l j tt) (h7 ls a.tt b.tt tt))
      (ih2 (b::l) (lor pm0 b.s0))))
    (q3 rem) l pm0 =
   (j2 k m60 e false f (Nat.succ f) ls pz ws a a.s0 i rem l pm0).any (fun s=>h s.ls s.pz s.ws):=by
  intro a i rem;induction rem with
  | nil=>intro _ _;rfl
  | cons b j ih =>
   intro l pm0
   change c0 (d9 (land a.tt b.tt) fun tt=>Bool.rec false (E7 m60 e (shiftRight e 5) pz h ws a b pm0 (b5 j) i l (q3 j) tt) (h7 ls a.tt b.tt tt))
    (c0 (d9 (lor a.tt b.tt) fun tt=>Bool.rec false (F0 k m60 e (shiftRight e 5) pz h ws a b pm0 (b5 j) i l (q3 j) tt) (h7 ls a.tt b.tt tt))
     _)=_
   rw [d4,d4,ih];simp only [j2,e1,ao];rw [Bool.or_assoc];congr 1
   . rw [a6];simpa only [g3,List.append_assoc] using Ry k m60 e f ls pz h ws a b pm0 i l j
   . congr 1;rw [a6];simpa only [g3,List.append_assoc] using Sf k m60 e f ls pz h ws a b pm0 i l j
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a n ih =>
  intro i pre0
  conv_lhs=>unfold F1
  change c0 _ (F1 k m60 e (shiftRight e 5) ls pz h ws (q3 n) (a::i) (lor pre0 a.s0))=_;rw [d4,ih];simp only [i0,e1,ao];congr 1;exact m a i n [] pre0
theorem Bm (j m60 e f sz ls pz:ℕ) (m:ℕ->ℕ->List J->Bool) (ws:List J)
  (r:sz <= f) :
  ∀ rem k pre0,
   J6 j m60 e (shiftRight e 5) f sz ls pz m ws (q3 rem) k pre0 =
    (i0 j m60 e false f sz ls pz ws rem k pre0).any (fun s=>m s.ls s.pz s.ws):=by
 have q:ble (Nat.sub sz 1) f=true:=Nat.ble_eq.mpr (by change sz - 1 <= f;omega);have p:ble sz f=true:=Nat.ble_eq.mpr r
 have o:∀ (i:Bool) (a b:J) (pm0:ℕ) (k l h:List J),
   (Bool.rec (motive:=fun _=>Bool) false
    (d9 (Nat.sub pz (if i then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
     Bool.rec (motive:=fun _=>Bool) false
      (d9 (if i then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
       d9 (if i then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
        B9 j m60 e (shiftRight e 5) f sz pz m ws i a b pm0 (b5 h) k l (q3 h)
         (if i then lor a.tt b.tt else land a.tt b.tt) pz0 zlo zhi)
      (beq (land pz0 e) e))
    (h7 ls a.tt b.tt (if i then lor a.tt b.tt else land a.tt b.tt))) =
   (j1 j m60 e false f sz ls pz ws a b a.s0 b.s0 pm0 (g3 k l h) h i).any (fun s=>m s.ls s.pz s.ws):=by
  intro i a b pm0 k l h;unfold B9 g4 g5 j1 g3
  simp only [a6,d6,j5,d4,Q1,l7,q,p,
   aj,ai,ah,ak,al,an]
  cases i <;> simp only [↓reduceIte,ac]
  . cases h7 ls a.tt b.tt (land a.tt b.tt)
    . simp
    . simp only [↓reduceIte,ag,ac]
      cases beq (land (Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
      . simp
      . simp only [↓reduceIte,ag,ac]
        cases j6 (land a.tt b.tt) ws
        . simp
        . simp only [↓reduceIte,ag,ac,ao,j9,k0,Bool.or_assoc];have hd:∀ (b1 c:Bool),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1 <;> simp
          simp only [hd,Bool.and_assoc];congr 1;congr 1
          . rw [Bool.and_left_comm]
          . congr 1
            . rw [Bool.and_left_comm]
  . cases h7 ls a.tt b.tt (lor a.tt b.tt)
    . simp
    . simp only [↓reduceIte,ag,ac]
      cases beq (land (Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
      . simp
      . simp only [↓reduceIte,ag,ac]
        cases j7 j (lor a.tt b.tt) ws
        . simp
        . simp only [↓reduceIte,ag,ac,ao,j9,k0,Bool.or_assoc];have hd:∀ (b1 c:Bool),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1 <;> simp
          simp only [hd,Bool.and_assoc];congr 1;congr 1
          . rw [Bool.and_left_comm]
          . congr 1
            . rw [Bool.and_left_comm]
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a n ih =>
  intro k pre0
  conv_lhs=>unfold J6
  change c0 _ (J6 j m60 e (shiftRight e 5) f sz ls pz m ws (q3 n) (a::k) (lor pre0 a.s0))=_;rw [d4,ih];simp only [i0,e1,ao];congr 1;clear ih
  have t:∀ rem2 l pm0,
    m1.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
     (fun b suf0 h ih2 l pm0 =>
      c0
       (d9 (land a.tt b.tt) fun tt =>
        Bool.rec (motive:=fun _=>Bool) false
         (d9 (Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
          Bool.rec (motive:=fun _=>Bool) false
           (d9 (land a.lo b.lo) fun zlo=>d9 (land a.hi b.hi) fun zhi =>
            B9 j m60 e (shiftRight e 5) f sz pz m ws false a b pm0 suf0 k l h tt pz0 zlo zhi)
           (beq (land pz0 e) e))
         (h7 ls a.tt b.tt tt))
      (c0
       (d9 (lor a.tt b.tt) fun tt =>
        Bool.rec (motive:=fun _=>Bool) false
         (d9 (Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))) fun pz0 =>
          Bool.rec (motive:=fun _=>Bool) false
           (d9 (lor a.lo b.lo) fun zlo=>d9 (lor a.hi b.hi) fun zhi =>
            B9 j m60 e (shiftRight e 5) f sz pz m ws true a b pm0 suf0 k l h tt pz0 zlo zhi)
           (beq (land pz0 e) e))
         (h7 ls a.tt b.tt tt))
       (ih2 (b::l) (lor pm0 b.s0))))
     (q3 rem2) l pm0 =
    (j2 j m60 e false f sz ls pz ws a a.s0 k rem2 l pm0).any (fun s=>m s.ls s.pz s.ws):=by
   intro rem2;induction rem2 with
   | nil=>intro _ _;rfl
   | cons b h ih2 =>
    intro l pm0;change c0 (d9 (land a.tt b.tt) _) (c0 (d9 (lor a.tt b.tt) _) _)=_;rw [d4,d4,ih2];simp only [j2,e1,ao,List.append_assoc];congr 1
    . rw [a6];have hF:=o false a b pm0 k l h;simp only [ac,↓reduceIte,g3,List.append_assoc] at hF;exact hF
    . congr 1;rw [a6];have hT:=o true a b pm0 k l h;simp only [ac,↓reduceIte,g3,List.append_assoc] at hT;exact hT
  exact t n [] pre0
theorem R1 (j m60 e k f sz ls pz:ℕ) (allowKeep:Bool)
  (l:ℕ->ℕ->List J->Bool) (ws:List J)
  (r:sz <= f) (t:allowKeep=ble (Nat.succ sz) f) :
  ∀ rem i,
   A5 j m60 e k ls pz allowKeep l ws rem i=true ->
    (t4 j m60 e f sz ls pz ws rem i (b5 i)).any (fun s=>l s.ls s.pz s.ws)=true:=by
 have o:ble sz f=true:=Nat.ble_eq.mpr r;intro rem;induction rem with
 | nil=>intro _ h;cases h
 | cons a m ih =>
  intro i h;change c0 _ (A5 j m60 e k ls pz allowKeep l ws m (a::i))=true at h;rw [d4,ad] at h;simp only [t4,ao,ad];rcases h with h1 | h2
  . left;unfold B8;simp only [a6,d6,j5,d4,l7] at h1
    by_cases hw:beq (lor k a.s1) m60=true
    . simp only [hw,↓reduceIte,a6,d6] at h1
      by_cases hp:y9 ls a.tt (xor j a.tt)=true
      . simp only [hp,↓reduceIte,a6,d6] at h1
        by_cases hg:beq (land (Nat.sub pz a.c) e) e=true
        . simp only [hg,↓reduceIte,a6,d6] at h1
          by_cases hf:r5 j (xor j a.tt) ws=true
          . simp only [hf,↓reduceIte,a6,d6,j5,d4,l7,ad] at h1
            simp only [hp,hg,hf,ag,ac,↓reduceIte,ao,
             j9,List.any_cons,List.any_nil,Bool.or_false,o,ai,
             <- t,l7,ad]
            rcases h1 with hd | hk
            . left
              by_cases hb:beq (lor (lor (b8 false i) (b8 false m)) a.a0) m60=true
              . simp only [hb,↓reduceIte] at hd;exact ae.mpr ⟨hb,hd⟩
              . simp only [hb,↓reduceIte] at hd;cases hd
            . right
              by_cases ha:allowKeep=true
              . simp only [ha,↓reduceIte,a6,d6] at hk
                by_cases n:beq (land (Nat.sub (Nat.sub pz a.c) a.c) e) e=true
                . simp only [n,↓reduceIte,a6,d6] at hk
                  by_cases p:beq (lor (lor (lor (b8 false i) (b8 false m)) a.a0) a.s0) m60=true
                  . simp only [p,↓reduceIte] at hk;exact ae.mpr ⟨ae.mpr ⟨ae.mpr ⟨ha,n⟩,p⟩,hk⟩
                  . simp only [p,↓reduceIte] at hk;cases hk
                . simp only [n,↓reduceIte] at hk;cases hk
              . simp only [ha,↓reduceIte] at hk;cases hk
          . simp only [hf,↓reduceIte] at h1;cases h1
        . simp only [hg,↓reduceIte] at h1;cases h1
      . simp only [hp,↓reduceIte] at h1;cases h1
    . simp only [hw,↓reduceIte] at h1;cases h1
  . right
    have q:b5 (a::i)=lor (b5 i) a.s0:=by
     change a.s0|||b5 i=b5 i|||a.s0;exact Nat.or_comm _ _
    rw [<- q];exact ih (a::i) h2
noncomputable abbrev O6 (h j:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d8->ℕ->Bool) (a:J) (i:List J) (l:d8) (e:List J) (pm1 pm0:ℕ):Bool :=
 d8.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 f ih e pm1 pm0 =>
   c0 (d9 (land a.tt b.tt) fun tt=>h a b pm1 suf1 pm0 suf0 i e f tt)
   (c0 (d9 (lor a.tt b.tt) fun tt=>j a b pm1 suf1 pm0 suf0 i e f tt) (ih (b::e) (lor pm1 b.s1) (lor pm0 b.s0)))) l e pm1 pm0
noncomputable abbrev Z8 (ls:ℕ) (j h:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d8->ℕ->Bool) (a:J) (i:List J) (l:d8) (e:List J) (pm1 pm0:ℕ):Bool :=
 d8.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 f ih e pm1 pm0 =>
   c0 (Bool.rec (motive:=fun _=>Bool)
    (d9 (lor a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (h a b pm1 suf1 pm0 suf0 i e f tt) false (ble tt ls))
    (c0 (d9 (land a.tt b.tt) fun tt=>j a b pm1 suf1 pm0 suf0 i e f tt) (d9 (lor a.tt b.tt) fun tt=>h a b pm1 suf1 pm0 suf0 i e f tt))
    (beq b.tt ls)) (ih (b::e) (lor pm1 b.s1) (lor pm0 b.s0))) l e pm1 pm0
noncomputable abbrev Z7 (ls:ℕ) (h j:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d8->ℕ->Bool) (a:J) (i:List J) (l:d8) (e:List J) (pm1 pm0:ℕ):Bool :=
 d8.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 f ih e pm1 pm0 =>
   c0 (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (d9 (land a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (h a b pm1 suf1 pm0 suf0 i e f tt) false (ble tt ls)) false (ble b.tt ls))
    (d9 (land a.tt b.tt) fun tt=>h a b pm1 suf1 pm0 suf0 i e f tt) (beq b.tt ls))
   (c0 (d9 (lor a.tt b.tt) fun tt=>j a b pm1 suf1 pm0 suf0 i e f tt) (ih (b::e) (lor pm1 b.s1) (lor pm0 b.s0)))) l e pm1 pm0
noncomputable abbrev V0 (ls:ℕ) (h:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d8->ℕ->Bool) (a:J) (i:List J) (l:d8) (e:List J) (pm1 pm0:ℕ):Bool :=
 d8.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 f ih e pm1 pm0 =>
   c0 (d9 (lor a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (h a b pm1 suf1 pm0 suf0 i e f tt) false (ble tt ls))
   (ih (b::e) (lor pm1 b.s1) (lor pm0 b.s0))) l e pm1 pm0
noncomputable abbrev U9 (ls:ℕ) (h j:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d8->ℕ->Bool) (a:J) (i:List J) (l:d8) (e:List J) (pm1 pm0:ℕ):Bool :=
 d8.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 f ih e pm1 pm0 =>
   c0 (Bool.rec (motive:=fun _=>Bool) (d9 (land a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (h a b pm1 suf1 pm0 suf0 i e f tt) false (ble tt ls)) false (ble b.tt ls))
   (c0 (d9 (lor a.tt b.tt) fun tt=>j a b pm1 suf1 pm0 suf0 i e f tt) (ih (b::e) (lor pm1 b.s1) (lor pm0 b.s0)))) l e pm1 pm0
noncomputable abbrev Mp (f i:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d8->ℕ->Bool) (l:d8) (e:List J) (pre1 pre0:ℕ):Bool :=
 d8.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun a _ _ h ih e pre1 pre0=>c0 (O6 f i a e h [] pre1 pre0) (ih (a::e) (lor pre1 a.s1) (lor pre0 a.s0))) l e pre1 pre0
noncomputable abbrev Mq (ls:ℕ) (e i:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d8->ℕ->Bool) (l:d8) (f:List J) (pre1 pre0:ℕ):Bool :=
 d8.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun a _ _ h ih f pre1 pre0 =>
   c0 (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (Z7 ls e i a f h [] pre1 pre0) (Z8 ls e i a f h [] pre1 pre0) (ble a.tt ls))
    (O6 e i a f h [] pre1 pre0) (beq a.tt ls)) (ih (a::f) (lor pre1 a.s1) (lor pre0 a.s0))) l f pre1 pre0
noncomputable abbrev Mr (ls:ℕ) (i h:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d8->ℕ->Bool) (l:d8) (f:List J) (pre1 pre0:ℕ):Bool :=
 d8.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun a2 _ _ e ih f pre1 pre0 =>
   c0 (Bool.rec (motive:=fun _=>Bool) (U9 ls i h a2 f e [] pre1 pre0) (V0 ls h a2 f e [] pre1 pre0) (ble a2.tt ls))
   (ih (a2::f) (lor pre1 a2.s1) (lor pre0 a2.s0))) l f pre1 pre0
theorem R0 (z m60 p l sz ls pz:ℕ) (t:ℕ->ℕ->List J->Bool) (ws:List J)
  (q v:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d8->ℕ->Bool)
  (z2:∀ a b e f i,
   ws=e.reverse++a::(f.reverse++b::i) ->
   h7 ls a.tt b.tt (land a.tt b.tt)=true ->
   q a b (lor (a7 e) (a7 f)) (a7 i) (lor (b5 e) (b5 f)) (b5 i) e f (e2 i) (land a.tt b.tt)=true ->
   (j1 z m60 p true l sz ls pz ws a b a.s1 b.s1 (lor (a7 e) (a7 f)) (g3 e f i) i false).any (fun s=>t s.ls s.pz s.ws)=true)
  (zg:∀ a b e f i,
   ws=e.reverse++a::(f.reverse++b::i) ->
   h7 ls a.tt b.tt (lor a.tt b.tt)=true ->
   v a b (lor (a7 e) (a7 f)) (a7 i) (lor (b5 e) (b5 f)) (b5 i) e f (e2 i) (lor a.tt b.tt)=true ->
   (j1 z m60 p true l sz ls pz ws a b a.s1 b.s1 (lor (a7 e) (a7 f)) (g3 e f i) i true).any (fun s=>t s.ls s.pz s.ws)=true) :
  A4 ls q v (e2 ws)=true ->
   (i0 z m60 p true l sz ls pz ws ws [] 0).any (fun s=>t s.ls s.pz s.ws)=true:=by
 have n:∀ (x:J) (xs:List J),lor (a7 xs) x.s1=a7 (x::xs):=fun x xs=>by
  change a7 xs|||x.s1=x.s1|||a7 xs;exact Nat.or_comm _ _
 have u:∀ (x:J) (xs:List J),lor (b5 xs) x.s0=b5 (x::xs):=fun x xs=>by
  change b5 xs|||x.s0=x.s0|||b5 xs;exact Nat.or_comm _ _
 have k:∀ (e f:List J) (b:J),lor (lor (a7 e) (a7 f)) b.s1=lor (a7 e) (a7 (b::f)):=fun e f b=>by
  change (a7 e|||a7 f)|||b.s1=a7 e|||(b.s1|||a7 f);rw [Nat.or_assoc,Nat.or_comm (a7 f) b.s1]
 have r:∀ (e f:List J) (b:J),lor (lor (b5 e) (b5 f)) b.s0=lor (b5 e) (b5 (b::f)):=fun e f b=>by
  change (b5 e|||b5 f)|||b.s0=b5 e|||(b.s0|||b5 f);rw [Nat.or_assoc,Nat.or_comm (b5 f) b.s0]
 have j:∀ x y:ℕ,ble x y=false->y < x:=by
  intro x y h;by_contra zs;have:=Nat.ble_eq.mpr (Nat.le_of_not_lt zs);rw [this] at h;cases h
 unfold A4;dsimp only
 have ze:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   (ls=0\/a.tt=ls) ->
   O6 q v a e (e2 rem) f (lor (a7 e) (a7 f)) (lor (b5 e) (b5 f))=true ->
   (j2 z m60 p true l sz ls pz ws a a.s1 e rem f (lor (a7 e) (a7 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ h;cases h
  | cons b i ih =>
   intro f m zm h
   change c0 (d9 (land a.tt b.tt) fun tt=>q a b (lor (a7 e) (a7 f)) (a7 i) (lor (b5 e) (b5 f)) (b5 i) e f (e2 i) tt)
    (c0 (d9 (lor a.tt b.tt) fun tt=>v a b (lor (a7 e) (a7 f)) (a7 i) (lor (b5 e) (b5 f)) (b5 i) e f (e2 i) tt) _)=true at h
   rw [d4,d4,a6,a6,ad,ad] at h;simp only [j2,e1,d6,ao,ad];rcases h with h1 | h2 | h3
   . left;left;exact z2 a b e f i m (m9 _ _ _ _ |>.mpr (by tauto)) h1
   . left;right;exact zg a b e f i m (m9 _ _ _ _ |>.mpr (by tauto)) h2
   . right;rw [k,r] at h3;rw [k];exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using m) zm h3
 have zt:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   Z8 ls q v a e (e2 rem) f (lor (a7 e) (a7 f)) (lor (b5 e) (b5 f))=true ->
   (j2 z m60 p true l sz ls pz ws a a.s1 e rem f (lor (a7 e) (a7 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ h;cases h
  | cons b i ih =>
   intro f m h;change c0 _ _=true at h;rw [d4,ad] at h;simp only [j2,e1,d6,ao,ad];rcases h with h1 | h2
   . simp only [d4,a6,d6] at h1
     by_cases zb:beq b.tt ls=true
     . simp only [zb,↓reduceIte,a6,ad] at h1;have zq:b.tt=ls:=Nat.beq_eq.mp zb;rcases h1 with ha1 | ho1
       . left;left;exact z2 a b e f i m (m9 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inl zq)))) ha1
       . left;right;exact zg a b e f i m (m9 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inl zq)))) ho1
     . simp only [zb,ac,↓reduceIte,a6,d6] at h1
       cases o:ble (lor a.tt b.tt) ls
       . simp only [o,ac,↓reduceIte,a6,d6] at h1;left;right;exact zg a b e f i m (m9 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (j _ _ o))))) h1
       . simp only [o,↓reduceIte] at h1;cases h1
   . right;rw [k,r] at h2;rw [k];exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using m) h2
 have zu:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   ls < a.tt ->
   Z7 ls q v a e (e2 rem) f (lor (a7 e) (a7 f)) (lor (b5 e) (b5 f))=true ->
   (j2 z m60 p true l sz ls pz ws a a.s1 e rem f (lor (a7 e) (a7 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ h;cases h
  | cons b i ih =>
   intro f m zi h;change c0 _ (c0 _ _)=true at h;rw [d4,d4,ad,ad] at h;simp only [j2,e1,d6,ao,ad];rcases h with h1 | h2 | h3
   . left;left;simp only [d4,a6,d6] at h1
     by_cases zb:beq b.tt ls=true
     . simp only [zb,↓reduceIte,a6] at h1;exact z2 a b e f i m (m9 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inl (Nat.beq_eq.mp zb))))) h1
     . simp only [zb,ac,↓reduceIte,a6,d6] at h1
       cases zj:ble b.tt ls
       . simp only [zj,ac,↓reduceIte] at h1
         cases zc:ble (land a.tt b.tt) ls
         . simp only [zc,ac,↓reduceIte] at h1;exact z2 a b e f i m (m9 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (j _ _ zc))))) h1
         . simp only [zc,↓reduceIte] at h1;cases h1
       . simp only [zj,↓reduceIte] at h1;cases h1
   . left;right;rw [a6] at h2;have z1:ls < lor a.tt b.tt:=lt_of_lt_of_le zi (Q6 a.tt b.tt);exact zg a b e f i m (m9 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr z1)))) h2
   . right;rw [k,r] at h3;rw [k];exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using m) zi h3
 have zo:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   V0 ls v a e (e2 rem) f (lor (a7 e) (a7 f)) (lor (b5 e) (b5 f))=true ->
   (j2 z m60 p true l sz ls pz ws a a.s1 e rem f (lor (a7 e) (a7 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ h;cases h
  | cons b i ih =>
   intro f m h;change c0 _ _=true at h;rw [d4,ad] at h;simp only [j2,e1,d6,ao,ad];rcases h with h1 | h2
   . simp only [d4,a6,d6] at h1
     cases o:ble (lor a.tt b.tt) ls
     . simp only [o,ac,↓reduceIte,a6,d6] at h1;left;right;exact zg a b e f i m (m9 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (j _ _ o))))) h1
     . simp only [o,↓reduceIte] at h1;cases h1
   . right;rw [k,r] at h2;rw [k];exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using m) h2
 have zp:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   ls < a.tt ->
   U9 ls q v a e (e2 rem) f (lor (a7 e) (a7 f)) (lor (b5 e) (b5 f))=true ->
   (j2 z m60 p true l sz ls pz ws a a.s1 e rem f (lor (a7 e) (a7 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ h;cases h
  | cons b i ih =>
   intro f m zi h;change c0 _ (c0 _ _)=true at h;rw [d4,d4,ad,ad] at h;simp only [j2,e1,d6,ao,ad];rcases h with h1 | h2 | h3
   . left;left;simp only [d4,a6,d6] at h1
     cases zj:ble b.tt ls
     . simp only [zj,ac,↓reduceIte,a6,d6] at h1
       cases zc:ble (land a.tt b.tt) ls
       . simp only [zc,ac,↓reduceIte] at h1;exact z2 a b e f i m (m9 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (j _ _ zc))))) h1
       . simp only [zc,↓reduceIte] at h1;cases h1
     . simp only [zj,↓reduceIte] at h1;cases h1
   . left;right;rw [a6] at h2;have z1:ls < lor a.tt b.tt:=lt_of_lt_of_le zi (Q6 a.tt b.tt);exact zg a b e f i m (m9 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr z1)))) h2
   . right;rw [k,r] at h3;rw [k];exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using m) zi h3
 have zf:∀ rem e,
   ws=e.reverse++rem ->
   ls=0 ->
   Mp q v (e2 rem) e (a7 e) (b5 e)=true ->
   (i0 z m60 p true l sz ls pz ws rem e (a7 e)).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro rem;induction rem with
  | nil=>intro _ _ _ h;cases h
  | cons a z0 ih =>
   intro e m zm h;change c0 _ _=true at h;rw [d4,ad] at h;simp only [i0,e1,d6,ao,ad];rcases h with h1 | h2
   . left;have za:a7 e=lor (a7 e) (a7 []):=by change a7 e=a7 e|||0;simp
     have zl:b5 e=lor (b5 e) (b5 []):=by change b5 e=b5 e|||0;simp
     rw [za,zl] at h1;rw [za];exact ze a e z0 [] (by simpa using m) (Or.inl zm) h1
   . right;rw [n,u] at h2;rw [n];exact ih (a::e) (by simpa [List.reverse_cons,List.append_assoc] using m) zm h2
 have zk:∀ rem e,
   ws=e.reverse++rem ->
   Mq ls q v (e2 rem) e (a7 e) (b5 e)=true ->
   (i0 z m60 p true l sz ls pz ws rem e (a7 e)).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro rem;induction rem with
  | nil=>intro _ _ h;cases h
  | cons a z0 ih =>
   intro e m h;change c0 _ _=true at h;rw [d4,ad] at h;simp only [i0,e1,d6,ao,ad];rcases h with h1 | h2
   . left;have za:a7 e=lor (a7 e) (a7 []):=by change a7 e=a7 e|||0;simp
     have zl:b5 e=lor (b5 e) (b5 []):=by change b5 e=b5 e|||0;simp
     rw [za,zl] at h1;rw [za];rw [d6] at h1
     by_cases zd:beq a.tt ls=true
     . simp only [zd,↓reduceIte] at h1;exact ze a e z0 [] (by simpa using m) (Or.inr (Nat.beq_eq.mp zd)) h1
     . simp only [zd,ac,↓reduceIte] at h1;rw [d6] at h1
       cases o:ble a.tt ls
       . simp only [o,ac,↓reduceIte] at h1;exact zu a e z0 [] (by simpa using m) (j _ _ o) h1
       . simp only [o,↓reduceIte] at h1;exact zt a e z0 [] (by simpa using m) h1
   . right;rw [n,u] at h2;rw [n];exact ih (a::e) (by simpa [List.reverse_cons,List.append_assoc] using m) h2
 have zn:∀ rem e,
   ws=e.reverse++rem ->
   Mr ls q v (e2 rem) e (a7 e) (b5 e)=true ->
   (i0 z m60 p true l sz ls pz ws rem e (a7 e)).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro rem;induction rem with
  | nil=>intro _ _ h;cases h
  | cons a2 zh ih =>
   intro e m h;change c0 _ _=true at h;rw [d4,ad] at h;simp only [i0,e1,d6,ao,ad];rcases h with h1 | h2
   . left;have za:a7 e=lor (a7 e) (a7 []):=by change a7 e=a7 e|||0;simp
     have zl:b5 e=lor (b5 e) (b5 []):=by change b5 e=b5 e|||0;simp
     rw [za,zl] at h1;rw [za];rw [d6] at h1
     cases o:ble a2.tt ls
     . simp only [o,ac,↓reduceIte] at h1;exact zp a2 e zh [] (by simpa using m) (j _ _ o) h1
     . simp only [o,↓reduceIte] at h1;exact zo a2 e zh [] (by simpa using m) h1
   . right;rw [n,u] at h2;rw [n];exact ih (a2::e) (by simpa [List.reverse_cons,List.append_assoc] using m) h2
 intro h;rw [d6] at h
 by_cases h0:beq ls 0=true
 . simp only [h0,↓reduceIte] at h;exact zf ws [] rfl (Nat.beq_eq.mp h0) h
 . simp only [h0,ac,↓reduceIte] at h
   cases ws with
   | nil=>cases h
   | cons a z0 =>
    change Bool.rec (motive:=fun _=>Bool) _ _ (beq a.tt ls)=true at h;rw [d6] at h
    by_cases zd:beq a.tt ls=true
    . simp only [zd,↓reduceIte] at h;rw [d4,ad] at h;simp only [i0,e1,d6,ao,ad];rcases h with h1 | h2
      . left;exact ze a [] z0 [] rfl (Or.inr (Nat.beq_eq.mp zd)) h1
      . right;have zv:a7 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have zw:b5 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zr:lor 0 a.s1=a7 [a]:=by change 0|||a.s1=a.s1|||0;simp
        rw [<- zv,<- zw] at h2;rw [zr];exact zn z0 [a] rfl h2
    . simp only [zd,ac,↓reduceIte] at h;exact zk (a::z0) [] rfl h
theorem P6 (z1 m60 q m sz ls pz:ℕ) (v:ℕ->ℕ->List J->Bool) (ws:List J)
  (zz:(ws.map J.tt).Nodup)
  (r z0:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d8->ℕ->Bool)
  (zh:∀ a b e f i,
   ws=e.reverse++a::(f.reverse++b::i) ->
   (j1 z1 m60 q true m sz ls pz ws a b a.s1 b.s1 (lor (a7 e) (a7 f)) (g3 e f i) i false).any (fun s=>v s.ls s.pz s.ws)=true ->
   h7 ls a.tt b.tt (land a.tt b.tt)=true /\
   r a b (lor (a7 e) (a7 f)) (a7 i) (lor (b5 e) (b5 f)) (b5 i) e f (e2 i) (land a.tt b.tt)=true)
  (zs:∀ a b e f i,
   ws=e.reverse++a::(f.reverse++b::i) ->
   (j1 z1 m60 q true m sz ls pz ws a b a.s1 b.s1 (lor (a7 e) (a7 f)) (g3 e f i) i true).any (fun s=>v s.ls s.pz s.ws)=true ->
   h7 ls a.tt b.tt (lor a.tt b.tt)=true /\
   z0 a b (lor (a7 e) (a7 f)) (a7 i) (lor (b5 e) (b5 f)) (b5 i) e f (e2 i) (lor a.tt b.tt)=true) :
  (i0 z1 m60 q true m sz ls pz ws ws [] 0).any (fun s=>v s.ls s.pz s.ws)=true ->
   A4 ls r z0 (e2 ws)=true:=by
 have o:∀ (x:J) (xs:List J),lor (a7 xs) x.s1=a7 (x::xs):=fun x xs=>by
  change a7 xs|||x.s1=x.s1|||a7 xs;exact Nat.or_comm _ _
 have z:∀ (x:J) (xs:List J),lor (b5 xs) x.s0=b5 (x::xs):=fun x xs=>by
  change b5 xs|||x.s0=x.s0|||b5 xs;exact Nat.or_comm _ _
 have k:∀ (e f:List J) (b:J),lor (lor (a7 e) (a7 f)) b.s1=lor (a7 e) (a7 (b::f)):=fun e f b=>by
  change (a7 e|||a7 f)|||b.s1=a7 e|||(b.s1|||a7 f);rw [Nat.or_assoc,Nat.or_comm (a7 f) b.s1]
 have t:∀ (e f:List J) (b:J),lor (lor (b5 e) (b5 f)) b.s0=lor (b5 e) (b5 (b::f)):=fun e f b=>by
  change (b5 e|||b5 f)|||b.s0=b5 e|||(b.s0|||b5 f);rw [Nat.or_assoc,Nat.or_comm (b5 f) b.s0]
 have j:∀ x y:ℕ,y < x->ble x y=false:=by
  intro x y h;cases hb:ble x y
  . rfl
  . have:=Nat.ble_eq.mp hb;omega
 unfold A4;dsimp only
 have zm:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   (j2 z1 m60 q true m sz ls pz ws a a.s1 e rem f (lor (a7 e) (a7 f))).any (fun s=>v s.ls s.pz s.ws)=true ->
   O6 r z0 a e (e2 rem) f (lor (a7 e) (a7 f)) (lor (b5 e) (b5 f))=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ h;cases h
  | cons b i ih =>
   intro f n h;simp only [j2,e1,d6,ao,ad] at h
   change c0 (d9 (land a.tt b.tt) fun tt=>r a b (lor (a7 e) (a7 f)) (a7 i) (lor (b5 e) (b5 f)) (b5 i) e f (e2 i) tt)
    (c0 (d9 (lor a.tt b.tt) fun tt=>z0 a b (lor (a7 e) (a7 f)) (a7 i) (lor (b5 e) (b5 f)) (b5 i) e f (e2 i) tt) _)=true
   rw [d4,d4,a6,a6,ad,ad];rcases h with (h1 | h2) | h3
   . left;exact (zh a b e f i n h1).2
   . right;left;simpa only [a6] using (zs a b e f i n h2).2
   . right;right;rw [k] at h3;rw [k,t];exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using n) h3
 have xb:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   ls≠0->a.tt≠ls->a.tt <= ls ->
   (j2 z1 m60 q true m sz ls pz ws a a.s1 e rem f (lor (a7 e) (a7 f))).any (fun s=>v s.ls s.pz s.ws)=true ->
   Z8 ls r z0 a e (e2 rem) f (lor (a7 e) (a7 f)) (lor (b5 e) (b5 f))=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b i ih =>
   intro f n l p zg h;simp only [j2,e1,d6,ao,ad] at h;change c0 _ _=true;rw [d4,ad];rcases h with (h1 | h2) | h3
   . left;simp only [d4,a6,d6];have ⟨z2,zb⟩:=zh a b e f i n h1;have hpor':=(m9 _ _ _ _).mp z2;have zo:land a.tt b.tt <= ls:=le_trans (Q3 a.tt b.tt) zg;have xa:b.tt=ls:=by rcases hpor' with h | h | h | h <;> first | exact absurd h l | exact absurd h p | exact h | omega
     simp only [Nat.beq_eq.mpr xa,↓reduceIte,ac,ad,a6,zb,true_or,or_true]
   . left;simp only [d4,a6,d6];have ⟨z2,zb⟩:=zs a b e f i n h2
     by_cases zk:beq b.tt ls=true
     . simp only [zk,↓reduceIte,ac,ad,a6,zb,true_or,or_true]
     . have za:b.tt≠ls:=fun he=>zk (Nat.beq_eq.mpr he);have hpor':=(m9 _ _ _ _).mp z2;have zd:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h l | exact absurd h p | exact absurd h za | exact h
       simp only [zk,j _ _ zd,↓reduceIte,ac,ad,a6,d6,zb,true_or,or_true]
   . right;rw [k] at h3;rw [k,t];exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using n) l p zg h3
 have xc:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   ls≠0->a.tt≠ls ->
   (j2 z1 m60 q true m sz ls pz ws a a.s1 e rem f (lor (a7 e) (a7 f))).any (fun s=>v s.ls s.pz s.ws)=true ->
   Z7 ls r z0 a e (e2 rem) f (lor (a7 e) (a7 f)) (lor (b5 e) (b5 f))=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ _ h;cases h
  | cons b i ih =>
   intro f n l p h;simp only [j2,e1,d6,ao,ad] at h;change c0 _ (c0 _ _)=true;rw [d4,d4,ad,ad];rcases h with (h1 | h2) | h3
   . left;simp only [d4,a6,d6];have ⟨z2,zb⟩:=zh a b e f i n h1
     by_cases zk:beq b.tt ls=true
     . simp only [zk,↓reduceIte,ac,ad,a6,zb,true_or,or_true]
     . have za:b.tt≠ls:=fun he=>zk (Nat.beq_eq.mpr he);have hpor':=(m9 _ _ _ _).mp z2;have zd:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h l | exact absurd h p | exact absurd h za | exact h
       have zp:ls < b.tt:=lt_of_lt_of_le zd (Ba a.tt b.tt);simp only [zk,j _ _ zp,j _ _ zd,↓reduceIte,ac,ad,a6,d6,zb,true_or,or_true]
   . right;left;simpa only [a6] using (zs a b e f i n h2).2
   . right;right;rw [k] at h3;rw [k,t];exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using n) l p h3
 have zw:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   ls≠0->a.tt≠ls->a.tt <= ls->(∀ b ∈ rem,b.tt≠ls) ->
   (j2 z1 m60 q true m sz ls pz ws a a.s1 e rem f (lor (a7 e) (a7 f))).any (fun s=>v s.ls s.pz s.ws)=true ->
   V0 ls z0 a e (e2 rem) f (lor (a7 e) (a7 f)) (lor (b5 e) (b5 f))=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ _ _ _ h;cases h
  | cons b i ih =>
   intro f n l p zg zf h;have za:b.tt≠ls:=zf b (by simp);simp only [j2,e1,d6,ao,ad] at h;change c0 _ _=true;rw [d4,ad];rcases h with (h1 | h2) | h3
   . exfalso;have hpor':=(m9 _ _ _ _).mp (zh a b e f i n h1).1;have zo:land a.tt b.tt <= ls:=le_trans (Q3 a.tt b.tt) zg;rcases hpor' with h | h | h | h <;> first | exact l h | exact p h | exact za h | omega
   . left;simp only [d4,a6,d6];have ⟨z2,zb⟩:=zs a b e f i n h2;have hpor':=(m9 _ _ _ _).mp z2;have zd:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h l | exact absurd h p | exact absurd h za | exact h
     simp only [j _ _ zd,↓reduceIte,ac,ad,a6,d6,zb,true_or,or_true]
   . right;rw [k] at h3;rw [k,t];exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using n) l p zg (fun x hx=>zf x (by simp [hx])) h3
 have zx:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   ls≠0->a.tt≠ls->(∀ b ∈ rem,b.tt≠ls) ->
   (j2 z1 m60 q true m sz ls pz ws a a.s1 e rem f (lor (a7 e) (a7 f))).any (fun s=>v s.ls s.pz s.ws)=true ->
   U9 ls r z0 a e (e2 rem) f (lor (a7 e) (a7 f)) (lor (b5 e) (b5 f))=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b i ih =>
   intro f n l p zf h;have za:b.tt≠ls:=zf b (by simp);simp only [j2,e1,d6,ao,ad] at h;change c0 _ (c0 _ _)=true;rw [d4,d4,ad,ad];rcases h with (h1 | h2) | h3
   . left;simp only [d4,a6,d6];have ⟨z2,zb⟩:=zh a b e f i n h1;have hpor':=(m9 _ _ _ _).mp z2;have zd:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h l | exact absurd h p | exact absurd h za | exact h
     have zp:ls < b.tt:=lt_of_lt_of_le zd (Ba a.tt b.tt);simp only [j _ _ zp,j _ _ zd,↓reduceIte,ac,ad,a6,d6,zb,true_or,or_true]
   . right;left;simpa only [a6] using (zs a b e f i n h2).2
   . right;right;rw [k] at h3;rw [k,t];exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using n) l p (fun x hx=>zf x (by simp [hx])) h3
 have zn:∀ rem e,
   ws=e.reverse++rem ->
   (i0 z1 m60 q true m sz ls pz ws rem e (a7 e)).any (fun s=>v s.ls s.pz s.ws)=true ->
   Mp r z0 (e2 rem) e (a7 e) (b5 e)=true:=by
  intro rem;induction rem with
  | nil=>intro _ _ h;cases h
  | cons a u ih =>
   intro e n h;simp only [i0,e1,d6,ao,ad] at h;change c0 _ _=true;rw [d4,ad];rcases h with h1 | h2
   . left;have zi:a7 e=lor (a7 e) (a7 []):=by change a7 e=a7 e|||0;simp
     have zt:b5 e=lor (b5 e) (b5 []):=by change b5 e=b5 e|||0;simp
     rw [zi] at h1;rw [zi,zt];exact zm a e u [] (by simpa using n) h1
   . right;rw [o] at h2;rw [o,z];exact ih (a::e) (by simpa [List.reverse_cons,List.append_assoc] using n) h2
 have zr:∀ rem e,
   ws=e.reverse++rem ->
   ls≠0 ->
   (i0 z1 m60 q true m sz ls pz ws rem e (a7 e)).any (fun s=>v s.ls s.pz s.ws)=true ->
   Mq ls r z0 (e2 rem) e (a7 e) (b5 e)=true:=by
  intro rem;induction rem with
  | nil=>intro _ _ _ h;cases h
  | cons a u ih =>
   intro e n l h;simp only [i0,e1,d6,ao,ad] at h;change c0 _ _=true;rw [d4,ad];rcases h with h1 | h2
   . left;have zi:a7 e=lor (a7 e) (a7 []):=by change a7 e=a7 e|||0;simp
     have zt:b5 e=lor (b5 e) (b5 []):=by change b5 e=b5 e|||0;simp
     rw [zi] at h1;rw [zi,zt];rw [d6]
     by_cases zl:beq a.tt ls=true
     . simp only [zl,↓reduceIte];exact zm a e u [] (by simpa using n) h1
     . simp only [zl,ac,↓reduceIte];have p:a.tt≠ls:=fun he=>zl (Nat.beq_eq.mpr he)
       cases zc:ble a.tt ls
       . simp only [zc,ac,↓reduceIte];exact xc a e u [] (by simpa using n) l p h1
       . simp only [zc,↓reduceIte];exact xb a e u [] (by simpa using n) l p (Nat.ble_eq.mp zc) h1
   . right;rw [o] at h2;rw [o,z];exact ih (a::e) (by simpa [List.reverse_cons,List.append_assoc] using n) l h2
 have zu:∀ rem e,
   ws=e.reverse++rem ->
   ls≠0->(∀ x ∈ rem,x.tt≠ls) ->
   (i0 z1 m60 q true m sz ls pz ws rem e (a7 e)).any (fun s=>v s.ls s.pz s.ws)=true ->
   Mr ls r z0 (e2 rem) e (a7 e) (b5 e)=true:=by
  intro rem;induction rem with
  | nil=>intro _ _ _ _ h;cases h
  | cons a2 zj ih =>
   intro e n l zf h;have zq:a2.tt≠ls:=zf a2 (by simp);have ze:∀ x ∈ zj,x.tt≠ls:=fun x hx=>zf x (by simp [hx]);simp only [i0,e1,d6,ao,ad] at h;change c0 _ _=true;rw [d4,ad];rcases h with h1 | h2
   . left;have zi:a7 e=lor (a7 e) (a7 []):=by change a7 e=a7 e|||0;simp
     have zt:b5 e=lor (b5 e) (b5 []):=by change b5 e=b5 e|||0;simp
     rw [zi] at h1;rw [zi,zt]
     cases zc:ble a2.tt ls
     . simp only [zc,ac,↓reduceIte];exact zx a2 e zj [] (by simpa using n) l zq ze h1
     . simp only [zc,↓reduceIte];exact zw a2 e zj [] (by simpa using n) l zq (Nat.ble_eq.mp zc) ze h1
   . right;rw [o] at h2;rw [o,z];exact ih (a2::e) (by simpa [List.reverse_cons,List.append_assoc] using n) l ze h2
 intro h;rw [d6]
 by_cases h0:beq ls 0=true
 . simp only [h0,↓reduceIte];exact zn ws [] rfl h
 . simp only [h0,ac,↓reduceIte];have l:ls≠0:=fun he=>h0 (Nat.beq_eq.mpr he)
   cases ws with
   | nil=>cases h
   | cons a u =>
    change Bool.rec (motive:=fun _=>Bool) _ _ (beq a.tt ls)=true;rw [d6]
    by_cases zl:beq a.tt ls=true
    . simp only [zl,↓reduceIte];rw [d4,ad];simp only [i0,e1,d6,ao,ad] at h;rcases h with h1 | h2
      . left;exact zm a [] u [] rfl h1
      . right;have xd:a7 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have xe:b5 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zy:lor 0 a.s1=a7 [a]:=by change 0|||a.s1=a.s1|||0;simp
        have zv:a.tt ∉ u.map J.tt:=(List.nodup_cons.mp zz).1
        have ze:∀ x ∈ u,x.tt≠ls:=fun x hx he =>
         zv (List.mem_map.mpr ⟨x,hx,he.trans (Nat.beq_eq.mp zl).symm⟩)
        rw [zy] at h2;rw [<- xd,<- xe];exact zu u [a] rfl l ze h2
    . simp only [zl,ac,↓reduceIte];exact zr (a::u) [] rfl l h
abbrev f0 (guard:ℕ) (isOr:Bool) (a b:J):J :=
 let tt:=if isOr then lor a.tt b.tt else land a.tt b.tt
 let lo:=if isOr then lor a.lo b.lo else land a.lo b.lo
 let hi:=if isOr then lor a.hi b.hi else land a.hi b.hi
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let xa:=if isOr then land a.a b.a else lor a.a b.a
 let yb:=if isOr then lor a.b b.b else land a.b b.b
 let zc:=lor xa yb
 ⟨tt,lo,hi,s0,s1,a0,xa,yb,zc,xor (shiftRight guard 5) zc⟩
noncomputable abbrev y3 (o m60 e pz:ℕ) (i:ℕ->ℕ->List J->Bool) (ws:List J) (f:Bool) (a b:J) (j k h:List J):Bool :=
 d9 (Nat.sub pz (if f then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (d9 (if f then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    d9 (if f then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    d9 (xor zlo zhi) fun zs1 =>
    d9 (lor (lor (a7 j) (a7 k)) (a7 h)) fun l =>
    d9 (lor l zs1) fun n =>
     let tt:=if f then lor a.tt b.tt else land a.tt b.tt
     c0 (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (d9 (land zlo zs1) fun zs0=>d9 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) (g4 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d7 k (e7 (e2 h)) fun m=>d7 j m fun r=>i tt pz0 (nw::r)) (g5 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d7 k (e7 (e2 h)) fun m=>d7 j m fun r=>i tt pz0 (nw::r)) f) (Bool.rec (motive:=fun _=>Bool) (j6 tt ws) (j7 o tt ws) f)) (beq n m60))
     (c0 (Bool.rec (motive:=fun _=>Bool) false (d9 (Nat.sub pz0 a.c) fun pza=>Bool.rec (motive:=fun _=>Bool) false (d9 (land zlo zs1) fun zs0=>d9 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) (g4 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d7 k (e7 (e2 h)) fun m=>d7 j m fun r=>i tt pza (nw::a::r)) (g5 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d7 k (e7 (e2 h)) fun m=>d7 j m fun r=>i tt pza (nw::a::r)) f) (Bool.rec (motive:=fun _=>Bool) (j6 tt ws) (j7 o tt ws) f)) (B5 m60 zs0 zs1 za0 a j k (e2 h))) (v0 m60 l zs0 za0 a.s0 a.a0)) (beq (land pza e) e)) (beq (lor n a.s1) m60))
     (c0 (Bool.rec (motive:=fun _=>Bool) false (d9 (Nat.sub pz0 b.c) fun pzb=>Bool.rec (motive:=fun _=>Bool) false (d9 (land zlo zs1) fun zs0=>d9 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) (g4 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d7 k (e7 (e2 h)) fun m=>d7 j m fun r=>i tt pzb (nw::b::r)) (g5 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d7 k (e7 (e2 h)) fun m=>d7 j m fun r=>i tt pzb (nw::b::r)) f) (Bool.rec (motive:=fun _=>Bool) (j6 tt ws) (j7 o tt ws) f)) (B5 m60 zs0 zs1 za0 b j k (e2 h))) (v0 m60 l zs0 za0 b.s0 b.a0)) (beq (land pzb e) e)) (beq (lor n b.s1) m60))
      (Bool.rec (motive:=fun _=>Bool) false (d9 (land zlo zs1) fun zs0=>Bool.rec (motive:=fun _=>Bool) false (d9 (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab=>Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (d9 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) (g4 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d7 k (e7 (e2 h)) fun m=>d7 j m fun r=>i tt pzab (nw::a::b::r)) (g5 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d7 k (e7 (e2 h)) fun m=>d7 j m fun r=>i tt pzab (nw::a::b::r)) f) (Bool.rec (motive:=fun _=>Bool) (j6 tt ws) (j7 o tt ws) f)) (beq (land pzab e) e)) (beq (lor (b5 ws) zs0) m60)) (beq (lor (b5 ws) zs1) m60)))))
   (beq (land pz0 e) e)
noncomputable abbrev y2 (n m60 e pz:ℕ) (i:ℕ->ℕ->List J->Bool) (ws:List J) (f:Bool) (a b:J) (j l h:List J):Bool :=
 d9 (Nat.sub pz (if f then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (d9 (if f then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    d9 (if f then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    d9 (xor zlo zhi) fun zs1 =>
    d9 (land zlo zs1) fun zs0 =>
    d9 (lor (lor (lor (b5 j) (b5 l)) (b5 h)) zs0) fun base0 =>
     let tt:=if f then lor a.tt b.tt else land a.tt b.tt
     c0 (d9 (lor (lor (a7 j) (a7 l)) (a7 h)) fun k=>Bool.rec (motive:=fun _=>Bool) false (d9 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) (g4 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d7 l (e7 (e2 h)) fun m=>d7 j m fun r=>i tt pz0 (nw::r)) (g5 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d7 l (e7 (e2 h)) fun m=>d7 j m fun r=>i tt pz0 (nw::r)) f) (Bool.rec (motive:=fun _=>Bool) (j6 tt ws) (j7 n tt ws) f)) (J0 m60 zs0 zs1 za0 j l (e2 h))) (c0 (beq (lor k zs0) m60) (beq (lor k za0) m60))) (beq (lor k zs1) m60))
     (c0 (Bool.rec (motive:=fun _=>Bool) false (d9 (Nat.sub pz0 a.c) fun pza=>Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (d9 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) (g4 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d7 l (e7 (e2 h)) fun m=>d7 j m fun r=>i tt pza (nw::a::r)) (g5 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d7 l (e7 (e2 h)) fun m=>d7 j m fun r=>i tt pza (nw::a::r)) f) (Bool.rec (motive:=fun _=>Bool) (j6 tt ws) (j7 n tt ws) f)) (beq (land pza e) e)) (beq (lor base0 a.s0) m60))
      (Bool.rec (motive:=fun _=>Bool) false (d9 (Nat.sub pz0 b.c) fun pzb=>Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (d9 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) (g4 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d7 l (e7 (e2 h)) fun m=>d7 j m fun r=>i tt pzb (nw::b::r)) (g5 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d7 l (e7 (e2 h)) fun m=>d7 j m fun r=>i tt pzb (nw::b::r)) f) (Bool.rec (motive:=fun _=>Bool) (j6 tt ws) (j7 n tt ws) f)) (beq (land pzb e) e)) (beq (lor base0 b.s0) m60))))
   (beq (land pz0 e) e)
noncomputable abbrev y4 (p m60 e l sz pz:ℕ) (h:ℕ->ℕ->List J->Bool) (ws:List J) (f:Bool) (a b:J) (n o j:List J):Bool :=
 d9 (Nat.sub pz (if f then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (d9 (if f then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    d9 (if f then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    d9 (xor zlo zhi) fun zs1 =>
    d9 (lor (lor (lor (a7 n) (a7 o)) (a7 j)) zs1) fun i =>
     let tt:=if f then lor a.tt b.tt else land a.tt b.tt
     let mkC (k:J->List J->Bool):Bool :=
      Bool.rec (motive:=fun _=>Bool) false (d9 (land zlo zs1) fun zs0=>d9 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) (g4 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d7 o (e7 (e2 j)) fun m=>d7 n m fun r=>k nw r) (g5 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d7 o (e7 (e2 j)) fun m=>d7 n m fun r=>k nw r) f) (Bool.rec (motive:=fun _=>Bool) (j6 tt ws) (j7 p tt ws) f)
     c0 (Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>h tt pz0 (nw::r)) (beq i m60))
     (c0 (Bool.rec (motive:=fun _=>Bool) false (d9 (Nat.sub pz0 a.c) fun pza=>Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>h tt pza (nw::a::r)) (beq (land pza e) e)) (beq (lor i a.s1) m60))
     (c0 (Bool.rec (motive:=fun _=>Bool) false (d9 (Nat.sub pz0 b.c) fun pzb=>Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>h tt pzb (nw::b::r)) (beq (land pzb e) e)) (beq (lor i b.s1) m60))
      (d9 (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab=>Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>Bool.rec (motive:=fun _=>Bool) (h tt pzab (nw::a::b::r)) (Bool.rec (motive:=fun _=>Bool) false (h tt pzab (nw::a::b::r)) (q2 m60 (nw::a::b::r))) (beq (Nat.succ (Nat.succ sz)) l)) (beq (land pzab e) e)))))
   (beq (land pz0 e) e)
theorem Uc (o m60 f e sz ls pz:ℕ) (m:ℕ->ℕ->List J->Bool) (ws:List J)
  (zc:Nat.succ sz=e) :
  F9 o m60 f (shiftRight f 5) (b5 ws) ls pz m ws (e2 ws)=true ->
   (i0 o m60 f true e sz ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have y:ble (Nat.sub sz 1) e=true:=Nat.ble_eq.mpr (by change sz - 1 <= e;omega);have x:ble sz e=true:=Nat.ble_eq.mpr (by omega);have v:ble (Nat.succ sz) e=true:=Nat.ble_eq.mpr (by omega);have z1:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have z0:beq (Nat.succ sz) e=true:=Nat.beq_eq.mpr zc;have z:beq (Nat.succ (Nat.succ sz)) e=false:=by cases h:beq (Nat.succ (Nat.succ sz)) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have t:∀ (n:Bool) a b j k i,
   ws=j.reverse++a::(k.reverse++b::i) ->
   h7 ls a.tt b.tt (if n then lor a.tt b.tt else land a.tt b.tt)=true ->
   y3 o m60 f pz m ws n a b j k i=true ->
   (j1 o m60 f true e sz ls pz ws a b a.s1 b.s1 (lor (a7 j) (a7 k)) (g3 j k i) i n).any (fun s=>m s.ls s.pz s.ws)=true:=by
  intro n a b j k i q l h
  cases n <;> (
   simp only [y3,ac,↓reduceIte] at l h;rw [a6] at h;obtain ⟨zd,h⟩:=f6 h;rw [a6,a6,a6,a6,a6,d4,d4,d4,ad,ad,ad] at h;unfold j1
   simp only [ac,↓reduceIte,l,zd,ag,y,x,v,z1,z0,z,
    ah,ai,aj,ak,al,an,
    k4,ao,j9,k0,ad]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f6 h1;obtain ⟨hf,h1⟩:=f6 h1;simp only [k4] at hb;rw [a6,a6] at h1
     (first | unfold g4 at h1 | unfold g5 at h1)
     simp only [a6,j5,i6] at h1;simp only [hf,ag,ac,↓reduceIte,ao,j9,k0,ad];left;left;left;exact ae.mpr ⟨hb,h1⟩
   . obtain ⟨hb,h2⟩:=f6 h2;simp only [k4] at hb;rw [a6] at h2;obtain ⟨zb,h2⟩:=f6 h2;rw [a6,a6] at h2;obtain ⟨r,h2⟩:=f6 h2;simp only [k4] at r;obtain ⟨p,h2⟩:=f6 h2;obtain ⟨hf,h2⟩:=f6 h2
     (first | unfold g4 at h2 | unfold g5 at h2);simp only [a6,j5,i6] at h2
     simp only [hf,ag,ac,↓reduceIte,ao,j9,k0,ad]
     first
     | (have hd:=x5 m60 (f0 f false a b) a j k (e2 i);simp only [f0,ac,↓reduceIte,i6] at hd;rw [hd] at p)
     | (have hd:=x5 m60 (f0 f true a b) a j k (e2 i);simp only [f0,ac,↓reduceIte,i6] at hd;rw [hd] at p)
     left;left;right;exact ae.mpr ⟨ae.mpr ⟨ae.mpr ⟨zb,hb⟩,r⟩,ae.mpr ⟨p,h2⟩⟩
   . obtain ⟨hb,h3⟩:=f6 h3;simp only [k4] at hb;rw [a6] at h3;obtain ⟨za,h3⟩:=f6 h3;rw [a6,a6] at h3;obtain ⟨r,h3⟩:=f6 h3;simp only [k4] at r;obtain ⟨p,h3⟩:=f6 h3;obtain ⟨hf,h3⟩:=f6 h3
     (first | unfold g4 at h3 | unfold g5 at h3);simp only [a6,j5,i6] at h3
     simp only [hf,ag,ac,↓reduceIte,ao,j9,k0,ad]
     first
     | (have hd:=x5 m60 (f0 f false a b) b j k (e2 i);simp only [f0,ac,↓reduceIte,i6] at hd;rw [hd] at p)
     | (have hd:=x5 m60 (f0 f true a b) b j k (e2 i);simp only [f0,ac,↓reduceIte,i6] at hd;rw [hd] at p)
     left;right;exact ae.mpr ⟨ae.mpr ⟨ae.mpr ⟨za,hb⟩,r⟩,ae.mpr ⟨p,h3⟩⟩
   . obtain ⟨_,h4⟩:=f6 h4;rw [a6] at h4;obtain ⟨z2,h4⟩:=f6 h4;rw [a6] at h4;obtain ⟨u,h4⟩:=f6 h4;obtain ⟨hf,h4⟩:=f6 h4;rw [a6] at h4;(first | unfold g4 at h4 | unfold g5 at h4);simp only [a6,j5,i6] at h4;simp only [hf,ag,ac,↓reduceIte,ao,j9,k0,ad]
     first
     | (have hc:=(I3 (f0 f false a b) a b j k i).symm;simp only [f0,ac,↓reduceIte] at hc;rw [<- q] at hc;rw [hc] at z2)
     | (have hc:=(I3 (f0 f true a b) a b j k i).symm;simp only [f0,ac,↓reduceIte] at hc;rw [<- q] at hc;rw [hc] at z2)
     right;exact ae.mpr ⟨u,ae.mpr ⟨z2,h4⟩⟩)
 unfold F9
 exact R0 o m60 f e sz ls pz m ws _ _
  (fun a b j k i q l h=>t false a b j k i q l (by simpa only [y3,a6,ac,↓reduceIte] using h))
  (fun a b j k i q l h=>t true a b j k i q l (by simpa only [y3,a6,↓reduceIte] using h))
theorem Ub (o m60 f e ls pz:ℕ) (m:ℕ->ℕ->List J->Bool) (ws:List J) :
  F8 o m60 f (shiftRight f 5) ls pz m ws (e2 ws)=true ->
   (i0 o m60 f true e e ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have y:ble (Nat.sub e 1) e=true:=Nat.ble_eq.mpr (by change e - 1 <= e;omega);have x:ble e e=true:=Nat.ble_eq.mpr (le_refl _);have v:ble (Nat.succ e) e=false:=by cases h:ble (Nat.succ e) e with | false=>rfl | true=>have:=Nat.ble_eq.mp h;omega
 have z0:beq e e=true:=Nat.beq_eq.mpr rfl;have z:beq (Nat.succ e) e=false:=by cases h:beq (Nat.succ e) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have q:∀ (n:Bool) a b j k i,
   ws=j.reverse++a::(k.reverse++b::i) ->
   h7 ls a.tt b.tt (if n then lor a.tt b.tt else land a.tt b.tt)=true ->
   y2 o m60 f pz m ws n a b j k i=true ->
   (j1 o m60 f true e e ls pz ws a b a.s1 b.s1 (lor (a7 j) (a7 k)) (g3 j k i) i n).any (fun s=>m s.ls s.pz s.ws)=true:=by
  intro n a b j k i _ l h
  cases n <;> (
   simp only [y2,ac,↓reduceIte] at l h;rw [a6] at h;obtain ⟨za,h⟩:=f6 h;rw [a6,a6,a6,a6,a6,d4,d4,ad,ad] at h;unfold j1
   simp only [ac,↓reduceIte,l,za,ag,y,x,v,z0,z,
    ah,ai,aj,ak,al,an,
    k4,ao,List.any_nil,j9,k0,ad]
   rcases h with h1 | h2 | h3
   . rw [a6] at h1;obtain ⟨hb,h1⟩:=f6 h1;simp only [k4] at hb;rw [a6] at h1;obtain ⟨t,h1⟩:=f6 h1;simp only [k4] at t;obtain ⟨u,h1⟩:=f6 h1;obtain ⟨hf,h1⟩:=f6 h1
     (first | unfold g4 at h1 | unfold g5 at h1);simp only [a6,j5,i6] at h1
     simp only [hf,ag,ac,↓reduceIte,ao,List.any_nil,j9,k0,ad,Bool.or_false]
     first
     | (have hd:=I6 m60 (f0 f false a b) j k (e2 i);simp only [f0,ac,↓reduceIte,i6] at hd;rw [hd] at u)
     | (have hd:=I6 m60 (f0 f true a b) j k (e2 i);simp only [f0,ac,↓reduceIte,i6] at hd;rw [hd] at u)
     rw [d4] at t;left;left;exact ae.mpr ⟨ae.mpr ⟨hb,t⟩,ae.mpr ⟨u,h1⟩⟩
   . obtain ⟨p,h2⟩:=f6 h2;rw [a6] at h2;obtain ⟨z2,h2⟩:=f6 h2;obtain ⟨hf,h2⟩:=f6 h2;rw [a6] at h2;(first | unfold g4 at h2 | unfold g5 at h2);simp only [a6,j5,i6] at h2;simp only [hf,ag,ac,↓reduceIte,ao,List.any_nil,j9,k0,ad,Bool.or_false]
     first
     | (have hc:=(x7 (f0 f false a b) a j k i).symm;simp only [f0,ac,↓reduceIte] at hc;rw [hc] at p)
     | (have hc:=(x7 (f0 f true a b) a j k i).symm;simp only [f0,ac,↓reduceIte] at hc;rw [hc] at p)
     left;right;exact ae.mpr ⟨z2,ae.mpr ⟨p,h2⟩⟩
   . obtain ⟨p,h3⟩:=f6 h3;rw [a6] at h3;obtain ⟨z1,h3⟩:=f6 h3;obtain ⟨hf,h3⟩:=f6 h3;rw [a6] at h3;(first | unfold g4 at h3 | unfold g5 at h3);simp only [a6,j5,i6] at h3;simp only [hf,ag,ac,↓reduceIte,ao,List.any_nil,j9,k0,ad,Bool.or_false]
     first
     | (have hc:=(x7 (f0 f false a b) b j k i).symm;simp only [f0,ac,↓reduceIte] at hc;rw [hc] at p)
     | (have hc:=(x7 (f0 f true a b) b j k i).symm;simp only [f0,ac,↓reduceIte] at hc;rw [hc] at p)
     right;exact ae.mpr ⟨z1,ae.mpr ⟨p,h3⟩⟩)
 unfold F8
 exact R0 o m60 f e e ls pz m ws _ _
  (fun a b j k i r l h=>q false a b j k i r l (by simpa only [y2,a6,ac,↓reduceIte] using h))
  (fun a b j k i r l h=>q true a b j k i r l (by simpa only [y2,a6,↓reduceIte] using h))
theorem Ud (o m60 i e sz ls pz:ℕ) (m:ℕ->ℕ->List J->Bool) (ws:List J)
  (hsz:Nat.succ sz < e) :
  G0 o m60 i (shiftRight i 5) ls pz (beq (Nat.succ (Nat.succ sz)) e) m ws (e2 ws)=true ->
   (i0 o m60 i true e sz ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have v:ble (Nat.sub sz 1) e=true:=Nat.ble_eq.mpr (by change sz - 1 <= e;omega);have u:ble sz e=true:=Nat.ble_eq.mpr (by omega);have t:ble (Nat.succ sz) e=true:=Nat.ble_eq.mpr (by omega);have y:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have x:beq (Nat.succ sz) e=false:=by cases h:beq (Nat.succ sz) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have p:∀ (n:Bool) a b k l f,
   ws=k.reverse++a::(l.reverse++b::f) ->
   h7 ls a.tt b.tt (if n then lor a.tt b.tt else land a.tt b.tt)=true ->
   y4 o m60 i e sz pz m ws n a b k l f=true ->
   (j1 o m60 i true e sz ls pz ws a b a.s1 b.s1 (lor (a7 k) (a7 l)) (g3 k l f) f n).any (fun s=>m s.ls s.pz s.ws)=true:=by
  intro n a b k l f _ j h
  cases n <;> (
   simp only [y4,ac,↓reduceIte] at j h;rw [a6] at h;obtain ⟨z1,h⟩:=f6 h;rw [a6,a6,a6,a6,d4,d4,d4,ad,ad,ad] at h;unfold j1
   simp only [ac,↓reduceIte,j,z1,ag,v,u,t,y,x,
    ah,ai,aj,ak,al,an,
    k4,ao,j9,k0,ad]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f6 h1;obtain ⟨hf,h1⟩:=f6 h1;simp only [k4] at hb;rw [a6,a6] at h1;(first | unfold g4 at h1 | unfold g5 at h1);simp only [a6,j5,i6] at h1;simp only [hf,ag,ac,↓reduceIte,ao,j9,k0,ad];left;left;left;exact ae.mpr ⟨hb,h1⟩
   . obtain ⟨hb,h2⟩:=f6 h2;simp only [k4] at hb;rw [a6] at h2;obtain ⟨z0,h2⟩:=f6 h2;obtain ⟨hf,h2⟩:=f6 h2;rw [a6,a6] at h2;(first | unfold g4 at h2 | unfold g5 at h2);simp only [a6,j5,i6] at h2;simp only [hf,ag,ac,↓reduceIte,ao,j9,k0,ad];left;left;right;exact ae.mpr ⟨ae.mpr ⟨z0,hb⟩,h2⟩
   . obtain ⟨hb,h3⟩:=f6 h3;simp only [k4] at hb;rw [a6] at h3;obtain ⟨z,h3⟩:=f6 h3;obtain ⟨hf,h3⟩:=f6 h3;rw [a6,a6] at h3;(first | unfold g4 at h3 | unfold g5 at h3);simp only [a6,j5,i6] at h3;simp only [hf,ag,ac,↓reduceIte,ao,j9,k0,ad];left;right;exact ae.mpr ⟨ae.mpr ⟨z,hb⟩,h3⟩
   . rw [a6] at h4;obtain ⟨r,h4⟩:=f6 h4;obtain ⟨hf,h4⟩:=f6 h4;rw [a6,a6] at h4;(first | unfold g4 at h4 | unfold g5 at h4);simp only [a6,j5,i6] at h4;simp only [hf,ag,ac,↓reduceIte,ao,j9,k0,ad];right;rw [af];refine ⟨r,?_⟩
     cases hc:beq (Nat.succ (Nat.succ sz)) e
     . simp only [hc,ac,↓reduceIte] at h4 ⊢;exact h4
     . simp only [hc,↓reduceIte] at h4 ⊢;obtain ⟨z2,h4⟩:=f6 h4;exact ae.mpr ⟨z2,h4⟩)
 unfold G0
 exact R0 o m60 i e sz ls pz m ws _ _
  (fun a b k l f q j h=>p false a b k l f q j (by simpa only [y4,a6,ac,↓reduceIte] using h))
  (fun a b k l f q j h=>p true a b k l f q j (by simpa only [y4,a6,↓reduceIte] using h))
theorem Tr (i target m m60 f k2:ℕ) (p:Bool×g6) :
  i9 i target m m60 f (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws=true ->
   (s5 target p.2.ws||(m0 i m60 f (Nat.succ (Nat.succ k2)) p).any
    (fun q=>i9 i target m m60 f (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws))=true:=by
 cases s:p.1
 . unfold i9 m0;simp only [s,ac,↓reduceIte,ah,ak,I8];unfold J9;simp only [a6,d4,K1,l7,ad];intro h;rcases h with hg | e
   . exact Or.inl hg
   . right;obtain ⟨r,e⟩:=f6 e;obtain ⟨o,e⟩:=f6 e;simp only [o,↓reduceIte,List.any_map,Function.comp_def]
     cases n:beq (f8 p.2.ws) (Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))))
     . rw [n] at e
       have x:f8 p.2.ws <= Nat.succ (Nat.succ (Nat.succ k2)):=by
        have h1:=Nat.ble_eq.mp r
        have hne:f8 p.2.ws≠Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))):=fun he=>by
         rw [Nat.beq_eq.mpr he] at n;cases n
        omega
       rw [Bm i m60 f (Nat.succ (Nat.succ (Nat.succ k2))) (f8 p.2.ws) p.2.ls p.2.pz _ p.2.ws x] at e;exact e
     . rw [n] at e;rw [Nat.beq_eq.mp n];rw [I9 i m60 f (Nat.succ (Nat.succ (Nat.succ k2))) p.2.ls p.2.pz _ p.2.ws] at e;exact e
 . unfold i9 m0;simp only [s,↓reduceIte,ag,al,I8];unfold K2;simp only [a6,d4,K1,Cd,l7,ad];intro h;rcases h with hg | e
   . exact Or.inl hg
   . right;obtain ⟨r,e⟩:=f6 e;have hle_all:f8 p.2.ws <= Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))):=Nat.ble_eq.mp r
     cases j:beq (f8 p.2.ws) (Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))))
     . rw [j] at e;simp only [j,↓reduceIte,ac,ao,List.any_map,Function.comp_def,ad]
       have hneT:f8 p.2.ws≠Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))):=fun he=>by
        rw [Nat.beq_eq.mpr he] at j;cases j
       cases l:beq (f8 p.2.ws) (Nat.succ (Nat.succ (Nat.succ k2)))
       . rw [l] at e
         have hne0:f8 p.2.ws≠Nat.succ (Nat.succ (Nat.succ k2)):=fun he=>by
          rw [Nat.beq_eq.mpr he] at l;cases l
         cases k:beq (Nat.succ (f8 p.2.ws)) (Nat.succ (Nat.succ (Nat.succ k2)))
         . rw [k] at e;rw [ad] at e
           have hne1:Nat.succ (f8 p.2.ws)≠Nat.succ (Nat.succ (Nat.succ k2)):=fun he=>by
            rw [Nat.beq_eq.mpr he] at k;cases k
           have v:Nat.succ (f8 p.2.ws) < Nat.succ (Nat.succ (Nat.succ k2)):=by omega
           rcases e with hb | hu
           . left;exact Ud i m60 f (Nat.succ (Nat.succ (Nat.succ k2))) (f8 p.2.ws) p.2.ls p.2.pz _ p.2.ws v hb
           . right;exact R1 i m60 f (b8 false p.2.ws) (Nat.succ (Nat.succ (Nat.succ k2))) (f8 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (Nat.ble_eq.mpr (by omega)).symm p.2.ws [] hu
         . rw [k] at e;rw [ad] at e;have t:Nat.succ (f8 p.2.ws)=Nat.succ (Nat.succ (Nat.succ k2)):=Nat.beq_eq.mp k;rcases e with hb | hu
           . left;exact Uc i m60 f (Nat.succ (Nat.succ (Nat.succ k2))) (f8 p.2.ws) p.2.ls p.2.pz _ p.2.ws t (by simpa [l7] using hb)
           . right;exact R1 i m60 f (b8 false p.2.ws) (Nat.succ (Nat.succ (Nat.succ k2))) (f8 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (Nat.ble_eq.mpr (by omega)).symm p.2.ws [] hu
       . rw [l] at e;rw [ad] at e;have u:f8 p.2.ws=Nat.succ (Nat.succ (Nat.succ k2)):=Nat.beq_eq.mp l;rcases e with hb | hu
         . left;rw [u];exact Ub i m60 f (Nat.succ (Nat.succ (Nat.succ k2))) p.2.ls p.2.pz _ p.2.ws hb
         . right
           have z:false=ble (Nat.succ (f8 p.2.ws)) (Nat.succ (Nat.succ (Nat.succ k2))):=by
            cases y:ble (Nat.succ (f8 p.2.ws)) (Nat.succ (Nat.succ (Nat.succ k2))) with
            | false=>rfl
            | true=>have:=Nat.ble_eq.mp y;omega
           exact R1 i m60 f (b8 false p.2.ws) (Nat.succ (Nat.succ (Nat.succ k2))) (f8 p.2.ws) p.2.ls p.2.pz false _ p.2.ws (by omega) z p.2.ws [] hu
     . rw [j] at e;obtain ⟨o,e⟩:=f6 e;simp only [j,o,↓reduceIte,List.any_map,Function.comp_def];rw [Nat.beq_eq.mp j];rw [I9 i m60 f (Nat.succ (Nat.succ (Nat.succ k2))) p.2.ls p.2.pz _ p.2.ws] at e;exact e
theorem Ao (f target i m60 e k2:ℕ) (ps:List (Bool×g6))
  (k:ps.all (fun p=>!s5 target p.2.ws)=true)
  (j:(ps.flatMap (m0 f m60 e (Nat.succ (Nat.succ k2)))).all
   (fun q=>!i9 f target i m60 e (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  ps.all (fun p=>!i9 f target i m60 e (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws)=true:=by
 rw [List.all_eq_true] at k j ⊢;intro p hp;have hg:s5 target p.2.ws=false:=by simpa using k p hp
 rw [Bool.not_eq_true']
 cases h:i9 f target i m60 e (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso;have l:=Tr f target i m60 e k2 p h;rw [hg,al,List.any_eq_true] at l;obtain ⟨q,hq,m⟩:=l;have hm:q ∈ ps.flatMap (m0 f m60 e (Nat.succ (Nat.succ k2))):=List.mem_flatMap.mpr ⟨p,hp,hq⟩;have:=j q hm;simp [m] at this
def e6 (ws:List J):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun x _ ih=>Nat.add x.c ih) ws
def u9 (m60 e f k:ℕ) (l:List J):Bool :=
 !l.isEmpty&&ble l.length (k+1) &&
 beq (land (Nat.sub f (e6 l)) e) e &&
 beq (b8 (!beq l.length (k+1)) l) m60 &&
 (if beq l.length k then q2 m60 l else true)
end FastEval
section Soundness
def F4 (x L:ℕ) (P:ℕ->Prop):Prop :=
 x < 64^L/\∀ l < L,b6 x l <= 1/\(b6 x l=1->P l)
structure d0 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:J):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=q5 pairs w.tt
 hhi:w.hi=q4 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:F4 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:F4 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=m2 lanes.length^^^w.c
lemma p5 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:d0 M pairs lanes w) :
  F4 w.c lanes.length (fun l=>e8 (lanes.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ r3 hw.ha.1 hw.hb.1,fun l hl=>?_⟩;rw [hw.hc,p8];have ⟨i,h⟩:=hw.ha.2 l hl;have ⟨f,e⟩:=hw.hb.2 l hl;obtain ⟨h1,h2⟩:=S3 i f;refine ⟨h1,fun he=>(r8 _ _).mpr ?_⟩;rcases h2 he with ha | hb
 . exact Or.inl (h ha)
 . exact Or.inr (e hb)
lemma l5 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:d0 M pairs lanes w) (r:ℕ) :
  w.s0.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1&&!w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs0,hw.hs1,hw.hlo,hw.hhi,ap,Nat.testBit_xor,p7,p6]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma l6 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:d0 M pairs lanes w) (r:ℕ) :
  w.s1.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,p7,p6]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma t8 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:d0 M pairs lanes w) (r:ℕ) :
  w.a0.testBit r=if h:r < pairs.length then (!w.tt.testBit pairs[r].1&&w.tt.testBit pairs[r].2) else false:=by
 rw [hw.ha0,hw.hs0,hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,ap,Nat.testBit_xor,p7,p6]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma Ss {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:d0 M pairs lanes w):w.s0|||w.a0=w.s1:=by
 rw [hw.ha0,hw.hs0];apply ar;intro r;simp only [aq,Nat.testBit_xor,ap]
 cases w.lo.testBit r <;> cases w.s1.testBit r <;> rfl
lemma Ux {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:J}
  (ha:d0 M pairs lanes a) (hb:d0 M pairs lanes b) :
  let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  let xc:=xa|||xb
  d0 M pairs lanes ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,m2 lanes.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw [q6,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Ut]
 . rw [ha.hhi,hb.hhi,Uk]
 . refine ⟨r3 ha.ha.1 hb.ha.1,fun l hl=>?_⟩;rw [p8];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=S3 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [q6];rcases h2 he with h | h
   . rw [uP h,Nat.zero_and]
   . rw [vP h,Nat.and_zero]
 . refine ⟨r7 ha.hb.1,fun l hl=>?_⟩;rw [u0];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=K0 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [q6,uP (h2 he).1,vP (h2 he).2,Nat.and_self]
lemma Vy {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:J}
  (ha:d0 M pairs lanes a) (hb:d0 M pairs lanes b) :
  let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  let xc:=xa|||xb
  d0 M pairs lanes ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,m2 lanes.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw [r4,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Vw]
 . rw [ha.hhi,hb.hhi,Uz]
 . refine ⟨r7 ha.ha.1,fun l hl=>?_⟩;rw [u0];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=K0 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [r4,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨r3 ha.hb.1 hb.hb.1,fun l hl=>?_⟩;rw [p8];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=S3 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [r4];rcases h2 he with h | h
   . rw [uP h,Nat.or_comm,x9 (by rw [Nat.and_assoc,Nat.and_self])]
   . rw [vP h,x9 (by rw [Nat.and_assoc,Nat.and_self])]
lemma Uy {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a:J}
  (j:∀ pq ∈ pairs,M.testBit pq.1=true/\M.testBit pq.2=true)
  (e:∀ p ∈ lanes,p.1&&&M=p.1)
  (ha:d0 M pairs lanes a) :
  let m60:=2^pairs.length - 1
  let lo:=m60^^^a.lo
  let hi:=m60^^^a.hi
  d0 M pairs lanes ⟨M^^^a.tt,lo,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply ar;intro r;have i:=congrArg (fun n=>n.testBit r) ha.sub;simp only [ap,Nat.testBit_xor] at i ⊢;revert i;cases M.testBit r <;> cases a.tt.testBit r <;> simp
 . rw [ha.hlo,Uu (fun pq h=>(j pq h).1)]
 . rw [ha.hhi,Ul (fun pq h=>(j pq h).2)]
 . rw [ha.hs1];apply ar;intro r;simp only [Nat.testBit_xor]
   cases (2^pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
 . rw [ha.ha0,ha.hs0,ha.hs1,ha.hlo,ha.hhi];apply ar;intro r;simp only [ap,Nat.testBit_xor,au,p7,p6]
   by_cases hr:r < pairs.length
   . simp only [hr,↓reduceDIte,decide_true]
     cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
   . simp [hr]
 . rw [ha.ha0];apply ar;intro r;simp only [Nat.testBit_xor]
   cases a.s1.testBit r <;> cases a.s0.testBit r <;> rfl
 . refine ⟨ha.hb.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.hb.2 l hl;refine ⟨h1,fun he=>?_⟩
   have f:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [E9 (e _ f),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.ha.2 l hl;refine ⟨h1,fun he=>?_⟩
   have f:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [E9 (e _ f),hP he,Nat.xor_zero]
 . rw [ha.hc,Nat.or_comm]
 . exact ha.hnc
lemma Tg {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:J} {pz:ℕ}
  (z:∀ p ∈ lanes,p.1≠0)
  (ha:d0 M pairs lanes a) (hb:d0 M pairs lanes b)
  (m:pz < 64^lanes.length)
  (f:∀ l < lanes.length,32 <= b6 pz l)
  (u:∀ l < lanes.length,b6 pz l <= 62)
  (q:Bool) :
  (if q then Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))
   else Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc))) =
  (pz+(a.c&&&b.c)) - ((if q then a.a&&&b.a else a.a|||b.a)|||(if q then a.b|||b.b else a.b&&&b.b)):=by
 have n:∀ (w:J),d0 M pairs lanes w->∀ l < lanes.length,¬(b6 w.a l=1/\b6 w.b l=1):=by
  intro w hw l hl ⟨h1,h2⟩
  have z0:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  have h0:=(hw.ha.2 l hl).2 h1;have hM:=(hw.hb.2 l hl).2 h2;exact z _ z0 (hM.symm.trans h0)
 have hnc_lt_a:a.nc < 64^lanes.length:=ha.hnc ▸ Bp (Bg _) (p5 ha).1;have hnc_lt_b:b.nc < 64^lanes.length:=hb.hnc ▸ Bp (Bg _) (p5 hb).1;have v:a.c < 64^lanes.length:=(p5 ha).1;have hbc_lt:b.c < 64^lanes.length:=(p5 hb).1
 have j:=P4 lanes.length pz (a.c&&&b.c) m (r7 v) (fun l hl=>by
  rw [u0];have:=u l hl;have:=((p5 ha).2 l hl).1;have:=((p5 hb).2 l hl).1;have:=(K0 (by omega:b6 a.c l <= 1) (by omega:b6 b.c l <= 1)).1;omega)
 cases q <;> simp only [↓reduceIte,ac,i2,g9]
 . set d:=(a.a&&&b.nc)|||(b.a&&&a.nc)
   set zc:=(a.a|||b.a)|||(a.b&&&b.b)
   have o:d < 64^lanes.length:=r3 (r7 ha.ha.1) (r7 hb.ha.1);have k:zc < 64^lanes.length:=r3 (r3 ha.ha.1 hb.ha.1) (r7 ha.hb.1)
   have e:∀ l < lanes.length,b6 d l <= 1/\b6 d l+b6 (a.c&&&b.c) l=b6 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have t:=Sv h1 h2 h3 h4 h5 h6
    have s:b6 a.nc l=1^^^(b6 a.a l|||b6 a.b l):=by
     rw [ha.hnc,ha.hc,J5,I2 _ _ hl,p8]
    have r:b6 b.nc l=1^^^(b6 b.a l|||b6 b.b l):=by
     rw [hb.hnc,hb.hc,J5,I2 _ _ hl,p8]
    have y:b6 a.c l=b6 a.a l|||b6 a.b l:=by rw [ha.hc,p8]
    have x:b6 b.c l=b6 b.a l|||b6 b.b l:=by rw [hb.hc,p8]
    simpa [d,zc,p8,u0,s,r,y,x] using t
   have i:=k6 lanes.length pz d m o (fun l hl=>by
    have:=f l hl;have:=(e l hl).1;omega)
   have h:=k6 lanes.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw [j.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
   exact Az lanes.length _ _ i.1 h.1 (fun l hl=>by
    change b6 (pz - d) l=b6 (pz+(a.c&&&b.c) - zc) l;rw [i.2 l hl,h.2 l hl,j.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
 . set d:=(a.b&&&b.nc)|||(b.b&&&a.nc)
   set zc:=(a.a&&&b.a)|||(a.b|||b.b)
   have o:d < 64^lanes.length:=r3 (r7 ha.hb.1) (r7 hb.hb.1);have k:zc < 64^lanes.length:=r3 (r7 ha.ha.1) (r3 ha.hb.1 hb.hb.1)
   have e:∀ l < lanes.length,b6 d l <= 1/\b6 d l+b6 (a.c&&&b.c) l=b6 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have t:=Tc h1 h2 h3 h4 h5 h6
    have s:b6 a.nc l=1^^^(b6 a.a l|||b6 a.b l):=by
     rw [ha.hnc,ha.hc,J5,I2 _ _ hl,p8]
    have r:b6 b.nc l=1^^^(b6 b.a l|||b6 b.b l):=by
     rw [hb.hnc,hb.hc,J5,I2 _ _ hl,p8]
    have y:b6 a.c l=b6 a.a l|||b6 a.b l:=by rw [ha.hc,p8]
    have x:b6 b.c l=b6 b.a l|||b6 b.b l:=by rw [hb.hc,p8]
    simpa [d,zc,p8,u0,s,r,y,x] using t
   have i:=k6 lanes.length pz d m o (fun l hl=>by
    have:=f l hl;have:=(e l hl).1;omega)
   have h:=k6 lanes.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw [j.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
   exact Az lanes.length _ _ i.1 h.1 (fun l hl=>by
    change b6 (pz - d) l=b6 (pz+(a.c&&&b.c) - zc) l;rw [i.2 l hl,h.2 l hl,j.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
lemma Ra {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:J}
  (ha:d0 M pairs lanes a) (hb:d0 M pairs lanes b) (e:Bool) :
  ∀ l < lanes.length,
   let za:=if e then a.a&&&b.a else a.a|||b.a
   let zb:=if e then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   b6 (a.c&&&b.c) l <= b6 zc l:=by
 intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;rw [ha.hc,hb.hc]
 cases e <;> simp only [↓reduceIte,ac,u0,p8]
 . exact Rp h1 h2 h3 h4
 . exact Rz h1 h2 h3 h4
lemma Uh (M p q a b z:ℕ) (hz:z ∈ e3 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only [e3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [ap,aq] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Uw (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ e9 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only [e9,Finset.mem_filter,Finset.mem_singleton] at hz;rcases hz with ⟨rfl,_⟩;revert hd;simp only [Nat.testBit_xor,hp,hq]
 cases a.testBit p <;> cases a.testBit q <;> simp
lemma C0 (M p q a b z:ℕ) (hz:z ∈ e3 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only [e3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [ap,aq] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Ty (M p q a b z:ℕ) (hz:z ∈ e3 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only [e3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [ap,aq] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma B4 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {nu:ℕ} {zs:List ℕ} {ws:List J} (i:∀ w ∈ ws,d0 M pairs lanes w)
  (h:i1 (e3 M) (e9 M) target nu zs (ws.map J.tt).toFinset) :
  b8 true ws=2^pairs.length - 1:=by
 apply ar;intro r;rw [k7,au]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true];have e:=hp _ (List.getElem_mem hr);have j:target.testBit pairs[r].1≠target.testBit pairs[r].2:=by simp [e.2.1,e.2.2.2]
   obtain ⟨t,ht,hd⟩:=Qs (fun w=>w.testBit pairs[r].1≠w.testBit pairs[r].2)
    j (Uh M pairs[r].1 pairs[r].2) (Uw M pairs[r].1 pairs[r].2 e.1 e.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);refine ⟨w,hw,?_⟩;change w.s1.testBit r=true;rw [l6 (i w hw)];simp [hr,hd]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(e1 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,f⟩:=List.any_eq_true.mp h1;change w.s1.testBit r=true at f;rw [l6 (i w hw)] at f;simp [hr] at f
lemma P9 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {zs:List ℕ} {ws:List J} (f:∀ w ∈ ws,d0 M pairs lanes w)
  (h:i1 (e3 M) (e9 M) target 0 zs (ws.map J.tt).toFinset) :
  b8 false ws=2^pairs.length - 1:=by
 apply ar;intro r;rw [k7,au]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true];have i:=hp _ (List.getElem_mem hr);have j:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨i.2.1,i.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=Qt (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    j (C0 M pairs[r].1 pairs[r].2) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw [l5 (f w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(e1 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,e⟩:=List.any_eq_true.mp h1;change w.s0.testBit r=true at e;rw [l5 (f w hw)] at e;simp [hr] at e
lemma z9 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {ws:List J} (m:(ws.map J.tt).Nodup)
  (j:∀ w ∈ ws,d0 M pairs lanes w)
  (h:i1 (e3 M) (e9 M) target nu zs (ws.map J.tt).toFinset)
  (hle:zs.length <= k) (hc:ws.length=k+1) :
  b8 false ws=2^pairs.length - 1:=by
 have e:=m8 h;rw [List.toFinset_card_of_nodup m,List.length_map,hc] at e;have i:zs.length=k:=by omega
 apply ar;intro r;rw [k7,au]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true];have l:=hp _ (List.getElem_mem hr);have n:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨l.2.1,l.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=P8 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    n (C0 M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup m,List.length_map,hc,i])
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw [l5 (j w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(e1 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,f⟩:=List.any_eq_true.mp h1;change w.s0.testBit r=true at f;rw [l5 (j w hw)] at f;simp [hr] at f
theorem P1 {M target:ℕ} {pairs:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false) :
  ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ),i1 (e3 M) (e9 M) target nu zs s->s.card=zs.length ->
  ∃ R S:Finset ℕ,R ⊆ s/\S ⊆ s/\Disjoint R S /\
   ∀ r (hr:r < pairs.length),
    (∃ w ∈ R,w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false) \/
    (∃ w ∈ S,w.testBit pairs[r].1=false/\w.testBit pairs[r].2=true):=by
 intro zs;induction zs with
 | nil=>intro nu s h hc;change s={target} at h;simp [h] at hc
 | cons z zs ih =>
  intro nu s zj hc
  rcases zj with ⟨s',⟨⟨A,e,⟨a,b,zl,rfl,hz⟩,y,hs,rfl⟩,t⟩ |
            ⟨_,⟨A,e,⟨a,rfl,hz⟩,y,hs,rfl⟩,t⟩⟩
  . have q:z ∉ e:=fun hm=>y (hs ▸ Finset.mem_union_right _ hm);have l:=m8 t;rw [Finset.card_insert_of_notMem q] at l;have hs':s=insert a (insert b e):=by rw [hs];ext x;simp
    by_cases m:a ∈ e\/b ∈ e
    . have hrc:e.card >= zs.length:=by
       rw [hs'] at hc;simp only [List.length_cons] at hc;rcases m with ha' | hb'
       . rw [Finset.insert_comm,Finset.insert_eq_of_mem ha'] at hc;have:=Finset.card_insert_le b e;omega
       . rw [Finset.insert_eq_of_mem hb'] at hc;have:=Finset.card_insert_le a e;omega
      have k:(insert z e).card=zs.length+1:=by
       rw [Finset.card_insert_of_notMem q];omega
      refine ⟨s,∅,Finset.Subset.refl _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun r hr=>?_⟩;have o:=hp _ (List.getElem_mem hr)
      obtain ⟨w,hw,hd⟩:=P8 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
       ⟨o.2.1,o.2.2.2⟩ (C0 M pairs[r].1 pairs[r].2) t k
      rcases Finset.mem_insert.mp hw with rfl | hw'
      . rcases C0 M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
        . exact Or.inl ⟨a,hs' ▸ by simp,h1⟩
        . exact Or.inl ⟨b,hs' ▸ by simp,h2⟩
      . exact Or.inl ⟨w,hs' ▸ by simp [hw'],hd⟩
    . push Not at m;obtain ⟨j,p⟩:=m
      have zk:s.card=e.card+2:=by
       rw [hs',Finset.card_insert_of_notMem (by simp [zl,j]),Finset.card_insert_of_notMem p]
      have k:(insert z e).card=zs.length:=by
       rw [Finset.card_insert_of_notMem q];simp only [List.length_cons] at hc;omega
      obtain ⟨R',S',hR',hS',n,z0⟩:=ih nu (insert z e) t k
      have zh:R'.erase z ⊆ e:=fun u hu =>
       (Finset.mem_insert.mp (hR' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
      have zg:S'.erase z ⊆ e:=fun u hu =>
       (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
      by_cases zb:z ∈ R'
      . have za:z ∉ S':=Finset.disjoint_left.mp n zb;have f:S' ⊆ e:=fun u hu=>(Finset.mem_insert.mp (hS' hu)).resolve_left (fun he=>za (he ▸ hu))
        refine ⟨insert a (insert b (R'.erase z)),S',
         hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b zh),
         f.trans (fun u hu=>hs' ▸ by simp [hu]),?_,fun r hr=>?_⟩
        . rw [Finset.disjoint_left];intro u hu zc;rcases Finset.mem_insert.mp hu with rfl | zf
          . exact j (f zc)
          . rcases Finset.mem_insert.mp zf with rfl | ze
            . exact p (f zc)
            . exact Finset.disjoint_left.mp n (Finset.mem_erase.mp ze).2 zc
        . rcases z0 r hr with ⟨w,hw,z2⟩ | ⟨w,hw,z1⟩
          . by_cases v:w=z
            . subst v;rcases C0 M pairs[r].1 pairs[r].2 a b w hz z2 with h1 | h2
              . exact Or.inl ⟨a,by simp,h1⟩
              . exact Or.inl ⟨b,by simp,h2⟩
            . exact Or.inl ⟨w,by simp [v,hw],z2⟩
          . exact Or.inr ⟨w,hw,z1⟩
      . by_cases za:z ∈ S'
        . have i:R' ⊆ e:=fun u hu=>(Finset.mem_insert.mp (hR' hu)).resolve_left (fun he=>zb (he ▸ hu))
          refine ⟨R',insert a (insert b (S'.erase z)),
           i.trans (fun u hu=>hs' ▸ by simp [hu]),
           hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b zg),?_,fun r hr=>?_⟩
          . rw [Finset.disjoint_right];intro u hu zd;rcases Finset.mem_insert.mp hu with rfl | zf
            . exact j (i zd)
            . rcases Finset.mem_insert.mp zf with rfl | ze
              . exact p (i zd)
              . exact Finset.disjoint_right.mp n (Finset.mem_erase.mp ze).2 zd
          . rcases z0 r hr with ⟨w,hw,z2⟩ | ⟨w,hw,z1⟩
            . exact Or.inl ⟨w,hw,z2⟩
            . by_cases v:w=z
              . subst v;rcases Ty M pairs[r].1 pairs[r].2 a b w hz z1 with h1 | h2
                . exact Or.inr ⟨a,by simp,h1⟩
                . exact Or.inr ⟨b,by simp,h2⟩
              . exact Or.inr ⟨w,by simp [v,hw],z1⟩
        . have i:R' ⊆ e:=fun u hu=>(Finset.mem_insert.mp (hR' hu)).resolve_left (fun he=>zb (he ▸ hu));have f:S' ⊆ e:=fun u hu=>(Finset.mem_insert.mp (hS' hu)).resolve_left (fun he=>za (he ▸ hu));exact ⟨R',S',i.trans (fun u hu=>hs' ▸ by simp [hu]),f.trans (fun u hu=>hs' ▸ by simp [hu]),n,z0⟩
  . have q:z ∉ e:=fun hm=>y (hs ▸ Finset.mem_union_right _ hm);have l:=m8 t;rw [Finset.card_insert_of_notMem q] at l;have hs':s=insert a e:=by rw [hs];ext x;simp
    have j:a ∉ e:=by
     intro hm;rw [hs',Finset.insert_eq_of_mem hm] at hc;simp only [List.length_cons] at hc;omega
    have zk:s.card=e.card+1:=by rw [hs',Finset.card_insert_of_notMem j]
    have k:(insert z e).card=zs.length+1:=by
     rw [Finset.card_insert_of_notMem q];simp only [List.length_cons] at hc;omega
    have zi:z=M^^^a:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
    refine ⟨e,{a},fun u hu=>hs' ▸ by simp [hu],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
     Finset.disjoint_singleton_right.mpr j,fun r hr=>?_⟩
    have o:=hp _ (List.getElem_mem hr)
    obtain ⟨w,hw,hd⟩:=P8 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
     ⟨o.2.1,o.2.2.2⟩ (C0 M pairs[r].1 pairs[r].2) t k
    rcases Finset.mem_insert.mp hw with rfl | hw'
    . right;refine ⟨a,Finset.mem_singleton_self _,?_⟩;rw [zi,Nat.testBit_xor,Nat.testBit_xor,o.1,o.2.2.1] at hd
      cases ha1:a.testBit pairs[r].1 <;> cases ha2:a.testBit pairs[r].2 <;> simp_all
    . exact Or.inl ⟨w,hw',hd⟩
lemma Au {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (ws:List J) (h:∀ w ∈ ws,d0 M pairs lanes w)
  (R S:Finset ℕ)
  (hR:R ⊆ (ws.map J.tt).toFinset) (hS:S ⊆ (ws.map J.tt).toFinset) (q:Disjoint R S)
  (z:∀ r (hr:r < pairs.length),
   (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
   (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true)) :
  q2 (2^pairs.length - 1) ws=true:=by
 rw [R5,af]
 set m60:=2^pairs.length - 1
 set once:=m60^^^f7 ws
 have y:∀ w ∈ ws,land once w.s0≠0->w.tt ∈ R:=by
  intro w hw o
  have z0:∃ r,(once&&&w.s0).testBit r=true:=by
   by_contra v;push Not at v
   apply o;apply ar;intro r;have h0:(once&&&w.s0).testBit r=false:=by cases hb:(once&&&w.s0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw [i2,Nat.zero_testBit,h0]
  obtain ⟨r,e⟩:=z0;rw [ap,af] at e;have l:=e.2;rw [l5 (h w hw)] at l
  split_ifs at l with hr
  rw [af,Bool.not_eq_true'] at l;have j:w.s1.testBit r=true:=by rw [l6 (h w hw)];simp [hr,l.1,l.2]
  have k:(f7 ws).testBit r=false:=by
   have ho:=e.1;simp only [once,m60,Nat.testBit_xor,au,hr,decide_true] at ho
   cases hd:(f7 ws).testBit r <;> simp [hd] at ho ⊢
  rcases z r hr with ⟨u,hu,f,i⟩ | ⟨u,hu,f,i⟩
  . obtain ⟨w',hw',rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw [l6 (h w' hw')];simp [hr,f,i]
    have p:=I5 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
  . exfalso;obtain ⟨w',hw',rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw [l6 (h w' hw')];simp [hr,f,i]
    have p:=I5 ws r k w hw w' hw' j hw'_s1;rw [<- p,l.1] at f;cases f
 have x:∀ w ∈ ws,land once w.a0≠0->w.tt ∈ S:=by
  intro w hw o
  have z0:∃ r,(once&&&w.a0).testBit r=true:=by
   by_contra v;push Not at v
   apply o;apply ar;intro r;have h0:(once&&&w.a0).testBit r=false:=by cases hb:(once&&&w.a0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw [i2,Nat.zero_testBit,h0]
  obtain ⟨r,e⟩:=z0;rw [ap,af] at e;have m:=e.2;rw [t8 (h w hw)] at m
  split_ifs at m with hr
  rw [af,Bool.not_eq_true'] at m;have j:w.s1.testBit r=true:=by rw [l6 (h w hw)];simp [hr,m.1,m.2]
  have k:(f7 ws).testBit r=false:=by
   have ho:=e.1;simp only [once,m60,Nat.testBit_xor,au,hr,decide_true] at ho
   cases hd:(f7 ws).testBit r <;> simp [hd] at ho ⊢
  rcases z r hr with ⟨u,hu,f,i⟩ | ⟨u,hu,f,i⟩
  . exfalso;obtain ⟨w',hw',rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw [l6 (h w' hw')];simp [hr,f,i]
    have p:=I5 ws r k w hw w' hw' j hw'_s1;rw [<- p,m.1] at f;cases f
  . obtain ⟨w',hw',rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw [l6 (h w' hw')];simp [hr,f,i]
    have p:=I5 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
 constructor
 . rw [List.all_eq_true];intro w hw;unfold C4;rw [ad]
   by_cases h1:land once w.s0=0
   . exact Or.inl (Nat.beq_eq.mpr h1)
   . right;apply Nat.beq_eq.mpr
     by_contra h2
     exact Finset.disjoint_left.mp q (y w hw h1) (x w hw h2)
 . rw [Nat.beq_eq];apply ar;intro r;rw [Sd,au]
   by_cases hr:r < pairs.length
   . simp only [hr,decide_true,List.any_eq_true];rcases z r hr with ⟨u,hu,f,i⟩ | ⟨u,hu,f,i⟩
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu));refine ⟨w,hw,?_⟩
       have s:beq (land once w.a0) 0=true:=Nat.beq_eq.mpr (by
        by_contra o;exact Finset.disjoint_left.mp q hu (x w hw o))
       unfold w4;simp only [s,↓reduceIte]
       by_cases t:beq (land once w.s0) 0=true
       . simp only [t,↓reduceIte];rw [l6 (h w hw)];simp [hr,f,i]
       . simp only [t,ac,↓reduceIte];rw [l5 (h w hw)];simp [hr,f,i]
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu));refine ⟨w,hw,?_⟩
       have t:beq (land once w.s0) 0=true:=Nat.beq_eq.mpr (by
        by_contra o;exact Finset.disjoint_right.mp q hu (y w hw o))
       unfold w4;simp only [t,↓reduceIte]
       by_cases s:beq (land once w.a0) 0=true
       . simp only [s,↓reduceIte];rw [l6 (h w hw)];simp [hr,f,i]
       . simp only [s,ac,↓reduceIte];rw [t8 (h w hw)];simp [hr,f,i]
   . simp only [hr,decide_false]
     cases ha:ws.any (fun w=>(w4 once w).testBit r)
     . rfl
     . exfalso;obtain ⟨w,hw,n⟩:=List.any_eq_true.mp ha;unfold w4 at n
       split_ifs at n
       . rw [l6 (h w hw)] at n;simp [hr] at n
       . rw [t8 (h w hw)] at n;simp [hr] at n
       . rw [l5 (h w hw)] at n;simp [hr] at n
lemma P5 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {ws:List J} (l:(ws.map J.tt).Nodup)
  (j:∀ w ∈ ws,d0 M pairs lanes w)
  (h:i1 (e3 M) (e9 M) target nu zs (ws.map J.tt).toFinset)
  (hle:zs.length <= k) (hc:ws.length=k) :
  q2 (2^pairs.length - 1) ws=true:=by
 have f:=m8 h;rw [List.toFinset_card_of_nodup l,List.length_map,hc] at f
 by_cases htight:zs.length+1=k
 . have n:=z9 hp l j h (Nat.le_refl _) (by omega);refine Au ws j (ws.map J.tt).toFinset ∅ (Finset.Subset.refl _) (Finset.empty_subset _) (Finset.disjoint_empty_right _) (fun r hr=>?_);left;have i:=congrArg (fun x=>x.testBit r) n;rw [k7,au] at i;simp only [hr,decide_true,List.any_eq_true] at i;obtain ⟨w,hw,e⟩:=i;change w.s0.testBit r=true at e;rw [l5 (j w hw)] at e;simp only [hr,↓reduceDIte,af,Bool.not_eq_true'] at e;exact ⟨w.tt,List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,hw,rfl⟩),e.1,e.2⟩
 . have o:zs.length=k:=by omega
   obtain ⟨R,S,hR,hS,m,p⟩ :=
    P1 hp zs nu (ws.map J.tt).toFinset h (by rw [List.toFinset_card_of_nodup l,List.length_map,hc,o])
   exact Au ws j R S hR hS m p
lemma Se {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {nw:J} {r:List J} (z:((nw::r).map J.tt).Nodup)
  (q:∀ w ∈ nw::r,d0 M pairs lanes w)
  (h:i1 (e3 M) (e9 M) target nu zs ((nw::r).map J.tt).toFinset)
  (hle:zs.length <= k) (hc:(nw::r).length=k) :
  (beq (lor (b8 true r) nw.s0) (2^pairs.length - 1) ||
   beq (lor (b8 true r) nw.a0) (2^pairs.length - 1))=true:=by
 have o:=m8 h;rw [List.toFinset_card_of_nodup z,List.length_map,hc] at o
 have s:∃ R S:Finset ℕ,R ⊆ ((nw::r).map J.tt).toFinset/\S ⊆ ((nw::r).map J.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < pairs.length),
    (∃ u ∈ R,u.testBit pairs[i].1=true/\u.testBit pairs[i].2=false) \/
    (∃ u ∈ S,u.testBit pairs[i].1=false/\u.testBit pairs[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have z1:=z9 hp z q h (Nat.le_refl _) (by omega);refine ⟨((nw::r).map J.tt).toFinset,∅,Finset.Subset.refl _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun i hi=>?_⟩;left;have p:=congrArg (fun x=>x.testBit i) z1;rw [k7,au] at p;simp only [hi,decide_true,List.any_eq_true] at p;obtain ⟨w,hw,n⟩:=p;change w.s0.testBit i=true at n;rw [l5 (q w hw)] at n;simp only [hi,↓reduceDIte,af,Bool.not_eq_true'] at n;exact ⟨w.tt,List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,hw,rfl⟩),n.1,n.2⟩
  . exact P1 hp zs nu _ h (by rw [List.toFinset_card_of_nodup z,List.length_map,hc];omega)
 obtain ⟨R,S,hR,hS,z0,y⟩:=s;have e:=q nw (by simp);have j:∀ w ∈ r,d0 M pairs lanes w:=fun w hw=>q w (by simp [hw])
 have v:∀ i,pairs.length <= i->(b8 true r).testBit i=false:=fun i hi=>by
  rw [k7];simp only [List.any_eq_false];intro w hw;change ¬ w.s1.testBit i=true;rw [l6 (j w hw)];simp [show ¬ i < pairs.length by omega]
 rw [ad,Nat.beq_eq,Nat.beq_eq]
 by_cases t:nw.tt ∈ R
 . left;apply ar;intro i;rw [g9,aq,au]
   by_cases hi:i < pairs.length
   . simp only [hi,decide_true,ad];rcases y i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu));rcases List.mem_cons.mp hw with rfl | f
       . right;rw [l5 e];simp [hi,m,l]
       . left;rw [k7,List.any_eq_true];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw [l6 (j w f)];simp [hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu));rcases List.mem_cons.mp hw with rfl | f
       . exact absurd hu (Finset.disjoint_left.mp z0 t)
       . left;rw [k7,List.any_eq_true];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw [l6 (j w f)];simp [hi,m,l]
   . simp only [hi,decide_false,v i (Nat.le_of_not_lt hi),al];rw [l5 e];simp [hi]
 . right;apply ar;intro i;rw [g9,aq,au]
   by_cases hi:i < pairs.length
   . simp only [hi,decide_true,ad];rcases y i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu));rcases List.mem_cons.mp hw with rfl | f
       . exact absurd hu t
       . left;rw [k7,List.any_eq_true];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw [l6 (j w f)];simp [hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu));rcases List.mem_cons.mp hw with rfl | f
       . right;rw [t8 e];simp [hi,m,l]
       . left;rw [k7,List.any_eq_true];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw [l6 (j w f)];simp [hi,m,l]
   . simp only [hi,decide_false,v i (Nat.le_of_not_lt hi),al];rw [t8 e];simp [hi]
lemma Bi {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {nw kw:J} {r:List J} (z1:((nw::kw::r).map J.tt).Nodup)
  (t:∀ w ∈ nw::kw::r,d0 M pairs lanes w)
  (h:i1 (e3 M) (e9 M) target nu zs ((nw::kw::r).map J.tt).toFinset)
  (hle:zs.length <= k) (hc:(nw::kw::r).length=k) :
  v0 (2^pairs.length - 1) (b8 true r) nw.s0 nw.a0 kw.s0 kw.a0=true:=by
 have q:=m8 h;rw [List.toFinset_card_of_nodup z1,List.length_map,hc] at q
 have y:∃ R S:Finset ℕ,R ⊆ ((nw::kw::r).map J.tt).toFinset/\S ⊆ ((nw::kw::r).map J.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < pairs.length),
    (∃ u ∈ R,u.testBit pairs[i].1=true/\u.testBit pairs[i].2=false) \/
    (∃ u ∈ S,u.testBit pairs[i].1=false/\u.testBit pairs[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have z2:=z9 hp z1 t h (Nat.le_refl _) (by omega);refine ⟨((nw::kw::r).map J.tt).toFinset,∅,Finset.Subset.refl _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun i hi=>?_⟩;left;have v:=congrArg (fun x=>x.testBit i) z2;rw [k7,au] at v;simp only [hi,decide_true,List.any_eq_true] at v;obtain ⟨w,hw,m⟩:=v;change w.s0.testBit i=true at m;rw [l5 (t w hw)] at m;simp only [hi,↓reduceDIte,af,Bool.not_eq_true'] at m;exact ⟨w.tt,List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,hw,rfl⟩),m.1,m.2⟩
  . exact P1 hp zs nu _ h (by rw [List.toFinset_card_of_nodup z1,List.length_map,hc];omega)
 obtain ⟨R,S,hR,hS,l,zb⟩:=y;have e:=t nw (by simp);have f:=t kw (by simp);have n:∀ w ∈ r,d0 M pairs lanes w:=fun w hw=>t w (by simp [hw])
 have za:∀ i,pairs.length <= i->(b8 true r).testBit i=false:=fun i hi=>by
  rw [k7];simp only [List.any_eq_false];intro w hw;change ¬ w.s1.testBit i=true;rw [l6 (n w hw)];simp [show ¬ i < pairs.length by omega]
 have j:∀ (b1 b2:Bool),
   (b1=true->nw.tt ∉ S)->(b1=false->nw.tt ∉ R) ->
   (b2=true->kw.tt ∉ S)->(b2=false->kw.tt ∉ R) ->
   lor (lor (b8 true r) (if b1 then nw.s0 else nw.a0)) (if b2 then kw.s0 else kw.a0)=2^pairs.length - 1:=by
  intro b1 b2 zc zd ze zf;apply ar;intro i;rw [g9,g9,aq,aq,au]
  by_cases hi:i < pairs.length
  . simp only [hi,decide_true,ad];rcases zb i hi with ⟨u,hu,p,o⟩ | ⟨u,hu,p,o⟩
    . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu));rcases List.mem_cons.mp hw with rfl | hw'
      . cases b1;· exact absurd hu (zd rfl)
        . left;right;simp only [↓reduceIte,ac];rw [l5 e];simp [hi,p,o]
      . rcases List.mem_cons.mp hw' with rfl | s
        . cases b2;· exact absurd hu (zf rfl)
          . right;simp only [↓reduceIte,ac];rw [l5 f];simp [hi,p,o]
        . left;left;rw [k7,List.any_eq_true];refine ⟨w,s,?_⟩;change w.s1.testBit i=true;rw [l6 (n w s)];simp [hi,p,o]
    . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu));rcases List.mem_cons.mp hw with rfl | hw'
      . cases b1;· left;right;simp only [↓reduceIte,ac];rw [t8 e];simp [hi,p,o]
        . exact absurd hu (zc rfl)
      . rcases List.mem_cons.mp hw' with rfl | s
        . cases b2;· right;simp only [↓reduceIte,ac];rw [t8 f];simp [hi,p,o]
          . exact absurd hu (ze rfl)
        . left;left;rw [k7,List.any_eq_true];refine ⟨w,s,?_⟩;change w.s1.testBit i=true;rw [l6 (n w s)];simp [hi,p,o]
  . simp only [hi,decide_false,za i (Nat.le_of_not_lt hi),al]
    cases b1 <;> cases b2 <;> simp only [↓reduceIte,ac]
    . rw [t8 e,t8 f];simp [hi]
    . rw [t8 e,l5 f];simp [hi]
    . rw [l5 e,t8 f];simp [hi]
    . rw [l5 e,l5 f];simp [hi]
 unfold v0;simp only [a6,d4,ad,Nat.beq_eq]
 by_cases z:nw.tt ∈ R <;> by_cases z0:kw.tt ∈ R
 . left;exact j true true (fun _=>Finset.disjoint_left.mp l z) (by simp) (fun _=>Finset.disjoint_left.mp l z0) (by simp)
 . right;left;exact j true false (fun _=>Finset.disjoint_left.mp l z) (by simp) (by simp) (fun _=>z0)
 . right;right;left;exact j false true (by simp) (fun _=>z) (fun _=>Finset.disjoint_left.mp l z0) (by simp)
 . right;right;right;exact j false false (by simp) (fun _=>z) (by simp) (fun _=>z0)
lemma Q0 {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List J}
  (k:(ws.map J.tt).Nodup)
  (h:i1 (e3 M) (e9 M) target nb.toNat zs (ws.map J.tt).toFinset) (t:zs.length <= 1) :
  t1 nb target (M^^^target) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=I4 k h;simp [t1,d4,ha]
 | cons z zs =>
  have q:zs=[]:=List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at t;omega);subst q
  rcases h with ⟨s',⟨⟨A,e,⟨a,b,v,rfl,hz⟩,j,hs,rfl⟩,f⟩ |
            ⟨o,⟨A,e,⟨a,rfl,hz⟩,j,hs,rfl⟩,f⟩⟩
  . change insert z e={target} at f;have l:z ∉ e:=fun hm=>j (hs ▸ Finset.mem_union_right _ hm)
    have n:e=∅:=by
     have hc:=congrArg Finset.card f;rw [Finset.card_insert_of_notMem l,Finset.card_singleton] at hc;exact Finset.card_eq_zero.mp (by omega)
    subst n;have m:z=target:=Finset.singleton_injective (by simpa using f);subst m;have hs':(ws.map J.tt).toFinset={a,b}:=by simpa using hs
    have p:ws.length=2:=by
     rw [<- List.length_map J.tt,<- List.toFinset_card_of_nodup k,hs',Finset.card_pair v]
    match ws,p,hs' with
    | [x,y],_,hs' =>
     have i:({x.tt,y.tt}:Finset ℕ)={a,b}:=by simpa using hs'
     have r:(x.tt=a/\y.tt=b)\/(x.tt=b/\y.tt=a):=by
      have hx:x.tt ∈ ({a,b}:Finset ℕ):=i ▸ by simp
      have hy:y.tt ∈ ({a,b}:Finset ℕ):=i ▸ by simp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy;have s:x.tt≠y.tt:=by simpa using (List.nodup_cons.mp k).1
      rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
       first | exact absurd (h1.trans h2.symm) s | exact Or.inl ⟨h1,h2⟩ | exact Or.inr ⟨h1,h2⟩
     simp only [e3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz;rcases r with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he <;> simp [t1,d4,h1,h2,<- he]
     . rcases hz.1 with he | he
       . simp only [t1,d4,ad,Nat.beq_eq,i2];left;rw [h1,h2,Nat.and_comm,<- he]
       . simp only [t1,d4,ad,Nat.beq_eq,g9];right;rw [h1,h2,Nat.or_comm,<- he]
  . cases nb with
    | false=>simp at o
    | true =>
     change insert z e={target} at f;have l:z ∉ e:=fun hm=>j (hs ▸ Finset.mem_union_right _ hm)
     have n:e=∅:=by
      have hc:=congrArg Finset.card f;rw [Finset.card_insert_of_notMem l,Finset.card_singleton] at hc;exact Finset.card_eq_zero.mp (by omega)
     subst n;have m:z=target:=Finset.singleton_injective (by simpa using f);subst m;have hs':(ws.map J.tt).toFinset={a}:=by simpa using hs
     obtain ⟨x,rfl,hx⟩:=I4 k hs';simp only [e9,Finset.mem_filter,Finset.mem_singleton] at hz
     have u:a=M^^^z:=by
      have:=congrArg (M^^^·) hz.1;simpa [<- Nat.xor_assoc] using this.symm
     simp [t1,d4,hx,u]
lemma Bb {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List J}
  (xd:(ws.map J.tt).Nodup) (zr:∀ w ∈ ws,w.tt&&&M=w.tt) (xb:target≠0) (xa:target≠M)
  (h:i1 (e3 M) (e9 M) target nb.toNat zs (ws.map J.tt).toFinset) (hle:zs.length <= 2) :
  w6 nb M target (M^^^target) ws=true:=by
 have j:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=by
  intro a ha;constructor
  . apply ar;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only [ap,Nat.testBit_xor,Nat.zero_testBit] at hr ⊢;revert hr;cases M.testBit r <;> cases a.testBit r <;> simp
  . apply ar;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only [ap,aq,Nat.testBit_xor] at hr ⊢;revert hr;cases M.testBit r <;> cases a.testBit r <;> simp
 by_cases h1:zs.length <= 1
 . have zu:=Q0 xd h h1
   cases ws with
   | nil=>simp [t1] at zu
   | cons a t =>
    cases t with
    | nil=>simpa [w6,t1] using zu
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only [t1,d4,ad,Nat.beq_eq] at zu;simp only [w6,a6,d4,ad,Nat.beq_eq];rcases zu with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp [t1] at zu
 . have zw:zs.length=2:=by omega
   have zc:=m8 h;rw [List.toFinset_card_of_nodup xd,List.length_map,zw] at zc
   match zs,zw with
   | [z1,z2],_ =>
    have xv:∃ isU1 isU2 s1 g8,
      isU1.toNat+isU2.toNat <= nb.toNat /\
      p9 (e3 M) (e9 M) isU1 (ws.map J.tt).toFinset z1 s1 /\
      p9 (e3 M) (e9 M) isU2 s1 z2 g8/\g8={target}:=by
     rcases h with ⟨s1,⟨hs1,⟨g8,⟨zh,zb⟩ | ⟨xu,zh,zb⟩⟩⟩ | ⟨xw,hs1,⟨g8,⟨zh,zb⟩ | ⟨xu,zh,zb⟩⟩⟩⟩
     . exact ⟨false,false,s1,g8,by simp,hs1,zh,zb⟩
     . exact ⟨false,true,s1,g8,by simp;omega,hs1,zh,zb⟩
     . exact ⟨true,false,s1,g8,by simp;omega,hs1,zh,zb⟩
     . exact ⟨true,true,s1,g8,by cases nb <;> simp at xw xu,hs1,zh,zb⟩
    obtain ⟨isU1,isU2,s1,g8,zf,⟨A1,rest1,s,xk,hs0,rfl⟩,⟨A2,zp,o,xj,hs1,rfl⟩,zb⟩:=xv;have xr:z2 ∉ zp:=fun hm=>xj (hs1 ▸ Finset.mem_union_right _ hm)
    have xt:zp=∅:=by
     have hc:=congrArg Finset.card zb;rw [Finset.card_insert_of_notMem xr,Finset.card_singleton] at hc;exact Finset.card_eq_zero.mp (by omega)
    subst xt;have hz2g:z2=target:=Finset.singleton_injective (by simpa using zb);subst z2;have hs1':insert z1 rest1=A2:=by simpa using hs1
    have zj:z1 ∉ rest1:=fun hm=>xk (hs0 ▸ Finset.mem_union_right _ hm)
    have zz:ws≠[]:=by
     intro he;subst he;simp only [List.map_nil,List.toFinset_nil] at hs0
     cases isU1
     . rcases s with ⟨a,_,_,rfl,_⟩;exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp):a ∈ (∅:Finset ℕ)) (Finset.notMem_empty a)
     . rcases s with ⟨a,rfl,_⟩;exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp):a ∈ (∅:Finset ℕ)) (Finset.notMem_empty a)
    match ws,zc,zz with
    | [x],_,_ =>
     have zm:({x.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     cases isU1 with
     | false =>
      exfalso;rcases s with ⟨a,b,zy,rfl,_⟩;have ha:a ∈ ({x.tt}:Finset ℕ):=zm ▸ Finset.mem_union_left _ (by simp);have hb:b ∈ ({x.tt}:Finset ℕ):=zm ▸ Finset.mem_union_left _ (by simp);simp only [Finset.mem_singleton] at ha hb;exact zy (ha.trans hb.symm)
     | true =>
      rcases s with ⟨a,rfl,za⟩;have xs:x.tt=a:=(Finset.mem_singleton.mp (zm ▸ Finset.mem_union_left _ (by simp))).symm;have e:z1=M^^^a:=Finset.mem_singleton.mp (Finset.mem_filter.mp za).1
      have zt:rest1 ⊆ {a}:=fun u hu=>by
       have:u ∈ ({x.tt}:Finset ℕ):=zm ▸ Finset.mem_union_right _ hu;simpa [xs] using this
      cases isU2 with
      | false =>
       exfalso;rcases o with ⟨u,v,z,rfl,l⟩;have zq:({u,v}:Finset ℕ) ⊆ {z1,a}:=hs1' ▸ Finset.insert_subset_insert z1 zt;have hu:u=z1\/u=a:=by simpa using zq (by simp)
       have hv:v=z1\/v=a:=by simpa using zq (by simp)
       have m:(u=z1/\v=a)\/(u=a/\v=z1):=by
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
         first | exact absurd rfl z | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
       have z0:=j a (xs ▸ zr x (by simp));simp only [e3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at l;rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
       . rcases l.1 with h | h
         . exact xb (h.trans (e ▸ z0.1))
         . exact xa (h.trans (e ▸ z0.2))
       . rcases l.1 with h | h
         . exact xb (h.trans (Nat.and_comm _ _ ▸ e ▸ z0.1))
         . exact xa (h.trans (Nat.or_comm _ _ ▸ e ▸ z0.2))
      | true =>
       cases nb <;> simp at zf
    | [x,y],_,_ =>
     have hndxy:x.tt≠y.tt:=by simpa using (List.nodup_cons.mp xd).1
     have xh:({x.tt,y.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     have i:∀ u,u ∈ A1 ∪ rest1->u=x.tt\/u=y.tt:=fun u hu=>by
      rw [<- xh] at hu;simpa only [Finset.mem_insert,Finset.mem_singleton] using hu
     cases isU1 with
     | false =>
      rcases s with ⟨a,b,zy,rfl,za⟩
      have xf:(a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt):=by
       have ha:=i a (Finset.mem_union_left _ (by simp));have hb:=i b (Finset.mem_union_left _ (by simp))
       rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | exact absurd rfl zy | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
      have zl:z1=x.tt&&&y.tt\/z1=x.tt|||y.tt:=by
       simp only [e3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at za;rcases xf with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
       . exact za.1
       . rcases za.1 with h | h
         . left;rw [h,Nat.and_comm]
         . right;rw [h,Nat.or_comm]
      cases isU2 with
      | false =>
       rcases o with ⟨u,v,z,rfl,l⟩
       have zd:z1=u\/z1=v:=by
        have:z1 ∈ ({u,v}:Finset ℕ):=hs1' ▸ Finset.mem_insert_self _ _;simpa using this
       have ze:∃ w,(w=x.tt\/w=y.tt)/\((u=z1/\v=w)\/(u=w/\v=z1)):=by
        rcases zd with rfl | rfl
        . have hv:v ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:Finset ℕ)))).resolve_left z.symm;exact ⟨v,i v (Finset.mem_union_right _ hv),Or.inl ⟨rfl,rfl⟩⟩
        . have hu:u ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:Finset ℕ)))).resolve_left z;exact ⟨u,i u (Finset.mem_union_right _ hu),Or.inr ⟨rfl,rfl⟩⟩
       obtain ⟨w,hw,zi⟩:=ze;simp only [e3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at l
       have zg:target=z1&&&w\/target=z1|||w:=by
        rcases zi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact l.1
        . rcases l.1 with h | h
          . left;rw [h,Nat.and_comm]
          . right;rw [h,Nat.or_comm]
       have f:∀ p q:ℕ,(p&&&q)&&&p=p&&&q/\(p&&&q)|||p=p /\
         (p|||q)&&&p=p/\(p|||q)|||p=p|||q:=fun p q=>by
        refine ⟨?_,?_,?_,?_⟩ <;> (apply ar;intro r;simp only [ap,aq];cases p.testBit r <;> cases q.testBit r <;> rfl)
       simp only [w6,a6,d4,ad,Nat.beq_eq,i2,g9];rcases zl with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases zg with h | h
       . right;right;left;rw [h,(f x.tt y.tt).1]
       . left;rw [h,(f x.tt y.tt).2.1]
       . right;right;left;rw [h,Nat.and_comm x.tt y.tt,(f y.tt x.tt).1,Nat.and_comm]
       . right;left;rw [h,Nat.and_comm x.tt y.tt,(f y.tt x.tt).2.1]
       . left;rw [h,(f x.tt y.tt).2.2.1]
       . right;right;right;left;rw [h,(f x.tt y.tt).2.2.2]
       . right;left;rw [h,Nat.or_comm x.tt y.tt,(f y.tt x.tt).2.2.1]
       . right;right;right;left;rw [h,Nat.or_comm x.tt y.tt,(f y.tt x.tt).2.2.2,Nat.or_comm]
      | true =>
       cases nb with
       | false=>simp at zf
       | true =>
        rcases o with ⟨u,rfl,l⟩;have xi:z1=u:=Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
        have zk:z1=M^^^target:=by
         have h1:=Finset.mem_singleton.mp (Finset.mem_filter.mp l).1;rw [<- xi] at h1;have:=congrArg (M^^^·) h1;simpa [<- Nat.xor_assoc] using this.symm
        simp only [w6,a6,d4,ad,Nat.beq_eq,i2,g9,q8];rcases zl with he | he
        . right;right;right;right;left;exact he.symm.trans zk
        . right;right;right;right;right;left;exact he.symm.trans zk
     | true =>
      cases nb with
      | false=>simp at zf
      | true =>
       cases isU2 with
       | true=>simp at zf
       | false =>
        rcases s with ⟨a,rfl,za⟩;rcases o with ⟨u,v,z,rfl,l⟩;have xp:a=x.tt\/a=y.tt:=i a (Finset.mem_union_left _ (by simp));have e:z1=M^^^a:=Finset.mem_singleton.mp (Finset.mem_filter.mp za).1
        have zd:z1=u\/z1=v:=by
         have:z1 ∈ ({u,v}:Finset ℕ):=hs1' ▸ Finset.mem_insert_self _ _;simpa using this
        have ze:∃ w,(w=x.tt\/w=y.tt)/\((u=z1/\v=w)\/(u=w/\v=z1)):=by
         rcases zd with rfl | rfl
         . have hv:v ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:Finset ℕ)))).resolve_left z.symm;exact ⟨v,i v (Finset.mem_union_right _ hv),Or.inl ⟨rfl,rfl⟩⟩
         . have hu:u ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:Finset ℕ)))).resolve_left z;exact ⟨u,i u (Finset.mem_union_right _ hu),Or.inr ⟨rfl,rfl⟩⟩
        obtain ⟨w,hw,zi⟩:=ze;simp only [e3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at l
        have zg:target=z1&&&w\/target=z1|||w:=by
         rcases zi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
         . exact l.1
         . rcases l.1 with h | h
           . left;rw [h,Nat.and_comm]
           . right;rw [h,Nat.or_comm]
        simp only [w6,a6,d4,ad,Nat.beq_eq,i2,g9,q8];rcases xp with rfl | rfl <;> rcases hw with rfl | rfl
        . exfalso;have z0:=j x.tt (zr x (by simp));rcases zg with h | h
          . exact xb (h.trans (e ▸ z0.1))
          . exact xa (h.trans (e ▸ z0.2))
        . rcases zg with h | h
          . right;right;right;right;right;right;left;exact (e ▸ h).symm
          . right;right;right;right;right;right;right;left;exact (e ▸ h).symm
        . rcases zg with h | h
          . right;right;right;right;right;right;right;right;left;rw [Nat.and_comm];exact (e ▸ h).symm
          . right;right;right;right;right;right;right;right;right;rw [Nat.or_comm];exact (e ▸ h).symm
        . exfalso;have z0:=j y.tt (zr y (by simp));rcases zg with h | h
          . exact xb (h.trans (e ▸ z0.1))
          . exact xa (h.trans (e ▸ z0.2))
    | [x,y,w],_,_ =>
     have zv:x.tt≠y.tt/\x.tt≠w.tt/\y.tt≠w.tt:=by
      have h1:=List.nodup_cons.mp xd;have h2:=List.nodup_cons.mp h1.2;exact ⟨fun he=>h1.1 (by simp [he]),fun he=>h1.1 (by simp [he]),fun he=>h2.1 (by simp [he])⟩
     have xg:({x.tt,y.tt,w.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     have zo:(A1 ∪ rest1).card=3:=by
      rw [<- xg,Finset.card_insert_of_notMem (by simp [zv.1,zv.2.1]),
        Finset.card_insert_of_notMem (by simp [zv.2.2]),Finset.card_singleton]
     cases isU1 with
     | true =>
      exfalso;rcases s with ⟨a,rfl,_⟩
      have zn:rest1.card <= 1:=by
       cases isU2
       . rcases o with ⟨u,v,z,rfl,_⟩;have xm:(insert z1 rest1).card=2:=by rw [hs1',Finset.card_pair z]
         rw [Finset.card_insert_of_notMem zj] at xm;omega
       . rcases o with ⟨u,rfl,_⟩;have xn:(insert z1 rest1).card=1:=by rw [hs1',Finset.card_singleton]
         rw [Finset.card_insert_of_notMem zj] at xn;omega
      have hu:=Finset.card_union_le ({a}:Finset ℕ) rest1;rw [Finset.card_singleton] at hu;omega
     | false =>
      rcases s with ⟨a,b,zy,rfl,za⟩
      cases isU2 with
      | true =>
       exfalso;rcases o with ⟨u,rfl,_⟩;have xn:(insert z1 rest1).card=1:=by rw [hs1',Finset.card_singleton]
       rw [Finset.card_insert_of_notMem zj] at xn;have hr0:rest1.card=0:=by omega
       have hu:=Finset.card_union_le ({a,b}:Finset ℕ) rest1;have h2:=Finset.card_insert_le a {b};simp at h2;omega
      | false =>
       rcases o with ⟨u,v,z,rfl,l⟩
       have zn:rest1.card=1:=by
        have xm:(insert z1 rest1).card=2:=by rw [hs1',Finset.card_pair z]
        rw [Finset.card_insert_of_notMem zj] at xm;omega
       obtain ⟨c,xl⟩:=Finset.card_eq_one.mp zn;subst xl
       have m:(u=z1/\v=c)\/(u=c/\v=z1):=by
        have h1:u ∈ ({z1,c}:Finset ℕ):=hs1' ▸ by simp
        have h2:v ∈ ({z1,c}:Finset ℕ):=hs1' ▸ by simp
        simp only [Finset.mem_insert,Finset.mem_singleton] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
         first | exact absurd rfl z | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
       have zx:({a,b,c}:Finset ℕ)={x.tt,y.tt,w.tt}:=by
        rw [xg];ext q;simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton];tauto
       have xq:a≠c:=by
        intro he;subst he;have:({a,b}:Finset ℕ) ∪ {a}={a,b}:=by ext q;simp
        rw [this] at zo;have:=Finset.card_insert_le a {b};simp at this;omega
       have xo:b≠c:=by
        intro he;subst he;have:({a,b}:Finset ℕ) ∪ {b}={a,b}:=by ext q;simp
        rw [this] at zo;have:=Finset.card_insert_le a {b};simp at this;omega
       have xc:(c=w.tt/\((a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt))) \/
              (c=y.tt/\((a=x.tt/\b=w.tt)\/(a=w.tt/\b=x.tt))) \/
              (c=x.tt/\((a=y.tt/\b=w.tt)\/(a=w.tt/\b=y.tt))):=by
        have ha:a ∈ ({x.tt,y.tt,w.tt}:Finset ℕ):=zx ▸ by simp
        have hb:b ∈ ({x.tt,y.tt,w.tt}:Finset ℕ):=zx ▸ by simp
        have hc':c ∈ ({x.tt,y.tt,w.tt}:Finset ℕ):=zx ▸ by simp
        simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb hc'
        rcases hc' with rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
         first
         | exact absurd rfl zy
         | exact absurd rfl xq
         | exact absurd rfl xo
         | exact Or.inl ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩
         | exact Or.inl ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩
         | exact Or.inr (Or.inl ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩)
         | exact Or.inr (Or.inl ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩)
         | exact Or.inr (Or.inr ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩)
         | exact Or.inr (Or.inr ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩)
       simp only [e3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at za l
       have zg:target=z1&&&c\/target=z1|||c:=by
        rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact l.1
        . rcases l.1 with h | h
          . left;rw [h,Nat.and_comm]
          . right;rw [h,Nat.or_comm]
       simp only [w6,a6,d4,ad,Nat.beq_eq,i2,g9]
       have xe:∀ p q r:ℕ,(p&&&q)&&&r=(q&&&p)&&&r/\(p|||q)|||r=(q|||p)|||r /\
         (p&&&r)&&&q=(p&&&q)&&&r/\(q&&&r)&&&p=(p&&&q)&&&r /\
         (p|||r)|||q=(p|||q)|||r/\(q|||r)|||p=(p|||q)|||r:=fun p q r=>by
        refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
         (apply ar;intro k;simp only [ap,aq];
          cases p.testBit k <;> cases q.testBit k <;> cases r.testBit k <;> rfl)
       rcases xc with ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ <;>
        rcases za.1 with rfl | rfl <;> rcases zg with h | h
       all_goals
        try (rw [Nat.and_comm y.tt x.tt] at h)
        try (rw [Nat.or_comm y.tt x.tt] at h)
        try (rw [Nat.and_comm w.tt x.tt] at h)
        try (rw [Nat.or_comm w.tt x.tt] at h)
        try (rw [Nat.and_comm w.tt y.tt] at h)
        try (rw [Nat.or_comm w.tt y.tt] at h)
        try (rw [(xe x.tt y.tt w.tt).2.2.1] at h)
        try (rw [(xe x.tt y.tt w.tt).2.2.2.1] at h)
        try (rw [(xe x.tt y.tt w.tt).2.2.2.2.1] at h)
        try (rw [(xe x.tt y.tt w.tt).2.2.2.2.2] at h)
        simp [<- h]
    | _::_::_::_::_,hc,_=>simp only [List.length_cons] at hc;omega
def g2 (ws:List J) (l:ℕ):ℕ:=(ws.map fun w=>b6 w.c l).sum
lemma Rh {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List J} (k:(ws.map J.tt).Nodup) (i:∀ w ∈ ws,d0 M pairs lanes w)
  {l:ℕ} (hl:l < lanes.length) :
  g2 ws l <= ((ws.map J.tt).toFinset.filter (fun t=>e8 (lanes.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp [g2]
 | cons w e ih =>
  have hnd':=List.nodup_cons.mp k;have f:=i w (by simp);have h:∀ x ∈ e,d0 M pairs lanes x:=fun x hx=>i x (List.mem_cons_of_mem _ hx);have iht:=ih hnd'.2 h;have ⟨hc1,m⟩:=(p5 f).2 l hl;simp only [g2,List.map_cons,List.sum_cons,List.toFinset_cons,Finset.filter_insert]
  have j:w.tt ∉ (e.map J.tt).toFinset.filter (fun t=>e8 (lanes.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
  by_cases hf:e8 (lanes.getD l (0,0)).1 w.tt=true
  . simp only [hf,↓reduceIte,Finset.card_insert_of_notMem j];unfold g2 at iht;omega
  . have n:b6 w.c l=0:=by
     by_contra hne;exact hf (m (by omega))
    simp only [hf,n,Nat.zero_add];exact iht
def q0 (avM_fn:ℕ->Finset ℕ) (lanes:List (ℕ×ℕ)) (k nu pz:ℕ) (ws:List J):Prop :=
 pz < 64^lanes.length /\
 ∀ l < lanes.length,
  let M_l:=(lanes.getD l (0,0)).1
  let lb_l:=(lanes.getD l (0,0)).2
  b6 pz l <= 62 /\
  ∃ u un:ℕ,∃ av:Finset ℕ,
   un+nu <= 1 /\
   k8 (e3 M_l) (e9 M_l) u un (avM_fn M_l) av /\
   (∀ w ∈ ws,j0 M_l av (w.tt&&&M_l)) /\
   b6 pz l+lb_l+g2 ws l=32+u+k
lemma Rq {avM_fn:ℕ->Finset ℕ} {lanes:List (ℕ×ℕ)} {k nu1 nu2 pz:ℕ} {ws:List J}
  (h:q0 avM_fn lanes k nu2 pz ws) (hle:nu1 <= nu2) :
  q0 avM_fn lanes k nu1 pz ws:=by
 refine ⟨h.1,fun l hl=>?_⟩;obtain ⟨i,u,un,av,hun,hr,f,e⟩:=h.2 l hl;exact ⟨i,u,un,av,by omega,hr,f,e⟩
lemma E6 {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (r:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ j3 (e3 p.1) (e9 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k nu pz:ℕ} {zs:List ℕ} {ws:List J}
  (z1:(ws.map J.tt).Nodup) (x:∀ w ∈ ws,d0 M pairs lanes w)
  (j:q0 avM_fn lanes k nu pz ws)
  (z:i1 (e3 M) (e9 M) target nu zs (ws.map J.tt).toFinset) (hle:zs.length <= k) :
  pz&&&g1 lanes.length=g1 lanes.length:=by
 rw [x6 lanes.length pz j.1];intro l hl
 have s:lanes.getD l (0,0) ∈ lanes:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
 obtain ⟨e,o,n,hlb1,z0⟩:=r _ s;obtain ⟨_,u,un,av,y,q,h,heq⟩:=j.2 l hl
 have i:∀ t ∈ (ws.map J.tt).toFinset,j0 (lanes.getD l (0,0)).1 av (t&&&(lanes.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);exact h w hw
 obtain ⟨m,hm_le,v⟩:=Ak e o n zs nu (ws.map J.tt).toFinset av z i;have f:=Bh q v
 have hge_lb:(lanes.getD l (0,0)).2 <= u+m:=by
  by_contra hlt
  exact z0 (J3 f (by omega) y)
 have hfc:=Rh z1 x hl;omega
lemma Rd {j m60 i:ℕ} {d:Bool} {f sz ls pz:ℕ} {ws k:List J} {a b:J} :
  ∀ (l1 acc:List J) (accCut:ℕ) (e:List J) (c:g6),
   (c ∈ j1 j m60 i d f sz ls pz ws a b (e1 d a) (e1 d b)
      (lor accCut (b8 d l1)) (g3 k (l1.reverse++acc) e) e false \/
    c ∈ j1 j m60 i d f sz ls pz ws a b (e1 d a) (e1 d b)
      (lor accCut (b8 d l1)) (g3 k (l1.reverse++acc) e) e true) ->
   c ∈ j2 j m60 i d f sz ls pz ws a (e1 d a) k (l1++(b::e)) acc accCut:=by
 intro l1;induction l1 with
 | nil =>
  intro acc accCut e c hc;simp only [List.nil_append,j2,List.mem_append,List.reverse_nil,y6,g9,Nat.or_zero] at hc ⊢;rcases hc with h | h
  . exact Or.inl (Or.inl h)
  . exact Or.inl (Or.inr h)
 | cons y ys ih =>
  intro acc accCut e c hc;simp only [List.cons_append,j2,List.mem_append];right;apply ih (y::acc) (lor accCut (e1 d y)) e c;simpa [List.reverse_cons,List.append_assoc,m3,g9,Nat.or_assoc] using hc
lemma Re {i m60 h:ℕ} {d:Bool} {f sz ls pz:ℕ} {ws:List J} {a b:J} :
  ∀ (l0 acc:List J) (accCut:ℕ) (l1 e:List J) (c:g6),
   (c ∈ j1 i m60 h d f sz ls pz ws a b (e1 d a) (e1 d b)
      (lor (lor accCut (b8 d l0)) (b8 d l1)) (g3 (l0.reverse++acc) l1.reverse e) e false \/
    c ∈ j1 i m60 h d f sz ls pz ws a b (e1 d a) (e1 d b)
      (lor (lor accCut (b8 d l0)) (b8 d l1)) (g3 (l0.reverse++acc) l1.reverse e) e true) ->
   c ∈ i0 i m60 h d f sz ls pz ws (l0++(a::(l1++(b::e)))) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut l1 e c hc;simp only [List.nil_append,i0,List.mem_append,List.reverse_nil,y6,g9,Nat.or_zero] at hc ⊢;left;exact Rd l1 [] accCut e c (by simpa using hc)
 | cons y ys ih =>
  intro acc accCut l1 e c hc;simp only [List.cons_append,i0,List.mem_append];right;apply ih (y::acc) (lor accCut (e1 d y)) l1 e c;simpa [List.reverse_cons,List.append_assoc,m3,g9,Nat.or_assoc] using hc
lemma Sj {i m60 h:ℕ} {f sz ls pz:ℕ} {ws:List J} {a:J} :
  ∀ (l0 acc:List J) (accCut:ℕ) (e:List J) (c:g6),
   c ∈ B8 i m60 h f sz ls pz ws a (lor accCut (b8 false l0)) ((l0.reverse++acc).reverse++e) e ->
   c ∈ t4 i m60 h f sz ls pz ws (l0++(a::e)) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut e c hc;simp only [List.nil_append,t4,List.mem_append,List.reverse_nil,y6,g9,Nat.or_zero] at hc ⊢;left;exact hc
 | cons y ys ih =>
  intro acc accCut e c hc;simp only [List.cons_append,t4,List.mem_append];right;apply ih (y::acc) (lor accCut y.s0) e c;simpa [List.reverse_cons,List.append_assoc,m3,e1,g9,Nat.or_assoc] using hc
lemma Bq {l1 l2:List J} (hp:l1.Perm l2) (l:ℕ):g2 l1 l=g2 l2 l :=
 (hp.map _).sum_eq
lemma Qr {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {k nu pz:ℕ} {ws r:List J} {a b nw:J} (n:Bool)
  (m:d0 M pairs lanes a) (o:d0 M pairs lanes b)
  (t:nw.tt=if n then a.tt|||b.tt else a.tt&&&b.tt)
  (za:nw.c=(if n then a.a&&&b.a else a.a|||b.a)|||(if n then a.b|||b.b else a.b&&&b.b))
  (zl:nw.tt ∈ e3 M a.tt b.tt)
  (y:ws.Perm (a::b::r))
  (zb:q0 avM_fn lanes (k+1) nu pz ws)
  (zh:∀ l < lanes.length,32 <= b6 pz l)
  (keepA keepB:Bool) :
  let pz0:=(pz+(a.c&&&b.c)) - nw.c
  let pz':=match keepA,keepB with
   | false,false=>pz0
   | true,false=>pz0 - a.c
   | false,true=>pz0 - b.c
   | true,true=>(pz0 - a.c) - b.c
  let cws:=match keepA,keepB with
   | false,false=>nw::r
   | true,false=>nw::a::r
   | false,true=>nw::b::r
   | true,true=>nw::a::b::r
  q0 avM_fn lanes k nu pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,b6 pz0 l <= 62 /\
   b6 pz0 l+b6 nw.c l=b6 pz l+b6 (a.c&&&b.c) l):=by
 have h:=p5 m;have i:=p5 o;have zj:a.c&&&b.c < 64^lanes.length:=r7 h.1
 have zk:nw.c < 64^lanes.length:=by
  rw [za];cases n <;> simp only [↓reduceIte,ac]
  . exact r3 (r3 m.ha.1 o.ha.1) (r7 m.hb.1)
  . exact r3 (r7 m.ha.1) (r3 m.hb.1 o.hb.1)
 have z:∀ l < lanes.length,b6 nw.c l <= 1:=by
  intro l hl;rw [za];have h1:=(m.ha.2 l hl).1;have h2:=(m.hb.2 l hl).1;have h3:=(o.ha.2 l hl).1;have h4:=(o.hb.2 l hl).1
  cases n <;> simp only [↓reduceIte,ac,u0,p8]
  . exact So h1 h2 h3 h4
  . exact Su h1 h2 h3 h4
 have zd:∀ l < lanes.length,b6 (a.c&&&b.c) l <= 1:=by
  intro l hl;rw [u0];have h1:=(h.2 l hl).1;have h2:=(i.2 l hl).1;exact (K0 h1 h2).1
 have zi:=P4 lanes.length pz (a.c&&&b.c) zb.1 zj (fun l hl=>by
  have:=(zb.2 l hl).1;have:=zd l hl;omega)
 have p:=k6 lanes.length (pz+(a.c&&&b.c)) nw.c zi.1 zk (fun l hl=>by
  rw [zi.2 l hl];have:=zh l hl;have:=z l hl;omega)
 have zx:=Ra m o n
 have e:∀ l < lanes.length,b6 ((pz+(a.c&&&b.c)) - nw.c) l <= 62 /\
   31 <= b6 ((pz+(a.c&&&b.c)) - nw.c) l /\
   b6 ((pz+(a.c&&&b.c)) - nw.c) l+b6 nw.c l=b6 pz l+b6 (a.c&&&b.c) l:=by
  intro l hl;rw [p.2 l hl,zi.2 l hl];have zr:=(zb.2 l hl).1;have h32:=zh l hl;have hcz:=z l hl;have hle_cz:b6 (a.c&&&b.c) l <= b6 nw.c l:=by rw [za];exact zx l hl
  omega
 have j:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1;let lb_l:=(lanes.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+nu <= 1 /\
    k8 (e3 M_l) (e9 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::b::r),j0 M_l av' (w.tt&&&M_l)) /\
    b6 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+g2 (nw::r) l=32+u'+k:=by
  intro l hl;obtain ⟨_,u,un,av,zo,z2,f,heq⟩:=zb.2 l hl;have s:a ∈ ws:=y.mem_iff.mpr (by simp);have q:b ∈ ws:=y.mem_iff.mpr (by simp);have z1:∀ x ∈ r,x ∈ ws:=fun x hx=>y.mem_iff.mpr (by simp [hx])
  have hsum_ws:g2 ws l=b6 a.c l+b6 b.c l+g2 r l:=by
   rw [Bq y l];simp only [g2,List.map_cons,List.sum_cons];omega
  have hsum_nwr:g2 (nw::r) l=b6 nw.c l+g2 r l:=by
   simp only [g2,List.map_cons,List.sum_cons]
  have ⟨_,_,zg⟩:=e l hl;have zu:=(h.2 l hl).1;have zt:=(i.2 l hl).1
  by_cases v:b6 a.c l=0/\b6 b.c l=0
  . rcases Ax av (f a s) (f b q) zl with z0 | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,un,av,zo,At z2,?_,?_⟩
      . intro w hw;simp only [List.mem_cons] at hw;rcases hw with rfl | hwa | hwb | zf
        . exact z0
        . rw [hwa];exact f a s
        . rw [hwb];exact f b q
        . exact f w (z1 w zf)
      . have zv:b6 (a.c&&&b.c) l=0:=by rw [u0,v.1,v.2];rfl
        omega
    . refine ⟨u+1,un,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,zo,Av z2 ha' hb' hab' hz',?_,?_⟩
      . intro w hw;simp only [List.mem_cons] at hw;rcases hw with rfl | hwa | hwb | zf
        . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        . rw [hwa];rcases f a s with h0 | h1 | hm
          . exact Or.inl h0
          . exact Or.inr (Or.inl h1)
          . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        . rw [hwb];rcases f b q with h0 | h1 | hm
          . exact Or.inl h0
          . exact Or.inr (Or.inl h1)
          . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        . rcases f w (z1 w zf) with h0 | h1 | hm
          . exact Or.inl h0
          . exact Or.inr (Or.inl h1)
          . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      . have zv:b6 (a.c&&&b.c) l=0:=by rw [u0,v.1,v.2];rfl
        omega
  . have zn:b6 a.c l=1\/b6 b.c l=1:=by omega
    have z0:j0 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rcases zn with zq | zp
     . rcases (r8 _ _).mp ((h.2 l hl).2 zq) with h0 | h1
       . rw [t];cases n <;> simp only [↓reduceIte,ac]
         . rw [q6,h0];left;simp
         . rw [r4,h0,Nat.zero_or];exact f b q
       . rw [t];cases n <;> simp only [↓reduceIte,ac]
         . rw [q6,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact f b q
         . rw [r4,h1,Nat.or_comm,x9 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
     . rcases (r8 _ _).mp ((i.2 l hl).2 zp) with h0 | h1
       . rw [t];cases n <;> simp only [↓reduceIte,ac]
         . rw [q6,h0];left;simp
         . rw [r4,h0,Nat.or_zero];exact f a s
       . rw [t];cases n <;> simp only [↓reduceIte,ac]
         . rw [q6,h1,Nat.and_assoc,Nat.and_self];exact f a s
         . rw [r4,h1,x9 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
    refine ⟨u,un,av,zo,z2,?_,?_⟩
    . intro w hw;simp only [List.mem_cons] at hw;rcases hw with rfl | hwa | hwb | zf
      . exact z0
      . rw [hwa];exact f a s
      . rw [hwb];exact f b q
      . exact f w (z1 w zf)
    . have hrel:=(Sn zu zt).2 zn;rw [u0] at zg;omega
 refine ⟨?_,p.1,fun l hl=>⟨(e l hl).1,(e l hl).2.2⟩⟩
 cases keepA <;> cases keepB
 . refine ⟨p.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=j l hl;exact ⟨(e l hl).1,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),heq'⟩
 . have zs:=k6 lanes.length ((pz+(a.c&&&b.c)) - nw.c) b.c p.1 i.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(i.2 l hl).1;omega)
   refine ⟨zs.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=j l hl;have zr:=(e l hl).1;have zw:=(e l hl).2.1;have zp:=(i.2 l hl).1;rw [zs.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have ze:g2 (nw::b::r) l=b6 b.c l+g2 (nw::r) l:=by
    simp only [g2,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [ze];omega
 . have zc:=k6 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c p.1 h.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(h.2 l hl).1;omega)
   refine ⟨zc.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=j l hl;have zr:=(e l hl).1;have zw:=(e l hl).2.1;have zq:=(h.2 l hl).1;rw [zc.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have ze:g2 (nw::a::r) l=b6 a.c l+g2 (nw::r) l:=by
    simp only [g2,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [ze];omega
 . have zc:=k6 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c p.1 h.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(h.2 l hl).1;omega)
   have zm:=k6 lanes.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c zc.1 i.1
    (fun l hl=>by rw [zc.2 l hl];have:=(e l hl).2.1;have:=(h.2 l hl).1;have:=(i.2 l hl).1;omega)
   refine ⟨zm.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=j l hl;have zr:=(e l hl).1;have zw:=(e l hl).2.1;have zq:=(h.2 l hl).1;have zp:=(i.2 l hl).1;rw [zm.2 l hl,zc.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have ze:g2 (nw::a::b::r) l=b6 a.c l+b6 b.c l+g2 (nw::r) l:=by
    simp only [g2,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [ze];omega
lemma Qw {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (v:∀ p ∈ lanes,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:List J} {a nw:J}
  (z2:d0 M pairs lanes a)
  (z0:nw.tt=M^^^a.tt) (za:nw.c=a.c)
  (z:nw.tt ∈ e9 M a.tt)
  (t:ws.Perm (a::r))
  (n:q0 avM_fn lanes (k+1) 1 pz ws)
  (j:∀ l < lanes.length,32 <= b6 pz l)
  (keepA:Bool) :
  let pz0:=pz - a.c
  let pz':=if keepA then pz0 - a.c else pz0
  let cws:=if keepA then nw::a::r else nw::r
  q0 avM_fn lanes k 0 pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,b6 pz0 l <= 62/\b6 pz0 l=b6 pz l - b6 a.c l):=by
 have h:=p5 z2
 have e:=k6 lanes.length pz a.c n.1 h.1 (fun l hl=>by
  have:=j l hl;have:=(h.2 l hl).1;omega)
 have i:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1;let lb_l:=(lanes.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+0 <= 1 /\
    k8 (e3 M_l) (e9 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::r),j0 M_l av' (w.tt&&&M_l)) /\
    b6 (pz - a.c) l+lb_l+g2 (nw::r) l=32+u'+k:=by
  intro l hl
  have z1:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  obtain ⟨_,u,un,av,hun,s,f,heq⟩:=n.2 l hl;have m:a ∈ ws:=t.mem_iff.mpr (by simp);have q:∀ x ∈ r,x ∈ ws:=fun x hx=>t.mem_iff.mpr (by simp [hx])
  have hsum_ws:g2 ws l=b6 a.c l+g2 r l:=by
   rw [Bq t l];simp only [g2,List.map_cons,List.sum_cons]
  have hsum_nwr:g2 (nw::r) l=b6 a.c l+g2 r l:=by
   simp only [g2,List.map_cons,List.sum_cons,za]
  have hca1:=(h.2 l hl).1;have zc:=j l hl;rw [e.2 l hl]
  by_cases hca0:b6 a.c l=0
  . rcases Ay (v _ z1) av (f a m) z with o | ⟨a',ha',hz'⟩
    . refine ⟨u+1,un,av,by omega,At s,?_,by omega⟩;intro w hw;simp only [List.mem_cons] at hw;rcases hw with rfl | hwa | y
      . exact o
      . rw [hwa];exact f a m
      . exact f w (q w y)
    . refine ⟨u+1,un+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,by omega,Aw s ha' hz',?_,by omega⟩;intro w hw;simp only [List.mem_cons] at hw;rcases hw with rfl | hwa | y
      . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
      . rw [hwa];rcases f a m with h0 | h1 | hm
        . exact Or.inl h0
        . exact Or.inr (Or.inl h1)
        . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      . rcases f w (q w y) with h0 | h1 | hm
        . exact Or.inl h0
        . exact Or.inr (Or.inl h1)
        . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
  . have hca1':b6 a.c l=1:=by omega
    have o:j0 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rw [z0,E9 (v _ z1)];rcases (r8 _ _).mp ((h.2 l hl).2 hca1') with h0 | h1
     . right;left;rw [h0,Nat.xor_zero]
     . left;rw [h1,Nat.xor_self]
    refine ⟨u,un,av,by omega,s,?_,by omega⟩;intro w hw;simp only [List.mem_cons] at hw;rcases hw with rfl | hwa | y
    . exact o
    . rw [hwa];exact f a m
    . exact f w (q w y)
 refine ⟨?_,e.1,fun l hl=>⟨by rw [e.2 l hl];have:=(n.2 l hl).1;omega,e.2 l hl⟩⟩
 cases keepA <;> simp only [↓reduceIte,ac]
 . refine ⟨e.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl
   exact ⟨by rw [e.2 l hl];have:=(n.2 l hl).1;omega,u',un',av',hun',hr',
    fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),heq'⟩
 . have zb:=k6 lanes.length (pz - a.c) a.c e.1 h.1
    (fun l hl=>by rw [e.2 l hl];have:=j l hl;have:=(h.2 l hl).1;omega)
   refine ⟨zb.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have h62:=(n.2 l hl).1;have zc:=j l hl;have hca:=(h.2 l hl).1;rw [zb.2 l hl,e.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have hsc:g2 (nw::a::r) l=b6 a.c l+g2 (nw::r) l:=by
    simp only [g2,List.map_cons,List.sum_cons];omega
   rw [e.2 l hl] at heq';omega
lemma Bj {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {ws:List J} {zlo zhi:ℕ}
  (e:∀ w ∈ ws,d0 M pairs lanes w)
  (hlo:∀ r,pairs.length <= r->zlo.testBit r=false)
  (hhi:∀ r,pairs.length <= r->zhi.testBit r=false)
  (h:lor (b5 ws) (land zlo (xor zlo zhi))=2^pairs.length - 1) :
  lor (b5 ws) (xor zlo zhi)=2^pairs.length - 1:=by
 apply ar;intro r;rw [g9,aq,au]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,ad];have hb:=congrArg (fun x=>x.testBit r) h;rw [g9,i2,aq,ap,au] at hb;simp only [hr,decide_true,ad,af] at hb;rcases hb with h1 | ⟨_,h2⟩
   . exact Or.inl h1
   . exact Or.inr h2
 . simp only [hr,decide_false]
   have h1:(b5 ws).testBit r=false:=by
    rw [l7,k7];simp only [List.any_eq_false];intro w hw;change ¬ w.s0.testBit r=true;rw [l5 (e w hw)];simp [hr]
   have h2:(xor zlo zhi).testBit r=false:=by
    rw [q8,Nat.testBit_xor,hlo r (Nat.le_of_not_lt hr),hhi r (Nat.le_of_not_lt hr)];rfl
   rw [h1,h2];rfl
theorem P7 {M:ℕ} {pairs lanes:List (ℕ×ℕ)}
  (i f sz ls pz:ℕ) (allowKeep:Bool) (l:ℕ->ℕ->List J->Bool) (ws:List J)
  (z:∀ w ∈ ws,d0 M pairs lanes w)
  (z2:sz <= f) (zc:allowKeep=ble (Nat.succ sz) f) :
  ∀ rem e,
   ws=e.reverse++rem ->
   (t4 M (2^pairs.length - 1) i f sz ls pz ws rem e (b5 e)).any (fun s=>l s.ls s.pz s.ws)=true ->
    A5 M (2^pairs.length - 1) i (b5 ws) ls pz allowKeep l ws rem e=true:=by
 have v:ble sz f=true:=Nat.ble_eq.mpr z2;intro rem;induction rem with
 | nil=>intro _ _ h;cases h
 | cons a m ih =>
  intro e u h;simp only [t4,ao,ad] at h;change c0 _ (A5 M (2^pairs.length - 1) i (b5 ws) ls pz allowKeep l ws m (a::e))=true;rw [d4,ad];rcases h with h1 | h2
  . left;unfold B8 at h1
    cases hp':y9 ls a.tt (xor M a.tt)
    . simp only [hp',ah,↓reduceIte,List.any_nil,ac] at h1
    cases hg':beq (land (Nat.sub pz a.c) i) i
    . simp only [hp',hg',ag,ah,ac,↓reduceIte,List.any_nil] at h1
    cases hf':r5 M (xor M a.tt) ws
    . simp only [hp',hg',hf',ag,ah,ac,↓reduceIte,List.any_nil] at h1
    simp only [hp',hg',hf',ag,ac,↓reduceIte,ao,j9,List.any_cons,List.any_nil,Bool.or_false,v,ai,<- zc,l7,ad] at h1;simp only [a6,d6,j5,d4,l7]
    have o:beq (lor (b8 false ws) a.s1) (2^pairs.length - 1)=true:=by
     have y:a ∈ ws:=u ▸ by simp
     have n:=z a y
     have za:∀ r,pairs.length <= r->(b8 false ws|||a.s1).testBit r=false:=fun r hr=>by
      rw [aq,k7,l6 n]
      have h1:ws.any (fun w=>(e1 false w).testBit r)=false:=by
       simp only [List.any_eq_false];intro w hw;change ¬ w.s0.testBit r=true;rw [l5 (z w hw)];simp [show ¬ r < pairs.length by omega]
      simp [h1,show ¬ r < pairs.length by omega]
     have k:∀ (x:ℕ),lor (lor (b8 false e) (b8 false m)) a.a0=x ->
       (x=2^pairs.length - 1\/lor x a.s0=2^pairs.length - 1) ->
       lor (b8 false ws) a.s1=2^pairs.length - 1:=by
      intro x hx t;apply ar;intro r;rw [g9,au]
      by_cases hr:r < pairs.length
      . simp only [hr,decide_true]
        have q:(x|||a.s0).testBit r=true:=by
         rcases t with rfl | t
         . rw [aq,au];simp [hr]
         . rw [<- g9,t,au];simp [hr]
        rw [<- hx] at q
        have p:b8 false ws|||a.s1=((b8 false e|||b8 false m)|||a.a0)|||a.s0:=by
         rw [u,y0,Q8,m3,<- Ss n];apply ar;intro j;simp only [aq,e1,d6]
         cases (b8 false e).testBit j <;> cases (b8 false m).testBit j <;> cases a.s0.testBit j <;> cases a.a0.testBit j <;> rfl
        rw [p];exact q
      . simp only [hr,decide_false];exact za r (Nat.le_of_not_lt hr)
     apply Nat.beq_eq.mpr;rcases h1 with hd | hk
     . have hb:=(ae.mp hd).1;exact k _ rfl (Or.inl (Nat.beq_eq.mp hb))
     . have hb:=(ae.mp (ae.mp hk).1).2;exact k _ rfl (Or.inr (Nat.beq_eq.mp hb))
    simp only [o,hp',hg',hf',↓reduceIte];rw [ad];rcases h1 with hd | hk
    . left;obtain ⟨hb,hn⟩:=ae.mp hd;simp only [hb,hn,↓reduceIte]
    . right;obtain ⟨h1',hn⟩:=ae.mp hk;obtain ⟨h2',zb⟩:=ae.mp h1';obtain ⟨ha,z0⟩:=ae.mp h2';simp only [ha,z0,zb,hn,↓reduceIte]
  . right
    have z1:b5 (a::e)=lor (b5 e) a.s0:=by
     change a.s0|||b5 e=b5 e|||a.s0;exact Nat.or_comm _ _
    rw [<- z1] at h2;exact ih (a::e) (by simpa [List.reverse_cons,List.append_assoc] using u) h2
theorem Sq {M:ℕ} {pairs lanes:List (ℕ×ℕ)} (f e sz ls pz:ℕ)
  (o:ℕ->ℕ->List J->Bool) (ws:List J)
  (zi:(ws.map J.tt).Nodup) (z:∀ w ∈ ws,d0 M pairs lanes w) (zh:Nat.succ sz=e) :
  (i0 M (2^pairs.length - 1) f true e sz ls pz ws ws [] 0).any (fun s=>o s.ls s.pz s.ws)=true ->
   F9 M (2^pairs.length - 1) f (shiftRight f 5) (b5 ws) ls pz o ws (e2 ws)=true:=by
 have za:ble (Nat.sub sz 1) e=true:=Nat.ble_eq.mpr (by change sz - 1 <= e;omega);have z2:ble sz e=true:=Nat.ble_eq.mpr (by omega);have z1:ble (Nat.succ sz) e=true:=Nat.ble_eq.mpr (by omega);have zd:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have zc:beq (Nat.succ sz) e=true:=Nat.beq_eq.mpr zh;have zb:beq (Nat.succ (Nat.succ sz)) e=false:=by cases h:beq (Nat.succ (Nat.succ sz)) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have x:∀ (p:Bool) a b k l i,
   ws=k.reverse++a::(l.reverse++b::i) ->
   (j1 M (2^pairs.length - 1) f true e sz ls pz ws a b a.s1 b.s1 (lor (a7 k) (a7 l)) (g3 k l i) i p).any (fun s=>o s.ls s.pz s.ws)=true ->
   h7 ls a.tt b.tt (if p then lor a.tt b.tt else land a.tt b.tt)=true /\
   y3 M (2^pairs.length - 1) f pz o ws p a b k l i=true:=by
  intro p a b k l i q h;have n:d0 M pairs lanes a:=z a (q ▸ by simp)
  have m:d0 M pairs lanes b:=z b (q ▸ by simp)
  cases p <;> (
   unfold j1 at h
   simp only [ac,↓reduceIte,za,z2,z1,zd,zc,zb,
    ah,ai,aj,ak,al,an,k4] at h
   first
   | (
    cases j:h7 ls a.tt b.tt (land a.tt b.tt)
    . simp only [j,ah,↓reduceIte,List.any_nil,ac] at h
    cases t:beq (land (Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc))) f) f
    . simp only [j,t,ag,ah,ac,↓reduceIte,List.any_nil] at h
    cases hf:j6 (land a.tt b.tt) ws
    . simp only [j,t,hf,ag,ah,ac,↓reduceIte,List.any_nil] at h
    simp only [j,t,hf,ag,ac,↓reduceIte,ao,j9,k0,ad] at h)
   | (
    cases j:h7 ls a.tt b.tt (lor a.tt b.tt)
    . simp only [j,ah,↓reduceIte,List.any_nil,ac] at h
    cases t:beq (land (Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))) f) f
    . simp only [j,t,ag,ah,ac,↓reduceIte,List.any_nil] at h
    cases hf:j7 M (lor a.tt b.tt) ws
    . simp only [j,t,hf,ag,ah,ac,↓reduceIte,List.any_nil] at h
    simp only [j,t,hf,ag,ac,↓reduceIte,ao,j9,k0,ad] at h)
   refine ⟨j,?_⟩;simp only [y3,ac,↓reduceIte];rw [a6];apply g7 t;rw [a6,a6,a6,a6,a6,d4,d4,d4,ad,ad,ad];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ae.mp h1;simp only [<- k4] at hb;apply g7 hb;apply g7 hf;rw [a6,a6]
     (first | unfold g4 | unfold g5);simp only [a6,j5,i6];exact hn
   . right;left;obtain ⟨h1',h2'⟩:=ae.mp h2;obtain ⟨h1'',v⟩:=ae.mp h1';obtain ⟨zg,hb⟩:=ae.mp h1'';obtain ⟨u,hn⟩:=ae.mp h2';simp only [<- k4] at hb;apply g7 hb;rw [a6];apply g7 zg;rw [a6,a6];simp only [<- k4] at v;apply g7 v
     first
     | (have hd:=x5 (2^pairs.length - 1) (f0 f false a b) a k l (e2 i);simp only [f0,ac,↓reduceIte,i6] at hd;rw [<- hd] at u)
     | (have hd:=x5 (2^pairs.length - 1) (f0 f true a b) a k l (e2 i);simp only [f0,ac,↓reduceIte,i6] at hd;rw [<- hd] at u)
     apply g7 u;apply g7 hf;(first | unfold g4 | unfold g5);simp only [a6,j5,i6];exact hn
   . right;right;left;obtain ⟨h1',h2'⟩:=ae.mp h3;obtain ⟨h1'',v⟩:=ae.mp h1';obtain ⟨zf,hb⟩:=ae.mp h1'';obtain ⟨u,hn⟩:=ae.mp h2';simp only [<- k4] at hb;apply g7 hb;rw [a6];apply g7 zf;rw [a6,a6];simp only [<- k4] at v;apply g7 v
     first
     | (have hd:=x5 (2^pairs.length - 1) (f0 f false a b) b k l (e2 i);simp only [f0,ac,↓reduceIte,i6] at hd;rw [<- hd] at u)
     | (have hd:=x5 (2^pairs.length - 1) (f0 f true a b) b k l (e2 i);simp only [f0,ac,↓reduceIte,i6] at hd;rw [<- hd] at u)
     apply g7 u;apply g7 hf;(first | unfold g4 | unfold g5);simp only [a6,j5,i6];exact hn
   . right;right;right;obtain ⟨z0,h2'⟩:=ae.mp h4;obtain ⟨y,hn⟩:=ae.mp h2'
     first
     | (
      have hc:=(I3 (f0 f false a b) a b k l i).symm;simp only [f0,ac,↓reduceIte] at hc;rw [<- q] at hc;rw [<- hc] at y
      have ze:beq (lor (b5 ws) (xor (land a.lo b.lo) (land a.hi b.hi))) (2^pairs.length - 1)=true :=
       Nat.beq_eq.mpr (Bj z
        (fun r hr=>by have hn':¬ r < pairs.length:=(by omega);simp only [i2,ap,n.hlo,m.hlo,p7,hn',↓reduceDIte];rfl)
        (fun r hr=>by have hn':¬ r < pairs.length:=(by omega);simp only [i2,ap,n.hhi,m.hhi,p6,hn',↓reduceDIte];rfl)
        (Nat.beq_eq.mp y))
      apply g7 ze)
     | (
      have hc:=(I3 (f0 f true a b) a b k l i).symm;simp only [f0,ac,↓reduceIte] at hc;rw [<- q] at hc;rw [<- hc] at y
      have ze:beq (lor (b5 ws) (xor (lor a.lo b.lo) (lor a.hi b.hi))) (2^pairs.length - 1)=true :=
       Nat.beq_eq.mpr (Bj z
        (fun r hr=>by have hn':¬ r < pairs.length:=(by omega);simp only [g9,aq,n.hlo,m.hlo,p7,hn',↓reduceDIte];rfl)
        (fun r hr=>by have hn':¬ r < pairs.length:=(by omega);simp only [g9,aq,n.hhi,m.hhi,p6,hn',↓reduceDIte];rfl)
        (Nat.beq_eq.mp y))
      apply g7 ze)
     rw [a6];apply g7 y;rw [a6];apply g7 z0;apply g7 hf;rw [a6];(first | unfold g4 | unfold g5);simp only [a6,j5,i6];exact hn)
 unfold F9
 exact P6 M (2^pairs.length - 1) f e sz ls pz o ws zi _ _
  (fun a b k l i q h=>by
   have ⟨hp,hd⟩:=x false a b k l i q h;exact ⟨hp,by simpa only [y3,a6,ac,↓reduceIte] using hd⟩)
  (fun a b k l i q h=>by
   have ⟨hp,hd⟩:=x true a b k l i q h;exact ⟨hp,by simpa only [y3,a6,↓reduceIte] using hd⟩)
theorem Sp (m m60 f e ls pz:ℕ) (n:ℕ->ℕ->List J->Bool) (ws:List J)
  (zb:(ws.map J.tt).Nodup) :
  (i0 m m60 f true e e ls pz ws ws [] 0).any (fun s=>n s.ls s.pz s.ws)=true ->
   F8 m m60 f (shiftRight f 5) ls pz n ws (e2 ws)=true:=by
 have z:ble (Nat.sub e 1) e=true:=Nat.ble_eq.mpr (by change e - 1 <= e;omega);have y:ble e e=true:=Nat.ble_eq.mpr (le_refl _);have x:ble (Nat.succ e) e=false:=by cases h:ble (Nat.succ e) e with | false=>rfl | true=>have:=Nat.ble_eq.mp h;omega
 have z1:beq e e=true:=Nat.beq_eq.mpr rfl;have z0:beq (Nat.succ e) e=false:=by cases h:beq (Nat.succ e) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have r:∀ (o:Bool) a b k l i,
   ws=k.reverse++a::(l.reverse++b::i) ->
   (j1 m m60 f true e e ls pz ws a b a.s1 b.s1 (lor (a7 k) (a7 l)) (g3 k l i) i o).any (fun s=>n s.ls s.pz s.ws)=true ->
   h7 ls a.tt b.tt (if o then lor a.tt b.tt else land a.tt b.tt)=true /\
   y2 m m60 f pz n ws o a b k l i=true:=by
  intro o a b k l i _ h
  cases o <;> (
   unfold j1 at h
   simp only [ac,↓reduceIte,z,y,x,z1,z0,
    ah,ai,aj,ak,al,an,k4] at h
   first
   | (
    cases j:h7 ls a.tt b.tt (land a.tt b.tt)
    . simp only [j,ah,↓reduceIte,List.any_nil,ac] at h
    cases p:beq (land (Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc))) f) f
    . simp only [j,p,ag,ah,ac,↓reduceIte,List.any_nil] at h
    cases hf:j6 (land a.tt b.tt) ws
    . simp only [j,p,hf,ag,ah,ac,↓reduceIte,List.any_nil] at h
    simp only [j,p,hf,ag,ac,↓reduceIte,ao,List.any_nil,j9,k0,ad,Bool.or_false] at h)
   | (
    cases j:h7 ls a.tt b.tt (lor a.tt b.tt)
    . simp only [j,ah,↓reduceIte,List.any_nil,ac] at h
    cases p:beq (land (Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))) f) f
    . simp only [j,p,ag,ah,ac,↓reduceIte,List.any_nil] at h
    cases hf:j7 m (lor a.tt b.tt) ws
    . simp only [j,p,hf,ag,ah,ac,↓reduceIte,List.any_nil] at h
    simp only [j,p,hf,ag,ac,↓reduceIte,ao,List.any_nil,j9,k0,ad,Bool.or_false] at h)
   refine ⟨j,?_⟩;simp only [y2,ac,↓reduceIte];rw [a6];apply g7 p;rw [a6,a6,a6,a6,a6,d4,d4,ad,ad];rcases h with (h1 | h2) | h3
   . left;obtain ⟨h1',h2'⟩:=ae.mp h1;obtain ⟨hb,u⟩:=ae.mp h1';obtain ⟨v,hn⟩:=ae.mp h2';rw [a6];simp only [<- k4] at hb;apply g7 hb;rw [a6];simp only [<- k4] at u;rw [<- d4] at u;apply g7 u
     first
     | (have hd:=I6 m60 (f0 f false a b) k l (e2 i);simp only [f0,ac,↓reduceIte,i6] at hd;rw [<- hd] at v)
     | (have hd:=I6 m60 (f0 f true a b) k l (e2 i);simp only [f0,ac,↓reduceIte,i6] at hd;rw [<- hd] at v)
     apply g7 v;apply g7 hf;(first | unfold g4 | unfold g5);simp only [a6,j5,i6];exact hn
   . right;left;obtain ⟨za,h2'⟩:=ae.mp h2;obtain ⟨q,hn⟩:=ae.mp h2'
     first
     | (have hc:=(x7 (f0 f false a b) a k l i).symm;simp only [f0,ac,↓reduceIte] at hc;rw [<- hc] at q)
     | (have hc:=(x7 (f0 f true a b) a k l i).symm;simp only [f0,ac,↓reduceIte] at hc;rw [<- hc] at q)
     apply g7 q;rw [a6];apply g7 za;apply g7 hf;rw [a6]
     (first | unfold g4 | unfold g5);simp only [a6,j5,i6];exact hn
   . right;right;obtain ⟨z2,h2'⟩:=ae.mp h3;obtain ⟨q,hn⟩:=ae.mp h2'
     first
     | (have hc:=(x7 (f0 f false a b) b k l i).symm;simp only [f0,ac,↓reduceIte] at hc;rw [<- hc] at q)
     | (have hc:=(x7 (f0 f true a b) b k l i).symm;simp only [f0,ac,↓reduceIte] at hc;rw [<- hc] at q)
     apply g7 q;rw [a6];apply g7 z2;apply g7 hf;rw [a6]
     (first | unfold g4 | unfold g5);simp only [a6,j5,i6];exact hn)
 unfold F8
 exact P6 m m60 f e e ls pz n ws zb _ _
  (fun a b k l i t h=>by
   have ⟨hp,hd⟩:=r false a b k l i t h;exact ⟨hp,by simpa only [y2,a6,ac,↓reduceIte] using hd⟩)
  (fun a b k l i t h=>by
   have ⟨hp,hd⟩:=r true a b k l i t h;exact ⟨hp,by simpa only [y2,a6,↓reduceIte] using hd⟩)
theorem Sr (k m60 f e sz ls pz:ℕ) (n:ℕ->ℕ->List J->Bool) (ws:List J)
  (z2:(ws.map J.tt).Nodup) (hsz:Nat.succ sz < e) :
  (i0 k m60 f true e sz ls pz ws ws [] 0).any (fun s=>n s.ls s.pz s.ws)=true ->
   G0 k m60 f (shiftRight f 5) ls pz (beq (Nat.succ (Nat.succ sz)) e) n ws (e2 ws)=true:=by
 have x:ble (Nat.sub sz 1) e=true:=Nat.ble_eq.mpr (by change sz - 1 <= e;omega);have v:ble sz e=true:=Nat.ble_eq.mpr (by omega);have u:ble (Nat.succ sz) e=true:=Nat.ble_eq.mpr (by omega);have z:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have y:beq (Nat.succ sz) e=false:=by cases h:beq (Nat.succ sz) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have q:∀ (o:Bool) a b l m j,
   ws=l.reverse++a::(m.reverse++b::j) ->
   (j1 k m60 f true e sz ls pz ws a b a.s1 b.s1 (lor (a7 l) (a7 m)) (g3 l m j) j o).any (fun s=>n s.ls s.pz s.ws)=true ->
   h7 ls a.tt b.tt (if o then lor a.tt b.tt else land a.tt b.tt)=true /\
   y4 k m60 f e sz pz n ws o a b l m j=true:=by
  intro o a b l m j _ h
  cases o <;> (
   unfold j1 at h
   simp only [ac,↓reduceIte,x,v,u,z,y,
    ah,ai,aj,ak,al,an,k4] at h
   first
   | (
    cases i:h7 ls a.tt b.tt (land a.tt b.tt)
    . simp only [i,ah,↓reduceIte,List.any_nil,ac] at h
    cases p:beq (land (Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc))) f) f
    . simp only [i,p,ag,ah,ac,↓reduceIte,List.any_nil] at h
    cases hf:j6 (land a.tt b.tt) ws
    . simp only [i,p,hf,ag,ah,ac,↓reduceIte,List.any_nil] at h
    simp only [i,p,hf,ag,ac,↓reduceIte,ao,j9,k0,ad] at h)
   | (
    cases i:h7 ls a.tt b.tt (lor a.tt b.tt)
    . simp only [i,ah,↓reduceIte,List.any_nil,ac] at h
    cases p:beq (land (Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))) f) f
    . simp only [i,p,ag,ah,ac,↓reduceIte,List.any_nil] at h
    cases hf:j7 k (lor a.tt b.tt) ws
    . simp only [i,p,hf,ag,ah,ac,↓reduceIte,List.any_nil] at h
    simp only [i,p,hf,ag,ac,↓reduceIte,ao,j9,k0,ad] at h)
   refine ⟨i,?_⟩;simp only [y4,ac,↓reduceIte];rw [a6];apply g7 p;rw [a6,a6,a6,a6,d4,d4,d4,ad,ad,ad];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ae.mp h1;simp only [<- k4] at hb;apply g7 hb;apply g7 hf;rw [a6,a6]
     (first | unfold g4 | unfold g5);simp only [a6,j5,i6];exact hn
   . right;left;obtain ⟨h1',hn⟩:=ae.mp h2;obtain ⟨z1,hb⟩:=ae.mp h1';simp only [<- k4] at hb;apply g7 hb;rw [a6];apply g7 z1;apply g7 hf;rw [a6,a6]
     (first | unfold g4 | unfold g5);simp only [a6,j5,i6];exact hn
   . right;right;left;obtain ⟨h1',hn⟩:=ae.mp h3;obtain ⟨z0,hb⟩:=ae.mp h1';simp only [<- k4] at hb;apply g7 hb;rw [a6];apply g7 z0;apply g7 hf;rw [a6,a6]
     (first | unfold g4 | unfold g5);simp only [a6,j5,i6];exact hn
   . right;right;right;obtain ⟨t,h2'⟩:=ae.mp h4;rw [a6];apply g7 t;apply g7 hf;rw [a6,a6]
     (first | unfold g4 | unfold g5);simp only [a6,j5,i6]
     cases hc:beq (Nat.succ (Nat.succ sz)) e
     . simp only [hc,ac,↓reduceIte] at h2' ⊢;exact h2'
     . simp only [hc,↓reduceIte] at h2' ⊢;obtain ⟨za,hn⟩:=ae.mp h2';exact g7 za hn)
 unfold G0
 exact P6 k m60 f e sz ls pz n ws z2 _ _
  (fun a b l m j r h=>by
   have ⟨hp,hd⟩:=q false a b l m j r h;exact ⟨hp,by simpa only [y4,a6,ac,↓reduceIte] using hd⟩)
  (fun a b l m j r h=>by
   have ⟨hp,hd⟩:=q true a b l m j r h;exact ⟨hp,by simpa only [y4,a6,↓reduceIte] using hd⟩)
theorem Sm {M target:ℕ} {pairs lanes:List (ℕ×ℕ)} (m k:ℕ) (nb:Bool) (st0:g6)
  (p:(st0.ws.map J.tt).Nodup) (n:∀ w ∈ st0.ws,d0 M pairs lanes w)
  (s:st0.ws.length <= k+4) :
  (s5 target st0.ws||(m0 M (2^pairs.length - 1) (g1 lanes.length) (k+2) (nb,st0)).any
   (fun q=>i9 M target m (2^pairs.length - 1) (g1 lanes.length) (k+2) q.1 q.2.ls q.2.pz q.2.ws))=true ->
   i9 M target m (2^pairs.length - 1) (g1 lanes.length) (k+3) nb st0.ls st0.pz st0.ws=true:=by
 have o:ble (f8 st0.ws) (Nat.succ (Nat.succ (k+2)))=true:=by
  rw [u6];exact Nat.ble_eq.mpr s
 cases nb
 . unfold i9 m0;simp only [ac,↓reduceIte,ah,ak,I8];unfold J9;simp only [a6,d4,d6,K1,l7,o,↓reduceIte,ad];intro h;rcases h with hg | e
   . exact Or.inl hg
   . right
     cases hc:beq (b8 false st0.ws) (2^pairs.length - 1)
     . simp [hc] at e
     . simp only [hc,↓reduceIte,List.any_map,Function.comp_def,ac] at e ⊢
       cases l:beq (f8 st0.ws) (Nat.succ (Nat.succ (k+2)))
       . simp only [l,↓reduceIte,ac]
         have x:f8 st0.ws <= Nat.succ (k+2):=by
          rw [u6] at l ⊢;have hne:st0.ws.length≠k+4:=fun he=>by rw [Nat.beq_eq.mpr he] at l;cases l
          omega
         rw [Bm M (2^pairs.length - 1) (g1 lanes.length) (Nat.succ (k+2)) (f8 st0.ws) st0.ls st0.pz _ st0.ws x];exact e
       . simp only [l,↓reduceIte];rw [Nat.beq_eq.mp l] at e;rw [I9 M (2^pairs.length - 1) (g1 lanes.length) (Nat.succ (k+2)) st0.ls st0.pz _ st0.ws];exact e
 . unfold i9 m0;simp only [↓reduceIte,ag,al,I8];unfold K2;simp only [a6,d4,d6,K1,Cd,l7,o,↓reduceIte,ad];intro h;rcases h with hg | e
   . exact Or.inl hg
   . right
     cases f:beq (f8 st0.ws) (Nat.succ (Nat.succ (k+2)))
     . simp only [f,↓reduceIte,ac,ao,List.any_map,Function.comp_def,ad] at e ⊢;have r:f8 st0.ws≠k+4:=fun he=>by rw [Nat.beq_eq.mpr he] at f;cases f
       rw [u6] at r
       cases j:beq (f8 st0.ws) (Nat.succ (k+2))
       . simp only [j,↓reduceIte,ac];have hne0:st0.ws.length≠k+3:=fun he=>by rw [u6,Nat.beq_eq.mpr he] at j;cases j
         cases i:beq (Nat.succ (f8 st0.ws)) (Nat.succ (k+2))
         . simp only [i,↓reduceIte,ac,ad];have hne1:Nat.succ st0.ws.length≠k+3:=fun he=>by rw [u6,Nat.beq_eq.mpr he] at i;cases i
           have v:Nat.succ (f8 st0.ws) < Nat.succ (k+2):=by rw [u6];omega
           rcases e with hb | hu
           . left;exact Sr M (2^pairs.length - 1) (g1 lanes.length) (Nat.succ (k+2)) (f8 st0.ws) st0.ls st0.pz _ st0.ws p v hb
           . right;rw [<- l7];exact P7 (g1 lanes.length) (Nat.succ (k+2)) (f8 st0.ws) st0.ls st0.pz true _ st0.ws n (by rw [u6];omega) (Nat.ble_eq.mpr (by rw [u6];omega)).symm st0.ws [] rfl hu
         . simp only [i,↓reduceIte,ad];have t:Nat.succ (f8 st0.ws)=Nat.succ (k+2):=Nat.beq_eq.mp i;rcases e with hb | hu
           . left;rw [<- l7];exact Sq (g1 lanes.length) (Nat.succ (k+2)) (f8 st0.ws) st0.ls st0.pz _ st0.ws p n t hb
           . right;rw [<- l7];exact P7 (g1 lanes.length) (Nat.succ (k+2)) (f8 st0.ws) st0.ls st0.pz true _ st0.ws n (by rw [u6];omega) (Nat.ble_eq.mpr (by rw [u6];omega)).symm st0.ws [] rfl hu
       . simp only [j,↓reduceIte,ad];have u:f8 st0.ws=Nat.succ (k+2):=Nat.beq_eq.mp j;rcases e with hb | hu
         . left;rw [u] at hb;exact Sp M (2^pairs.length - 1) (g1 lanes.length) (Nat.succ (k+2)) st0.ls st0.pz _ st0.ws p hb
         . right
           have z:false=ble (Nat.succ (f8 st0.ws)) (Nat.succ (k+2)):=by
            cases y:ble (Nat.succ (f8 st0.ws)) (Nat.succ (k+2))
            . rfl
            . have:=Nat.ble_eq.mp y;omega
           rw [<- l7];exact P7 (g1 lanes.length) (Nat.succ (k+2)) (f8 st0.ws) st0.ls st0.pz false _ st0.ws n (by omega) z st0.ws [] rfl hu
     . simp only [f,↓reduceIte] at e ⊢
       cases hc:beq (b8 false st0.ws) (2^pairs.length - 1)
       . simp [hc] at e
       . simp only [hc,↓reduceIte,List.any_map,Function.comp_def,ac] at e ⊢;rw [Nat.beq_eq.mp f] at e;rw [I9 M (2^pairs.length - 1) (g1 lanes.length) (Nat.succ (k+2)) st0.ls st0.pz _ st0.ws];exact e
lemma Tj {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (xg:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ j3 (e3 p.1) (e9 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k ls pz:ℕ} {nb:Bool} {zs:List ℕ} {ws:List J}
  (xz:(ws.map J.tt).Nodup) (xw:∀ w ∈ ws,d0 M pairs lanes w)
  (xq:q0 avM_fn lanes (k+3) nb.toNat pz ws)
  (yy:l8 (e3 M) (e9 M) target nb.toNat ls zs (ws.map J.tt).toFinset)
  (uu:zs.length <= k+3) (vd:ws.map J.tt≠[target]) :
  ∃ (c:g6) (nb':Bool),
   (if !nb||beq ws.length (k+4) then
     b8 false ws=2^pairs.length - 1/\nb'=false /\
     c ∈ i0 M (2^pairs.length - 1) (g1 lanes.length) false (k+3) ws.length ls pz ws ws [] 0
    else
     (nb'=true/\c ∈ i0 M (2^pairs.length - 1) (g1 lanes.length) true (k+3) ws.length ls pz ws ws [] 0) \/
     (nb'=false/\c ∈ t4 M (2^pairs.length - 1) (g1 lanes.length) (k+3) ws.length ls pz ws ws [] 0)) /\
   ∃ zs',zs'.length <= k+2 /\
    (c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,d0 M pairs lanes w) /\
    q0 avM_fn lanes (k+2) nb'.toNat c.pz c.ws /\
    l8 (e3 M) (e9 M) target nb'.toNat c.ls zs' (c.ws.map J.tt).toFinset:=by
 have ur:=m7 yy
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=I4 xz yy;exact absurd (by simp [hx]) vd
 | cons z zs' =>
  let m60:=2^pairs.length - 1;let gd:=g1 lanes.length
  have xo:∀ l < lanes.length,32 <= b6 pz l :=
   (x6 lanes.length pz xq.1).mp (E6 xg xz xw xq ur uu)
  have hle':zs'.length <= k+2:=by simp only [List.length_cons] at uu;omega
  have zt:∀ (nu_c:ℕ) (f:Finset ℕ) (zo:i1 (e3 M) (e9 M) target nu_c zs' (insert z f))
    (chkT chkS:Bool) (cls cpz:ℕ) (cws:List J),
    (cws.map J.tt).Nodup->(∀ w ∈ cws,d0 M pairs lanes w) ->
    (cws.map J.tt).toFinset=insert z f ->
    (chkT=true->cws.length=k+3)->(chkS=true->cws.length=k+2) ->
    ⟨cls,cpz,cws⟩ ∈ y8 m60 chkT chkS cls cpz cws:=by
   intro nu_c f zo chkT chkS cls cpz cws hnc q z1 hT hS;unfold y8;cases chkT
   . simp only [ac,↓reduceIte]
     cases chkS
     . simp
     . have hd:=P5 hp hnc q (z1 ▸ zo) hle' (hS rfl);simp [hd,m60]
   . have h0:=z9 hp hnc q (z1 ▸ zo) hle' (hT rfl);simp [h0,m60]
  rcases yy with ⟨s',⟨⟨A,f,⟨a_tt,b_tt,ul,rfl,hz⟩,xt,xh,hs,rfl⟩,ze⟩ |
            ⟨va,⟨A,f,⟨a_tt,rfl,hz⟩,xt,xh,hs,rfl⟩,ze⟩⟩
  . have zo:=m7 ze;have xk:z ∉ f:=fun hm=>xh (hs ▸ Finset.mem_union_right _ hm);have xc:=m8 zo;rw [Finset.card_insert_of_notMem xk] at xc;have xv:a_tt ∈ ws.map J.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp));have uk:b_tt ∈ ws.map J.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp));obtain ⟨wa,yi,rfl⟩:=List.mem_map.mp xv;obtain ⟨wb,yh,rfl⟩:=List.mem_map.mp uk;have un:wa≠wb:=fun he=>ul (congrArg J.tt he)
    have go:∀ {d:Bool} {nu_out:ℕ} {a b:J} {l0 l1 o:List J},
      nu_out <= nb.toNat ->
      ws=l0++(a::(l1++(b::o))) ->
      (ws.map J.tt).toFinset=({a.tt,b.tt}:Finset ℕ) ∪ f ->
      z ∈ e3 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      l8 (e3 M) (e9 M) target nu_out z zs' (insert z f) ->
      (∀ cws:List J,(cws.map J.tt).Nodup->(∀ w ∈ cws,d0 M pairs lanes w) ->
       (cws.map J.tt).toFinset=insert z f->b8 d cws=m60) ->
      ∃ c ∈ i0 M m60 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length <= k+2 /\
        (c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,d0 M pairs lanes w) /\
        q0 avM_fn lanes (k+2) nu_out c.pz c.ws /\
        l8 (e3 M) (e9 M) target nu_out c.ls zs' (c.ws.map J.tt).toFinset:=by
     intro d nu_out a b l0 l1 o ug xb yu hz' yx zz uj;have m:=m7 zz;let r:=l0++l1++o
     have u:ws.Perm (a::b::r):=by
      rw [xb];have p1:(l0++(a::(l1++(b::o)))).Perm (a::(l0++(l1++(b::o)))):=List.perm_middle
      have p2:(l0++(l1++(b::o))).Perm (b::(l0++l1++o)):=by
       simpa [List.append_assoc] using (List.perm_middle (l₁:=l0++l1) (a:=b) (l₂:=o))
      exact p1.trans (p2.cons a)
     have xa:((a::b::r).map J.tt).Nodup:=(u.map J.tt).nodup_iff.mp xz;have xf:a.tt ∉ r.map J.tt:=fun hm=>(List.nodup_cons.mp xa).1 (List.mem_cons_of_mem _ hm);have yf:b.tt ∉ r.map J.tt:=(List.nodup_cons.mp (List.nodup_cons.mp xa).2).1;have zx:(r.map J.tt).Nodup:=(List.nodup_cons.mp (List.nodup_cons.mp xa).2).2;have hab':a.tt≠b.tt:=fun he=>(List.nodup_cons.mp xa).1 (by simp [he]);have ud:ws.length=r.length+2:=by simpa using u.length_eq
     have z0:d0 M pairs lanes a:=xw a (u.mem_iff.mpr (by simp));have zw:d0 M pairs lanes b:=xw b (u.mem_iff.mpr (by simp));have zv:∀ w ∈ r,d0 M pairs lanes w:=fun w hw=>xw w (u.mem_iff.mpr (by simp [hw]));have t:=Finset.mem_filter.mp hz'
     have ui:r5 M z ws=true :=
      Bo t.2.1 t.2.2 (fun hm=>xh (List.mem_toFinset.mpr hm))
     have uf:h7 ls a.tt b.tt z=true:=Uv ls a.tt b.tt z yx
     have up:∃ e:Bool,z=if e then a.tt|||b.tt else a.tt&&&b.tt:=by
      simp only [Finset.mem_insert,Finset.mem_singleton] at t;rcases t.1 with h | h
      . exact ⟨false,h⟩
      . exact ⟨true,h⟩
     obtain ⟨e,zn⟩:=up;let zlo:=if e then a.lo|||b.lo else a.lo&&&b.lo;let zhi:=if e then a.hi|||b.hi else a.hi&&&b.hi;let zs1:=zlo^^^zhi;let zs0:=zlo&&&zs1;let za:=if e then a.a&&&b.a else a.a|||b.a;let zb:=if e then a.b|||b.b else a.b&&&b.b;let zc:=za|||zb;let za0:=zs1^^^zs0;let znc:=m2 lanes.length^^^zc;let nw:J:=⟨z,zlo,zhi,zs0,zs1,za0,za,zb,zc,znc⟩
     have zk:d0 M pairs lanes nw:=by
      cases e <;> simp only [↓reduceIte,ac] at zn zlo zhi zs1 zs0 za zb zc nw ⊢
      . subst zn;exact Ux z0 zw
      . subst zn;exact Vy z0 zw
     have zp:∀ v,v ∈ r.map J.tt<->v ∈ f/\v≠a.tt/\v≠b.tt:=by
      intro v
      have ye:(ws.map J.tt).toFinset=insert a.tt (insert b.tt (r.map J.tt).toFinset):=by
       ext x;simp [(u.map J.tt).mem_iff]
      have he:v ∈ insert a.tt (insert b.tt (r.map J.tt).toFinset)<->v ∈ ({a.tt,b.tt}:Finset ℕ) ∪ f:=by
       rw [<- ye,<- yu]
      simp only [Finset.mem_insert,Finset.mem_union,Finset.mem_singleton,List.mem_toFinset] at he;constructor
      . intro hv;have h1:v≠a.tt:=fun h=>xf (h ▸ hv);have h2:v≠b.tt:=fun h=>yf (h ▸ hv);rcases he.mp (Or.inr (Or.inr hv)) with (h | h) | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact ⟨hr,h1,h2⟩
      . rintro ⟨hv,h1,h2⟩
        rcases he.mpr (Or.inr hv) with h | h | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact hr
     let keepA:Bool:=decide (a.tt ∈ f);let keepB:Bool:=decide (b.tt ∈ f);let pz0:=(pz+(a.c&&&b.c)) - nw.c;have ya:=Qr (nw:=nw) e z0 zw zn rfl hz' u (Rq xq ug) xo keepA keepB;have zf:=ya.1;have zg:=ya.2.1
     have yg:∃ cws cpz,
       cws=(match keepA,keepB with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       cpz=(match keepA,keepB with | false,false=>pz0 | true,false=>pz0 - a.c | false,true=>pz0 - b.c | true,true=>(pz0 - a.c) - b.c) /\
       (cws.map J.tt).Nodup/\(∀ w ∈ cws,d0 M pairs lanes w) /\
       (cws.map J.tt).toFinset=insert z f/\cws.length <= k+3:=by
      have zu:z ∉ r.map J.tt:=fun hm=>xk (zp z |>.mp hm).1;have xr:z≠a.tt:=fun he=>xh (yu ▸ by simp [he])
      have yr:z≠b.tt:=fun he=>xh (yu ▸ by simp [he])
      cases zr:keepA <;> cases ym:keepB
      . have ha':a.tt ∉ f:=by simpa [keepA] using zr
        have hb':b.tt ∉ f:=by simpa [keepB] using ym
        have s:((nw::r).map J.tt).Nodup:=List.nodup_cons.mpr ⟨zu,zx⟩
        have zi:((nw::r).map J.tt).toFinset=insert z f:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,zp,nw];constructor
         . rintro (rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           exact Or.inr ⟨hv,fun h=>ha' (h ▸ hv),fun h=>hb' (h ▸ hv)⟩
        have n:(nw::r).length <= k+3:=by
         rw [<- List.length_map J.tt,<- List.toFinset_card_of_nodup s,zi,Finset.card_insert_of_notMem xk];omega
        exact ⟨nw::r,pz0,rfl,rfl,s,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact zk;exact zv w hw,zi,n⟩
      . have ha':a.tt ∉ f:=by simpa [keepA] using zr
        have hb':b.tt ∈ f:=by simpa [keepB] using ym
        have s:((nw::b::r).map J.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,yr,zu],List.nodup_cons.mpr ⟨yf,zx⟩⟩
        have zi:((nw::b::r).map J.tt).toFinset=insert z f:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,zp,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr hb';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h2:v=b.tt
           . exact Or.inr (Or.inl h2)
           . exact Or.inr (Or.inr ⟨hv,fun h=>ha' (h ▸ hv),h2⟩)
        have n:(nw::b::r).length <= k+3:=by
         rw [<- List.length_map J.tt,<- List.toFinset_card_of_nodup s,zi,Finset.card_insert_of_notMem xk];omega
        exact ⟨nw::b::r,pz0 - b.c,rfl,rfl,s,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact zk;rcases List.mem_cons.mp hw with rfl | hw;exact zw;exact zv w hw,zi,n⟩
      . have ha':a.tt ∈ f:=by simpa [keepA] using zr
        have hb':b.tt ∉ f:=by simpa [keepB] using ym
        have s:((nw::a::r).map J.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,xr,zu],List.nodup_cons.mpr ⟨xf,zx⟩⟩
        have zi:((nw::a::r).map J.tt).toFinset=insert z f:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,zp,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr ha';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h1:v=a.tt
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr ⟨hv,h1,fun h=>hb' (h ▸ hv)⟩)
        have n:(nw::a::r).length <= k+3:=by
         rw [<- List.length_map J.tt,<- List.toFinset_card_of_nodup s,zi,Finset.card_insert_of_notMem xk];omega
        exact ⟨nw::a::r,pz0 - a.c,rfl,rfl,s,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact zk;rcases List.mem_cons.mp hw with rfl | hw;exact z0;exact zv w hw,zi,n⟩
      . have ha':a.tt ∈ f:=by simpa [keepA] using zr
        have hb':b.tt ∈ f:=by simpa [keepB] using ym
        have s:((nw::a::b::r).map J.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,xr,yr,zu],List.nodup_cons.mpr ⟨by simp [hab',xf],List.nodup_cons.mpr ⟨yf,zx⟩⟩⟩
        have zi:((nw::a::b::r).map J.tt).toFinset=insert z f:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,zp,nw];constructor
         . rintro (rfl | rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr ha';exact Or.inr hb';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h1:v=a.tt
           . exact Or.inr (Or.inl h1)
           . by_cases h2:v=b.tt
             . exact Or.inr (Or.inr (Or.inl h2))
             . exact Or.inr (Or.inr (Or.inr ⟨hv,h1,h2⟩))
        have n:(nw::a::b::r).length <= k+3:=by
         rw [<- List.length_map J.tt,<- List.toFinset_card_of_nodup s,zi,Finset.card_insert_of_notMem xk];omega
        exact ⟨nw::a::b::r,(pz0 - a.c) - b.c,rfl,rfl,s,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact zk;rcases List.mem_cons.mp hw with rfl | hw;exact z0;rcases List.mem_cons.mp hw with rfl | hw;exact zw;exact zv w hw,zi,n⟩
     obtain ⟨cws,cpz,zm,zj,hnc,q,z1,n⟩:=yg;have hstep_inv':q0 avM_fn lanes (k+2) nu_out cpz cws:=by rw [zm,zj];exact zf
     have y:cpz&&&gd=gd:=E6 xg hnc q hstep_inv' (z1 ▸ m) hle'
     have xm:pz0&&&gd=gd:=by
      rw [x6 lanes.length pz0 zg];intro l hl;have yk:=(x6 lanes.length cpz hstep_inv'.1).mp y l hl
      have hsub_le:b6 cpz l <= b6 pz0 l:=by
       rw [zj];have zl:=p5 z0;have xj:=p5 zw
       have um:∀ j < lanes.length,31 <= b6 pz0 j:=by
        intro j hj;have hq:b6 pz0 j+b6 nw.c j=b6 pz j+b6 (a.c&&&b.c) j:=(ya.2.2 j hj).2;have:=xo j hj;have:=(p5 zk).2 j hj |>.1;omega
       cases keepA <;> cases keepB
       . exact le_refl _
       . rw [(k6 lanes.length pz0 b.c zg xj.1 (fun j hj=>by
          have:=um j hj;have:=(xj.2 j hj).1;omega)).2 l hl];omega
       . rw [(k6 lanes.length pz0 a.c zg zl.1 (fun j hj=>by
          have:=um j hj;have:=(zl.2 j hj).1;omega)).2 l hl];omega
       . have yv:=k6 lanes.length pz0 a.c zg zl.1 (fun j hj=>by
          have:=um j hj;have:=(zl.2 j hj).1;omega)
         have uz:=k6 lanes.length (pz0 - a.c) b.c yv.1 xj.1 (fun j hj=>by
          rw [yv.2 j hj];have:=um j hj;have:=(zl.2 j hj).1;have:=(xj.2 j hj).1;omega)
         rw [uz.2 l hl,yv.2 l hl];omega
      omega
     have u2:b8 d cws=m60:=uj cws hnc q z1
     have zq:lor (lor (lor 0 (b8 d l0)) (b8 d l1)) (b8 d o)=b8 d r:=by
      simp [r,y0,Nat.or_assoc]
     have uo:⟨z,cpz,cws⟩ ∈ j1 M m60 gd d (k+3) ws.length ls pz ws a b (e1 d a) (e1 d b)
       (lor (lor 0 (b8 d l0)) (b8 d l1)) r o e:=by
      unfold j1
      have hpor':h7 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=true:=by
       cases e <;> simp only [↓reduceIte,ac] at zn ⊢ <;> simpa [i2,g9,<- zn] using uf
      have hfr':(if e then j7 M z ws else j6 z ws)=true:=by
       cases e <;> simp only [↓reduceIte,ac]
       . exact Qv ui
       . exact Rc ui
      have uw:∀ p ∈ lanes,p.1≠0:=fun p hp h0=>(xg p hp).2.1 (by rw [h0,Nat.and_zero])
      have yw:(if e then Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))
        else Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc)))=pz0:=by
       have h1:=Tg uw z0 zw xq.1 xo (fun l hl=>(xq.2 l hl).1) e;simpa [pz0,nw,zc,za,zb] using h1
      have yd:beq (land pz0 gd) gd=true:=Nat.beq_eq.mpr xm;simp only [hpor',yw,yd,ag,ac,↓reduceIte]
      have xe:lor (lor (lor (lor 0 (b8 d l0)) (b8 d l1)) (b8 d o)) (if d then zs1 else zs0) =
        e1 d nw|||b8 d r:=by
       rw [zq,g9,Nat.or_comm];cases d <;> rfl
      have xu:(⟨if e then lor a.tt b.tt else land a.tt b.tt,
        if e then lor a.lo b.lo else land a.lo b.lo,
        if e then lor a.hi b.hi else land a.hi b.hi,
        land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)),
        xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi),
        xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))),
        if e then land a.a b.a else lor a.a b.a,
        if e then lor a.b b.b else land a.b b.b,
        lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b),
        xor (shiftRight gd 5) (lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b))⟩:J)=nw:=by
       have uy:gd>>>5=m2 lanes.length:=Rr lanes.length
       cases e <;> simp only [↓reduceIte,ac] at zn ⊢ <;> simp [nw,zn,zlo,zhi,zs1,zs0,za0,za,zb,zc,znc,uy,i2,g9,q8]
      have uq:(if e then lor a.tt b.tt else land a.tt b.tt)=z:=by
       cases e <;> simp [zn]
      have yp:land (if e then lor a.lo b.lo else land a.lo b.lo)
        (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))=nw.s0:=by
       cases e <;> rfl
      have yq:xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))
        (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=nw.a0:=by
       cases e <;> rfl
      have yo:lor (lor (lor (lor 0 (b8 d l0)) (b8 d l1)) (b8 d o))
        (if d then xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)
         else land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))) =
        e1 d nw|||b8 d r:=by
       cases e <;> simpa [zlo,zhi,zs1,zs0,i2,g9,q8] using xe
      rw [xu,uq,yo,zq,yq,yp];simp only [hfr',ag,ac,↓reduceIte,List.mem_append]
      cases zr:keepA <;> cases ym:keepB <;> simp only [zr,ym] at zm zj
      . subst zm;subst zj;left;left;left;have zh:ble (Nat.sub ws.length 1) (k+3)=true:=Nat.ble_eq.mpr (by change ws.length - 1 <= k+3;simp at n;omega);have z2:beq (e1 d nw|||b8 d r) m60=true:=by simpa [Nat.beq_eq,m3] using u2
        have ux:(!(d&&beq ws.length (k+3))||(beq (lor (b8 d r) nw.s0) m60||beq (lor (b8 d r) nw.a0) m60))=true:=by
         cases ua:d&&beq ws.length (k+3)
         . simp
         . simp only [ag,al];obtain ⟨rfl,ut⟩:=ae.mp ua;have hlen0':=Nat.beq_eq.mp ut;exact Se hp hnc q (z1 ▸ m) hle' (by simp;omega)
        simp only [zh,z2,ux,Bool.and_self,↓reduceIte]
        exact zt nu_out f m false (d&&beq ws.length (k+3)) z pz0 (nw::r) hnc q z1 (by simp)
         (fun h=>by have yn:=Nat.beq_eq.mp (ae.mp h).2;simp;omega)
      . subst zm;subst zj;left;right;have zh:ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at n;omega);have zy:beq (land (Nat.sub pz0 b.c) gd) gd=true:=Nat.beq_eq.mpr y
        have z2:beq (lor (e1 d nw|||b8 d r) (e1 d b)) m60=true:=by
         rw [Nat.beq_eq,g9,<- u2,m3,m3];apply ar;intro i;simp only [aq]
         cases (e1 d nw).testBit i <;> cases (b8 d r).testBit i <;> cases (e1 d b).testBit i <;> rfl
        have ys:(!(d&&beq (Nat.succ ws.length) (k+3))||v0 m60 (b8 d r) nw.s0 nw.a0 b.s0 b.a0)=true:=by
         cases ua:d&&beq (Nat.succ ws.length) (k+3)
         . simp
         . simp only [ag,al];obtain ⟨rfl,yb⟩:=ae.mp ua;have hlen1':=Nat.beq_eq.mp yb;exact Bi hp hnc q (z1 ▸ m) hle' (by simp;omega)
        simp only [zh,zy,z2,ys,Bool.or_true,Bool.and_self,↓reduceIte]
        exact zt nu_out f m (d&&beq ws.length (k+3)) (d&&beq (Nat.succ ws.length) (k+3)) z (pz0 - b.c) (nw::b::r) hnc q z1
         (fun h=>by have yn:=Nat.beq_eq.mp (ae.mp h).2;simp;omega)
         (fun h=>by have yn:=Nat.beq_eq.mp (ae.mp h).2;simp;omega)
      . subst zm;subst zj;left;left;right;have zh:ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at n;omega);have zy:beq (land (Nat.sub pz0 a.c) gd) gd=true:=Nat.beq_eq.mpr y
        have z2:beq (lor (e1 d nw|||b8 d r) (e1 d a)) m60=true:=by
         rw [Nat.beq_eq,g9,<- u2,m3,m3];apply ar;intro i;simp only [aq]
         cases (e1 d nw).testBit i <;> cases (b8 d r).testBit i <;> cases (e1 d a).testBit i <;> rfl
        have ys:(!(d&&beq (Nat.succ ws.length) (k+3))||v0 m60 (b8 d r) nw.s0 nw.a0 a.s0 a.a0)=true:=by
         cases ua:d&&beq (Nat.succ ws.length) (k+3)
         . simp
         . simp only [ag,al];obtain ⟨rfl,yb⟩:=ae.mp ua;have hlen1':=Nat.beq_eq.mp yb;exact Bi hp hnc q (z1 ▸ m) hle' (by simp;omega)
        simp only [zh,zy,z2,ys,Bool.or_true,Bool.and_self,↓reduceIte]
        exact zt nu_out f m (d&&beq ws.length (k+3)) (d&&beq (Nat.succ ws.length) (k+3)) z (pz0 - a.c) (nw::a::r) hnc q z1
         (fun h=>by have yn:=Nat.beq_eq.mp (ae.mp h).2;simp;omega)
         (fun h=>by have yn:=Nat.beq_eq.mp (ae.mp h).2;simp;omega)
      . subst zm;subst zj;right;have zh:ble (Nat.succ ws.length) (k+3)=true:=Nat.ble_eq.mpr (by simp at n;omega);have zy:beq (land (Nat.sub (Nat.sub pz0 a.c) b.c) gd) gd=true:=Nat.beq_eq.mpr y;simp only [zh,zy,Bool.and_self,↓reduceIte]
        exact zt nu_out f m (d&&beq (Nat.succ ws.length) (k+3)) (d&&beq (Nat.succ (Nat.succ ws.length)) (k+3)) z ((pz0 - a.c) - b.c) (nw::a::b::r) hnc q z1
         (fun h=>by have yn:=Nat.beq_eq.mp (ae.mp h).2;simp;omega)
         (fun h=>by have yn:=Nat.beq_eq.mp (ae.mp h).2;simp;omega)
     have yl:⟨z,cpz,cws⟩ ∈ i0 M m60 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have yt:⟨z,cpz,cws⟩ ∈ i0 M m60 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::o)))) [] 0:=by
       apply Re l0 [] 0 l1 o ⟨z,cpz,cws⟩;have v1:g3 (l0.reverse++[]) l1.reverse o=r:=by simp [g3,r]
       rw [v1]
       cases e
       . exact Or.inl uo
       . exact Or.inr uo
      rwa [<- xb] at yt
     exact ⟨⟨z,cpz,cws⟩,yl,zs',hle',hnc,q,hstep_inv',z1 ▸ zz⟩
    have xn:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by
     rcases xt with h0 | hm | us
     . exact Or.inl h0
     . simp only [Finset.mem_insert,Finset.mem_singleton] at hm;rcases hm with h | h
       . exact Or.inr (Or.inl h)
       . exact Or.inr (Or.inr (Or.inl h))
     . exact Or.inr (Or.inr (Or.inr us))
    by_cases xd:(!nb||beq ws.length (k+4))=true
    . have xy:b8 false ws=m60:=by
       rcases Bool.or_eq_true_iff.mp xd with hnb0 | xs
       . cases nb with
         | false=>exact P9 hp xw ur
         | true=>simp at hnb0
       . exact z9 hp xz xw ur uu (Nat.beq_eq.mp xs)
      have zd:l8 (e3 M) (e9 M) target 0 z zs' (insert z f):=by
       rcases Bool.or_eq_true_iff.mp xd with hnb0 | xs
       . cases nb with
         | false=>simpa using ze
         | true=>simp at hnb0
       . have hlen_t:ws.length=k+4:=Nat.beq_eq.mp xs
         have hwr:ws.length <= f.card+2:=by
          rw [<- List.length_map J.tt,<- List.toFinset_card_of_nodup xz,hs];have h1:=Finset.card_union_le ({wa.tt,wb.tt}:Finset ℕ) f;have h2:=Finset.card_insert_le wa.tt {wb.tt};simp at h2;omega
         have uv:(insert z f).card=zs'.length+1:=by
          rw [Finset.card_insert_of_notMem xk];omega
         exact Qy ze uv
      have xi:∀ (cws:List J),(cws.map J.tt).Nodup->(∀ w ∈ cws,d0 M pairs lanes w) ->
        (cws.map J.tt).toFinset=insert z f->b8 false cws=m60:=fun cws _ q z1 =>
       P9 hp q (z1 ▸ m7 zd)
      obtain ⟨l0,l1,o,xb | xb⟩:=Ce yi yh un
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) xb hs hz xn zd xi;exact ⟨c,false,by simp [xd,xy,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) xb (by rw [hs,Finset.pair_comm]) (Cb M wa.tt wb.tt ▸ hz) (by tauto) zd xi;exact ⟨c,false,by simp [xd,xy,hc,m60,gd],rest_ex⟩
    . have vb:nb=true:=by
       cases nb with
       | false=>simp at xd
       | true=>rfl
      subst vb
      have xx:beq ws.length (k+4)=false:=by
       cases hb:beq ws.length (k+4)
       . rfl
       . exfalso;exact xd (by simp [hb])
      obtain ⟨l0,l1,o,xb | xb⟩:=Ce yi yh un
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) xb hs hz xn ze (fun _ _ q z1=>B4 hp q (z1 ▸ zo));exact ⟨c,true,by simp [xx,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) xb (by rw [hs,Finset.pair_comm]) (Cb M wa.tt wb.tt ▸ hz) (by tauto) ze (fun _ _ q z1=>B4 hp q (z1 ▸ zo));exact ⟨c,true,by simp [xx,hc,m60,gd],rest_ex⟩
  . cases nb with
    | false=>simp at va
    | true =>
     have zd:l8 (e3 M) (e9 M) target 0 z zs' (insert z f):=by simpa using ze
     have xl:=m7 zd;have xk:z ∉ f:=fun hm=>xh (hs ▸ Finset.mem_union_right _ hm);have xc:=m8 xl;rw [Finset.card_insert_of_notMem xk] at xc;have xv:a_tt ∈ ws.map J.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp));obtain ⟨a,ub,rfl⟩:=List.mem_map.mp xv;have t:=Finset.mem_filter.mp hz;have xp:z=M^^^a.tt:=Finset.mem_singleton.mp t.1
     have uc:ws.length <= k+3:=by
      rw [<- List.length_map J.tt,<- List.toFinset_card_of_nodup xz,hs];have:=Finset.card_union_le ({a.tt}:Finset ℕ) f;rw [Finset.card_singleton] at this;omega
     have ui:r5 M z ws=true :=
      Bo t.2.1 t.2.2 (fun hm=>xh (List.mem_toFinset.mpr hm))
     have ue:y9 ls a.tt z=true:=Ua ls a.tt z (by
      rcases xt with h0 | hm | us
      . exact Or.inl h0
      . exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
      . exact Or.inr (Or.inr us))
     obtain ⟨l0,o,xb⟩:=List.append_of_mem ub;let r:=l0++o;have u:ws.Perm (a::r):=by rw [xb];exact List.perm_middle
     have yj:((a::r).map J.tt).Nodup:=(u.map J.tt).nodup_iff.mp xz;have xf:a.tt ∉ r.map J.tt:=(List.nodup_cons.mp yj).1;have zx:(r.map J.tt).Nodup:=(List.nodup_cons.mp yj).2;have ud:ws.length=r.length+1:=by simpa using u.length_eq
     have z0:d0 M pairs lanes a:=xw a ub;have zv:∀ w ∈ r,d0 M pairs lanes w:=fun w hw=>xw w (u.mem_iff.mpr (by simp [hw]));let nw:J:=⟨z,m60^^^a.lo,m60^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
     have zk:d0 M pairs lanes nw:=by
      subst xp;exact Uy (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(xg p h).1) z0
     have zp:∀ v,v ∈ r.map J.tt<->v ∈ f/\v≠a.tt:=by
      intro v
      have ye:(ws.map J.tt).toFinset=insert a.tt (r.map J.tt).toFinset:=by
       ext x;simp [(u.map J.tt).mem_iff]
      have he:v ∈ insert a.tt (r.map J.tt).toFinset<->v ∈ ({a.tt}:Finset ℕ) ∪ f:=by rw [<- ye,<- hs]
      simp only [Finset.mem_insert,Finset.mem_union,Finset.mem_singleton,List.mem_toFinset] at he;constructor
      . intro hv;have uh:v≠a.tt:=fun h=>xf (h ▸ hv);rcases he.mp (Or.inr hv) with h1 | hr
        . exact absurd h1 uh
        . exact ⟨hr,uh⟩
      . rintro ⟨hv,uh⟩
        rcases he.mpr (Or.inr hv) with h1 | hr
        . exact absurd h1 uh
        . exact hr
     let keepA:Bool:=decide (a.tt ∈ f);have ya:=Qw (nw:=nw) (fun p h=>(xg p h).1) z0 xp rfl hz u xq xo keepA;have zf:=ya.1;have zg:=ya.2.1;have zu:z ∉ r.map J.tt:=fun hm=>xk (zp z |>.mp hm).1;have xr:z≠a.tt:=fun he=>xh (hs ▸ by simp [he])
     let cws:=if keepA then nw::a::r else nw::r;let cpz:=if keepA then (pz - a.c) - a.c else pz - a.c
     have s:(cws.map J.tt).Nodup:=by
      cases zr:keepA <;> simp only [cws,zr,↓reduceIte,ac]
      . exact List.nodup_cons.mpr ⟨zu,zx⟩
      . exact List.nodup_cons.mpr ⟨by simp [nw,xr,zu],List.nodup_cons.mpr ⟨xf,zx⟩⟩
     have q:∀ w ∈ cws,d0 M pairs lanes w:=by
      cases zr:keepA <;> simp only [cws,zr,↓reduceIte,ac]
      . intro w hw;rcases List.mem_cons.mp hw with rfl | hw;exact zk;exact zv w hw
      . intro w hw;rcases List.mem_cons.mp hw with rfl | hw;exact zk;rcases List.mem_cons.mp hw with rfl | hw;exact z0;exact zv w hw
     have z1:(cws.map J.tt).toFinset=insert z f:=by
      cases zr:keepA <;> simp only [cws,zr,↓reduceIte,ac]
      . have ha':a.tt ∉ f:=by simpa [keepA] using zr
        ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,zp,nw];constructor
        . rintro (rfl | ⟨hv,_⟩);exact Or.inl rfl;exact Or.inr hv
        . rintro (rfl | hv);exact Or.inl rfl;exact Or.inr ⟨hv,fun h=>ha' (h ▸ hv)⟩
      . have ha':a.tt ∈ f:=by simpa [keepA] using zr
        ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,zp,nw];constructor
        . rintro (rfl | rfl | ⟨hv,_⟩);exact Or.inl rfl;exact Or.inr ha';exact Or.inr hv
        . rintro (rfl | hv);exact Or.inl rfl
          by_cases h1:v=a.tt
          . exact Or.inr (Or.inl h1)
          . exact Or.inr (Or.inr ⟨hv,h1⟩)
     have n:cws.length <= k+3:=by
      rw [<- List.length_map J.tt,<- List.toFinset_card_of_nodup s,z1,Finset.card_insert_of_notMem xk];omega
     have y:cpz&&&gd=gd:=E6 xg s q zf (z1 ▸ xl) hle'
     have xm:(pz - a.c)&&&gd=gd:=by
      rw [x6 lanes.length (pz - a.c) zg];intro l hl;have yk:=(x6 lanes.length cpz zf.1).mp y l hl
      cases zr:keepA <;> simp only [cpz,zr,↓reduceIte,ac] at yk
      . exact yk
      . have zl:=p5 z0
        have yv:=k6 lanes.length (pz - a.c) a.c zg zl.1
         (fun j hj=>by rw [(ya.2.2 j hj).2];have:=xo j hj;have:=(zl.2 j hj).1;omega)
        rw [yv.2 l hl] at yk;omega
     have yc:b8 false cws=m60:=P9 hp q (z1 ▸ xl)
     have zq:lor (lor 0 (b8 false l0)) (b8 false o)=b8 false r:=by
      simp [r,y0]
     have vc:⟨z,cpz,cws⟩ ∈ B8 M m60 gd (k+3) ws.length ls pz ws a (lor 0 (b8 false l0)) r o:=by
      unfold B8;have hpor':y9 ls a.tt (xor M a.tt)=true:=by simpa [q8,<- xp] using ue
      have hpz0':beq (land (Nat.sub pz a.c) gd) gd=true:=Nat.beq_eq.mpr xm;have hfr':r5 M (xor M a.tt) ws=true:=by simpa [q8,<- xp] using ui
      simp only [hpor',ag,ac,↓reduceIte,hpz0',hfr',List.mem_append]
      have xu:(⟨xor M a.tt,xor m60 a.lo,xor m60 a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:J)=nw:=by
       simp [nw,xp,q8]
      have xe:lor (lor (lor 0 (b8 false l0)) (b8 false o)) a.a0 =
        e1 false nw|||b8 false r:=by
       rw [zq,g9,Nat.or_comm];rfl
      rw [xu,xe,show xor M a.tt=z from xp.symm]
      cases zr:keepA <;> simp only [cws,cpz,zr,↓reduceIte,ac] at s q z1 n y yc ⊢
      . left;have zh:ble ws.length (k+3)=true:=Nat.ble_eq.mpr uc;have z2:beq (e1 false nw|||b8 false r) m60=true:=by simpa [Nat.beq_eq,m3] using yc
        simp [zh,z2]
      . right;have zh:ble (Nat.succ ws.length) (k+3)=true:=Nat.ble_eq.mpr (by simp at n;omega);have zy:beq (land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd=true:=Nat.beq_eq.mpr y
        have z2:beq (lor (e1 false nw|||b8 false r) a.s0) m60=true:=by
         rw [Nat.beq_eq,g9,<- yc,m3,m3];apply ar;intro i;simp only [aq]
         change ((e1 false nw).testBit i||(b8 false r).testBit i||(e1 false a).testBit i) =
             ((e1 false nw).testBit i||((e1 false a).testBit i||(b8 false r).testBit i))
         cases (e1 false nw).testBit i <;> cases (b8 false r).testBit i <;> cases (e1 false a).testBit i <;> rfl
        simp only [zh,zy,z2,Bool.and_self,↓reduceIte,List.mem_singleton];rfl
     have u1:⟨z,cpz,cws⟩ ∈ t4 M m60 gd (k+3) ws.length ls pz ws ws [] 0:=by
      have yt:⟨z,cpz,cws⟩ ∈ t4 M m60 gd (k+3) ws.length ls pz ws (l0++(a::o)) [] 0:=by
       apply Sj l0 [] 0 o ⟨z,cpz,cws⟩;simpa [r] using vc
      rwa [<- xb] at yt
     have yz:beq ws.length (k+4)=false:=by
      cases hb:beq ws.length (k+4)
      . rfl
      . have:=Nat.beq_eq.mp hb;omega
     exact ⟨⟨z,cpz,cws⟩,false,by simp [yz,u1,m60,gd],zs',hle',s,q,zf,z1 ▸ zd⟩
theorem Bf {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (y:target≠0) (v:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (u:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ j3 (e3 p.1) (e9 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:Bool) (ls pz:ℕ) (zs:List ℕ) (ws:List J),
   (ws.map J.tt).Nodup->(∀ w ∈ ws,d0 M pairs lanes w) ->
   q0 avM_fn lanes k nb.toNat pz ws ->
   l8 (e3 M) (e9 M) target nb.toNat ls zs (ws.map J.tt).toFinset ->
   zs.length <= k ->
   i9 M target (M^^^target) (2^pairs.length - 1) (g1 lanes.length) k nb ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws f _ _ e h;have z0:zs=[]:=List.eq_nil_of_length_eq_zero (by omega);subst z0;obtain ⟨x,rfl,hx⟩:=I4 f e
  cases nb <;> simp [i9,u4,z3,Bz,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws f _ _ e h
   cases nb
   . unfold i9 u4;simp only [z3,ac,↓reduceIte];exact Q0 f (m7 e) h
   . unfold i9 u4;simp only [z3,↓reduceIte];exact Q0 f (m7 e) h
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws f o _ e h
    cases nb
    . unfold i9 u4;simp only [z3,ac,↓reduceIte];exact Bb f (fun w hw=>(o w hw).sub) y v (m7 e) h
    . unfold i9 u4;simp only [z3,↓reduceIte];exact Bb f (fun w hw=>(o w hw).sub) y v (m7 e) h
   | succ k =>
    intro nb ls pz zs ws f o z e h
    have m:ws.length <= k+4:=by
     have hc:=m8 (m7 e);rw [List.toFinset_card_of_nodup f,List.length_map] at hc;omega
    apply Sm (M:=M) (target:=target) (pairs:=pairs) (lanes:=lanes) (M^^^target) k nb ⟨ls,pz,ws⟩
     f o m
    rw [ad]
    by_cases hg:ws.map J.tt=[target]
    . left;simp [Bz,hg]
    . right;obtain ⟨c,nb',l,zs',hle',hnc,n,j,i⟩:=Tj hp u f o z e h hg;unfold m0;simp only [u6]
      by_cases q:(!nb||beq ws.length (k+4))=true
      . simp only [q,↓reduceIte] at l ⊢;obtain ⟨r,rfl,t⟩:=l;have s:beq (b8 false ws) (2^pairs.length - 1)=true:=Nat.beq_eq.mpr r;simp only [s,↓reduceIte,List.any_map,Function.comp_def,List.any_eq_true];exact ⟨c,t,ih false c.ls c.pz zs' c.ws hnc n j i hle'⟩
      . simp only [q,ac,↓reduceIte,ao,List.any_map,Function.comp_def,ad,List.any_eq_true] at l ⊢;rcases l with ⟨rfl,t⟩ | ⟨rfl,z1⟩
        . left;exact ⟨c,t,ih true c.ls c.pz zs' c.ws hnc n j i hle'⟩
        . right;exact ⟨c,z1,ih false c.ls c.pz zs' c.ws hnc n j i hle'⟩
def v7 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) 0 then 1 else 0)+64*v7 tt rest
def v8 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) m then 1 else 0)+64*v8 tt rest
lemma Rk (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  F4 (v7 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=0):=by
 induction lanes with
 | nil=>exact ⟨by simp [v7],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold v7;have f:(if beq (land tt p.1) 0 then 1 else 0) <= 1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [n1];simp only [List.getD_cons_zero]
     have hm:((if beq (land tt p.1) 0 then 1 else 0)+64*v7 tt e) % 64 =
       (if beq (land tt p.1) 0 then 1 else 0):=by omega
     rw [hm];refine ⟨f,fun he=>?_⟩;simpa [Nat.beq_eq,i2] using he
    | succ l =>
     rw [n0]
     have hd:((if beq (land tt p.1) 0 then 1 else 0)+64*v7 tt e)/64 =
       v7 tt e:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma Rl (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  F4 (v8 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1):=by
 induction lanes with
 | nil=>exact ⟨by simp [v8],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold v8;have f:(if beq (land tt p.1) p.1 then 1 else 0) <= 1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [n1];simp only [List.getD_cons_zero]
     have hm:((if beq (land tt p.1) p.1 then 1 else 0)+64*v8 tt e) % 64 =
       (if beq (land tt p.1) p.1 then 1 else 0):=by omega
     rw [hm];refine ⟨f,fun he=>?_⟩;simpa [Nat.beq_eq,i2] using he
    | succ l =>
     rw [n0]
     have hd:((if beq (land tt p.1) p.1 then 1 else 0)+64*v8 tt e)/64 =
       v8 tt e:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma F3 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List J} (o:∀ w ∈ ws,d0 M pairs lanes w) (i:ws.length <= 63) :
  e6 ws < 64^lanes.length /\
  ∀ l < lanes.length,b6 (e6 ws) l=g2 ws l/\g2 ws l <= ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp [e6,g2,J8],by simp [g2]⟩⟩
 | cons w e ih =>
  have k:=o w (by simp);have m:∀ x ∈ e,d0 M pairs lanes x:=fun x hx=>o x (List.mem_cons_of_mem _ hx);have ⟨n,h⟩:=ih m (by simp only [List.length_cons] at i;omega);have f:=p5 k
  have j:=P4 lanes.length w.c (e6 e) f.1 n (fun l hl=>by
   have:=(f.2 l hl).1;have:=(h l hl).1;have:=(h l hl).2;simp only [List.length_cons] at i;omega)
  refine ⟨j.1,fun l hl=>?_⟩
  change b6 (w.c+e6 e) l=b6 w.c l+g2 e l /\
   b6 w.c l+g2 e l <= e.length+1
  rw [j.2 l hl,(h l hl).1];have:=(f.2 l hl).1;have:=(h l hl).2;exact ⟨rfl,by omega⟩
end Soundness
section CircP
def i3:ℕ:=36
def a9:ℕ:=68719476735
def h9:ℕ:=4730115335
lemma Tz:a9=2^i3 - 1:=by decide +kernel
lemma y1 (r:ℕ):a9.testBit r=decide (r < i3):=by
 rw [Tz,au]
def Cf:List (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def Wt (p:Fin 6×Fin 6):List Bool:=PEqualNP.Represents.oneEach p.1 p.2
def w7:List (List Bool):=Cf.map Wt
def Y:List ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def D6 (M:ℕ):Finset ℕ:=(Y.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def b9 (M k:ℕ):Prop:=¬ j3 (e3 M) (e9 M) (h9&&&M) k 1 (D6 M)
def C3 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:J):Bool :=
 beq (land w.tt M) w.tt&&!beq w.tt 0&&!beq w.tt M &&
 beq w.lo (q5 pairs w.tt)&&beq w.hi (q4 pairs w.tt) &&
 beq w.s1 (xor w.lo w.hi)&&beq w.s0 (land w.lo w.s1) &&
 beq w.a0 (xor w.s1 w.s0) &&
 beq w.a (v7 w.tt lanes)&&beq w.b (v8 w.tt lanes) &&
 beq w.c (lor w.a w.b)&&beq w.nc (xor (m2 lanes.length) w.c)
def D7 (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:ℕ):J :=
 let lo:=q5 pairs w
 let hi:=q4 pairs w
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let a:=v7 w lanes
 let b:=v8 w lanes
 let c:=lor a b
 let nc:=xor (m2 lanes.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
def r9:List ℕ->List ℕ->List ℕ
 | [],acc=>acc.reverse
 | x::xs,acc=>if acc.contains x then r9 xs acc else r9 xs (x::acc)
lemma J7 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (h:C3 M pairs lanes w=true):d0 M pairs lanes w:=by
 unfold C3 at h;simp only [af,Bool.not_eq_true',Nat.beq_eq,i2,g9,q8] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨e,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha0⟩,ha⟩,hb⟩,hc⟩,hnc⟩:=h;refine ⟨e,hlo,hhi,hs1,hs0,ha0,?_,?_,hc,hnc⟩
 . rw [ha];exact Rk w.tt lanes
 . rw [hb];exact Rl w.tt lanes
def step (w:List Bool) (g:Gate):List Bool :=
 w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def f2 (J:List (List Bool)) (i:ℕ):ℕ:=u8 (J.map fun w=>w.getD i false)
theorem Sw (J:List (List Bool)) (i r:ℕ) :
  (J.map fun w=>w.getD i false).getD r false=(J.getD r []).getD i false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];cases J[r]? <;> simp
theorem u3 (J:List (List Bool)) (i r:ℕ) :
  (f2 J i).testBit r=(J.getD r []).getD i false:=by
 rw [f2,R7,Sw]
theorem S2 {J:List (List Bool)} {r:ℕ} (h:r < J.length):J.getD r [] ∈ J:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some];exact List.getElem_mem h
theorem S1 {J:List (List Bool)} {r:ℕ} (h:J.length <= r):J.getD r []=[]:=by
 simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
theorem Sy {w:List Bool} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (step w g).getD i false=w.getD i false:=by
 simp only [step,List.getD_eq_getElem?_getD];rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw [List.getElem?_append_left h]
 . rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
theorem Sx {w:List Bool} {g:Gate} :
  (step w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp [step,List.getD_eq_getElem?_getD]
theorem Bx (J:List (List Bool)) (g:Gate) (r:ℕ) :
  (J.map (fun w=>step w g)).getD r []=if r < J.length then step (J.getD r []) g else []:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < J.length
 . simp [h]
 . simp [h]
theorem S5 {J:List (List Bool)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):f2 (J.map (fun w=>step w g)) i=f2 J i:=by
 apply ar;intro r;rw [u3,u3,Bx]
 by_cases h:r < J.length
 . simp only [h,↓reduceIte];rw [Sy (by rw [hl _ (S2 h)];exact hi)]
 . simp only [h,↓reduceIte];rw [S1 (Nat.le_of_not_lt h)]
theorem Tl {J:List (List Bool)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) {i:ℕ}
  (hi:L <= i):f2 J i=0:=by
 apply ar;intro r;rw [u3,Nat.zero_testBit]
 by_cases h:r < J.length
 . exact List.getD_eq_default _ _ (by rw [hl _ (S2 h)];exact hi)
 . rw [S1 (Nat.le_of_not_lt h)];rfl
theorem Ug {J:List (List Bool)} (hN:J.length=i3) (i r:ℕ) (hr:i3 <= r) :
  (f2 J i).testBit r=false:=by
 rw [u3,S1 (by omega)];rfl
lemma Cc {x:ℕ} (hx:∀ r,i3 <= r->x.testBit r=false):x&&&a9=x:=by
 apply ar;intro r;rw [ap,y1]
 by_cases h:r < i3 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
lemma Cg {x:ℕ} (hx:∀ r,i3 <= r->x.testBit r=false):x|||a9=a9:=by
 apply ar;intro r;rw [aq,y1]
 by_cases h:r < i3 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
def S6 (g:Gate):Prop :=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length <= 2
theorem w3 {J:List (List Bool)} {L:ℕ} (hl:∀ w ∈ J,w.length=L)
  (hN:J.length=i3) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < i3->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(J.getD r []).getD i false)) /\
   (i3 <= r->z.testBit r=false)) :
  f2 (J.map (fun w=>step w g)) L=z:=by
 apply ar;intro r;rw [u3,Bx]
 by_cases h:r < J.length
 . simp only [h,↓reduceIte];have:=Sx (w:=J.getD r []) (g:=g);rw [hl _ (S2 h)] at this;rw [this,(hz r).1 (hN ▸ h)]
 . simp only [h,↓reduceIte];rw [(hz r).2 (by omega)];rfl
def Ci:GateOp->Bool
 | GateOp.not=>true
 | _=>false
def u5 (gs:List Gate):ℕ :=
 (gs.filter fun g=>Ci g.op).length
lemma Qp (C:Circuit):u5 C.gates=PEqualNP.NotBracket.notCount C:=by
 unfold u5 PEqualNP.NotBracket.notCount;congr 1;apply List.filter_congr;intro g _
 cases g.op <;> rfl
theorem Tn {J:List (List Bool)} {L:ℕ} (hl:∀ w ∈ J,w.length=L)
  (hN:J.length=i3) (av:Finset ℕ) (e:∀ i,j0 a9 av (f2 J i))
  (g:Gate) (hg:S6 g) :
  ∃ z,(j0 a9 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ e3 a9 a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ e9 a9 a)) /\
   f2 (J.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g;obtain ⟨m,o⟩:=hg;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at m;simp only at o;have hi:=Ug hN;have n:∀ r,i3 <= r->a9.testBit r=false:=fun r hr=>by rw [y1];simp;omega
 have hmk':∀ r,r < i3->a9.testBit r=true:=fun r hr=>by rw [y1];simp;omega
 match inputs,o with
 | [],_ =>
  rcases m with rfl | rfl | rfl
  . refine ⟨a9,Or.inl (Or.inr (Or.inl rfl)),w3 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],n r⟩
  . refine ⟨0,Or.inl (Or.inl rfl),w3 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp [GateOp.eval],fun _=>by simp⟩
  . refine ⟨a9,Or.inl (Or.inr (Or.inl rfl)),w3 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],n r⟩
 | [i],_ =>
  rcases m with rfl | rfl | rfl
  . refine ⟨f2 J i,Or.inl (e i),w3 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp [u3,GateOp.eval],hi i r⟩
  . refine ⟨f2 J i,Or.inl (e i),w3 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp [u3,GateOp.eval],hi i r⟩
  . refine ⟨a9^^^f2 J i,?_,w3 hl hN _ _ ?_⟩
    . rcases e i with h0 | h1 | l
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases k:a9^^^f2 J i=0
        . exact Or.inl (Or.inl k)
        . by_cases f:a9^^^f2 J i=a9
          . exact Or.inl (Or.inr (Or.inl f))
          . exact Or.inr (Or.inr ⟨rfl,f2 J i,l,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,k,f⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,u3,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,n r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases m with rfl | rfl | rfl
  . refine ⟨f2 J i&&&f2 J j,?_,w3 hl hN _ _ ?_⟩
    . by_cases k:f2 J i&&&f2 J j=0
      . exact Or.inl (Or.inl k)
      . by_cases f:f2 J i&&&f2 J j=a9
        . exact Or.inl (Or.inr (Or.inl f))
        . rcases e i with hi0 | hi1 | q
          . simp [hi0] at k
          . left;rw [hi1,Nat.and_comm,Cc (hi j)];exact e j
          . rcases e j with hj0 | hj1 | p
            . simp [hj0] at k
            . left;rw [hj1,Cc (hi i)];exact e i
            . by_cases he:f2 J i=f2 J j
              . left;rw [he,Nat.and_self];exact e j
              . exact Or.inr (Or.inl ⟨_,q,_,p,he,Finset.mem_filter.mpr ⟨by simp,k,f⟩⟩)
    . intro r;exact ⟨fun _=>by simp [u3,GateOp.eval],fun hr=>by simp [hi i r hr]⟩
  . refine ⟨f2 J i|||f2 J j,?_,w3 hl hN _ _ ?_⟩
    . by_cases k:f2 J i|||f2 J j=0
      . exact Or.inl (Or.inl k)
      . by_cases f:f2 J i|||f2 J j=a9
        . exact Or.inl (Or.inr (Or.inl f))
        . rcases e i with hi0 | hi1 | q
          . left;rw [hi0,Nat.zero_or];exact e j
          . rw [hi1,Nat.or_comm,Cg (hi j)] at f;exact absurd rfl f
          . rcases e j with hj0 | hj1 | p
            . left;rw [hj0,Nat.or_zero];exact e i
            . rw [hj1,Cg (hi i)] at f;exact absurd rfl f
            . by_cases he:f2 J i=f2 J j
              . left;rw [he,Nat.or_self];exact e j
              . exact Or.inr (Or.inl ⟨_,q,_,p,he,Finset.mem_filter.mpr ⟨by simp,k,f⟩⟩)
    . intro r;exact ⟨fun _=>by simp [u3,GateOp.eval],fun hr=>by simp [hi i r hr,hi j r hr]⟩
  . refine ⟨a9^^^f2 J i,?_,w3 hl hN _ _ ?_⟩
    . rcases e i with h0 | h1 | l
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases k:a9^^^f2 J i=0
        . exact Or.inl (Or.inl k)
        . by_cases f:a9^^^f2 J i=a9
          . exact Or.inl (Or.inr (Or.inl f))
          . exact Or.inr (Or.inr ⟨rfl,f2 J i,l,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,k,f⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,u3,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,n r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def F5 (gs:List Gate) (J:List (List Bool)):List (List Bool) :=
 gs.foldl (fun J g=>J.map (fun w=>step w g)) J
theorem Ts (gs:List Gate) :
  ∀ J,F5 gs J=J.map (fun w=>gs.foldl step w):=by
 induction gs with
 | nil=>intro J;simp [F5]
 | cons g gs ih=>intro J;show F5 gs (J.map (fun w=>step w g))=_;rw [ih,List.map_map];rfl
theorem Tt (tgt:ℕ) (gs:List Gate) (hg:∀ g ∈ gs,S6 g)
  (n:tgt≠0) (m:tgt≠a9) :
  ∀ (L:ℕ) (J:List (List Bool)) (av:Finset ℕ),(∀ w ∈ J,w.length=L)->J.length=i3 ->
   (∀ i,j0 a9 av (f2 J i))->∀ o,f2 (F5 gs J) o=tgt ->
   j3 (e3 a9) (e9 a9) tgt gs.length (u5 gs) av:=by
 induction gs with
 | nil =>
  intro L J av _ _ e o ho;rcases (ho ▸ e o) with h0 | h1 | hmem
  . exact absurd h0 n
  . exact absurd h1 m
  . exact hmem
 | cons g gs ih =>
  intro L J av hl hN e o ho;obtain ⟨z,hz,h⟩:=Tn hl hN av e g (hg g (by simp))
  have hl':∀ w ∈ J.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,l,rfl⟩:=List.mem_map.mp hw;simp [step,hl w0 l]
  have hN':(J.map (fun w=>step w g)).length=i3:=by simp [hN]
  have f:u5 gs <= u5 (g::gs):=by
   unfold u5;rw [List.filter_cons];split_ifs <;> simp
  rw [List.length_cons];rcases hz with hin | ⟨a,ha,b,hb,p,hz⟩ | ⟨k,a,ha,hz⟩
  . have hinv':∀ i,j0 a9 av (f2 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [h];exact hin
     . rw [S5 hl g hi];exact e i
    exact Or.inl (A0 (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ av hl' hN' hinv' o ho) f)
  . have hinv':∀ i,j0 a9 (insert z av) (f2 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [h];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [S5 hl g hi];rcases e i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inl ⟨a,ha,b,hb,p,z,hz,
     A0 (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) f⟩)
  . have hinv':∀ i,j0 a9 (insert z av) (f2 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [h];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [S5 hl g hi];rcases e i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    have hnc_succ:u5 (g::gs)=u5 gs+1:=by
     unfold u5;rw [List.filter_cons,if_pos (by simp [Ci,k])];simp
    have j:u5 (g::gs) - 1=u5 gs:=by omega
    exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,
     j.symm ▸ ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma We:w7.length=i3:=by decide +kernel
lemma Ch:∀ w ∈ w7,w.length=12:=by decide +kernel
lemma Bk:h9≠0/\h9≠a9/\h9&&&a9=h9:=by decide +kernel
lemma Uj:(List.range 12).all (fun i =>
 let x:=f2 w7 i
 beq x 0||beq x a9||(Y.map (fun u=>land u a9)).contains x)=true:=by decide +kernel
def J2 (i j w:Nat):Nat :=
 I1 (Nat.pow 2 i) fun pi=>I1 (Nat.pow 2 j) fun pj =>
  Bool.rec (motive:=fun _=>Nat) (xor w (lor pi pj)) w (Bool.beq (beq (land w pi) 0) (beq (land w pj) 0))
lemma q1x (i j w:Nat):J2 i j w=if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j)):=by
 unfold J2;rw [z3,z3,L1,L1];cases w.testBit i <;> cases w.testBit j <;> rfl
theorem Rv (i j w k:Nat) :
  (J2 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 rw [q1x]
 by_cases eqij:i=j
 . subst j;simp
 by_cases ki:k=i
 . subst k;simp only [Equiv.swap_apply_left]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [if_pos h] using h
   . simp only [if_neg h,Nat.testBit_xor,aq,Nat.testBit_two_pow_self,ak]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 by_cases kj:k=j
 . subst k;simp only [Equiv.swap_apply_right]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [if_pos h] using h.symm
   . simp only [if_neg h,Nat.testBit_xor,aq,
      Nat.testBit_two_pow_self,Bool.or_true]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 . rw [Equiv.swap_apply_of_ne_of_ne ki kj]
   split
   . rfl
   . simp [Nat.testBit_xor,aq,Nat.testBit_two_pow_of_ne (Ne.symm ki),
      Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def k5:List (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>J2 i j (k5 xs w)
def Q9:List (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (Q9 xs)
theorem E5 (xs:List (Nat×Nat)) (w k:Nat) :
  (k5 xs w).testBit k=w.testBit (Q9 xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩;exact (Rv i j _ k).trans (ih _)
theorem Rt (xs:List (Nat×Nat)):Function.Injective (k5 xs):=by
 intro x y eq;apply ar;intro k;obtain ⟨j,rfl⟩:=(Q9 xs).surjective k;simpa only [E5] using congrArg (fun z:Nat=>z.testBit j) eq
theorem Rs (xs:List (Nat×Nat)) (a b:Nat) :
  k5 xs (a&&&b)=k5 xs a&&&k5 xs b:=by
 apply ar;intro j;simp only [E5,ap]
theorem Sb (xs:List (Nat×Nat)) (a b:Nat) :
  k5 xs (a|||b)=k5 xs a|||k5 xs b:=by
 apply ar;intro j;simp only [E5,aq]
theorem Ru (xs:List (Nat×Nat)) (a b:Nat) :
  k5 xs (a^^^b)=k5 xs a^^^k5 xs b:=by
 apply ar;intro j;simp only [E5,Nat.testBit_xor]
theorem Rm (xs:List (Nat×Nat)):k5 xs 0=0:=by
 apply ar;intro j;simp [E5]
theorem Ap (xs:List (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:Finset Nat) :
  j3 (e3 m) (e9 m) g k nu s ->
  j3 (e3 (k5 xs m)) (e9 (k5 xs m))
   (k5 xs g) k nu (s.image (k5 xs)):=by
 let f:=k5 xs;have fi:Function.Injective f:=Rt xs;have z0:f 0=0:=Rm xs
 have proper {x:Nat} (hn:x≠0/\x≠m):f x≠0/\f x≠f m :=
  ⟨fun eq=>hn.1 (fi (eq.trans z0.symm)),fun eq=>hn.2 (fi eq)⟩
 induction k generalizing nu s with
 | zero =>
  intro h;exact Finset.mem_image_of_mem f h
 | succ k ih =>
  rintro (skip | ⟨a,ha,b,hb,ne,z,hz,i⟩ | ⟨j,a,ha,z,hz,i⟩)
  . exact Or.inl (ih nu s skip)
  . obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
    refine Or.inr (Or.inl ⟨f a,Finset.mem_image_of_mem f ha,f b,Finset.mem_image_of_mem f hb,
     fun e=>ne (fi e),f z,Finset.mem_filter.mpr ⟨?_,proper pr⟩,?_⟩)
    . rcases Finset.mem_insert.mp member with rfl | h
      . exact Finset.mem_insert.mpr (Or.inl (Rs xs a b))
      . rcases Finset.mem_singleton.mp h with rfl;exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Sb xs a b)))
    . simpa only [Finset.image_insert] using ih nu _ i
  . obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
    refine Or.inr (Or.inr ⟨j,f a,Finset.mem_image_of_mem f ha,f z,Finset.mem_filter.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases Finset.mem_singleton.mp member with rfl;exact Finset.mem_singleton.mpr (Ru xs m a)
    . simpa only [Finset.image_insert] using ih (nu - 1) _ i
def j8 (M:ℕ) (A:List ℕ):Finset ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def O (M:ℕ) (A:List ℕ) (k:ℕ):Prop :=
 ¬ j3 (e3 M) (e9 M) (h9&&&M) k 1 (j8 M A)
def y7:List ℕ->ℕ->List ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::y7 xs (am/2) else y7 xs (am/2)
def B (am:ℕ):List ℕ:=y7 Y am
theorem Bc {M k:ℕ} (h:O M Y k):b9 M k:=h
theorem J1 (L:List ℕ):∀ (am a:ℕ),a ∈ y7 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp [y7] at ha
 | cons x xs ih =>
  intro am a ha;simp only [y7] at ha
  split_ifs at ha
  . rcases List.mem_cons.mp ha with rfl | h'
    . exact List.mem_cons.mpr (Or.inl rfl)
    . exact List.mem_cons.mpr (Or.inr (ih _ _ h'))
  . exact List.mem_cons.mpr (Or.inr (ih _ _ ha))
def N (M:ℕ) (A:List ℕ) (K:ℕ) (req:List ℕ):Prop :=
 ∀ (zs:List ℕ) (S:Finset ℕ),zs.length <= K->S ⊆ j8 M A->(∀ r ∈ req,r&&&M ∈ S) ->
  ¬ l8 (e3 M) (e9 M) (h9&&&M) 1 0 zs S
theorem P0 {M K:ℕ} {A:List ℕ} (h:N M A K []) :
  O M A K:=by
 intro hb;obtain ⟨zs,f,S,hS,e⟩:=Sa hb;exact h zs S f hS (fun _ hr=>nomatch hr) e
def F7 (M:ℕ) (req:List ℕ) (l:List J):Bool :=
 req.all (fun r=>(l.map J.tt).contains (land r M))
def i8 (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ):List J :=
 let pairs:=t0 M target (List.range i3)
 let raw:=(A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)
 (r9 raw []).map (D7 pairs lanes)
def v6 (M target f m60 h i K:ℕ) (lanes:List (ℕ×ℕ)) (e:List J)
  (A:List ℕ):Bool :=
 let pairs:=t0 M target (List.range i3)
 beq (land M a9) M &&
 beq target (land h9 M)&&!beq target 0&&!beq target M &&
 beq f (xor M target) &&
 beq m60 (2^pairs.length - 1) &&
 beq h (g1 lanes.length) &&
 beq i (k3 K lanes) &&
 ble K 15 &&
 lanes.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land h9 p.1) 0&&!beq (land h9 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K)) &&
 decide (e.map J.tt).Nodup &&
 e.all (C3 M pairs lanes) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map J.tt).contains y) &&
 e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
def a1 (M target e m60 f h K:ℕ) (lanes:List (ℕ×ℕ)):Bool :=
 let pairs:=t0 M target (List.range i3)
 beq (land M a9) M &&
 beq target (land h9 M)&&!beq target 0&&!beq target M &&
 beq e (xor M target) &&
 beq m60 (2^pairs.length - 1) &&
 beq f (g1 lanes.length) &&
 beq h (k3 K lanes) &&
 ble K 15 &&
 lanes.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land h9 p.1) 0&&!beq (land h9 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
theorem Sg (M target f m60 h i K:ℕ) (lanes:List (ℕ×ℕ)) (e:List J)
  (A:List ℕ) :
  v6 M target f m60 h i K lanes e A =
   (a1 M target f m60 h i K lanes &&
   decide (e.map J.tt).Nodup &&
   e.all (C3 M (t0 M target (List.range i3)) lanes) &&
   A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map J.tt).contains y) &&
   e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)):=rfl
theorem Bs:∀ (xs acc:List ℕ) (y:ℕ),y ∈ r9 xs acc<->y ∈ xs\/y ∈ acc:=by
 intro xs
 induction xs with
 | nil=>intro acc y;simp [r9]
 | cons x xs ih =>
  intro acc y
  by_cases hc:acc.contains x=true
  . have hx:x ∈ acc:=List.contains_iff_mem.mp hc;rw [r9,if_pos hc,ih,List.mem_cons];constructor
    . rintro (h | h)
      . exact Or.inl (Or.inr h)
      . exact Or.inr h
    . rintro ((rfl | h) | h)
      . exact Or.inr hx
      . exact Or.inl h
      . exact Or.inr h
  . rw [r9,if_neg hc,ih,List.mem_cons,List.mem_cons]
    tauto
theorem Sh:∀ (xs acc:List ℕ),acc.Nodup->(r9 xs acc).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro acc h;rw [r9];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro acc h
  by_cases hc:acc.contains x=true
  . rw [r9,if_pos hc];exact ih acc h
  . rw [r9,if_neg hc];exact ih _ (List.nodup_cons.mpr ⟨fun hx=>hc (List.contains_iff_mem.mpr hx),h⟩)
theorem Wn (pairs lanes:List (ℕ×ℕ)) (w:ℕ):(D7 pairs lanes w).tt=w:=rfl
theorem Tp (pairs lanes:List (ℕ×ℕ)) :
  ∀ L:List ℕ,(L.map (D7 pairs lanes)).map J.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only [List.map_cons,ih,Wn]
theorem Ca (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ) :
  (i8 M target lanes A).map J.tt =
   r9 ((A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)) [] :=
 Tp _ _ _
theorem Tm {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {y:ℕ} (hy:land y M=y)
  (h0:beq y 0=false) (h1:beq y M=false) :
  C3 M pairs lanes (D7 pairs lanes y)=true:=by
 unfold C3 D7;simp only [hy,h0,h1,ah,Nat.beq_refl,an]
theorem By {M target:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {w:J}
  (hw:w ∈ i8 M target lanes A) :
  ∃ x ∈ A,w=D7 (t0 M target (List.range i3)) lanes (land x M) /\
   beq (land x M) 0=false/\beq (land x M) M=false:=by
 simp only [i8,List.mem_map] at hw;obtain ⟨y,hy,rfl⟩:=hw;have h:=(Bs _ [] y).mp hy
 simp only [List.not_mem_nil,or_false,List.mem_filter,List.mem_map,af,
  Bool.not_eq_true'] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h;exact ⟨x,hx,rfl,h0,h1⟩
theorem Q7 {M target e m60 f i K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (h:a1 M target e m60 f i K lanes=true) :
  v6 M target e m60 f i K lanes (i8 M target lanes A) A=true:=by
 rw [Sg,h,ai];simp only [af,decide_eq_true_eq,List.all_eq_true];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw [Ca];exact Sh _ _ List.nodup_nil
 . intro w hw;obtain ⟨x,_,rfl,h0,h1⟩:=By hw;exact Tm (by rw [i2,i2,Nat.and_assoc,Nat.and_self]) h0 h1
 . intro x hx
   show (beq (land x M) 0||beq (land x M) M ||
    ((i8 M target lanes A).map J.tt).contains (land x M))=true
   rw [Ca]
   cases h0:beq (land x M) 0
   . cases h1:beq (land x M) M
     . simp only [al];apply List.contains_iff_mem.mpr;apply (Bs _ _ _).mpr;left;simp only [List.mem_filter,List.mem_map,af,Bool.not_eq_true'];exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw;obtain ⟨x,hx,rfl,_,_⟩:=By hw;exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
theorem E {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=Tx ha hl
theorem Br {M target xc m60 j k K:ℕ} {lanes:List (ℕ×ℕ)} {v:List J}
  {A req:List ℕ}
  (zp:v6 M target xc m60 j k K lanes v A=true)
  (hL:∀ p ∈ lanes,O p.1 A (p.2 - 1))
  (zz:∀ l ∈ v.sublists.filter (fun l=>F7 M req l&&u9 m60 j k K l),
   ∀ zs:List ℕ,zs.length <= K->¬ l8 (e3 M) (e9 M) target 1 0 zs (l.map J.tt).toFinset) :
  N M A K req:=by
 unfold v6 at zp
 simp only [af,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,i2,q8,
  decide_eq_true_eq,List.all_eq_true,ad,List.contains_iff_mem] at zp
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zf,i⟩,xg⟩,xf⟩,hngoal⟩,xb⟩,zw⟩,zx⟩,hK15⟩,zg⟩,
  zi⟩,zh⟩,zd⟩,zc⟩:=zp
 have ya:target≠0:=fun he=>by simp [he] at xg
 have xz:target≠M:=fun he=>by simp [he] at xf
 let pairs:=t0 M target (List.range i3)
 have s:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=R2 M target (List.range i3)
 have z:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ j3 (e3 p.1) (e9 p.1) (target&&&p.1) (p.2 - 1) 1 (j8 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨ze,xo⟩,xn⟩,xi⟩,_⟩:=zg p hp
  have z0:target&&&p.1=h9&&&p.1:=by
   rw [i,Nat.and_assoc,Nat.and_comm M p.1,ze]
  refine ⟨ze,?_,?_,xi,?_⟩
  . rw [z0];intro he;simp [he] at xo
  . rw [z0];intro he;simp [he] at xn
  . rw [z0];exact hL p hp
 have t:∀ p ∈ lanes,1 <= p.2/\p.2 <= 16+K:=by
  intro p hp;have hc:=zg p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S o zy xp xa;rw [<- i] at xa;let l:=v.filter (fun w=>decide (w.tt ∈ S));have zu:l ∈ v.sublists:=List.mem_sublists.mpr List.filter_sublist
 have z1:(l.map J.tt).Nodup:=by
  have xh:(l.map J.tt).Sublist (v.map J.tt):=List.Sublist.map J.tt List.filter_sublist;exact zi.sublist xh
 have f:∀ w ∈ l,d0 M pairs lanes w:=fun w hw =>
  J7 (zh w (List.mem_filter.mp hw).1)
 have zo:(l.map J.tt).toFinset=S:=by
  ext x;simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,xx⟩,rfl⟩;exact xx
  . intro xm;have zj:=zy xm;simp only [j8,Finset.mem_filter,List.mem_toFinset,List.mem_map] at zj;rcases zj with ⟨⟨u,zb,rfl⟩,xv,xu⟩;rcases zd u zb with (h0 | h1) | m
    . exact absurd h0 xv
    . exact absurd h1 xu
    . obtain ⟨w,xd,zk⟩:=List.mem_map.mp m;exact ⟨w,⟨xd,zk.symm ▸ xm⟩,zk⟩
 have hpor':l8 (e3 M) (e9 M) target 1 0 zs (l.map J.tt).toFinset:=zo ▸ xa;have htr':=m7 hpor'
 have zq:l.length <= K+1:=by
  have:=m8 htr';rw [List.toFinset_card_of_nodup z1,List.length_map] at this;omega
 have xl:=I7 K lanes (by omega)
  (fun p hp=>⟨(t p hp).1,by have:=(t p hp).2;omega⟩)
 have zm:=F3 f (by omega)
 have z2:=k6 lanes.length (k3 K lanes) (e6 l) xl.1 zm.1 (fun idx e=>by
  have m:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=t _ m;rw [xl.2 idx e,(zm.2 idx e).1];have:=(zm.2 idx e).2;omega)
 have zv:q0 (fun M'=>j8 M' A) lanes K 1 (k - e6 l) l:=by
  rw [zx];refine ⟨z2.1,fun idx e=>?_⟩
  have m:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have yi:=z _ m;have hlb:=t _ m;rw [z2.2 idx e,xl.2 idx e,(zm.2 idx e).1];have hsl:=(zm.2 idx e).2;refine ⟨by omega,0,0,j8 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩;intro w hw;have zl:w ∈ v:=(List.mem_filter.mp hw).1;obtain ⟨u,zb,xe⟩:=List.mem_map.mp (zc w zl)
  have xw:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [<- xe,Nat.and_assoc,Nat.and_comm M _,yi.1]
  rw [xw]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact Or.inl h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,zb,rfl⟩),h0,h1⟩))
 have xk:(k - e6 l)&&&j=j:=by
  rw [zw];exact E6 (avM_fn:=fun M'=>j8 M' A) z z1 f zv htr' o
 have yh:l.isEmpty=false:=by
  cases hl:l
  . exfalso;have h1:=B4 s f htr';rw [hl,y6] at h1
    have zt:0 < pairs.length:=by
     have xr:∃ b < i3,M.testBit b=true/\target.testBit b=true:=by
      by_contra za;push Not at za
      apply ya;apply ar;intro b;rw [Nat.zero_testBit]
      by_cases hb':b < i3
      . by_cases y:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (za b hb' y)
        . have xj:M.testBit b=false:=Bool.eq_false_iff.mpr y;rw [i,ap,xj,Bool.and_false]
      . have y:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zf;rw [ap,y1] at this;simp [hb'] at this;exact this
        rw [i,ap,y,Bool.and_false]
     have xs:∃ b < i3,M.testBit b=true/\target.testBit b=false:=by
      by_contra za;push Not at za
      apply xz;apply ar;intro b
      by_cases hb':b < i3
      . by_cases y:M.testBit b=true
        . have xy:target.testBit b=true:=by
           cases h:target.testBit b
           . exact absurd h (za b hb' y)
           . rfl
          rw [xy,y]
        . have xj:M.testBit b=false:=Bool.eq_false_iff.mpr y;rw [i,ap,xj,Bool.and_false]
      . have y:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zf;rw [ap,y1] at this;simp [hb'] at this;exact this
        rw [i,ap,y,Bool.and_false]
     obtain ⟨p,xi,yf,ye⟩:=xr;obtain ⟨q,yd,yc,yb⟩:=xs
     have m:(p,q) ∈ pairs:=by
      simp only [pairs,Q2,F2,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       af,Bool.not_eq_true']
      exact ⟨p,⟨xi,yf,ye⟩,q,⟨yd,yc,yb⟩,rfl⟩
     exact List.length_pos_of_mem m
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt zt) (by decide);omega
  . rfl
 have yg:u9 m60 j k K l=true:=by
  unfold u9;simp only [yh,ah,ai,af,Nat.ble_eq,Nat.beq_eq,i2];refine ⟨⟨⟨zq,xk⟩,?_⟩,?_⟩
  . rw [xb]
    cases xt:beq l.length (K+1)
    . simp only [ah];exact B4 s f htr'
    . simp only [ag];exact z9 s z1 f htr' o (Nat.beq_eq.mp xt)
  . split_ifs with h
    . rw [xb];exact P5 s z1 f htr' o h
    . rfl
 have zr:F7 M req l=true:=by
  simp only [F7,List.all_eq_true,i2,List.contains_iff_mem];intro r hr;have xq:=xp r hr;rw [<- zo] at xq;exact List.mem_toFinset.mp xq
 have zn:l ∈ v.sublists.filter (fun l=>F7 M req l&&u9 m60 j k K l) :=
  List.mem_filter.mpr ⟨zu,by simp [zr,yg]⟩
 exact zz l zn zs o hpor'
theorem Rb {K m:ℕ}
  (e:Y.all (fun x=>(land x a9==x)&&(x != 0)&&(x != a9))=true)
  (h:N a9 (B m) K (B m)) (zs:List ℕ) (hk:zs.length <= K) :
  ¬ l8 (e3 a9) (e9 a9) h9 1 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ B m):x&&&a9=x/\x≠0/\x≠a9:=by
  have hp:=List.all_eq_true.mp e x (J1 Y m x hx);simpa [af,i2,and_assoc] using hp
 have ht:h9&&&a9=h9:=Bk.2.2;rw [<- ht];apply h zs (B m).toFinset hk
 . intro x hx;have hm:=List.mem_toFinset.mp hx;have hp:=valid hm;exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx;rw [(valid hx).1];exact List.mem_toFinset.mpr hx
def K4 (M:ℕ) (A:List ℕ):List ℕ :=
 (A.map (fun a=>land a M)).filter (fun y=>!beq y 0&&!beq y M)
lemma Aj {M:ℕ} {A:List ℕ} {x:ℕ} :
  x ∈ K4 M A<->x ∈ j8 M A:=by
 simp only [K4,j8,List.mem_filter,List.mem_map,Finset.mem_filter,List.mem_toFinset,
  af,Bool.not_eq_true',Nat.beq_eq,i2]
 constructor
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩
   exact ⟨⟨a,ha,rfl⟩,fun h=>by simp [h] at h0,fun h=>by simp [h] at h1⟩
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩
   exact ⟨⟨a,ha,rfl⟩,Bool.eq_false_iff.mpr (fun h=>h0 (Nat.beq_eq.mp h)),Bool.eq_false_iff.mpr (fun h=>h1 (Nat.beq_eq.mp h))⟩
def V (n:ℕ):List (ℕ×ℕ) :=
 if h:n=0 then [] else (n % 64,(n/64) % 64)::V (n/4096)
def U (xs:List (ℕ×ℕ)) (M M':ℕ) (A A':List ℕ):Bool :=
 beq (k5 xs M) M' &&
 beq (k5 xs (land h9 M)) (land h9 M') &&
 (K4 M A).all (fun x=>(K4 M' A').contains (k5 xs x))
theorem X {xs:List (ℕ×ℕ)} {M M' k:ℕ} {A A':List ℕ}
  (e:U xs M M' A A'=true)
  (h:O M' A' k):O M A k:=by
 unfold U at e;simp only [af,Nat.beq_eq,i2,List.all_eq_true,List.contains_iff_mem] at e;obtain ⟨⟨hM,hT⟩,f⟩:=e;intro hb;have hb':=Ap xs M (h9&&&M) k 1 (j8 M A) hb;rw [hM,hT] at hb';apply h;apply B6 hb';intro y hy;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy;exact Aj.mp (f x (Aj.mpr hx))
lemma Q5:∀ (xs:List ℕ) (m:ℕ),xs.Nodup->(y7 xs m).Nodup
 | [],_,_=>List.nodup_nil
 | x::xs,m,e=>by
  rw [List.nodup_cons] at e
  unfold y7
  split_ifs
  . rw [List.nodup_cons]
    exact ⟨fun f=>e.1 (J1 xs (m/2) x f),Q5 xs (m/2) e.2⟩
  . exact Q5 xs (m/2) e.2
def f3 (M_sub K_sub K:ℕ) (A:List ℕ):Bool :=
 beq (land M_sub a9) M_sub &&
 !beq (land h9 M_sub) 0 &&
 !beq (land h9 M_sub) M_sub &&
 ble K ((A.filter (fun u=>e8 M_sub u)).length+K_sub)
theorem f9 {M_sub K_sub K m:ℕ}
  (r:Y.all (fun x=>(land x a9==x)&&(x != 0)&&(x != a9))=true)
  (za:Y.Nodup)
  (e:f3 M_sub K_sub K (B m)=true)
  (hL:O M_sub (B m) K_sub) :
  N a9 (B m) K (B m):=by
 unfold f3 at e;simp only [af,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,i2] at e;obtain ⟨⟨⟨l,q⟩,p⟩,hlen_ge⟩:=e;have z2:h9&&&M_sub≠0:=fun h=>by simp [h] at q
 have z1:h9&&&M_sub≠M_sub:=fun h=>by simp [h] at p
 have ht:h9&&&a9=h9:=Bk.2.2
 have valid {x:ℕ} (hx:x ∈ B m):x&&&a9=x/\x≠0/\x≠a9:=by
  have hp:=List.all_eq_true.mp r x (J1 Y m x hx);simpa [af,i2,and_assoc] using hp
 intro zs S hzs_le k y n;rw [ht] at n
 have v:S=(B m).toFinset:=by
  ext x;constructor
  . intro hx;have z:=k hx;simp only [j8,Finset.mem_filter,List.mem_toFinset,List.mem_map] at z;rcases z with ⟨⟨u,hu,rfl⟩,_,_⟩;rw [(valid hu).1];exact List.mem_toFinset.mpr hu
  . intro hx;have hu:=List.mem_toFinset.mp hx;have hr:=y x hu
    rwa [(valid hu).1] at hr
 subst v;have z0:=m7 n
 have j:∀ t ∈ (B m).toFinset,j0 M_sub (j8 M_sub (B m)) (t&&&M_sub):=by
  intro t o;have hu:=List.mem_toFinset.mp o
  by_cases h0:t&&&M_sub=0
  . exact Or.inl h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,hu,rfl⟩),h0,h1⟩))
 obtain ⟨mc,hmc_le,zb⟩:=Ak l z2 z1 zs 1 (B m).toFinset (j8 M_sub (B m)) z0 j;have s:(B m).Nodup:=Q5 Y m za
 have i:((B m).toFinset.filter (fun w=>e8 M_sub w=true)) =
   ((B m).filter (fun w=>e8 M_sub w)).toFinset:=by
  ext x;simp
 have hflt_card:((B m).toFinset.filter (fun w=>e8 M_sub w=true)).card =
   ((B m).filter (fun w=>e8 M_sub w)).length:=by
  rw [i,List.toFinset_card_of_nodup (s.filter _)]
 have f:mc <= K_sub:=by omega
 exact hL (J3 zb f (le_refl 1))
def B7 (m60 e K:ℕ) (req:List ℕ) (M:ℕ) :
  List J->List ℕ->ℕ->ℕ->ℕ->List J->List g6
 | [],_,len,pz,cut1,acc =>
   Bool.rec (motive:=fun _=>List g6) []
    (let l:=acc.reverse
     Bool.rec (motive:=fun _=>List g6) [] [⟨0,pz,l⟩]
      (Bool.rec (motive:=fun _=>Bool)
       (Bool.rec (motive:=fun _=>Bool) true (q2 m60 l) (beq len K))
       (beq (b8 false l) m60)
       (beq len (K+1))))
    (!acc.isEmpty&&beq cut1 m60)
 | w::ws,sufs,len,pz,cut1,acc =>
   List.rec (motive:=fun _=>List g6) []
    (fun suf sufsTl _ =>
     let om :=
      Bool.rec (motive:=fun _=>List g6)
       (Bool.rec (motive:=fun _=>List g6) []
        (B7 m60 e K req M ws sufsTl len pz cut1 acc)
        (beq (lor cut1 suf) m60))
       []
       (req.any (fun r=>beq (land r M) w.tt))
     let incl :=
      Bool.rec (motive:=fun _=>List g6) []
       (I1 (Nat.sub pz w.c) fun pz' =>
        Bool.rec (motive:=fun _=>List g6) []
         (I1 (lor cut1 w.s1) fun cut1' =>
          Bool.rec (motive:=fun _=>List g6) []
           (B7 m60 e K req M ws sufsTl (Nat.succ len) pz' cut1' (w::acc))
           (beq (lor cut1' suf) m60))
         (beq (land pz' e) e))
       (ble (Nat.succ len) (K+1))
     om++incl)
    sufs
def m4 (m60 f h K:ℕ) (req:List ℕ) (M:ℕ) (e:List J):List g6 :=
 B7 m60 f K req M e (C6 true e) 0 h 0 []
lemma Tk (l1 l2:List J):e6 (l1++l2)=e6 l1+e6 l2:=by
 induction l1 with
 | nil=>simp [e6]
 | cons w ws ih=>change w.c+e6 (ws++l2)=(w.c+e6 ws)+e6 l2;omega
lemma Tu {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:d0 M pairs lanes w) (r:ℕ) (hr:pairs.length <= r):w.s1.testBit r=false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,p7,p6];have hn:¬ r < pairs.length:=by omega
 simp [hn]
lemma P2 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {d:Bool}
  {ws:List J} (e:∀ w ∈ ws,d0 M pairs lanes w) (r:ℕ) (hr:pairs.length <= r) :
  (b8 d ws).testBit r=false:=by
 rw [k7];simp only [List.any_eq_false];intro w hw;have h1:=Tu (e w hw) r hr
 cases d
 . change ¬ (w.s0.testBit r=true);rw [(e w hw).hs0,ap,h1,Bool.and_false];decide
 . change ¬ (w.s1.testBit r=true);rw [h1];decide
lemma An {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List J} (f:∀ w ∈ ws,d0 M pairs lanes w) (h:b8 false ws=2^pairs.length - 1) :
  b8 true ws=2^pairs.length - 1:=by
 apply ar;intro r
 by_cases hr:r < pairs.length
 . have hm:(2^pairs.length - 1).testBit r=true:=by rw [au];simpa using hr
   rw [hm];have hf:=congrArg (fun x=>x.testBit r) h;rw [hm,k7,List.any_eq_true] at hf;obtain ⟨w,hw,e⟩:=hf;rw [k7,List.any_eq_true];refine ⟨w,hw,?_⟩;change w.s0.testBit r=true at e;rw [(f w hw).hs0,ap,af] at e;exact e.2
 . have i:pairs.length <= r:=by omega
   rw [P2 f r i,au];simp [hr]
lemma Ah {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {l1 l2 ws:List J} (i:l2.Sublist ws)
  (h:∀ w ∈ l1,d0 M pairs lanes w) (f:∀ w ∈ ws,d0 M pairs lanes w)
  (e:b8 true (l1++l2)=2^pairs.length - 1) :
  lor (b8 true l1) (b8 true ws)=2^pairs.length - 1:=by
 apply ar;intro r;change ((b8 true l1)|||(b8 true ws)).testBit r=_;rw [aq]
 by_cases hr:r < pairs.length
 . have hm:(2^pairs.length - 1).testBit r=true:=by rw [au];simpa using hr
   rw [hm];have hf:=congrArg (fun x=>x.testBit r) e;rw [hm,y0,aq,ad] at hf;rcases hf with h1 | h2
   . rw [h1,ak]
   . rw [k7,List.any_eq_true] at h2;obtain ⟨w,hw,l⟩:=h2
     have k:(b8 true ws).testBit r=true:=by
      rw [k7,List.any_eq_true];exact ⟨w,i.subset hw,l⟩
     rw [k,Bool.or_true]
 . have j:pairs.length <= r:=by omega
   rw [P2 h r j,P2 f r j,au];simp [hr]
lemma Rj {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hK15:K <= 15) (h:∀ p ∈ lanes,1 <= p.2/\p.2 <= 16+K)
  {p q:List J} (l:∀ w ∈ p,d0 M pairs lanes w) (n:∀ w ∈ q,d0 M pairs lanes w)
  (s:(p++q).length <= K+1)
  (hg:(k3 K lanes - e6 (p++q))&&&g1 lanes.length=g1 lanes.length) :
  (k3 K lanes - e6 p)&&&g1 lanes.length=g1 lanes.length:=by
 have t:=I7 K lanes (by omega)
  (fun r hr=>⟨(h r hr).1,by have:=(h r hr).2;omega⟩)
 have m:∀ w ∈ p++q,d0 M pairs lanes w:=fun w hw=>by
  rcases List.mem_append.mp hw with hp | hq
  . exact l w hp
  . exact n w hq
 have f:=F3 m (by omega);have j:=F3 l (by simp at s;omega)
 have i:=k6 lanes.length (k3 K lanes) (e6 (p++q)) t.1 f.1 (fun idx e=>by
  have o:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=h _ o;rw [t.2 idx e,(f.2 idx e).1];have:=(f.2 idx e).2;omega)
 have k:=k6 lanes.length (k3 K lanes) (e6 p) t.1 j.1 (fun idx e=>by
  have o:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=h _ o;rw [t.2 idx e,(j.2 idx e).1];have:=(j.2 idx e).2;simp at s;omega)
 rw [x6 lanes.length _ i.1] at hg;rw [x6 lanes.length _ k.1];intro idx e;have h1:=hg idx e;rw [i.2 idx e,(f.2 idx e).1] at h1;rw [k.2 idx e,(j.2 idx e).1]
 have hle_sl:g2 p idx <= g2 (p++q) idx:=by
  clear h1 i k f j t hg m l n s
  induction p with
  | nil=>simp [g2]
  | cons w ws ih=>simp only [List.cons_append,g2];exact Nat.add_le_add_left ih _
 omega
lemma Ai {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {req:List ℕ}
  (zt:K <= 15) (zi:∀ p ∈ lanes,1 <= p.2/\p.2 <= 16+K) :
  ∀ (ws acc l2:List J),
   l2.Sublist ws ->
   ((acc.reverse++ws).map J.tt).Nodup ->
   (∀ w ∈ acc.reverse++ws,d0 M pairs lanes w) ->
   F7 M req (acc.reverse++l2)=true ->
   u9 (2^pairs.length - 1) (g1 lanes.length) (k3 K lanes) K (acc.reverse++l2)=true ->
   (⟨0,k3 K lanes - e6 (acc.reverse++l2),acc.reverse++l2⟩:g6) ∈
    B7 (2^pairs.length - 1) (g1 lanes.length) K req M ws (C6 true ws)
     acc.length (k3 K lanes - e6 acc.reverse) (b8 true acc.reverse) acc:=by
 intro ws;induction ws with
 | nil =>
  intro acc l2 t _ o _ q
  cases t
  simp only [List.append_nil] at o q ⊢;unfold u9 at q;simp only [af,Bool.not_eq_true',Nat.ble_eq,Nat.beq_eq,i2] at q;obtain ⟨⟨⟨⟨zv,hlen⟩,hgd⟩,hnc⟩,zr⟩:=q
  have z2:(!acc.isEmpty)=true:=by
   cases acc with
   | nil=>simp at zv
   | cons _ _=>rfl
  have zp:b8 true acc.reverse=2^pairs.length - 1:=by
   cases e:acc.length.beq (K+1)
   . simp [e] at hnc;exact hnc
   . simp [e] at hnc;exact An o hnc
  unfold B7
  have zh:(!acc.isEmpty&&beq (b8 true acc.reverse) (2^pairs.length - 1))=true:=by
   simp [z2,zp]
  have zg:Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) true (q2 (2^pairs.length - 1) acc.reverse) (beq acc.length K))
    (beq (b8 false acc.reverse) (2^pairs.length - 1))
    (beq acc.length (K+1))=true:=by
   cases h1:acc.length.beq (K+1)
   . simp only [d6,ac,↓reduceIte]
     cases h2:acc.length.beq K
     . rfl
     . simp only [d6,↓reduceIte];have zs:acc.length=K:=Nat.beq_eq.mp h2;simp [zs] at zr;exact zr
   . simp only [d6,↓reduceIte];simp [h1] at hnc;exact Nat.beq_eq.mpr hnc
  rw [zh]
  change (⟨0,k3 K lanes - e6 acc.reverse,acc.reverse⟩:g6) ∈
   Bool.rec (motive:=fun _=>List g6) [] [⟨0,k3 K lanes - e6 acc.reverse,acc.reverse⟩]
    (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) true (q2 (2^pairs.length - 1) acc.reverse) (beq acc.length K))
     (beq (b8 false acc.reverse) (2^pairs.length - 1))
     (beq acc.length (K+1)))
  rw [zg];exact List.mem_singleton_self _
 | cons w ws ih =>
  intro acc l2 t zf o z1 q;have h:∀ x ∈ acc.reverse,d0 M pairs lanes x:=fun x hx=>o x (List.mem_append_left _ hx);have zk:d0 M pairs lanes w:=o w (List.mem_append_right _ (List.mem_cons_self));have j:∀ x ∈ ws,d0 M pairs lanes x:=fun x hx=>o x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
  have zl:∀ x ∈ acc.reverse++l2,d0 M pairs lanes x:=fun x hx=>by
   rcases List.mem_append.mp hx with ha | hl
   . exact h x ha
   . exact o x (List.mem_append_right _ (t.subset hl))
  have i:=q;unfold u9 at i;simp only [af,Bool.not_eq_true',Nat.ble_eq,Nat.beq_eq,i2] at i
  have l:b8 true (acc.reverse++l2)=2^pairs.length - 1:=by
   have hnc:=i.1.2
   cases e:(acc.length+l2.length).beq (K+1)
   . simp [e] at hnc;exact hnc
   . simp [e] at hnc;exact An zl hnc
  rw [Ti true (w::ws)];unfold B7;simp only [List.mem_append]
  cases t with
  | cons _ hsub' =>
   left
   have v:req.any (fun r=>beq (land r M) w.tt)=false:=by
    cases zd:req.any (fun r=>beq (land r M) w.tt)
    . rfl
    . exfalso;obtain ⟨r,zm,zn⟩:=List.any_eq_true.mp zd;have f:=List.all_eq_true.mp z1 r zm;rw [List.contains_iff_mem] at f;have zb:land r M=w.tt:=Nat.beq_eq.mp zn;rw [zb] at f;rw [List.map_append,List.nodup_append] at zf;obtain ⟨hnd1,zj,zo⟩:=zf;rw [List.map_cons,List.nodup_cons] at zj;rw [List.map_append,List.mem_append] at f;rcases f with z0 | za
      . exact zo w.tt z0 w.tt (List.mem_cons_self) rfl
      . exact zj.1 ((List.Sublist.map J.tt hsub').subset za)
   have k:lor (b8 true acc.reverse) (b8 true ws)=2^pairs.length - 1 :=
    Ah hsub' h j l
   simp only [v,k,Nat.beq_refl,d6,ac,↓reduceIte]
   have hnd':((acc.reverse++ws).map J.tt).Nodup:=by
    have u:(acc.reverse++ws).Sublist (acc.reverse++(w::ws)) :=
     List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w ws)
    exact zf.sublist (u.map J.tt)
   have hwf':∀ x ∈ acc.reverse++ws,d0 M pairs lanes x:=fun x hx=>by
    rcases List.mem_append.mp hx with ha | zu
    . exact h x ha
    . exact j x zu
   exact ih acc l2 hsub' hnd' hwf' z1 q
  | cons_cons _ hsub' =>
   rename_i l2'
   right
   have s:ble (Nat.succ acc.length) (K+1)=true:=by
    apply Nat.ble_eq.mpr;have hl:=i.1.1.1.2;simp only [List.length_append,List.length_reverse,List.length_cons] at hl;omega
   have n:(w::acc).reverse++l2'=acc.reverse++(w::l2'):=by simp
   have zc:e6 (w::acc).reverse=e6 acc.reverse+w.c:=by
    rw [List.reverse_cons,Tk];change e6 acc.reverse+(w.c+0)=_;omega
   have ze:Nat.sub (k3 K lanes - e6 acc.reverse) w.c =
     k3 K lanes - e6 (w::acc).reverse:=by
    rw [zc];exact Nat.sub_sub _ _ _
   have m:∀ x ∈ (w::acc).reverse,d0 M pairs lanes x:=fun x hx=>by
    rw [List.reverse_cons,List.mem_append,List.mem_singleton] at hx;rcases hx with ha | rfl
    . exact h x ha
    . exact zk
   have hwf_l2':∀ x ∈ l2',d0 M pairs lanes x:=fun x hx=>j x (hsub'.subset hx)
   have y:(k3 K lanes - e6 (w::acc).reverse)&&&g1 lanes.length =
     g1 lanes.length:=by
    apply Rj zt zi m hwf_l2'
    . rw [n];exact i.1.1.1.2
    . rw [n];exact i.1.1.2
   have z:lor (b8 true acc.reverse) w.s1=b8 true (w::acc).reverse:=by
    rw [List.reverse_cons,y0];change (b8 true acc.reverse)|||w.s1=(b8 true acc.reverse)|||(w.s1|||0);simp
   have k:lor (b8 true (w::acc).reverse) (b8 true ws)=2^pairs.length - 1:=by
    apply Ah hsub' m j;rw [n];exact l
   simp only [s,d6,↓reduceIte,z3,ze,i2,y,Nat.beq_refl,z,k]
   have hnd':(((w::acc).reverse++ws).map J.tt).Nodup:=by
    simpa [List.reverse_cons,List.append_assoc] using zf
   have hwf':∀ x ∈ (w::acc).reverse++ws,d0 M pairs lanes x:=by
    simpa [List.reverse_cons,List.append_assoc] using o
   have zq:=ih (w::acc) l2' hsub' hnd' hwf' (by rw [n];exact z1) (by rw [n];exact q);simpa [n] using zq
theorem Sc {M target z m60 j f K:ℕ} {lanes:List (ℕ×ℕ)} {k:List J}
  {A req:List ℕ}
  (za:v6 M target z m60 j f K lanes k A=true)
  (hL:∀ p ∈ lanes,O p.1 A (p.2 - 1))
  (zn:(m4 m60 j f K req M k).all
   (fun s=>!i9 M target z m60 j K true s.ls s.pz s.ws)=true) :
  N M A K req:=by
 have zv:=za;unfold v6 at za
 simp only [af,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,i2,q8,
  decide_eq_true_eq,List.all_eq_true,ad,List.contains_iff_mem] at za
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,zq⟩,zt⟩,zr⟩,zl⟩,zf⟩,q⟩,r⟩,zz⟩,t⟩,
  m⟩,zb⟩,hcov_inpw⟩,z0⟩:=za
 have xc:target≠0:=fun he=>by simp [he] at zt
 have xb:target≠M:=fun he=>by simp [he] at zr
 let pairs:=t0 M target (List.range i3)
 have zk:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=R2 M target (List.range i3)
 have n:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ j3 (e3 p.1) (e9 p.1) (target&&&p.1) (p.2 - 1) 1 (j8 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨z1,zy⟩,zx⟩,xd⟩,_⟩:=t p hp
  have o:target&&&p.1=h9&&&p.1:=by
   rw [zq,Nat.and_assoc,Nat.and_comm M p.1,z1]
  refine ⟨z1,?_,?_,xd,?_⟩
  . rw [o];intro he;simp [he] at zy
  . rw [o];intro he;simp [he] at zx
  . rw [o];exact hL p hp
 have h:∀ p ∈ lanes,1 <= p.2/\p.2 <= 16+K:=fun p hp=>⟨(t p hp).1.2,(t p hp).2⟩;have v:∀ w ∈ k,d0 M pairs lanes w:=fun w hw=>J7 (zb w hw);apply Br zv hL;intro l hl zs zi hpor';obtain ⟨y,zh⟩:=List.mem_filter.mp hl;have i:l.Sublist k:=List.mem_sublists.mp y;obtain ⟨zj,zu⟩:=af _ _ ▸ zh
 have zc:(⟨0,f - e6 l,l⟩:g6) ∈ m4 m60 j f K req M k:=by
  unfold m4;rw [zf,q,r]
  have h1:=Ai zz h k [] l i
   (by simpa using m) (by simpa using v)
   (by simpa using zj) (by simpa [zf,q,r] using zu)
  simpa [e6,b8] using h1
 have zd:∀ w ∈ l,d0 M pairs lanes w:=fun w hw=>v w (i.subset hw);have zg:(l.map J.tt).Nodup:=m.sublist (i.map J.tt);have htr':=m7 hpor'
 have hcard_l:l.length <= K+1:=by
  have:=m8 htr';rw [List.toFinset_card_of_nodup zg,List.length_map] at this;omega
 have zw:=I7 K lanes (by omega)
  (fun p hp=>⟨(h p hp).1,by have:=(h p hp).2;omega⟩)
 have ze:=F3 zd (by omega)
 have x:=k6 lanes.length (k3 K lanes) (e6 l) zw.1 ze.1 (fun idx e=>by
  have z2:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=h _ z2;rw [zw.2 idx e,(ze.2 idx e).1];have:=(ze.2 idx e).2;omega)
 have zm:q0 (fun M'=>j8 M' A) lanes K 1 (f - e6 l) l:=by
  rw [r];refine ⟨x.1,fun idx e=>?_⟩
  have z2:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have xe:=n _ z2;have hlb:=h _ z2;rw [x.2 idx e,zw.2 idx e,(ze.2 idx e).1];have hsl:=(ze.2 idx e).2;refine ⟨by omega,0,0,j8 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩;intro w hw;obtain ⟨u,zo,zp⟩:=List.mem_map.mp (z0 w (i.subset hw))
  have xa:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [<- zp,Nat.and_assoc,Nat.and_comm M _,xe.1]
  rw [xa]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact Or.inl h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,zo,rfl⟩),h0,h1⟩))
 have h1:=Bf (avM_fn:=fun M'=>j8 M' A) xc xb zk n K true 0
  (f - e6 l) zs l zg zd zm hpor' zi
 rw [<- zl,<- zf,<- q] at h1;have h2:=List.all_eq_true.mp zn ⟨0,f - e6 l,l⟩ zc;change !i9 M target z m60 j K true 0 (f - e6 l) l=true at h2;rw [h1] at h2;exact Bool.noConfusion h2
theorem a8 {M target f m60 e h K:ℕ} {lanes:List (ℕ×ℕ)} {A req:List ℕ}
  (j:a1 M target f m60 e h K lanes=true)
  (hL:∀ p ∈ lanes,O p.1 A (p.2 - 1))
  (i:(m4 m60 e h K req M (i8 M target lanes A)).all
   (fun s=>!i9 M target f m60 e K true s.ls s.pz s.ws)=true) :
  N M A K req :=
 Sc (Q7 j) hL i
theorem e4 {M target f m60 e h K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (j:a1 M target f m60 e h K lanes=true)
  (hL:∀ p ∈ lanes,O p.1 A (p.2 - 1))
  (i:(m4 m60 e h K [] M (i8 M target lanes A)).all
   (fun s=>!i9 M target f m60 e K true s.ls s.pz s.ws)=true) :
  O M A K :=
 P0 (a8 j hL i)
noncomputable abbrev w5 (h target e m60 f k:ℕ) (q:Bool×g6):Bool :=
 !i9 h target e m60 f k q.1 q.2.ls q.2.pz q.2.ws
theorem Td {K m60 u:ℕ} {masks:List ℕ}
  (z1:a1 a9 h9 u m60 0 0 K []=true)
  (v:Y.all (fun x=>(land x a9==x)&&(x != 0)&&(x != a9))=true)
  (z0:(m4 m60 0 0 K [] a9 (i8 a9 h9 [] Y)).all
   (fun s=>masks.any (fun m=>s.ws.map J.tt==B m))=true)
  (every:∀ m ∈ masks,N a9 (B m) K (B m)) :
  b9 a9 K:=by
 have f:=Q7 (A:=Y) z1;have z:=f;unfold v6 at f
 simp only [af,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,i2,q8,
  decide_eq_true_eq,List.all_eq_true,ad,List.contains_iff_mem] at f
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,t⟩,hguard⟩,hbinit⟩,z2⟩,_⟩,
  k⟩,j⟩,_⟩,_⟩:=f
 let pairs:=t0 a9 h9 (List.range i3)
 have o:∀ w ∈ i8 a9 h9 [] Y,d0 a9 pairs [] w :=
  fun w hw=>J7 (j w hw)
 apply Bc;apply P0;apply Br z a3;intro l hl zs hz hp;obtain ⟨i,p⟩:=List.mem_filter.mp hl;have r:l.Sublist (i8 a9 h9 [] Y):=List.mem_sublists.mp i;obtain ⟨q,y⟩:=af _ _ ▸ p
 have n:(⟨0,0 - e6 l,l⟩:g6) ∈
   m4 m60 0 0 K [] a9 (i8 a9 h9 [] Y):=by
  unfold m4
  have h1:=Ai (lanes:=[]) z2 (fun _ h=>by cases h)
   (i8 a9 h9 [] Y) [] l r
   (by simpa using k) (by simpa using o)
   (by simpa using q) (by simpa [t,g1,k3] using y)
  rw [t];simpa [e6,b8,g1,k3] using h1
 have h:=List.all_eq_true.mp z0 ⟨0,0 - e6 l,l⟩ n;obtain ⟨m,hm,he⟩:=List.any_eq_true.mp h;have e:=beq_iff_eq.mp he;rw [e] at hp;exact Rb v (every m hm) zs hz hp

abbrev QG:=34359738367
abbrev QU:=8521760
abbrev QY:=133152
abbrev u_3:=1048575
abbrev u_4:=68719476735
abbrev u_5:=2233928386592
abbrev u_6:=545392672
abbrev u_7:=654473703
abbrev u_8:=34905131040
abbrev u_9:=903089525
abbrev u_a:=208050
abbrev u_b:=9439488
abbrev u_c:=335544340
abbrev u_d:=108186
abbrev u_e:=630458688
abbrev u_f:=201327360
abbrev u_g:=436209306
abbrev u_h:=889195893
abbrev u_i:=139298
abbrev u_j:=5068039
abbrev u_k:=141474
abbrev u_l:=142971416741920
abbrev u_m:=15036112910
abbrev u_n:=234938382
abbrev u_o:=234881934
abbrev u_p:=42530402343
abbrev u_q:=14159286
abbrev u_r:=167772170
abbrev u_s:=503318430
abbrev u_t:=83906880
abbrev u_u:=23628088726
abbrev u_v:=23991418902
abbrev u_w:=9437220
abbrev u_x:=664697280
abbrev u_y:=749731884
abbrev u_z:=620910949
abbrev u_A:=469763868
abbrev u_B:=511182750
abbrev u_C:=42540625959
abbrev u_D:=40358903808
abbrev u_E:=25081939415
abbrev u_F:=22554084693
abbrev u_G:=285213777
abbrev u_H:=6444023808
abbrev u_I:=22900901184
abbrev u_J:=13897077
abbrev u_K:=10119552
abbrev u_L:=630610240
abbrev u_M:=4294967295
abbrev u_N:=889412981
abbrev u_O:=14380470
abbrev u_P:=605030512
abbrev u_Q:=920128950
abbrev u_R:=318768339
abbrev u_S:=369100182
abbrev u_T:=301989906
abbrev u_U:=238608398
abbrev u_V:=201326604
abbrev u_W:=238551950
abbrev u_X:=1864128
abbrev u_Y:=7635468288
abbrev u_Z:=5370019840
abbrev Qbm:=5452595200
abbrev Qbn:=23997186048
abbrev Qbo:=822287473
abbrev Qbp:=872631604
abbrev Qbq:=839065650
abbrev Qbr:=352322901
abbrev Qbs:=385877463
abbrev Qbt:=14176747533
abbrev Qbu:=369188886
abbrev Qbv:=238551936
abbrev Qbw:=973319866
abbrev Qbx:=704815146
abbrev Qby:=58902405120
abbrev Qbz:=2130423083463
abbrev Qcj:=38664142848
abbrev Qck:=38168309795
abbrev Qcl:=25087967255
abbrev Qcm:=9150170671482912
abbrev Qcn:=12888047616
abbrev Qco:=15270936590
abbrev Qcp:=24702186967
abbrev Qcq:=20401173715
abbrev Qcr:=22900901205
abbrev Qcs:=49085153325
abbrev Qct:=1056964608
abbrev Qcu:=67645734912
abbrev Qcv:=279241048324
abbrev Qcw:=1116964193296
abbrev QcX:=25087968727
abbrev QcY:=20719862995
abbrev QcZ:=13086228480
abbrev Qda:=15270936576
abbrev Qdb:=23628177430
abbrev Qdc:=24702185495
abbrev Qdd:=23997276160
abbrev Qde:=21480161280
abbrev Qdf:=24702186944
abbrev Qdg:=22554169365
abbrev Qdh:=56720621568
abbrev Qdi:=21810382080
abbrev Qdj:=69810262081
abbrev Qdk:=139620524162
abbrev Qdl:=558482096648
abbrev Qdm:=16361717775
abbrev Qdn:=31625054045
abbrev Qdo:=32220120990
abbrev Qdp:=32723437440
abbrev Qdq:=32220243840
abbrev Qdr:=23628177408
abbrev Qds:=549772328960
abbrev Qdt:=2266668990464
abbrev Qdu:=17452565520
abbrev Qdv:=23991509014
abbrev Qdw:=25081939392
lemma QbU:Y.all (fun x=>(land x a9==x)&&(x != 0)&&(x != a9))=true:=by decide +kernel
lemma Qdx:Y.Nodup:=by decide +kernel
theorem Qrz {m u v k:Nat} (e:U [] m m (B u) (B v)=true) (h:O m (B v) k):O m (B u) k:=X e h
structure zD where
 m : ℕ
 p : ℕ
 k : ℕ
 t : ℕ
 n : ℕ
 pair : ℕ
 gd : ℕ
 bi : ℕ
 ls : List (ℕ×ℕ)
abbrev zA (d:zD):=a1 d.m d.t d.n d.pair d.gd d.bi d.k d.ls
abbrev zL (d:zD) (r:List ℕ):=(m4 d.pair d.gd d.bi d.k r d.m (i8 d.m d.t d.ls (B d.p))).map (fun s=>(true,s))
noncomputable abbrev zF (d:zD) (k:ℕ):=w5 d.m d.t d.n d.pair d.gd k
abbrev zG (d:zD) (k:ℕ) (l:List (Bool×g6)):=l.flatMap (m0 d.m d.pair d.gd k)
abbrev zS {α:Type} (l:List α) (i n:ℕ):=(l.drop i).take n
noncomputable abbrev zH (d:zD) (r:List ℕ):=(zL d r).all (zF d d.k)=true
theorem zB (d:zD) (l:∀ x ∈ d.ls,O x.1 (B d.p) (x.2-1))
 (h:zH d [] := by decide +kernel) (v:zA d=true := by decide +kernel):O d.m (B d.p) d.k:=
 e4 v l (by simpa only [zH,zL,zF,List.all_map,Function.comp_def] using h)
theorem zN (d:zD) (l:∀ x ∈ d.ls,O x.1 (B d.p) (x.2-1))
 (h:zH d (B d.p) := by decide +kernel) (v:zA d=true := by decide +kernel):N d.m (B d.p) d.k (B d.p):=
 a8 v l (by simpa only [zH,zL,zF,List.all_map,Function.comp_def] using h)
theorem zP {m v k:ℕ} (u:ℕ) (h:O m (B v) k)
 (ok:U [] m m (B u) (B v)=true := by decide +kernel):O m (B u) k:=X ok h
theorem zM {m' v k:ℕ} (m p:ℕ) (s:List (ℕ×ℕ)) (h:O m' (B v) k)
 (ok:U s m m' (B p) (B v)=true := by decide +kernel):O m (B p) k:=X ok h
theorem zR {m k p:ℕ} (h:O m (B p) k)
 (ok:f3 m k 14 (B p)=true := by decide +kernel):N a9 (B p) 14 (B p):=f9 QbU Qdx ok h
def Qcx {α:Type} (l:List α) (f:α→Bool) : List ℕ → ℕ → Prop
 | [],i=>(l.drop i).all f=true
 | n::ns,i=>(zS l i n).all f=true ∧ Qcx l f ns (i+n)
theorem Qec {α:Type} (l:List α) (f:α→Bool) (ns:List ℕ) (i:ℕ)
 (h:Qcx l f ns i):(l.drop i).all f=true:=by
 induction ns generalizing i with
 | nil=>exact h
 | cons n ns ih=>exact l4 h.1 (ih (i+n) h.2)
theorem Qc {α:Type} {l:List α} {f:α→Bool} (ns:List ℕ) (h:Qcx l f ns 0):l.all f=true:=Qec l f ns 0 h
theorem zJ (d:zD) (k:ℕ) (l:List (Bool×g6)) (h:(zG d (k+2) l).all (zF d (k+2))=true)
 (t:l.all (fun p=>!s5 d.t p.2.ws)=true := by decide +kernel):l.all (zF d (k+3))=true:=
 Ao d.m d.t d.n d.pair d.gd k l t h
def Qfg (a:Nat) (ws:List J):List J:=(ws.zipIdx.filter (fun w=>a.testBit w.2)).map Prod.fst
def QV (d:zD) (tags:List Nat):List (Bool×g6):=
 let w:=i8 d.m d.t d.ls (B d.p)
 tags.map fun i=>let s:=Qfg i w;(true,⟨0,d.bi-e6 s,s⟩)
theorem Qj (d:zD) (r:List Nat) (s:List (Bool×g6))
 (h:s.all (zF d d.k)=true) (ok:zL d r=s := by decide +kernel):zH d r:=by
 unfold zH;rw [ok];exact h

def zqO (gT:Nat) (M:ℕ) (A:List ℕ) (k:ℕ):Prop :=
 ¬ j3 (e3 M) (e9 M) (gT&&&M) k 1 (j8 M A)
def zqN (gT:Nat) (M:ℕ) (A:List ℕ) (K:ℕ) (req:List ℕ):Prop :=
 ∀ (zs:List ℕ) (S:Finset ℕ),zs.length <= K->S ⊆ j8 M A->(∀ r ∈ req,r&&&M ∈ S) ->
  ¬ l8 (e3 M) (e9 M) (gT&&&M) 1 0 zs S
theorem QtB {gT:Nat} {M K:ℕ} {A:List ℕ} (h:zqN gT M A K []) :
  zqO gT M A K:=by
 intro hb;obtain ⟨zs,f,S,hS,e⟩:=Sa hb;exact h zs S f hS (fun _ hr=>nomatch hr) e
def QbA (gT:Nat) (M target f m60 h i K:ℕ) (lanes:List (ℕ×ℕ)) (e:List J)
  (A:List ℕ):Bool :=
 let pairs:=t0 M target (List.range i3)
 beq (land M a9) M &&
 beq target (land gT M)&&!beq target 0&&!beq target M &&
 beq f (xor M target) &&
 beq m60 (2^pairs.length - 1) &&
 beq h (g1 lanes.length) &&
 beq i (k3 K lanes) &&
 ble K 15 &&
 lanes.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land gT p.1) 0&&!beq (land gT p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K)) &&
 decide (e.map J.tt).Nodup &&
 e.all (C3 M pairs lanes) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map J.tt).contains y) &&
 e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
def Qcy (gT:Nat) (M target e m60 f h K:ℕ) (lanes:List (ℕ×ℕ)):Bool :=
 let pairs:=t0 M target (List.range i3)
 beq (land M a9) M &&
 beq target (land gT M)&&!beq target 0&&!beq target M &&
 beq e (xor M target) &&
 beq m60 (2^pairs.length - 1) &&
 beq f (g1 lanes.length) &&
 beq h (k3 K lanes) &&
 ble K 15 &&
 lanes.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land gT p.1) 0&&!beq (land gT p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
theorem QtC {gT:Nat} (M target f m60 h i K:ℕ) (lanes:List (ℕ×ℕ)) (e:List J)
  (A:List ℕ) :
  QbA gT M target f m60 h i K lanes e A =
   (Qcy gT M target f m60 h i K lanes &&
   decide (e.map J.tt).Nodup &&
   e.all (C3 M (t0 M target (List.range i3)) lanes) &&
   A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map J.tt).contains y) &&
   e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)):=rfl
theorem QtD {gT:Nat} {M target e m60 f i K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (h:Qcy gT M target e m60 f i K lanes=true) :
  QbA gT M target e m60 f i K lanes (i8 M target lanes A) A=true:=by
 rw [QtC,h,ai];simp only [af,decide_eq_true_eq,List.all_eq_true];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw [Ca];exact Sh _ _ List.nodup_nil
 . intro w hw;obtain ⟨x,_,rfl,h0,h1⟩:=By hw;exact Tm (by rw [i2,i2,Nat.and_assoc,Nat.and_self]) h0 h1
 . intro x hx
   show (beq (land x M) 0||beq (land x M) M ||
    ((i8 M target lanes A).map J.tt).contains (land x M))=true
   rw [Ca]
   cases h0:beq (land x M) 0
   . cases h1:beq (land x M) M
     . simp only [al];apply List.contains_iff_mem.mpr;apply (Bs _ _ _).mpr;left;simp only [List.mem_filter,List.mem_map,af,Bool.not_eq_true'];exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw;obtain ⟨x,hx,rfl,_,_⟩:=By hw;exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
theorem QtE {gT:Nat} {M target xc m60 j k K:ℕ} {lanes:List (ℕ×ℕ)} {v:List J}
  {A req:List ℕ}
  (zp:QbA gT M target xc m60 j k K lanes v A=true)
  (hL:∀ p ∈ lanes,zqO gT p.1 A (p.2 - 1))
  (zz:∀ l ∈ v.sublists.filter (fun l=>F7 M req l&&u9 m60 j k K l),
   ∀ zs:List ℕ,zs.length <= K->¬ l8 (e3 M) (e9 M) target 1 0 zs (l.map J.tt).toFinset) :
  zqN gT M A K req:=by
 unfold QbA at zp
 simp only [af,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,i2,q8,
  decide_eq_true_eq,List.all_eq_true,ad,List.contains_iff_mem] at zp
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zf,i⟩,xg⟩,xf⟩,hngoal⟩,xb⟩,zw⟩,zx⟩,hK15⟩,zg⟩,
  zi⟩,zh⟩,zd⟩,zc⟩:=zp
 have ya:target≠0:=fun he=>by simp [he] at xg
 have xz:target≠M:=fun he=>by simp [he] at xf
 let pairs:=t0 M target (List.range i3)
 have s:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=R2 M target (List.range i3)
 have z:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ j3 (e3 p.1) (e9 p.1) (target&&&p.1) (p.2 - 1) 1 (j8 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨ze,xo⟩,xn⟩,xi⟩,_⟩:=zg p hp
  have z0:target&&&p.1=gT&&&p.1:=by
   rw [i,Nat.and_assoc,Nat.and_comm M p.1,ze]
  refine ⟨ze,?_,?_,xi,?_⟩
  . rw [z0];intro he;simp [he] at xo
  . rw [z0];intro he;simp [he] at xn
  . rw [z0];exact hL p hp
 have t:∀ p ∈ lanes,1 <= p.2/\p.2 <= 16+K:=by
  intro p hp;have hc:=zg p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S o zy xp xa;rw [<- i] at xa;let l:=v.filter (fun w=>decide (w.tt ∈ S));have zu:l ∈ v.sublists:=List.mem_sublists.mpr List.filter_sublist
 have z1:(l.map J.tt).Nodup:=by
  have xh:(l.map J.tt).Sublist (v.map J.tt):=List.Sublist.map J.tt List.filter_sublist;exact zi.sublist xh
 have f:∀ w ∈ l,d0 M pairs lanes w:=fun w hw =>
  J7 (zh w (List.mem_filter.mp hw).1)
 have zo:(l.map J.tt).toFinset=S:=by
  ext x;simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,xx⟩,rfl⟩;exact xx
  . intro xm;have zj:=zy xm;simp only [j8,Finset.mem_filter,List.mem_toFinset,List.mem_map] at zj;rcases zj with ⟨⟨u,zb,rfl⟩,xv,xu⟩;rcases zd u zb with (h0 | h1) | m
    . exact absurd h0 xv
    . exact absurd h1 xu
    . obtain ⟨w,xd,zk⟩:=List.mem_map.mp m;exact ⟨w,⟨xd,zk.symm ▸ xm⟩,zk⟩
 have hpor':l8 (e3 M) (e9 M) target 1 0 zs (l.map J.tt).toFinset:=zo ▸ xa;have htr':=m7 hpor'
 have zq:l.length <= K+1:=by
  have:=m8 htr';rw [List.toFinset_card_of_nodup z1,List.length_map] at this;omega
 have xl:=I7 K lanes (by omega)
  (fun p hp=>⟨(t p hp).1,by have:=(t p hp).2;omega⟩)
 have zm:=F3 f (by omega)
 have z2:=k6 lanes.length (k3 K lanes) (e6 l) xl.1 zm.1 (fun idx e=>by
  have m:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=t _ m;rw [xl.2 idx e,(zm.2 idx e).1];have:=(zm.2 idx e).2;omega)
 have zv:q0 (fun M'=>j8 M' A) lanes K 1 (k - e6 l) l:=by
  rw [zx];refine ⟨z2.1,fun idx e=>?_⟩
  have m:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have yi:=z _ m;have hlb:=t _ m;rw [z2.2 idx e,xl.2 idx e,(zm.2 idx e).1];have hsl:=(zm.2 idx e).2;refine ⟨by omega,0,0,j8 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩;intro w hw;have zl:w ∈ v:=(List.mem_filter.mp hw).1;obtain ⟨u,zb,xe⟩:=List.mem_map.mp (zc w zl)
  have xw:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [<- xe,Nat.and_assoc,Nat.and_comm M _,yi.1]
  rw [xw]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact Or.inl h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,zb,rfl⟩),h0,h1⟩))
 have xk:(k - e6 l)&&&j=j:=by
  rw [zw];exact E6 (avM_fn:=fun M'=>j8 M' A) z z1 f zv htr' o
 have yh:l.isEmpty=false:=by
  cases hl:l
  . exfalso;have h1:=B4 s f htr';rw [hl,y6] at h1
    have zt:0 < pairs.length:=by
     have xr:∃ b < i3,M.testBit b=true/\target.testBit b=true:=by
      by_contra za;push Not at za
      apply ya;apply ar;intro b;rw [Nat.zero_testBit]
      by_cases hb':b < i3
      . by_cases y:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (za b hb' y)
        . have xj:M.testBit b=false:=Bool.eq_false_iff.mpr y;rw [i,ap,xj,Bool.and_false]
      . have y:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zf;rw [ap,y1] at this;simp [hb'] at this;exact this
        rw [i,ap,y,Bool.and_false]
     have xs:∃ b < i3,M.testBit b=true/\target.testBit b=false:=by
      by_contra za;push Not at za
      apply xz;apply ar;intro b
      by_cases hb':b < i3
      . by_cases y:M.testBit b=true
        . have xy:target.testBit b=true:=by
           cases h:target.testBit b
           . exact absurd h (za b hb' y)
           . rfl
          rw [xy,y]
        . have xj:M.testBit b=false:=Bool.eq_false_iff.mpr y;rw [i,ap,xj,Bool.and_false]
      . have y:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zf;rw [ap,y1] at this;simp [hb'] at this;exact this
        rw [i,ap,y,Bool.and_false]
     obtain ⟨p,xi,yf,ye⟩:=xr;obtain ⟨q,yd,yc,yb⟩:=xs
     have m:(p,q) ∈ pairs:=by
      simp only [pairs,Q2,F2,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       af,Bool.not_eq_true']
      exact ⟨p,⟨xi,yf,ye⟩,q,⟨yd,yc,yb⟩,rfl⟩
     exact List.length_pos_of_mem m
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt zt) (by decide);omega
  . rfl
 have yg:u9 m60 j k K l=true:=by
  unfold u9;simp only [yh,ah,ai,af,Nat.ble_eq,Nat.beq_eq,i2];refine ⟨⟨⟨zq,xk⟩,?_⟩,?_⟩
  . rw [xb]
    cases xt:beq l.length (K+1)
    . simp only [ah];exact B4 s f htr'
    . simp only [ag];exact z9 s z1 f htr' o (Nat.beq_eq.mp xt)
  . split_ifs with h
    . rw [xb];exact P5 s z1 f htr' o h
    . rfl
 have zr:F7 M req l=true:=by
  simp only [F7,List.all_eq_true,i2,List.contains_iff_mem];intro r hr;have xq:=xp r hr;rw [<- zo] at xq;exact List.mem_toFinset.mp xq
 have zn:l ∈ v.sublists.filter (fun l=>F7 M req l&&u9 m60 j k K l) :=
  List.mem_filter.mpr ⟨zu,by simp [zr,yg]⟩
 exact zz l zn zs o hpor'
theorem QtF {gT:Nat} {M target z m60 j f K:ℕ} {lanes:List (ℕ×ℕ)} {k:List J}
  {A req:List ℕ}
  (za:QbA gT M target z m60 j f K lanes k A=true)
  (hL:∀ p ∈ lanes,zqO gT p.1 A (p.2 - 1))
  (zn:(m4 m60 j f K req M k).all
   (fun s=>!i9 M target z m60 j K true s.ls s.pz s.ws)=true) :
  zqN gT M A K req:=by
 have zv:=za;unfold QbA at za
 simp only [af,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,i2,q8,
  decide_eq_true_eq,List.all_eq_true,ad,List.contains_iff_mem] at za
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,zq⟩,zt⟩,zr⟩,zl⟩,zf⟩,q⟩,r⟩,zz⟩,t⟩,
  m⟩,zb⟩,hcov_inpw⟩,z0⟩:=za
 have xc:target≠0:=fun he=>by simp [he] at zt
 have xb:target≠M:=fun he=>by simp [he] at zr
 let pairs:=t0 M target (List.range i3)
 have zk:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=R2 M target (List.range i3)
 have n:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ j3 (e3 p.1) (e9 p.1) (target&&&p.1) (p.2 - 1) 1 (j8 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨z1,zy⟩,zx⟩,xd⟩,_⟩:=t p hp
  have o:target&&&p.1=gT&&&p.1:=by
   rw [zq,Nat.and_assoc,Nat.and_comm M p.1,z1]
  refine ⟨z1,?_,?_,xd,?_⟩
  . rw [o];intro he;simp [he] at zy
  . rw [o];intro he;simp [he] at zx
  . rw [o];exact hL p hp
 have h:∀ p ∈ lanes,1 <= p.2/\p.2 <= 16+K:=fun p hp=>⟨(t p hp).1.2,(t p hp).2⟩;have v:∀ w ∈ k,d0 M pairs lanes w:=fun w hw=>J7 (zb w hw);apply QtE zv hL;intro l hl zs zi hpor';obtain ⟨y,zh⟩:=List.mem_filter.mp hl;have i:l.Sublist k:=List.mem_sublists.mp y;obtain ⟨zj,zu⟩:=af _ _ ▸ zh
 have zc:(⟨0,f - e6 l,l⟩:g6) ∈ m4 m60 j f K req M k:=by
  unfold m4;rw [zf,q,r]
  have h1:=Ai zz h k [] l i
   (by simpa using m) (by simpa using v)
   (by simpa using zj) (by simpa [zf,q,r] using zu)
  simpa [e6,b8] using h1
 have zd:∀ w ∈ l,d0 M pairs lanes w:=fun w hw=>v w (i.subset hw);have zg:(l.map J.tt).Nodup:=m.sublist (i.map J.tt);have htr':=m7 hpor'
 have hcard_l:l.length <= K+1:=by
  have:=m8 htr';rw [List.toFinset_card_of_nodup zg,List.length_map] at this;omega
 have zw:=I7 K lanes (by omega)
  (fun p hp=>⟨(h p hp).1,by have:=(h p hp).2;omega⟩)
 have ze:=F3 zd (by omega)
 have x:=k6 lanes.length (k3 K lanes) (e6 l) zw.1 ze.1 (fun idx e=>by
  have z2:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=h _ z2;rw [zw.2 idx e,(ze.2 idx e).1];have:=(ze.2 idx e).2;omega)
 have zm:q0 (fun M'=>j8 M' A) lanes K 1 (f - e6 l) l:=by
  rw [r];refine ⟨x.1,fun idx e=>?_⟩
  have z2:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have xe:=n _ z2;have hlb:=h _ z2;rw [x.2 idx e,zw.2 idx e,(ze.2 idx e).1];have hsl:=(ze.2 idx e).2;refine ⟨by omega,0,0,j8 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩;intro w hw;obtain ⟨u,zo,zp⟩:=List.mem_map.mp (z0 w (i.subset hw))
  have xa:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [<- zp,Nat.and_assoc,Nat.and_comm M _,xe.1]
  rw [xa]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact Or.inl h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,zo,rfl⟩),h0,h1⟩))
 have h1:=Bf (avM_fn:=fun M'=>j8 M' A) xc xb zk n K true 0
  (f - e6 l) zs l zg zd zm hpor' zi
 rw [<- zl,<- zf,<- q] at h1;have h2:=List.all_eq_true.mp zn ⟨0,f - e6 l,l⟩ zc;change !i9 M target z m60 j K true 0 (f - e6 l) l=true at h2;rw [h1] at h2;exact Bool.noConfusion h2
theorem QtG {gT:Nat} {M target f m60 e h K:ℕ} {lanes:List (ℕ×ℕ)} {A req:List ℕ}
  (j:Qcy gT M target f m60 e h K lanes=true)
  (hL:∀ p ∈ lanes,zqO gT p.1 A (p.2 - 1))
  (i:(m4 m60 e h K req M (i8 M target lanes A)).all
   (fun s=>!i9 M target f m60 e K true s.ls s.pz s.ws)=true) :
  zqN gT M A K req :=
 QtF (QtD j) hL i
theorem QtH {gT:Nat} {M target f m60 e h K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (j:Qcy gT M target f m60 e h K lanes=true)
  (hL:∀ p ∈ lanes,zqO gT p.1 A (p.2 - 1))
  (i:(m4 m60 e h K [] M (i8 M target lanes A)).all
   (fun s=>!i9 M target f m60 e K true s.ls s.pz s.ws)=true) :
  zqO gT M A K :=
 QtB (QtG j hL i)

theorem Qbk {m d p q k t:Nat} (s:List (Nat×Nat)) (h:O d (B q) k)
 (v:k5 s m=d ∧ k5 s (t&&&m)=h9&&&d ∧ (K4 m (B p)).all (fun x=>(K4 d (B q)).contains (k5 s x))=true):
 zqO t m (B p) k:=by
 intro hb;obtain ⟨md,tt,av⟩:=v
 have moved:=Ap s m (t&&&m) k 1 (j8 m (B p)) hb
 rw [md,tt] at moved;apply h;apply B6 moved
 intro y hy;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy
 exact Aj.mp (List.contains_iff_mem.mp (List.all_eq_true.mp av _ (Aj.mpr hx)))
theorem Qed (d:zD) (hs:∀ x ∈ d.ls,zqO d.t x.1 (B d.p) (x.2-1))
 (w:zH d []) (v:Qcy d.t d.m d.t d.n d.pair d.gd d.bi d.k d.ls=true := by decide +kernel):
 zqO d.t d.m (B d.p) d.k:=QtH v hs (by simpa only [zH,zL,zF,List.all_map,Function.comp_def] using w)
lemma Qee {m e z:Nat} (sub:m&&&e=m) (b:Bool) (a:Finset Nat)
 (f:Nat→Nat) (ok:∀ x∈a,f x&&&m=x) (h:Cj (e3 m) (e9 m) b a z):
 ∃ w,w&&&m=z ∧ Cj (e3 e) (e9 e) b (a.image f) w:=by
 have proper (w:Nat) (hw:w&&&m=z) (nz:z≠0 ∧ z≠m):w≠0 ∧ w≠e:=by
  constructor
  · intro he;subst w;simp at hw;exact nz.1 hw.symm
  · intro he;subst w;rw [Nat.and_comm,sub] at hw;exact nz.2 hw.symm
 cases b with
 | false=>
  obtain ⟨x,y,ne,rfl,hh⟩:=h
  have hx:=ok x (by simp)
  have hy:=ok y (by simp)
  have nd:f x≠f y:=by intro eq;rw [eq,hy] at hx;exact ne hx.symm
  obtain ⟨hm,hp⟩:=Finset.mem_filter.mp hh
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  have go (w:Nat) (hw:w&&&m=z) (oo:w=f x&&&f y ∨ w=f x|||f y):
   ∃ u,u&&&m=z ∧ Cj (e3 e) (e9 e) false (({x,y}:Finset Nat).image f) u:=
   ⟨w,hw,f x,f y,nd,by simp,Finset.mem_filter.mpr
    ⟨by simpa only [Finset.mem_insert,Finset.mem_singleton] using oo,proper w hw hp⟩⟩
  rcases hm with h1|h2
  · exact go _ (by rw [q6,hx,hy,h1]) (Or.inl rfl)
  · exact go _ (by rw [r4,hx,hy,h2]) (Or.inr rfl)
 | true=>
  obtain ⟨x,rfl,hh⟩:=h
  have hx:=ok x (by simp)
  obtain ⟨hm,hp⟩:=Finset.mem_filter.mp hh
  have hw:(e^^^f x)&&&m=z:=by rw [E9 sub,hx,Finset.mem_singleton.mp hm]
  exact ⟨_,hw,f x,by simp,Finset.mem_filter.mpr ⟨by simp,proper _ hw hp⟩⟩
lemma Qcz {m e z:Nat} (sub:m&&&e=m) (b:Bool) {s s':Finset Nat}
 (f:Nat→Nat) (ok:∀ x∈s,f x&&&m=x) (h:p9 (e3 m) (e9 m) b s z s'):
 ∃ w g,(∀ x∈s',g x&&&m=x) ∧ p9 (e3 e) (e9 e) b (s.image f) w (s'.image g):=by
 obtain ⟨a,r,hg,fresh,eq,rfl⟩:=h
 have hr:r⊆s:=by rw [eq];exact Finset.subset_union_right
 obtain ⟨w,hw,hs⟩:=Qee sub b a f (fun x hx=>ok x (eq ▸ Finset.mem_union_left _ hx)) hg
 have hn:w∉s.image f:=by
  intro hh;obtain ⟨x,hx,he⟩:=Finset.mem_image.mp hh
  have ee:=ok x hx;rw [he,hw] at ee
  exact fresh (ee.symm ▸ hx)
 let g:=fun x=>if x=z then w else f x
 have gz:g z=w:=by simp [g]
 have gr:∀ x∈r,g x=f x:=by intro x hx;have ne:x≠z:=fun hh=>fresh (hh ▸ hr hx);simp [g,ne]
 refine ⟨w,g,?_,a.image f,r.image f,hs,hn,by rw [eq,Finset.image_union],?_⟩
 · intro x hx;rcases Finset.mem_insert.mp hx with rfl|hh
   · exact gz ▸ hw
   · rw [gr _ hh,ok _ (hr hh)]
 · rw [Finset.image_insert,gz,Finset.image_congr gr]
lemma QdY {m e t:Nat} (sub:m&&&e=m) (zs:List Nat):
 ∀ (nu:Nat) (s:Finset Nat) (f:Nat→Nat),i1 (e3 m) (e9 m) t nu zs s →
 (∀ x∈s,f x&&&m=x) →
 ∃ y vs,y&&&m=t ∧ vs.length=zs.length ∧ i1 (e3 e) (e9 e) y nu vs (s.image f):=by
 induction zs with
 | nil=>
  intro nu s f tr ok;change s={t} at tr;subst s
  exact ⟨f t,[],ok t (by simp),rfl,by simp [i1]⟩
 | cons z zs ih=>
  intro nu s f tr ok
  obtain ⟨ss,⟨h,ht⟩|⟨pos,h,ht⟩⟩:=tr
  · obtain ⟨w,g,good,step⟩:=Qcz sub false f ok h
    obtain ⟨y,vs,hy,hl,tr⟩:=ih _ ss g ht good
    exact ⟨y,w::vs,hy,by simp [hl],_,Or.inl ⟨step,tr⟩⟩
  · obtain ⟨w,g,good,step⟩:=Qcz sub true f ok h
    obtain ⟨y,vs,hy,hl,tr⟩:=ih _ ss g ht good
    exact ⟨y,w::vs,hy,by simp [hl],_,Or.inr ⟨pos,step,tr⟩⟩
def Qk (d:Nat):=2^(36+d)-1
def Qbc (v:Nat):=h9+68719476736*v
lemma Qfh (d y:Nat) (hy:y&&&a9=h9):
 ∃ j<2^d,y&&&Qk d=Qbc j:=by
 rw [Tz,Nat.and_two_pow_sub_one_eq_mod] at hy
 change y % 68719476736=h9 at hy
 unfold Qk Qbc
 rw [Nat.and_two_pow_sub_one_eq_mod,Nat.pow_add]
 change ∃ j<2^d,y % (68719476736*2^d)=h9+68719476736*j
 have hm:=Nat.mod_mod_of_dvd y (Nat.dvd_mul_right 68719476736 (2^d))
 have hb:=Nat.mod_lt y (show 0<68719476736*2^d by positivity)
 refine ⟨y % (68719476736*2^d)/68719476736,?_,?_⟩ <;> omega
structure QN (e:Nat) (u:List Nat) where
 m:Nat
 val:Nat
 ref:∀ y zs,y&&&m=val → zs.length≤14 → ¬i1 (e3 e) (e9 e) y 1 zs u.toFinset
 sub:m&&&e=m
def Qa {e dst p k:Nat} (m t goal:Nat) (u:List Nat) (ss:List (Nat×Nat)) (h:¬j3 (e3 dst) (e9 dst) (goal&&&dst) k 1 (j8 dst (B p)))
 (valid:m&&&e=m ∧ t≠0 ∧ t≠m ∧ 14≤k+(u.toFinset.filter (fun w=>e8 m w=true)).card ∧
  k5 ss m=dst ∧ k5 ss t=goal&&&dst ∧ (K4 m u).all (fun x=>(K4 dst (B p)).contains (k5 ss x))=true := by decide +kernel):
 QN e u:=by
 refine ⟨m,t,?_,valid.1⟩
 obtain ⟨sub,nz,nm,bd,md,tt,avail⟩:=valid
 intro y zs eq len tr
 have av:∀ w∈u.toFinset,j0 m (j8 m u) (w&&&m):=by
  intro w hw;by_cases h0:w&&&m=0
  · exact Or.inl h0
  by_cases h1:w&&&m=m
  · exact Or.inr (Or.inl h1)
  exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
   (List.mem_map.mpr ⟨w,List.mem_toFinset.mp hw,rfl⟩),h0,h1⟩))
 obtain ⟨n,hn,b⟩:=Ak sub (eq ▸ nz) (eq ▸ nm) zs 1 _ _ tr av
 rw [eq] at b
 have moved:=Ap ss m t k 1 (j8 m u) (J3 b (by omega) (le_refl 1))
 rw [md,tt] at moved;apply h;apply B6 moved
 intro x hx;obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hx
 exact Aj.mp (List.contains_iff_mem.mp (List.all_eq_true.mp avail _ (Aj.mpr hw)))
theorem QQ (a d:Nat) (u:List Nat) (f:Nat→Nat)
 (cuts:List (QN (Qk d) u))
 (v:a9&&&Qk d=a9 ∧ (B a).all (fun w=>f (w&&&a9)&&&a9==w&&&a9)=true ∧
 (j8 a9 (B a)).image f=u.toFinset)
 (all:(List.range (2^d)).all (fun j=>cuts.any (fun c=>Qbc j&&&c.m==c.val))=true):
 N a9 (B a) 14 (B a):=by
 intro zs s len av req tr
 have eq:s=j8 a9 (B a):=by
  apply Finset.Subset.antisymm av;intro w hw
  simp only [j8,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hw
  obtain ⟨⟨x,hx,rfl⟩,_,_⟩:=hw;exact req x hx
 have ok:∀ x∈s,f x&&&a9=x:=by
  intro x hx;have hw:=av hx
  simp only [j8,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hw
  obtain ⟨⟨w,hw,rfl⟩,_,_⟩:=hw
  exact beq_iff_eq.mp (List.all_eq_true.mp v.2.1 w hw)
 obtain ⟨y,vs,hy,hl,trace⟩:=QdY v.1 zs 1 s f (m7 tr) ok
 rw [eq,v.2.2] at trace
 have ey:h9&&&a9=h9:=Bk.2.2;rw [ey] at hy
 obtain ⟨j,hj,ee⟩:=Qfh d y hy
 obtain ⟨c,_,hit⟩:=List.any_eq_true.mp (List.all_eq_true.mp all j (List.mem_range.mpr hj))
 have h:y&&&c.m=c.val:=by
  have g:=beq_iff_eq.mp hit
  rw [←ee,Nat.and_assoc,Nat.and_comm (Qk d) c.m,c.sub] at g
  exact g
 exact c.ref y vs h (by omega) trace

def QD (u:List Nat) (w:Nat):Nat:=(u.find? (fun x=>land x a9==w)).getD w

abbrev Qz:=18446744073709551615
abbrev QtI:=(V 0x75f15e46005835a302)
abbrev Ql:=0x7ffffffffffffffffffffffff
abbrev Qf:zD:=⟨u_C,477,11,4321071111,38219554848,Ql,u_5,2513219238177,[(42540466215,10),(u_D,7),(40812306470,8),(u_p,9),(Qcj,4),(Qck,7),(42530242599,7)]⟩
abbrev j_h:=QV Qf [127]
abbrev j_i:=zS j_h 0 1
abbrev j_j:=zG Qf 10 j_i
abbrev j_k:=zS j_j 0 1
abbrev j_l:=zG Qf 9 j_k
abbrev j_n:=zS j_j 2 1
abbrev j_o:=zG Qf 9 j_n
abbrev j_q:=zS j_j 3 1
abbrev j_r:=zG Qf 9 j_q
abbrev j_t:=zS j_j 10 1
abbrev j_u:=zG Qf 9 j_t
abbrev j_w:=zS j_j 11 1
abbrev j_x:=zG Qf 9 j_w
abbrev j_z:=zS j_j 15 1
abbrev j_A:=zG Qf 9 j_z
abbrev j_C:=zS j_j 16 1
abbrev j_D:=zG Qf 9 j_C
abbrev j_F:=zS j_j 17 1
abbrev j_G:=zG Qf 9 j_F
abbrev j_I:=zS j_j 18 1
abbrev j_J:=zG Qf 9 j_I
abbrev j_L:=zS j_j 20 1
abbrev j_M:=zG Qf 9 j_L
abbrev j_O:=zS j_j 23 1
abbrev j_P:=zG Qf 9 j_O
abbrev Qe:=9223372036854775807
abbrev QtJ:=(V 0x15a45c5d865a0423444c068b08838a5066d80c63d6552)
abbrev Qfi:=(V 0x15a45c5d865a0423444c068b08838a506)
abbrev QtK:=(V 0x6dc2e322026219e0c4)
abbrev QtL:=(V 0x6d861c2e322025e1a21630a00e200a)
abbrev QtM:=(V 439994119332836501)
abbrev QtN:=(V 50792822608286)
abbrev QrA:=(V 0x2c520224361c1847a200a496)
abbrev QrB:=(V 0x6dc2e322026219e0c4556)
abbrev QE:=0xfffffffffffffffffffffffff
abbrev QrC:=(V 0x6d871885e89e14b0880c610900a552592)
abbrev QrD:=(V 76363801387794)
abbrev QbV:=0xfffffffffffffffffffffffffffffffffffffff
abbrev QaI:zD:=⟨66537656189,1899,12,4729341189,61808315000,QbV,u_5,2441177602210,[(u_9,10),(57797512565,10),(49085156205,11),(65446874940,11),(66537652285,11),(66537656128,11),(971247225,9)]⟩
abbrev Qef:=zL QaI []
abbrev Qfj:=zS Qef 0 1
abbrev Qfk:=zG QaI 11 Qfj
abbrev QrE:=(V 329657990549991425)
abbrev QrF:=(V 0x4962e32201a21630a000a)
abbrev QrG:=(V 102344998838401)
abbrev QrH:=(V 0x2dd1d930e19a608002)
abbrev QrI:=(V 0x5d115d48c01858e28811a702)
abbrev Qag:=72057594037927935
abbrev QrJ:=(V 0x5d12dd15d4ce1da04835458c298106412)
abbrev QrK:=(V 102343937106772)
abbrev QrL:=(V 419139007105237844)
abbrev Qaw:=18014398509481983
abbrev QrM:=(V 0x5d114d44e4ce04e354)
abbrev QrN:=(V 0x5d158c48e14b1060082dd29819a)
abbrev QrO:=(V 0x8cb14744a5c87c73444c2808396)
abbrev QrP:=(V 0x74b68760a2c52011845d150d490)
abbrev QR:=1152921504606846975
abbrev QW:zD:=⟨u_O,1421,10,13321478,1058992,QR,QU,9595042,[(10119590,8),(u_q,8),(u_b,4),(u_a,6)]⟩
abbrev Qdy:=QV QW [63]
abbrev Qfl:=zS Qdy 0 1
abbrev Qdz:=zG QW 9 Qfl
abbrev Qfm:=zS Qdz 9 1
abbrev Qfn:=zG QW 8 Qfm
abbrev Qfo:=zS Qdz 18 1
abbrev Qfp:=zG QW 8 Qfo
abbrev QrQ:=(V 0x8c574b5d178460a49080168750d)
abbrev QrR:=(V 0x8c55d178461c49080169950d)
abbrev QrS:=(V 0x7456846c160020a24709c0d9)
abbrev QJ:=0xffffffffffffffffffffffff
abbrev QrT:=(V 0x22dd29c1d919a60830e)
abbrev QrU:=(V 0x7451444405c264b04a3464c868409c398504600010490)
abbrev QrV:=(V 632043565233039362)
abbrev QrW:=(V 0x8cb14644a5c87c60403444c2808092396)
abbrev Qfd:=(V 0x74b14644a5c86460403444c268b09839c50b)
abbrev QrX:=(V 0x2c518420228061c496)
abbrev QrY:=(V 632013680399717645)
abbrev QrZ:=(V 632012564800218381)
abbrev Qsa:=(V 632013680398095251)
abbrev Qsb:=(V 632012633486140306)
abbrev Qsc:=(V 0x74564b6856114403463805c24c8505480)
abbrev Qsd:=(V 0x8c51444405c27cb04a3464c8802096392)
abbrev Qse:=(V 0x8c51444415c27cb04a3474c8802096388)
abbrev Qsf:=(V 199601091042157580)
abbrev Qsg:=(V 18653710098965395)
abbrev Qsh:=(V 0x8c574b5d180168750d)
abbrev Qbl:=0x7ffffffffffffffffffffff
abbrev Qfe:=0x3fffffffffffffffffffffffffffffffffffff
abbrev Qsi:=(V 0x8c97475c878360148281b699519)
abbrev Qsj:=(V 154584603276570)
abbrev Qsk:=(V 0x1030022dd29b1d919a21840f30e)
abbrev Qsl:=(V 0x2d94585dc3464ca685201380504)
abbrev Qsm:=(V 0x7456436007021c928805b11a5d14cf48c58e)
abbrev Qsn:=(V 154309607888141)
abbrev Qso:=(V 0x5d12dd48e19a00260859029c)
abbrev Qsp:=(V 0x5d159048e0022dd29c19a)
abbrev Qsq:=(V 0x7456c170060214b0c710600825928219a)
abbrev Qsr:=(V 523943773405999321)
abbrev Qss:=(V 0x14d05108e00c7592c75d3)
abbrev Qst:=(V 0x7456846c16022c521c25918408a0c701c)
abbrev Qsu:=(V 0x16204a09c75f70a6476872de2801c62185e05804d8506)
abbrev Qsv:=(V 0x8e275f5e078460148281c699519)
abbrev Qsw:=(V 640177194681869192)
abbrev Qsx:=(V 0x8e214444a5d67de0403464d2388)
abbrev Qsy:=(V 0x7626846ca61c2df20124719915e0800d901c)
abbrev QaJ:zD:=⟨QcX,475,11,4585161991,20502806736,Ql,u_6,596519009,[(u_E,10),(Qcl,10),(23997187456,9),(u_F,8),(QcY,8)]⟩
abbrev Qeg:=zL QaJ []
abbrev Qfq:=zS Qeg 0 1
abbrev Qfr:=zG QaJ 10 Qfq
abbrev Qsz:=(V 0x5dc51a4d814404044a388346)
abbrev QsA:=(V 0x5dc2c444a51a2023824db1c3349)
abbrev QsB:=(V 0x5dc14444a4d8040346)
abbrev QsC:=(V 0x5dc15a4584ca048346)
abbrev QsD:=(V 0x5dc15a45b4ca048349)
abbrev QsE:=(V 0x5d64d214404044a388346)
abbrev QsF:=(V 420545898741269319)
abbrev QsG:=(V 0x11429341204834600e)
abbrev QbW:=36028797018963967
abbrev QsH:=(V 0x7106846d061610d0810d901328e20124d194)
abbrev QsI:=(V 0x5ca50449c2c7201199159080018)
abbrev QsJ:=(V 0x5ca5074c8144081456388347)
abbrev QsK:=(V 0x5ca5064c814408004045c39835a)
abbrev QsL:=(V 154240871605510)
abbrev QsM:=(V 154240888382727)
abbrev QsN:=(V 154240888407309)
abbrev QsO:=(V 0x88470a5907c564b4d180168750d)
abbrev QsP:=(V 0x8845907c565d4d180169d50d)
abbrev QsQ:=(V 154240888456473)
abbrev QsR:=(V 494307452735054020)
abbrev QsS:=(V 0x6d861c22025e1a20a00e200a)
abbrev QsT:=(V 23795595510598)
abbrev QsU:=(V 23795662594884)
abbrev QsV:=(V 0x68480120060a787899)
abbrev QsW:=(V 440262195102105610)
abbrev QsX:=(V 23795645817667)
abbrev QsY:=(V 23795645842249)
abbrev QsZ:=(V 0x6846c170060208a0c7106008259)
abbrev Qta:=(V 0x5c00a0968857dd78b81729c1d919921371665a613694)
abbrev Qtb:=(V 0x69480820e61378718d00171588928f103)
abbrev Qfs:=(V 0x6946d561620224318400a)
abbrev Qft:=(V 0x1544535d60483474ca)
abbrev Qfu:=(V 95777589607851216)
abbrev Qfv:=(V 23383177986886)
abbrev Qfw:=(V 23383245071172)
abbrev Qfx:=(V 0x50455c4ca2012590da3803d8346412)
abbrev Qfy:=(V 492424417486311815)
abbrev Qfz:=(V 0x55c25d0da3d84ca1cb048346297114412)
abbrev QfA:=(V 22283532108614)
abbrev QfB:=(V 22283733443412)
abbrev QfC:=(V 22283834106714)
abbrev QfD:=(V 0x14444a5d60403464d2)
abbrev QfE:=(V 0x1444565ca0423544c8)
abbrev QfF:=(V 0x14444a5dc0403464d8)
abbrev QfG:=(V 0x14445c5ca04235a4c8)
abbrev QdA:zD:=⟨u_9,2395,9,298059013,u_P,Qe,u_l,160842844100961,[(903089472,8),(1105,4),(5242900,4),(u_c,4),(4457553,5),(5244180,5),(u_G,5),(335545620,5)]⟩
abbrev QfH:=zL QdA []
abbrev QfI:=(V 0x6846ca61c2012471990800d901c)
abbrev QfJ:=(V 0x6846dc60a2012591870c4001)
abbrev QfK:=(V 0x6846dc6162022441940810d9013)
abbrev QfL:=(V 0x5044ca49c20119938035931841c)
abbrev QfM:=(V 0x55c2590da3d84ca048346114412)
abbrev QfN:=(V 0x14404000244a346308)
abbrev QfO:=(V 0x7c46454c080a68b506)
abbrev QfP:=(V 22283537965895)
abbrev QfQ:=(V 22283839955801)
abbrev QdZ:=(Nat.lor (Nat.shiftLeft 2342443691899625602 64) 585610922974906400)
abbrev QfR:=0x269a69a69a69a79e79e38e4924861861
abbrev Qi:zD:=⟨937168375,2523,11,298583303,638585072,Ql,QdZ,QfR,[(922750455,10),(u_Q,10),(391906775,10),(u_9,10),(u_R,7),(u_S,7),(374865942,7),(323749075,8),(391906752,8),(1170,4),(5242900,4),(u_T,4),(u_c,4),(1365,5),(3185,5),(4457553,5),(4719762,5),(5244180,5),(u_G,5),(306708498,5),(335545620,5)]⟩
abbrev QaK:=QV Qi [254,253,251,247,255]
abbrev QfS:=zS QaK 0 1
abbrev QfT:=zG Qi 10 QfS
abbrev QfU:=zS QaK 1 1
abbrev QfV:=zG Qi 10 QfU
abbrev QfW:=zS QaK 2 1
abbrev QfX:=zG Qi 10 QfW
abbrev QfY:=zS QaK 3 1
abbrev QfZ:=zG Qi 10 QfY
abbrev Qga:=zS QaK 4 1
abbrev QdB:=zG Qi 10 Qga
abbrev Qgb:=zS QdB 20 1
abbrev Qgc:=zG Qi 9 Qgb
abbrev Qgd:=zS QdB 21 1
abbrev Qge:=zG Qi 9 Qgd
abbrev Qgf:=(V 0x16110305b00f2df29b1d918d46040235a30e)
abbrev Qgg:=(V 156204794181077)
abbrev Qgh:=(V 151831847719951)
abbrev Qgi:=(V 0x1612e375f4602616c13c21df35a)
abbrev Qgj:=(V 0x8e279f1440015d6493)
abbrev Qgk:=(V 151805676860821)
abbrev Qgl:=(V 0x8a171b28f5951cd20e)
abbrev Qgm:=(V 0x76164370f2e31c526129115f10d)
abbrev Qgn:=10285355241453795
abbrev Qad:zD:=⟨50176122926,2461,11,4440375302,45735747624,QE,Qcm,Qgn,[(15267323918,8),(u_m,8),(47994552320,8),(50163875886,8),(50175934510,10),(Qcn,4),(QcZ,4),(15270993920,9),(45801971754,7)]⟩
abbrev QdC:=QV Qad [127]
abbrev Qgo:=zS QdC 0 1
abbrev Qeh:=zG Qad 10 Qgo
abbrev Qgp:=zS Qeh 0 1
abbrev Qgq:=zG Qad 9 Qgp
abbrev Qgr:=(V 330500353392394250)
abbrev Qgs:=(V 0x5db50358f49515908110d0132da20128e183)
abbrev Qgt:=(V 0x5db2d915a50320148f61118d00e)
abbrev Qgu:=(V 0x5db2da15950369920208149561b183013)
abbrev Qgv:=(V 0x5db2d915a48f18d00e61159529311471b)
abbrev Qgw:=(V 103032391217281)
abbrev QaL:zD:=⟨783999022,2445,10,145408006,638591016,Qe,u_8,41448773729,[(u_U,9),(771940398,9),(783810606,9),(783998976,8),(u_r,4),(u_V,4)]⟩
abbrev Qei:=zL QaL []
abbrev Qgx:=zS Qei 0 1
abbrev Qgy:=zG QaL 9 Qgx
abbrev Qgz:=(V 0x71568360f11400e29320125918d)
abbrev QgA:=(V 0x70f68361510d0810d901328e201259194)
abbrev QgB:=(V 0x88971b28f5957c71cd80820e)
abbrev QgC:=(V 0x88910371b5957c7808)
abbrev QgD:=(V 0x14910305b00f2c729b1d918d44840235a30e)
abbrev QgE:=(V 0x8c914344f5d57c7808)
abbrev QgF:=(V 49002410472917)
abbrev QaM:zD:=⟨511305630,1437,11,409584902,101720728,QJ,u_l,174239903529122,[(u_s,9),(238609280,9),(u_W,8),(234939278,8),(3728270,8),(7989150,10),(3146496,4),(u_f,4)]⟩
abbrev Qej:=zL QaM []
abbrev QgG:=zS Qej 0 1
abbrev QgH:=zG QaM 10 QgG
abbrev QgI:=(V 0x10300229b1d919a40f30e)
abbrev QgJ:=(V 0x8c37495cf78460a49080168750d)
abbrev QgK:=(V 0x8c37495db78460a49c801687519)
abbrev QgL:=(V 154172168975641)
abbrev QgM:=(V 154172185752858)
abbrev QgN:=(V 154240905233690)
abbrev QgO:=(V 0x1030c905b09529b2471d92137156d365a694)
abbrev QgP:=(V 0x229c1d919a41c359308)
abbrev QgQ:=(V 0x4200229c1da199416354313)
abbrev QgR:=(V 0x8c45ca456801507393)
abbrev QgS:=(V 631732533066736520)
abbrev QgT:=(V 0x10371b28f5951cd20e)
abbrev QgU:=(V 0x8c31444415c27c904a3474c8815096388)
abbrev QgV:=10003536769075492
abbrev QaN:zD:=⟨511305630,1438,11,409584902,101720728,QJ,Qcm,QgV,[(u_n,7),(u_d,7),(u_g,7),(3145740,4),(u_r,4),(u_V,4),(u_W,9),(u_U,9),(7866270,8)]⟩
abbrev Qek:=zL QaN []
abbrev QgW:=zS Qek 0 1
abbrev QgX:=zG QaN 10 QgW
abbrev QaO:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev QgY:=(V 0x2c531018400a496202)
abbrev QgZ:=(V 0x44f1432c95db59c49851a)
abbrev Qha:=(V 103376072581272)
abbrev Qhb:=(V 103376089378963)
abbrev Qhc:=(V 0x72065f6a18a181b114053095)
abbrev Qhd:=(V 0x5e04822e121518315e)
abbrev Qhe:=(V 0x5e051a4822e121b18315e098)
abbrev Qhf:=(V 0x11a05b01c2821c319a408349302)
abbrev Qhg:=(V 0x11a05b0182a01e119e402343318)
abbrev Qhh:=(V 0x11a05801c2a01de1a2408362320)
abbrev Qhi:=(V 115752949605906)
abbrev Qhj:=(V 0x5ce50d4cf14d08f05544f395343)
abbrev Qhk:=(V 0x5ce50d4d114d09104e)
abbrev Qhl:=(V 0x5ce1544484cc052346)
abbrev Qhm:=(V 0x5ce1544484c804e34b)
abbrev Qhn:=(V 0x5ce15a4484cc058346)
abbrev Qho:=(V 0x2022c530f61b495183)
abbrev Qhp:=(V 0x44e38f2da1d921b5c24c1503)
abbrev Qhq:=(V 0x5c85074ca14708a05644a396344)
abbrev Qhr:=(V 0x5c85064ca15a09805c458380344)
abbrev Qhs:=(V 0x80868750608a7c74d805c786016)
abbrev Qht:=(V 0x5825044c148028840e)
abbrev Qhu:=(V 0x61c2202611a20a00e100a)
abbrev Qhv:=(V (Nat.lor (Nat.shiftLeft 29632802329068161 64) 6379762497151328790))
abbrev Qhw:=(V 0x6e0708602889783106)
abbrev Qhx:=(V 0x6946e07086028158897830930df107001216187)
abbrev Qhy:=(V 0x6946c8602215183092)
abbrev Qhz:=(V 0x6946c860221724b1850920c5)
abbrev QhA:=(V 0x7da79480865d61768b4d7506)
abbrev QhB:=(V 0x7da79480265d6176854db495503)
abbrev QhC:=(V 0x2200a07595d32df1476d855225e0c661c4961a200a)
abbrev QhD:=(V 0x2200a07595d32df1472610e161c4961a200a)
abbrev QhE:=(V 0x7c378480164960a6874cf49050d)
abbrev QhF:=(V 0x6836c160220125918308f0cd00e)
abbrev QhG:=(V 0x6846c160221c25918408a0c701c)
abbrev QhH:=(V 0x6846c160221c2591840900cd00e)
abbrev QhI:=(V 0x7c378480164960a6874db49c509)
abbrev QhJ:=(V 0xda1140482592937153d8412346380)
abbrev QhK:=(V 0xda1140602592931df2207156613d841235e380)
abbrev QhL:=(V 0xda1140602592931df2206dc7166626943d841235e380)
abbrev QhM:=(V 0x25f1d92812130e105b1210956e065a715694)
abbrev QhN:=(V 0x8df75914d4415d300c08e)
abbrev QhO:=(V 0x8df14d4415d37e104f3434d508e)
abbrev QhP:=(V 0x8df75914d5d30517a161b00f49508e)
abbrev QhQ:=(V 0x2df1615e02811038a1582213095)
abbrev QhR:=(V 0x1d986325d3d10c55578a329b411105597)
abbrev QhS:=(V 639358939036913676)
abbrev QhT:=(V 0x75f2e31614601df05b35a22008f261)
abbrev QhU:=(V 0x8df75914d05100c08e)
abbrev QhV:=(V 0x75f6a16202d921b1a15c1503482)
abbrev QhW:=10575210839689315
abbrev Qar:zD:=⟨51266908207,2909,12,4457418759,46809489448,QaO,Qcm,QhW,[(Qco,9),(u_C,11),(u_m,8),(51266908160,11),(49404182574,7),(45812981802,8),(51254587439,11),(50478379008,8),(Qck,7)]⟩
abbrev QdD:=QV Qar [255]
abbrev QhX:=zS QdD 0 1
abbrev QhY:=zG Qar 11 QhX
abbrev QhZ:=(V 0x2591df2932010da060114661715)
abbrev Qia:=(V 0x2591df19f2932010da0600201146dc662613716694)
abbrev Qib:=(V 615147848823765000)
abbrev Qic:=(V 0x8c944a5c87c33444c2815396)
abbrev Qid:=(V 0x2590da55c0484ca114)
abbrev Qie:=(V 0x2591df2932010da0601146dc662716694)
abbrev Qif:=(V 0x8da7595db794613495808687509)
abbrev Qig:=(V 0x8da5db79461b495802685503)
abbrev Qih:=(V 0x69951921b09c75f5e02e11626474db1c904a6ca55c2430c4)
abbrev Qii:=(V 0x75961c2df2202611a21470a00e100a5d3496)
abbrev Qij:=(V 0x11915f0c729b2e1762)
abbrev Qik:=(V 0x29311471504864918d00e60f490683)
abbrev Qil:=(V 0x88d71128e58f7d965d1da4db801685202503)
abbrev Qim:=(V 0x88d71128e5907d965d1da4d1801685202504)
abbrev Qin:=(V 0x88470a58a7c36494db801687509)
abbrev Qio:=(V 0x10d29170f1477490d9)
abbrev Qip:=(V 0x88d70f5907c76494ca801683504)
abbrev Qiq:=(V 0x74d6d170f60e1470cb1090082d924d29119a)
abbrev Qir:=(V 560571401765414920)
abbrev Qis:=(V 0x7016456848877cb80a10d051090)
abbrev Qit:=(V 0x7016436848877c980a10305b09b)
abbrev Qiu:=(V 0x7016456838857dd81b10d05108f)
abbrev Qiv:=(V 138771955496151)
abbrev Qiw:=(V 0x8df75914d5d30517a261c01049608e)
abbrev Qix:=(V 0x8df1474415d37e204a3444d6088388)
abbrev Qiy:=(V 134215734719637)
abbrev Qiz:=(V 0x7c778d80164960f6834ca490504)
abbrev QiA:=(V 0x8d97475c179a60848281b689503)
abbrev QiB:=(V 0x8d95db78d61148f801685503)
abbrev QiC:=(V 0x8d915a45b7c764b04834978961b00e30f)
abbrev QiD:=(V 0x6dc1df2e32202623d00c4)
abbrev QiE:=(V 0x88371b58f7c565d4d180169d50d)
abbrev QiF:=(V 0x88d71128c5907c764b1c64cc801685200504)
abbrev QiG:=(V 0x8cd44e5d07d935a4dc801382504)
abbrev QiH:=(V 0x74d44c5ce6473464c8687398507)
abbrev QiI:=(V 0x7454405c264b3464c8685398505)
abbrev QiJ:=(V 0x14d05100c08e2c7759)
abbrev QiK:=(V (Nat.lor (Nat.shiftLeft 0x35e4583804121df2d919e20129 64) 3919090824000176404))
abbrev QiL:=(V 511176564491980810)
abbrev QiM:=(V 0x7126946d56161060880c900a)
abbrev QiN:=(V 0x59029c5d12dd48e00219a608)
abbrev QiO:=(V 0x5d014444a4cc040346)
abbrev QiP:=(V 0x5d014445c4ce04235a)
abbrev QiQ:=(V 0x40c10671828059214b088)
abbrev QiR:=(V 0x40c10d71128e58c4581592da5d838008169920150d31201318d)
abbrev QiS:=(V 310799097300911574)
abbrev QiT:=(V 0x59012229c5510e325d3d74ce0601da354)
abbrev QiU:=(V 0x59010d28e7115d11592da490013194611)
abbrev QiV:=(V 0x5d016245c4ce06035a)
abbrev QiW:=(V 0x40f88971b5957c78cb808)
abbrev QiX:=(V 0x3cc3464583804122462d92012936d8685717552504)
abbrev QiY:=(V 66805102904658)
abbrev QiZ:=(V 0x58e10d29170c5c8147746482001187601)
abbrev Qja:=(V 0x58e11a2887025d115d48c018)
abbrev Qjb:=(V 0x38c68664774b608080)
abbrev Qjc:=(V 0x44c3902c620a5c04c1504)
abbrev Qjd:=(V 0x5cc1464584ce04835a)
abbrev Qje:=11151630833948769
abbrev Qai:zD:=⟨937393655,3483,12,298800391,638593264,Qfe,Qcm,Qje,[(903306613,11),(937390135,11),(869219571,11),(937393600,11),(u_7,10),(79059,7),(u_X,7),(143395,5),(u_t,5)]⟩
abbrev Qel:=zL Qai []
abbrev Qjf:=zS Qel 0 1
abbrev Qem:=zG Qai 11 Qjf
abbrev Qjg:=zS Qem 1 1
abbrev Qjh:=zG Qai 10 Qjg
abbrev Qji:=(V 0x3464583804122d9201293685717114)
abbrev Qjj:=(V 0x3803464583d268564b6d75044ca5dc5564900480c4)
abbrev Qjk:=(V 75603345532370)
abbrev Qjl:=(V 0x44c75e2c65c065f4c13906a220a504)
abbrev Qjm:=(V 0x40c10629258030e008194482)
abbrev Qjn:=(V 0x40c10d28c58e30000118d482382093213)
abbrev Qjo:=(V 0x15e05800c08c2df1d918d21876366361169e46035e30e)
abbrev Qjp:=(V 0x2592932010da114715)
abbrev Qjq:=(V 0x14d05108e01075961c2df1e32201a25d3496)
abbrev Qjr:=(V 0x45834638064b6852015dc4ca504490)
abbrev Qjs:=(V 0x15e1060922e22165e0)
abbrev Qjt:=(V 0x15f1070010932e21872165e0493)
abbrev Qju:=(V 0x75f2de1625e06471c604a4c868621809c50670a280580)
abbrev Qjv:=(V 0x15f10d0010932e128f1832155e058e493)
abbrev Qjw:=(V 24070607676244)
abbrev Qjx:=(V 24070607700826)
abbrev Qjy:=(V 24276766118740)
abbrev Qjz:=(V 24276766143322)
abbrev QdE:zD:=⟨16361779215,989,10,4448899079,11912880136,QJ,u_5,2652789938403,[(u_Y,7),(Qda,7),(16110120975,9),(u_Z,4),(Qbm,4),(Qcn,4),(QcZ,4)]⟩
abbrev QjA:=zL QdE []
abbrev QjB:=(V 604165987797583190)
abbrev QjC:=(V 24139327157076)
abbrev QjD:=(V 147501461865814)
abbrev QjE:=(V 24345485599572)
abbrev QjF:=(V 24345485624154)
abbrev QK:zD:=⟨25088062912,1502,10,4585248000,20502814912,Ql,u_l,169778557360355,[(u_Y,7),(Qbn,7),(25088061440,9),(u_Z,4),(Qbm,4),(u_H,4),(21480079360,4),(21810380800,4)]⟩
abbrev Qbd:=QV QK [239,223,191,127,255]
abbrev QjG:=zS Qbd 0 1
abbrev QjH:=zG QK 9 QjG
abbrev QjI:=zS Qbd 1 1
abbrev QjJ:=zG QK 9 QjI
abbrev QjK:=zS Qbd 3 1
abbrev QjL:=zG QK 9 QjK
abbrev QjM:=zS Qbd 4 1
abbrev QjN:=zG QK 9 QjM
abbrev QjO:=(V 0x15f10d0010932e229018d2165e058e493)
abbrev QjP:=(V 147475289408854)
abbrev QjQ:=(V 0x2df24718d20115e0cd00c08c7626ca610684)
abbrev QX:zD:=⟨Qcp,1487,10,4300035335,20402151632,QJ,u_l,156236457339302,[(u_Z,4),(u_H,4),(21480079360,4),(u_F,8),(u_u,8),(Qdb,8),(Qdc,9),(Qcq,7)]⟩
abbrev QbB:=QV QX [239,223,191,127,255]
abbrev QjR:=zS QbB 0 1
abbrev QjS:=zG QX 9 QjR
abbrev QjT:=zS QbB 1 1
abbrev QjU:=zG QX 9 QjT
abbrev QjV:=zS QbB 4 1
abbrev QjW:=zG QX 9 QjV
abbrev QjX:=(V 134304100320406)
abbrev QjY:=(V 0x15e1060982e221c5e059c49851a)
abbrev QjZ:=(V 0x15e05200c46035430e)
abbrev Qka:=(V 98522307956679426)
abbrev Qkb:=(V 0x15e05800c46035a30e)
abbrev Qkc:=(V 0x16205601046035430e)
abbrev Qkd:=(V 0x2df1624601d905c35a29c402)
abbrev Qke:=(V 0x2de1625e000a48821809c51a)
abbrev Qkf:=(V 0x2df24719920115e0d90180987626ca61c684)
abbrev Qkg:=(V 0x2df15e7624602470c66ca3c818d00c61030e20108e684)
abbrev QcA:=0xfffffffffffffffffffffffffffffffffff
abbrev Qkh:=0x249659a69e79e79e88e4924925861861
abbrev Qb:zD:=⟨25088062935,1503,12,4585248007,20502814928,QcA,QdZ,Qkh,[(QcX,11),(25088061463,11),(25088062912,11),(Qcp,11),(u_Y,7),(Qdd,8),(u_F,8),(Qcr,8),(u_u,8),(u_E,9),(21810380800,4),(5370040320,5),(5452595205,5),(5452615680,5),(6544687104,5),(Qde,5),(u_v,6),(u_I,6),(Qcq,7),(QcY,7),(24696157655,8)]⟩
abbrev QaP:=QV Qb [479,447,383,255,511]
abbrev Qki:=zS QaP 0 1
abbrev Qal:=zG Qb 11 Qki
abbrev Qkj:=zS Qal 0 1
abbrev Qkk:=zG Qb 10 Qkj
abbrev Qkl:=zS Qal 1 1
abbrev Qkm:=zG Qb 10 Qkl
abbrev Qkn:=zS Qal 2 1
abbrev Qko:=zG Qb 10 Qkn
abbrev Qkp:=zS Qal 4 1
abbrev Qkq:=zG Qb 10 Qkp
abbrev Qkr:=zS Qal 5 1
abbrev Qks:=zG Qb 10 Qkr
abbrev Qkt:=zS Qal 7 1
abbrev Qku:=zG Qb 10 Qkt
abbrev Qkv:=zS Qal 8 1
abbrev Qkw:=zG Qb 10 Qkv
abbrev Qkx:=zS Qal 12 1
abbrev Qky:=zG Qb 10 Qkx
abbrev Qkz:=zS Qal 13 1
abbrev QkA:=zG Qb 10 Qkz
abbrev QkB:=zS QaP 1 1
abbrev Qam:=zG Qb 11 QkB
abbrev QkC:=zS Qam 0 1
abbrev QkD:=zG Qb 10 QkC
abbrev QkE:=zS Qam 1 1
abbrev QkF:=zG Qb 10 QkE
abbrev QkG:=zS Qam 2 1
abbrev QkH:=zG Qb 10 QkG
abbrev QkI:=zS Qam 4 1
abbrev QkJ:=zG Qb 10 QkI
abbrev QkK:=zS Qam 5 1
abbrev QkL:=zG Qb 10 QkK
abbrev QkM:=zS Qam 7 1
abbrev QkN:=zG Qb 10 QkM
abbrev QkO:=zS Qam 8 1
abbrev QkP:=zG Qb 10 QkO
abbrev QkQ:=zS Qam 10 1
abbrev QkR:=zG Qb 10 QkQ
abbrev QkS:=zS Qam 11 1
abbrev QkT:=zG Qb 10 QkS
abbrev QkU:=zS QaP 2 1
abbrev QkV:=zG Qb 11 QkU
abbrev QkW:=zS QaP 3 1
abbrev QcB:=zG Qb 11 QkW
abbrev QkX:=zS QcB 0 1
abbrev QkY:=zG Qb 10 QkX
abbrev QkZ:=zS QcB 1 1
abbrev Qla:=zG Qb 10 QkZ
abbrev Qlb:=zS QcB 11 1
abbrev Qlc:=zG Qb 10 Qlb
abbrev Qld:=zS QaP 4 1
abbrev QS:=zG Qb 11 Qld
abbrev Qle:=zS QS 0 1
abbrev Qen:=zG Qb 10 Qle
abbrev Qlf:=zS Qen 13 1
abbrev Qlg:=zG Qb 9 Qlf
abbrev Qlh:=zS QS 1 1
abbrev Qli:=zG Qb 10 Qlh
abbrev Qlj:=zS QS 2 1
abbrev Qlk:=zG Qb 10 Qlj
abbrev Qll:=zS QS 5 1
abbrev Qlm:=zG Qb 10 Qll
abbrev Qln:=zS QS 6 1
abbrev Qlo:=zG Qb 10 Qln
abbrev Qlp:=zS QS 7 1
abbrev Qlq:=zG Qb 10 Qlp
abbrev Qlr:=zS QS 8 1
abbrev Qls:=zG Qb 10 Qlr
abbrev Qlt:=zS QS 9 1
abbrev Qlu:=zG Qb 10 Qlt
abbrev Qlv:=zS QS 10 1
abbrev Qlw:=zG Qb 10 Qlv
abbrev Qlx:=zS QS 11 1
abbrev Qly:=zG Qb 10 Qlx
abbrev Qlz:=zS QS 12 1
abbrev QlA:=zG Qb 10 Qlz
abbrev QlB:=zS QS 13 1
abbrev QlC:=zG Qb 10 QlB
abbrev QlD:=zS QS 15 1
abbrev QlE:=zG Qb 10 QlD
abbrev QlF:=zS QS 17 1
abbrev QlG:=zG Qb 10 QlF
abbrev QlH:=zS QS 18 1
abbrev QlI:=zG Qb 10 QlH
abbrev QlJ:=zS QS 20 1
abbrev QlK:=zG Qb 10 QlJ
abbrev QlL:=zS QS 25 1
abbrev QlM:=zG Qb 10 QlL
abbrev QlN:=(V 0x8d975f14d5c179a62000e48281c6a2090504)
abbrev QlO:=(V 0x8d915a4585dc7c70483464ca808380504)
abbrev QlP:=(V 0x7596d861c2df22025e1a21470a00e200a)
abbrev QlQ:=(V 0x6946d571661379f001187)
abbrev QlR:=(V 0x6946d361224708e0cd00c)
abbrev QlS:=(V 0x6946d361222025f19e08e0cd00c)
abbrev QlT:=(V 0x6946d261622025e1a20a00e200a)
abbrev QlU:=(V 0x6946d361622025f1a20a00c700a)
abbrev QlV:=(V 0x6946d361622025f1a208e0cd010)
abbrev QlW:=(V 80640713724687)
abbrev QlX:=(V 0x69420e61379f18d0017158a128f103)
abbrev QlY:=(V 0x69461379f187001716)
abbrev QlZ:=(V 0x69420e61379f18d001716290)
abbrev Qma:=(V 474124077235728385)
abbrev Qmb:=(V 0x6946d56162202611a20a00e100a)
abbrev Qmc:=(V 0x5d02cd44e5042013824dc1d935a)
abbrev Qmd:=(V 102276275650689)
abbrev Qme:=(V 0x89971b29859b7c76491c64d8801683200504)
abbrev Qmf:=(V 0x41889911a71b3467c7048649380808683)
abbrev Qmg:=(V 0x40e89a1147207d905338c81809269e)
abbrev Qmh:=(V 0x58e10d28f70c5c81472c9746482001183601)
abbrev Qmi:=(V 0x5ce15a4424cf05b343)
abbrev Qmj:=(V 0x4502e21445d619e220)
abbrev Qmk:=(V 0x5d01624564ce060354)
abbrev Qml:=0xffffffffffffffffff
abbrev Qmm:=(V 0x7c978381b6476016874c8482507)
abbrev Qmn:=(V 0x68360f20125918d00e)
abbrev Qmo:=(V 22627414737754)
abbrev Qmp:=(V 0x14345b5cf04235a4ce)
abbrev Qmq:=(V 0x14945b5cf04835a4ce)
abbrev QdF:zD:=⟨503441310,1431,9,402769158,100672152,Qe,u_l,156444814366882,[(u_o,7),(u_n,7),(40970,4),(u_r,4),(u_f,4),(201375756,5),(201376512,5),(u_d,6)]⟩
abbrev Qmr:=zL QdF []
abbrev Qms:=(V 93806989728298176)
abbrev Qmt:=(V 93806989761852610)
abbrev Qmu:=(V 0x14d44e5cc0533544d2)
abbrev Qmv:=(V 0x3d01df26219e2200c4556)
abbrev Qmw:=(V 93807058447779008)
abbrev Qmx:=(V 93807058481333442)
abbrev Qmy:=(V 0x14d44e5d00533544d6)
abbrev Qmz:=(V 0x2cd44c5ce3464c8392)
abbrev QmA:=(V 0x3d01df19e262220556)
abbrev QmB:=(V 0x4cc1de3460524901a230a01658e2a0408114)
abbrev QmC:=(V 22902074585940)
abbrev QmD:=(V 0x4d01e234405648c19e30058e2a0402114)
abbrev QmE:=585610922974906400
abbrev QmF:=641083832687794273
abbrev Qae:zD:=⟨Qcp,1515,10,4300035335,20402151632,QJ,QmE,QmF,[(Qdc,9),(6125015,9),(Qdf,9),(73746,4),(1597440,4),(77843,5),(90134,5),(1863680,5),(5857280,5),(Qdg,7)]⟩
abbrev QcC:=QV Qae [239,223,191,127,255]
abbrev QmG:=zS QcC 0 1
abbrev QmH:=zG Qae 9 QmG
abbrev QmI:=zS QcC 4 1
abbrev QmJ:=zG Qae 9 QmI
abbrev QmK:=(V 22764786582356)
abbrev QmL:=(V 0x2dd15d4571da048354298106412)
abbrev QmM:=(V 0x2dd4571da04235429c416)
abbrev QmN:=(V 523930493539336348)
abbrev QaQ:zD:=⟨u_9,1371,9,298059013,u_P,Qe,u_5,2511004916065,[(u_J,8),(u_w,4),(u_b,4),(u_e,6),(886046772,6),(u_h,7),(822086769,5)]⟩
abbrev Qeo:=zL QaQ []
abbrev QmO:=zS Qeo 4 1
abbrev QmP:=zG QaQ 8 QmO
abbrev QmQ:=(V 0x6946d5716613001187)
abbrev QmR:=(V 0x7d979a81b6476086894c1482503)
abbrev QmS:=(V 0x1591070130812da2881942015dc581481507)
abbrev QmT:=(V 560549273001899157)
abbrev QmU:=(V 22489657062228)
abbrev QmV:=(V 22627096023892)
abbrev QmW:=(V 22627096048474)
abbrev QmX:=(V 0x2c944a5c81c33444c2215396)
abbrev QmY:=(V 0x6c17006020c710600825928219a)
abbrev QmZ:=(V 0x581dd35a185302211)
abbrev Qna:=(V 22421205975898)
abbrev Qnb:=(V 0x1464585c004835a4c2)
abbrev Qnc:=(V 0x1464585cc04835a4ce)
abbrev Qnd:=(V 0x6d870c6000d910d00125d291185)
abbrev Qne:=(V 0x3464583802d9201685)
abbrev QL:zD:=⟨u_7,2455,9,16929031,637544672,Qz,u_8,37104011617,[(654471207,8),(83886400,4),(83886405,5),(u_t,5),(587345955,6),(587348195,7)]⟩
abbrev Qbe:=QV QL [126,125,123,119,127]
abbrev Qnf:=zS Qbe 0 1
abbrev Qng:=zG QL 8 Qnf
abbrev Qnh:=zS Qbe 1 1
abbrev Qni:=zG QL 8 Qnh
abbrev Qnj:=zS Qbe 2 1
abbrev Qnk:=zG QL 8 Qnj
abbrev Qnl:=zS Qbe 4 1
abbrev Qnm:=zG QL 8 Qnl
abbrev Qnn:=(V 0x2dd15d4571da0483544ce29810641258c)
abbrev Qno:=(V 76348449440974)
abbrev Qnp:=37479099070394009632
abbrev Qnq:=42164272466835675233
abbrev Qaf:zD:=⟨664697319,479,10,26104071,638593248,Ql,Qnp,Qnq,[(10385895,9),(664537575,9),(u_x,9),(u_7,9),(u_i,4),(u_w,4),(u_b,4),(9052194,5),(9584676,5),(u_K,6),(u_e,6)]⟩
abbrev QcD:=QV Qaf [254,253,251,247,239,255]
abbrev Qnr:=zS QcD 4 1
abbrev Qns:=zG Qaf 9 Qnr
abbrev Qnt:=zS QcD 5 1
abbrev Qnu:=zG Qaf 9 Qnt
abbrev Qnv:=(V 0x74b2c71464485ca64705835a4dc68621808038050400c490)
abbrev Qnw:=(V 147544025666903)
abbrev Qnx:=(V 0x2e375f15e4601df05835a19e302220)
abbrev Qny:=(V 24414205080404)
abbrev Qnz:=(V 0x6846dc7106160810d910d01320124d28e194)
abbrev QnA:=(V 561674966750581975)
abbrev QnB:=(V 22420937581396)
abbrev QnC:=(V 22764534985556)
abbrev QnD:=(V 0x14604001244a344316)
abbrev QnE:=(V 91766908112970498)
abbrev QnF:=(V 0x14604001844a34431c)
abbrev QnG:=(V 0x14644a5c80403444c2)
abbrev QnH:=(V 0x1464485ca0523544d6)
abbrev QnI:=(V 0x14b4485ca04a3544d6)
abbrev QnJ:=10293942005422434
abbrev QnK:=(V 0x2d915a5dc20150461118d00e490293)
abbrev QnL:=(V 0x511cb64535d00c60c09020a68439c)
abbrev QnM:=(V 0x511dd64534b00e19a60230809021c68438a)
abbrev QnN:=(V 0x511e365d34500c19e08e220)
abbrev QnO:=(V 0x511dd66334b00e19a62030809021c6a238a)
abbrev QnP:=(V 0x6d186324b0c560c710)
abbrev QnQ:=(V 0x4d01e234405c48c19e30001858e2a040211a)
abbrev QnR:=(V 0x4cc1de3460584901a230a01c58e2a040811a)
abbrev QdG:zD:=⟨57797729653,3443,10,4580398341,53217331312,Ql,u_5,2443358906530,[(Qbo,8),(Qbp,8),(40349356069,8),(56707206400,8),(52613553265,7),(22900985877,7),(22900987200,7)]⟩
abbrev QnS:=zL QdG []
abbrev QnT:=(V 0x7d979a81c61c6a24c1482504)
abbrev QnU:=(V 97185583003354304)
abbrev QnV:=(V 0x6456846017027dd8027858841cb20a18b057096013114)
abbrev QnW:=(V 0x6836c26012022431990950d4013)
abbrev QnX:=(V 0x7c578380265d61b4d7495)
abbrev QnY:=(V 0x7e37a265d61c4d7496)
abbrev QnZ:=(V 0x16205c00a46035a308)
abbrev QaR:zD:=⟨57811406197,3419,10,4593026309,53218379888,QE,u_8,40358258915,[(u_D,7),(Qdh,7),(u_F,8),(Qcr,8),(Qdi,5),(5453905920,5)]⟩
abbrev Qep:=zL QaR []
abbrev Qoa:=zS Qep 3 1
abbrev Qob:=zG QaR 9 Qoa
abbrev Qd:zD:=⟨392000983,1487,10,u_j,386932944,Ql,u_6,596523235,[(357827925,7),(374867350,7),(374956054,7),(119304640,7),(318846163,7)]⟩
abbrev QaS:=QV Qd [239,223,191,127,255]
abbrev Qoc:=zS QaS 0 1
abbrev Qod:=zG Qd 9 Qoc
abbrev Qoe:=zS QaS 1 1
abbrev Qof:=zG Qd 9 Qoe
abbrev Qog:=zS QaS 2 1
abbrev Qoh:=zG Qd 9 Qog
abbrev Qoi:=zS QaS 3 1
abbrev Qoj:=zG Qd 9 Qoi
abbrev Qok:=zS QaS 4 1
abbrev Qas:=zG Qd 9 Qok
abbrev Qol:=zS Qas 8 1
abbrev Qom:=zG Qd 8 Qol
abbrev Qon:=zS Qas 20 1
abbrev Qoo:=zG Qd 8 Qon
abbrev Qop:=zS Qas 26 1
abbrev Qoq:=zG Qd 8 Qop
abbrev Qor:=zS Qas 28 1
abbrev Qos:=zG Qd 8 Qor
abbrev Qot:=zS Qas 29 1
abbrev Qou:=zG Qd 8 Qot
abbrev Qov:=zS Qas 31 1
abbrev Qow:=zG Qd 8 Qov
abbrev Qox:=zS Qas 41 1
abbrev Qoy:=zG Qd 8 Qox
abbrev Qoz:=zS Qas 53 1
abbrev QoA:=zG Qd 8 Qoz
abbrev Qea:=0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j_m:j_l.all (zF Qf 9)=true:=by
 apply Qc [16,9]
 refine ⟨?_,?_,(show (List.drop 25 j_l).all (zF Qf 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j_p:j_o.all (zF Qf 9)=true:=by
 apply Qc [9,3,3,10,9]
 refine ⟨?_,?_,?_,?_,?_,(show (List.drop 34 j_o).all (zF Qf 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j_s:j_r.all (zF Qf 9)=true:=by
 apply Qc [20,8]
 refine ⟨?_,?_,(show (List.drop 28 j_r).all (zF Qf 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j_v:j_u.all (zF Qf 9)=true:=by
 apply Qc [15,22]
 refine ⟨?_,?_,(show (List.drop 37 j_u).all (zF Qf 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j_y:j_x.all (zF Qf 9)=true:=by
 apply Qc [16,9]
 refine ⟨?_,?_,(show (List.drop 25 j_x).all (zF Qf 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j_B:j_A.all (zF Qf 9)=true:=by
 apply Qc [8,10,10]
 refine ⟨?_,?_,?_,(show (List.drop 28 j_A).all (zF Qf 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j_E:j_D.all (zF Qf 9)=true:=by
 apply Qc [15,5]
 refine ⟨?_,?_,(show (List.drop 20 j_D).all (zF Qf 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j_H:j_G.all (zF Qf 9)=true:=by
 apply Qc [15,11]
 refine ⟨?_,?_,(show (List.drop 26 j_G).all (zF Qf 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j_K:j_J.all (zF Qf 9)=true:=by
 apply Qc [13,11]
 refine ⟨?_,?_,(show (List.drop 24 j_J).all (zF Qf 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j_N:j_M.all (zF Qf 9)=true:=by
 apply Qc [12,9]
 refine ⟨?_,?_,(show (List.drop 21 j_M).all (zF Qf 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j_Q:j_P.all (zF Qf 9)=true:=by
 apply Qc [4,12]
 refine ⟨?_,?_,(show (List.drop 16 j_P).all (zF Qf 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j_R:j_j.all (zF Qf 10)=true:=by
 apply Qc [1,1,1,1,1,1,3,1,1,1,2,1,1,1,1,1,1,1,2,1,1,4,8,1]
 refine ⟨zJ Qf 7 j_k j_m,?_,zJ Qf 7 j_n j_p,zJ Qf 7 j_q j_s,?_,?_,?_,?_,zJ Qf 7 j_t j_v,zJ Qf 7 j_w j_y,?_,?_,zJ Qf 7 j_z j_B,zJ Qf 7 j_C j_E,zJ Qf 7 j_F j_H,zJ Qf 7 j_I j_K,?_,zJ Qf 7 j_L j_N,?_,zJ Qf 7 j_O j_Q,?_,?_,?_,?_,(show (List.drop 38 j_j).all (zF Qf 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j_S:j_h.all (zF Qf 11)=true:=by
 apply Qc [1]
 refine ⟨zJ Qf 8 j_i j_R,(show (List.drop 1 j_h).all (zF Qf 11)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j_T:zH Qf []:=Qj Qf [] j_h j_S
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QtO:Qfk.all (zF QaI 11)=true:=by
 apply Qc [5,2]
 refine ⟨?_,?_,(show (List.drop 7 Qfk).all (zF QaI 11)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QtP:Qef.all (zF QaI 12)=true:=by
 apply Qc [1]
 refine ⟨zJ QaI 9 Qfj QtO,(show (List.drop 1 Qef).all (zF QaI 12)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QtQ:Qfn.all (zF QW 8)=true:=by
 apply Qc [19,18]
 refine ⟨?_,?_,(show (List.drop 37 Qfn).all (zF QW 8)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QtR:Qfp.all (zF QW 8)=true:=by
 apply Qc [21,3]
 refine ⟨?_,?_,(show (List.drop 24 Qfp).all (zF QW 8)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QtS:Qdz.all (zF QW 9)=true:=by
 apply Qc [1,3,2,1,2,1,1,5,2,1,1,1,3,5,3,4,2,5,1]
 refine ⟨?_,?_,?_,?_,?_,zJ QW 6 Qfm QtQ,?_,?_,?_,zJ QW 6 Qfo QtR,?_,?_,?_,?_,?_,?_,?_,?_,?_,(show (List.drop 44 Qdz).all (zF QW 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QtT:Qdy.all (zF QW 10)=true:=by
 apply Qc [1]
 refine ⟨zJ QW 7 Qfl QtS,(show (List.drop 1 Qdy).all (zF QW 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QtU:zH QW []:=Qj QW [] Qdy QtT
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QtV:Qfr.all (zF QaJ 10)=true:=by
 apply Qc [6,9]
 refine ⟨?_,?_,(show (List.drop 15 Qfr).all (zF QaJ 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QtW:Qeg.all (zF QaJ 11)=true:=by
 apply Qc [1]
 refine ⟨zJ QaJ 8 Qfq QtV,(show (List.drop 1 Qeg).all (zF QaJ 11)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QtX:QfH.all (zF QdA 9)=true:=by
 apply Qc [4,1]
 refine ⟨?_,?_,(show (List.drop 5 QfH).all (zF QdA 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QtY:QfT.all (zF Qi 10)=true:=by
 apply Qc [10,7]
 refine ⟨?_,?_,(show (List.drop 17 QfT).all (zF Qi 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QtZ:QfV.all (zF Qi 10)=true:=by
 apply Qc [11,3]
 refine ⟨?_,?_,(show (List.drop 14 QfV).all (zF Qi 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qua:QfX.all (zF Qi 10)=true:=by
 apply Qc [6,12,2]
 refine ⟨?_,?_,?_,(show (List.drop 20 QfX).all (zF Qi 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qub:QfZ.all (zF Qi 10)=true:=by
 apply Qc [10,5]
 refine ⟨?_,?_,(show (List.drop 15 QfZ).all (zF Qi 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Quc:Qgc.all (zF Qi 9)=true:=by
 apply Qc [26,2]
 refine ⟨?_,?_,(show (List.drop 28 Qgc).all (zF Qi 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qud:Qge.all (zF Qi 9)=true:=by
 apply Qc [24,7]
 refine ⟨?_,?_,(show (List.drop 31 Qge).all (zF Qi 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Que:QdB.all (zF Qi 10)=true:=by
 apply Qc [1,6,8,5,1,1,7,2]
 refine ⟨?_,?_,?_,?_,zJ Qi 7 Qgb Quc,zJ Qi 7 Qgd Qud,?_,?_,(show (List.drop 31 QdB).all (zF Qi 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Quf:QaK.all (zF Qi 11)=true:=by
 apply Qc [1,1,1,1,1]
 refine ⟨zJ Qi 8 QfS QtY,zJ Qi 8 QfU QtZ,zJ Qi 8 QfW Qua,zJ Qi 8 QfY Qub,zJ Qi 8 Qga Que,(show (List.drop 5 QaK).all (zF Qi 11)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qug:zH Qi []:=Qj Qi [] QaK Quf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Quh:Qgq.all (zF Qad 9)=true:=by
 apply Qc [13,12]
 refine ⟨?_,?_,(show (List.drop 25 Qgq).all (zF Qad 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qui:Qeh.all (zF Qad 10)=true:=by
 apply Qc [1,1,2,1,1,1,2,1,1,1,1,3,1,6,1]
 refine ⟨zJ Qad 7 Qgp Quh,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,(show (List.drop 24 Qeh).all (zF Qad 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Quj:QdC.all (zF Qad 11)=true:=by
 apply Qc [1]
 refine ⟨zJ Qad 8 Qgo Qui,(show (List.drop 1 QdC).all (zF Qad 11)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Quk:zH Qad []:=Qj Qad [] QdC Quj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qul:Qgy.all (zF QaL 9)=true:=by
 apply Qc [5,8]
 refine ⟨?_,?_,(show (List.drop 13 Qgy).all (zF QaL 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qum:Qei.all (zF QaL 10)=true:=by
 apply Qc [1]
 refine ⟨zJ QaL 7 Qgx Qul,(show (List.drop 1 Qei).all (zF QaL 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qun:QgH.all (zF QaM 10)=true:=by
 apply Qc [1,2,5,5]
 refine ⟨?_,?_,?_,?_,(show (List.drop 13 QgH).all (zF QaM 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Quo:Qej.all (zF QaM 11)=true:=by
 apply Qc [1]
 refine ⟨zJ QaM 8 QgG Qun,(show (List.drop 1 Qej).all (zF QaM 11)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qup:QgX.all (zF QaN 10)=true:=by
 apply Qc [11,10]
 refine ⟨?_,?_,(show (List.drop 21 QgX).all (zF QaN 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Quq:Qek.all (zF QaN 11)=true:=by
 apply Qc [1]
 refine ⟨zJ QaN 8 QgW Qup,(show (List.drop 1 Qek).all (zF QaN 11)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qur:QhY.all (zF Qar 11)=true:=by
 apply Qc [2,2,1,1,7]
 refine ⟨?_,?_,?_,?_,?_,(show (List.drop 13 QhY).all (zF Qar 11)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qus:QdD.all (zF Qar 12)=true:=by
 apply Qc [1]
 refine ⟨zJ Qar 9 QhX Qur,(show (List.drop 1 QdD).all (zF Qar 12)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qut:zH Qar []:=Qj Qar [] QdD Qus
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Quu:Qjh.all (zF Qai 10)=true:=by
 apply Qc [6,7]
 refine ⟨?_,?_,(show (List.drop 13 Qjh).all (zF Qai 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Quv:Qem.all (zF Qai 11)=true:=by
 apply Qc [1,1,11]
 refine ⟨?_,zJ Qai 8 Qjg Quu,?_,(show (List.drop 13 Qem).all (zF Qai 11)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Quw:Qel.all (zF Qai 12)=true:=by
 apply Qc [1]
 refine ⟨zJ Qai 9 Qjf Quv,(show (List.drop 1 Qel).all (zF Qai 12)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qux:QjA.all (zF QdE 10)=true:=by
 apply Qc [3,1,1]
 refine ⟨?_,?_,?_,(show (List.drop 5 QjA).all (zF QdE 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Quy:QjH.all (zF QK 9)=true:=by
 apply Qc [12,12]
 refine ⟨?_,?_,(show (List.drop 24 QjH).all (zF QK 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Quz:QjJ.all (zF QK 9)=true:=by
 apply Qc [11,7]
 refine ⟨?_,?_,(show (List.drop 18 QjJ).all (zF QK 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QuA:QjL.all (zF QK 9)=true:=by
 apply Qc [15,9]
 refine ⟨?_,?_,(show (List.drop 24 QjL).all (zF QK 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QuB:QjN.all (zF QK 9)=true:=by
 apply Qc [22,11]
 refine ⟨?_,?_,(show (List.drop 33 QjN).all (zF QK 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QuC:Qbd.all (zF QK 10)=true:=by
 apply Qc [1,1,1,1,1]
 refine ⟨zJ QK 7 QjG Quy,zJ QK 7 QjI Quz,?_,zJ QK 7 QjK QuA,zJ QK 7 QjM QuB,(show (List.drop 5 Qbd).all (zF QK 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QuD:zH QK []:=Qj QK [] Qbd QuC
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QuE:QjS.all (zF QX 9)=true:=by
 apply Qc [12,13]
 refine ⟨?_,?_,(show (List.drop 25 QjS).all (zF QX 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QuF:QjU.all (zF QX 9)=true:=by
 apply Qc [12,12]
 refine ⟨?_,?_,(show (List.drop 24 QjU).all (zF QX 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QuG:QjW.all (zF QX 9)=true:=by
 apply Qc [19,15]
 refine ⟨?_,?_,(show (List.drop 34 QjW).all (zF QX 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QuH:QbB.all (zF QX 10)=true:=by
 apply Qc [1,1,2,1]
 refine ⟨zJ QX 7 QjR QuE,zJ QX 7 QjT QuF,?_,zJ QX 7 QjV QuG,(show (List.drop 5 QbB).all (zF QX 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QuI:zH QX []:=Qj QX [] QbB QuH
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QuJ:Qkk.all (zF Qb 10)=true:=by
 apply Qc [9,10,1]
 refine ⟨?_,?_,?_,(show (List.drop 20 Qkk).all (zF Qb 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QuK:Qkm.all (zF Qb 10)=true:=by
 apply Qc [1,11]
 refine ⟨?_,?_,(show (List.drop 12 Qkm).all (zF Qb 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QuL:Qko.all (zF Qb 10)=true:=by
 apply Qc [8,4,13]
 refine ⟨?_,?_,?_,(show (List.drop 25 Qko).all (zF Qb 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QuM:Qkq.all (zF Qb 10)=true:=by
 apply Qc [8,6,7]
 refine ⟨?_,?_,?_,(show (List.drop 21 Qkq).all (zF Qb 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QuN:Qks.all (zF Qb 10)=true:=by
 apply Qc [4,7,7]
 refine ⟨?_,?_,?_,(show (List.drop 18 Qks).all (zF Qb 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QuO:Qku.all (zF Qb 10)=true:=by
 apply Qc [13,12]
 refine ⟨?_,?_,(show (List.drop 25 Qku).all (zF Qb 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QuP:Qkw.all (zF Qb 10)=true:=by
 apply Qc [8,6]
 refine ⟨?_,?_,(show (List.drop 14 Qkw).all (zF Qb 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QuQ:Qky.all (zF Qb 10)=true:=by
 apply Qc [8,3,2,7]
 refine ⟨?_,?_,?_,?_,(show (List.drop 20 Qky).all (zF Qb 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QuR:QkA.all (zF Qb 10)=true:=by
 apply Qc [10,5]
 refine ⟨?_,?_,(show (List.drop 15 QkA).all (zF Qb 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QuS:Qal.all (zF Qb 11)=true:=by
 apply Qc [1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,2,8]
 refine ⟨zJ Qb 8 Qkj QuJ,zJ Qb 8 Qkl QuK,zJ Qb 8 Qkn QuL,?_,zJ Qb 8 Qkp QuM,zJ Qb 8 Qkr QuN,?_,zJ Qb 8 Qkt QuO,zJ Qb 8 Qkv QuP,?_,?_,?_,zJ Qb 8 Qkx QuQ,zJ Qb 8 Qkz QuR,?_,?_,?_,(show (List.drop 27 Qal).all (zF Qb 11)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QuT:QkD.all (zF Qb 10)=true:=by
 apply Qc [9,2,5,11]
 refine ⟨?_,?_,?_,?_,(show (List.drop 27 QkD).all (zF Qb 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QuU:QkF.all (zF Qb 10)=true:=by
 apply Qc [7,5]
 refine ⟨?_,?_,(show (List.drop 12 QkF).all (zF Qb 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QuV:QkH.all (zF Qb 10)=true:=by
 apply Qc [9,16]
 refine ⟨?_,?_,(show (List.drop 25 QkH).all (zF Qb 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QuW:QkJ.all (zF Qb 10)=true:=by
 apply Qc [9,2,8,7]
 refine ⟨?_,?_,?_,?_,(show (List.drop 26 QkJ).all (zF Qb 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QuX:QkL.all (zF Qb 10)=true:=by
 apply Qc [8,7]
 refine ⟨?_,?_,(show (List.drop 15 QkL).all (zF Qb 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QuY:QkN.all (zF Qb 10)=true:=by
 apply Qc [15,10]
 refine ⟨?_,?_,(show (List.drop 25 QkN).all (zF Qb 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QuZ:QkP.all (zF Qb 10)=true:=by
 apply Qc [6,8,7]
 refine ⟨?_,?_,?_,(show (List.drop 21 QkP).all (zF Qb 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qva:QkR.all (zF Qb 10)=true:=by
 apply Qc [2,4,5,2,2,11]
 refine ⟨?_,?_,?_,?_,?_,?_,(show (List.drop 26 QkR).all (zF Qb 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qvb:QkT.all (zF Qb 10)=true:=by
 apply Qc [13,5]
 refine ⟨?_,?_,(show (List.drop 18 QkT).all (zF Qb 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qvc:Qam.all (zF Qb 11)=true:=by
 apply Qc [1,1,1,1,1,1,1,1,1,1,1,1,5,8]
 refine ⟨zJ Qb 8 QkC QuT,zJ Qb 8 QkE QuU,zJ Qb 8 QkG QuV,?_,zJ Qb 8 QkI QuW,zJ Qb 8 QkK QuX,?_,zJ Qb 8 QkM QuY,zJ Qb 8 QkO QuZ,?_,zJ Qb 8 QkQ Qva,zJ Qb 8 QkS Qvb,?_,?_,(show (List.drop 25 Qam).all (zF Qb 11)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qvd:QkV.all (zF Qb 11)=true:=by
 apply Qc [2,3,3,3,10]
 refine ⟨?_,?_,?_,?_,?_,(show (List.drop 21 QkV).all (zF Qb 11)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qve:QkY.all (zF Qb 10)=true:=by
 apply Qc [8,13]
 refine ⟨?_,?_,(show (List.drop 21 QkY).all (zF Qb 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qvf:Qla.all (zF Qb 10)=true:=by
 apply Qc [17,2]
 refine ⟨?_,?_,(show (List.drop 19 Qla).all (zF Qb 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qvg:Qlc.all (zF Qb 10)=true:=by
 apply Qc [8,11]
 refine ⟨?_,?_,(show (List.drop 19 Qlc).all (zF Qb 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qvh:QcB.all (zF Qb 11)=true:=by
 apply Qc [1,1,1,1,1,2,1,2,1,1,1,3,1,2,7]
 refine ⟨zJ Qb 8 QkX Qve,zJ Qb 8 QkZ Qvf,?_,?_,?_,?_,?_,?_,?_,zJ Qb 8 Qlb Qvg,?_,?_,?_,?_,?_,(show (List.drop 26 QcB).all (zF Qb 11)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qvi:Qlg.all (zF Qb 9)=true:=by
 apply Qc [25,9]
 refine ⟨?_,?_,(show (List.drop 34 Qlg).all (zF Qb 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qvj:Qen.all (zF Qb 10)=true:=by
 apply Qc [12,1,1,3,8,10]
 refine ⟨?_,?_,zJ Qb 7 Qlf Qvi,?_,?_,?_,(show (List.drop 35 Qen).all (zF Qb 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qvk:Qli.all (zF Qb 10)=true:=by
 apply Qc [4,6,11]
 refine ⟨?_,?_,?_,(show (List.drop 21 Qli).all (zF Qb 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qvl:Qlk.all (zF Qb 10)=true:=by
 apply Qc [12,17]
 refine ⟨?_,?_,(show (List.drop 29 Qlk).all (zF Qb 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qvm:Qlm.all (zF Qb 10)=true:=by
 apply Qc [11,3,3,10,7]
 refine ⟨?_,?_,?_,?_,?_,(show (List.drop 34 Qlm).all (zF Qb 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qvn:Qlo.all (zF Qb 10)=true:=by
 apply Qc [9,5,15,1]
 refine ⟨?_,?_,?_,?_,(show (List.drop 30 Qlo).all (zF Qb 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qvo:Qlq.all (zF Qb 10)=true:=by
 apply Qc [17,12]
 refine ⟨?_,?_,(show (List.drop 29 Qlq).all (zF Qb 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qvp:Qls.all (zF Qb 10)=true:=by
 apply Qc [9,8,15]
 refine ⟨?_,?_,?_,(show (List.drop 32 Qls).all (zF Qb 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qvq:Qlu.all (zF Qb 10)=true:=by
 apply Qc [16,12]
 refine ⟨?_,?_,(show (List.drop 28 Qlu).all (zF Qb 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qvr:Qlw.all (zF Qb 10)=true:=by
 apply Qc [10,13]
 refine ⟨?_,?_,(show (List.drop 23 Qlw).all (zF Qb 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qvs:Qly.all (zF Qb 10)=true:=by
 apply Qc [11,10,10]
 refine ⟨?_,?_,?_,(show (List.drop 31 Qly).all (zF Qb 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qvt:QlA.all (zF Qb 10)=true:=by
 apply Qc [4,10,13]
 refine ⟨?_,?_,?_,(show (List.drop 27 QlA).all (zF Qb 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qvu:QlC.all (zF Qb 10)=true:=by
 apply Qc [11,14]
 refine ⟨?_,?_,(show (List.drop 25 QlC).all (zF Qb 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qvv:QlE.all (zF Qb 10)=true:=by
 apply Qc [6,17]
 refine ⟨?_,?_,(show (List.drop 23 QlE).all (zF Qb 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qvw:QlG.all (zF Qb 10)=true:=by
 apply Qc [2,3,5,6,5,3,9,4]
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,(show (List.drop 37 QlG).all (zF Qb 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qvx:QlI.all (zF Qb 10)=true:=by
 apply Qc [14,6,5]
 refine ⟨?_,?_,?_,(show (List.drop 25 QlI).all (zF Qb 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qvy:QlK.all (zF Qb 10)=true:=by
 apply Qc [9,14]
 refine ⟨?_,?_,(show (List.drop 23 QlK).all (zF Qb 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qvz:QlM.all (zF Qb 10)=true:=by
 apply Qc [2,1,5,5,15]
 refine ⟨?_,?_,?_,?_,?_,(show (List.drop 28 QlM).all (zF Qb 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QvA:QS.all (zF Qb 11)=true:=by
 apply Qc [1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,4,1,1,1,2,6,6,3]
 refine ⟨zJ Qb 8 Qle Qvj,zJ Qb 8 Qlh Qvk,zJ Qb 8 Qlj Qvl,?_,zJ Qb 8 Qll Qvm,zJ Qb 8 Qln Qvn,zJ Qb 8 Qlp Qvo,zJ Qb 8 Qlr Qvp,zJ Qb 8 Qlt Qvq,zJ Qb 8 Qlv Qvr,zJ Qb 8 Qlx Qvs,zJ Qb 8 Qlz Qvt,zJ Qb 8 QlB Qvu,?_,zJ Qb 8 QlD Qvv,?_,zJ Qb 8 QlF Qvw,zJ Qb 8 QlH Qvx,?_,zJ Qb 8 QlJ Qvy,?_,zJ Qb 8 QlL Qvz,?_,?_,?_,?_,?_,?_,(show (List.drop 45 QS).all (zF Qb 11)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QvB:QaP.all (zF Qb 12)=true:=by
 apply Qc [1,1,1,1,1]
 refine ⟨zJ Qb 9 Qki QuS,zJ Qb 9 QkB Qvc,zJ Qb 9 QkU Qvd,zJ Qb 9 QkW Qvh,zJ Qb 9 Qld QvA,(show (List.drop 5 QaP).all (zF Qb 12)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QvC:zH Qb []:=Qj Qb [] QaP QvB
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QvD:Qmr.all (zF QdF 9)=true:=by
 apply Qc [3,2]
 refine ⟨?_,?_,(show (List.drop 5 Qmr).all (zF QdF 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QvE:QmH.all (zF Qae 9)=true:=by
 apply Qc [3,17,7]
 refine ⟨?_,?_,?_,(show (List.drop 27 QmH).all (zF Qae 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QvF:QmJ.all (zF Qae 9)=true:=by
 apply Qc [26,11]
 refine ⟨?_,?_,(show (List.drop 37 QmJ).all (zF Qae 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QvG:QcC.all (zF Qae 10)=true:=by
 apply Qc [1,1,1,1,1]
 refine ⟨zJ Qae 7 QmG QvE,?_,?_,?_,zJ Qae 7 QmI QvF,(show (List.drop 5 QcC).all (zF Qae 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QvH:zH Qae []:=Qj Qae [] QcC QvG
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QvI:QmP.all (zF QaQ 8)=true:=by
 apply Qc [26,19]
 refine ⟨?_,?_,(show (List.drop 45 QmP).all (zF QaQ 8)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QvJ:Qeo.all (zF QaQ 9)=true:=by
 apply Qc [3,1,1]
 refine ⟨?_,?_,zJ QaQ 6 QmO QvI,(show (List.drop 5 Qeo).all (zF QaQ 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QvK:Qng.all (zF QL 8)=true:=by
 apply Qc [17,8]
 refine ⟨?_,?_,(show (List.drop 25 Qng).all (zF QL 8)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QvL:Qni.all (zF QL 8)=true:=by
 apply Qc [19,14]
 refine ⟨?_,?_,(show (List.drop 33 Qni).all (zF QL 8)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QvM:Qnk.all (zF QL 8)=true:=by
 apply Qc [18,7]
 refine ⟨?_,?_,(show (List.drop 25 Qnk).all (zF QL 8)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QvN:Qnm.all (zF QL 8)=true:=by
 apply Qc [15,10,17]
 refine ⟨?_,?_,?_,(show (List.drop 42 Qnm).all (zF QL 8)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QvO:Qbe.all (zF QL 9)=true:=by
 apply Qc [1,1,1,1,1]
 refine ⟨zJ QL 6 Qnf QvK,zJ QL 6 Qnh QvL,zJ QL 6 Qnj QvM,?_,zJ QL 6 Qnl QvN,(show (List.drop 5 Qbe).all (zF QL 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QvP:zH QL []:=Qj QL [] Qbe QvO
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QvQ:Qns.all (zF Qaf 9)=true:=by
 apply Qc [5,5,6,12]
 refine ⟨?_,?_,?_,?_,(show (List.drop 28 Qns).all (zF Qaf 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QvR:Qnu.all (zF Qaf 9)=true:=by
 apply Qc [25,12]
 refine ⟨?_,?_,(show (List.drop 37 Qnu).all (zF Qaf 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QvS:QcD.all (zF Qaf 10)=true:=by
 apply Qc [2,2,1,1]
 refine ⟨?_,?_,zJ Qaf 7 Qnr QvQ,zJ Qaf 7 Qnt QvR,(show (List.drop 6 QcD).all (zF Qaf 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QvT:zH Qaf []:=Qj Qaf [] QcD QvS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QvU:QnS.all (zF QdG 10)=true:=by
 apply Qc [4,1]
 refine ⟨?_,?_,(show (List.drop 5 QnS).all (zF QdG 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QvV:Qob.all (zF QaR 9)=true:=by
 apply Qc [9,9]
 refine ⟨?_,?_,(show (List.drop 18 Qob).all (zF QaR 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QvW:Qep.all (zF QaR 10)=true:=by
 apply Qc [3,1,1]
 refine ⟨?_,zJ QaR 7 Qoa QvV,?_,(show (List.drop 5 Qep).all (zF QaR 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QvX:Qod.all (zF Qd 9)=true:=by
 apply Qc [7,13,12,17]
 refine ⟨?_,?_,?_,?_,(show (List.drop 49 Qod).all (zF Qd 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QvY:Qof.all (zF Qd 9)=true:=by
 apply Qc [12,11,5,5,12]
 refine ⟨?_,?_,?_,?_,?_,(show (List.drop 45 Qof).all (zF Qd 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QvZ:Qoh.all (zF Qd 9)=true:=by
 apply Qc [17,27]
 refine ⟨?_,?_,(show (List.drop 44 Qoh).all (zF Qd 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qwa:Qoj.all (zF Qd 9)=true:=by
 apply Qc [16,28]
 refine ⟨?_,?_,(show (List.drop 44 Qoj).all (zF Qd 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qwb:Qom.all (zF Qd 8)=true:=by
 apply Qc [27,6]
 refine ⟨?_,?_,(show (List.drop 33 Qom).all (zF Qd 8)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qwc:Qoo.all (zF Qd 8)=true:=by
 apply Qc [27,7]
 refine ⟨?_,?_,(show (List.drop 34 Qoo).all (zF Qd 8)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qwd:Qoq.all (zF Qd 8)=true:=by
 apply Qc [8,16,16]
 refine ⟨?_,?_,?_,(show (List.drop 40 Qoq).all (zF Qd 8)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qwe:Qos.all (zF Qd 8)=true:=by
 apply Qc [14,12]
 refine ⟨?_,?_,(show (List.drop 26 Qos).all (zF Qd 8)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qwf:Qou.all (zF Qd 8)=true:=by
 apply Qc [8,11,12,8]
 refine ⟨?_,?_,?_,?_,(show (List.drop 39 Qou).all (zF Qd 8)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qwg:Qow.all (zF Qd 8)=true:=by
 apply Qc [23,9]
 refine ⟨?_,?_,(show (List.drop 32 Qow).all (zF Qd 8)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qwh:Qoy.all (zF Qd 8)=true:=by
 apply Qc [7,13,13]
 refine ⟨?_,?_,?_,(show (List.drop 33 Qoy).all (zF Qd 8)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qwi:QoA.all (zF Qd 8)=true:=by
 apply Qc [21,1]
 refine ⟨?_,?_,(show (List.drop 22 QoA).all (zF Qd 8)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qwj:Qas.all (zF Qd 9)=true:=by
 apply Qc [5,3,1,2,5,4,1,3,2,1,1,1,1,1,1,7,2,1,1,2,4,2,2,1,4,2,15,1]
 refine ⟨?_,?_,zJ Qd 6 Qol Qwb,?_,?_,?_,zJ Qd 6 Qon Qwc,?_,?_,zJ Qd 6 Qop Qwd,?_,zJ Qd 6 Qor Qwe,zJ Qd 6 Qot Qwf,?_,zJ Qd 6 Qov Qwg,?_,?_,zJ Qd 6 Qox Qwh,?_,?_,?_,?_,?_,zJ Qd 6 Qoz Qwi,?_,?_,?_,?_,(show (List.drop 76 Qas).all (zF Qd 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qwk:QaS.all (zF Qd 10)=true:=by
 apply Qc [1,1,1,1,1]
 refine ⟨zJ Qd 7 Qoc QvX,zJ Qd 7 Qoe QvY,zJ Qd 7 Qog QvZ,zJ Qd 7 Qoi Qwa,zJ Qd 7 Qok Qwj,(show (List.drop 5 QaS).all (zF Qd 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qwl:zH Qd []:=Qj Qd [] QaS Qwk
def j_0:=zB ⟨u_D,344,6,4320395264,36038508544,u_3,0,0,[]⟩ a3
def j_1:=zP 473 j_0
def j_2:=zB ⟨Qcj,264,3,4303355904,34360786944,15,0,0,[]⟩ a3
def j_3:=zP 473 j_2
def j_4:=zB ⟨42540466215,473,9,4320919559,38219546656,Qz,2080,2402,[(u_D,7),(Qcj,4)]⟩ (E j_1 (E j_3 a3))
def j_5:=zP 477 j_4
def j_6:=zP 477 j_0
def j_7:=zB ⟨40812306470,397,7,4304027654,36508278816,QG,0,0,[]⟩ a3
def j_8:=zP 477 j_7
def j_9:=zB ⟨u_p,469,8,4311896071,38218506272,Qz,0,0,[]⟩ a3
def j_a:=zP 477 j_9
def j_b:=zP 477 j_2
def j_c:=zB ⟨Qck,213,6,16912387,38151397408,QG,0,0,[]⟩ a3
def j_d:=zP 477 j_c
def j_e:=zM 42530242599 465 QtI j_c
def j_f:=zP 477 j_e
def j_U:=zB Qf (E j_5 (E j_6 (E j_8 (E j_a (E j_b (E j_d (E j_f a3))))))) j_T
def j_V:=zP 2015 j_U
def QoC:=zR j_V
def j_W:=zB ⟨647651366,397,8,9060358,638591008,u_4,0,0,[]⟩ a3
def j_X:=zP 909 j_W
def j_Y:=zB ⟨783999022,909,9,145408006,638591016,Qe,32,32,[(647651366,9)]⟩ (E j_X a3)
def j_Z:=zM u_9 1355 QtJ j_Y
def Qwm:=zP 1899 j_Z
def QoD:=zB ⟨647651366,397,7,9060358,638591008,u_4,0,0,[]⟩ a3
def Qwn:=zM u_h 1347 Qfi QoD
def Qwo:=zP 1379 Qwn
def QbC:=zB ⟨754977645,835,7,150995205,603982440,QG,0,0,[]⟩ a3
def Qwp:=zM 57797509173 1377 QtK QbC
def Qwq:=zP 1379 Qwp
def Qwr:=zM 57797512512 1378 QtL QbC
def Qws:=zP 1379 Qwr
def Qwt:=zB ⟨57797512565,1379,9,4580181253,53217331312,Qe,QY,137313,[(u_h,8),(57797509173,8),(57797512512,8)]⟩ (E Qwo (E Qwq (E Qws a3)))
def Qwu:=zP 1899 Qwt
def QdH:=zB ⟨u_e,330,5,25428224,605030464,u_3,0,0,[]⟩ a3
def Qwv:=zM u_y 777 QtM QdH
def Qww:=zP 843 Qwv
def Qwx:=zM 749734656 778 (V 26224399509) QdH
def Qwy:=zP 843 Qwx
def Qwz:=zP 843 QbC
def Qeq:=zB ⟨766774125,843,9,161743109,605031016,Qz,QY,137443,[(u_y,6),(749734656,6),(754977645,8)]⟩ (E Qww (E Qwy (E Qwz a3)))
def QwA:=zM Qcs 873 QtN Qeq
def QwB:=zP 875 QwA
def QoE:=zB ⟨49085156205,875,10,4456710405,44628445800,Ql,32,32,[(Qcs,10)]⟩ (E QwB a3)
def QwC:=zP 1899 QoE
def QwD:=zM 65446874940 1835 QrA QoE
def QwE:=zP 1899 QwD
def QwF:=zM 57811402805 1385 QrB Qeq
def QwG:=zP 1897 QwF
def QoF:=zB ⟨66537652285,1897,10,4729339909,61808312376,QE,32,32,[(57811402805,10)]⟩ (E QwG a3)
def QwH:=zP 1899 QoF
def QwI:=zM 66537656128 1898 QrC QoF
def QwJ:=zP 1899 QwI
def Qer:=zB ⟨956305017,1603,7,419431425,536873592,QG,0,0,[]⟩ a3
def QwK:=zP 1607 Qer
def QwL:=zB ⟨956538489,1607,8,419664897,536873592,Qe,32,32,[(956305017,8)]⟩ (E QwK a3)
def QwM:=zM 971247225 1611 QrD QwL
def QwN:=zP 1899 QwM
def QwO:=zB QaI (E Qwm (E Qwu (E QwC (E QwE (E QwH (E QwJ (E QwN a3))))))) QtP
def QwP:=zP 2031 QwO
def QoG:=zR QwP
def QaT:=zB ⟨9701733,323,6,8651013,1050720,u_3,0,0,[]⟩ a3
def QwQ:=zM 9963942 387 (V 19647721473) QaT
def QwR:=zP 1447 QwQ
def QwS:=zM 40812150822 417 QrE QaT
def QwT:=zP 1447 QwS
def QoH:=zM 55848209664 1314 QrF QaT
def QwU:=zP 1447 QoH
def Qg:=zB ⟨10117158,389,7,9060358,1056800,262143,0,0,[]⟩ a3
def QwV:=zP 1447 Qg
def QdI:=zB ⟨u_K,390,6,9060608,1058944,u_3,0,0,[]⟩ a3
def QwW:=zP 1446 QdI
def QwX:=zM 40812306432 420 (V 12400591327) QdI
def QwY:=zP 1446 QwX
def QwZ:=zP 1446 QoH
def Qxa:=zB ⟨57996438912,1446,9,4308288768,53688150144,Qe,QY,u_k,[(u_K,7),(40812306432,7),(55848209664,7)]⟩ (E QwW (E QwY (E QwZ a3)))
def Qxb:=zP 1447 Qxa
def Qxc:=zB ⟨57996438966,1447,11,4308288774,53688150192,Ql,u_6,562972964,[(9963942,7),(40812150822,7),(55848209664,7),(10117158,8),(57996438912,10)]⟩ (E QwR (E QwT (E QwU (E QwV (E Qxb a3)))))
def Qxd:=zP 2039 Qxc
def QoI:=zR Qxd
def Qxe:=zM 10117158 393 QrG Qg
def Qxf:=zP 475 Qxe
def Qes:=zB ⟨587348195,211,7,16912387,570435808,QG,0,0,[]⟩ a3
def Qxg:=zP 467 Qes
def Qxh:=zM 637692326 403 QrH Qes
def Qxi:=zP 467 Qxh
def QdJ:=zB ⟨834931825,1107,7,298058753,536873072,QG,0,0,[]⟩ a3
def Qet:=zM u_z 339 QrI QdJ
def Qxj:=zP 467 Qet
def Qax:=zB ⟨u_w,257,3,8388612,1048608,15,0,0,[]⟩ a3
def QoJ:=zM u_i 129 (V 24986570881) Qax
def Qxk:=zP 467 QoJ
def QoK:=zB ⟨u_7,467,9,16929031,637544672,Qz,QU,9836641,[(587348195,8),(637692326,8),(u_z,8),(u_i,4)]⟩ (E Qxg (E Qxi (E Qxj (E Qxk a3))))
def Qxl:=zP 475 QoK
def Qxm:=zP 219 Qes
def Qxn:=zB ⟨596523235,219,8,26087427,570435808,Qag,32,32,[(587348195,8)]⟩ (E Qxm a3)
def Qxo:=zP 475 Qxn
def Qxp:=zB ⟨13315250,1159,7,13304834,10416,QG,0,0,[]⟩ a3
def QoL:=zM u_L 346 QrJ Qxp
def Qxq:=zP 347 QoL
def QdK:=zB ⟨9853285,331,7,8802565,1050720,u_M,0,0,[]⟩ a3
def Qxr:=zP 347 QdK
def Qxs:=zP 347 Qet
def QZ:=zB ⟨9052194,133,4,9043970,8224,255,0,0,[]⟩ a3
def QoM:=zM 9584676 265 QrK QZ
def Qxt:=zP 347 QoM
def Qeu:=zM 9586944 266 QrL QZ
def Qxu:=zP 347 Qeu
def Qxv:=zB ⟨630610277,347,9,25579781,605030496,Qaw,u_6,613554273,[(u_L,8),(9853285,8),(u_z,8),(9584676,5),(9586944,5)]⟩ (E Qxq (E Qxr (E Qxs (E Qxt (E Qxu a3)))))
def Qxw:=zP 475 Qxv
def Qxx:=zP 475 QoJ
def QcE:=zB ⟨u_K,394,6,9060608,1058944,u_3,0,0,[]⟩ a3
def Qxy:=zP 474 QcE
def Qxz:=zP 474 QoL
def QxA:=zP 474 Qeu
def QxB:=zM 10117120 392 QrM QZ
def QxC:=zP 474 QxB
def Qev:=zB ⟨12848241,1091,5,12846081,2160,u_3,0,0,[]⟩ a3
def QoN:=zM 620910912 338 QrN Qev
def QxD:=zP 474 QoN
def QdL:=zB ⟨u_x,474,9,26104064,638593216,Qz,u_6,596789346,[(u_K,7),(u_L,8),(9586944,5),(10117120,5),(620910912,6)]⟩ (E Qxy (E Qxz (E QxA (E QxC (E QxD a3)))))
def QxE:=zP 475 QdL
def QxF:=zB ⟨664697319,475,11,26104071,638593248,Ql,u_8,36096583779,[(10117158,8),(u_7,10),(596523235,9),(630610277,10),(u_i,4),(u_x,10)]⟩ (E Qxf (E Qxl (E Qxo (E Qxw (E Qxx (E QxE a3))))))
def QxG:=zP 2043 QxF
def QoO:=zR QxG
def QxH:=zM 10119590 397 (V 37773670408) j_7
def QoP:=zP 1421 QxH
def QxI:=zM u_q 1417 QrO j_7
def QoQ:=zP 1421 QxI
def QxJ:=zM u_b 264 (V 9222152) j_2
def QoR:=zP 1421 QxJ
def QxK:=zM u_a 1157 QrP QdH
def QoS:=zP 1421 QxK
def QoT:=zB QW (E QoP (E QoQ (E QoR (E QoS a3)))) QtU
def QxL:=zP 2045 QoT
def QoU:=zR QxL
def QoV:=zM u_a 1158 QrQ j_0
def QxM:=zP 1238 QoV
def QoW:=zM Qbq 1172 QrR j_0
def QxN:=zP 1238 QoW
def QxO:=zB ⟨754977645,835,6,150995205,603982440,QG,0,0,[]⟩ a3
def QxP:=zM 855641331 1234 QrS QxO
def QxQ:=zP 1238 QxP
def QoX:=zB ⟨855850227,1238,9,285414403,570435824,Qz,QY,u_k,[(u_a,7),(Qbq,7),(855641331,7)]⟩ (E QxM (E QxN (E QxQ a3)))
def QxR:=zP 1246 QoX
def QxS:=zB ⟨869219571,1246,10,298783747,570435824,QJ,32,32,[(855850227,10)]⟩ (E QxR a3)
def QxT:=zP 1502 QxS
def QxU:=zM 906194358 1430 QrT QoX
def QxV:=zP 1502 QxU
def QxW:=zP 461 j_W
def QoY:=zB ⟨664694823,461,9,26103815,638591008,QR,32,32,[(647651366,9)]⟩ (E QxW a3)
def QxX:=zM u_N 1366 QrU QoY
def QxY:=zP 1502 QxX
def QxZ:=zP 1502 QoW
def QoZ:=zM 886046772 1304 QrV j_0
def Qya:=zP 1502 QoZ
def Qyb:=zM u_e 344 (V 37773404168) j_0
def Qyc:=zP 1369 Qyb
def Qyd:=zM u_J 1353 QrW j_7
def Qye:=zP 1369 Qyd
def Qyf:=zM u_h 1361 Qfd QoD
def Qyg:=zP 1369 Qyf
def Qyh:=zB ⟨u_9,1369,9,298059013,u_P,Qe,QY,137314,[(u_e,7),(u_J,8),(u_h,8)]⟩ (E Qyc (E Qye (E Qyg a3)))
def Qyi:=zM u_9 1370 QrX Qyh
def Qyj:=zP 1502 Qyi
def Qew:=zB ⟨39268122624,280,4,4303355904,34964766720,255,0,0,[]⟩ a3
def Qyk:=zM 570564642 148 QrY Qew
def Qyl:=zP 478 Qyk
def Qym:=zM 613416996 280 (V 9197570) Qew
def Qyn:=zP 478 Qym
def QbD:=zB ⟨38664290304,268,4,4303503360,34360786944,255,0,0,[]⟩ a3
def Qyo:=zM 155686 388 QrZ QbD
def Qyp:=zP 478 Qyo
def Qyq:=zM 9052194 140 Qsa QbD
def Qyr:=zP 462 Qyq
def Qys:=zM 9699365 328 Qsb QbD
def Qyt:=zP 462 Qys
def Qyu:=zB ⟨10385895,462,8,9326855,1059040,QR,2080,2275,[(9052194,5),(9699365,5)]⟩ (E Qyr (E Qyt a3))
def Qyv:=zP 478 Qyu
def Qyw:=zB ⟨664537575,474,8,25952519,638585056,Qz,0,0,[]⟩ a3
def Qyx:=zP 478 Qyw
def Qyy:=zB ⟨664694784,460,6,26103808,638590976,QG,0,0,[]⟩ a3
def Qyz:=zM u_z 342 Qsc Qyy
def QyA:=zP 478 Qyz
def Qex:=zB ⟨664697319,478,10,26104071,638593248,Ql,u_8,38143416677,[(570564642,5),(613416996,5),(155686,5),(10385895,9),(664537575,9),(u_z,7)]⟩ (E Qyl (E Qyn (E Qyp (E Qyv (E Qyx (E QyA a3))))))
def QyB:=zP 1502 Qex
def QyC:=zP 1486 QoV
def QyD:=zM u_J 1354 Qsd j_7
def QyE:=zP 1486 QyD
def Qpa:=zM u_q 1418 Qse j_7
def QyF:=zP 1486 Qpa
def QyG:=zB ⟨13847808,1292,5,12797184,1050624,16383,0,0,[]⟩ a3
def QyH:=zM 9850917 332 Qsf QyG
def QyI:=zP 1486 QyH
def Qpb:=zB ⟨159783,452,5,151559,8224,4095,0,0,[]⟩ a3
def QyJ:=zP 1486 Qpb
def QyK:=zM 10223655 456 Qsg Qpb
def QyL:=zP 1486 QyK
def QyM:=zM u_k 134 Qsh Qew
def QyN:=zP 1486 QyM
def QyO:=zB ⟨14646775,1486,10,13587719,1059056,Qbl,u_5,2581888903331,[(u_a,7),(u_J,8),(u_q,8),(9850917,6),(159783,6),(10223655,6),(u_k,5)]⟩ (E QyC (E QyE (E QyF (E QyI (E QyJ (E QyL (E QyN a3)))))))
def QyP:=zP 1502 QyO
def QyQ:=zB ⟨937393655,1502,12,298800391,638593264,Qfe,u_l,147440415418529,[(869219571,11),(906194358,10),(u_N,10),(Qbq,7),(886046772,7),(u_9,10),(664697319,11),(14646775,11)]⟩ (E QxT (E QxV (E QxY (E QxZ (E Qya (E Qyj (E QyB (E QyP a3))))))))
def QyR:=zP 2046 QyQ
def Qpc:=zR QyR
abbrev QH:List Nat:=[63,4032,258048,16515072,Qct,Qcu,Qdj,Qdk,Qcv,Qdl,Qcw]
def QyS:=zP 399 j_W
def Qay:=zB ⟨647653798,399,9,9060614,638593184,Qag,32,32,[(647651366,9)]⟩ (E QyS a3)
def Qpd:=zM u_o 401 Qsi j_0
def QyT:=zP 1425 Qpd
def Qpe:=zM u_f 272 Qsj j_2
def QyU:=zP 1425 Qpe
def QaU:=zB ⟨u_s,1425,8,402654470,100663960,u_4,2080,2337,[(u_o,7),(u_f,4)]⟩ (E QyT (E QyU a3))
def QyV:=zP 1429 QaU
def Qey:=zB ⟨503441310,1429,9,402769158,100672152,Qe,32,32,[(u_s,9)]⟩ (E QyV a3)
def QdM:=zB ⟨u_O,1421,9,13321478,1058992,QR,QU,9328737,[(10119590,8),(u_q,8),(u_b,4),(u_a,6)]⟩ (E QoP (E QoQ (E QoR (E QoS a3))))
def QyW:=zP 1453 QdM
def QyX:=zB ⟨57996438966,1453,10,4308288774,53688150192,Ql,32,32,[(u_O,10)]⟩ (E QyW a3)
def Qan:=zB ⟨u_v,417,7,4563402758,19428016144,u_3,0,0,[]⟩ a3
def QyY:=zB ⟨228855,1478,8,218375,10480,Qaw,0,0,[]⟩ a3
def QyZ:=zM 788721711 980 Qsk QyY
def Qza:=zP 982 QyZ
def Qzb:=zB ⟨721599211,726,8,151162883,570436328,Qe,0,0,[]⟩ a3
def Qzc:=zP 982 Qzb
def Qzd:=zB ⟨647653760,398,7,9060608,638593152,QG,0,0,[]⟩ a3
def Qze:=zM 855641331 1219 Qsl Qzd
def Qzf:=zP 1227 Qze
def Qzg:=zB ⟨869010675,1227,8,298583043,570427632,Qe,32,32,[(855641331,8)]⟩ (E Qzf a3)
def Qzh:=zM 755161965 854 Qsm Qzg
def Qzi:=zP 982 Qzh
def Qzj:=zB ⟨771943342,918,8,134398214,637545128,Qe,0,0,[]⟩ a3
def Qzk:=zP 982 Qzj
def Qpf:=zM u_i 132 Qsn j_2
def Qzl:=zP 982 Qpf
def Qzm:=zB ⟨788724719,982,10,151179527,637545192,QE,u_6,646322273,[(788721711,9),(721599211,9),(755161965,9),(771943342,9),(u_i,4)]⟩ (E Qza (E Qzc (E Qzi (E Qzk (E Qzl a3)))))
def Qzn:=zP 857 j_0
def Qzo:=zM 47994372096 792 (V 32772306069) j_0
def Qzp:=zP 857 Qzo
def Qez:=zB ⟨39738146853,329,5,4303618053,35434528800,u_3,0,0,[]⟩ a3
def Qzq:=zP 857 Qez
def Qzr:=zB ⟨49073356845,849,6,4445962245,44627394600,QG,0,0,[]⟩ a3
def Qzs:=zP 857 Qzr
def Qpg:=zB ⟨Qcs,857,9,4456710149,44628443176,Qz,QU,9058466,[(u_D,7),(47994372096,7),(39738146853,6),(49073356845,7)]⟩ (E Qzn (E Qzp (E Qzq (E Qzs a3))))
def Qzt:=zP 985 Qpg
def QdN:=zB ⟨51266715695,985,10,4457234439,46809481256,QE,32,32,[(Qcs,10)]⟩ (E Qzt a3)
def Qzu:=zP 1363 Qet
def Qzv:=zM Qbo 1107 (V 24986043792) QdJ
def Qzw:=zP 1363 Qzv
def Qzx:=zM Qbp 1299 Qso QdJ
def Qzy:=zP 1363 Qzx
def Qph:=zM 203889 1091 (V 24987108492) Qev
def Qzz:=zP 1363 Qph
def QzA:=zP 1363 QoN
def QzB:=zM 872628276 1297 Qsp Qev
def QzC:=zP 1363 QzB
def QzD:=zB ⟨u_N,1363,9,285431045,603981936,QR,u_8,38177478753,[(u_z,8),(Qbo,8),(Qbp,8),(203889,6),(620910912,6),(872628276,6)]⟩ (E Qzu (E Qzw (E Qzy (E Qzz (E QzA (E QzC a3))))))
def QzE:=zP 1875 QzD
def QzF:=zB ⟨1023663997,1875,10,419681541,603982456,QJ,32,32,[(u_N,10)]⟩ (E QzE a3)
def Qpi:=zM 654313959 466 Qsq Qer
def QzG:=zP 474 Qpi
def QzH:=zM u_w 264 (V 9197570) j_2
def QzI:=zP 474 QzH
def QzJ:=zB ⟨687868521,579,4,150994945,536873576,262143,0,0,[]⟩ a3
def QzK:=zM 587204835 210 Qsr QzJ
def QzL:=zP 474 QzK
def Qpj:=zB ⟨664537575,474,9,25952519,638585056,Qz,QY,149857,[(654313959,8),(u_w,4),(587204835,5)]⟩ (E QzG (E QzI (E QzL a3)))
def QzM:=zM u_x 2394 Qss Qpj
def QzN:=zP 3418 QzM
def QzO:=zB ⟨937393600,3418,10,298800384,638593216,QJ,32,32,[(u_x,10)]⟩ (E QzN a3)
def QzP:=zM u_h 1347 Qfi j_W
def QzQ:=zP 1859 QzP
def QzR:=zB ⟨1023414141,1859,9,419431685,603982456,Qag,32,32,[(u_h,9)]⟩ (E QzQ a3)
def QzS:=zP 1881 Qpg
def QzT:=zB ⟨66537652285,1881,10,4729339909,61808312376,QE,32,32,[(Qcs,10)]⟩ (E QzS a3)
def QzU:=zP 1933 QoT
def Qpk:=zB ⟨16510910,1933,10,15451398,1059512,QJ,32,31,[(u_O,11)]⟩ (E QzU a3)
abbrev QzV:List (QN (Qk 6) QH):=[Qa 2611350235558 9060614 h9 QH (V 31833085606) Qay,Qa 2405181829155 2336462344195 h9 QH (V 425962095616983948) Qg,Qa 2611350077478 2473910075398 h9 QH (V 0x5e95254e60814693a6365) Qg,Qa 2680069978560 206167757056 h9 QH (V 0x2691cb2972110e605111408e6e564b71368d3e434641238c) Qey,Qa 3161108179886 824644911366 h9 QH (V 0x2e98e91e57e52a788910340f595226826) QyX,Qa 2611340118438 2199023255814 h9 QH (V 0x7296656a688b7c7808105) Qan,Qa 2611340271654 2336462356486 h9 QH (V 25389327589) Qg,Qa 3230604131264 481187516672 h9 QH (V 101628342486319270) Qzm,Qa 3230616256559 275040174087 h9 QH (V 642183340035295270) QdN,Qa 3779571224055 1236950582535 h9 QH (V 0x7692e41664655e86641c60483464ca6a6200380504) Qay,Qa 3779571449335 137439171847 h9 QH (V 0x8e97e48687a682574b6466ca6086870400c40025d14cc55048e50d) QdN,Qa 3780493970935 3779856434439 h9 QH (V 0x4693e54243263a814b0c710600808a2dd25929819a21c6c1) QzF,Qa 4260607815614 2061584549126 h9 QH (V 0x3694673a532842664b74968760a7081c52c32011842824e75cf5294a65a5) QzO,Qa 3573426425088 2473913746688 h9 QH (V 0x5e95284e614b08a048469396368) Qg,Qa 3780493970880 481321551104 h9 QH (V 0x7696a86e572462614b08a0c71060082e92242592a61a8) QzR,Qa 4055438983227 687614197763 h9 QH (V 0x7692e81644675e56641c40403434c06a921c09839b524) Qay,Qa 4055438983227 1237370011651 h9 QH (V 0x7692e71644685e56641c30403444c06a921b09839c524) Qay,Qa 4055439224891 137858617347 h9 QH (V 0x8e98678a87a48250816995d154f59048c50d) QzT,Qa 4192911494976 344016815360 h9 QH (V 0x7692e71684645e66671c904a3464c86a921b09c398529) Qay,Qa 4260624064574 1374404984838 h9 QH (V 209741128267366950) Qpk]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QzW:N a9 (B 2047) 14 (B 2047):=QQ 2047 6 QH (QD QH) QzV (by decide +kernel) (by decide +kernel)
def QzX:=zP 1434 QoZ
def QzY:=zP 1434 Qpa
def QzZ:=zM 905973174 1426 Qst QbC
def QAa:=zP 1434 QzZ
def QAb:=zB ⟨u_Q,1434,9,281543942,638585008,Qz,QY,137314,[(886046772,7),(u_q,8),(905973174,8)]⟩ (E QzX (E QzY (E QAa a3)))
def QAc:=zM u_E 467 Qsu QAb
def QAd:=zP 475 QAc
def Qpl:=zM u_v 401 Qsv j_0
def QAe:=zP 473 Qpl
def Qaz:=zB ⟨Qbn,408,6,4568121344,19429064704,u_3,0,0,[]⟩ a3
def QAf:=zP 473 Qaz
def QAg:=zM 22554083349 329 (V 38152717782) Qez
def QAh:=zP 473 QAg
def Qpm:=zB ⟨Qcl,473,9,4585160711,20502806544,Qe,QY,145570,[(u_v,7),(Qbn,7),(22554083349,6)]⟩ (E QAe (E QAf (E QAh a3)))
def QAi:=zP 475 Qpm
def QAj:=zM Qdi 274 Qsw QbD
def QAk:=zP 410 QAj
def QAl:=zB ⟨21815623680,280,4,4567597056,17248026624,511,0,0,[]⟩ a3
def QAm:=zP 410 QAl
def QaA:=zB ⟨23997187456,410,8,4568122624,19429064832,u_4,2080,2275,[(Qdi,5),(21815623680,5)]⟩ (E QAk (E QAm a3))
def QAn:=zP 475 QaA
def QAo:=zM u_F 331 Qsx j_7
def QAp:=zP 475 QAo
def QAq:=zM QcY 211 Qsy QbC
def QAr:=zP 475 QAq
def QAs:=zB QaJ (E QAd (E QAi (E QAn (E QAp (E QAr a3))))) QtW
def QAt:=zP 3039 QAs
def Qpn:=zR QAt
def QAu:=zM Qbr 323 Qsz Qg
def QAv:=zP 835 QAu
def QAw:=zM u_A 771 QsA QdI
def QAx:=zP 835 QAw
def QAy:=zM u_c 257 (V 25171173700) Qax
def QAz:=zP 835 QAy
def QAA:=zM u_G 67 QsB QZ
def QAB:=zP 835 QAA
def QAC:=zM 352322880 322 QsC QZ
def QAD:=zP 835 QAC
def QAE:=zM 469763840 770 QsD QZ
def QAF:=zP 835 QAE
def QbE:=zB ⟨486541149,835,9,419431685,67109464,QG,u_8,39268276385,[(Qbr,8),(u_A,7),(u_c,4),(u_G,5),(352322880,5),(469763840,5)]⟩ (E QAv (E QAx (E QAz (E QAB (E QAD (E QAF a3))))))
def QAG:=zP 3055 QbE
def Qpo:=zR QAG
def QAH:=zM 5506389 323 QsE Qg
def QAI:=zP 455 QAH
def QAJ:=zM 5768598 387 QsF Qg
def QAK:=zP 455 QAJ
def QAL:=zM 5857302 389 (V 25066488912) Qg
def QAM:=zP 455 QAL
def Qpp:=zB ⟨5059795,199,7,5051395,8400,u_M,0,0,[]⟩ a3
def QAN:=zP 455 Qpp
def QAO:=zM 6124992 454 QsG Qpp
def QAP:=zP 455 QAO
def Qpq:=zB ⟨6125015,455,10,u_j,1056976,QbW,u_6,579479714,[(5506389,8),(5768598,8),(5857302,8),(5059795,8),(6124992,8)]⟩ (E QAI (E QAK (E QAM (E QAN (E QAP a3)))))
def QAQ:=zP 3063 Qpq
def Qpr:=zR QAQ
def QAR:=zM 374956054 409 QsH QbE
def QAS:=zP 3067 QAR
def Qps:=zR QAS
def QAT:=zM u_R 209 QsI QaT
def QAU:=zP 473 QAT
def QAV:=zM 5768598 393 QsJ Qg
def QAW:=zP 473 QAV
def QAX:=zM Qbr 337 QsK Qg
def QAY:=zP 473 QAX
def Qpt:=zB ⟨391906775,473,10,290194695,101712080,QR,QY,141475,[(u_R,7),(5768598,8),(Qbr,8)]⟩ (E QAU (E QAW (E QAY a3)))
def QAZ:=zP 3069 Qpt
def Qpu:=zR QAZ
def QO:=zB ⟨79059,198,7,70659,8400,u_3,0,0,[]⟩ a3
def QBa:=zM u_R 210 (V 17653142296) QO
def QBb:=zP 2262 QBa
def Qpv:=zM 1105 66 QsL j_2
def QBc:=zP 710 Qpv
def QeA:=zM 1170 130 QsM j_2
def QBd:=zP 710 QeA
def Qpw:=zM 73746 132 QsN j_2
def QBe:=zP 710 Qpw
def QBf:=zB ⟨112347,710,8,103427,8920,u_4,QY,149796,[(1105,4),(1170,4),(73746,4)]⟩ (E QBc (E QBd (E QBe a3)))
def QBg:=zM 212211 2246 (V 3307516881) QBf
def QBh:=zP 2262 QBg
def Qpx:=zM u_a 2182 QsO Qaz
def QBi:=zP 2262 Qpx
def Qpy:=zM Qbq 2196 QsP Qaz
def QBj:=zP 2262 Qpy
def QBk:=zP 2262 Qpv
def QBl:=zP 2262 QeA
def QBm:=zP 2262 Qpw
def QBn:=zM u_T 144 QsQ j_2
def QBo:=zP 2262 QBn
def QBp:=zB ⟨855850227,2262,10,285414403,570435824,Qz,u_l,169778556581986,[(u_R,8),(212211,9),(u_a,7),(Qbq,7),(1105,4),(1170,4),(73746,4),(u_T,4)]⟩ (E QBb (E QBh (E QBi (E QBj (E QBk (E QBl (E QBm (E QBo a3))))))))
def QBq:=zP 3070 QBp
def Qpz:=zR QBq
def QA:=zB ⟨218104653,835,6,150995205,67109448,u_3,0,0,[]⟩ a3
def QpA:=zM 22900899861 1377 QsR QA
def QBr:=zP 1379 QpA
def QpB:=zM u_I 1378 QsS QA
def QBs:=zP 1379 QpB
def Qh:=zB ⟨u_i,133,3,131074,8224,15,0,0,[]⟩ a3
def QpC:=zM 83886400 322 QsT Qh
def QBt:=zP 1379 QpC
def QeB:=zM u_c 1281 QsU Qh
def QBu:=zP 1379 QeB
def QbF:=zB ⟨Qcr,1379,8,4580181253,18320719952,QG,QU,9586785,[(22900899861,7),(u_I,7),(83886400,4),(u_c,4)]⟩ (E QBr (E QBs (E QBt (E QBu a3))))
def QBv:=zM Qbs 467 QsV QbF
def QBw:=zP 2515 QBv
def QpD:=zB ⟨922750455,2515,9,285213959,637536496,Qag,32,32,[(Qbs,9)]⟩ (E QBw a3)
def QBx:=zP 2523 QpD
def QBy:=zP 1859 QA
def QeC:=zM u_A 1795 QsW QA
def QBz:=zP 1859 QeC
def QBA:=zP 1859 QpC
def QBB:=zM u_V 769 QsX Qh
def QBC:=zP 1859 QBB
def QpE:=zM u_f 770 QsY Qh
def QBD:=zP 1859 QpE
def QBE:=zP 1859 QeB
def QeD:=zB ⟨486541149,1859,8,419431685,67109464,QG,u_8,39268272225,[(218104653,7),(u_A,7),(83886400,4),(u_V,4),(u_f,4),(u_c,4)]⟩ (E QBy (E QBz (E QBA (E QBC (E QBD (E QBE a3))))))
def QBF:=zM Qbs 1490 QsZ QeD
def QBG:=zP 1522 QBF
def QpF:=zB ⟨u_E,1522,9,4580181255,20501758160,Qz,32,32,[(Qbs,9)]⟩ (E QBG a3)
def QBH:=zM u_Q 2459 Qta QpF
def QBI:=zP 2523 QBH
def QpG:=zM 3728270 903 Qtb QbF
def QBJ:=zP 1927 QpG
def QBK:=zM 7341852 1795 Qfs QA
def QBL:=zP 1927 QBK
def QF:=zB ⟨9052194,141,4,9043970,8224,255,0,0,[]⟩ a3
def QBM:=zM 5768576 1410 Qft QF
def QBN:=zP 1478 QBM
def QBO:=zM 5857280 1412 Qfu QF
def QBP:=zP 1478 QBO
def QBQ:=zM 1311040 322 Qfv Qh
def QBR:=zP 1478 QBQ
def QpH:=zB ⟨6124992,1478,7,5068032,1056960,u_M,QY,145570,[(5768576,5),(5857280,5),(1311040,4)]⟩ (E QBN (E QBP (E QBR a3)))
def QBS:=zM 7989120 1926 (V 19681284879) QpH
def QBT:=zP 1927 QBS
def QBU:=zM 5242900 1281 Qfw Qh
def QBV:=zP 1927 QBU
def QpI:=zB ⟨7989150,1927,9,6931718,1057432,QR,QU,9836704,[(3728270,9),(7341852,7),(7989120,8),(5242900,4)]⟩ (E QBJ (E QBL (E QBT (E QBV a3))))
def QBW:=zM 391906775 475 Qfx QpI
def QBX:=zP 2523 QBW
def QeE:=zB ⟨419432025,1603,5,419431425,600,u_3,0,0,[]⟩ a3
def QBY:=zM 6817434 1667 Qfy QeE
def QBZ:=zP 1671 QBY
def QpJ:=zB ⟨6923930,1671,7,6915074,8856,QG,32,33,[(6817434,6)]⟩ (E QBZ a3)
def QCa:=zM 903089472 2394 Qfz QpJ
def QCb:=zP 2395 QCa
def QCc:=zM 1105 67 QfA Qh
def QCd:=zP 2395 QCc
def QpK:=zM 5242900 265 QfB Qh
def QCe:=zP 2395 QpK
def QpL:=zM u_c 273 QfC Qh
def QCf:=zP 2395 QpL
def QpM:=zM 4457553 75 QfD QF
def QCg:=zP 2395 QpM
def QpN:=zM 5244180 267 QfE QF
def QCh:=zP 2395 QpN
def QpO:=zM u_G 83 QfF QF
def QCi:=zP 2395 QpO
def QpP:=zM 335545620 275 QfG QF
def QCj:=zP 2395 QpP
def QCk:=zB QdA (E QCb (E QCd (E QCe (E QCf (E QCg (E QCh (E QCi (E QCj a3)))))))) QtX
def QCl:=zP 2523 QCk
def QCm:=zM u_R 211 QfI QA
def QCn:=zP 2523 QCm
def QCo:=zM u_S 403 QfJ QA
def QCp:=zP 2523 QCo
def QCq:=zM 374865942 409 QfK QA
def QCr:=zP 2523 QCq
def QCs:=zM 323749075 219 QfL QpH
def QCt:=zP 2523 QCs
def QCu:=zM 391906752 474 QfM QpJ
def QCv:=zP 2523 QCu
def QCw:=zM 1170 131 (V 5440316231) Qh
def QCx:=zP 2523 QCw
def QCy:=zP 2523 QpK
def QCz:=zM u_T 145 (V 5440389977) Qh
def QCA:=zP 2523 QCz
def QCB:=zP 2523 QpL
def QaB:=zB ⟨143395,197,4,135171,8224,255,0,0,[]⟩ a3
def QCC:=zM 1365 323 QfN QaB
def QCD:=zP 2523 QCC
def QpQ:=zB ⟨6544687104,408,4,4295491584,2249195520,255,0,0,[]⟩ a3
def QCE:=zM 3185 2115 QfO QpQ
def QCF:=zP 2523 QCE
def QCG:=zP 2523 QpM
def QCH:=zM 4719762 139 QfP QF
def QCI:=zP 2523 QCH
def QCJ:=zP 2523 QpN
def QCK:=zP 2523 QpO
def QCL:=zM 306708498 153 QfQ QF
def QCM:=zP 2523 QCL
def QCN:=zP 2523 QpP
def QCO:=zB Qi (E QBx (E QBI (E QBX (E QCl (E QCn (E QCp (E QCr (E QCt (E QCv (E QCx (E QCy (E QCA (E QCB (E QCD (E QCF (E QCG (E QCI (E QCJ (E QCK (E QCM (E QCN a3))))))))))))))))))))) Qug
def QCP:=zP 3071 QCO
def QpR:=zR QCP
def QpS:=zB ⟨212211,1222,7,201731,10480,u_4,0,0,[]⟩ a3
def QCQ:=zM 15267323918 405 Qgf QpS
def QCR:=zP 2461 QCQ
def QCS:=zM u_m 397 Qgg j_7
def QCT:=zP 2461 QCS
def QCU:=zB ⟨56720834560,2332,7,4576198656,52144635904,QG,0,0,[]⟩ a3
def QCV:=zM 47994552320 2332 Qgh QCU
def QCW:=zP 2461 QCV
def QCX:=zB ⟨704817834,662,7,134381570,570436264,u_M,0,0,[]⟩ a3
def QCY:=zM 50163875886 2449 Qgi QCX
def QCZ:=zP 2461 QCY
def QDa:=zP 2457 Qpl
def QDb:=zP 2457 Qaz
def QDc:=zM Qdh 2328 (V 33879872727) Qaz
def QDd:=zP 2457 QDc
def QDe:=zM 23628087318 393 Qgj Qez
def QDf:=zP 2457 QDe
def QDg:=zB ⟨58902183990,2457,9,4576509958,54325674032,Qe,QU,9316514,[(u_v,7),(Qbn,7),(Qdh,7),(23628087318,6)]⟩ (E QDa (E QDb (E QDd (E QDf a3))))
def QpT:=zM 50175934510 2457 Qgk QDg
def QDh:=zP 2461 QpT
def QDi:=zM Qcn 264 (V 9311701) j_2
def QDj:=zP 2461 QDi
def QDk:=zM QcZ 272 (V 38140753178) j_2
def QDl:=zP 2461 QDk
def QDm:=zM 15270993920 412 Qgl QaA
def QDn:=zP 2461 QDm
def QDo:=zB ⟨973082298,1667,6,402654210,570428088,u_M,0,0,[]⟩ a3
def QDp:=zM 45801971754 2197 Qgm QDo
def QDq:=zP 2461 QDp
def QDr:=zB Qad (E QCR (E QCT (E QCW (E QCZ (E QDh (E QDj (E QDl (E QDn (E QDq a3))))))))) Quk
def QDs:=zP 3551 QDr
def QpU:=zR QDs
def QDt:=zP 1347 QaT
def QDu:=zM 13634868 1283 Qgr QaT
def QDv:=zP 1347 QDu
def QDw:=zP 1347 Qax
def QDx:=zM u_b 258 (V 1355912) Qax
def QDy:=zP 1347 QDx
def QDz:=zB ⟨u_J,1347,8,12846341,1050736,QG,QU,9586785,[(9701733,7),(13634868,7),(u_w,4),(u_b,4)]⟩ (E QDt (E QDv (E QDw (E QDy a3))))
def QDA:=zM u_U 397 Qgs QDz
def QDB:=zP 2445 QDA
def QpV:=zB ⟨613416996,273,4,8388612,605028384,255,0,0,[]⟩ a3
def QDC:=zP 339 QpV
def QDD:=zM 613419264 274 (V 1355912) QpV
def QDE:=zP 339 QDD
def QpW:=zB ⟨630458725,339,8,25428229,605030496,u_4,2080,2275,[(613416996,5),(613419264,5)]⟩ (E QDC (E QDE a3))
def QDF:=zM 771940398 2437 Qgt QpW
def QDG:=zP 2445 QDF
def QDH:=zM 783810606 2441 Qgu QpW
def QDI:=zP 2445 QDH
def QDJ:=zM 783998976 2444 Qgv QdJ
def QDK:=zP 2445 QDJ
def QDL:=zM u_r 129 Qgw Qax
def QDM:=zP 2445 QDL
def QDN:=zM u_V 257 (V 25154396483) Qax
def QDO:=zP 2445 QDN
def QDP:=zB QaL (E QDB (E QDG (E QDI (E QDK (E QDM (E QDO a3)))))) Qum
def QDQ:=zP 3567 QDP
def QpX:=zR QDQ
def QDR:=zM u_U 405 Qgz QbE
def QDS:=zP 3575 QDR
def QpY:=zR QDS
def QDT:=zM u_U 409 QgA QbE
def QDU:=zP 3579 QDT
def QpZ:=zR QDU
def QDV:=zP 1437 QaU
def Qqa:=zM 238609280 412 QgB QaA
def QDW:=zP 1437 Qqa
def QDX:=zB ⟨23997186070,409,7,4568121350,19429064720,u_4,0,0,[]⟩ a3
def QDY:=zM u_W 409 QgC QDX
def QDZ:=zP 1437 QDY
def QEa:=zM 234939278 405 QgD QpS
def QEb:=zP 1437 QEa
def QEc:=zM 3728270 397 QgE j_7
def QEd:=zP 1437 QEc
def QEe:=zM 7989150 1421 QgF QdM
def QEf:=zP 1437 QEe
def QEg:=zM 3146496 264 (V 37740381653) j_2
def QEh:=zP 1437 QEg
def QEi:=zP 1437 Qpe
def QEj:=zB QaM (E QDV (E QDW (E QDZ (E QEb (E QEd (E QEf (E QEh (E QEi a3)))))))) Quo
def QEk:=zP 3581 QEj
def Qqb:=zR QEk
def QeF:=zB ⟨79059,198,6,70659,8400,u_3,0,0,[]⟩ a3
def QEl:=zM u_n 404 QgI QeF
def QEm:=zP 1438 QEl
def Qqc:=zM u_d 1158 QgJ j_0
def QEn:=zP 1438 Qqc
def Qqd:=zM u_g 1170 QgK j_0
def QEo:=zP 1438 Qqd
def QEp:=zM 3145740 264 (V 37639693781) j_2
def QEq:=zP 1438 QEp
def QEr:=zM u_r 144 QgL j_2
def QEs:=zP 1438 QEr
def QEt:=zM u_V 272 QgM j_2
def QEu:=zP 1438 QEt
def QEv:=zP 914 QeA
def QEw:=zM u_c 272 QgN j_2
def QEx:=zP 914 QEw
def QEy:=zB ⟨u_s,914,8,402654470,100663960,u_4,2080,2340,[(1170,4),(u_c,4)]⟩ (E QEv (E QEx a3))
def QEz:=zM u_W 410 QgO QEy
def QEA:=zP 1438 QEz
def QEB:=zM u_S 402 QgP QeF
def QEC:=zP 410 QEB
def QED:=zM 374865942 408 QgQ QeF
def QEE:=zP 410 QED
def QEF:=zM 4719762 138 QgR QbD
def QEG:=zP 410 QEF
def QEH:=zM 5244180 266 QgS QbD
def QEI:=zP 410 QEH
def QEJ:=zB ⟨374867350,410,8,273155334,101712016,QG,QU,9320545,[(u_S,7),(374865942,7),(4719762,5),(5244180,5)]⟩ (E QEC (E QEE (E QEG (E QEI a3))))
def QEK:=zM u_U 412 QgT QEJ
def QEL:=zP 1438 QEK
def QEM:=zM 7866270 1418 QgU j_7
def QEN:=zP 1438 QEM
def QEO:=zB QaN (E QEm (E QEn (E QEo (E QEq (E QEs (E QEu (E QEA (E QEL (E QEN a3))))))))) Quq
def QEP:=zP 3486 QEO
def QEQ:=zB ⟨1056698302,3486,12,418104582,638593720,QaO,32,32,[(511305630,12)]⟩ (E QEP a3)
def QER:=zP 3582 QEQ
def Qqe:=zR QER
abbrev QT:List Nat:=[63,4032,258048,16515072,Qct,Qcu,Qdj,Qdk,Qcv,Qcw,u_5]
def QES:=zP 1485 QdM
def Qqf:=zB ⟨14646775,1485,10,13587719,1059056,Qbl,32,32,[(u_O,10)]⟩ (E QES a3)
def QET:=zP 3483 QpT
def QEU:=zB ⟨67628437438,3483,11,4712826118,62915611320,QaO,32,33,[(50175934510,10)]⟩ (E QET a3)
def QEV:=zP 1355 QdK
def QEW:=zM 13847860 1291 QgY QdK
def QEX:=zP 1355 QEW
def QEY:=zP 1355 QoM
def QEZ:=zP 1355 Qeu
def QFa:=zP 1355 Qph
def QFb:=zB ⟨14114165,1355,9,13063429,1050736,QbW,u_6,596789345,[(9853285,8),(13847860,8),(9584676,5),(9586944,5),(203889,6)]⟩ (E QEV (E QEX (E QEY (E QEZ (E QFa a3)))))
def QFc:=zM 486659933 1363 QgZ QFb
def QFd:=zP 3411 QFc
def QFe:=zB ⟨1023663997,3411,10,419681541,603982456,QJ,32,32,[(486659933,10)]⟩ (E QFd a3)
def QFf:=zP 1498 QdL
def QFg:=zB ⟨937393600,1498,10,298800384,638593216,QJ,32,32,[(u_x,10)]⟩ (E QFf a3)
abbrev QFh:List (QN (Qk 6) QT):=[Qa 962076402574 2670854 h9 QT (V 0x7672c914344f5d56656a6) Qay,Qa 755914289163 687194804227 h9 QT (V 0x5e75244e514308044f38c) Qg,Qa 962076344334 824636342278 h9 QT (V 0x5e75254e61430814553a6365) Qg,Qa 1030796145600 206161367296 h9 QT (V 0x2671e729520f0e604f11408e6e566771368d3e434641238c) Qey,Qa 962307612672 412451127296 h9 QT (V 0x12706502629b1d919a40f30e) QO,Qa 962072675214 549755814150 h9 QT (V 0x7276656a68897c7808103) Qan,Qa 962072731662 687194816518 h9 QT (V 425399283103315023) Qg,Qa 2130303780831 1236950582535 h9 QT (V 0x7672e41664655e86491c60483464ca683200380504) Qay,Qa 2130303907807 137439073543 h9 QT (V 0x8e77e48687a68257496466ca6086871430400c40025cf4cc55048e50d) QdN,Qa 2130312032287 1374396731399 h9 QT (V 0x2e71e51a42a822614344f5d5) Qqf,Qa 4261664001982 275295765766 h9 QT (V 605609457946888230) QEU,Qa 3024406708224 2474045865984 h9 QT (V 0x12706602929b1da19d415354317) QO,Qa 1924152690432 824640013568 h9 QT (V 0x5e75284e614908a048455396368) Qg,Qa 4192911495037 4192307512581 h9 QT (V 281271103877432230) QFe,Qa 4260607815614 2061584549126 h9 QT (V 0x4673693a532842674964b68760a7082c31c52011842825cf4e75294a65a5) QFg,Qa 4260624064574 1374404984838 h9 QT (V 0x2e72691e52a822614344f5d5) Qpk]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QFi:N a9 (B 3583) 14 (B 3583):=QQ 3583 6 QT (QD QT) QFh (by decide +kernel) (by decide +kernel)
def QFj:=zM Qbm 80 Qha Qax
def QFk:=zP 217 QFj
def QFl:=zM u_H 136 Qhb Qax
def QFm:=zP 217 QFl
def QeG:=zB ⟨7635468295,217,8,4312530951,3322937344,QG,2080,2340,[(Qbm,4),(u_H,4)]⟩ (E QFk (E QFm a3))
def QFn:=zP 729 QeG
def QFo:=zM Qda 664 Qhc Qan
def QFp:=zP 729 QFo
def QFq:=zM 13962051597 585 Qhd QaT
def QFr:=zP 729 QFq
def QFs:=zM Qbt 593 Qhe QaT
def QFt:=zP 729 QFs
def QFu:=zB ⟨Qdm,729,10,4448845831,11912871944,Qe,QU,9320609,[(7635468295,9),(Qda,8),(13962051597,7),(Qbt,7)]⟩ (E QFn (E QFp (E QFr (E QFt a3))))
def QFv:=zP 3807 QFu
def Qqg:=zR QFv
def QFw:=zM u_A 1539 Qhf QO
def QFx:=zP 1635 QFw
def QFy:=zM Qbt 609 Qhg QO
def QFz:=zP 1635 QFy
def QFA:=zM u_I 1122 Qhh QO
def QFB:=zP 1635 QFA
def Qqh:=zB ⟨Qdn,1635,10,4714398981,26910655064,Qz,QY,u_k,[(u_A,8),(Qbt,8),(u_I,8)]⟩ (E QFx (E QFz (E QFB a3)))
def QFC:=zP 3823 Qqh
def Qqi:=zR QFC
def QFD:=zM 31146116957 1635 Qhi Qqh
def QFE:=zP 3831 QFD
def Qqj:=zR QFE
def QFF:=zM 3727374 649 Qhj Qg
def QFG:=zP 2713 QFF
def QFH:=zM 10117158 2185 Qhk Qg
def QFI:=zP 2713 QFH
def QFJ:=zM 1331520 74 Qhl QZ
def QFK:=zP 2138 QFJ
def QFL:=zM 9586944 2058 Qhm QZ
def QFM:=zP 2138 QFL
def QeH:=zM u_t 82 Qhn QZ
def QFN:=zP 2138 QeH
def Qqk:=zB ⟨u_L,2138,8,25579776,605030464,QG,QY,145635,[(1331520,5),(9586944,5),(u_t,5)]⟩ (E QFK (E QFM (E QFN a3)))
def Qql:=zM 749912108 2585 Qho Qqk
def QFO:=zP 2713 Qql
def Qqm:=zM u_n 657 Qhp QcE
def QFP:=zP 2713 Qqm
def QFQ:=zB ⟨783999022,2713,10,145408006,638591016,Qe,QU,9312418,[(3727374,8),(10117158,8),(749912108,9),(u_n,7)]⟩ (E QFG (E QFI (E QFO (E QFP a3))))
def QFR:=zP 2777 QFQ
def Qqn:=zB ⟨801042479,2777,11,162451463,638591016,Qbl,32,32,[(783999022,11)]⟩ (E QFR a3)
def QFS:=zP 3835 Qqn
def Qqo:=zR QFS
def QFT:=zM 5768598 1161 Qhq Qg
def QFU:=zP 1241 QFT
def QFV:=zM Qbr 1105 Qhr Qg
def QFW:=zP 1241 QFV
def QFX:=zM 119275975 217 (V 34502113158) QeG
def QFY:=zP 1241 QFX
def QFZ:=zM 391906752 1240 Qhs QeG
def QGa:=zP 1241 QFZ
def QGb:=zB ⟨391906775,1241,10,290194695,101712080,QR,QU,8788130,[(5768598,8),(Qbr,8),(119275975,9),(391906752,9)]⟩ (E QFU (E QFW (E QFY (E QGa a3))))
def QGc:=zP 3837 QGb
def Qqp:=zR QGc
def QGd:=zM 6125015 1230 Qht Qpq
def QGe:=zP 3838 QGd
def Qqq:=zR QGe
def QGf:=zP 1891 QA
def QGg:=zP 1891 QeC
def QGh:=zM Qbt 865 (V 9129300382) QA
def QGi:=zP 1891 QGh
def QGj:=zP 1891 QpA
def QGk:=zP 1891 QpB
def QGl:=zM 30534534912 1826 Qhu QA
def QGm:=zP 1891 QGl
def QdO:=zB ⟨Qdn,1891,9,4714398981,26910655064,Qz,u_8,37086701730,[(218104653,7),(u_A,7),(Qbt,7),(22900899861,7),(u_I,7),(30534534912,7)]⟩ (E QGf (E QGg (E QGi (E QGj (E QGk (E QGm a3))))))
def QGn:=zM 31146116957 1643 Qhv QdO
def QGo:=zP 1787 QGn
def QGp:=zM Qdn 1651 Qhw QdO
def QGq:=zP 1787 QGp
def QGr:=zM Qdo 1707 Qhx QdO
def QGs:=zP 1787 QGr
def QGt:=zM 3408717 587 Qhy QA
def QGu:=zP 2651 QGt
def QGv:=zM 9701733 2123 Qhz QA
def QGw:=zP 2651 QGv
def QGx:=zM 218104653 595 (V 29131547011) QA
def QGy:=zP 2651 QGx
def QP:=zB ⟨u_Y,472,6,4312530944,3322937344,u_3,0,0,[]⟩ a3
def QGz:=zM u_e 2138 QhA QP
def QGA:=zP 2651 QGz
def QGB:=zM u_y 2585 QhB QP
def QGC:=zP 2651 QGB
def Qqr:=zB ⟨766774125,2651,9,161743109,605031016,Qz,u_6,579479714,[(3408717,7),(9701733,7),(218104653,7),(u_e,7),(u_y,7)]⟩ (E QGu (E QGw (E QGy (E QGA (E QGC a3)))))
def QGD:=zM 25087968704 1274 QhC Qqr
def QGE:=zP 1787 QGD
def QGF:=zM Qdp 1722 QhD Qqr
def QGG:=zP 1787 QGF
def QGH:=zM u_d 1670 QhE QP
def QGI:=zP 1942 QGH
def QGJ:=zM u_n 916 QhF QA
def QGK:=zP 1942 QGJ
def QGL:=zM u_S 1426 QhG QA
def QGM:=zP 1942 QGL
def QGN:=zM Qbu 1428 QhH QA
def QGO:=zP 1942 QGN
def Qqs:=zM u_g 1682 QhI QP
def QGP:=zP 1942 Qqs
def QeI:=zB ⟨503441310,1942,9,402769158,100672152,Qe,u_6,579479714,[(u_d,7),(u_n,7),(u_S,7),(Qbu,7),(u_g,7)]⟩ (E QGI (E QGK (E QGM (E QGO (E QGP a3)))))
def QGQ:=zM 255591375 731 QhJ QeI
def QGR:=zP 1787 QGQ
def QGS:=zM Qdm 761 QhK QeI
def QGT:=zP 1787 QGS
def QGU:=zM Qcl 1273 QhL QeI
def QGV:=zP 1787 QGU
def QGW:=zB ⟨33814218719,1787,12,4721476871,29092741848,QbV,u_l,151907130288290,[(31146116957,10),(Qdn,10),(Qdo,10),(25087968704,10),(Qdp,10),(255591375,10),(Qdm,10),(Qcl,10)]⟩ (E QGo (E QGq (E QGs (E QGE (E QGG (E QGR (E QGT (E QGV a3))))))))
def QGX:=zP 3839 QGW
def Qqt:=zR QGX
def Qqu:=zM Qco 793 QhM QaU
def QGY:=zP 2909 Qqu
def QeJ:=zB ⟨u_C,477,10,4321071111,38219554848,Ql,32,32,[(42540466215,10)]⟩ (E j_5 a3)
def QGZ:=zM u_C 2397 QhN QeJ
def QHa:=zP 2909 QGZ
def Qqv:=zM u_m 781 QhO j_7
def QHb:=zP 2909 Qqv
def QHc:=zM 50176122880 2844 QhP j_4
def QHd:=zP 2908 QHc
def QHe:=zB ⟨51266908160,2908,10,4457418752,46809489408,Ql,32,32,[(50176122880,10)]⟩ (E QHd a3)
def QHf:=zP 2909 QHe
def QHg:=zB ⟨55848209716,1321,6,4307551492,51540658224,u_4,0,0,[]⟩ a3
def QHh:=zM 49404182574 2825 QhQ QHg
def QHi:=zP 2909 QHh
def QHj:=zB ⟨27924211354,1551,7,6915074,27917296280,Qag,0,0,[]⟩ a3
def QHk:=zM 45812981802 2589 QhR QHj
def QHl:=zP 2909 QHk
def Qqw:=zM Qck 2133 QhS j_c
def QHm:=zP 2645 Qqw
def QHn:=zB ⟨46892494891,2645,8,151162883,46741332008,Qe,32,33,[(Qck,7)]⟩ (E QHm a3)
def QHo:=zP 2901 QHn
def QHp:=zB ⟨771943342,903,8,134398214,637545128,Qe,0,0,[]⟩ a3
def QHq:=zM 50164064302 2837 QhT QHp
def QHr:=zP 2901 QHq
def QHs:=zM u_p 2389 QhU j_9
def QHt:=zP 2901 QHs
def QHu:=zM 15267266574 785 QhV QdH
def QHv:=zP 2901 QHu
def QHw:=zB ⟨51254587439,2901,10,4446146567,46808440872,QE,QU,9574497,[(46892494891,9),(50164064302,9),(u_p,9),(15267266574,6)]⟩ (E QHo (E QHr (E QHt (E QHv a3))))
def QHx:=zP 2909 QHw
def QHy:=zB ⟨33294249984,1868,7,4302163968,28992086016,Qaw,0,0,[]⟩ a3
def QHz:=zM 50478379008 2892 (V 37098689943) QHy
def QHA:=zP 2909 QHz
def QHB:=zP 2909 Qqw
def Qqx:=zB Qar (E QGY (E QHa (E QHb (E QHf (E QHi (E QHl (E QHx (E QHA (E QHB a3))))))))) Qut
def QHC:=zP 3935 Qqx
def Qqy:=zR QHC
def QHD:=zM Qco 809 QhZ QaU
def QHE:=zP 811 QHD
def QHF:=zB ⟨15270937486,811,9,4431806726,10839130760,Qag,32,32,[(Qco,9)]⟩ (E QHE a3)
def QHG:=zP 1835 QHF
def QHH:=zP 1489 QaU
def QcF:=zB ⟨520095711,1489,9,419431687,100664024,Qag,32,32,[(u_s,9)]⟩ (E QHH a3)
def QHI:=zM 23997187478 1323 Qia QcF
def QHJ:=zP 1835 QHI
def QHK:=zP 1433 Qpd
def QHL:=zM Qbv 408 Qib Qaz
def QHM:=zP 1433 QHL
def Qqz:=zB ⟨40812306432,396,5,4304027648,36508278784,u_3,0,0,[]⟩ a3
def QHN:=zM 7341852 1289 Qic Qqz
def QHO:=zP 1433 QHN
def QdP:=zB ⟨u_B,1433,9,409470214,101712536,Qe,QY,145570,[(u_o,7),(Qbv,7),(7341852,6)]⟩ (E QHK (E QHM (E QHO a3)))
def QHP:=zM u_B 1803 Qid QdP
def QHQ:=zP 1835 QHP
def QHR:=zM 23997186070 1321 Qie QaU
def QHS:=zP 1833 QHR
def QqA:=zB ⟨32723435550,1833,9,4704436230,28018999320,Qz,32,32,[(23997186070,9)]⟩ (E QHS a3)
def QHT:=zP 1835 QqA
def QHU:=zM Qbv 650 Qif j_0
def QHV:=zP 2699 QHU
def QHW:=zM u_y 2569 Qig j_0
def QHX:=zP 2699 QHW
def QHY:=zB ⟨783813550,2699,9,145228038,638585512,Qe,2080,2210,[(Qbv,7),(u_y,7)]⟩ (E QHV (E QHX a3))
def QHZ:=zM 32715573150 1827 Qih QHY
def QIa:=zP 1835 QHZ
def QIb:=zM Qdp 1834 Qii Qeq
def QIc:=zP 1835 QIb
def QId:=zB ⟨973082298,2706,7,402654210,570428088,u_M,0,0,[]⟩ a3
def QIe:=zM 28353496730 1571 Qij QId
def QIf:=zP 1835 QIe
def QIg:=zB ⟨32723437470,1835,11,4704437510,28018999960,QE,u_5,2441177602145,[(15270937486,10),(23997187478,10),(u_B,10),(32723435550,10),(32715573150,10),(Qdp,10),(28353496730,8)]⟩ (E QHG (E QHJ (E QHQ (E QHT (E QIa (E QIc (E QIf a3)))))))
def QIh:=zP 3951 QIg
def QqB:=zR QIh
def QIi:=zM 7989150 1799 Qik Qpt
def QIj:=zP 3959 QIi
def QqC:=zR QIj
def QIk:=zM 771940398 2833 Qil QaA
def QIl:=zP 3859 QIk
def QeK:=zM 906190902 3345 Qim QaA
def QIm:=zP 3859 QeK
def QIn:=zP 2710 Qpx
def QIo:=zM u_g 658 Qin Qaz
def QIp:=zP 2710 QIo
def QIq:=zP 2710 Qpy
def QIr:=zB ⟨Qbw,2710,9,402883586,570436280,Qe,QY,u_k,[(u_a,7),(u_g,7),(Qbq,7)]⟩ (E QIn (E QIp (E QIq a3)))
def QIs:=zM Qbw 3603 Qio QIr
def QIt:=zP 3859 QIs
def QIu:=zM u_d 1539 Qip Qaz
def QIv:=zP 3859 QIu
def QIw:=zM 771943296 2834 Qiq Qer
def QIx:=zP 3859 QIw
def QIy:=zB ⟨1040445374,3859,11,402900230,637545144,QE,u_6,596777122,[(771940398,9),(906190902,9),(Qbw,10),(u_d,7),(771943296,8)]⟩ (E QIl (E QIm (E QIt (E QIv (E QIx a3)))))
def QIz:=zP 3963 QIy
def QqD:=zR QIz
def QIA:=zM 801045487 2909 Qir Qqx
def QIB:=zP 3965 QIA
def QqE:=zR QIB
def QIC:=zM u_a 3078 Qis Qan
def QID:=zP 3606 QIC
def QIE:=zM u_g 1554 Qit Qan
def QIF:=zP 3606 QIE
def QIG:=zM Qbx 2580 Qiu Qan
def QIH:=zP 3606 QIG
def QII:=zB ⟨Qbw,3606,10,402883586,570436280,Qe,QY,u_k,[(u_a,8),(u_g,8),(Qbx,8)]⟩ (E QID (E QIF (E QIH a3)))
def QIJ:=zP 3966 QII
def QqF:=zR QIJ
abbrev QC:List Nat:=[63,4032,258048,16515072,Qct,Qcu,Qdj,Qcv,Qdl,Qcw,u_5]
def QIK:=zM u_h 1361 Qfd j_W
def QIL:=zP 1393 QIK
def QcG:=zB ⟨57797512565,1393,9,4580181253,53217331312,Qe,32,32,[(u_h,9)]⟩ (E QIL a3)
def QIM:=zP 2649 Qql
def QeL:=zB ⟨766955565,2649,9,161927173,605028392,QbW,32,32,[(749912108,9)]⟩ (E QIM a3)
def QIN:=zM 56720624896 2330 Qiv QaA
def QIO:=zP 2334 QIN
def QeM:=zB ⟨56720837888,2334,9,4576199936,52144637952,Qaw,32,32,[(56720624896,9)]⟩ (E QIO a3)
def QIP:=zM Qby 3356 Qiw j_4
def QIQ:=zP 3358 QIP
def QqG:=zB ⟨58902408576,3358,10,4576724224,54325684352,QE,32,32,[(Qby,10)]⟩ (E QIQ a3)
def QIR:=zP 1807 Qqv
def QIS:=zM u_u 1291 Qix j_7
def QIT:=zP 1807 QIS
def QIU:=zB ⟨Qdf,1358,8,4300035328,20402151616,Qe,0,0,[]⟩ a3
def QIV:=zM Qdq 1806 Qiy QIU
def QIW:=zP 1807 QIV
def QIX:=zM u_d 1543 Qiz QP
def QIY:=zP 1807 QIX
def QIZ:=zB ⟨32220243870,1807,10,4301899014,27918344856,Ql,QU,9312418,[(u_m,8),(u_u,8),(Qdq,9),(u_d,7)]⟩ (E QIR (E QIT (E QIW (E QIY a3))))
def QJa:=zP 1871 QIZ
def QqH:=zB ⟨33294251999,1871,11,4302165255,28992086744,QaO,32,32,[(32220243870,11)]⟩ (E QJa a3)
def QJb:=zM u_o 771 QiA j_0
def QJc:=zP 2823 QJb
def QJd:=zM Qbx 2565 QiB j_0
def QJe:=zP 2823 QJd
def QJf:=zM 771943296 2822 QiC j_c
def QJg:=zP 2823 QJf
def QqI:=zB ⟨771943342,2823,9,134398214,637545128,Qe,QY,u_k,[(u_o,7),(Qbx,7),(771943296,7)]⟩ (E QJc (E QJe (E QJg a3)))
def QJh:=zM 58888249398 3365 QiD QqI
def QJi:=zP 3367 QJh
def QJj:=zB ⟨58888252854,3367,10,4563617030,54324635824,Ql,32,32,[(58888249398,10)]⟩ (E QJi a3)
def QJk:=zP 3222 Qqc
def QJl:=zP 3222 Qqd
def QJm:=zM Qbx 2196 QiE Qaz
def QJn:=zP 3222 QJm
def QJo:=zB ⟨Qbw,3222,9,402883586,570436280,Qe,QY,u_k,[(u_d,7),(u_g,7),(Qbx,7)]⟩ (E QJk (E QJl (E QJn a3)))
def QJp:=zP 3230 QJo
def QJq:=zB ⟨988524218,3230,10,418087938,570436280,Ql,32,32,[(Qbw,10)]⟩ (E QJp a3)
def QJr:=zP 3473 QaU
def QJs:=zB ⟨1040191422,3473,9,402654470,637536952,Qaw,32,32,[(u_s,9)]⟩ (E QJr a3)
def QJt:=zP 3857 QeK
def QJu:=zB ⟨1040441406,3857,9,402898950,637542456,Qag,32,32,[(906190902,9)]⟩ (E QJt a3)
abbrev QJv:List (QN (Qk 6) QC):=[Qa 755914289163 687194804227 h9 QC (V 0x5e55244e714d08c04f44f380343) Qg,Qa 962076401664 412319531008 h9 QC (V 0x5e55274e614d08f04e466395367) Qg,Qa 1030796084175 618478174471 h9 QC (V 0x2652932010e61146e76657156a63e4346412380) Qey,Qa 1580554089943 343602451719 h9 QC (V (Nat.lor (Nat.shiftLeft 13037515633201942 64) 9227885963264992742)) Qqf,Qa 2061592168350 6817030 h9 QC (V (Nat.lor (Nat.shiftLeft 0x2e51872812138e778988381516800 64) 1195272931898386068)) QcG,Qa 962072732544 137439002880 h9 QC (V 0x7256676a68877c980810d04f08e) Qan,Qa 962072731662 687194816518 h9 QC (V 0x5e55264e714d08e04f44f343) Qg,Qa 2061584426910 2061584418054 h9 QC (V 0x3a54673e83266877496ca60850d5e85504a50811430c4001) QeL,Qa 2061592168350 1649274258694 h9 QC (V 0x2650e66e75680486654ca1147286a6) QdP,Qa 2130303780831 1992864826631 h9 QC (V 0x8a57272a45a84268c77492c65e4448801683200504382) QeM,Qa 2130303907807 1099511747847 h9 QC (V 0x7e56671e43664e88e47492c64485ca8a670f28c40e58e801683200382504) QqG,Qa 2130303907807 1168231224583 h9 QC (V 0x8e57671664645e87c76490483464ca78660f00e490808683504) QeJ,Qa 2130312034271 274885104903 h9 QC (V 569008776352008230) QqH,Qa 2130823872543 825053151239 h9 QC (V 0x2651e81a42a62270d905c01811a09b6dc65a) QcF,Qa 2130823872543 1374808965127 h9 QC (V 0x2651e71a42a62280d905b01811a09c) QcF,Qa 1511834256768 412321580288 h9 QC (V 0x5e55284e614708a048466396368) Qg,Qa 3161107991470 2748790079750 h9 QC (V 0x6657c76a68086e784972988b597105) QqA,Qa 3229815602159 549755998471 h9 QC (V 0x6657e91e43660677648cb2c64481496a680820c08f72788928040f103) QJj,Qa 3779571224055 3642132268295 h9 QC (V 0x8a57292a45a84268c774b2c65e4448801685200504382) QeM,Qa 4260607815614 1924145595654 h9 QC (V 0xe52696e73e856614776944a5c810d72858e6654c2) QJq,Qa 4261647745086 1374792187910 h9 QC (V 0x2652e91e72a62280d915d05b11a09c) QJs,Qa 4261647745086 4123571257350 h9 QC (V 244679354724807720) QJu]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QJw:N a9 (B 3967) 14 (B 3967):=QQ 3967 6 QC (QD QC) QJv (by decide +kernel) (by decide +kernel)
def QJx:=zM 212211 3139 QiF QaA
def QJy:=zP 3411 QJx
def QJz:=zP 3411 QeK
def QJA:=zM Qbu 1297 QiG Qqz
def QJB:=zP 1363 QJA
def QqJ:=zB ⟨647651328,396,5,9060352,638590976,u_3,0,0,[]⟩ a3
def QqK:=zM 117469632 338 QiH QqJ
def QJC:=zP 1363 QqK
def QJD:=zB ⟨385971671,1363,8,285299975,100671696,QR,2080,2210,[(Qbu,6),(117469632,6)]⟩ (E QJB (E QJC a3))
def QJE:=zP 3411 QJD
def QJF:=zP 470 Qpi
def QJG:=zP 470 Qpf
def QJH:=zM 620759397 338 QiI QqJ
def QJI:=zP 470 QJH
def QqL:=zB ⟨u_7,470,9,16929031,637544672,Qz,QY,145761,[(654313959,8),(u_i,4),(620759397,6)]⟩ (E QJF (E QJG (E QJI a3)))
def QJJ:=zM u_7 2387 QiJ QqL
def QJK:=zP 3411 QJJ
def QJL:=zP 3411 QqK
def QqM:=zB ⟨922975735,3411,11,285431047,637544688,Ql,u_6,629549218,[(212211,9),(906190902,9),(385971671,9),(u_7,10),(117469632,6)]⟩ (E QJy (E QJz (E QJE (E QJK (E QJL a3)))))
def QJM:=zM u_C 2461 QiK QqM
def QJN:=zP 3999 QJM
def QqN:=zR QJN
def QJO:=zM 486541149 1795 QiL QbE
def QJP:=zP 4015 QJO
def QqO:=zR QJP
def QJQ:=zM 7604061 1795 QiM QbE
def QJR:=zP 4023 QJQ
def QqP:=zR QJR
def QbG:=zB ⟨834931825,2131,7,298058753,536873072,QG,0,0,[]⟩ a3
def QJS:=zM Qbo 2131 (V 23896855692) QbG
def QJT:=zP 2387 QJS
def QJU:=zM Qbp 2323 QiN QbG
def QJV:=zP 2387 QJU
def QqQ:=zM 70737 67 QiO QZ
def QJW:=zP 2387 QqQ
def QJX:=zM 335626260 273 QiP QZ
def QJY:=zP 2387 QJX
def QqR:=zB ⟨u_N,2387,9,285431045,603981936,QR,QU,9586785,[(Qbo,8),(Qbp,8),(70737,5),(335626260,5)]⟩ (E QJT (E QJV (E QJW (E QJY a3))))
def QJZ:=zP 2395 QqR
def QqS:=zB ⟨903306613,2395,10,298276101,u_P,Qbl,32,32,[(u_N,10)]⟩ (E QJZ a3)
def QKa:=zM 903306613 3355 QiQ QqS
def QKb:=zP 3483 QKa
def QKc:=zM 937390135 3481 QiR QqS
def QKd:=zP 3483 QKc
def QKe:=zM Qdr 424 QiS QcE
def QKf:=zP 2488 QKe
def QKg:=zB ⟨6923930,647,7,6915074,8856,QG,0,0,[]⟩ a3
def QKh:=zM 56720834560 2360 QiT QKg
def QKi:=zP 2488 QKh
def QKj:=zM 920346624 2456 QiU QbG
def QKk:=zP 2488 QKj
def QqT:=zM 21810462720 304 QiV QZ
def QKl:=zP 2488 QqT
def QKm:=zB ⟨Qby,2488,9,4576722944,54325682176,Qz,QU,9574498,[(Qdr,7),(56720834560,8),(920346624,8),(21810462720,5)]⟩ (E QKf (E QKi (E QKk (E QKl a3))))
def QKn:=zM 784001920 2458 QiW QKm
def QKo:=zP 3482 QKn
def QdQ:=zB ⟨1056698240,3482,10,418104576,638593664,QJ,32,32,[(784001920,10)]⟩ (E QKo a3)
def QKp:=zM 869219571 3227 QiX QdQ
def QKq:=zP 3483 QKp
def QKr:=zM 937393600 3482 QiY QdQ
def QKs:=zP 3483 QKr
def QKt:=zM 162279 2243 QiZ QbG
def QKu:=zP 2259 QKt
def QKv:=zM u_z 2131 Qja QbG
def QKw:=zP 2259 QKv
def QKx:=zM 155686 2177 (V 24932308162) QZ
def QKy:=zP 2259 QKx
def QKz:=zP 2259 QeH
def QKA:=zB ⟨u_7,2259,9,16929031,637544672,Qz,QU,9586785,[(162279,8),(u_z,8),(155686,5),(u_t,5)]⟩ (E QKu (E QKw (E QKy (E QKz a3))))
def QqU:=zM u_7 2451 Qjb QKA
def QKB:=zP 3483 QqU
def QKC:=zM 79059 1155 Qjc QcE
def QKD:=zP 3483 QKC
def QKE:=zM u_X 394 (V 18457847250) QcE
def QKF:=zP 3483 QKE
def QKG:=zM 143395 2177 (V 24898753728) QZ
def QKH:=zP 3483 QKG
def QKI:=zM u_t 274 Qjd QZ
def QKJ:=zP 3483 QKI
def QKK:=zB Qai (E QKb (E QKd (E QKq (E QKs (E QKB (E QKD (E QKF (E QKH (E QKJ a3))))))))) Quw
def QKL:=zP 4027 QKK
def QqV:=zR QKL
def QKM:=zM 664697319 2461 Qji QqM
def QKN:=zP 4029 QKM
def QqW:=zR QKN
def QKO:=zM 903306613 3358 Qjj Qqn
def QKP:=zP 4030 QKO
def QqX:=zR QKP
abbrev QI:List Nat:=[63,4032,258048,16515072,Qct,Qcu,Qdk,Qcv,Qdl,Qcw,u_5]
def QKQ:=zP 857 Qqu
def QcH:=zB ⟨Qdm,857,9,4448845831,11912871944,Qe,32,32,[(Qco,9)]⟩ (E QKQ a3)
def QKR:=zP 1437 QdM
def QqY:=zB ⟨920350134,1437,10,281756934,638593200,Ql,32,32,[(u_O,10)]⟩ (E QKR a3)
def QKS:=zB ⟨40812308864,426,7,4304027904,36508280960,u_4,0,0,[]⟩ a3
def QKT:=zM 7518056896 426 Qjk QKS
def QKU:=zP 1451 QKT
def QKV:=zB ⟨647653760,410,7,9060608,638593152,QG,0,0,[]⟩ a3
def QKW:=zM Qcq 1187 Qjl QKV
def QKX:=zP 1451 QKW
def QeN:=zB ⟨5592405,331,7,4543749,1048656,134217727,0,0,[]⟩ a3
def QKY:=zM 5592405 1291 Qjm QeN
def QKZ:=zP 1451 QKY
def QLa:=zM 6123543 1417 Qjn QeN
def QLb:=zP 1451 QLa
def QLc:=zB ⟨Qcp,1451,10,4300035335,20402151632,QJ,QU,9054370,[(7518056896,8),(Qcq,8),(5592405,8),(6123543,8)]⟩ (E QKU (E QKX (E QKZ (E QLb a3))))
def QLd:=zM u_p 2453 Qjo QqL
def QLe:=zP 2965 QLd
def QqZ:=zB ⟨51254587439,2965,10,4446146567,46808440872,QE,32,32,[(u_p,10)]⟩ (E QLe a3)
def QLf:=zP 2899 QqR
def Qra:=zB ⟨1023663997,2899,10,419681541,603982456,QJ,32,32,[(u_N,10)]⟩ (E QLf a3)
def QLg:=zM u_W 779 Qjp QaU
def QLh:=zP 2827 QLg
def QLi:=zB ⟨783813550,2827,9,145228038,638585512,Qe,32,32,[(u_W,9)]⟩ (E QLh a3)
def QLj:=zP 2963 QqU
def QLk:=zB ⟨788724719,2963,10,151179527,637545192,QE,32,32,[(u_7,10)]⟩ (E QLj a3)
def QLl:=zM Qby 3384 Qjq Qpj
def QLm:=zP 3386 QLl
def QeO:=zB ⟨58902408576,3386,10,4576724224,54325684352,QE,32,32,[(Qby,10)]⟩ (E QLm a3)
def QLn:=zM 855850227 3207 Qjr QdL
def QLo:=zP 3719 QLn
def Qrb:=zB ⟨990101243,3719,10,419664899,570436344,QE,32,32,[(855850227,10)]⟩ (E QLo a3)
abbrev QLp:List (QN (Qk 6) QI):=[Qa 1443109012821 1168231105797 h9 QI (V 0x5e45264e814608804a440388344) Qg,Qa 1443114517824 343601841408 h9 QI (V 0x5e45284e614608a048452396368) Qg,Qa 1580548060631 137439040775 h9 QI (V 0x7e46460404cc8686ca0c45507a660800248e82568750d) QcH,Qa 1992872429405 1649273996549 h9 QI (V 0x2640e66e75681c60486644ca2921147282006a6) QdP,Qa 481153806336 412333658112 h9 QI (V 0x1240650262981d919a40c30e) QO,Qa 1465657591104 73014445312 h9 QI (V 0x7246686a689e7de10604a088) Qan,Qa 1992872429405 6554885 h9 QI (V (Nat.lor (Nat.shiftLeft 0x2e42802128e778988381516 64) 9265723464129537684)) QcG,Qa 2130311907295 1236957660423 h9 QI (V (Nat.lor (Nat.shiftLeft 0x2e47671664655e81c66490483464ca20068 64) 3711054339808252946)) QqY,Qa 2130311907295 1443116090631 h9 QI (V 0x3247a71a50284a63657c904a4c84288835823a6815) QLc,Qa 3230604128303 275029086215 h9 QI (V 550721837488044070) QqZ,Qa 3230604128303 824784900103 h9 QI (V 0x1647692e54665e70586691e935a4db0806a421838050300c6261a448f) Qex,Qa 3780493970935 3779856434439 h9 QI (V 0x4244693e53263a810614b0c700808a2982dd25919a21c6c1) Qra,Qa 3780508388800 1580846548224 h9 QI (V 0x3e43694653a64282461cb6d865d5524d7) QdQ,Qa 2543241396261 2473917939717 h9 QI (V 0x1240690262981dd19a426345302) QO,Qa 3092388252525 549766562053 h9 QI (V 0x6641c60404d27696a66e7) QLi,Qa 3230603938799 3092527448327 h9 QI (V 226365617446220710) QLk,Qa 3780494192695 1099797057543 h9 QI (V 0x3646697e51e64e84588e92da5dc38068580120250440c7188a428058c) QeO,Qa 4054449372923 1717987152899 h9 QI (V 442609051708061480) Qrb,Qa 2818186412073 2748930064385 h9 QI (V 0x1240690272a71c518341835d31b) QO,Qa 3368076443697 3298820096001 h9 QI (V 0x1240690282a81c51a441835d31c) QO]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QLq:N a9 (B 4031) 14 (B 4031):=QQ 4031 6 QI (QD QI) QLp (by decide +kernel) (by decide +kernel)
def QLr:=zP 1499 QP
def Qrc:=zM Qbn 1432 (V 32789087382) QP
def QLs:=zP 1499 Qrc
def QaV:=zB ⟨u_J,1355,7,12846341,1050736,QG,0,0,[]⟩ a3
def QdR:=zM u_F 1355 Qjs QaV
def QLt:=zP 1499 QdR
def QeP:=zM u_u 1419 Qjt QaV
def QLu:=zP 1499 QeP
def QLv:=zM u_q 1419 (V 18379923) QaV
def QLw:=zP 1435 QLv
def QLx:=zB ⟨u_Q,1435,8,281543942,638585008,Qz,32,32,[(u_q,8)]⟩ (E QLw a3)
def Qrd:=zM u_E 1491 Qju QLx
def QLy:=zP 1499 Qrd
def Qre:=zB ⟨QcX,1499,10,4585161991,20502806736,Ql,u_6,562702563,[(u_Y,7),(Qbn,7),(u_F,8),(u_u,8),(u_E,9)]⟩ (E QLr (E QLs (E QLt (E QLu (E QLy a3)))))
def QLz:=zP 1503 Qre
def QLA:=zP 989 QP
def QLB:=zM Qda 920 (V 32772306069) QP
def QLC:=zP 989 QLB
def QLD:=zM u_m 909 Qjv QaV
def QLE:=zP 973 QLD
def QcI:=zM u_Z 328 Qjw Qh
def QLF:=zP 973 QcI
def QeQ:=zB ⟨16110120975,973,8,4297904135,11812216840,QR,2080,2336,[(u_m,8),(u_Z,4)]⟩ (E QLE (E QLF a3))
def QLG:=zP 989 QeQ
def QLH:=zP 989 QcI
def QeR:=zM Qbm 336 Qjx Qh
def QLI:=zP 989 QeR
def Qrf:=zM Qcn 776 Qjy Qh
def QLJ:=zP 989 Qrf
def QLK:=zM QcZ 784 Qjz Qh
def QLL:=zP 989 QLK
def Qrg:=zB QdE (E QLA (E QLC (E QLG (E QLH (E QLI (E QLJ (E QLL a3))))))) Qux
def QLM:=zM 25088061463 1501 QjB Qrg
def QLN:=zP 1503 QLM
def QLO:=zP 1502 QP
def QLP:=zP 1502 Qrc
def QLQ:=zP 988 QeR
def QdS:=zM u_H 392 QjC Qh
def QLR:=zP 988 QdS
def QLS:=zP 988 Qrf
def QLT:=zB ⟨16361779200,988,8,4448899072,11912880128,Qe,QY,149796,[(Qbm,4),(u_H,4),(Qcn,4)]⟩ (E QLQ (E QLR (E QLS a3)))
def QLU:=zM 25088061440 1500 QjD QLT
def QLV:=zP 1502 QLU
def QLW:=zP 1502 QcI
def QLX:=zP 1502 QeR
def QLY:=zP 1502 QdS
def Qrh:=zM 21480079360 1288 QjE Qh
def QLZ:=zP 1502 Qrh
def Qri:=zM 21810380800 1296 QjF Qh
def QMa:=zP 1502 Qri
def QMb:=zB QK (E QLO (E QLP (E QLV (E QLW (E QLX (E QLY (E QLZ (E QMa a3)))))))) QuD
def QMc:=zP 1503 QMb
def QMd:=zP 1487 QcI
def QMe:=zP 1487 QdS
def QMf:=zP 1487 Qrh
def QMg:=zP 1487 QdR
def QMh:=zP 1487 QeP
def QMi:=zM Qdb 1421 QjO QaV
def QMj:=zP 1487 QMi
def QMk:=zM Qdc 1485 QjP QeQ
def QMl:=zP 1487 QMk
def QcJ:=zB ⟨754977645,851,6,150995205,603982440,QG,0,0,[]⟩ a3
def Qrj:=zM Qcq 1223 QjQ QcJ
def QMm:=zP 1487 Qrj
def QMn:=zB QX (E QMd (E QMe (E QMf (E QMg (E QMh (E QMj (E QMl (E QMm a3)))))))) QuI
def QMo:=zP 1503 QMn
def QMp:=zP 1503 QP
def QMq:=zB ⟨7635496960,476,7,4312551424,3322945536,u_4,0,0,[]⟩ a3
def QMr:=zM Qdd 1436 QjX QMq
def QMs:=zP 1503 QMr
def QMt:=zP 1503 QdR
def Qrk:=zM Qcr 1363 QjY QaV
def QMu:=zP 1503 Qrk
def QMv:=zP 1503 QeP
def QMw:=zP 1503 Qrd
def QMx:=zP 1503 Qri
def QMy:=zM 5370040320 332 QjZ QaB
def QMz:=zP 1503 QMy
def QMA:=zM 5452595205 337 Qka QaB
def QMB:=zP 1503 QMA
def QMC:=zM 5452615680 340 Qkb QaB
def QMD:=zP 1503 QMC
def QME:=zP 1503 QpQ
def QMF:=zM Qde 1292 Qkc QaB
def QMG:=zP 1503 QMF
def QdT:=zB ⟨u_a,1159,5,197634,10416,u_3,0,0,[]⟩ a3
def QMH:=zM u_v 1425 Qkd QdT
def QMI:=zP 1503 QMH
def QMJ:=zB ⟨9701733,331,5,8651013,1050720,u_3,0,0,[]⟩ a3
def QMK:=zM u_I 1362 Qke QMJ
def QML:=zP 1503 QMK
def QMM:=zP 1503 Qrj
def QMN:=zM QcY 1235 Qkf QcJ
def QMO:=zP 1503 QMN
def QMP:=zP 855 QcJ
def QMQ:=zB ⟨755161965,855,7,151179525,603982440,Qe,32,32,[(754977645,7)]⟩ (E QMP a3)
def QMR:=zM 24696157655 1479 Qkg QMQ
def QMS:=zP 1503 QMR
def QMT:=zB Qb (E QLz (E QLN (E QMc (E QMo (E QMp (E QMs (E QMt (E QMu (E QMv (E QMw (E QMx (E QMz (E QMB (E QMD (E QME (E QMG (E QMI (E QML (E QMM (E QMO (E QMS a3))))))))))))))))))))) QvC
def QMU:=zP 4063 QMT
def Qrl:=zR QMU
abbrev Qaa:List Nat:=[68719476799,137438957504,274878164992,Qds,Qdt,1090785345,2181570690,4363141380,8726282760,Qdu,u_8]
def QMV:=zP 2139 Qqk
def QMW:=zB ⟨630610277,2139,9,25579781,605030496,Qaw,32,32,[(u_L,9)]⟩ (E QMV a3)
def QMX:=zP 1436 Qqa
def Qrm:=zB ⟨511305600,1436,9,409584896,101720704,QR,32,32,[(238609280,9)]⟩ (E QMX a3)
def QMY:=zP 2887 QqI
def QMZ:=zB ⟨788724719,2887,10,151179527,637545192,QE,32,32,[(771943342,10)]⟩ (E QMY a3)
def QNa:=zB ⟨40358903845,345,7,4320395269,36038508576,u_4,0,0,[]⟩ a3
def QNb:=zM Qdv 1317 QlN QNa
def QNc:=zP 1383 QNb
def QNd:=zM Qbs 1347 QlO j_7
def QNe:=zP 1383 QNd
def QNf:=zM Qdw 1378 QlP QbC
def QNg:=zP 1383 QNf
def QNh:=zB ⟨25082033623,1383,10,4580267271,20501766352,Ql,QY,u_k,[(Qdv,8),(Qbs,8),(Qdw,8)]⟩ (E QNc (E QNe (E QNg a3)))
abbrev QNi:List (QN (Qk 6) Qaa):=[Qa 1305921717199 1305821053191 h9 Qaa (V 0x3a869951921b0984657475db2c9146324601481183) QMW,Qa 1306055935447 285213959 h9 Qaa (V 0x7682d915a4585dc6650483464ca6a4380504) Qay,Qa 1305753944389 1236967358725 h9 Qaa (V 0x5e85244e515a048458380346) Qg,Qa 1306005603604 1168499541252 h9 Qaa (V 0x5e85254e415a08804845c38a344) Qg,Qa 1580967499353 344016917505 h9 Qaa (V 0x2683d855c1e56683464ca2246833805042a671840c58c) Qrm,Qa 1305821053513 206309425153 h9 Qaa (V 0x12806502429b1c9183418343324) QO,Qa 1305770721670 1099511628038 h9 Qaa (V 0x7286656a48a57c7801124048) Qan,Qa Qbz 137456537863 h9 Qaa (V 0x8e87e68677a482575964d6d360168714704e0d40020885ce4cc552488506) QdN,Qa 2130508301068 618611654916 h9 Qaa (V 0x2681e51a62a72240da06400e11466860f715) QcF,Qa 3787204882887 416628625671 h9 Qaa (V 0x6687696a46e56261e82df20126818d3644603823c130206615e0800e4) QMZ,Qa 3454512661568 2336747422720 h9 Qaa (V 0x1280690252981de41c362318) QO,Qa 3802472207701 73299744005 h9 Qaa (V 461758126886379620) QNh,Qa 4059903033669 691506774277 h9 Qaa (V 0x2681e91a42a72250da0600021140a56d865e6257126a4) QcF,Qa 3377069031433 2267893727233 h9 Qaa (V 0x12806902429b1e118341835e324) QO]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QNj:N a9 (B 4079) 14 (B 4079):=QQ 4079 6 Qaa (QD Qaa) QNi (by decide +kernel) (by decide +kernel)
def QNk:=zM Qdo 1955 QlQ QdO
def QNl:=zP 1959 QNk
def QNm:=zM u_X 454 QlR QA
def QNn:=zP 1510 QNm
def QNo:=zM 7518056448 484 QlS QA
def QNp:=zP 1510 QNo
def QNq:=zM 22554084672 1378 QlT QA
def QNr:=zP 1510 QNq
def QNs:=zM 23628088704 1442 QlU QA
def QNt:=zP 1510 QNs
def QNu:=zM Qdr 1444 QlV QA
def QNv:=zP 1510 QNu
def QNw:=zB ⟨Qdf,1510,9,4300035328,20402151616,Qe,u_6,579479714,[(u_X,7),(7518056448,7),(22554084672,7),(23628088704,7),(Qdr,7)]⟩ (E QNn (E QNp (E QNr (E QNt (E QNv a3)))))
def QNx:=zM Qdq 1958 QlW QNw
def QNy:=zP 1959 QNx
def QNz:=zP 1959 QpI
def QNA:=zM u_m 933 QlX QbF
def QNB:=zP 1959 QNA
def QNC:=zM u_u 1443 QlY QbF
def QND:=zP 1959 QNC
def QNE:=zM Qdb 1445 QlZ QbF
def QNF:=zP 1959 QNE
def QNG:=zM 3670926 899 Qma QA
def QNH:=zP 1959 QNG
def QNI:=zM 30072112896 1826 Qmb QA
def QNJ:=zP 1959 QNI
def QNK:=zB ⟨32220243870,1959,11,4301899014,27918344856,Ql,u_l,160840662259809,[(Qdo,10),(Qdq,10),(7989150,10),(u_m,9),(u_u,9),(Qdb,9),(3670926,7),(30072112896,7)]⟩ (E QNl (E QNy (E QNz (E QNB (E QND (E QNF (E QNH (E QNJ a3))))))))
def QNL:=zP 4087 QNK
def Qrn:=zR QNL
abbrev Qq:List Nat:=[68719476799,137438957504,Qds,1100568592384,Qdt,1090785345,2181570690,4363141380,8726282760,Qdu,u_8]
def QNM:=zM Qbu 401 Qmc QdI
def QNN:=zP 433 QNM
def QNO:=zM 73746 129 Qmd Qax
def QNP:=zP 433 QNO
def QNQ:=zP 433 QqT
def QeS:=zB ⟨Qdv,433,8,4563484678,19428024336,u_4,QY,145697,[(Qbu,7),(73746,4),(21810462720,5)]⟩ (E QNN (E QNP (E QNQ a3)))
def QNR:=zP 497 QeS
def Qro:=zB ⟨25082032151,497,9,4580265991,20501766160,Qe,32,32,[(Qdv,9)]⟩ (E QNR a3)
def QNS:=zM 452986587 1603 Qme QaA
def QNT:=zP 1635 QNS
def QNU:=zB ⟨29444015835,1635,9,419431427,29024584408,QR,32,32,[(452986587,9)]⟩ (E QNT a3)
def QNV:=zM 251659215 899 Qmf QeS
def QNW:=zP 2947 QNV
def Qrp:=zB ⟨788532207,2947,9,150995207,637537000,Qaw,32,32,[(251659215,9)]⟩ (E QNW a3)
def QNX:=zM 7635496960 248 Qmg QeS
def QNY:=zP 250 QNX
def QNZ:=zB ⟨7635497408,250,9,4312551680,3322945728,Qag,32,32,[(7635496960,9)]⟩ (E QNY a3)
def QOa:=zP 499 QoK
def QOb:=zB ⟨42530404839,499,10,4311896327,38218508512,Ql,32,32,[(u_7,10)]⟩ (E QOa a3)
def QOc:=zP 723 Qqm
def QOd:=zM 62415 707 Qmh QbG
def QOe:=zP 723 QOd
def QOf:=zP 723 QeH
def QOg:=zM 201375756 529 Qmi QZ
def QOh:=zP 723 QOg
def QOi:=zB ⟨251720655,723,9,151048455,100672200,Qe,QU,9586786,[(u_n,7),(62415,8),(u_t,5),(201375756,5)]⟩ (E QOc (E QOe (E QOf (E QOh a3))))
def QOj:=zP 755 QOi
def QOk:=zB ⟨16357848015,755,10,4446015751,11911832264,QE,32,32,[(251720655,10)]⟩ (E QOj a3)
def QOl:=zP 506 QdL
def QOm:=zB ⟨42540628416,506,10,4321071360,38219557056,Ql,32,32,[(u_x,10)]⟩ (E QOl a3)
def QOn:=zP 363 QeN
def QOo:=zM Qdg 361 Qmj QdK
def QOp:=zP 363 QOo
def QOq:=zP 363 QqQ
def QOr:=zM Qde 296 Qmk QZ
def QOs:=zP 363 QOr
def QOt:=zB ⟨22554170709,363,9,4299511045,18254659664,1125899906842623,QU,9586785,[(5592405,8),(Qdg,8),(70737,5),(Qde,5)]⟩ (E QOn (E QOp (E QOq (E QOs a3))))
def QOu:=zP 379 QOt
def Qrq:=zB ⟨22906492245,379,10,4584723717,18321768528,Qml,32,32,[(22554170709,10)]⟩ (E QOu a3)
abbrev QOv:List (QN (Qk 6) Qq):=[Qa 893354795014 824634261510 h9 Qq (V 0x5e65244e714d08106744e3a7364) Qg,Qa 893355859978 343600037890 h9 Qq (V 0x5e65274e414d0a444f395343) Qg,Qa 1030794015175 137439760647 h9 Qq (V 0x7e664d04e4cc8676cc0d45527a460e002482825687088506) QcH,Qa 1030795879310 2670854 h9 Qq (V (Nat.lor (Nat.shiftLeft 0x2e618d28f20e8e578788980e16400 64) 1225953773079320212)) QcG,Qa 1030798808665 618481947649 h9 Qq (V 0x2666cf3cc5501e56663464ca2246833805042a7710412) Qrm,Qa 481036374601 206158467073 h9 Qq (V 0x12606502428f1c918340c343324) QO,Qa 1580665434567 1374406332679 h9 Qq (V 0x4268a57c7786808124728) Qro,Qa 2130678736278 687468004614 h9 Qq (V 0x2e67681644655e71cd20e290) QqY,Qa 2130934389093 549781393669 h9 Qq (V 0x3666687e51e44e78cb2c580820240c718886280592) QeO,Qa 2130951432614 2130312839430 h9 Qq (V 0x4264683e53243a710d1590c70010932a82dd25d19921772775a6d7613694) Qra,Qa 2704755750359 2546915693831 h9 Qq (V 0x3e644c3902652c620a6e965f75e6a27205644c15c0504582) QdQ,Qa 2706903242329 68719580161 h9 Qq (V 0x6666cf60c7107e91e5064) QNU,Qa 1924758913024 1649275977728 h9 Qq (V 0x12606802728e1da19441135d317) QO,Qa 3649765928967 1378701299719 h9 Qq (V 73017280579368) Qro,Qa 3782842790083 412333641731 h9 Qq (V 0x6267696686a46e518d2df1e820126800c15e06608c0cd) Qrp,Qa 3782842790083 2473917943811 h9 Qq (V 0x6267656686a46e918d2c71e820125f00c14d06608c0de) Qrp,Qa 3782842790083 2611356897283 h9 Qq (V 0x3a66a85242258294c1480) QNZ,Qa 3787204882887 279189672199 h9 Qq (V 316991783185056100) QOb,Qa 3791566975691 2680210624515 h9 Qq (V 263014735455359140) QOk,Qa 3794838545294 485465571590 h9 Qq (V 0x6267696686e572418d2df1e826828100f1610650e812830e46035a3c8402) Qrb,Qa 4268243055040 828946272512 h9 Qq (V 316991783185057255) QOm,Qa 4334780961093 3715163771141 h9 Qq (V 0x4268a71242a85a572930e79400219a48862080851a) Qrq,Qa 4351142741268 1997432505604 h9 Qq (V 0x4268a91252a45a77283267a90241a54a7628088) Qrq,Qa 2552284352521 2267742769153 h9 Qq (V 0x12606902428f1e118340c35e324) QO]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QOw:N a9 (B 4091) 14 (B 4091):=QQ 4091 6 Qq (QD Qq) QOv (by decide +kernel) (by decide +kernel)
abbrev QM:List Nat:=[68719476799,274878164992,Qds,1100568592384,Qdt,1090785345,2181570690,4363141380,8726282760,Qdu,u_8]
def QOx:=zP 477 Qpm
def QOy:=zB ⟨25088061463,477,10,4585246727,20502814736,QJ,32,32,[(Qcl,10)]⟩ (E QOx a3)
abbrev QOz:List (QN (Qk 6) QM):=[Qa 481036407889 206158500865 h9 QM (V 0x5e55264e414608c04044a390344) Qg,Qa 755915555141 687195029765 h9 QM (V 0x5e55244e7146080052448380364) Qg,Qa 1030797743445 274882450693 h9 QM (V 0x76514644a5c86640403444c26a709239662600c310496) QoY,Qa 1855647384397 618628645125 h9 QM (V 0x7e56680644e7849786808) QcH,Qa 1855647384397 1168384459013 h9 QM (V 0x7e56670644e88496d5786612808694) QcH,Qa 1855800739222 1649540596998 h9 QM (V 42128871687527) QdP,Qa 3183650100544 2203322766592 h9 QM (V 0x7e56460484ca8676d20d45567a660c00e4908296a60a9522) QcH,Qa 755918701649 206162887681 h9 QM (V 0x5e55274e414609204044a396344) Qg,Qa 1305753944389 1236967358725 h9 QM (V 0x5e55244e814608005844838035a) Qg,Qa 1855545147847 1855443435783 h9 QM (V 0x3a54683e73246877596d36015065c15524800881470c6008) QeL,Qa 2130406039942 1992865366278 h9 QM (V 0x8a57282a65a74248c77592cd5d344180820e382) QeM,Qa Qbz 549773398279 h9 QM (V 0x7e56681e63644e78e67682e44415e788671828c40059280820e382) QqG,Qa Qbz 824651305223 h9 QM (V 0x8e57681644665e77c7786808) QeJ,Qa 2130474214026 343734255618 h9 QM (V 0x7652e81674665e464705368921b09538f503) Qay,Qa 2130934389093 1718012498181 h9 QM (V 0x8a51267284245a77cb05165d3454d778600c80808e) QOy,Qa 2977491584341 4299425029 h9 QM (V 0x2e58e9164767612716694) QcG,Qa 1305720389827 137455730691 h9 QM (V 0x7256686a48877e8801106058080) Qan,Qa 1305955271761 206443643905 h9 QM (V 0x5e55284e414609804044a39c344) Qg,Qa 2130695779799 69009757447 h9 QM (V 0x7e53460484ca8682593d80da55c7a600e4908a7114824) QqH]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QOA:N a9 (B 4093) 14 (B 4093):=QQ 4093 6 QM (QD QM) QOz (by decide +kernel) (by decide +kernel)
abbrev Qab:List Nat:=[137438957504,274878164992,Qds,1100568592384,Qdt,1090785345,2181570690,4363141380,8726282760,Qdu,u_8]
def QOB:=zM Qdd 412 (V 11007742478) QaA
def QOC:=zP 2460 QOB
def QOD:=zB ⟨Qby,2460,9,4576722944,54325682176,Qz,32,32,[(Qdd,9)]⟩ (E QOC a3)
abbrev QOE:List (QN (Qk 6) Qab):=[Qa 481036407889 206158500865 h9 Qab (V 0x5e45264e514409004a44038c346) Qg,Qa 755919488276 618479486212 h9 Qab (V 0x5e45254e714408a05644a388365) Qg,Qa 893355859978 343600037890 h9 Qab (V 0x5e45274e614309504f44f3a6) Qg,Qa 1030795879310 2670854 h9 Qab (V 0x2e41832812028e578988780216600f10d08e767615713694) QcG,Qa 1030799074970 1030799066114 h9 Qab (V 0x3a44653e63276837496e66155045ca5504960811470cd013) QeL,Qa 1580665434567 137455751431 h9 Qab (V 0x8a47014025807e835a4d88e675a44e5cc825687388506) QOD,Qa 481036349635 412316864515 h9 Qab (V 0x1240650262a518d426) QO,Qa 1718089154566 1649267965958 h9 Qab (V 0x1240680272821da194428359313) QO,Qa Qbz 274895491335 h9 Qab (V 0x7a48e87e58678266017596476d368d00214d0480d408e30e4483463d2) QqZ,Qa Qbz 549773398279 h9 Qab (V (Nat.lor (Nat.shiftLeft 0x3646687e51e64e74417688e62e45e738280820 64) 2594198216545715602)) QeO,Qa Qbz 824651305223 h9 Qab (V 100335396273415655) Qex,Qa 481036437016 68719576064 h9 Qab (V 0x7246656a68837c980f04a090) Qan,Qa 1305720389827 1236967358467 h9 Qab (V 0x1240650282a5199428359318) QO,Qa 1443209699334 1374389551110 h9 Qab (V 0x1240680262a81d918d40235a30e) QO]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QOF:N a9 (B 4094) 14 (B 4094):=QQ 4094 6 Qab (QD Qab) QOE (by decide +kernel) (by decide +kernel)
abbrev QB:List Nat:=[63,4032,258048,16515072,Qct,Qcu,Qdj,Qdk,Qcv,Qdl,Qcw,u_5]
def QOG:=zP 919 QpG
def Qrr:=zB ⟨238609294,919,9,136888582,101720712,Qag,32,32,[(3728270,9)]⟩ (E QOG a3)
def QOH:=zM u_o 403 Qmm QP
def QOI:=zP 1431 QOH
def QOJ:=zM u_n 405 Qmn QA
def QOK:=zP 1431 QOJ
def QOL:=zM 40970 133 (V 1324111) Qh
def QOM:=zP 1431 QOL
def QON:=zM u_r 145 (V 5423608665) Qh
def QOO:=zP 1431 QON
def QOP:=zM u_f 274 Qmo Qh
def QOQ:=zP 1431 QOP
def QOR:=zM 201375756 277 Qmp QF
def QOS:=zP 1431 QOR
def QOT:=zM 201376512 278 Qmq QF
def QOU:=zP 1431 QOT
def QOV:=zM u_d 1159 (V 11963479119) QdT
def QOW:=zP 1431 QOV
def QOX:=zB QdF (E QOI (E QOK (E QOM (E QOO (E QOQ (E QOS (E QOU (E QOW a3)))))))) QvD
def QOY:=zP 1495 QOX
def Qrs:=zB ⟨520222687,1495,10,419550471,100672216,QJ,32,32,[(503441310,10)]⟩ (E QOY a3)
def QOZ:=zM 45067 705 Qms QF
def QPa:=zP 971 QOZ
def QPb:=zM 57358 897 Qmt QF
def QPc:=zP 971 QPb
def QeT:=zM 1863680 456 Qmu QF
def QPd:=zP 971 QeT
def QPe:=zB ⟨3994575,971,8,2937095,1057480,QR,QY,145635,[(45067,5),(57358,5),(1863680,5)]⟩ (E QPa (E QPc (E QPd a3)))
def QPf:=zM Qdc 1513 Qmv QPe
def QPg:=zP 1515 QPf
def Qrt:=zM 77843 1217 Qmw QF
def QPh:=zP 1483 Qrt
def Qru:=zM 90134 1409 Qmx QF
def QPi:=zP 1483 Qru
def QPj:=zP 1483 QeT
def QeU:=zM 5857280 1416 Qmy QF
def QPk:=zP 1483 QeU
def QPl:=zB ⟨6125015,1483,8,u_j,1056976,QbW,QU,9320675,[(77843,5),(90134,5),(1863680,5),(5857280,5)]⟩ (E QPh (E QPi (E QPj (E QPk a3))))
def QPm:=zP 1515 QPl
def QPn:=zP 1514 QeU
def QdU:=zB ⟨u_K,398,5,9060608,1058944,u_3,0,0,[]⟩ a3
def QPo:=zM u_X 458 Qmz QdU
def QPp:=zP 1514 QPo
def QPq:=zB ⟨3994560,970,6,2937088,1057472,QG,0,0,[]⟩ a3
def QPr:=zM 24702185472 1512 QmA QPq
def QPs:=zP 1514 QPr
def QdV:=zB ⟨5059795,1223,6,5051395,8400,u_M,0,0,[]⟩ a3
def QPt:=zM 22554170688 1386 QmB QdV
def QPu:=zP 1514 QPt
def QPv:=zB ⟨Qdf,1514,8,4300035328,20402151616,Qe,QU,8788131,[(5857280,5),(u_X,6),(24702185472,7),(22554170688,7)]⟩ (E QPn (E QPp (E QPs (E QPu a3))))
def QPw:=zP 1515 QPv
def QPx:=zM 73746 1153 (V 5591335748) Qh
def QPy:=zP 1515 QPx
def QPz:=zM 1597440 392 QmC Qh
def QPA:=zP 1515 QPz
def QPB:=zP 1515 Qrt
def QPC:=zP 1515 Qru
def QPD:=zP 1515 QeT
def QPE:=zP 1515 QeU
def QPF:=zM Qdg 1385 QmD QdV
def QPG:=zP 1515 QPF
def QPH:=zB Qae (E QPg (E QPm (E QPw (E QPy (E QPA (E QPB (E QPC (E QPD (E QPE (E QPG a3)))))))))) QvH
def QPI:=zP 1531 QPH
def QPJ:=zB ⟨25088062935,1531,11,4585248007,20502814928,QcA,32,32,[(Qcp,11)]⟩ (E QPI a3)
def QPK:=zP 1371 QaV
def QeV:=zM u_w 265 (V 18639758164) Qh
def QPL:=zP 1371 QeV
def QeW:=zM u_b 266 QmK Qh
def QPM:=zP 1371 QeW
def QeX:=zM u_e 346 QmL QdT
def QPN:=zP 1371 QeX
def QPO:=zM 886046772 1305 QmM QdT
def QPP:=zP 1371 QPO
def QdW:=zB ⟨u_h,1363,6,285213957,603981936,u_4,0,0,[]⟩ a3
def QPQ:=zP 1371 QdW
def Qrv:=zB ⟨620759397,339,4,16777477,603981920,u_3,0,0,[]⟩ a3
def QPR:=zM 822086769 1107 QmN Qrv
def QPS:=zP 1371 QPR
def QeY:=zB QaQ (E QPK (E QPL (E QPM (E QPN (E QPP (E QPQ (E QPS a3))))))) QvJ
def QPT:=zP 1499 QeY
def Qrw:=zB ⟨937168375,1499,10,298583303,638585072,Ql,32,32,[(u_9,10)]⟩ (E QPT a3)
def QPU:=zM 7866270 1923 QmQ QeD
def QPV:=zP 1939 QPU
def QPW:=zB ⟨u_B,1939,9,409470214,101712536,Qe,32,32,[(7866270,9)]⟩ (E QPV a3)
def QPX:=zM u_o 899 QmR QP
def QPY:=zP 1931 QPX
def QPZ:=zP 1931 QeC
def QQa:=zM 374867350 1419 QmS QaV
def QQb:=zP 1931 QQa
def QQc:=zM u_r 641 (V 5792707395) Qh
def QQd:=zP 1931 QQc
def QQe:=zP 1931 QpE
def QQf:=zM u_T 1153 (V 5792711492) Qh
def QQg:=zP 1931 QQf
def QQh:=zP 1931 QeB
def QQi:=zB ⟨u_B,1931,9,409470214,101712536,Qe,u_5,2582979680418,[(u_o,7),(u_A,7),(374867350,8),(u_r,4),(u_f,4),(u_T,4),(u_c,4)]⟩ (E QPY (E QPZ (E QQb (E QQd (E QQe (E QQg (E QQh a3)))))))
def QQj:=zP 1935 QQi
def QQk:=zB ⟨511305630,1935,10,409584902,101720728,QJ,32,32,[(u_B,10)]⟩ (E QQj a3)
def QQl:=zP 1883 QeY
def QQm:=zB ⟨1039404925,1883,10,434373893,605031032,Ql,32,32,[(u_9,10)]⟩ (E QQl a3)
def QQn:=zM Qbv 920 QmT QP
def QQo:=zP 1945 QQn
def QQp:=zB ⟨u_s,1937,7,402654470,100663960,u_4,0,0,[]⟩ a3
def QQq:=zP 1945 QQp
def QQr:=zM 1170 1153 (V 5490647876) Qh
def QQs:=zP 1945 QQr
def QQt:=zM 1573248 392 QmU Qh
def QQu:=zP 1945 QQt
def QQv:=zM 3146496 776 QmV Qh
def QQw:=zP 1945 QQv
def QQx:=zM u_f 784 QmW Qh
def QQy:=zP 1945 QQx
def QQz:=zM 7341852 1801 QmX QdU
def QQA:=zP 1945 QQz
def QQB:=zB ⟨u_B,1945,9,409470214,101712536,Qe,u_5,2445540743266,[(Qbv,7),(u_s,8),(1170,4),(1573248,4),(3146496,4),(u_f,4),(7341852,6)]⟩ (E QQo (E QQq (E QQs (E QQu (E QQw (E QQy (E QQA a3)))))))
def QQC:=zP 1949 QQB
def QQD:=zB ⟨511305630,1949,10,409584902,101720728,QJ,32,32,[(u_B,10)]⟩ (E QQC a3)
def QQE:=zM 117440967 466 QmY QeE
def QQF:=zP 470 QQE
def QcK:=zB ⟨117469639,470,7,16797959,100671680,QG,32,33,[(117440967,6)]⟩ (E QQF a3)
def QQG:=zM 654471207 2453 QmZ QcK
def QQH:=zP 2455 QQG
def QQI:=zM 83886400 274 Qna Qh
def QQJ:=zP 2455 QQI
def QQK:=zM 83886405 275 Qnb QF
def QQL:=zP 2455 QQK
def QQM:=zM u_t 278 Qnc QF
def QQN:=zP 2455 QQM
def QQO:=zM 587345955 2197 Qnd QeE
def QQP:=zP 2455 QQO
def QQQ:=zB ⟨654473664,2514,6,16929024,637544640,QG,0,0,[]⟩ a3
def QQR:=zM 587348195 2199 Qne QQQ
def QQS:=zP 2455 QQR
def QQT:=zB QL (E QQH (E QQJ (E QQL (E QQN (E QQP (E QQS a3)))))) QvP
def QQU:=zP 2967 QQT
def QQV:=zB ⟨788724719,2967,10,151179527,637545192,QE,32,32,[(u_7,10)]⟩ (E QQU a3)
def QQW:=zP 463 Qh
def QQX:=zP 463 QeV
def QQY:=zP 463 QeW
def QQZ:=zB ⟨10385895,463,8,9326855,1059040,QR,QY,149796,[(u_i,4),(u_w,4),(u_b,4)]⟩ (E QQW (E QQX (E QQY a3)))
def QRa:=zP 479 QQZ
def QRb:=zB ⟨664537575,475,8,25952519,638585056,Qz,0,0,[]⟩ a3
def QRc:=zP 479 QRb
def QRd:=zP 478 QdU
def QRe:=zP 478 QeX
def QRf:=zB ⟨13315250,1167,6,13304834,10416,QG,0,0,[]⟩ a3
def QRg:=zM u_L 350 Qnn QRf
def QRh:=zP 478 QRg
def QRi:=zB ⟨647653760,414,6,9060608,638593152,QG,0,0,[]⟩ a3
def QRj:=zP 478 QRi
def QRk:=zB ⟨u_x,478,8,26104064,638593216,Qz,QU,8788130,[(u_K,6),(u_e,6),(u_L,7),(647653760,7)]⟩ (E QRd (E QRe (E QRh (E QRj a3))))
def QRl:=zP 479 QRk
def QRm:=zP 471 Qh
def QRn:=zP 471 Qrv
def Qrx:=zB ⟨u_7,471,8,16929031,637544672,Qz,2080,2276,[(u_i,4),(620759397,5)]⟩ (E QRm (E QRn a3))
def QRo:=zP 479 Qrx
def QRp:=zP 479 Qh
def QRq:=zP 479 QeV
def QRr:=zP 479 QeW
def QRs:=zP 479 QF
def QRt:=zM 9584676 269 Qno QF
def QRu:=zP 479 QRt
def QRv:=zP 479 QdU
def QRw:=zP 479 QeX
def QRx:=zB Qaf (E QRa (E QRc (E QRl (E QRo (E QRp (E QRq (E QRr (E QRs (E QRu (E QRv (E QRw a3))))))))))) QvT
def QRy:=zM 922975735 3541 Qnv QRx
def QRz:=zP 3573 QRy
def QRA:=zB ⟨59978776055,3573,11,4580398343,55398377712,QbV,32,32,[(922975735,11)]⟩ (E QRz a3)
def QRB:=zP 2525 QP
def Qry:=zM u_D 2392 (V 33879872727) QP
def QRC:=zP 2525 Qry
def QRD:=zM 41886314535 2509 Qnw QeQ
def QRE:=zP 2525 QRD
def QRF:=zM u_p 2517 Qnx Qrx
def QRG:=zP 2525 QRF
def QRH:=zP 2525 QcI
def QRI:=zP 2525 QdS
def QRJ:=zM Qcj 2312 Qny Qh
def QRK:=zP 2525 QRJ
def QRL:=zB ⟨u_C,2525,10,4321071111,38219554848,Ql,u_5,2652788627683,[(u_Y,7),(u_D,7),(41886314535,9),(u_p,9),(u_Z,4),(u_H,4),(Qcj,4)]⟩ (E QRB (E QRC (E QRE (E QRG (E QRH (E QRI (E QRK a3)))))))
def QRM:=zP 3037 QRL
def QRN:=zP 3037 Qrg
def QRO:=zB ⟨51266908207,3037,11,4457418759,46809489448,QaO,2080,2080,[(u_C,11),(16361779215,11)]⟩ (E QRM (E QRN a3))
def QRP:=zM 374956054 413 Qnz QeD
def QRQ:=zP 2461 QRP
def QRR:=zB ⟨920346678,2461,9,281755654,638591024,Qe,32,32,[(374956054,9)]⟩ (E QRQ a3)
def QRS:=zM u_e 2392 QnA QP
def QRT:=zP 3417 QRS
def QRU:=zM 1311040 328 QnB Qh
def QRV:=zP 3417 QRU
def QRW:=zM u_b 2312 QnC Qh
def QRX:=zP 3417 QRW
def QRY:=zM 4457553 1097 QnD QaB
def QRZ:=zP 3417 QRY
def QSa:=zM 83886405 337 QnE QaB
def QSb:=zP 3417 QSa
def QSc:=zM u_G 1105 QnF QaB
def QSd:=zP 3417 QSc
def QSe:=zM 1365 1345 QnG QF
def QSf:=zP 3417 QSe
def QSg:=zM 5506368 1352 QnH QF
def QSh:=zP 3417 QSg
def QSi:=zM 13634816 3336 QnI QF
def QSj:=zP 3417 QSi
def QSk:=zB ⟨u_9,3417,9,298059013,u_P,Qe,Qcm,QnJ,[(u_e,7),(1311040,4),(u_b,4),(4457553,5),(83886405,5),(u_G,5),(1365,5),(5506368,5),(13634816,5)]⟩ (E QRT (E QRV (E QRX (E QRZ (E QSb (E QSd (E QSf (E QSh (E QSj a3)))))))))
def QSl:=zP 3421 QSk
def QSm:=zB ⟨903306613,3421,10,298276101,u_P,Qbl,32,32,[(u_9,10)]⟩ (E QSl a3)
def QSn:=zM 920346678 3469 QnK QeY
def QSo:=zP 3501 QSn
def QSp:=zB ⟨58902405174,3501,10,4576722950,54325682224,QE,32,32,[(920346678,10)]⟩ (E QSo a3)
def QSq:=zM Qbo 3155 QnL QcK
def QSr:=zP 3443 QSq
def QSs:=zM Qbp 3347 QnM QcK
def QSt:=zP 3443 QSs
def QSu:=zM 40349356069 2417 QnN QcK
def QSv:=zP 3443 QSu
def QSw:=zM 56707206400 3378 QnO QcK
def QSx:=zP 3443 QSw
def QSy:=zB ⟨27262977625,1635,6,419431425,26843546200,QG,0,0,[]⟩ a3
def QSz:=zM 52613553265 3171 QnP QSy
def QSA:=zP 3443 QSz
def QSB:=zM 22900985877 1393 QnQ QdV
def QSC:=zP 3443 QSB
def QSD:=zM 22900987200 1394 QnR QdV
def QSE:=zP 3443 QSD
def QSF:=zB QdG (E QSr (E QSt (E QSv (E QSx (E QSA (E QSC (E QSE a3))))))) QvU
def QSG:=zP 3451 QSF
def QSH:=zB ⟨57811623285,3451,11,4593243397,53218379888,QcA,32,32,[(57797729653,11)]⟩ (E QSG a3)
def QSI:=zP 1507 QbF
def QSJ:=zM u_v 1441 QnT QP
def QSK:=zP 1507 QSJ
def QSL:=zB ⟨Qdw,1506,7,4580181248,20501758144,QG,0,0,[]⟩ a3
def QSM:=zP 1507 QSL
def QSN:=zM 318767123 1217 QnU QF
def QSO:=zP 1507 QSN
def QSP:=zB ⟨u_E,1507,9,4580181255,20501758160,Qz,QU,9574560,[(Qcr,9),(u_v,7),(Qdw,8),(318767123,5)]⟩ (E QSI (E QSK (E QSM (E QSO a3))))
def QSQ:=zM u_Q 3482 QnV QSP
def QSR:=zP 3994 QSQ
def QSS:=zM 238551054 920 QnW QA
def QST:=zP 3994 QSS
def QSU:=zP 3994 Qqs
def QSV:=zM u_y 2840 QnX QP
def QSW:=zP 3994 QSV
def QSX:=zB ⟨1056444350,3994,10,417858822,638585528,QE,QU,9320672,[(u_Q,10),(238551054,7),(u_g,7),(u_y,7)]⟩ (E QSR (E QST (E QSU (E QSW a3))))
def QSY:=zP 3547 Qre
def QSZ:=zP 3419 Qry
def QTa:=zM Qdh 3352 QnY QP
def QTb:=zP 3419 QTa
def QTc:=zP 3419 QdR
def QTd:=zP 3419 Qrk
def QTe:=zM Qdi 1298 QnZ QaB
def QTf:=zP 3419 QTe
def QTg:=zB ⟨5453905920,344,4,4312006656,1141899264,511,0,0,[]⟩ a3
def QTh:=zP 3419 QTg
def QTi:=zB QaR (E QSZ (E QTb (E QTc (E QTd (E QTf (E QTh a3)))))) QvW
def QTj:=zP 3547 QTi
def QTk:=zB ⟨59992968695,3547,11,4593550599,55399418096,QbV,2080,2080,[(QcX,11),(57811406197,11)]⟩ (E QSY (E QTj a3))
def QTl:=Qbk (t:=u_j) (m:=357827925) (p:=1487) (V 0x1581060120922da28819421275c712616694) QdW (by decide +kernel)
def QTm:=Qbk (t:=u_j) (m:=374867350) (p:=1487) (V 0x1591070130812da28819420175c701616687) QdW (by decide +kernel)
def QTn:=Qbk (t:=u_j) (m:=374956054) (p:=1487) (V 0x15910d0130812da28e19420175c71061668d) QdW (by decide +kernel)
def QTo:=Qbk (t:=u_j) (m:=119304640) (p:=1487) (V 0x2d924718d2131580cd00c09275a6d360e694) QcJ (by decide +kernel)
def QTp:=Qbk (t:=u_j) (m:=318846163) (p:=1487) (V 0x2d924718d2011580cd00c08c75c6ca610684) QcJ (by decide +kernel)
def QTq:=Qed Qd (E QTl (E QTm (E QTn (E QTo (E QTp a3))))) Qwl
abbrev QTr:List (QN (Qk 6) QB):=[Qa 962307613582 687329034502 h9 QB (V 22117504359) Qrr,Qa 962311283584 412453748992 h9 QB (V 0x52768921b38f0954e56470655660e7) Qrr,Qa 1030796145615 206161367303 h9 QB (V 0x2671e718329520f0e604f00211408e6e566760f71368d3e436630e412) Qrs,Qa 1030796145615 618478227719 h9 QB (V 0x26518d2932010e600e1146e766560f7156a63e4412) Qrs,Qa 1605635933655 1447694173447 h9 QB (V 59730718524326) QPJ,Qa 2061592291230 1099518559494 h9 QB (V 0x76764968360f7152e520118d29316600e1145e8490) Qrw,Qa 2062087620510 962475328774 h9 QB (V 0x5284e75655a66846436c170220a1c9) QPW,Qa 2405769033955 2336479121411 h9 QB (V 0x12414605800c08c2a52c71d918d21872975961168d) QpD,Qa 1580939871703 69009671431 h9 QB (V 0x7656876137012e61942821680165e4) Qrw,Qa 2061592291230 1649274373382 h9 QB (V 112522345477928) QQk,Qa 2062095605790 550165397510 h9 QB (V 0x1650d910d0130812e625a28e1942017686dc71061668d5e755058f490519) QQm,Qa 2062095605790 1374799118342 h9 QB (V 33339266458280) QQD,Qa 3093131430765 3023807971589 h9 QB (V 0x1240690270a68867cb7898082a71c518322671865d61b) QpF,Qa 3161867873198 962207072518 h9 QB (V 0x1a91dd2452116256c168d02708f326) QQV,Qa 3230604131311 824784900359 h9 QB (V 0x2e91e51a42a72268e97e57a488982671b10340f) QRA,Qa 3230616449071 137601404935 h9 QB (V 0x8e97e68677a482565a0424573543d5312393) QRO,Qa 3643021462901 2542905853189 h9 QB (V 0x1287294245a61687684405c204a64b3464c80a96a8398528) QRR,Qa 3643035573568 343895659776 h9 QB (V 0x2e91691a861c00a4963102260a62a4128) QSm,Qa 3161108179886 2199034446086 h9 QB (V 0x7678c914344f5d56657c76a680872988b10340f595) QSp,Qa 3699943673205 3646725293317 h9 QB (V 77597782475686) QSH,Qa 3780508388800 2474199745792 h9 QB (V 0x1650e41280690a62c72467596d85d3552) QSX,Qa 3780508388855 275176490247 h9 QB (V 642183336764803110) QTk,Qa 1580554089943 u_j u_j QB (V 112520164173608) QTq]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QTs:N a9 (B 4095) 14 (B 4095):=QQ 4095 6 QB (QD QB) QTr (by decide +kernel) (by decide +kernel)
abbrev QeZ:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qfa:a1 a9 h9 63989361400 Qea 0 0 14 []=true:=(by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QdX:(m4 Qea 0 0 14 [] a9 (i8 a9 h9 [] Y)).all (fun s=>QeZ.any (fun m=>s.ws.map J.tt==B m))=true:=(by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Th:b9 a9 14:=Td Qfa QbU QdX (E QoC (E QoG (E QoI (E QoO (E QoU (E Qpc (E QzW (E Qpn (E Qpo (E Qpr (E Qps (E Qpu (E Qpz (E QpR (E QpU (E QpX (E QpY (E QpZ (E Qqb (E Qqe (E QFi (E Qqg (E Qqi (E Qqj (E Qqo (E Qqp (E Qqq (E Qqt (E Qqy (E QqB (E QqC (E QqD (E QqE (E QqF (E QJw (E QqN (E QqO (E QqP (E QqV (E QqW (E QqX (E QLq (E Qrl (E QNj (E Qrn (E QOw (E QOA (E QOF (E QTs a3)))))))))))))))))))))))))))))))))))))))))))))))))
abbrev K3:List (Nat×Nat):=[]
abbrev x8:Nat:=4730115335
lemma Bl:x8≠0/\x8≠a9:=by decide +kernel
lemma Sk:u8 (Cf.map (fun p=>(x8:ℕ).testBit (6*p.1.val+p.2.val)))=x8:=by decide +kernel
lemma Tq:k5 K3 a9=a9:=by decide +kernel
lemma Ta:k5 K3 x8=h9&&&a9:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sz:(D6 a9).image (k5 K3)=D6 a9:=by decide +kernel
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,S6 g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(4730115335:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,j0 a9 (D6 a9) (f2 w7 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp Uj i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:f2 w7 i=0
      . exact Or.inl hx0
      . by_cases hx1:f2 w7 i=a9
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (Tl Ch (Nat.le_of_not_lt h))
 have hfin:f2 (F5 C.gates w7) C.output=x8:=by
  rw [← Sk,f2,Ts,List.map_map]
  congr 1;unfold w7;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=J3 (nu2:=1) (Tt x8 C.gates hF Bl.1 Bl.2 12 w7 (D6 a9) Ch We hinv C.output hfin) hs (by rw [Qp];exact hN)
 have moved:=Ap K3 a9 x8 14 1 (D6 a9) hb
 rw [Tq,Ta,Sz] at moved
 exact Th moved
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem Xh (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (4730115335:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124754__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def S7:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[11,7]⟩,⟨.and,[12,4]⟩,⟨.or,[3,4]⟩,⟨.or,[13,8]⟩,⟨.and,[10,1]⟩,⟨.or,[6,7]⟩,⟨.and,[17,0]⟩,⟨.or,[14,18]⟩,⟨.or,[15,2]⟩,⟨.or,[7,19]⟩,⟨.and,[20,21]⟩,⟨.or,[19,20]⟩,⟨.not,[22]⟩,⟨.or,[16,23]⟩,⟨.and,[24,25]⟩],26⟩
theorem Wu:PEqualNP.MetaComplexity.FanInTwo S7:=by
 intro g hg
 simp only [S7,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_124754__k15_aux
open PEqualNP.Outside.V_meta_124754__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124754__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4730115335 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4730115335 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨S7, Wu, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => Xh C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
