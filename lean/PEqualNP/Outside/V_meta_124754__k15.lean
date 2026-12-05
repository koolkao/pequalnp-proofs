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

abbrev QG:=34905131040
abbrev QR:=1090785345
abbrev QT:=101974467
abbrev QU:=258048
abbrev QV:=16515072
abbrev QW:=4363141380
abbrev QX:=8726282760
abbrev QY:=17452565520
abbrev QZ:=34359738367
abbrev u_9:=133152
abbrev u_a:=67645734912
abbrev u_b:=185078599
abbrev u_c:=4744967
abbrev u_d:=349113710
abbrev u_e:=1056964608
abbrev u_f:=2181570690
abbrev u_g:=131600
abbrev u_h:=654473703
abbrev u_i:=39611268391
abbrev u_j:=545392672
abbrev u_k:=1048575
abbrev u_l:=8521760
abbrev u_m:=234881934
abbrev u_n:=29158847872
abbrev u_o:=208050
abbrev u_p:=2233928386592
abbrev u_q:=68719476735
abbrev u_r:=238608398
abbrev u_s:=218104653
abbrev u_t:=10385895
abbrev u_u:=1311040
abbrev u_v:=42530402343
abbrev u_w:=889195893
abbrev u_x:=620910949
abbrev u_y:=83906880
abbrev u_z:=142971416741920
abbrev u_A:=469763868
abbrev u_B:=201326604
abbrev u_C:=134398213
abbrev u_D:=40358903808
abbrev u_E:=57797512565
abbrev u_F:=630458688
abbrev u_G:=49085153325
abbrev u_H:=4294967295
abbrev u_I:=855850227
abbrev u_J:=664697319
abbrev u_K:=23991418902
abbrev u_L:=68719476799
abbrev u_M:=137438957504
abbrev u_N:=15267266574
abbrev u_O:=55616683200
abbrev u_P:=38664142848
abbrev u_Q:=38168309795
abbrev u_R:=57811402805
abbrev u_S:=49073356845
abbrev u_T:=56720621568
abbrev u_U:=5370040320
abbrev u_V:=1100568592384
abbrev u_W:=1030795879310
abbrev u_X:=2130423083463
lemma QaZ:Y.all (fun x=>(land x a9==x)&&(x != 0)&&(x != a9))=true:=by decide +kernel
lemma Qbx:Y.Nodup:=by decide +kernel
theorem Qia {m u v k:Nat} (e:U [] m m (B u) (B v)=true) (h:O m (B v) k):O m (B u) k:=X e h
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
 (ok:f3 m k 14 (B p)=true := by decide +kernel):N a9 (B p) 14 (B p):=f9 QaZ Qbx ok h
def Qbc {α:Type} (l:List α) (f:α→Bool) : List ℕ → ℕ → Prop
 | [],i=>(l.drop i).all f=true
 | n::ns,i=>(zS l i n).all f=true ∧ Qbc l f ns (i+n)
theorem Qcq {α:Type} (l:List α) (f:α→Bool) (ns:List ℕ) (i:ℕ)
 (h:Qbc l f ns i):(l.drop i).all f=true:=by
 induction ns generalizing i with
 | nil=>exact h
 | cons n ns ih=>exact l4 h.1 (ih (i+n) h.2)
theorem Qj {α:Type} {l:List α} {f:α→Bool} (ns:List ℕ) (h:Qbc l f ns 0):l.all f=true:=Qcq l f ns 0 h
theorem zJ (d:zD) (k:ℕ) (l:List (Bool×g6)) (h:(zG d (k+2) l).all (zF d (k+2))=true)
 (t:l.all (fun p=>!s5 d.t p.2.ws)=true := by decide +kernel):l.all (zF d (k+3))=true:=
 Ao d.m d.t d.n d.pair d.gd k l t h
def Qdg (a:Nat) (ws:List J):List J:=(ws.zipIdx.filter (fun w=>a.testBit w.2)).map Prod.fst
def Qbd (d:zD) (tags:List Nat):List (Bool×g6):=
 let w:=i8 d.m d.t d.ls (B d.p)
 tags.map fun i=>let s:=Qdg i w;(true,⟨0,d.bi-e6 s,s⟩)
theorem Qar (d:zD) (r:List Nat) (s:List (Bool×g6))
 (h:s.all (zF d d.k)=true) (ok:zL d r=s := by decide +kernel):zH d r:=by
 unfold zH;rw [ok];exact h

def zqO (gT:Nat) (M:ℕ) (A:List ℕ) (k:ℕ):Prop :=
 ¬ j3 (e3 M) (e9 M) (gT&&&M) k 1 (j8 M A)
def zqN (gT:Nat) (M:ℕ) (A:List ℕ) (K:ℕ) (req:List ℕ):Prop :=
 ∀ (zs:List ℕ) (S:Finset ℕ),zs.length <= K->S ⊆ j8 M A->(∀ r ∈ req,r&&&M ∈ S) ->
  ¬ l8 (e3 M) (e9 M) (gT&&&M) 1 0 zs S
theorem Qkb {gT:Nat} {M K:ℕ} {A:List ℕ} (h:zqN gT M A K []) :
  zqO gT M A K:=by
 intro hb;obtain ⟨zs,f,S,hS,e⟩:=Sa hb;exact h zs S f hS (fun _ hr=>nomatch hr) e
def QaR (gT:Nat) (M target f m60 h i K:ℕ) (lanes:List (ℕ×ℕ)) (e:List J)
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
def Qbe (gT:Nat) (M target e m60 f h K:ℕ) (lanes:List (ℕ×ℕ)):Bool :=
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
theorem Qkc {gT:Nat} (M target f m60 h i K:ℕ) (lanes:List (ℕ×ℕ)) (e:List J)
  (A:List ℕ) :
  QaR gT M target f m60 h i K lanes e A =
   (Qbe gT M target f m60 h i K lanes &&
   decide (e.map J.tt).Nodup &&
   e.all (C3 M (t0 M target (List.range i3)) lanes) &&
   A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map J.tt).contains y) &&
   e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)):=rfl
theorem Qkd {gT:Nat} {M target e m60 f i K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (h:Qbe gT M target e m60 f i K lanes=true) :
  QaR gT M target e m60 f i K lanes (i8 M target lanes A) A=true:=by
 rw [Qkc,h,ai];simp only [af,decide_eq_true_eq,List.all_eq_true];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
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
theorem Qke {gT:Nat} {M target xc m60 j k K:ℕ} {lanes:List (ℕ×ℕ)} {v:List J}
  {A req:List ℕ}
  (zp:QaR gT M target xc m60 j k K lanes v A=true)
  (hL:∀ p ∈ lanes,zqO gT p.1 A (p.2 - 1))
  (zz:∀ l ∈ v.sublists.filter (fun l=>F7 M req l&&u9 m60 j k K l),
   ∀ zs:List ℕ,zs.length <= K->¬ l8 (e3 M) (e9 M) target 1 0 zs (l.map J.tt).toFinset) :
  zqN gT M A K req:=by
 unfold QaR at zp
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
theorem Qkf {gT:Nat} {M target z m60 j f K:ℕ} {lanes:List (ℕ×ℕ)} {k:List J}
  {A req:List ℕ}
  (za:QaR gT M target z m60 j f K lanes k A=true)
  (hL:∀ p ∈ lanes,zqO gT p.1 A (p.2 - 1))
  (zn:(m4 m60 j f K req M k).all
   (fun s=>!i9 M target z m60 j K true s.ls s.pz s.ws)=true) :
  zqN gT M A K req:=by
 have zv:=za;unfold QaR at za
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
 have h:∀ p ∈ lanes,1 <= p.2/\p.2 <= 16+K:=fun p hp=>⟨(t p hp).1.2,(t p hp).2⟩;have v:∀ w ∈ k,d0 M pairs lanes w:=fun w hw=>J7 (zb w hw);apply Qke zv hL;intro l hl zs zi hpor';obtain ⟨y,zh⟩:=List.mem_filter.mp hl;have i:l.Sublist k:=List.mem_sublists.mp y;obtain ⟨zj,zu⟩:=af _ _ ▸ zh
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
theorem Qkg {gT:Nat} {M target f m60 e h K:ℕ} {lanes:List (ℕ×ℕ)} {A req:List ℕ}
  (j:Qbe gT M target f m60 e h K lanes=true)
  (hL:∀ p ∈ lanes,zqO gT p.1 A (p.2 - 1))
  (i:(m4 m60 e h K req M (i8 M target lanes A)).all
   (fun s=>!i9 M target f m60 e K true s.ls s.pz s.ws)=true) :
  zqN gT M A K req :=
 Qkf (Qkd j) hL i
theorem Qkh {gT:Nat} {M target f m60 e h K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (j:Qbe gT M target f m60 e h K lanes=true)
  (hL:∀ p ∈ lanes,zqO gT p.1 A (p.2 - 1))
  (i:(m4 m60 e h K [] M (i8 M target lanes A)).all
   (fun s=>!i9 M target f m60 e K true s.ls s.pz s.ws)=true) :
  zqO gT M A K :=
 Qkb (Qkg j hL i)

theorem Qb {m d p q k t:Nat} (s:List (Nat×Nat)) (h:O d (B q) k)
 (v:k5 s m=d ∧ k5 s (t&&&m)=h9&&&d ∧ (K4 m (B p)).all (fun x=>(K4 d (B q)).contains (k5 s x))=true):
 zqO t m (B p) k:=by
 intro hb;obtain ⟨md,tt,av⟩:=v
 have moved:=Ap s m (t&&&m) k 1 (j8 m (B p)) hb
 rw [md,tt] at moved;apply h;apply B6 moved
 intro y hy;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy
 exact Aj.mp (List.contains_iff_mem.mp (List.all_eq_true.mp av _ (Aj.mpr hx)))
theorem Qk (d:zD) (hs:∀ x ∈ d.ls,zqO d.t x.1 (B d.p) (x.2-1))
 (w:zH d []) (v:Qbe d.t d.m d.t d.n d.pair d.gd d.bi d.k d.ls=true := by decide +kernel):
 zqO d.t d.m (B d.p) d.k:=Qkh v hs (by simpa only [zH,zL,zF,List.all_map,Function.comp_def] using w)
lemma Qcr {m e z:Nat} (sub:m&&&e=m) (b:Bool) (a:Finset Nat)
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
lemma Qbf {m e z:Nat} (sub:m&&&e=m) (b:Bool) {s s':Finset Nat}
 (f:Nat→Nat) (ok:∀ x∈s,f x&&&m=x) (h:p9 (e3 m) (e9 m) b s z s'):
 ∃ w g,(∀ x∈s',g x&&&m=x) ∧ p9 (e3 e) (e9 e) b (s.image f) w (s'.image g):=by
 obtain ⟨a,r,hg,fresh,eq,rfl⟩:=h
 have hr:r⊆s:=by rw [eq];exact Finset.subset_union_right
 obtain ⟨w,hw,hs⟩:=Qcr sub b a f (fun x hx=>ok x (eq ▸ Finset.mem_union_left _ hx)) hg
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
lemma Qcl {m e t:Nat} (sub:m&&&e=m) (zs:List Nat):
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
  · obtain ⟨w,g,good,step⟩:=Qbf sub false f ok h
    obtain ⟨y,vs,hy,hl,tr⟩:=ih _ ss g ht good
    exact ⟨y,w::vs,hy,by simp [hl],_,Or.inl ⟨step,tr⟩⟩
  · obtain ⟨w,g,good,step⟩:=Qbf sub true f ok h
    obtain ⟨y,vs,hy,hl,tr⟩:=ih _ ss g ht good
    exact ⟨y,w::vs,hy,by simp [hl],_,Or.inr ⟨pos,step,tr⟩⟩
def Qe (d:Nat):=2^(36+d)-1
def Qas (v:Nat):=h9+68719476736*v
lemma Qdi (d y:Nat) (hy:y&&&a9=h9):
 ∃ j<2^d,y&&&Qe d=Qas j:=by
 rw [Tz,Nat.and_two_pow_sub_one_eq_mod] at hy
 change y % 68719476736=h9 at hy
 unfold Qe Qas
 rw [Nat.and_two_pow_sub_one_eq_mod,Nat.pow_add]
 change ∃ j<2^d,y % (68719476736*2^d)=h9+68719476736*j
 have hm:=Nat.mod_mod_of_dvd y (Nat.dvd_mul_right 68719476736 (2^d))
 have hb:=Nat.mod_lt y (show 0<68719476736*2^d by positivity)
 refine ⟨y % (68719476736*2^d)/68719476736,?_,?_⟩ <;> omega
structure Qg (e:Nat) (u:List Nat) where
 m:Nat
 val:Nat
 ref:∀ y zs,y&&&m=val → zs.length≤14 → ¬i1 (e3 e) (e9 e) y 1 zs u.toFinset
 sub:m&&&e=m
def Qa {e dst p k:Nat} (m t goal:Nat) (u:List Nat) (ss:List (Nat×Nat)) (h:¬j3 (e3 dst) (e9 dst) (goal&&&dst) k 1 (j8 dst (B p)))
 (valid:m&&&e=m ∧ t≠0 ∧ t≠m ∧ 14≤k+(u.toFinset.filter (fun w=>e8 m w=true)).card ∧
  k5 ss m=dst ∧ k5 ss t=goal&&&dst ∧ (K4 m u).all (fun x=>(K4 dst (B p)).contains (k5 ss x))=true := by decide +kernel):
 Qg e u:=by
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
theorem Qf (a d:Nat) (u:List Nat) (f:Nat→Nat)
 (cuts:List (Qg (Qe d) u))
 (v:a9&&&Qe d=a9 ∧ (B a).all (fun w=>f (w&&&a9)&&&a9==w&&&a9)=true ∧
 (j8 a9 (B a)).image f=u.toFinset)
 (all:(List.range (2^d)).all (fun j=>cuts.any (fun c=>Qas j&&&c.m==c.val))=true):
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
 obtain ⟨y,vs,hy,hl,trace⟩:=Qcl v.1 zs 1 s f (m7 tr) ok
 rw [eq,v.2.2] at trace
 have ey:h9&&&a9=h9:=Bk.2.2;rw [ey] at hy
 obtain ⟨j,hj,ee⟩:=Qdi d y hy
 obtain ⟨c,_,hit⟩:=List.any_eq_true.mp (List.all_eq_true.mp all j (List.mem_range.mpr hj))
 have h:y&&&c.m=c.val:=by
  have g:=beq_iff_eq.mp hit
  rw [←ee,Nat.and_assoc,Nat.and_comm (Qe d) c.m,c.sub] at g
  exact g
 exact c.ref y vs h (by omega) trace

def Qd (u:List Nat) (w:Nat):Nat:=(u.find? (fun x=>land x a9==w)).getD w

abbrev Qki:=(V 24414205080404)
abbrev Qkj:=(V 0x75f15e46005835a302)
abbrev QJ:=18446744073709551615
abbrev QaK:=0x7ffffffffffffffffffffffff
abbrev Qh:zD:=⟨255652815,471,11,u_b,70574216,QaK,u_p,2513219238177,[(3994575,10),(2929344,7),(238551950,8),(255651855,9),(2622080,4),(221564941,7),(3993615,7)]⟩
abbrev j_s:=Qbd Qh [127]
abbrev j_t:=zS j_s 0 1
abbrev j_u:=zG Qh 10 j_t
abbrev j_v:=zS j_u 1 1
abbrev j_w:=zG Qh 9 j_v
abbrev j_y:=zS j_u 2 1
abbrev j_z:=zG Qh 9 j_y
abbrev j_B:=zS j_u 4 1
abbrev j_C:=zG Qh 9 j_B
abbrev j_E:=zS j_u 8 1
abbrev j_F:=zG Qh 9 j_E
abbrev j_H:=zS j_u 10 1
abbrev j_I:=zG Qh 9 j_H
abbrev j_K:=zS j_u 11 1
abbrev j_L:=zG Qh 9 j_K
abbrev j_N:=zS j_u 12 1
abbrev j_O:=zG Qh 9 j_N
abbrev j_Q:=zS j_u 14 1
abbrev j_R:=zG Qh 9 j_Q
abbrev j_T:=zS j_u 22 1
abbrev j_U:=zG Qh 9 j_T
abbrev Qkk:=(V 0x45c5d86453444c068b38a506)
abbrev Qkl:=(V 0x68571161715908110d0132d920128e194)
abbrev Qat:=9223372036854775807
abbrev Qkm:=(V 0x15a45c5d865a0423444c068b08838a5066d80c63d6552)
abbrev Qkn:=(V 0x61c2c520224318400a)
abbrev Qko:=(V 0x2dd15a4581dd048346297114412)
abbrev Qib:=(V 440275594309551254)
abbrev Qic:=(V 439994119332836501)
abbrev Qid:=(V 0x7181630a00e111e2e3220261280592)
abbrev Qie:=(V 0x2c520224361c1847a200a496)
abbrev Qif:=(V 0x6dc7181630a00e211e2e322025e280556592)
abbrev Qah:=0xfffffffffffffffffffffffff
abbrev Qig:=(V 0x6d871885e89e14b0880c610900a552592)
abbrev Qih:=(V 440275595400069130)
abbrev Qii:=(V 50792822608286)
abbrev Qij:=(V 0x61c2e32202611a21630a00e100a)
abbrev Qby:=0xfffffffffffffffffffffffffffffffffffffff
abbrev Qik:=585610922974906400
abbrev Qil:=694841082093377698
abbrev Qim:=(V 474124214658707653)
abbrev Qin:=(V 330500353392394250)
abbrev Qio:=(V 71963587399746)
abbrev Qip:=(V 71963587424328)
abbrev Qiq:=(V 492987367423758923)
abbrev Qir:=(V 0x2e31632200a049661c1a200a)
abbrev Qis:=(V 102344998838401)
abbrev QS:=1152921504606846975
abbrev Qit:=(V 0x14445c5d004235a4ce)
abbrev Qiu:=(V 0x16245c5d006035a4ce)
abbrev Qiv:=(V 0x41188b105717786612808694)
abbrev Qiw:=(V 0x6d77166130c500124b187)
abbrev Qix:=(V 0x5d12dd15d4ce1da04835458c298106412)
abbrev Qiy:=(V 0x6d170e6100dd11a00e2632a01a2)
abbrev Qiz:=(V 0x74b8cb2c538c68681820040c700886282)
abbrev QiA:=(V 102343937106772)
abbrev QiB:=(V 419166631262527490)
abbrev QiC:=18014398509481983
abbrev QiD:=(V 0x2e31632200a031061c1a200a496)
abbrev QiE:=(V 0x74b8c538c68680021870a884)
abbrev QiF:=(V 419164982028550154)
abbrev QiG:=(V 102329160876056)
abbrev QiH:=(V 0x5d12c515d49018401c)
abbrev QiI:=(V 0x30e2dd1d919a29c608002)
abbrev QiJ:=(V 0x4582d915a34604800e)
abbrev QiK:=(V 0x4582dd75915a3461d904830019a608002)
abbrev QiL:=(V 0x4588d92da38068580120240c71888d280)
abbrev QiM:=(V 72032407543880)
abbrev QiN:=(V 0x6d870c6000d910d00125d291185)
abbrev QiO:=(V 0x61118d00e64b04815a)
abbrev Qbz:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev QiP:=(V 0x8c574b5d178460a49080168750d)
abbrev QiQ:=(V 0x8c55d178461c49080169950d)
abbrev QiR:=(V 0x7456846c160020a24709c0d9)
abbrev QiS:=(V 0x22dd29c1d919a60830e)
abbrev QiT:=(V 525628573283811456)
abbrev QiU:=(V 0x2c51842802027a261c)
abbrev QiV:=(V 0x8c51444405c27cb04a3464c8802096392)
abbrev QiW:=(V 0x8c51444415c27cb04a3474c8802096388)
abbrev QiX:=(V 199601091042157580)
abbrev QiY:=(V 18653710098965395)
abbrev QiZ:=(V 93806989728298176)
abbrev Qja:=(V 93806989761852610)
abbrev Qjb:=(V 0x14d44e5cc0533544d2)
abbrev Qjc:=(V 22902074585940)
abbrev Qjd:=(V 0x3453c13003821cb24b0510c54d7557)
abbrev Qde:=0x7ffffffffffffffffffffff
abbrev Qje:=(V 0x75a6c870e6021590c710d0012da25a291199)
abbrev Qjf:=(V 155753102738694)
abbrev Qjg:=(V 529811659767420165)
abbrev Qjh:=(V 0x68520138208065d1dd3450587632df46015e62019e300)
abbrev Qji:=(V 0x68520138064b346458)
abbrev Qjj:=(V 0x7456846c16022c521c25918408a0c701c)
abbrev Qjk:=(V 0x8c97475c878360148281b699519)
abbrev Qjl:=(V 154584603276570)
abbrev Qjm:=(V 200713873495790620)
abbrev Qjn:=(V 24414054122324)
abbrev Qjo:=(V 567862941871767643)
abbrev Qjp:=(V 0x8cb14744a5c87c73444c2808396)
abbrev Qjq:=(V 0x74b68760a2c52011845d150d490)
abbrev QbA:=72057594037927935
abbrev Qjr:=(V 0x5d158c48e14b1060082dd29819a)
abbrev Qjs:=(V 0x5d159048e0022dd29c19a)
abbrev Qjt:=(V 0x16110305b00f2df29b1d918d46040235a30e)
abbrev Qju:=(V 156204794181077)
abbrev Qjv:=(V 0x1612e375f4602616c13c21df35a)
abbrev Qjw:=(V 0x8e275f5e078460148281c699519)
abbrev Qjx:=(V 151805676860821)
abbrev Qjy:=(V 0x89a7085827d96474c181b689503)
abbrev Qjz:=(V 155753153045763)
abbrev QjA:=(V 99999965685040334)
abbrev QjB:=(V 0x8da5c844e81b50938f)
abbrev QjC:=(V 0x6a121b38f09565f1df0536e02610d4)
abbrev QjD:=(V 0x76164370f2e31c526129115f10d)
abbrev QjE:=(V 0x7e37a165d61b4d7495)
abbrev QjF:=10293807837231331
abbrev Ql:zD:=⟨8255455,1486,11,u_c,3510488,Qah,9150170671482912,QjF,[(7604061,8),(7866270,8),(6657625,8),(7190235,10),(650,4),(585,4),(3933135,9),(7720989,7),(45771,7)]⟩
abbrev QbB:=Qbd Ql [127]
abbrev Qdj:=zS QbB 0 1
abbrev Qbg:=zG Ql 10 Qdj
abbrev Qdk:=zS Qbg 0 1
abbrev Qdl:=zG Ql 9 Qdk
abbrev Qdm:=zS Qbg 6 1
abbrev Qdn:=zG Ql 9 Qdm
abbrev Qdo:=zS Qbg 10 1
abbrev Qdp:=zG Ql 9 Qdo
abbrev QjG:=(V 0x5ce50d4cf14d08f05544f395343)
abbrev Qdq:=(V 0x6946d361724718b08e0cd011)
abbrev Qdr:=(V 0x5ce2cd44f213395349)
abbrev Qds:=(V 418294717488046915)
abbrev Qdt:=(V 0x5ce1544424cf055343)
abbrev Qdu:=(V 0x5ce1544484cf055349)
abbrev Qdv:=(V 0x39c51a21b0983444d81c30403ca55b0c6)
abbrev Qdw:=(V 0x3962150923444d21c30403ca0c6)
abbrev Qdx:=(V 0x39050421c0964c11d93d055625a0c4)
abbrev Qdy:=(V 0x38a50421c0963474c11d93dc55625a0c4)
abbrev Qdz:=(V 77692797593355278)
abbrev QdA:=(V 0x1140570132881cb18b402345317)
abbrev QdB:=(V 0x11405301728818b40e311)
abbrev QdC:=(V 0x1140570162821c519440834b302)
abbrev QdD:=(V 0x6942173930966541dd35405c6d62453dc0c4)
abbrev QdE:=(V 0x8947175927da65d4d880868b506)
abbrev QdF:=0x3fffffffffffffffffffffffffffffffffffff
abbrev QdG:=(V 0x5045dc4ca49068564b61120118d00e)
abbrev QdH:=(V 0x5ce1544604cc05235e)
abbrev QdI:=(V 0x5ce1544604e004e363)
abbrev QdJ:=(V 0x5ce15a4604cc05835e)
abbrev QbC:zD:=⟨233016,1542,7,u_g,101416,262143,0,0,[]⟩
abbrev QdK:=zL QbC []
abbrev QdL:=(V 0x5db50358f49515908110d0132da20128e183)
abbrev QdM:=(V 0x45b36130f4152d91df1a129366361b71715a06000e114)
abbrev QdN:=(V 72238566084704)
abbrev QdO:=(V 76348449440974)
abbrev QdP:=(V 0x5db143455519081393)
abbrev QdQ:=(V 103015919187226)
abbrev QdR:=(V 0x5db76114351969f081)
abbrev QaA:zD:=⟨50176122926,2477,11,4440375302,45735747624,Qah,u_z,169778557622435,[(u_N,8),(u_r,9),(50176122880,10),(13086228480,4),(170393610,5),(201375756,5),(738197548,5),(10905190410,5)]⟩
abbrev Qcs:=zL QaA []
abbrev QdS:=zS Qcs 0 1
abbrev QdT:=zG QaA 10 QdS
abbrev QdU:=(V 145791783827464)
abbrev QdV:=(V 0x39550321b08f3434cf1da055259)
abbrev QdW:=(V 0x38f50321b0954c11d925a)
abbrev QdX:=(V 0x11a05b0182881c9402343318)
abbrev QdY:=(V 0x11a05b01c2821c319a408349302)
abbrev QdZ:=(V 0x8da7595d8794613808687506)
abbrev Qea:=(V 0x8da7595db794613495808687509)
abbrev Qeb:=(V 155753153070345)
abbrev Qec:=(V 155753169822980)
abbrev Qbh:=0xffffffffffffffffffffffff
abbrev QaB:zD:=⟨528222175,1739,11,426509575,101712600,Qbh,u_p,2722599422179,[(u_s,8),(u_A,8),(119275968,7),(238551936,7),(u_B,4),(201327360,4),(335544340,4)]⟩
abbrev Qct:=zL QaB []
abbrev Qed:=zS Qct 0 1
abbrev Qee:=zG QaB 10 Qed
abbrev Qef:=(V 0x68364960f7155044ca49020118d00e)
abbrev Qeg:=(V 0x72066369e89e7dd818114057092)
abbrev Qeh:=(V 0x7206636a27dd114057096)
abbrev Qei:=(V 0x5e058848215e1062e2)
abbrev Qej:=(V 0x5e051a58848215e0981062e221c)
abbrev Qek:=(V 0x3882203464d21de0403ca5562620c4)
abbrev Qel:=(V 252821930604531791)
abbrev Qem:=(V 0x6946c8602215183092)
abbrev Qen:=(V 0x6946c860221724b1850920c5)
abbrev Qeo:=(V 0x7da79480865d61768b4d7506)
abbrev Qep:=(V 0x7da79480265d6176854db495503)
abbrev Qeq:=(V 0x2022c524361c49618400a)
abbrev Qer:=(V 37395796201886)
abbrev Qes:=(V 0x2202e36dc5562620c419e)
abbrev Qet:=(V 0x2200a02e31636d855225e0c661c4961a200a)
abbrev Qeu:=(V 0x2200a02e31632610e161c4961a200a)
abbrev Qev:=(V 440262195102105610)
abbrev Qew:=(V 494307452735054020)
abbrev Qex:=(V 0x6d861c22025e1a20a00e200a)
abbrev Qey:=(V 0x61c2202611a20a00e100a)
abbrev Qez:=(V (Nat.lor (Nat.shiftLeft 29632802329068161 64) 6379762497151328790))
abbrev QeA:=(V 0x6e0708602889783106)
abbrev QeB:=(V 0x3932150963474d51c904a3ca5562430c4)
abbrev QeC:=(V 0x68621838c0926470536d82463cc0d4)
abbrev QeD:=(V 0x68621838009264b1dd3450576d82463d20d4)
abbrev QeE:=(V 0x8cd44e5d07d935a4dc801382504)
abbrev QeF:=(V 0x74d44c5ce6473464c8687398507)
abbrev QeG:=(V 0x34638041220129364b611685717114)
abbrev QeH:=(V 0x68621838c08064774b)
abbrev QeI:=(V 0x74644c5c06474c168b38c505)
abbrev QeJ:=(V 0x7466d870c6001470d910d001246291187)
abbrev QeK:=(V 22421105312596)
abbrev QeL:=(V 0x18d61100e49064b0484ca15a5dc504)
abbrev QeM:=(V 0x5c85074ca14708a05644a396344)
abbrev QeN:=(V 0x5c85064ca15a09805c458380344)
abbrev QeO:=(V 0x7086476868867c7818114053092)
abbrev QeP:=(V (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 2310842592780249142 64) 5287268849137536841) 64) 400267245193847053))
abbrev QeQ:=(V 0x7c578480165d61c69d4d149050d)
abbrev QeR:=(V 0x7c578480164b60a6874d149050d)
abbrev QeS:=(V 0x7c578380165d61b69d4d148f50d)
abbrev QeT:=(V 0x7c378480164960a6874db49c509)
abbrev QeU:=(V 0x7c378480164960a6874cf49050d)
abbrev Qcm:=(V 28457902682656)
abbrev QeV:=(V 0x39851a21b09c3464db1c904a3c055c2430c4)
abbrev QeW:=(V 0x3922150963464d51c904a3c05562430c4)
abbrev QeX:=(V 0x40c10629258030e008194482)
abbrev QeY:=(V 0x40c89e10671200a616088694)
abbrev QeZ:=(V 0x5cc1464404d004a344)
abbrev Qfa:=(V 0x5cc15e4524ce060354)
abbrev Qfb:=(V 0x1464585cc04835a4ce)
abbrev Qfc:=(V 0x58c4d148e2981dd19a400345302)
abbrev Qfd:=(V 0x30e19a6020082dd74539021c68408a)
abbrev Qfe:=(V 220141632677225181)
abbrev Qff:=(V 0x5ce15a4424d005c344)
abbrev Qfg:=(V 0x5ce15a4484cc058346)
abbrev Qfh:=(V 0x40e11a28858201849809c51a)
abbrev Qfi:=(V 0x38c68674b70a608080)
abbrev Qfj:=(V 0x58c1062984125510cb25d3d74ce0481da354)
abbrev Qfk:=(V 0x18d60e01144e2d975a15a392213694097)
abbrev Qfl:=(V 0x5cc1464584ce04835a)
abbrev Qfm:=(V 0x18d61149064b4ca5dc380201685504)
abbrev Qfn:=(V 0x30218560144874768d)
abbrev Qfo:=(V 0x5c215a4484c0058346)
abbrev Qfp:=(V 0x30219a60800e4412d974714d)
abbrev Qfq:=(V 0x8c14d05100e69e75f6636202202e31df19e)
abbrev Qfr:=(V 0x58c11e2984125510e325d3d74ce0601da354)
abbrev Qfs:=(V 309672922516162002)
abbrev Qft:=(V 0x5924d74972981dd199400345301)
abbrev Qfu:=(V 0x5924972981d919d40c311)
abbrev Qfv:=(V 0x5924d74952801c518341835d31b)
abbrev Qbi:=36028797018963967
abbrev Qfw:=(V 0x48c5d14ce55065a6dc0420c43543d6)
abbrev Qfx:=37479099070394009632
abbrev Qfy:=43354080315540650210
abbrev QaC:zD:=⟨1073741823,2013,13,u_d,724628113,Qbz,Qfx,Qfy,[(1056444350,11),(u_t,10),(664697280,10),(956538489,10),(12323823,10),(755161965,10),(237177,8),(604129536,5),(3640,5),(939527736,7),(14114165,8)]⟩
abbrev Qcu:=zL QaC []
abbrev Qfz:=zS Qcu 0 1
abbrev QfA:=zG QaC 12 Qfz
abbrev QfB:=(V 0x3805042013464ca3d855c2590da)
abbrev QfC:=(V 639358939036913676)
abbrev QfD:=(V 136858252384134)
abbrev QfE:=(V 0x7d979a81b6476086894c1482503)
abbrev QfF:=(V 0x8dd74b7d964779a60800230e)
abbrev QfG:=(V 206353673432871951)
abbrev QfH:=(V 0x74714944805b35a08f)
abbrev QfI:=(V 0x8c77cb78680875914d05100c08e)
abbrev QfJ:=(V 0x7476896082d921b1895c1503482)
abbrev QfK:=(V 0x8c774b1494487d964b05b35a79a60800f30e)
abbrev QfL:=(V 0x8df85e7a21470c600a0887596d861c)
abbrev QfM:=(V 0x8df75f15e4607d905835a79a62000c30e)
abbrev QfN:=(V 0x8df75f1624607d905c35a79a62001030e)
abbrev QfO:=(V 0x8df7de7a274764660a14d04c010)
abbrev QaD:zD:=⟨33806219231,1782,11,u_n,4647371359,Qby,QG,39267485858,[(16357786575,9),(251720655,9),(30064887580,7),(25082033623,10),(218157888,7),(22548665685,7)]⟩
abbrev Qcv:=zL QaD []
abbrev QfP:=zS Qcv 0 1
abbrev QfQ:=zG QaD 10 QfP
abbrev QfR:=(V 0x6946c86022151830930c7001)
abbrev QfS:=(V 0x6946c26082152431830960c400a)
abbrev QfT:=(V 23382909608772)
abbrev QfU:=(V 23383010259783)
abbrev QfV:=(V 23382909604675)
abbrev QfW:=(V 0x50355b58f4db0810d910d05b21b25a28e1d9)
abbrev QfX:=(V 0x1544535d60483474ca)
abbrev QfY:=(V 95777589607851216)
abbrev QfZ:=(V 23383177986886)
abbrev Qga:=(V 0x5034c148258021b1d919a29838f30f40f)
abbrev Qgb:=(V 0x5034c248158021b1da199298395343302401)
abbrev Qgc:=(V 90991277684094156)
abbrev Qgd:=(V 0x1434425c00553544d2)
abbrev Qge:=(V 0x1434415c005b3594d8)
abbrev Qgf:=(V 0x1434425c005b35a4d8)
abbrev Qgg:=(V 0xd404800e6d564969460f3d23465564ca504490)
abbrev Qgh:=(V 53813950133397)
abbrev Qgi:=(V 0x7456c170060214b0c710600825928219a)
abbrev Qgj:=(V 523943773405999321)
abbrev Qgk:=(V 0x7454405c264b3464c8685398505)
abbrev Qgl:=(V 0x7456c16022c525919a0c7008)
abbrev Qgm:=(V 0x14d05108e01075961c2df1e32201a25d3496)
abbrev Qgn:=(V 0x8028c530f61b495783)
abbrev Qgo:=(V 0x69e21838c08065f1df7632e362019e)
abbrev Qgp:=(V 0x54858e4c20c710d28f)
abbrev Qgq:=(V 0x7d979a81b61b6a14c1482503)
abbrev Qgr:=(V 0x7d979a81c61c6a24c1482504)
abbrev Qgs:=(V 23795645817667)
abbrev QbD:zD:=⟨766958445,2839,9,u_C,632560232,Qde,u_9,141474,[(698781737,7),(221564941,7),(9853285,7)]⟩
abbrev Qgt:=zL QbD []
abbrev Qgu:=0x20820820820820820820
abbrev Qgv:=0x25965965965965965962
abbrev QH:zD:=⟨392000983,475,9,QT,290026516,QaK,Qgu,Qgv,[(391905303,7),(5059776,4),(357912576,4),(369188886,4),(91542,4),(318844947,4),(5591061,4),(87381,4),(374956032,4),(318846144,4),(352408896,4),(5858688,4),(5058579,4)]⟩
abbrev QbE:=Qbd QH [127]
abbrev Qgw:=zS QbE 0 1
abbrev Qcw:=zG QH 8 Qgw
abbrev Qgx:=zS Qcw 33 1
abbrev Qgy:=zG QH 7 Qgx
abbrev Qgz:=0x7ffffffffffffffffff
abbrev Qcx:zD:=⟨392000983,1423,9,390944007,1056976,Qgz,32,33,[(357827925,8)]⟩
abbrev Qkp:=zL Qcx []
abbrev Qcn:=0xfffffffffffffffffffffffffffffffffff
abbrev Qcy:zD:=⟨16777215,1991,10,382215,16395000,Qcn,32,32,[(16244605,10)]⟩
abbrev Qkq:=zL Qcy []
abbrev Qcz:zD:=⟨1057226751,3029,10,151179783,906046968,Qcn,32,32,[(1023663997,10)]⟩
abbrev Qkr:=zL Qcz []
abbrev QbF:zD:=⟨3994575,909,8,2937735,1056840,281474976710655,2080,2340,[(12480,4),(u_u,4)]⟩
abbrev QgA:=zL QbF []
abbrev QgB:=(V 348779056037483288)
abbrev QgC:=(V 330779010182796049)
abbrev QgD:=(V 0x4905d14ce54c61c65a6dc00a14b0480c63163543d0)
abbrev QgE:=0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev QbG:zD:=⟨68702961663,2035,11,u_i,29091693272,QgE,u_z,156374987860195,[(61203521145,8),(62277267130,8),(174762,5),(52613553216,5),(u_O,8),(63250345600,8),(973319866,8),(50164064302,8)]⟩
abbrev QgF:=zL QbG []
abbrev Qco:=0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j_x:j_w.all (zF Qh 9)=true:=by
 apply Qj [8,3,3,8,12]
 refine ⟨?_,?_,?_,?_,?_,(show (List.drop 34 j_w).all (zF Qh 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j_A:j_z.all (zF Qh 9)=true:=by
 apply Qj [18,11]
 refine ⟨?_,?_,(show (List.drop 29 j_z).all (zF Qh 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j_D:j_C.all (zF Qh 9)=true:=by
 apply Qj [19,3]
 refine ⟨?_,?_,(show (List.drop 22 j_C).all (zF Qh 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j_G:j_F.all (zF Qh 9)=true:=by
 apply Qj [17,15]
 refine ⟨?_,?_,(show (List.drop 32 j_F).all (zF Qh 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j_J:j_I.all (zF Qh 9)=true:=by
 apply Qj [11,5,14]
 refine ⟨?_,?_,?_,(show (List.drop 30 j_I).all (zF Qh 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j_M:j_L.all (zF Qh 9)=true:=by
 apply Qj [12,10]
 refine ⟨?_,?_,(show (List.drop 22 j_L).all (zF Qh 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j_P:j_O.all (zF Qh 9)=true:=by
 apply Qj [15,14]
 refine ⟨?_,?_,(show (List.drop 29 j_O).all (zF Qh 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j_S:j_R.all (zF Qh 9)=true:=by
 apply Qj [12,6,9]
 refine ⟨?_,?_,?_,(show (List.drop 27 j_R).all (zF Qh 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j_V:j_U.all (zF Qh 9)=true:=by
 apply Qj [10,2]
 refine ⟨?_,?_,(show (List.drop 12 j_U).all (zF Qh 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j_W:j_u.all (zF Qh 10)=true:=by
 apply Qj [1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,2,2,1,3,4,1,7]
 refine ⟨?_,zJ Qh 7 j_v j_x,zJ Qh 7 j_y j_A,?_,zJ Qh 7 j_B j_D,?_,zJ Qh 7 j_E j_G,?_,zJ Qh 7 j_H j_J,zJ Qh 7 j_K j_M,zJ Qh 7 j_N j_P,?_,zJ Qh 7 j_Q j_S,?_,?_,?_,?_,?_,zJ Qh 7 j_T j_V,?_,?_,?_,?_,(show (List.drop 38 j_u).all (zF Qh 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j_X:j_s.all (zF Qh 11)=true:=by
 apply Qj [1]
 refine ⟨zJ Qh 8 j_t j_W,(show (List.drop 1 j_s).all (zF Qh 11)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j_Y:zH Qh []:=Qar Qh [] j_s j_X
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qks:Qdl.all (zF Ql 9)=true:=by
 apply Qj [21,8]
 refine ⟨?_,?_,(show (List.drop 29 Qdl).all (zF Ql 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qkt:Qdn.all (zF Ql 9)=true:=by
 apply Qj [13,1]
 refine ⟨?_,?_,(show (List.drop 14 Qdn).all (zF Ql 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qku:Qdp.all (zF Ql 9)=true:=by
 apply Qj [16,2]
 refine ⟨?_,?_,(show (List.drop 18 Qdp).all (zF Ql 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qkv:Qbg.all (zF Ql 10)=true:=by
 apply Qj [1,3,1,1,1,1,2,1,6,1,1,1,3,1]
 refine ⟨zJ Ql 7 Qdk Qks,?_,?_,?_,zJ Ql 7 Qdm Qkt,?_,?_,zJ Ql 7 Qdo Qku,?_,?_,?_,?_,?_,?_,(show (List.drop 24 Qbg).all (zF Ql 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qkw:QbB.all (zF Ql 11)=true:=by
 apply Qj [1]
 refine ⟨zJ Ql 8 Qdj Qkv,(show (List.drop 1 QbB).all (zF Ql 11)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qkx:zH Ql []:=Qar Ql [] QbB Qkw
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qky:QdK.all (zF QbC 7)=true:=by
 apply Qj [1]
 refine ⟨?_,(show (List.drop 1 QdK).all (zF QbC 7)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qkz:QdT.all (zF QaA 10)=true:=by
 apply Qj [10,1]
 refine ⟨?_,?_,(show (List.drop 11 QdT).all (zF QaA 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QkA:Qcs.all (zF QaA 11)=true:=by
 apply Qj [1]
 refine ⟨zJ QaA 8 QdS Qkz,(show (List.drop 1 Qcs).all (zF QaA 11)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QkB:Qee.all (zF QaB 10)=true:=by
 apply Qj [7,8]
 refine ⟨?_,?_,(show (List.drop 15 Qee).all (zF QaB 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QkC:Qct.all (zF QaB 11)=true:=by
 apply Qj [1]
 refine ⟨zJ QaB 8 Qed QkB,(show (List.drop 1 Qct).all (zF QaB 11)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QkD:QfA.all (zF QaC 12)=true:=by
 apply Qj [2,4]
 refine ⟨?_,?_,(show (List.drop 6 QfA).all (zF QaC 12)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QkE:Qcu.all (zF QaC 13)=true:=by
 apply Qj [1]
 refine ⟨zJ QaC 10 Qfz QkD,(show (List.drop 1 Qcu).all (zF QaC 13)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QkF:QfQ.all (zF QaD 10)=true:=by
 apply Qj [7,17]
 refine ⟨?_,?_,(show (List.drop 24 QfQ).all (zF QaD 10)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QkG:Qcv.all (zF QaD 11)=true:=by
 apply Qj [1]
 refine ⟨zJ QaD 8 QfP QkF,(show (List.drop 1 Qcv).all (zF QaD 11)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QkH:Qgt.all (zF QbD 9)=true:=by
 apply Qj [1]
 refine ⟨?_,(show (List.drop 1 Qgt).all (zF QbD 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QkI:Qgy.all (zF QH 7)=true:=by
 apply Qj [14,19]
 refine ⟨?_,?_,(show (List.drop 33 Qgy).all (zF QH 7)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QkJ:Qcw.all (zF QH 8)=true:=by
 apply Qj [10,6,7,10,1,1,5,21,2]
 refine ⟨?_,?_,?_,?_,zJ QH 5 Qgx QkI,?_,?_,?_,?_,(show (List.drop 63 Qcw).all (zF QH 8)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QkK:QbE.all (zF QH 9)=true:=by
 apply Qj [1]
 refine ⟨zJ QH 6 Qgw QkJ,(show (List.drop 1 QbE).all (zF QH 9)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QkL:zH QH []:=Qar QH [] QbE QkK
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QkM:Qkp.all (zF Qcx 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QkN:Qkq.all (zF Qcy 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QkO:Qkr.all (zF Qcz 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QkP:QgA.all (zF QbF 8)=true:=by
 apply Qj [1]
 refine ⟨?_,(show (List.drop 1 QgA).all (zF QbF 8)=true from by decide +kernel)⟩ <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QkQ:QgF.all (zF QbG 11)=true:=by
 apply Qj [1]
 refine ⟨?_,(show (List.drop 1 QgF).all (zF QbG 11)=true from by decide +kernel)⟩ <;> decide +kernel
abbrev j_0:List Nat:=[63,4032,QU,QV,u_e,QR,u_f,QW,QX,QY]
def j_2:=zB ⟨7635468288,472,6,4312530944,3322937344,u_k,0,0,[]⟩ a3
def j_3:=zM u_D 2392 (V 33879872727) j_2
def j_4:=zP 344 j_3
def j_5:=zP 473 j_4
def j_6:=zB ⟨139298,133,3,131074,8224,15,0,0,[]⟩ a3
def j_7:=zM u_P 2312 Qki j_6
def j_8:=zP 264 j_7
def j_9:=zP 473 j_8
def j_a:=zB ⟨u_Q,213,6,16912387,38151397408,QZ,0,0,[]⟩ a3
def j_b:=zM 42530242599 465 Qkj j_a
def j_c:=zP 473 j_b
def j_d:=zB ⟨38168166435,209,3,16777219,38151389216,262143,0,0,[]⟩ a3
def j_e:=zP 473 j_d
def j_f:=zB ⟨42540466215,473,9,4320919559,38219546656,QJ,u_l,9840994,[(u_D,7),(u_P,4),(42530242599,7),(38168166435,4)]⟩ (E j_5 (E j_9 (E j_c (E j_e a3))))
def j_g:=Qb (t:=u_b) (m:=3994575) (p:=471) (V 0x8d574f1435c97d464e0424c879260c48680868d507) j_f (by decide +kernel)
def j_h:=Qb (t:=u_b) (m:=2929344) (p:=471) (V 0x8d574f5c979260c48681368d507) j_4 (by decide +kernel)
def j_i:=zB ⟨40812306470,397,7,4304027654,36508278816,QZ,0,0,[]⟩ a3
def j_j:=Qb (t:=u_b) (m:=238551950) (p:=471) (V 0x8d514345b5c97d404235a4c8808399507) j_i (by decide +kernel)
def j_k:=zP 469 j_a
def j_l:=zP 469 j_b
def j_m:=zB ⟨u_v,469,8,4311896071,38218506272,QJ,2080,2145,[(u_Q,7),(42530242599,7)]⟩ (E j_k (E j_l a3))
def j_n:=Qb (t:=u_b) (m:=255651855) (p:=471) (V 0x8d57d479281374f64e60c68d14304245b) j_m (by decide +kernel)
def j_o:=Qb (t:=u_b) (m:=2622080) (p:=471) (V 155409421473031) j_8 (by decide +kernel)
def j_p:=Qb (t:=u_b) (m:=221564941) (p:=471) (V 0x8d574f14345b7d464e04235a79260c) j_a (by decide +kernel)
def j_q:=Qb (t:=u_b) (m:=3993615) (p:=471) (V 0x8d57d479281374f64e60c68d143042) j_b (by decide +kernel)
def j_Z:=Qk Qh (E j_g (E j_h (E j_j (E j_n (E j_o (E j_p (E j_q a3))))))) j_Y
abbrev j_1:List (Qg (Qe 0) j_0):=[Qa 42540625959 4321071111 u_b j_0 (V 0x5633dd0c56d125751f39908168d21349e31819e4e01df) j_Z]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QkR:N a9 (B 2015) 14 (B 2015):=Qf 2015 0 j_0 (Qd j_0) j_1 (by decide +kernel) (by decide +kernel)
def QaS:=zB ⟨647651328,396,5,9060352,638590976,u_k,0,0,[]⟩ a3
def QcA:=zM 822086769 1091 Qkk QaS
def QkS:=zP 1347 QcA
def QaE:=zB ⟨u_w,1347,8,285213957,603981936,u_q,32,34,[(822086769,6)]⟩ (E QkS a3)
def QgH:=zM 647651366 397 Qkl QaE
def QkT:=zP 909 QgH
def QkU:=zB ⟨783999022,909,9,145408006,638591016,Qat,32,32,[(647651366,9)]⟩ (E QkT a3)
def QkV:=zM 903089525 1355 Qkm QkU
def QkW:=zP 1899 QkV
def QkX:=zP 1379 QaE
def QcB:=zB ⟨u_E,1379,9,4580181253,53217331312,Qat,32,32,[(u_w,9)]⟩ (E QkX a3)
def QkY:=zP 1899 QcB
def Qbk:=zB ⟨754977645,835,7,150995205,603982440,QZ,0,0,[]⟩ a3
def QkZ:=zM 1006636860 1795 Qkn Qbk
def Qla:=zP 1803 QkZ
def QcC:=zB ⟨u_o,1159,5,197634,10416,u_k,0,0,[]⟩ a3
def Qlb:=zM u_F 2378 Qko QcC
def Qbl:=zP 330 Qlb
def Qlc:=zM 886046772 1289 Qib Qbl
def Qld:=zP 1803 Qlc
def Qle:=zM 749734656 778 (V 26224399509) Qbl
def Qlf:=zP 1803 Qle
def Qlg:=zM 749731884 777 Qic Qbl
def Qlh:=zP 1803 Qlg
def QgI:=zB ⟨1022365500,1803,9,417334532,605030968,QJ,u_l,9320673,[(1006636860,8),(886046772,6),(749734656,6),(749731884,6)]⟩ (E Qla (E Qld (E Qlf (E Qlh a3))))
def Qli:=zM u_G 873 Qid QgI
def Qlj:=zP 875 Qli
def QgJ:=zB ⟨49085156205,875,10,4456710405,44628445800,QaK,32,32,[(u_G,10)]⟩ (E Qlj a3)
def Qlk:=zP 1899 QgJ
def Qll:=zM 65446874940 1835 Qie QgJ
def Qlm:=zP 1899 Qll
def Qln:=zM u_R 1385 Qif QgI
def Qlo:=zP 1897 Qln
def QgK:=zB ⟨66537652285,1897,10,4729339909,61808312376,Qah,32,32,[(u_R,10)]⟩ (E Qlo a3)
def Qlp:=zP 1899 QgK
def Qlq:=zM 66537656128 1898 Qig QgK
def Qlr:=zP 1899 Qlq
def Qls:=zP 1603 QcA
def QbH:=zB ⟨687868521,579,4,150994945,536873576,262143,0,0,[]⟩ a3
def Qlt:=zP 1603 QbH
def Qlu:=zM 939527736 1539 Qih QbH
def Qlv:=zP 1603 Qlu
def QaL:=zB ⟨956305017,1603,7,419431425,536873592,QZ,u_9,141473,[(822086769,6),(687868521,5),(939527736,5)]⟩ (E Qls (E Qlt (E Qlv a3)))
def Qlw:=zP 1899 QaL
def Qlx:=zM u_S 865 Qii Qbk
def Qly:=zP 1899 Qlx
def Qlz:=zM 65431146240 1826 Qij Qbk
def QlA:=zP 1899 Qlz
def QlB:=zP 1899 QcA
def QlC:=zB ⟨66537656189,1899,12,4729341189,61808315000,Qby,Qik,Qil,[(903089525,10),(u_E,10),(49085156205,11),(65446874940,11),(66537652285,11),(66537656128,11),(956305017,8),(u_S,8),(65431146240,8),(822086769,6)]⟩ (E QkW (E QkY (E Qlk (E Qlm (E Qlp (E Qlr (E Qlw (E Qly (E QlA (E QlB a3))))))))))
def QlD:=zP 2031 QlC
def QgL:=zR QlD
def QK:=zB ⟨u_s,835,6,150995205,67109448,u_k,0,0,[]⟩ a3
def QgM:=zM 9701733 2371 Qim QK
def QgN:=zP 323 QgM
def QlE:=zP 1347 QgN
def QlF:=zM 13634868 1283 Qin QgN
def QlG:=zP 1347 QlF
def QlH:=zM 73746 1153 (V 5591335748) j_6
def QaT:=zP 129 QlH
def QlI:=zM 9437220 257 Qio QaT
def QlJ:=zP 1347 QlI
def QgO:=zM 9439488 258 Qip QaT
def QlK:=zP 1347 QgO
def QbI:=zB ⟨419432025,1603,5,419431425,600,u_k,0,0,[]⟩ a3
def QgP:=zM 12848241 3139 Qiq QbI
def QlL:=zP 1347 QgP
def QaF:=zB ⟨13897077,1347,8,12846341,1050736,QZ,u_j,580012129,[(9701733,7),(13634868,7),(9437220,4),(9439488,4),(12848241,6)]⟩ (E QlE (E QlG (E QlJ (E QlK (E QlL a3)))))
def QlM:=zP 1395 QaF
def QlN:=zP 339 QgO
def QcD:=zB ⟨613416996,273,4,8388612,605028384,255,0,0,[]⟩ a3
def QlO:=zP 339 QcD
def QlP:=zP 339 QgM
def QgQ:=zB ⟨630458725,339,8,25428229,605030496,u_q,u_9,137444,[(9439488,4),(613416996,5),(9701733,7)]⟩ (E QlN (E QlO (E QlP a3)))
def QlQ:=zM 40358903845 369 (V 12400591262) QgQ
def QlR:=zP 1395 QlQ
def QlS:=zM 56720624896 1330 Qir QgQ
def QlT:=zP 1395 QlS
def QlU:=zB ⟨57811406197,1395,11,4593026309,53218379888,Qah,u_9,141474,[(13897077,9),(40358903845,9),(56720624896,9)]⟩ (E QlM (E QlR (E QlT a3)))
def QlV:=zP 2039 QlU
def QgR:=zR QlV
def Qi:=zB ⟨10117158,389,7,9060358,1056800,262143,0,0,[]⟩ a3
def QlW:=zM 10117158 393 Qis Qi
def QlX:=zP 1419 QlW
def QlY:=zB ⟨14380470,1419,9,13321478,1058992,QS,32,33,[(10117158,8)]⟩ (E QlX a3)
def QlZ:=zP 1531 QlY
def QC:=zB ⟨9052194,141,4,9043970,8224,255,0,0,[]⟩ a3
def Qma:=zM 335626260 277 Qit QC
def Qmb:=zP 369 Qma
def Qmc:=zM 21810462720 308 Qiu QC
def Qmd:=zP 369 Qmc
def QcE:=zB ⟨22900985877,369,7,4580265989,18320719888,u_H,2080,2210,[(335626260,5),(21810462720,5)]⟩ (E Qmb (E Qmd a3))
def QgS:=zM 9853285 331 Qiv QcE
def Qme:=zP 1531 QgS
def Qmf:=zM 13110450 3203 Qiw QbI
def Qmg:=zP 1159 Qmf
def Qmh:=zP 1159 QC
def Qmi:=zB ⟨13315250,1159,7,13304834,10416,QZ,2080,2209,[(13110450,6),(9052194,5)]⟩ (E Qmg (E Qmh a3))
def Qmj:=zM 630610240 346 Qix Qmi
def Qmk:=zP 347 Qmj
def Qml:=zP 347 QgS
def Qmm:=zM 56707203072 3376 Qiy QbI
def Qmn:=zP 1330 Qmm
def Qau:=zB ⟨56707206400,1330,7,4563617024,52143589376,QZ,32,33,[(56707203072,6)]⟩ (E Qmn a3)
def QgT:=zM u_x 339 Qiz Qau
def Qmo:=zP 347 QgT
def QE:=zP 133 QC
def Qmp:=zM 9584676 265 QiA QE
def Qmq:=zP 347 Qmp
def QbJ:=zB ⟨8652897,67,3,8650753,2144,511,0,0,[]⟩ a3
def Qmr:=zM 604127268 273 QiB QbJ
def Qms:=zP 347 Qmr
def QgU:=zB ⟨630610277,347,9,25579781,605030496,QiC,u_j,630331489,[(630610240,8),(9853285,8),(u_x,8),(9584676,5),(604127268,4)]⟩ (E Qmk (E Qml (E Qmo (E Qmq (E Qms a3)))))
def Qmt:=zM 40359055397 377 (V 12400591262) QgU
def Qmu:=zP 1531 Qmt
def Qmv:=zM 56720837888 1338 QiD QgU
def Qmw:=zP 1531 Qmv
def QcF:=zB ⟨587348195,211,7,16912387,570435808,QZ,0,0,[]⟩ a3
def Qmx:=zP 1235 QcF
def QgV:=zM 822287473 1107 QiE Qau
def Qmy:=zP 1235 QgV
def Qmz:=zM 139298 129 (V 4264197) QaT
def QmA:=zP 1235 Qmz
def QmB:=zM 199728 1027 QiF QbJ
def QmC:=zP 1235 QmB
def QmD:=zM 553785408 82 QiG QbJ
def QmE:=zP 1235 QmD
def QmF:=zM 805503024 1041 QiH QbJ
def QmG:=zP 1235 QmF
def QcG:=zB ⟨u_I,1235,9,285414403,570435824,QJ,QG,40359057505,[(587348195,8),(822287473,8),(139298,4),(199728,4),(553785408,4),(805503024,4)]⟩ (E Qmx (E Qmy (E QmA (E QmC (E QmE (E QmG a3))))))
def QmH:=zP 1531 QcG
def QmI:=zM 906194358 1427 QiI QcG
def QmJ:=zP 1531 QmI
def QmK:=zM 654473664 2438 QiJ QcF
def QmL:=zP 2439 QmK
def QmM:=zM 654313959 2435 QiK QcF
def QmN:=zP 2439 QmM
def QmO:=zM 654471207 2437 QiL Qau
def QmP:=zP 2439 QmO
def QmQ:=zM 83886400 258 QiM QaT
def QmR:=zP 2439 QmQ
def QmS:=zM 587345955 2197 QiN QbI
def QmT:=zP 2439 QmS
def QmU:=zB ⟨u_h,2439,9,16929031,637544672,QJ,u_j,597039201,[(654473664,8),(654313959,8),(654471207,8),(83886400,4),(587345955,6)]⟩ (E QmL (E QmN (E QmP (E QmR (E QmT a3)))))
def QmV:=zM u_h 467 QiO QmU
def QmW:=zP 499 QmV
def QmX:=zB ⟨42530404839,499,10,4311896327,38218508512,QaK,32,32,[(u_h,10)]⟩ (E QmW a3)
def QmY:=zP 1531 QmX
def QmZ:=zB ⟨59993193975,1531,13,4593767687,55399426288,Qbz,u_p,2374639696227,[(14380470,10),(9853285,8),(40359055397,10),(56720837888,10),(u_I,10),(906194358,10),(42530404839,11)]⟩ (E QlZ (E Qme (E Qmu (E Qmw (E QmH (E QmJ (E QmY a3)))))))
def Qna:=zP 2043 QmZ
def QgW:=zR Qna
abbrev QbK:List Nat:=[63,QU,QV,u_e,u_a,QR,u_f,QW,QX,QY]
abbrev Qnb:List (Qg (Qe 0) QbK):=[Qa u_J 26104071 u_b QbK (V 0x54b3dd0c56d125750739908168d213486318) j_Z]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qnc:N a9 (B 2045) 14 (B 2045):=Qf 2045 0 QbK (Qd QbK) Qnb (by decide +kernel) (by decide +kernel)
def QgX:=zM u_o 1158 QiP j_4
def Qnd:=zP 1238 QgX
def Qne:=zM 839065650 1172 QiQ j_4
def Qnf:=zP 1238 Qne
def QgY:=zM 855641331 1234 QiR Qbk
def Qng:=zP 1238 QgY
def QbL:=zB ⟨u_I,1238,9,285414403,570435824,QJ,u_9,137378,[(u_o,7),(839065650,7),(855641331,8)]⟩ (E Qnd (E Qnf (E Qng a3)))
def Qnh:=zP 1534 QbL
def Qni:=zM 906194358 1430 QiS QbL
def Qnj:=zP 1534 Qni
def Qnk:=zM u_w 1361 QiT QaE
def Qnl:=zP 1393 Qnk
def QbM:=zB ⟨u_E,1393,9,4580181253,53217331312,Qat,32,32,[(u_w,9)]⟩ (E Qnl a3)
def Qnm:=zM u_E 1394 QiU QbM
def Qnn:=zP 1534 Qnm
def Qno:=zP 1486 QgX
def Qnp:=zM 13897077 1354 QiV j_i
def Qnq:=zP 1486 Qnp
def Qnr:=zM 14159286 1418 QiW j_i
def Qns:=zP 1486 Qnr
def Qnt:=zB ⟨13847808,1292,5,12797184,1050624,16383,0,0,[]⟩ a3
def Qnu:=zM 9850917 332 QiX Qnt
def Qnv:=zP 1486 Qnu
def Qnw:=zB ⟨159783,452,5,151559,8224,4095,0,0,[]⟩ a3
def Qnx:=zM 10223655 456 QiY Qnw
def Qny:=zP 1486 Qnx
def Qnz:=zM 45067 705 QiZ QC
def QnA:=zP 971 Qnz
def QnB:=zM 57358 897 Qja QC
def QnC:=zP 971 QnB
def QnD:=zM 1863680 456 Qjb QC
def QnE:=zP 971 QnD
def QnF:=zM 1597440 392 Qjc j_6
def QnG:=zP 971 QnF
def QnH:=zB ⟨3994575,971,8,2937095,1057480,QS,u_l,9582819,[(45067,5),(57358,5),(1863680,5),(1597440,4)]⟩ (E QnA (E QnC (E QnE (E QnG a3))))
def QnI:=zM u_t 2510 Qjd QnH
def QnJ:=zP 1486 QnI
def QnK:=zP 1486 j_6
def QnL:=zB ⟨14646775,1486,10,13587719,1059056,Qde,u_p,2647387154595,[(u_o,7),(13897077,8),(14159286,8),(9850917,6),(10223655,6),(u_t,9),(139298,4)]⟩ (E Qno (E Qnq (E Qns (E Qnv (E Qny (E QnJ (E QnK a3)))))))
def QnM:=zP 1534 QnL
def QnN:=zM 637692326 2183 Qje QaL
def QnO:=zP 2247 QnN
def QnP:=zM 83886400 66 Qjf j_8
def QnQ:=zP 2247 QnP
def QnR:=zM 637689894 2181 Qjg QaS
def QnS:=zP 2247 QnR
def Qbm:=zB ⟨u_h,2247,9,16929031,637544672,QJ,u_9,145761,[(637692326,8),(83886400,4),(637689894,6)]⟩ (E QnO (E QnQ (E QnS a3)))
def QnT:=zM u_v 500 Qjh Qbm
def QnU:=zP 1534 QnT
def QnV:=zM u_h 470 Qji Qbm
def QnW:=zP 478 QnV
def QgZ:=zB ⟨u_J,478,10,26104071,638593248,QaK,32,32,[(u_h,10)]⟩ (E QnW a3)
def QnX:=zP 1534 QgZ
def QnY:=zP 1534 QgY
def QnZ:=zM 905973174 1426 Qjj Qbk
def Qoa:=zP 1534 QnZ
def Qob:=zB ⟨59993193975,1534,13,4593767687,55399426288,Qbz,u_z,165307445033187,[(u_I,10),(906194358,10),(u_E,10),(14646775,11),(u_v,10),(u_J,11),(855641331,8),(905973174,8)]⟩ (E Qnh (E Qnj (E Qnn (E QnM (E QnU (E QnX (E QnY (E Qoa a3))))))))
def Qoc:=zP 2046 Qob
def Qha:=zR Qoc
abbrev QA:List Nat:=[63,4032,QU,QV,u_e,u_a,69810262081,139620524162,279241048324,558482096648,1116964193296]
def QL:=zB ⟨u_K,417,7,4563402758,19428016144,u_k,0,0,[]⟩ a3
def Qod:=zM u_m 401 Qjk j_4
def Qoe:=zP 1425 Qod
def Qof:=zM 201327360 272 Qjl j_8
def Qog:=zP 1425 Qof
def Qoh:=zM 436209306 1171 Qjm QcC
def Qoi:=zP 1425 Qoh
def QaG:=zB ⟨503318430,1425,8,402654470,100663960,u_q,u_9,141601,[(u_m,7),(201327360,4),(436209306,6)]⟩ (E Qoe (E Qog (E Qoi a3)))
def Qoj:=zP 857 j_4
def Qok:=zM 47994372096 792 (V 32772306069) j_4
def Qol:=zP 857 Qok
def Qbn:=zB ⟨u_S,849,6,4445962245,44627394600,QZ,0,0,[]⟩ a3
def Qom:=zP 857 Qbn
def Qon:=zM u_P 296 Qjn j_6
def Qoo:=zP 857 Qon
def Qop:=zM 44711280681 593 Qjo j_d
def Qoq:=zP 857 Qop
def Qhb:=zB ⟨u_G,857,9,4456710149,44628443176,QJ,u_j,630597794,[(u_D,7),(47994372096,7),(u_S,7),(u_P,4),(44711280681,4)]⟩ (E Qoj (E Qol (E Qom (E Qoo (E Qoq a3)))))
def Qor:=zM 10119590 397 (V 37773670408) j_i
def Qos:=zP 1421 Qor
def Qot:=zM 14159286 1417 Qjp j_i
def Qou:=zP 1421 Qot
def Qov:=zM 9439488 264 (V 9222152) j_8
def Qow:=zP 1421 Qov
def Qox:=zM u_o 1157 Qjq Qbl
def Qoy:=zP 1421 Qox
def Qhc:=zB ⟨14380470,1421,9,13321478,1058992,QS,u_l,9328737,[(10119590,8),(14159286,8),(9439488,4),(u_o,6)]⟩ (E Qos (E Qou (E Qow (E Qoy a3))))
def Qoz:=zP 1859 QaE
def QoA:=zB ⟨1023414141,1859,9,419431685,603982456,QbA,32,32,[(u_w,9)]⟩ (E Qoz a3)
def QoB:=zP 399 QgH
def QcH:=zB ⟨647653798,399,9,9060614,638593184,QbA,32,32,[(647651366,9)]⟩ (E QoB a3)
def QoC:=zP 1363 QgT
def QoD:=zP 1363 QgV
def QoE:=zM 872631604 1299 (V 37673248900) Qau
def QoF:=zP 1363 QoE
def QcI:=zP 1091 QgP
def QoG:=zM 203889 1091 (V 24987108492) QcI
def QoH:=zP 1363 QoG
def QoI:=zM 620910912 338 Qjr QcI
def QoJ:=zP 1363 QoI
def QoK:=zM 872628276 1297 Qjs QcI
def QoL:=zP 1363 QoK
def QoM:=zB ⟨889412981,1363,9,285431045,603981936,QS,QG,38177478753,[(u_x,8),(822287473,8),(872631604,8),(203889,6),(620910912,6),(872628276,6)]⟩ (E QoC (E QoD (E QoF (E QoH (E QoJ (E QoL a3))))))
abbrev QoN:List (Qg (Qe 6) QA):=[Qa 2405181829155 2336462344195 h9 QA (V 425962095616983948) Qi,Qa 2611350077478 2473910075398 h9 QA (V 0x5e95254e60814693a6365) Qi,Qa 2611340118438 2199023255814 h9 QA (V 0x7296656a688b7c7808105) QL,Qa 2611350235520 137448014080 h9 QA (V 0x2691cb2972110e605111408e6e564b71368d) QaG,Qa 2611350233126 9060358 h9 QA (V 0x76968571161716508110d0132e620128e194) QaE,Qa 2611340271654 2336462356486 h9 QA (V 25389327589) Qi,Qa 3093143224365 275039649797 h9 QA (V 156785222240294) Qhb,Qa 3161108176942 824644911110 h9 QA (V 0x2e91e52a722610340f595) Qhc,Qa 3769739993088 1516392103936 h9 QA (V 0x6a92253a60a865d1dd36905c7632df4601626201a9326010) Qbm,Qa 3573426425088 2473913746688 h9 QA (V 0x5e95284e614b08a048469396368) Qi,Qa 4261647748992 962475328768 h9 QA (V 0x7696a86e572762614b08a0c71090082e92272592a51a8) QoA,Qa 4192911494976 344016815360 h9 QA (V 0x7692e71684645e66671c904a3464c86a921b09c398529) QcH,Qa 3643021462901 3642417480965 h9 QA (V 77602143486886) QoM,Qa 3710866120758 1374402854918 h9 QA (V 51204149903910) Qhc]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QoO:N a9 (B 2047) 14 (B 2047):=Qf 2047 6 QA (Qd QA) QoN (by decide +kernel) (by decide +kernel)
abbrev QbN:List Nat:=[63,4032,QU,QV,u_e,QR,u_f,QW,QX,QG]
def QoP:=zB ⟨212211,1222,7,201731,10480,u_q,0,0,[]⟩ a3
def QoQ:=zM 15267323918 405 Qjt QoP
def QoR:=Qb (t:=u_c) (m:=7604061) (p:=1486) (V 0x5608a0c43543883ca6526866c07d5809844) QoQ (by decide +kernel)
def QoS:=zM 15036112910 397 Qju j_i
def QoT:=Qb (t:=u_c) (m:=7866270) (p:=1486) (V 0x5608a0c43543883ca5075567d6809844) QoS (by decide +kernel)
def QoU:=zB ⟨704817834,662,7,134381570,570436264,u_H,0,0,[]⟩ a3
def QoV:=zM 50163875886 2449 Qjv QoU
def QoW:=Qb (t:=u_c) (m:=6657625) (p:=1486) (V 0x5608a0c41506526866c074c7d58098448cf) QoV (by decide +kernel)
def QoX:=zM u_K 401 Qjw j_4
def QoY:=zP 2457 QoX
def QoZ:=zM 23997186048 1432 (V 32789087382) j_2
def QaU:=zP 408 QoZ
def Qpa:=zP 2457 QaU
def Qpb:=zM u_T 2328 (V 33879872727) QaU
def Qpc:=zP 2457 Qpb
def Qpd:=zM 21480079360 264 (V 9315798) j_8
def Qpe:=zP 2457 Qpd
def QbO:=zB ⟨58902183990,2457,9,4576509958,54325674032,Qat,u_l,9840802,[(u_K,7),(23997186048,7),(u_T,7),(21480079360,4)]⟩ (E QoY (E Qpa (E Qpc (E Qpe a3))))
def Qpf:=zM 50175934510 2457 Qjx QbO
def Qpg:=Qb (t:=u_c) (m:=7190235) (p:=1486) (V 0x5608a0c41505075565cd6526866c074c7d68098448cf) Qpf (by decide +kernel)
def Qph:=zM 12888047616 264 (V 9311701) j_8
def Qpi:=Qb (t:=u_c) (m:=650) (p:=1486) (V 88464540342339) Qph (by decide +kernel)
def Qpj:=zM 13086228480 272 (V 38140753178) j_8
def Qpk:=Qb (t:=u_c) (m:=585) (p:=1486) (V 114790525605955) Qpj (by decide +kernel)
def Qpl:=zM u_m 643 Qjy QaU
def Qpm:=zP 647 Qpl
def Qhd:=zM u_B 513 Qjz j_8
def Qpn:=zP 647 Qhd
def Qpo:=zM 38664290304 300 QjA QC
def Qpp:=zP 268 Qpo
def Qpq:=zM 201376512 518 QjB Qpp
def Qpr:=zP 647 Qpq
def Qav:=zB ⟨234939278,647,8,134267142,100672136,u_q,u_9,145697,[(u_m,7),(u_B,4),(201376512,5)]⟩ (E Qpm (E Qpn (E Qpr a3)))
def Qps:=zM 15270993920 412 QjC Qav
def Qpt:=Qb (t:=u_c) (m:=3933135) (p:=1486) (V 0x3543883c25075416526866c07c1809843) Qps (by decide +kernel)
def Qpu:=zB ⟨973082298,1667,6,402654210,570428088,u_H,0,0,[]⟩ a3
def Qpv:=zM 45801971754 2197 QjD Qpu
def Qpw:=Qb (t:=u_c) (m:=7720989) (p:=1486) (V 0x560c41503543c244e6526c074c7d58448c2) Qpv (by decide +kernel)
def Qpx:=zM 47994372096 2840 QjE j_2
def Qpy:=Qb (t:=u_c) (m:=45771) (p:=1486) (V 0x5075415cd6866c074c8098438cf) Qpx (by decide +kernel)
def QcJ:=Qk Ql (E QoR (E QoT (E QoW (E Qpg (E Qpi (E Qpk (E Qpt (E Qpw (E Qpy a3))))))))) Qkx
abbrev Qpz:List (Qg (Qe 0) QbN):=[Qa 58902405174 4576722950 u_c QbN (V 0xe201c0900563e340531d39135755f49951726028519a2111d7) QcJ]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QpA:N a9 (B 3039) 14 (B 3039):=Qf 3039 0 QbN (Qd QbN) Qpz (by decide +kernel) (by decide +kernel)
def QpB:=zM 3727374 649 QjG Qi
def QpC:=zP 651 QpB
def QpD:=zM 10119552 2438 Qdq QK
def QpE:=zP 390 QpD
def QpF:=zM 3728256 650 Qdr QpE
def QpG:=zP 651 QpF
def QpH:=zM 1597440 136 (V 17415880787) QaT
def QpI:=zP 651 QpH
def QpJ:=zM 57358 641 Qds QE
def QpK:=zP 651 QpJ
def QpL:=zM 3194892 521 Qdt QE
def QpM:=zP 651 QpL
def QpN:=zM 3195648 522 Qdu QE
def QpO:=zP 651 QpN
def QM:=zB ⟨3728270,651,9,2670854,1057416,QZ,QG,39268276385,[(3727374,8),(3728256,7),(1597440,4),(57358,5),(3194892,5),(3195648,5)]⟩ (E QpC (E QpG (E QpI (E QpK (E QpM (E QpO a3))))))
def QpP:=zM 486541149 835 Qdv QM
def QpQ:=zP 3055 QpP
def Qhe:=zR QpQ
def QpR:=zM 7604061 835 Qdw QM
def QpS:=zP 3063 QpR
def Qhf:=zR QpS
def QpT:=zM 374956054 409 Qdx QM
def QpU:=zP 3067 QpT
def Qhg:=zR QpU
def QpV:=zM 374867350 409 Qdy QM
def QpW:=zP 3069 QpV
def Qhh:=zR QpW
def Qz:=zB ⟨79059,198,7,70659,8400,u_k,0,0,[]⟩ a3
def QpX:=zM 1864128 198 Qdz Qz
def QpY:=zP 3287 QpX
def QpZ:=zM 9963942 2179 QdA Qz
def Qqa:=zP 3287 QpZ
def Qqb:=zM 10119552 2182 QdB Qz
def Qqc:=zP 3287 Qqb
def Qqd:=zM 13634868 3075 QdC Qz
def Qqe:=zP 3287 Qqd
def Qqf:=zM 920125494 3217 QdD Qav
def Qqg:=zP 3287 Qqf
def Qqh:=zM u_F 2130 QdE QaU
def Qqi:=zP 3287 Qqh
def Qhi:=zB ⟨937393655,3287,12,298800391,638593264,QdF,QG,40325237028,[(1864128,8),(9963942,8),(10119552,8),(13634868,8),(920125494,9),(u_F,7)]⟩ (E QpY (E Qqa (E Qqc (E Qqe (E Qqg (E Qqi a3))))))
def Qqj:=zM 937393655 2526 QdG Qhi
def Qqk:=zP 3070 Qqj
def Qhj:=zR Qqk
abbrev QN:List Nat:=[63,4032,QU,QV,u_e,u_a,69810262081,139620524162,279241048324,QX,1134416758816]
def Qql:=zM u_U 104 QdH QE
def Qqm:=zP 2168 Qql
def Qqn:=zM 38664290304 2088 QdI QE
def Qqo:=zP 2168 Qqn
def Qqp:=zM 5452615680 112 QdJ QE
def Qqq:=zP 2168 Qqp
def QaH:=zB ⟨40359055360,2168,8,4320546816,36038508544,QZ,u_9,145635,[(u_U,5),(38664290304,5),(5452615680,5)]⟩ (E Qqm (E Qqo (E Qqq a3)))
def Qab:=Qk QbC a3 Qky
abbrev Qqr:List (Qg (Qe 5) QN):=[Qa 915901775893 554050781189 h9 QN (V 18126852135745502) QL,Qa 893353198933 618475291909 h9 QN (V 0x4014434638844a4e45265e7) Qi,Qa 962078441494 824638439430 h9 QN (V 0x421443543934564e65255e7) Qi,Qa 915907282240 73018901760 h9 QN (V 0x600880e61141e220a26729665e6866e4712) QaG,Qa 986064093206 966636077062 h9 QN (V 0x3263a74654825045c16206a275f7a281c8d9) QaH,Qa 962441774464 412585297152 h9 QN (V 0x2606512719a1d929c30835941c) Qz,Qa 1786706398386 1099511628802 u_g QN (V 0xe51281672412a72e83c7428467) Qab,Qa 2062504427574 275159449606 h9 QN (V 138917068830952) QbO,Qa 986064093184 142002356224 u_g QN (V 0xe612516726029f2e23da41945c) Qab,Qa 1031178028503 285213959 h9 QN (V 0x1809810616419a2182982e661c7677998018878e5) QcB]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qqs:N a9 (B 3071) 14 (B 3071):=Qf 3071 5 QN (Qd QN) Qqr (by decide +kernel) (by decide +kernel)
abbrev QbP:List Nat:=[63,4032,QU,QV,u_e,QR,u_f,QW,QY,QG]
abbrev Qqt:List (Qg (Qe 0) QbP):=[Qa 50176122926 4440375302 u_c QbP (V 0xe112101b08f0553e340531d39135755f59f4995172602a319a2111d7) QcJ]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qqu:N a9 (B 3551) 14 (B 3551):=Qf 3551 0 QbP (Qd QbP) Qqt (by decide +kernel) (by decide +kernel)
def Qqv:=zM u_N 417 (V 30526804227) QL
def Qqw:=zP 2477 Qqv
def Qqx:=zM u_r 397 QdL QaF
def Qqy:=zP 2477 Qqx
def Qqz:=zM 50176122880 2476 QdM QcG
def QqA:=zP 2477 Qqz
def QqB:=zM 13086228480 288 QdN QaT
def QqC:=zP 2477 QqB
def QqD:=zM 9584676 269 QdO QC
def Qhk:=zP 261 QqD
def QqE:=zM 170393610 137 QdP Qhk
def QqF:=zP 2477 QqE
def QqG:=zM 201375756 261 QdQ Qhk
def QqH:=zP 2477 QqG
def QqI:=zM 738197548 2305 (V 25150465283) QcD
def QqJ:=zP 2477 QqI
def QqK:=zM 10905190410 161 QdR QcD
def QqL:=zP 2477 QqK
def QqM:=zB QaA (E Qqw (E Qqy (E QqA (E QqC (E QqF (E QqH (E QqJ (E QqL a3)))))))) QkA
def QqN:=zM 784001966 2447 QdU QqM
def QqO:=zP 3567 QqN
def Qhl:=zR QqO
def QqP:=zM u_r 405 QdV QM
def QqQ:=zP 3575 QqP
def Qhm:=zR QqQ
def QqR:=zM u_r 409 QdW QM
def QqS:=zP 3579 QqR
def Qhn:=zR QqS
abbrev QbQ:List Nat:=[63,QU,QV,u_e,u_a,QR,u_f,QW,QY,QG]
abbrev QqT:List (Qg (Qe 0) QbQ):=[Qa 784001966 145408262 u_c QbQ (V (Nat.lor (Nat.shiftLeft 0xc910901b08f0553cb40531d39135754758749951 64) 8234876661907132887)) QcJ]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QqU:N a9 (B 3581) 14 (B 3581):=Qf 3581 0 QbQ (Qd QbQ) QqT (by decide +kernel) (by decide +kernel)
def QqV:=zM u_s 579 QdX Qz
def QqW:=zP 1739 QqV
def QqX:=zM u_A 1539 QdY Qz
def QqY:=zP 1739 QqX
def QqZ:=zM 119275968 202 QdZ j_4
def Qra:=zP 1739 QqZ
def Qrb:=zM 238551936 650 Qea j_4
def Qrc:=zP 1739 Qrb
def Qrd:=zP 1739 Qhd
def Qre:=zM 201327360 514 Qeb j_8
def Qrf:=zP 1739 Qre
def Qrg:=zM 335544340 1025 Qec j_8
def Qrh:=zP 1739 Qrg
def Qho:=zB QaB (E QqW (E QqY (E Qra (E Qrc (E Qrd (E Qrf (E Qrh a3))))))) QkC
def Qri:=zM 511305630 1438 Qef Qho
def Qrj:=zP 3582 Qri
def Qhp:=zR Qrj
abbrev QP:List Nat:=[63,4032,QU,QV,u_e,u_a,QR,70901047426,141802094852,QY,584660944928]
abbrev Qrk:List (Qg (Qe 4) QP):=[Qa 481040007182 412319481862 h9 QP (V 0x421433543934554e55245e6) Qi,Qa 481271275520 206292697088 h9 QP (V 0x2506412619a1d929b30e40f) Qz,Qa 481036338062 274877907206 h9 QP (V 0x1036646a57267c7808889) QL,Qa 481271219072 68853694720 u_g QP (V 0xe51241662482872c83da41945b) Qab,Qa 481036394510 343597432838 h9 QP (V 90992236070852070) Qi,Qa 481040065422 2670854 h9 QP (V 0x1432c944f5d56646a5766) QcH,Qa 481271219086 481170555142 h9 QP (V 0x3253a64644825035c160868974778981b8d9) QaH,Qa 894057840682 549890031618 u_g QP (V 0xe41271662412a62e43d941d45b) Qab,Qa 1031575961646 137584181254 h9 QP (V 0x10359571b7e48258a68e7) QbO]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qrl:N a9 (B 3583) 14 (B 3583):=Qf 3583 4 QP (Qd QP) Qrk (by decide +kernel) (by decide +kernel)
def Qrm:=zM u_D 2136 Qeg QL
def Qrn:=zP 3163 Qrm
def Qro:=zM u_T 3096 Qeh QL
def Qrp:=zP 3163 Qro
def Qrq:=zM 22554084693 1099 Qei QaF
def Qrr:=zP 3163 Qrq
def Qrs:=zM 22900901205 1107 Qej QaF
def Qrt:=zP 3163 Qrs
def Qru:=zB ⟨57811406197,3163,11,4593026309,53218379888,Qah,u_l,9054435,[(u_D,8),(u_T,8),(22554084693,9),(22900901205,9)]⟩ (E Qrn (E Qrp (E Qrr (E Qrt a3))))
def Qrv:=zP 3807 Qru
def Qhq:=zR Qrv
def Qrw:=zP 3823 Qho
def Qhr:=zR Qrw
def Qrx:=zP 3831 Qhi
def Qhs:=zR Qrx
def Qry:=zP 3835 QM
def Qht:=zR Qry
def Qrz:=zM 22554084693 1129 Qek QM
def QrA:=zP 3837 Qrz
def Qhu:=zR QrA
def QrB:=zM 3728270 654 Qel QM
def QrC:=zP 3838 QrB
def Qhv:=zR QrC
def QrD:=zM 3408717 587 Qem QK
def QrE:=zP 2651 QrD
def QrF:=zM 9701733 2123 Qen QK
def QrG:=zP 2651 QrF
def QrH:=zM u_s 595 (V 29131547011) QK
def QrI:=zP 2651 QrH
def QrJ:=zM u_F 2138 Qeo j_2
def QrK:=zP 2651 QrJ
def QrL:=zM 749731884 2585 Qep j_2
def QrM:=zP 2651 QrL
def QaV:=zB ⟨766774125,2651,9,161743109,605031016,QJ,u_j,579479714,[(3408717,7),(9701733,7),(u_s,7),(u_F,7),(749731884,7)]⟩ (E QrE (E QrG (E QrI (E QrK (E QrM a3)))))
def QrN:=zP 3707 QaV
def QrO:=zM 1022365500 3611 Qeq QaV
def QrP:=zP 3707 QrO
def QrQ:=zM u_G 2681 Qer QaV
def QrR:=zP 3707 QrQ
def QrS:=zM u_R 3193 Qes QaV
def QrT:=zP 3707 QrS
def QrU:=zM 57811406144 3194 Qet QaV
def QrV:=zP 3707 QrU
def QrW:=zM 65446874880 3642 Qeu QaV
def QrX:=zP 3707 QrW
def QrY:=zP 1891 QK
def Qhw:=zM u_A 1795 Qev QK
def QrZ:=zP 1891 Qhw
def Qsa:=zM 14176747533 865 (V 9129300382) QK
def Qsb:=zP 1891 Qsa
def Qsc:=zM 22900899861 1377 Qew QK
def Qsd:=zP 1891 Qsc
def Qse:=zM 22900901184 1378 Qex QK
def Qsf:=zP 1891 Qse
def Qhx:=zM 30534534912 1826 Qey QK
def Qsg:=zP 1891 Qhx
def Qhy:=zB ⟨31625054045,1891,9,4714398981,26910655064,QJ,QG,37086701730,[(u_s,7),(u_A,7),(14176747533,7),(22900899861,7),(22900901184,7),(30534534912,7)]⟩ (E QrY (E QrZ (E Qsb (E Qsd (E Qsf (E Qsg a3))))))
def Qsh:=zM 31146116957 1643 Qez Qhy
def Qsi:=zP 3707 Qsh
def Qsj:=zM 31625054045 1651 QeA Qhy
def Qsk:=zP 3707 Qsj
def Qsl:=zB ⟨66537656189,3707,12,4729341189,61808315000,Qby,u_z,151907130288290,[(766774125,10),(1022365500,10),(u_G,10),(u_R,10),(57811406144,10),(65446874880,10),(31146116957,10),(31625054045,10)]⟩ (E QrN (E QrP (E QrR (E QrT (E QrV (E QrX (E Qsi (E Qsk a3))))))))
def Qsm:=zP 3839 Qsl
def Qhz:=zR Qsm
abbrev QbR:List Nat:=[63,4032,QU,QV,u_e,QR,QW,QX,QY,QG]
abbrev Qsn:List (Qg (Qe 0) QbR):=[Qa 42540625959 4321071111 u_b QbR (V 0x55f3d90cd6c125352339d09168521749e31801819e4e034505d6511e3) j_Z]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qso:N a9 (B 3935) 14 (B 3935):=Qf 3935 0 QbR (Qd QbR) Qsn (by decide +kernel) (by decide +kernel)
abbrev QbS:List Nat:=[63,4032,QU,QV,u_a,QR,QW,QX,QY,QG]
abbrev Qsp:List (Qg (Qe 0) QbS):=[Qa 922975735 285431047 u_b QbS (V 0x5593dd0da6d825c50738b08868620a48d31100b6111904c134504a64b1c4) j_Z]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qsq:N a9 (B 3951) 14 (B 3951):=Qf 3951 0 QbS (Qd QbS) Qsp (by decide +kernel) (by decide +kernel)
def Qsr:=zM 7866270 1795 QeB QM
def Qss:=zP 3959 Qsr
def QhA:=zR Qss
def Qst:=zM 119304640 412 QeC Qav
def Qsu:=zP 2461 Qst
def Qsv:=zM 630458725 2329 QeD Qav
def Qsw:=zP 2461 Qsv
def Qsx:=zB ⟨40812306432,396,5,4304027648,36508278784,u_k,0,0,[]⟩ a3
def Qsy:=zM 369188886 1297 QeE Qsx
def Qsz:=zP 1363 Qsy
def QsA:=zM 117469632 338 QeF QaS
def QsB:=zP 1363 QsA
def QsC:=zB ⟨385971671,1363,8,285299975,100671696,QS,2080,2210,[(369188886,6),(117469632,6)]⟩ (E Qsz (E QsB a3))
def QsD:=zM u_t 2445 QeG QsC
def QsE:=zP 2461 QsD
def QsF:=zM u_h 2453 QeH Qbm
def QsG:=zP 2461 QsF
def QsH:=zM 145635 2181 QeI QaS
def QsI:=zP 2461 QsH
def QsJ:=zM 587348195 2197 QeJ QaL
def QsK:=zP 2461 QsJ
def QsL:=zM u_u 266 QeK j_6
def QsM:=zP 2461 QsL
def QcK:=zB ⟨u_J,2461,11,26104071,638593248,QaK,u_p,2718270105762,[(119304640,9),(630458725,9),(u_t,9),(u_h,10),(145635,6),(587348195,8),(u_u,4)]⟩ (E Qsu (E Qsw (E QsE (E QsG (E QsI (E QsK (E QsM a3)))))))
def QsN:=zM 922975735 3411 QeL QcK
def QsO:=zP 3963 QsN
def QhB:=zR QsO
abbrev QbT:List Nat:=[63,QU,QV,u_e,u_a,QR,QW,QX,QY,QG]
abbrev QsP:List (Qg (Qe 0) QbT):=[Qa u_J 26104071 u_b QbT (V 0x5473d90cd6c125350b39d0916852174863180184d734505d6511cb) j_Z]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QsQ:N a9 (B 3965) 14 (B 3965):=Qf 3965 0 QbT (Qd QbT) QsP (by decide +kernel) (by decide +kernel)
def QsR:=zM 5768598 1161 QeM Qi
def QsS:=zP 1241 QsR
def QsT:=zM 352322901 1105 QeN Qi
def QsU:=zP 1241 QsT
def QsV:=zM 119275968 216 QeO QL
def QsW:=zP 1241 QsV
def QsX:=zB ⟨391906775,1241,10,290194695,101712080,QS,u_9,141474,[(5768598,8),(352322901,8),(119275968,8)]⟩ (E QsS (E QsU (E QsW a3)))
def QsY:=zM 7989150 1806 QeP QsX
def QsZ:=zP 3966 QsY
def QhC:=zR QsZ
abbrev QI:List Nat:=[63,4032,QU,QV,u_e,u_a,QR,141802094852,283604189704,567208379408,1134416758816]
def Qta:=zM 839065650 3220 QeQ j_2
def Qtb:=zP 3734 Qta
def Qtc:=zM u_o 3206 QeR j_2
def Qtd:=zP 3734 Qtc
def Qte:=zM 704815146 2708 QeS j_2
def Qtf:=zP 3734 Qte
def Qtg:=zM 436209306 1682 QeT j_2
def Qth:=zP 3734 Qtg
def Qti:=zM 108186 1670 QeU j_2
def Qtj:=zP 3734 Qti
def Qtk:=zM 40970 644 (V 5423501391) j_6
def Qtl:=zP 3734 Qtk
def Qac:=zB ⟨973319866,3734,9,402883586,570436280,Qat,QG,40307927202,[(839065650,7),(u_o,7),(704815146,7),(436209306,7),(108186,7),(40970,4)]⟩ (E Qtb (E Qtd (E Qtf (E Qth (E Qtj (E Qtl a3))))))
def Qtm:=zP 2710 Qac
def Qtn:=zP 3222 Qac
abbrev Qto:List (Qg (Qe 5) QI):=[Qa 481040064512 206161100800 h9 QI (V 0x4e08f14d3543954534e55265e4) Qi,Qa 481036395392 68719526144 h9 QI (V 0x4f08e10d6666a57247c9808887) QL,Qa 893353199258 274877907970 u_g QI (V 0xe712616424a2c73e6427441) Qab,Qa 779542331414 554055499782 h9 QI (V 0x600e51141df2202642936626946e7716) QaG,Qa 481036394510 343597432838 h9 QI (V 0x4f08e14d34344f4e65255e4) Qi,Qa 481274888206 137575792646 h9 QI (V 0x5b0950e61261d921326429b65a6946e5715) QaG,Qa 755920012672 206163150080 h9 QI (V 0x4808a1473543964534e55275e4) Qi,Qa 1030800017310 6817030 h9 QI (V (Nat.lor (Nat.shiftLeft 0xa0961671872132812e461369471 64) 7450493753145964774)) QbM,Qa 893353305754 893353296898 h9 QI (V 0x3273a446649050d5cf60a6877497848018c3) QaH,Qa 1993837907642 1924548002818 h9 QI (V 0xd912414725d2a83643dc427468726) Qtm,Qa 1992865066682 824633951234 h9 QI (V 0xe410d1472682913e76646e6727768) Qtn]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qtp:N a9 (B 3967) 14 (B 3967):=Qf 3967 5 QI (Qd QI) Qto (by decide +kernel) (by decide +kernel)
def Qtq:=zM 42540625959 2461 Qcm QcK
def Qtr:=zP 3999 Qtq
def QhD:=zR Qtr
def Qts:=zM 486541149 1795 QeV QM
def Qtt:=zP 4015 Qts
def QhE:=zR Qtt
def Qtu:=zM 7604061 1795 QeW QM
def Qtv:=zP 4023 Qtu
def QhF:=zR Qtv
abbrev QbU:List Nat:=[63,4032,QV,u_e,u_a,u_f,QW,QX,QY,QG]
def QbV:=zB ⟨5592405,331,7,4543749,1048656,134217727,0,0,[]⟩ a3
def Qtw:=zM 5592405 1291 QeX QbV
def Qtx:=zP 1323 Qtw
def Qty:=zM 22554170688 1322 QeY QcE
def Qtz:=zP 1323 Qty
def QtA:=zM 70737 1027 QeZ QE
def QtB:=zP 1323 QtA
def QhG:=zM u_U 296 Qfa QE
def QtC:=zP 1323 QhG
def QcL:=zB ⟨22554170709,1323,9,4299511045,18254659664,1125899906842623,u_l,9586785,[(5592405,8),(22554170688,8),(70737,5),(u_U,5)]⟩ (E Qtx (E Qtz (E QtB (E QtC a3))))
def QtD:=zP 1451 QcL
def QtE:=zB ⟨24702186967,1451,10,4300035335,20402151632,Qbh,32,32,[(22554170709,10)]⟩ (E QtD a3)
def QtF:=Qb (t:=u_d) (m:=1056444350) (p:=2013) (V 0x805a1141871d921a29330b35d3854174934dc7897db803895) QtE (by decide +kernel)
def QtG:=zM u_y 278 Qfb QC
def QtH:=zP 2323 QtG
def Qaw:=zB ⟨5059776,198,4,5051392,8384,262143,0,0,[]⟩ a3
def QtI:=zM 620908581 2321 Qfc Qaw
def QtJ:=zP 2323 QtI
def Qbo:=zB ⟨u_x,2323,7,16929029,603981920,QZ,2080,2210,[(u_y,5),(620908581,5)]⟩ (E QtH (E QtJ a3))
def QtK:=zM 872631604 3091 Qfd Qbo
def QtL:=zP 3155 QtK
def QtM:=zM u_x 2131 Qfe Qbo
def QtN:=zP 3155 QtM
def QtO:=zM 335626260 1041 Qff QE
def QtP:=zP 3155 QtO
def QtQ:=zM u_y 82 Qfg QE
def QtR:=zP 3155 QtQ
def QtS:=zM 352408917 1107 Qfh QbV
def QtT:=zP 3155 QtS
def QhH:=zB ⟨889412981,3155,9,285431045,603981936,QS,u_j,563234913,[(872631604,8),(u_x,8),(335626260,5),(u_y,5),(352408917,8)]⟩ (E QtL (E QtN (E QtP (E QtR (E QtT a3)))))
def QtU:=zM 889412981 3347 Qfi QhH
def QtV:=Qb (t:=u_d) (m:=u_t) (p:=2013) (V 0x811414e1872012932cd30d41760768171274d) QtU (by decide +kernel)
def QcM:=zB ⟨10119552,394,6,9060608,1058944,u_k,0,0,[]⟩ a3
def QtW:=zM 1864128 394 (V 18457847250) QcM
def QtX:=zP 2458 QtW
def QcN:=zB ⟨6923930,647,7,6915074,8856,QZ,0,0,[]⟩ a3
def QtY:=zM 630610240 2330 Qfj QcN
def QtZ:=zP 2458 QtY
def Qua:=zM 664694784 2456 Qfk Qbo
def Qub:=zP 2458 Qua
def Quc:=zM u_y 274 Qfl QE
def Qud:=zP 2458 Quc
def QcO:=zB ⟨664697280,2458,9,26104064,638593216,QJ,u_l,9574498,[(1864128,7),(630610240,8),(664694784,8),(u_y,5)]⟩ (E QtX (E QtZ (E Qub (E Qud a3))))
def Que:=zM u_I 3219 Qfm QcO
def Quf:=Qb (t:=u_d) (m:=664697280) (p:=2013) (V 0x805a11414e1871d92932cd30d35d417619712) Que (by decide +kernel)
def Qug:=zM 42540625920 2488 Qcm QcO
def Quh:=Qb (t:=u_d) (m:=956538489) (p:=2013) (V 0x30b35d38548a4dc5045d060664668074b7897db8038cf) Qug (by decide +kernel)
def Qui:=zM 22900987221 1331 (V 19735889178) QcL
def Quj:=Qb (t:=u_d) (m:=12323823) (p:=2013) (V (Nat.lor (Nat.shiftLeft 0x811418720129330b38541760 64) 8539230783095715989)) Qui (by decide +kernel)
def Quk:=zM 162279 2246 Qfn Qbo
def Qul:=zP 2262 Quk
def Qum:=zM 155686 2180 (V 24734078158) QE
def Qun:=zP 2262 Qum
def Quo:=zM 83886405 82 Qfo QE
def Qup:=zP 2262 Quo
def Quq:=zM 117469639 214 Qfp Qbo
def Qur:=zP 2262 Quq
def Qus:=zB ⟨u_h,2262,9,16929031,637544672,QJ,u_l,8800545,[(162279,8),(155686,5),(83886405,5),(117469639,8)]⟩ (E Qul (E Qun (E Qup (E Qur a3))))
def Qut:=zM u_v 2481 Qfq Qus
def Quu:=Qb (t:=u_d) (m:=755161965) (p:=2013) (V 0x805a14e30b35d60664668874b7897db8038cf) Qut (by decide +kernel)
def Quv:=zM 40359055360 2360 Qfr QcN
def Quw:=Qb (t:=u_d) (m:=237177) (p:=2013) (V 0x30b38548a5045d060668074b7898038cf) Quv (by decide +kernel)
def Qux:=zM 143395 2177 (V 24898753728) QE
def Quy:=Qb (t:=u_d) (m:=604129536) (p:=2013) (V 2257990173373277) Qux (by decide +kernel)
def Quz:=Qb (t:=u_d) (m:=3640) (p:=2013) (V 0x30b38548a504789803) QhG (by decide +kernel)
def QuA:=zM 7518056448 424 Qfs QcM
def QuB:=Qb (t:=u_d) (m:=939527736) (p:=2013) (V 0x30b35d38548a4dc5047897db803) QuA (by decide +kernel)
def QuC:=zM 596377635 2193 Qft Qaw
def QuD:=zP 2709 QuC
def QuE:=zM 596520960 2196 Qfu Qaw
def QuF:=zP 2709 QuE
def QuG:=zM 698613801 2577 Qfv Qaw
def QuH:=zP 2709 QuG
def QhI:=zB ⟨732868651,2709,7,162435075,570433576,Qbi,u_9,141474,[(596377635,5),(596520960,5),(698613801,5)]⟩ (E QuD (E QuF (E QuH a3)))
def QuI:=zM 903303221 3353 Qfw QhI
def QuJ:=Qb (t:=u_d) (m:=14114165) (p:=2013) (V 0x811414e30b41748a60668870a74b) QuI (by decide +kernel)
def QuK:=Qk QaC (E QtF (E QtV (E Quf (E Quh (E Quj (E Quu (E Quw (E Quy (E Quz (E QuB (E QuJ a3))))))))))) QkE
abbrev QuL:List (Qg (Qe 0) QbU):=[Qa 59993193975 4593767687 u_d QbU (V 0x2cc25e1c619820029274d6df6586817133e334c3854175624d25040e0040) QuK]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QuM:N a9 (B 4027) 14 (B 4027):=Qf 4027 0 QbU (Qd QbU) QuL (by decide +kernel) (by decide +kernel)
def QuN:=zP 4029 QcK
def QhJ:=zR QuN
def QuO:=zM 385877463 1426 QfB QM
def QuP:=zP 4030 QuO
def QhK:=zR QuP
abbrev Qad:List Nat:=[63,4032,QU,QV,u_e,u_a,u_f,141802094852,QX,292330472464,584660944928]
abbrev QuQ:List (Qg (Qe 4) Qad):=[Qa 481036338517 343597384965 h9 Qad (V 0x4a0881463443884404e65255e4) Qi,Qa 481041843520 206162887936 h9 Qad (V 0x4808a1463543964524e55265e4) Qi,Qa 503584916800 73014445312 h9 Qad (V 0x4a0881066666a57247e289e) QL,Qa 503590421845 485335762181 h9 Qad (V 13492704294) QcL,Qa 756535001125 687211544581 h9 Qad (V 0x2506712419a1dd298302345425) Qz,Qa 756544700453 137464381445 h9 Qad (V 0x570920d41dd21825a3453803d26676a46e5) Qav,Qa 481041843541 4457733 h9 Qad (V 0x208811416519420a2962e6616694712764) QaE,Qa 503590420501 279177330693 h9 Qad (V 0x600e51141de2002642926626946e6716) QaG]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QuR:N a9 (B 4031) 14 (B 4031):=Qf 4031 4 Qad (Qd Qad) QuQ (by decide +kernel) (by decide +kernel)
abbrev Qq:List Nat:=[u_L,u_M,274878164992,549772328960,u_V,QR,u_f,QW,QX,QY,QG]
def QuS:=zM u_Q 2133 QfC j_a
def QuT:=zP 2645 QuS
def QaW:=zB ⟨46892494891,2645,8,151162883,46741332008,Qat,32,33,[(u_Q,7)]⟩ (E QuT a3)
def QuU:=zM 721599211 2645 QfD QaW
def QuV:=zP 2901 QuU
def QhL:=zM u_m 899 QfE j_2
def QuW:=zP 903 QhL
def QuX:=zM 637692326 391 QfF j_a
def QuY:=zP 903 QuX
def QuZ:=zM 704815146 661 QfG QcC
def Qva:=zP 903 QuZ
def Qvb:=zB ⟨771943342,903,8,134398214,637545128,Qat,u_9,141409,[(u_m,7),(637692326,7),(704815146,6)]⟩ (E QuW (E QuY (E Qva a3)))
def Qvc:=zM 771943342 2837 QfH Qvb
def Qvd:=zP 2901 Qvc
def Qve:=zM u_h 2389 QfI j_m
def Qvf:=zP 2901 Qve
def Qvg:=zM u_m 785 QfJ Qbl
def Qvh:=zP 2901 Qvg
def Qvi:=zM 771943296 2836 QfK j_a
def Qvj:=zP 2901 Qvi
def QhM:=zB ⟨788724719,2901,10,151179527,637545192,Qah,u_j,596777057,[(721599211,9),(771943342,9),(u_h,9),(u_m,6),(771943296,7)]⟩ (E QuV (E Qvd (E Qvf (E Qvh (E Qvj a3)))))
def Qvk:=Qb (t:=u_n) (m:=16357786575) (p:=1782) (V 0x7c265a3600488c075845e1468433c30c978861a302007) QaW (by decide +kernel)
def Qvl:=Qb (t:=u_n) (m:=251720655) (p:=1782) (V 0x7c265a34e0488c075844c1468430c978861a30e007) QaW (by decide +kernel)
def Qvm:=Qb (t:=u_n) (m:=30064887580) (p:=1782) (V 0x8c284e7a08081440d002208a7506cf60e689) Qbn (by decide +kernel)
def Qvn:=zM 25081939392 1362 QfL Qbn
def Qvo:=zP 3414 Qvn
def Qvp:=zM 42530402304 2388 QfM j_a
def Qvq:=zP 3414 Qvp
def Qvr:=zM 58888249344 3348 QfN j_a
def Qvs:=zP 3414 Qvr
def Qvt:=zB ⟨u_O,3158,6,285414400,55331268800,QS,0,0,[]⟩ a3
def Qvu:=zP 3414 Qvt
def Qvv:=zM 20401173696 1094 QfO j_d
def Qvw:=zP 3414 Qvv
def QcP:=zB ⟨59978776000,3414,9,4580398336,55398377664,QaK,u_j,629811362,[(25081939392,7),(42530402304,7),(58888249344,7),(u_O,7),(20401173696,4)]⟩ (E Qvo (E Qvq (E Qvs (E Qvu (E Qvw a3)))))
def Qvx:=Qb (t:=u_n) (m:=25082033623) (p:=1782) (V 0x7c28da78e8a08081c42dc19028864075860c70e690341440301402384) QcP (by decide +kernel)
def Qvy:=Qb (t:=u_n) (m:=218157888) (p:=1782) (V 0x7da78e80865860c6864db48f509) j_2 (by decide +kernel)
def Qvz:=Qb (t:=u_n) (m:=22548665685) (p:=1782) (V 0x8c284e7a08081440d002208a7626cc608686) Qbn (by decide +kernel)
def QvA:=Qk QaD (E Qvk (E Qvl (E Qvm (E Qvx (E Qvy (E Qvz a3)))))) QkG
abbrev QvB:List (Qg (Qe 6) Qq):=[Qa 3854835384320 1103807119360 u_g Qq (V 0x1690e71282df2532994603d441a) Qab,Qa 3851563040768 2199040819200 h9 Qq (V 0x7296686a789f7e881311e058092) QL,Qa 2822868566021 2753074298885 h9 Qq (V 0x5e95244e715e080052460380364) Qi,Qa 3578865405952 3302846648320 h9 Qq (V 0x5e95264e815e08c05846035a) Qi,Qa 4164618444800 1653571469312 h9 Qq (V 0x8a91267285a78df14d7595d305108e) QbO,Qa 4129713315840 1928440856576 h9 Qq (V 0x6a92283a60a765f1df0536e02693e60d4) Qav,Qa 3931190329357 554204135429 h9 Qq (V 156755106891239) Qhb,Qa 3930099548172 622906572804 h9 Qq (V 0x2691e82a42270e105b1210956e065a715694) QaG,Qa 2907698103552 2753078232320 h9 Qq (V 0x5e95254e716208a056460388365) Qi,Qa 3372706955269 3302846627845 h9 Qq (V 0x5e95244e815e08005846038035a) Qi,Qa 3103116533770 343600037890 h9 Qq (V 0x7696a772662415f09310d0012e121528f183) QaE,Qa 3103116533770 2542623293442 h9 Qq (V 0x5e95275a64a415f09310d0012e121528f183) QaF,Qa 3523232138321 2405466899457 h9 Qq (V 0x5e95285a54a415e0981062e221c) QaF,Qa 4199523577863 279190458375 h9 Qq (V 0x1e92e82671a422665f75f6d360168d35e4413d230038006015e0d4002) QhM,Qa 4232247136293 73040023557 h9 Qq (V 0x1e92e82671a62246636d761168535e3d23800600d4) QhM,Qa 4240973418541 4456894469 u_n Qq (V 0xa96a33a181e21e1247054038802a902861d31b79d1a30e76d73d58522540666513557d71d2) QvA,Qa 3855926165504 3852603228160 h9 Qq (V 0x3a969f51e4687595d88df327613) QaH]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QvC:N a9 (B 4063) 14 (B 4063):=Qf 4063 6 Qq (Qd Qq) QvB (by decide +kernel) (by decide +kernel)
abbrev Qae:List Nat:=[u_L,u_M,QU,QV,u_a,QR,u_f,QW,QX,QY,QG]
abbrev QvD:List (Qg (Qe 3) Qae):=[Qa 481120223557 412333637893 h9 Qae (V 0x5e65244e515a048458380346) Qi,Qa 481371882772 343865820420 h9 Qae (V 0x5e65254e415a08804845c38a344) Qi,Qa 481187332681 206309425153 h9 Qae (V 0x12606502429b1c9183418343324) Qz,Qa 481137000838 274877907206 h9 Qae (V 0x7266656a48a57c7801124048) QL,Qa 481204109962 137573171202 u_g Qae (V 0x1660e41252d924128745b3e4401) Qab,Qa 481422214615 285213959 h9 Qae (V 0x7662d915a4585dc6650483464ca6a4380504) QcH,Qa 481271219086 481170555142 h9 Qae (V 0x3a669951981b4657475c88c9324601482783) QaH,Qa 481455769177 69138908161 h9 Qae (V 0x6a621b39809c6651c934604a6e42433c00c4) Qav]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QvE:N a9 (B 4079) 14 (B 4079):=Qf 4079 3 Qae (Qd Qae) QvD (by decide +kernel) (by decide +kernel)
abbrev QD:List Nat:=[u_L,u_M,274878164992,u_V,2266668990464,QR,u_f,QW,QX,QY,QG]
def QvF:=zM 3670926 651 QfR QK
def QvG:=zP 1675 QvF
def QvH:=zM 7341852 1547 QfS QK
def QvI:=zP 1675 QvH
def QvJ:=zM 5242900 1033 QfT j_6
def QvK:=zP 1675 QvJ
def QvL:=zM 1573248 138 QfU j_6
def QvM:=zP 1675 QvL
def QvN:=zM 3145740 521 QfV j_6
def QvO:=zP 1675 QvN
def QQ:=zB ⟨7866270,1675,8,6817030,1049240,QZ,u_j,613566561,[(3670926,7),(7341852,7),(5242900,4),(1573248,4),(3145740,4)]⟩ (E QvG (E QvI (E QvK (E QvM (E QvO a3)))))
def QvP:=zM u_r 924 QfW QQ
def QvQ:=zP 988 QvP
def QvR:=zM 5768576 1410 QfX QC
def QvS:=zP 1478 QvR
def QvT:=zM 5857280 1412 QfY QC
def QvU:=zP 1478 QvT
def QvV:=zM u_u 322 QfZ j_6
def QvW:=zP 1478 QvV
def QhN:=zB ⟨6124992,1478,7,5068032,1056960,u_H,u_9,145570,[(5768576,5),(5857280,5),(u_u,4)]⟩ (E QvS (E QvU (E QvW a3)))
def QvX:=zM 251719695 980 Qga QhN
def QvY:=zP 988 QvX
def QvZ:=zM 255590415 984 Qgb QhN
def Qwa:=zP 988 QvZ
def Qwb:=zM 45067 708 Qgc QC
def Qwc:=zP 988 Qwb
def Qwd:=zM 3407885 840 Qgd QC
def Qwe:=zP 988 Qwd
def Qwf:=zM 184549387 720 Qge QC
def Qwg:=zP 988 Qwf
def Qwh:=zM 218103821 848 Qgf QC
def Qwi:=zP 988 Qwh
def Qwj:=zB ⟨255651855,988,9,153931783,101720072,Qbi,u_p,2513169422432,[(u_r,9),(251719695,8),(255590415,8),(45067,5),(3407885,5),(184549387,5),(218103821,5)]⟩ (E QvQ (E QvY (E Qwa (E Qwc (E Qwe (E Qwg (E Qwi a3)))))))
def Qwk:=zM 7722845 1615 Qgg Qwj
def Qwl:=zP 1611 Qwk
abbrev Qwm:List (Qg (Qe 6) QD):=[Qa 893354795014 824634261510 h9 QD (V 0x5e75244e616404e466) Qi,Qa 893356924942 549758484486 h9 QD (V 0x5e75954931641030012e620e28f18d) QaF,Qa 893356392460 618477436932 h9 QD (V 0x5e75264e416608e04e45538f343) Qi,Qa 1786808631680 1099512152320 u_g QD (V 0x1670e51282d424829a4533c7419) Qab,Qa 962073473216 412317650944 h9 QD (V 0x12706502629318d412) Qz,Qa u_W 1030794821894 h9 QD (V 0x3a73e54263245485a74820930c710d0012a5187) Qwl,Qa 1856380079672 69136811008 h9 QD (V 0x1650e812706425d2971e57156684573d5416367) Qac,Qa 755919488276 618479486212 h9 QD (V 0x5e75254e416508804845638a344) Qi,Qa 3184724108672 141738722560 h9 QD (V 0x1671140530162e92a01df1a276670e64d61046540835f320) QbL,Qa 2904476091456 2336466666496 h9 QD (V 0x1270690252921de416362312) Qz,Qa u_W 2670854 h9 QD (V 0x7676947156138e58088897871641030012e620e28f18d) QcB,Qa 3184724108672 279177676032 h9 QD (V 0x1671140530162e92a01df1a276570865f62046640e30e) QbL,Qa 3026879000576 2473901953024 h9 QD (V 0x1270690262931df18d41235e) Qz]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qwn:N a9 (B 4087) 14 (B 4087):=Qf 4087 6 QD (Qd QD) Qwm (by decide +kernel) (by decide +kernel)
abbrev QF:List Nat:=[u_L,u_M,549772328960,u_V,u_a,QR,u_f,QW,QX,QY,QG]
def Qwo:=zM 784001920 2458 Qgh QcO
def Qwp:=zP 3482 Qwo
def Qwq:=zB ⟨1056698240,3482,10,418104576,638593664,Qbh,32,32,[(784001920,10)]⟩ (E Qwp a3)
def Qwr:=zM 654313959 466 Qgi QaL
def Qws:=zP 474 Qwr
def Qwt:=zM 9437220 264 (V 9197570) j_8
def Qwu:=zP 474 Qwt
def Qwv:=zM 587204835 210 Qgj QbH
def Qww:=zP 474 Qwv
def Qwx:=zM 620759397 338 Qgk QaS
def Qwy:=zP 474 Qwx
def Qwz:=zM 637536678 402 Qgl QbH
def QwA:=zP 474 Qwz
def QwB:=zB ⟨664537575,474,9,25952519,638585056,QJ,u_j,613304673,[(654313959,8),(9437220,4),(587204835,5),(620759397,6),(637536678,5)]⟩ (E Qws (E Qwu (E Qww (E Qwy (E QwA a3)))))
def QwC:=zM 58902405120 3384 Qgm QwB
def QwD:=zP 3386 QwC
def QhO:=zB ⟨58902408576,3386,10,4576724224,54325684352,Qah,32,32,[(58902405120,10)]⟩ (E QwD a3)
abbrev QwE:List (Qg (Qe 5) QF):=[Qa 893354795014 824634261510 h9 QF (V 0x5309314d3543934534e75245e6) Qi,Qa 893355859978 343600037890 h9 QF (V 0x9314d34339544f4e45275e6) Qi,Qa 481036374601 206158467073 h9 QF (V 0x240651261831c928f324343424) Qz,Qa 481036378762 137438986242 u_g QF (V 0xe41251662412872cd3e4401464) Qab,Qa 893356924942 274880577542 h9 QF (V 0x20811031641942132952e748e50d58f5e6) QaF,Qa 481036441177 68719580161 h9 QF (V 0x4a0900c41c920f24434638c3c06656a66e4) Qav,Qa 1993512476710 1992873885702 h9 QF (V 0x208e11415a19a2112972dd3243a642746860168d713759) QhH,Qa u_W 2670854 h9 QF (V 0x110316418d20e28f2e661369471576778780e8898e5) QbM,Qa 1580950717976 344000136192 h9 QF (V 0x3103a644f49c5285db60a6a57497848248c3) QaH,Qa 2131155954866 1031073891330 h9 QF (V 0x1d920124d2932d93683a43e64274654dc5045675dc65d6856e5) Qwq,Qa 1924758913024 1649275977728 h9 QF (V 0x270681261941da28e31735d411) Qz,Qa 2130934389093 549781393669 h9 QF (V 0x1e42022802c536640c4e75926687187e58028868c5) QhO]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QwF:N a9 (B 4091) 14 (B 4091):=Qf 4091 5 QF (Qd QF) QwE (by decide +kernel) (by decide +kernel)
abbrev QO:List Nat:=[u_L,QU,274894422016,550812778496,u_a,QR,u_f,QW,QX,QY,QG]
abbrev QwG:List (Qg (Qe 4) QO):=[Qa 756266566997 285213957 h9 QO (V 0x216419a21829c2e7765) QaE,Qa 756384007964 69122131204 h9 QO (V 0x5b09c0e711a1c920a2656676e4) QaG,Qa 481040794705 206162887681 h9 QO (V 0x4009214634439644a4e45265e5) Qi,Qa 755998130501 687211544837 h9 QO (V 0x5808014635a3804484e75245e5) Qi,Qa 756283344278 550024250630 h9 QO (V 3827717863) QaG,Qa 755964575939 137455730691 h9 QO (V 0x580801066676a47257e7818887) QL,Qa 962174910848 549756338432 u_g QO (V 0xe61271652532992c73d441a448) Qab,Qa 1031405570340 893361586436 h9 QO (V 0x570a60d41dd22725a3453a43e664b6a56e7) Qav,Qa 756199457873 206443643905 h9 QO (V 0x4009814634439c44a4e45275e5) Qi,Qa 962191950272 962090238208 h9 QO (V 0x3263a54675065d86136877597868088c7) QaH]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QwH:N a9 (B 4093) 14 (B 4093):=Qf 4093 4 QO (Qd QO) QwG (by decide +kernel) (by decide +kernel)
abbrev QB:List Nat:=[u_M,274878164992,549772328960,u_V,u_a,QR,u_f,QW,QX,QY,QG]
def QwI:=zM 749912108 2585 Qgn QaH
def QwJ:=zP 2649 QwI
def QwK:=zB ⟨766955565,2649,9,161927173,605028392,Qbi,32,32,[(749912108,9)]⟩ (E QwJ a3)
def QwL:=zM u_v 2453 Qgo Qbm
def QwM:=zP 2965 QwL
def QwN:=zB ⟨51254587439,2965,10,4446146567,46808440872,Qah,32,32,[(u_v,10)]⟩ (E QwM a3)
abbrev QwO:List (Qg (Qe 5) QB):=[Qa 481036407889 206158500865 h9 QB (V 0x5e45264e514409004a44038c346) Qi,Qa 755919488276 618479486212 h9 QB (V 0x5e45254e714408a05644a388365) Qi,Qa 893355859978 343600037890 h9 QB (V 0x5e45274e614309504f44f3a6) Qi,Qa 481036349635 412316864515 h9 QB (V 0x1240650262a518d426) Qz,Qa 1718089154566 1649267965958 h9 QB (V 0x1240680272821da194428359313) Qz,Qa 481036437016 68719576064 h9 QB (V 0x7246656a68837c980f04a090) QL,Qa u_W 2670854 h9 QB (V 0x2e41832812028e578988780216600f10d08e767615713694) QbM,Qa 1030799074970 1030799066114 h9 QB (V 0x3a44653e63276837496e66155045ca5504960811470cd013) QwK,Qa 1581236001385 137590116353 h9 QB (V 0x1640e81260652e425d2911e476870f6684403d840c346) Qac,Qa 1305720389827 1236967358467 h9 QB (V 0x1240650282a5199428359318) Qz,Qa 1443209699334 1374389551110 h9 QB (V 0x1240680262a81d918d40235a30e) Qz,Qa u_X 274895491335 h9 QB (V 0x7a48e87e58678266017596476d368d00214d0480d408e30e4483463d2) QwN,Qa u_X 824651305223 h9 QB (V 100335396273415655) QgZ,Qa u_X 549773398279 h9 QB (V (Nat.lor (Nat.shiftLeft 0x3646687e51e64e74417688e62e45e738280820 64) 2594198216545715602)) QhO]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QwP:N a9 (B 4094) 14 (B 4094):=Qf 4094 5 QB (Qd QB) QwO (by decide +kernel) (by decide +kernel)
abbrev Qc:List Nat:=[4398046511167,8796093026240,17592186302464,35184388603904,70369801142272,140805134090240,69810262081,139620524162,279241048324,558482096648,1116964193296,u_p]
def QwQ:=zM 3728270 903 Qgp QQ
def QwR:=zP 919 QwQ
def QhP:=zB ⟨238609294,919,9,136888582,101720712,QbA,32,32,[(3728270,9)]⟩ (E QwR a3)
def QwS:=zP 1955 QhL
def QwT:=zP 1955 Qhw
def QwU:=zM u_N 929 Qgq j_2
def QwV:=zP 1955 QwU
def QhQ:=zM u_K 1441 Qgr j_2
def QwW:=zP 1955 QhQ
def QwX:=zP 1955 Qhx
def QwY:=zM 167772170 641 (V 5792707395) j_6
def QwZ:=zP 1955 QwY
def Qxa:=zM u_B 769 Qgs j_6
def Qxb:=zP 1955 Qxa
def Qxc:=zM 301989906 1153 (V 5792711492) j_6
def Qxd:=zP 1955 Qxc
def QhR:=zB ⟨32715573150,1955,9,4697621766,28017951384,Qat,u_z,165310649477282,[(u_m,7),(u_A,7),(u_N,7),(u_K,7),(30534534912,7),(167772170,4),(u_B,4),(301989906,4)]⟩ (E QwS (E QwT (E QwV (E QwW (E QwX (E QwZ (E Qxb (E Qxd a3))))))))
def QhS:=zP 417 QhQ
def Qxe:=zP 398 QaS
def QhT:=zB ⟨647653760,398,7,9060608,638593152,QZ,32,33,[(647651328,6)]⟩ (E Qxe a3)
def QhU:=zB ⟨647651366,397,7,9060358,638591008,u_q,0,0,[]⟩ a3
def Qxf:=zB ⟨771754926,899,6,134217990,637536936,u_H,0,0,[]⟩ a3
def Qxg:=Qb (t:=u_C) (m:=698781737) (p:=2839) (V 0x75265868c6c02d71d221124515504008f) Qxf (by decide +kernel)
def Qxh:=Qb (t:=u_C) (m:=221564941) (p:=2839) (V 0x8d285878c8001540da00e75560f) Qbn (by decide +kernel)
def Qxi:=Qb (t:=u_C) (m:=9853285) (p:=2839) (V 0x8d274614c4407d764b04034c79460800e302) j_a (by decide +kernel)
def Qxj:=Qk QbD (E Qxg (E Qxh (E Qxi a3))) QkH
def Qxk:=zB ⟨u_w,1363,6,285213957,603981936,u_q,0,0,[]⟩ a3
def Qxl:=Qb (t:=QT) (m:=391905303) (p:=475) (V 0x1909a11815c1932142922d6601719741) Qxk (by decide +kernel)
def Qxm:=Qb (t:=QT) (m:=5059776) (p:=475) (V 0x604714a61265375678c7cd8d0) j_d (by decide +kernel)
def Qxn:=Qb (t:=QT) (m:=357912576) (p:=475) (V 0x1405215661a65a75c78e7cc8d0) j_d (by decide +kernel)
def Qxo:=Qb (t:=QT) (m:=369188886) (p:=475) (V 0x1905a15c61a64274478d7ce8d0) j_d (by decide +kernel)
def Qxp:=Qb (t:=QT) (m:=91542) (p:=475) (V 0x704814a60864274478d7ce8d0) j_d (by decide +kernel)
def Qxq:=Qb (t:=QT) (m:=318844947) (p:=475) (V 0x114461975c78d7cc8d0) j_d (by decide +kernel)
def Qxr:=Qb (t:=QT) (m:=5591061) (p:=475) (V 0x1205415661264274478c7ce8d0) j_d (by decide +kernel)
def Qxs:=Qb (t:=QT) (m:=87381) (p:=475) (V 0x604814a60664274478c7ce8d0) j_d (by decide +kernel)
def Qxt:=Qb (t:=QT) (m:=374956032) (p:=475) (V 0x1a05915c61465375678e7cd8d0) j_d (by decide +kernel)
def Qxu:=Qb (t:=QT) (m:=318846144) (p:=475) (V 0x704614a61975c78d7cc8d0) j_d (by decide +kernel)
def Qxv:=Qb (t:=QT) (m:=352408896) (p:=475) (V 0x804614a61a65a75c78e7cc8d0) j_d (by decide +kernel)
def Qxw:=Qb (t:=QT) (m:=5858688) (p:=475) (V 0x804714a61465375678e7cd8d0) j_d (by decide +kernel)
def Qxx:=Qb (t:=QT) (m:=5058579) (p:=475) (V 0x14461265375678c7cd8d0) j_d (by decide +kernel)
def Qxy:=Qk QH (E Qxl (E Qxm (E Qxn (E Qxo (E Qxp (E Qxq (E Qxr (E Qxs (E Qxt (E Qxu (E Qxv (E Qxw (E Qxx a3))))))))))))) QkL
def Qxz:=Qb (t:=390944007) (m:=357827925) (p:=1423) (V 0x41810629258031a00819448239c) QbV (by decide +kernel)
def QxA:=Qk Qcx (E Qxz a3) QkM
def QxB:=Qb (t:=382215) (m:=16244605) (p:=1991) (V (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7d78d57968948121c52c31842 64) 9376501310973936240) 64) 469558622497604622)) QcP (by decide +kernel)
def QxC:=Qk Qcy (E QxB a3) QkN
def QxD:=Qb (t:=151179783) (m:=1023663997) (p:=3029) (V 0x7ca8cb7888868091dc2dd19a29821b64474560270068335030e40e38f) QcP (by decide +kernel)
def QxE:=Qk Qcz (E QxD a3) QkO
def QxF:=Qb (t:=2937735) (m:=12480) (p:=909) (V 154378428007693) j_8 (by decide +kernel)
def QxG:=Qb (t:=2937735) (m:=u_u) (p:=909) (V 37690050002) j_8 (by decide +kernel)
def QxH:=Qk QbF (E QxF (E QxG a3)) QkP
def QhV:=zB ⟨31138633565,1635,7,4295087365,26843546200,Qat,0,0,[]⟩ a3
def QxI:=Qb (t:=u_i) (m:=61203521145) (p:=2035) (V 62775829746187) QhV (by decide +kernel)
def QxJ:=Qb (t:=u_i) (m:=62277267130) (p:=2035) (V 0x39130d82379f08500120b187) QhV (by decide +kernel)
def QxK:=Qb (t:=u_i) (m:=174762) (p:=2035) (V 0x5914cf48d28b1c9189405343301) Qaw (by decide +kernel)
def QxL:=Qb (t:=u_i) (m:=52613553216) (p:=2035) (V 0x5914cc4902a31de1a240b362323) Qaw (by decide +kernel)
def QxM:=zP 2262 Qaw
def QxN:=zM 834931776 2130 QgB Qaw
def QxO:=zP 2262 QxN
def QxP:=zM 852172800 2196 QgC Qaw
def QxQ:=zP 2262 QxP
def QhW:=zB ⟨869219520,2262,7,298783744,570435776,QS,u_9,141474,[(5059776,5),(834931776,5),(852172800,5)]⟩ (E QxM (E QxO (E QxQ a3)))
def QxR:=Qb (t:=u_i) (m:=u_O) (p:=2035) (V 0x5914cd5cc4902a31df2de1a271e65f76262342235f46331e) QhW (by decide +kernel)
def QxS:=Qb (t:=u_i) (m:=63250345600) (p:=2035) (V 0x5914cd5cf4902a31df2e11a272165f74962340935f45b321) QhW (by decide +kernel)
def QhX:=zM 903306560 2394 QgD QhI
def QxT:=Qb (t:=u_i) (m:=973319866) (p:=2035) (V 0x41144f38d30f70b74968760a2852c32011845895db519483) QhX (by decide +kernel)
def QxU:=Qb (t:=u_i) (m:=50164064302) (p:=2035) (V 0x41144d38f30f72375f6a162029f2d921b1a15855c1503482) QhX (by decide +kernel)
def QxV:=Qk QbG (E QxI (E QxJ (E QxK (E QxL (E QxR (E QxS (E QxT (E QxU a3)))))))) QkQ
abbrev QhY:List (Qg (Qe 13) Qc):=[Qa 962307613582 687329034502 h9 Qc (V 22117504359) QhP,Qa 962311283584 412453748992 h9 Qc (V 0x52768921b38f0954e56470655660e7) QhP,Qa 83563001151943 79164853977351 h9 Qc (V 0x52a5415804c20ab0c710604822e2592981da) QQ,Qa 109951878430762 74766935916546 h9 Qc (V 0x52d5575970aa0c510522e25d29b1d9) QQ,Qa 83563303143001 13194558964737 h9 Qc (V 0x52e55b59c4d80aa04022b1c6) QQ,Qa 1465657591125 1172526073093 h9 Qc (V 0x5265605884c20a40de1060402282621c6) QQ,Qa 3574298840320 2474182182144 h9 Qc (V 0x52855c4ca0a60da12804822925d2971cb) QQ,Qa 215511912677383 211110544277511 h9 Qc (V 0x52a5415824c00ae0d911a05822f25f2a01de) QQ,Qa 92359715110956 74766925086724 h9 Qc (V 0x52c55158f4ce0aa0c510506a22e25d29b1da) QQ,Qa 255107422487744 140737778549760 h9 Qc (V 0x16b0ee12d06f2c72592931df7466d871265e4533d2416362) Qac,Qa 118747852179683 8796118974467 h9 Qc (V 0x16e0ea12d06b2dd26e2971dd7596eb7134583c0412346) Qac,Qa 101156009512504 4398449394688 h9 Qc (V 0x16b0ee12c06a25d2911eb70f66e36c) Qac,Qa 2093796681600 141734036736 h9 Qc (V 0x1670e81260652e12622a01df7626e070865f44f3d040e) Qac,Qa 481155641344 412334444544 h9 Qc (V 0x52455858c4d20a50d910d05222625a28e1e4) QQ,Qa 3699040587125 3302829851909 h9 Qc (V 0x6646a66e97287de8631c624b0400c5) QhR,Qa 457815598039040 316938522198016 h9 Qc (V 0x4703653a62ef1df2205ed) QcM,Qa 427029270888454 281479271677958 h9 Qc (V 518026479494951210) QhS,Qa 101155757791849 8796244185089 h9 Qc (V 0x16a0ee12c06b2ea25d2911ea76e70f66e4403d840c346) Qac,Qa 387440512073728 105827994697728 h9 Qc (V 626126678988314662) QaU,Qa 343459946324352 52776558674176 h9 Qc (V 0x7702eb46c5ed6656a6) QhT,Qa 335763369189376 334251539644416 h9 Qc (V 0x4707658e62e83ac68d82c21042d713894296) Qau,Qa 118748210007608 4398463845376 h9 Qc (V 0x16b0ee12d06a25d2971eb71566e4573d541636d) Qac,Qa 237547947236416 140737773769728 h9 Qc (V 0x16b0ee12c06f25d2911e37466d870c65e3cc362) Qac,Qa 339061899812870 53051436580870 h9 Qc (V 0x8f016a46c5ed7e5826) j_i,Qa 336862885076992 334526421811200 h9 Qc (V 0x4308a512972632c78d01160e3ad813097694) QcE,Qa 467588799792384 282853665408256 h9 Qc (V 0x47076d8ef2eb3a6694428716) Qau,Qa 1512203355520 412590015744 h9 Qc (V 0x52855c58a4ca0a50d910704a22625a2a61e8) QQ,Qa 1535450809750 1241245549830 h9 Qc (V 0x5265605884c20a50df107228262) QQ,Qa 322569229565974 1374394253318 h9 Qc (V 0x7701654685e666a3444c26ad396) QhU,Qa 437011848627671 73014445319 u_C Qc (V 0x4b01a56283260245ef2df76246015e56b2476ca3c80e552a2016843820a4) Qxj,Qa 405032698142720 123145302851584 h9 Qc (V 0x7706ee72c62d1650d910d0132e625a28e194) QaL,Qa 224327635043929 149534000808961 h9 Qc (V 0x66a6ae6ef72b7c382f8891c422b0400980de106) QhR,Qa 296387103163993 1717986919425 h9 Qc (V 0x7706e772862416a2eb) QaL,Qa 387371775557632 35459267035136 h9 Qc (V 644145476617783334) j_4,Qa 323393866432546 281474985623554 h9 Qc (V 0x7306696a58aa7c580112d057093) QhS,Qa 336862885076992 334251543904256 h9 Qc (V 0x4707658e62e93ac68d82c23042d713894297) Qau,Qa 322569229565974 322431789563910 h9 Qc (V 0x4301252a85a632a0011a54823ad093226) QbV,Qa 296318383687192 6047313953792 h9 Qc (V 0x8b07275a87eb6494ca82a683504) QaU,Qa 374315107250183 70368760975367 h9 Qc (V 0x7f066c36a06e8e576a46e16c8666ce3c20da7a460c300) QaW,Qa 339061899812870 52776558673926 h9 Qc (V 0x77016a46c5ed6656a6) QhU,Qa 366412585501972 282849634682116 h9 Qc (V 0x47076e8ea2eb3a6802428884) Qau,Qa 387852931170304 35459386310656 h9 Qc (V 0x8f076e5ed7a761b495826) j_4,Qa 384073507886421 285299973 QT Qc (V 0x43072b5ae12a2ac3246064861a43666484da0421ce3a86ac52b0aa230) Qxy,Qa 327998072162624 343606034688 h9 Qc (V 0x7702e94645e666b1e93464c86ad226392) QhT,Qa 348957508724118 340161414644998 390944007 Qc (V 0x6301ab32c4ad02a6656a6728) QxA,Qa 550244485722119 17596498595847 382215 Qc (V 0x5f056e4ef5ad52a4ac2e52591df2af20118d1660da06012a00e4643d835e42c) QxC,Qa 391907295100935 70368761741319 h9 Qc (V 0x7f066d36a06e8e675444215a8656d33ee0ed7a4612300012) QaW,Qa 528184442880000 387444705329152 h9 Qc (V 0x5b012f2ae42d5650df2593d34e60601da354) QcN,Qa 391907295100935 274895470599 h9 Qc (V 0x7f06653640668ee76545815a86d6d33d20d47aa626300002) QaW,Qa 377614447636535 1099797057543 151179783 Qc (V 0x2b02e91e52261a426872e6ee12a0ea42c3ec) QxE,Qa 339611657756686 58136679989254 2937735 Qc (V 0x1b02671e522602a32c4ad) QxH,Qa 389502607556608 70643630473216 u_g Qc (V 0x1700e91262ed25729446e3dd41a) Qab,Qa 388402823299072 35459522625536 h9 Qc (V 0x8f076e5ed7a861c496826) j_4,Qa 494117029150720 1516391890944 h9 Qc (V 0x7706e572662816e0d911a0262ef25f2a01a2) QaL,Qa 497328305733637 281822885838853 h9 Qc (V 0x47076f8ee2ea3a469e81820042671889e282) Qau,Qa 507939458648031 507910366954759 u_i Qc (V 0x4703e73653244283a68ef2eb16a76e) QxV]
abbrev QhZ (j:Nat):=QhY.any (fun c=>Qas j&&&c.m==c.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QxW:N a9 (B 4095) 14 (B 4095):=Qf 4095 13 Qc (Qd Qc) QhY (by decide +kernel) (by
  change (List.range 8192).all QhZ=true
  apply Qj [128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,(show (List.drop 8192 (List.range 8192)).all QhZ=true from by decide +kernel)⟩ <;> decide +kernel)
abbrev QcQ:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QcR:a1 a9 h9 63989361400 Qco 0 0 14 []=true:=(by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QbW:(m4 Qco 0 0 14 [] a9 (i8 a9 h9 [] Y)).all (fun s=>QcQ.any (fun m=>s.ws.map J.tt==B m))=true:=(by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Th:b9 a9 14:=Td QcR QaZ QbW (E QkR (E QgL (E QgR (E QgW (E Qnc (E Qha (E QoO (E QpA (E Qhe (E Qhf (E Qhg (E Qhh (E Qhj (E Qqs (E Qqu (E Qhl (E Qhm (E Qhn (E QqU (E Qhp (E Qrl (E Qhq (E Qhr (E Qhs (E Qht (E Qhu (E Qhv (E Qhz (E Qso (E Qsq (E QhA (E QhB (E QsQ (E QhC (E Qtp (E QhD (E QhE (E QhF (E QuM (E QhJ (E QhK (E QuR (E QvC (E QvE (E Qwn (E QwF (E QwH (E QwP (E QxW a3)))))))))))))))))))))))))))))))))))))))))))))))))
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
