From HoTT Require Import Basics Types HSet Truncations HFiber.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Algebra.AbGroups Require Import AbelianGroup.
From HoTT.Homotopy Require Import ClassifyingSpace.
Require Import ClassExtensionData ClassExtensionMorphism ProductDoubleLoops ProductExtensionLifting.
Require ClassExtensionFacts PairedWords.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.
Section PairLifting.
Context {G:Group}{x y z:extension_data G}(p:extension_map x y (@grp_homo_id G))
 (q:extension_map x z (@grp_homo_id G))(join:coeff y->coeff z->coeff x)
 (left:forall a b,map_lift p(vert x(join a b))=vert y a)
 (right:forall a b,map_lift q(vert x(join a b))=vert z b)
 (onto:forall g,merely(hfiber (proj x) g)).
Definition lift_pair:=@simultaneous_lift G (total x) (total y) (total z) (coeff x) (coeff y) (coeff z)
 (proj x) (proj y)(proj z)(map_lift p)(map_lift q)(map_proj p)(map_proj q)(vert x)(vert y)(vert z)
 (fiber_at_unit y)(fiber_at_unit z)(over_unit x) join left right onto.
End PairLifting.
Module ProductClassLift.
Module M:=ClassExtensionMorphism.ClassExtensionMorphism.
Module E:=M.E.
Module F:=ClassExtensionFacts.ClassExtensionFacts.
Section Pair.
Context `{Univalence}(G:Group){Y Z:Type}(hy:IsTrunc 2 Y)(hz:IsTrunc 2 Z)
 (cy:IsConnected (Tr 1) Y)(cz:IsConnected (Tr 1) Z)
 (f:ClassifyingSpace G->Y)(h:ClassifyingSpace G->Z).
Local Existing Instances hy hz.
Let T:=(Y*Z)%type.
Let ht:IsTrunc 2 T:=_.
Local Definition ct:IsConnected (Tr 1) T.
Proof.
 refine (@isconnected_equiv' (Tr 1) {y:Y & Z} T _
  (@isconnected_sigma (Tr 1) Y (fun _=>Z) cy (fun _=>cz))).
 snapply equiv_adjointify.
 - intros [a b]. exact (a,b).
 - intros [a b]. exact (a;b).
 - intros [a b]. reflexivity.
 - intros [a b]. reflexivity.
Defined.
Let pair:=fun x=>(f x,h x).
Let x:=f (@bbase G).
Let y:=h (@bbase G).
Let e:=E.bundle G T ht pair.
Let a:=E.bundle G Y hy (fst o pair).
Let b:=E.bundle G Z hz (snd o pair).
Let l:extension_map e a (@grp_homo_id G):=M.postcomposition G ht hy pair fst.
Let r:extension_map e b (@grp_homo_id G):=M.postcomposition G ht hz pair snd.
Definition combine:coeff a->coeff b->coeff e:=pair_double x y.
Definition left (u:coeff a)(v:coeff b):map_lift l(vert e(combine u v))=vert a u.
Proof.
 refine (map_vert l (combine u v) @ _). apply (ap (vert a)).
 exact (pair_double_fst x y u v).
Defined.
Definition right (u:coeff a)(v:coeff b):map_lift r(vert e(combine u v))=vert b v.
Proof.
 refine (map_vert r (combine u v) @ _). apply (ap (vert b)).
 exact (pair_double_snd x y u v).
Defined.
Local Opaque E.bundle.
Definition prescribe:=@lift_pair G e a b l r combine left right (F.onto G T ht pair ct).
Definition identify (s:total e)(zero:proj e s=mon_unit)(u:coeff a)(v:coeff b)
 (s1:map_lift l s=vert a u)(s2:map_lift r s=vert b v):s=vert e(combine u v).
Proof.
 destruct (fiber_at_unit e s zero) as [w eqv].
 pose (fst_eq:=F.injective G Y hy (fst o pair) _ _ ((map_vert l w)^ @ ap (map_lift l) eqv @ s1)).
 pose (snd_eq:=F.injective G Z hz (snd o pair) _ _ ((map_vert r w)^ @ ap (map_lift r) eqv @ s2)).
 Local Transparent E.bundle.
 exact (eqv^ @ ap (vert e) ((pair_double_eta x y w)^ @ ap011 (pair_double x y) fst_eq snd_eq)).
Defined.
Definition joint_words:=PairedWords.PairedWords.joint l r combine prescribe identify.
End Pair.
End ProductClassLift.
