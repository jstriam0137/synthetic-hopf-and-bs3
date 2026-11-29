From HoTT Require Import Basics Types HSet Truncations.
From HoTT.Algebra.Groups Require Import Group.
Require AxialSecondCoordinates.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.
Module ClassRestrictionTransfer.
Definition surject {A B:Type}(e:A<~>B)(b:B):merely(hfiber e b):=tr(e^-1 b;eisretr e b).
Section Axis.
Context `{Univalence}{L T U L' T' U':Group}
 (lu:GroupHomomorphism L U)(tu:GroupHomomorphism T U)
 (bl:GroupHomomorphism L' U')(bt:GroupHomomorphism T' U')
 (cl:GroupHomomorphism L' L)(ct:GroupHomomorphism T' T)(cu:GroupHomomorphism U' U)
 (left:forall x,lu(cl x)=cu(bl x))(right:forall y,tu(ct y)=cu(bt y)).
Local Definition basis (z:L'*T'):=inv(bl(fst z))*bt(snd z).
Local Definition axial (z:L*T):=inv(lu(fst z))*tu(snd z).
Local Definition change (x:L')(y:T'):axial(cl x,ct y)=cu(basis(x,y)).
Proof.
 unfold axial,basis;cbn. rewrite left,right,grp_homo_op,grp_homo_inv. reflexivity.
Defined.
Definition axis (genL:forall x,merely(hfiber cl x))(genT:forall x,merely(hfiber ct x))
 (eqU:IsEquiv cu)(full:IsEquiv basis):IsEquiv axial.
Proof.
 pose(eu:=Build_Equiv _ _ cu eqU). pose(eb:=Build_Equiv _ _ basis full).
 refine(AxialSecondCoordinates.AxialSecondCoordinates.parameters cl ct genL genT _ _ _ _ _).
 - intro x. apply tr. exists(eb^-1 (eu^-1 x)). exact(change _ _ @ ap cu (eisretr eb _) @ eisretr eu x).
 - intros [x y] [a b] p. apply(equiv_inj eb),(equiv_inj eu). exact((change x y)^ @ p @ change a b).
Defined.
End Axis.
Section Diagonal.
Context `{Univalence}{V J V' J':Group}(v:GroupHomomorphism V J)(w:GroupHomomorphism V' J')
 (cv:GroupHomomorphism V' V)(cj:GroupHomomorphism J' J)
 (square:forall x,v(cv x)=cj(w x)).
Definition diagonal (gen:forall x,merely(hfiber cv x))(injJ:forall x y,cj x=cj y->x=y)
 (inj:forall x y,w x=w y->x=y)(a b:V)(e:v a=v b):a=b.
Proof.
 pose proof(gen a) as s. pose proof(gen b) as t. strip_truncations. destruct s as [s p],t as [t q]. destruct p,q.
 apply(ap cv),inj,injJ. exact((square s)^ @ e @ square t).
Defined.
End Diagonal.
End ClassRestrictionTransfer.
