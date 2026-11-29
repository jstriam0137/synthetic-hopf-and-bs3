From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Coeq.
From HoTT.Homotopy Require Import Join.
Require ConeRelabel SortedRadiusEdge.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module UnitConeGauges.
Definition change {Y:Type}{x y u v:Y}(p:x=y){a a':x=u}{b b':y=v}
 (i:a=a')(j:b=b')(s:u=v)(d:p @ b=a @ s):p @ b'=a' @ s.
Proof. destruct i,j. exact d. Defined.
Definition unital {Y:Type}{x y u v:Y}{p q r:x=y}(a:x=u)(b:y=v)(w:u=v)(h:p=q)(k:q=r)
 (tile:r @ b=a @ w):
 whiskerR h (1 @ b) @ SortedRadiusEdge.SortedRadiusEdge.lifted k a b w tile=
 change p (concat_1p a)^ (concat_1p b)^ w (whiskerR h b @ (whiskerR k b @ tile)).
Proof.
 destruct h,k,a,b,p. cbn [concat_1p whiskerR inverse change] in *.
 set (z:=tile @ concat_1p w).
 assert (h:tile=z @ (concat_1p w)^) by exact (concat_pp_V _ _)^.
 rewrite h. clearbody z. clear h tile. destruct z. reflexivity.
Defined.
Section Chart.
Context `{Funext}{E V N Q:Type}(l r:E->V)(t:V->N+Q)
 (w:forall j,OuterConeContraction.OuterConeContraction.wire(t(l j))(t(r j)))
 (f:Coeq l r->Join N Q)(n:forall z,f(coeq z)=OuterConeContraction.OuterConeContraction.ray(t z))
 (e:forall j,ap f (cglue j) @ n(r j) = n(l j) @ OuterConeContraction.OuterConeContraction.segment _ _ (w j))
 (c:OuterConeContraction.OuterConeContraction.cones l r t w).
Definition sections (n':forall z,f(coeq z)=OuterConeContraction.OuterConeContraction.ray(t z))
 (p:forall z,n z = n' z):
 OuterConeContraction.OuterConeContraction.section l r t w f n' (fun j=>change (ap f(cglue j))
    (p(l j)) (p(r j)) _ (e j)) c = OuterConeContraction.OuterConeContraction.section l r t w f n e c.
Proof. revert n' p. refine (ConeRelabel.ConeRelabel.based n _ _). reflexivity. Defined.
End Chart.
End UnitConeGauges.
