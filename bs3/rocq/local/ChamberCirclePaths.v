From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Coeq.
From HoTT.Spaces Require Import Circle.
From HoTT.Homotopy Require Import Join.
Require ChamberEdgeTables FlagTrianglePerimeter.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module ChamberCirclePaths.
Module B:=ChamberEdgeTables.ChamberEdgeTables.
Module T:=FlagTrianglePerimeter.FlagTrianglePerimeter.
Module C:=ThreeRayConeData.ThreeRayConeData.
Import ThreeRaySegments.ThreeRaySegments.
Definition route {X:Type}{x a b y:X}(s:x=a)(q:x=y)(t:y=b):a=b:=s^ @ (q @ t).
Definition pastes {X Y:Type}(f:X->Y){a b c d:X}(l:a=b)(q:a=c)(r:c=d)
 {u v:Y}(left:f b=u)(inleft:f a=u)(right:f d=v)(inright:f c=v)(p:v=u)
 (i:ap f l @ left=inleft)(j:ap f r @ right=inright)
 (h:ap f q @ (inright @ p)=inleft):
 ap f (route l q r) @ (right @ p)=left.
Proof. destruct l,q,r. exact (concat_1p _ @ whiskerR (concat_1p right)^ p @ whiskerR j p
 @ (concat_1p _)^ @ h @ i^ @ concat_1p _). Defined.
Section Graph.
Context `{Funext}{V E N A D:Type}{hA:IsHSet A}{hD:IsHSet D}
 (l r:E->V)(color:V->labels N A D)(adj:forall e,adjacent(color(l e))(color(r e))).
Let f:=@Coeq_rec _ _ l r _ (ray o color) (fun e=>segment _ _ (adj e)).
Local Notation full:=(B.full l r T.src T.tgt).
Definition root (b c:full)(p:b=c)(v:T.corner):
 ap10 (ap (B.observer l r T.src T.tgt) p) (coeq v) @ c.2.2.1 v =
 b.2.2.1 v @ ap coeq (ap (fun k:full=>k.1.1 v) p).
Proof. destruct p. exact (concat_1p _ @ (concat_p1 _)^). Defined.
Definition centered (b c:full)(eq:b=c)(x y:A+D)(p:y=x)
 (ok:forall z,ThreeRayPolarRadius.ThreeRayPolarRadius.allowed x (color(b.1.1 z)))
 (yes:forall z,ThreeRayPolarRadius.ThreeRayPolarRadius.allowed y (color(c.1.1 z)))(z:T.rim):
 ap f (ap10 (ap (B.observer l r T.src T.tgt) eq) z) @
 (B.radius l r color adj T.src T.tgt c y yes z @ ap (fun t=>@joinr N (Join A D) (C.angle t)) p)
 =B.radius l r color adj T.src T.tgt b x ok z.
Proof.
 destruct eq,p. assert (same:ok=yes).
 { apply path_forall. intro s. apply (@path_ishprop _ (B.permit_prop y _)). }
 destruct same. exact (concat_1p _ @ concat_p1 _).
Defined.
End Graph.
End ChamberCirclePaths.
