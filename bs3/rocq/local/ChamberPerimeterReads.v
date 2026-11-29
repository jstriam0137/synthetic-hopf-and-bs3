From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Coeq.
From HoTT.Spaces Require Import Circle.
From HoTT.Homotopy Require Import Join.
Require ChamberConeRestriction ChamberCirclePaths.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module ChamberPerimeterReads.
Module B:=ChamberEdgeTables.ChamberEdgeTables.
Module J:=CompositeTableEdges.CompositeTableEdges.
Module C:=ThreeRayConeData.ThreeRayConeData.
Module T:=FlagTrianglePerimeter.FlagTrianglePerimeter.
Module M:=FlagMarkedBoundary.FlagMarkedBoundary.
Module W:=ChamberCirclePaths.ChamberCirclePaths.
Import ThreeRaySegments.ThreeRaySegments.
Definition natural {X Y Z:Type}(g:X->Y)(f:Y->Z){c:Z}(rad:forall z,f(g z)=c){u v:X}(p:u=v):
 ap f (ap g p) @ rad v=rad u.
Proof. destruct p. apply concat_1p. Defined.
Section Local.
Context `{Funext}{V E X I N A D:Type}{hA:IsHSet A}{hD:IsHSet D}(l r:E->V)
 (color:V->labels N A D)(adj:forall e,adjacent(color(l e))(color(r e)))
 (u v:I->X)(b:B.table l r u v)(g:B.view l r u v b)(pole:A+D)
 (ok:forall x,ThreeRayPolarRadius.ThreeRayPolarRadius.allowed pole (color(b.1 x)))
 (i j k:I)(p:u i=u k)(q:v i=u j)(s:v j=v k).
Let f:=@Coeq_rec _ _ l r _ (ray o color) (fun e=>segment _ _ (adj e)).
Definition triangle:B.table u v T.src T.tgt:=
 (T.vertex u v i j;(T.edge i j k;(T.source u v i j k p q,T.target u v i j k s))).
Definition viewed:B.full l r T.src T.tgt:=
 (J.table l r u v T.src T.tgt b triangle;J.chart l r u v T.src T.tgt b g triangle).
Definition accepted:forall z,ThreeRayPolarRadius.ThreeRayPolarRadius.allowed pole (color(viewed.1.1 z)):=ok o triangle.1.
Let raw:=M.raw u v i j k p q s.
Let localrad:=B.radius l r color adj u v (b;g) pole ok.
Definition traces (z:Circle):viewed.2.1(T.tour z)=g.1(raw z):=ap g.1 (T.on_circle u v i j k p q s z).
Definition values (z:Circle): ap f (traces z) @ localrad(raw z)=B.radius l r color adj T.src T.tgt viewed pole accepted (T.tour z):=
 natural g.1 f localrad (T.on_circle u v i j k p q s z)
 @ apD10 (ChamberConeRestriction.ChamberConeRestriction.restrict l r color adj u v b g pole ok T.src T.tgt triangle) (T.tour z).
End Local.
Definition pass {X Y:Type}(f:X->Y){a b c:X}(p:a=b)(q:b=c){center:Y}(h:f c=center)(k:f b=center)(m:f a=center)
 (s:ap f q @ h=k)(t:ap f p @ k=m):ap f (p @ q) @ h=m:=
 whiskerR (ap_pp f p q) _ @ concat_pp_p _ _ _ @ whiskerL _ s @ t.
Definition unmark {X Y:Type}(f:X->Y){a b:X}(p:a=b){c:Y}(v:f a=c):ap f p @ (ap f p^ @ v)=v.
Proof. destruct p. exact (concat_1p _ @ concat_1p _). Defined.
Definition initial {V E:Type}(l r:E->V)(b c:B.full l r T.src T.tgt)(h:b=c)
 {x y:V}(u:b.1.1 T.low=x)(v:c.1.1 T.low=y)
 (p:b.2.1(T.tour Circle.base)=@coeq E V l r x)(q:c.2.1(T.tour Circle.base)=@coeq E V l r y)
 (i:p=b.2.2.1 T.low @ ap coeq u)(j:q=c.2.2.1 T.low @ ap coeq v):
 {n:x=y & W.route p (ap10 (ap (B.observer l r T.src T.tgt) h) (T.tour Circle.base)) q=ap coeq n}.
Proof.
 destruct h,u,v,i,j. exists 1. unfold W.route. rewrite concat_1p. apply concat_Vp.
Defined.
End ChamberPerimeterReads.
