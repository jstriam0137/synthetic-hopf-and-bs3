From HoTT Require Import Basics Types.
From HoTT.Colimits Require Import Coeq.
From HoTT.Homotopy Require Import Join.
Require ChamberConeRestriction CommonFaceRadii.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module MarkedChamberCone.
Module B:=ChamberEdgeTables.ChamberEdgeTables.
Module R:=ConeBoundaryRestriction.ConeBoundaryRestriction.
Module C:=ThreeRayConeData.ThreeRayConeData.
Module M:=FlagMarkedBoundary.FlagMarkedBoundary.
Module A:=CommonFaceRadii.CommonFaceRadii.
Module O:=OuterConeContraction.OuterConeContraction.
Import ThreeRaySegments.ThreeRaySegments.
Definition pad {X:Type}{x y:X}(p:x=y):1 @ p @ 1=p:=whiskerR (concat_1p p) 1 @ concat_p1 p.
Definition read_padded {X Y:Type}(f:X->Y){x y:X}(p:x=y){s:f x=f y}(h:ap f p=s):
 ap f (1 @ p @ 1)=s.
Proof. rewrite concat_1p,concat_p1. exact h. Defined.
Definition remove_pad {Z X Y:Type}(g:Z->X)(f:X->Y){a b:Z}(p:a=b)(w:g a=g b)(q:ap g p=w)
 {a' b':Y}(n:f(g a)=a')(m:f(g b)=b'){s:f(g a)=f(g b)}(h:ap f w=s)(z:a'=b')(v:s @ m = n @ z):
 whiskerR (ap_compose g f p @ ap (ap f) q @ h) m @ v=
 R.whisker_edge g f p (1 @ w @ 1) (q @ (pad w)^) n m z (whiskerR (read_padded f w h) m @ v).
Proof. destruct q,p,h,m. cbn. exact (concat_1p (1 @ v))^. Defined.
Section Region.
Context `{Funext}{V E N U D:Type}{hU:IsHSet U}{hD:IsHSet D}
 (l r:E->V)(color:V->labels N U D)(adj:forall e,adjacent(color(l e))(color(r e)))(a:U)(d:D).
Let mark:=A.marked color a d.
Let yes (e:E)(_ :mark(l e))(_ :mark(r e)):=Unit.
Let left:=M.src l r mark yes.
Let right:=M.tgt l r mark yes.
Let erase:=M.forget l r mark yes.
Let f:=@Coeq_rec E V l r _ (ray o color) (fun e=>segment _ _ (adj e)).
Definition table:B.table l r left right:=(pr1;(pr1;((fun _=>1),fun _=>1))).
Definition observer:B.view l r left right table:=
 (erase;((fun _=>1);fun e=>M.dart l r mark yes e @ (pad(cglue e.1))^)).
Definition full:B.full l r left right:=(table;observer).
Let c:=color o (@pr1 _ mark).

Let datum:=B.interpretation l r color adj left right table observer.
Let node (x:sig mark):=C.node(c x).
Let step (e:{e:E & {x:mark(l e) & {y:mark(r e) & Unit}}}):=
 whiskerR (ap_compose erase f (cglue e) @ ap (ap f) (M.dart l r mark yes e) @
  @Coeq_rec_beta_cglue _ _ l r _ (ray o color) (fun i=>segment _ _ (adj i)) e.1) (node (right e)) @ C.segment_image _ _ (adj e.1).
Definition upto (e:{e:E & {x:mark(l e) & {y:mark(r e) & Unit}}}):
 step e=datum.2.2 e.
Proof.
 apply (remove_pad erase f (cglue e) (cglue e.1) (M.dart l r mark yes e) (node _) (node _)
  (@Coeq_rec_beta_cglue _ _ l r _ (ray o color) (fun i=>segment _ _ (adj i)) e.1) _ (C.segment_image _ _ (adj e.1))).
Defined.
Definition axial:A.axial l r color adj a d=B.radius l r color adj left right full (inl a) (fun v=>fst v.2).
Proof.
 apply (ap (fun edge=>C.radial left right c (fun e=>adj e.1) (f o erase) node edge (inl a) (fun z=>fst z.2))).
 apply path_forall. exact upto.
Defined.
Definition diagonal:A.diagonal l r color adj a d=B.radius l r color adj left right full (inr d) (fun v=>snd v.2).
Proof.
 apply (ap (fun edge=>C.radial left right c (fun e=>adj e.1) (f o erase) node edge (inr d) (fun z=>snd z.2))).
 apply path_forall. exact upto.
Defined.
End Region.
End MarkedChamberCone.
