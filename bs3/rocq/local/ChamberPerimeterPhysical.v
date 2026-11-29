From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Coeq.
From HoTT.Spaces Require Import Circle.
From HoTT.Homotopy Require Import Join.
Require MarkedChamberCone ChamberPerimeterReads.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module ChamberPerimeterPhysical.
Module B:=ChamberEdgeTables.ChamberEdgeTables.
Module T:=FlagTrianglePerimeter.FlagTrianglePerimeter.
Module M:=FlagMarkedBoundary.FlagMarkedBoundary.
Module C:=ThreeRayConeData.ThreeRayConeData.
Module A:=CommonFaceRadii.CommonFaceRadii.
Module K:=MarkedChamberCone.MarkedChamberCone.
Module R:=ChamberPerimeterReads.ChamberPerimeterReads.
Import ThreeRaySegments.ThreeRaySegments.
Section Triangle.
Context `{Funext}{V E N U D:Type}{hU:IsHSet U}{hD:IsHSet D}
 (l r:E->V)(color:V->labels N U D)(adj:forall e,adjacent(color(l e))(color(r e)))(a:U)(d:D).
Let mark:=A.marked color a d.
Let yes (e:E)(_ :mark(l e))(_ :mark(r e)):=Unit.
Let left:=M.src l r mark yes.
Let right:=M.tgt l r mark yes.
Let erase:=M.forget l r mark yes.
Let f:=@Coeq_rec E V l r _ (ray o color) (fun e=>segment _ _ (adj e)).
Let b:=K.table l r color a d.
Let g:=K.observer l r color a d.
Context (i j k:E)(p:l i=l k)(q:r i=l j)(h:r j=r k)(x:mark(l i))(y:mark(r i))(z:mark(r j)).
Let i':=M.left l r mark yes i x y tt.
Let j':=M.right l r mark yes i j q y z tt.
Let k':=M.outer l r mark yes i j k p h x z tt.
Let p':=M.over mark p x.
Let q':=M.over mark q y.
Let h':=M.over mark h z.
Let rim:=M.boundary l r mark yes i j k p q h x y z tt tt tt.
Let raw:=M.raw l r i j k p q h.
Let agree:=M.boundary_agreement l r mark yes i j k p q h x y z tt tt tt.
Definition model:=R.viewed l r left right b g i' j' k' p' q' h'.
Let trace:=R.traces l r left right b g i' j' k' p' q' h'.
Definition path (t:Circle):model.2.1(T.tour t)=raw t:=trace t @ agree t.
Definition natural_at_start:path Circle.base=1:=1.
Definition axial_ok (v:T.corner):ThreeRayPolarRadius.ThreeRayPolarRadius.allowed (inl a) (color(model.1.1 v)):=
 R.accepted l r color left right b g (inl a) (fun z=>fst z.2) i' j' k' p' q' h' v.
Definition diagonal_ok (v:T.corner):ThreeRayPolarRadius.ThreeRayPolarRadius.allowed (inr d) (color(model.1.1 v)):=
 R.accepted l r color left right b g (inr d) (fun z=>snd z.2) i' j' k' p' q' h' v.
Definition axial (t:Circle):ap f (path t) @ A.axial_boundary l r color adj a d i j k p q h x y z t=
 B.radius l r color adj T.src T.tgt model (inl a) axial_ok (T.tour t).
Proof.
 refine (R.pass f (trace t) (agree t) _ _ _ _ (R.values l r color adj left right b g (inl a) (fun z=>fst z.2) i' j' k' p' q' h' t)).
 exact (R.unmark f (agree t) _ @ apD10 (K.axial l r color adj a d) (rim t)).
Defined.
Definition diagonal (t:Circle):ap f (path t) @ A.diagonal_boundary l r color adj a d i j k p q h x y z t=
 B.radius l r color adj T.src T.tgt model (inr d) diagonal_ok (T.tour t).
Proof.
 refine (R.pass f (trace t) (agree t) _ _ _ _ (R.values l r color adj left right b g (inr d) (fun z=>snd z.2) i' j' k' p' q' h' t)).
 exact (R.unmark f (agree t) _ @ apD10 (K.diagonal l r color adj a d) (rim t)).
Defined.
End Triangle.
End ChamberPerimeterPhysical.
