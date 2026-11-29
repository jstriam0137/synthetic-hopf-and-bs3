From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Coeq.
From HoTT.Spaces Require Import Circle.
From HoTT.Homotopy Require Import Join.
Require Import SignedFlags FlagCells.
Require ChamberPerimeterPhysical PolarChamberDrawings SortedChamberPerimeter.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module PhysicalFlagPerimeter.
Module T:=FlagTrianglePerimeter.FlagTrianglePerimeter.
Module B:=ChamberEdgeTables.ChamberEdgeTables.
Module F:=ChamberPerimeterPhysical.ChamberPerimeterPhysical.
Module PDraw:=PolarChamberDrawings.PolarChamberDrawings.
Local Notation rk:=CapFlagCarriers.CapFlagCarriers.rank_vertex.
Local Notation chamber:=CommonFaceRadii.CommonFaceRadii.in_chamber.
Import ThreeRaySegments.ThreeRaySegments.
Section Flag.
Context `{Funext}{I N A D:Type}(L:I->Type){hA:IsHSet A}{hD:IsHSet D}.
Local Notation P:=(signed_axis_presentation I L).
Local Notation l:=(flag_src P).
Local Notation r:=(flag_tgt P).
Context (c:flag_vertex P->labels N A D)(adj:forall e,adjacent(c(l e))(c(r e)))
 (n:flag_triangle P->N)(a:flag_triangle P->A)(d:flag_triangle P->D)
 (bounds:forall f k,bound (n f) (a f) (d f) (c(rk L f k)))(t:flag_triangle P).
Let i:=flag_first P t.
Let j:=flag_last P t.
Let k:=flag_long P t.
Let p:=flag_01 P t.
Let q:=flag_12 P t.
Let h:=flag_23 P t.
Let x:=chamber _ _ _ _ (bounds t CapFlagCarriers.CapFlagCarriers.corner).
Let y:=chamber _ _ _ _ (bounds t CapFlagCarriers.CapFlagCarriers.middle).
Let z:=chamber _ _ _ _ (bounds t CapFlagCarriers.CapFlagCarriers.face).
Definition model:=F.model l r c (a t) (d t) i j k p q h x y z.
Definition path (v:Circle):model.2.1(T.tour v)=FlagCells.boundary_loop P(t,v):=F.path l r c (a t) (d t) i j k p q h x y z v.
Definition aok:=F.axial_ok l r c (a t) (d t) i j k p q h x y z.
Definition dok:=F.diagonal_ok l r c (a t) (d t) i j k p q h x y z.
Let seen:=ThreeRayFlagMap.ThreeRayFlagMap.graph L c adj.
Definition axial (v:Circle):ap seen(path v) @ PDraw.axial L c adj n a d bounds t v=
 B.radius l r c adj T.src T.tgt model (inl(a t)) aok (T.tour v):=
 F.axial l r c adj (a t) (d t) i j k p q h x y z v.
Definition diagonal (v:Circle):ap seen(path v) @ PDraw.diagonal L c adj n a d bounds t v=
 B.radius l r c adj T.src T.tgt model (inr(d t)) dok (T.tour v):=
 F.diagonal l r c adj (a t) (d t) i j k p q h x y z v.
Definition verts (v:T.corner):model.1.1 v=(SortedChamberPerimeter.SortedChamberPerimeter.physical L t).1 v.
Proof. destruct v;reflexivity. Defined.
Definition edges (v:T.side):model.1.2.1 v=(SortedChamberPerimeter.SortedChamberPerimeter.physical L t).2.1 v.
Proof. destruct v;reflexivity. Defined.
End Flag.
End PhysicalFlagPerimeter.
