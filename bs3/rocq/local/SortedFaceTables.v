From HoTT Require Import Basics Types Truncations.
Require Import SignedFlags FlagCells Hemisphere.
Require ChamberPerimeterSorted PhysicalFlagPerimeter SortedChamberPerimeter.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module SortedFaceTables.
Module C:=ColoredCaps.ColoredCaps.
Module T:=FlagTrianglePerimeter.FlagTrianglePerimeter.
Module B:=ChamberEdgeTables.ChamberEdgeTables.
Module R:=ChamberPerimeterSorted.ChamberPerimeterSorted.
Module F:=PhysicalFlagPerimeter.PhysicalFlagPerimeter.
Module Pm:=SortedChamberPerimeter.SortedChamberPerimeter.
Import ThreeRaySegments.ThreeRaySegments.
Section Charts.
Context `{Funext}{I S N A D:Type}(L:I->Type){hS:IsHSet S}.
Local Notation P:=(signed_axis_presentation I L).
Context (lab:flag_vertex P->cap_label S)(edge:forall e,compatible(lab(flag_src P e))(lab(flag_tgt P e)))
 (face:forall t,meets_cap (lab(flag_src P(flag_first P t))) (lab(flag_tgt P(flag_first P t))) (lab(flag_tgt P(flag_last P t))))
 (c:flag_vertex P->labels N A D)(n:flag_triangle P->N)(a:flag_triangle P->A)(d:flag_triangle P->D)
 (bounds:forall t j,bound (n t) (a t) (d t) (c(CapFlagCarriers.CapFlagCarriers.rank_vertex L t j)))
 (s:S)(k:C.pole_faces P lab edge face s).
Let b:=R.model L lab edge face s k.
Let g:=F.model L c n a d bounds k.1.
Definition vertices (v:T.corner):b.1.1 v=g.1.1 v:=
 Pm.vertex_id L lab edge face s k v @ (F.verts L c n a d bounds k.1 v)^.
Definition edges (e:T.side):b.1.2.1 e=g.1.2.1 e:=
 Pm.edge_id L lab edge face s k e @ (F.edges L c n a d bounds k.1 e)^.
Definition same (hv:IsHSet(flag_vertex P)):b.1=g.1:=
 B.same_table (flag_src P) (flag_tgt P) T.src T.tgt hv b.1 g.1 vertices edges.
End Charts.
End SortedFaceTables.
