From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Coeq.
From HoTT.Spaces Require Import Circle.
From HoTT.Homotopy Require Import Join.
Require Import FlagCells SignedFlags Hemisphere.
Require SortedFaceFromPerimeter SortedFaceTables.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module SortedFaceCondition.
Local Notation rawmodel:=ChamberPerimeterSorted.ChamberPerimeterSorted.model.
Local Notation rawpath:=ChamberPerimeterSorted.ChamberPerimeterSorted.path.
Local Notation rawok:=ChamberPerimeterSorted.ChamberPerimeterSorted.accepted.
Local Notation rawreads:=ChamberPerimeterSorted.ChamberPerimeterSorted.reads.
Local Notation model:=PhysicalFlagPerimeter.PhysicalFlagPerimeter.model.
Local Notation path:=PhysicalFlagPerimeter.PhysicalFlagPerimeter.path.
Local Notation same:=SortedFaceTables.SortedFaceTables.same.
Local Notation proves:=SortedFaceFromPerimeter.SortedFaceFromPerimeter.proves.
Local Notation boundary:=SortedPhysicalComparison.SortedPhysicalComparison.boundary_condition.
Local Notation ctr:=ThreeRayConeData.ThreeRayConeData.angle.
Local Notation allowed:=ThreeRayPolarRadius.ThreeRayPolarRadius.allowed.
Local Notation rank:=CapFlagCarriers.CapFlagCarriers.rank_vertex.
Import ThreeRaySegments.ThreeRaySegments.
Section Flag.
Context `{Univalence}{I N A D:Type}(L:I->Type){hA:IsHSet A}{hD:IsHSet D}.
Local Notation P:=(signed_axis_presentation I L).
Context (hv:IsHSet(flag_vertex P))(one:IsTrunc 1 (FlagCells.flag_graph P)).
Section Square.
Context (lab:flag_vertex P->cap_label A)(edge:forall e,compatible(lab(flag_src P e))(lab(flag_tgt P e)))
 (face:forall f,meets_cap (lab(flag_src P(flag_first P f))) (lab(flag_tgt P(flag_first P f))) (lab(flag_tgt P(flag_last P f))))
 (c:flag_vertex P->labels N A D)(adj:forall j,adjacent(c(flag_src P j))(c(flag_tgt P j)))
 (ok:forall s v,allowed (inl s) (c(ColoredCaps.ColoredCaps.erase lab s v)))
 (n:flag_triangle P->N)(a:flag_triangle P->A)(d:flag_triangle P->D)
 (bounds:forall f j,bound (n f) (a f) (d f) (c(rank L f j))).
Local Notation K:=(ColoredCaps.ColoredCaps.sorted P lab edge face).
Local Notation faces:=(ColoredCaps.ColoredCaps.pole_faces P lab edge face).
Context (tag:forall s (k:faces s),a k.1=s).
Local Notation center:=(fun s:A=>@joinr N (Join A D) (ctr (inl s))).
Local Notation radii:=(PolarChamberDrawings.PolarChamberDrawings.axial L c adj n a d bounds).
Local Notation centers:=(fun k:flag_triangle K=>ap (center o a) (CapIncidenceLabels.CapIncidenceLabels.sorted_triangle L hv lab edge face k) @ ap center (tag k.1 k.2)).
Definition axial:boundary L hv lab edge face c adj inl ok (center o a) radii centers.
Proof.
 intros s k z.
 exact (proves L hv one lab edge face c adj inl ok a tag radii s k
    (rawmodel L lab edge face s k) (model L c n a d bounds k.1)
    (same L lab edge face c n a d bounds s k hv)
    (rawok L lab edge face s k c inl ok) (PhysicalFlagPerimeter.PhysicalFlagPerimeter.aok L c n a d bounds k.1)
    (rawpath L lab edge face s k) (path L c n a d bounds k.1) (1;1) (1;1)
    (rawreads L lab edge face s k c adj inl ok)
    (PhysicalFlagPerimeter.PhysicalFlagPerimeter.axial L c adj n a d bounds k.1) z).
Defined.
End Square.
Section Hexagon.
Context (lab:flag_vertex P->cap_label D)(edge:forall e,compatible(lab(flag_src P e))(lab(flag_tgt P e)))
 (face:forall f,meets_cap (lab(flag_src P(flag_first P f))) (lab(flag_tgt P(flag_first P f))) (lab(flag_tgt P(flag_last P f))))
 (c:flag_vertex P->labels N A D)(adj:forall j,adjacent(c(flag_src P j))(c(flag_tgt P j)))
 (ok:forall s v,allowed (inr s) (c(ColoredCaps.ColoredCaps.erase lab s v)))
 (n:flag_triangle P->N)(a:flag_triangle P->A)(d:flag_triangle P->D)
 (bounds:forall f j,bound (n f) (a f) (d f) (c(rank L f j))).
Local Notation K:=(ColoredCaps.ColoredCaps.sorted P lab edge face).
Local Notation faces:=(ColoredCaps.ColoredCaps.pole_faces P lab edge face).
Context (tag:forall s (k:faces s),d k.1=s).
Local Notation center:=(fun s:D=>@joinr N (Join A D) (ctr (inr s))).
Local Notation radii:=(PolarChamberDrawings.PolarChamberDrawings.diagonal L c adj n a d bounds).
Local Notation centers:=(fun k:flag_triangle K=>ap (center o d) (CapIncidenceLabels.CapIncidenceLabels.sorted_triangle L hv lab edge face k) @ ap center (tag k.1 k.2)).
Definition diagonal:boundary L hv lab edge face c adj inr ok (center o d) radii centers.
Proof.
 intros s k z.
 exact (proves L hv one lab edge face c adj inr ok d tag radii s k
    (rawmodel L lab edge face s k) (model L c n a d bounds k.1)
    (same L lab edge face c n a d bounds s k hv)
    (rawok L lab edge face s k c inr ok) (PhysicalFlagPerimeter.PhysicalFlagPerimeter.dok L c n a d bounds k.1)
    (rawpath L lab edge face s k) (path L c n a d bounds k.1) (1;1) (1;1)
    (rawreads L lab edge face s k c adj inr ok)
    (PhysicalFlagPerimeter.PhysicalFlagPerimeter.diagonal L c adj n a d bounds k.1) z).
Defined.
End Hexagon.
End Flag.
End SortedFaceCondition.
