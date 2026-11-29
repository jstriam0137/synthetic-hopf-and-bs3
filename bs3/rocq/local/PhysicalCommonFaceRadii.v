From HoTT Require Import Basics Types Truncations.
From HoTT.Spaces Require Import Circle.
From HoTT.Homotopy Require Import Join.
Require Import FlagCells SignedFlags.
Require CommonFaceRadii PhysicalFlagDrawing FlagSpokeGraph.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module PhysicalCommonFaceRadii.
Local Notation labels:=ThreeRaySegments.ThreeRaySegments.labels.
Local Notation near:=ThreeRaySegments.ThreeRaySegments.adjacent.
Local Notation bound:=ThreeRaySegments.ThreeRaySegments.bound.
Local Notation rank:=CapFlagCarriers.CapFlagCarriers.rank_vertex.
Local Notation first:=CapFlagCarriers.CapFlagCarriers.corner.
Local Notation middle:=CapFlagCarriers.CapFlagCarriers.middle.
Local Notation last:=CapFlagCarriers.CapFlagCarriers.face.
Local Notation permits:=CommonFaceRadii.CommonFaceRadii.in_chamber.
Local Notation agreement:=CommonFaceRadii.CommonFaceRadii.shared_boundary.
Section Presentation.
Context `{Funext}{I N A D:Type}(L:I->Type){hA:IsHSet A}{hD:IsHSet D}.
Local Notation P:=(signed_axis_presentation I L).
Context (color:flag_vertex P->labels N A D)(adj:forall e,near(color(flag_src P e))(color(flag_tgt P e)))
 (n:flag_triangle P->N)(a:flag_triangle P->A)(d:flag_triangle P->D)
 (bounds:forall t k,bound(n t)(a t)(d t)(color(rank L t k))).
Definition compares (one:IsTrunc 1 (Join A D))(t:flag_triangle P)(z:Circle):=
 agreement (flag_src P) (flag_tgt P) color adj (a t) (d t)
 (flag_first P t) (flag_last P t) (flag_long P t) (flag_01 P t) (flag_12 P t) (flag_23 P t)
 (permits _ _ _ _ (bounds t first)) (permits _ _ _ _ (bounds t middle))
 (permits _ _ _ _ (bounds t last)) one z.
End Presentation.
Section Physical.
Context `{Univalence}(T:RotationTorsors.RotationTorsors.base)(i:RotationTorsors.RotationTorsors.axes T)
 (d:OctahedralOrbits.OctahedralOrbits.diagonals T).
Local Notation A:=(RotationTorsors.RotationTorsors.signs T i).
Local Notation D:=(DiagonalCharts.RotatingDiagonal.poles T d).
Local Definition one:IsTrunc 1 (Join A D).
Proof.
 refine (@Trunc_rec (-1) _ _ _ _ (OctahedralFrames.OctahedralFrames.sign_chart T i)). intro ea.
 pose (ed:=ea oE (DiagonalCharts.RotatingDiagonal.orientation_at_vertex T d i)^-1).
 exact (istrunc_equiv_istrunc _ ((equiv_functor_join ea ed)^-1 oE PlaneCofiber.to_square)).
Defined.
Local Ltac from_drawing:=let m:=eval cbv beta iota zeta delta [PhysicalFlagDrawing.PhysicalFlagDrawing.map]
 in (PhysicalFlagDrawing.PhysicalFlagDrawing.map T i d) in
 lazymatch m with ?start ?ha ?hd ?tag ?adj ?n ?a ?c ?bounds=>
 exact (@compares _ _ _ _ _ (RotationTorsors.RotationTorsors.signs T) ha hd tag adj n a c bounds one) end.
Definition on_triangle:=ltac:(from_drawing).
End Physical.
End PhysicalCommonFaceRadii.
