From HoTT Require Import Basics Types Pointed Truncations Colimits.Pushout.
From HoTT.Algebra.AbGroups Require Import AbelianGroup.
From HoTT.Homotopy Require Import EMSpace.
Require Import TopOrbitTest OrbitDimension OrbitCohomology MarkedDimension ProjectivePlane.
Require VertexLinkDimension TopRestrictionDifference.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

(** Give the restriction calculation first so that the carrier universes
    of the entire span are inferred from a single geometric construction. *)
Definition fifth_test_from_span `{Univalence}{J U V:Type}{u:J->U}{v:J->V}
  (sur:forall (A:AbGroup)(z:K(A,5)),loop_restrictions_surject u v (z=z))
  (du:dimension_at_most 3 U)(dv:dimension_at_most 3 V){L W:Type}
  (dl:dimension_at_most 2 L)(dw:dimension_at_most 3 W)(r:Pushout u v->W)
  (l:Pushout u v->L)(b:J)(a:Pushout u v):pushout_cohomology_test l r a 5 :=
  fifth_from_third_difference u v b l r a du dv dl dw sur.

Module MarkedTopTests.
Module D:=MarkedDimension.MarkedDimension.
Module W:=D.W.
Module M:=W.M.
Local Opaque dimension_at_most loop_restrictions_surject pushout_cohomology_test.
Local Opaque W.frames_at W.R.rotation_group W.R.axes M.diagonals.
Section Tests.
Context `{Univalence}.
Local Definition dimension:=VertexLinkDimension.VertexLinkDimension.octahedral_frame_dimension.
Local Definition axdim : dimension_at_most 3 W.coordinate_axis_frames :=
  dimension_finite_cover 3 (fun w:W.octahedral_frames=>W.R.axes w.1)
    (fun w=>D.axes_finite w.1) dimension.
Local Definition dgdim : dimension_at_most 3 W.diagonal_frames :=
  dimension_finite_cover 3 (fun w:W.octahedral_frames=>M.diagonals w.1)
    (fun w=>D.diagonals_finite w.1) dimension.
Definition for_actual_difference := fifth_test_from_span
 TopRestrictionDifference.TopRestrictionDifference.fifth_difference.
Definition for_actual_dimensions := for_actual_difference axdim dgdim.
Definition fifth_test := for_actual_dimensions real_projective_plane W.octahedral_frames
  dimension_plane dimension W.forget_marks.
End Tests.
End MarkedTopTests.
