From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Algebra.AbGroups Require Import AbelianGroup.
From HoTT.Homotopy Require Import EMSpace.
Require Import OrbitDimension OrbitCohomology TopOrbitTest ProjectivePlane.
Require MarkedUpperRestrictions VertexLinkDimension.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module MarkedFourthTest.
Definition combine `{Univalence}{E T J D:Type}{v:J->D}{r:E->T}
 (ext:SquareTopTests.SquareTopTests.diagonal_second v->
  forall (L:Type)(l:E->L)(A:AbGroup),loop_restrictions_surject l r K(A,4))
 (L:Type)(dL:dimension_at_most 2 L)(dT:dimension_at_most 3 T)
 (low:SquareTopTests.SquareTopTests.diagonal_second v)(l:E->L)(b:E):pushout_cohomology_test l r b 4.
Proof.
 intro A. split.
 - intros f g _. pose proof(dimension_null_at 2 dL (@isconnected_pred 2 _ (isconnected_em (G:=A) 3))(l b) f) as x.
   pose proof(dimension_null_at 3 dT (isconnected_em (G:=A) 3)(r b) g) as y. strip_truncations. exact(tr(x,y)).
 - exact(ext low L l A).
Defined.
Definition fourth `{Univalence}:=combine MarkedUpperRestrictions.MarkedUpperRestrictions.fourth
 real_projective_plane dimension_plane VertexLinkDimension.VertexLinkDimension.octahedral_frame_dimension.
End MarkedFourthTest.
