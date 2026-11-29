From HoTT Require Import Basics Types Truncations HSet.
From HoTT.Spaces.Finite Require Import Finite.
From HoTT.Homotopy Require Import Join.
Require Import FlagCells SignedFlags AxisCharts DiagonalCharts.
Require ThreeRayFlagMap FlagNormalGraphBeta.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module PhysicalFlagDrawing.
Import ThreeRaySegments.ThreeRaySegments.
Section Flag.
Context `{Univalence} (T:RotationTorsors.RotationTorsors.base)(i:RotationTorsors.RotationTorsors.axes T)
 (d:OctahedralOrbits.OctahedralOrbits.diagonals T).
Local Notation L := (RotationTorsors.RotationTorsors.signs T).
Local Notation P := (signed_axis_presentation (RotationTorsors.RotationTorsors.axes T) L).
Local Existing Instance DiagonalCharts.RotatingDiagonal.finite_axes.
Local Existing Instance DiagonalCharts.RotatingDiagonal.finite_poles.
Local Notation inh := (DiagonalCharts.RotatingDiagonal.axes_inhabited T).
Local Notation other := (DiagonalCharts.RotatingDiagonal.others_exist T).
Local Notation side := (DiagonalCharts.RotatingDiagonal.side_at T d).
Local Notation bit := (SquareTriangleSectors.SquareTriangleSectors.normal_bit T i d).
Local Notation north := (SquareTriangleSectors.SquareTriangleSectors.face_bit T i d).
Local Notation axis := (CapFlagCarriers.CapFlagCarriers.which_i i L).
Local Notation diagonal := (CapFlagCarriers.CapFlagCarriers.which_d L side).
Local Notation priority := (CapFlagCarriers.CapFlagCarriers.axial_first i inh other L side bit).
Local Notation rank := (CapFlagCarriers.CapFlagCarriers.rank_vertex L).
Local Notation hA := (FlagNormalGraphBeta.FlagNormalGraphBeta.hset T i).
Local Notation signs := (FlagNormalGraphBeta.FlagNormalGraphBeta.inhabited T).
Local Instance set_ax:IsHSet (L i):=hA.
Definition incident (e:flag_edge P):adjacent (priority(flag_src P e)) (priority(flag_tgt P e)).
Proof.
 refine (@Trunc_rec (-1) _ _ (adjacent_prop _ _) _ (OctahedralCarriers.OctahedralCarriers.edge_bounds
    i inh other L signs side bit e)).
 intros [n [s [u check]]]. exact (same_face n s u _ _ (check (true,true)) (check (false,true))).
Defined.
Definition bounded (t:flag_triangle P)(k:CapFlagCarriers.CapFlagCarriers.rank):
 bound (north t) (axis t) (diagonal t) (priority(rank t k)) :=
 fst (CapFlagCarriers.CapFlagCarriers.triangle_labels i inh other L side bit t k).
Definition map := ThreeRayFlagMap.ThreeRayFlagMap.realization L priority incident north axis diagonal bounded.
Definition normal (b:Bool):
 map (ColoredCaps.ColoredCaps.flag_point P (SquareTriangleSectors.SquareTriangleSectors.normal_vertex T i d b))=
 @joinl Bool (Join (L i) (DiagonalCharts.RotatingDiagonal.poles T d)) b :=
 ap ray (FlagNormalGraphBeta.FlagNormalGraphBeta.normal_color T i d b true).
End Flag.
End PhysicalFlagDrawing.
