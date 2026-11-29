From HoTT Require Import Basics Types HSet Pointed Truncations HFiber.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Homotopy Require Import HomotopyGroup.
Require Import PolarCharacterLaws CoverLoopFunctor CoverStabilizer WindingPushout UniversalAxis PolarSignDetection.
Require ConcretePolarConnectivity OctahedralPolarCharts MarkedPoleCover.
Local Open Scope mc_mult_scope.
Local Open Scope pointed_scope.
Local Open Scope path_scope.
Module AxialSignMap.
Module C:=ConcretePolarConnectivity.ConcretePolarConnectivity.
Module P:=MarkedPoleCover.MarkedPoleCover.
Module O:=OctahedralPolarCharts.OctahedralPolarCharts.
Module R:=P.R.
Local Notation pi_map:=WindingPushout.group_action_on_paths.
Local Opaque O.axial O.coordinate_pole_labels.
Section Axis.
Context `{Univalence}.
Definition to_polar_onto:=polar_map_onto _ (P.marked O.axial) C.labels_connected.
Definition onto (a:P.W.coordinate_axis_frames):=
 post_map_onto (P.marked O.axial) polar_frame_plane a (to_polar_onto a).
Let marked:=P.marked O.axial.
Let U:=ltac:(let T:=type of marked in lazymatch T with ?A -> _ => exact A end).
Let marks:=fun x:U=>R.signs x.1.1 x.2.
Let forget:=@pr1 U marks.
Local Definition labeled (z:sig marks):(polar_forget_signs(marked(forget z))).1:=
 O.coordinate_pole_labels _ _ z.2.
Definition kernel (s:sig marks)(g:Pi1[sig marks,s]):
 pi_map (polar_frame_plane o marked) s.1 (pi_map forget s g)=mon_unit.
Proof.
 assert (h:pi_map (marked o forget) s g=mon_unit).
 { apply (polar_map_kills _ (marked o forget) s). intro p.
   exact ((ap_compose (marked o forget) polar_forget_signs p)^ @ labeled_paths _ labeled s p). }
 refine ((pi_compose_on_classes marked polar_frame_plane s.1 (pi_map forget s g))^ @ _).
 exact (ap (pi_map polar_frame_plane _) (pi_compose_on_classes forget marked s g @ h)
   @ grp_homo_unit (pi_map polar_frame_plane _)).
Defined.
End Axis.
End AxialSignMap.
