Require BinaryOctahedral.
Require OctahedralAction.
From HoTT Require Import Basics Types HSet Pointed Truncations HFiber.
From HoTT.Algebra.Groups Require Import Group Subgroup.
From HoTT.Homotopy Require Import HomotopyGroup.
Require Import WindingPushout CoverStabilizer TorsorFundamentalGroup
  ProjectivePlane UniversalAxis PolarSignDetection.
Require AxialSignMap AxialSignCriterion.
Local Open Scope pointed_scope.
Local Open Scope path_scope.
Module AxialChartSquare.
Module A:=AxialSignMap.AxialSignMap.
Module C:=AxialSignCriterion.AxialSignCriterion.
Module R:=C.R.
Local Opaque A.O.axial A.O.coordinate_pole_labels R.rotation_group.
Local Notation pi_map:=WindingPushout.group_action_on_paths.
Section Chart.
Context `{Univalence}.
Definition marked:=A.P.marked A.O.axial.
Definition frame_family:=ltac:(let k:=type of marked in lazymatch k with ?U -> _ =>
  let U':=eval hnf in U in lazymatch U' with @sig ?X _ =>
  let X':=eval hnf in X in lazymatch X' with @sig _ ?F=>exact F end end end).
Let I:=fun x:sig frame_family=>R.axes x.1.
Definition plane_map (x:sig I):real_projective_plane:=polar_frame_plane (marked x).
Context (t:frame_family R.origin).
Let w:=(R.origin;t):sig frame_family.
Let q:=grp_homo_compose (torsor_pi_read R.rotation_group) (pi_map (@pr1 R.base frame_family) w).
Let z:=R.axes_at_origin^-1 OctahedralAction.OctahedralAction.z_axis.
Let a:=(w;z):sig I.
Let marks:=fun x:sig I=>R.signs x.1.1 x.2.
Let K:=Pi1 [sig I,a].
Let T:=Pi1 [real_projective_plane,plane_map a].
Let h:GroupHomomorphism K T:=pi_map plane_map a.
Local Definition surjects:forall y,merely(hfiber h y).
Proof. exact (A.onto a). Defined.
Local Definition signed_kernel (sv:marks a)(p:Pi1 [sig marks,(a;sv)]):
  h(inclusion marks a sv p)=mon_unit.
Proof. exact (A.kernel (a;sv) p). Defined.
Context (e:GroupIsomorphism BinaryOctahedral.BinaryOctahedral.group (Pi1 [sig frame_family,w]))(over:forall x,q(e x)=R.quotient x)
  (us:GroupIsomorphism K BinaryOctahedral.BinaryOctahedral.q16)(below:forall g,(us g).1=grp_iso_inverse e (inclusion I w z g)).
Local Opaque plane_map surjects signed_kernel.
Definition axial (ls:GroupIsomorphism T C.S.sign_group):=
 @C.axial H frame_family t e over us below T h surjects signed_kernel ls.
Definition with_plane_chart:merely {ls:GroupIsomorphism T C.S.sign_group &
  forall g,ls(h g)=C.S.axial_character(us g)}.
Proof.
  refine (Trunc_functor (-1) _ (plane_group_two (plane_map a))). intro two.
  pose (ls:=C.C.sign_isomorphism T two). exact (ls;axial ls).
Defined.
End Chart.
End AxialChartSquare.
