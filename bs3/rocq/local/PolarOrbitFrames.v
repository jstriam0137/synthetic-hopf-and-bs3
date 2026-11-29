Require OctahedralAction.
From HoTT Require Import Basics Types HSet Pointed Truncations.
From HoTT.Colimits Require Import Pushout.
From HoTT.Homotopy Require Import Join.
Require Import SpinAxis ProjectivePlane.
Require SimpleConnectivityAtChart SmallFrameTruncation
  FlagPolarComparison FlagFrameIsotopy OrientedAxisLoops.
Local Open Scope pointed_scope.
Local Open Scope path_scope.

Module PolarOrbitFrames.
Module S:=SimpleConnectivityAtChart.SimpleConnectivityAtChart.
Module R:=S.O.R.
Module M:=S.M.
Local Notation normal_chart:=FlagPolarComparison.FlagPolarComparison.normal_frame_equivalence.
Local Notation pair_of_signs:=FlagPolarComparison.FlagPolarComparison.sign_pair.
Local Opaque R.rotation_group R.axes_at_origin M.diagonals_at_origin R.signs_at_origin.

Section Geometry.
Context `{Univalence}.
(** Read the frame family from the checked projection, retaining its
    universe instance when defining all the marked spaces. *)
Definition family:=ltac:(let c:=type of (@S.connected H) in lazymatch c with
  forall _, IsConnected _ (@Pushout _ _ ?X _ _) =>
  let X':=eval hnf in X in lazymatch X' with @sig _ ?F=>exact F end end).
Let z:=R.axes_at_origin^-1 OctahedralAction.OctahedralAction.z_axis.
Let d:=M.diagonals_at_origin^-1 M.main_diagonal.

Local Definition normal_frame (T:two_point_sets)(s:T.1):
  axis_frames (FlagFrameIsotopy.common_normal_antipode T).
Proof.
  exists (joinl true).
  exact (ap (@tr 2 _) (jglue true (joinl s) @ (jglue false (joinl s))^)).
Defined.

(** A meridian through the positive axial sign is a tangent direction
    from the positive normal to its antipode. *)
Definition frame:family R.origin:=
  (normal_chart R.origin z d)^-1 (normal_frame (pair_of_signs R.origin z) ((R.signs_at_origin z)^-1 true)).
Definition fiber_connected (t:R.base):IsConnected (Tr 0) (family t):=
  OrientedAxisLoops.OrientedAxisLoops.fiber_connected t.
Definition one_fiber (t:R.base):IsTrunc 1 (Tr 2 (family t)).
Proof.
  destruct t as [t p]. strip_truncations. destruct p.
  exact (SmallFrameTruncation.SmallFrameTruncation.one_truncation R.origin z d).
Defined.

End Geometry.
End PolarOrbitFrames.
