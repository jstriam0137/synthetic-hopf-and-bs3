From HoTT Require Import Basics Types HSet Truncations Pointed.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Homotopy Require Import HomotopyGroup.
Require Import MarkedCarrierUniverses TangentLoopCount SpinAxis HopfSpinLift.
Require OctahedralFrames RotationSpin.
Local Open Scope pointed_scope.
Local Open Scope path_scope.
Module LocalFrameOrder.
Module W:=OctahedralFrames.OctahedralFrames.
Module R:=W.R.
Module S:=RotationSpin.RotationSpin.
Section Order.
Context `{Univalence}.
Definition at_flag (x:flag_circle_frames R.origin):merely (Pi1 [flag_circle_frames R.origin,x]<~>Bool).
Proof.
 refine (tangent_pi_two _ _ (tr (tr o W.sphere_at_origin)) (tr (W.sphere_at_origin;1)) _ x).
 exact (S.norm R.origin _).
Defined.
Definition at_pole (x:signed_circle_frames R.origin):merely (Pi1 [signed_circle_frames R.origin,x]<~>Bool).
Proof.
 refine (tangent_pi_two _ _ (tr (tr o W.sphere_at_origin)) (tr (W.sphere_at_origin;1)) _ x).
 exact (S.norm R.origin _).
Defined.
End Order.
End LocalFrameOrder.
