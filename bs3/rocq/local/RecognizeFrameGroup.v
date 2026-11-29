Require BinaryOctahedral.
From HoTT Require Import Basics Types HSet Truncations Pointed HFiber.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Homotopy Require Import HomotopyGroup.
Require Import MarkedCarrierUniverses RotationKernelAtFiber LocalFrameOrder.
Require MarkedBinaryRecognition SignedAxisKernel FlagKernelGenerator FamilyNormalGeneration.
Local Open Scope pointed_scope.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.
Module RecognizeFrameGroup.
Module S:=SignedAxisKernel.SignedAxisKernel.
Module F:=FlagKernelGenerator.FlagKernelGenerator.
Module C:=MarkedBinaryRecognition.MarkedBinaryRecognition.
Module R:=C.R.
Module O:=S.O.
Local Opaque S.incl.
Section Geometric.
Context `{Univalence}(t:flag_circle_frames R.origin).
Let q:=O.q t.
Let G:=Pi1 [S.W.octahedral_frames,(R.origin;t)].
Definition binary_frame_group :
  merely {i:GroupIsomorphism BinaryOctahedral.BinaryOctahedral.group G & forall s,q(i s)=R.quotient s}.
Proof.
 pose proof (S.kernel_generator t) as rg.
 pose proof (F.half_turn_lift t) as bg.
 strip_truncations. destruct rg as [g [ne [kg _]]], bg as [b [qb ne2]].
 pose (r:=S.incl t g). pose (p:=S.map_four (S.incl t) g).
 refine (C.from_marked_lifts q _ _ _ r b (S.fixed_inverse t g) qb ne2 _ _).
 - exact (FamilyNormalGeneration.onto R.rotation_group flag_circle_frames
     (fun u=>O.fiber_connected u) t).
 - exact (rotation_kernel_exponent R.rotation_group flag_circle_frames t (LocalFrameOrder.at_flag t)).
 - exact (rotation_kernel_only R.rotation_group flag_circle_frames t (LocalFrameOrder.at_flag t)).
 - exact (ap q p^ @ kg).
 - exact (fun h=>ne (p @ h)).
Defined.
End Geometric.
End RecognizeFrameGroup.
