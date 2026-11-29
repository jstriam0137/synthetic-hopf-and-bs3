From HoTT Require Import Basics Types HSet Pointed Truncations.
From HoTT.Colimits Require Import Pushout.
From HoTT.Algebra.AbGroups Require Import AbelianGroup.
From HoTT.Homotopy Require Import EMSpace.
Require Import OrbitCohomology.
Require MarkedCoverDegrees OneChamberAddition.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Set Universe Minimization ToSet.
Module TopRestrictionDifference.
Module B:=MarkedBaseConnectivity.MarkedBaseConnectivity.
Module W:=OctahedralFrames.OctahedralFrames.
Local Notation flags:=MarkedCoverDegrees.MarkedCoverDegrees.origin.
Local Notation P:=FlagOrbits.FlagOrbits.presentation.
Local Notation Q:=OctahedralDimension.OctahedralDimension.direction.
Local Notation ori:=FrameOrientation.FrameOrientation.direction_orientation.
Local Notation pos:=ChamberSigns.ChamberSigns.positive.
Local Notation fb:=MarkedCoverDegrees.MarkedCoverDegrees.both_finite.
Local Notation fa:=MarkedCoverDegrees.MarkedCoverDegrees.a_finite.
Local Notation fd:=MarkedCoverDegrees.MarkedCoverDegrees.d_finite.
Section Frames.
Context `{Univalence}.
Local Notation "'Tot' M" :=(FlagTopCochains.FlagTopCochains.total
 (FrameTopCohomology.FrameTopCohomology.presentation M)(FrameTopCohomology.FrameTopCohomology.tangent M)) (at level 10).
Definition enter (M:W.R.base->Type)(x:{w:W.octahedral_frames & M w.1}):Tot M:=((x.1.1;x.2);x.1.2).
Definition leave (M:W.R.base->Type)(x:Tot M):{w:W.octahedral_frames & M w.1}:=((x.1.1;x.2);x.1.2).
Definition difference (Y:Type)(cy:IsConnected(Tr 3) Y):
 loop_restrictions_surject (W.M.flag_axis W.frames_at)(W.M.flag_diagonal W.frames_at) Y.
Proof.
 intros z g. pose (Z:=Build_pType Y z). pose(X:=loops Z).
 pose(cx:=@isconnected_paths _ 2 Y cy z z).
 pose(cl:=@isconnected_paths _ 1 X cx (point X)(point X)).
 pose proof FrameGenerators.FrameGenerators.available as c. strip_truncations.
 pose proof (FrameGenerators.FrameGenerators.represents c B.both fb X B.flag_base_connected cx cl flags (g o leave B.both)) as v.
 strip_truncations. destruct v as [w h].
 pose (ar:=ChamberCoverCounts.ChamberCoverCounts.axis flags). pose(dr:=ChamberCoverCounts.ChamberCoverCounts.diagonal flags).
 pose (a:=MarkedCoverDegrees.MarkedCoverDegrees.chamber c X W.R.axes fa ar w).
 pose (d:=MarkedCoverDegrees.MarkedCoverDegrees.chamber c X W.M.diagonals fd dr w).
 pose proof (MarkedCoverDegrees.MarkedCoverDegrees.axis_degree c X ar w) as ha.
 pose proof (MarkedCoverDegrees.MarkedCoverDegrees.diagonal_degree c X dr w) as hd.
 strip_truncations. apply tr. exists (fun v=>(a(enter W.R.axes v))^),(fun v=>(d(enter W.M.diagonals v))^).
 intros [[t y] [j k]].
 pose(e:=enter B.both ((t;y);(j,k))).
 refine(apD10 h e @ _).
 refine(OneChamberAddition.OneChamberAddition.difference P Q ori (@pr1 _ B.both) pos c Z
 (FrameTopCohomology.FrameTopCohomology.chamber_indices B.both fb) flags w e @ _).
 apply concat2.
 - refine((apD10 ha e)^ @ _). exact(inv_V _)^.
 - exact(ap inverse (apD10 hd e)^).
Defined.
Definition fifth_difference (A:AbGroup)(z:K(A,5)):
 loop_restrictions_surject (W.M.flag_axis W.frames_at)(W.M.flag_diagonal W.frames_at) (z=z):=
 difference (z=z) (@isconnected_paths _ 3 _ (isconnected_em (G:=A) 4) z z).
End Frames.
End TopRestrictionDifference.
