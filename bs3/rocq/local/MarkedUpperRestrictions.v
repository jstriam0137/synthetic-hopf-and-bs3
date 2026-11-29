From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Colimits Require Import Pushout.
From HoTT.Algebra.AbGroups Require Import AbelianGroup.
From HoTT.Homotopy Require Import EMSpace.
Require Import OrbitCohomology OrbitDimension ProjectivePlane.
Require SquareTopTests FrameChamberSquare.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Set Universe Minimization ToSet.
Module MarkedUpperRestrictions.
Module W:=OctahedralFrames.OctahedralFrames.
Local Opaque W.frames_at W.R.rotation_group W.R.axes W.M.diagonals.
Section Geometry.
Context `{Univalence}.
Definition fourth:=SquareTopTests.SquareTopTests.fourth FrameChamberSquare.FrameChamberSquare.solve
 FrameGenerators.FrameGenerators.available.
Definition diagonal_second:=SquareTopTests.SquareTopTests.diagonal_second (W.M.flag_diagonal W.frames_at).
Definition third:=SquareTopTests.SquareTopTests.third FrameChamberSquare.FrameChamberSquare.joint
 FrameGenerators.FrameGenerators.available (J:=W.M.flags W.frames_at)
 (W.M.flag_axis W.frames_at)(W.M.flag_diagonal W.frames_at)(fun _=>1)
 (L:=real_projective_plane) dimension_plane.
End Geometry.
End MarkedUpperRestrictions.
