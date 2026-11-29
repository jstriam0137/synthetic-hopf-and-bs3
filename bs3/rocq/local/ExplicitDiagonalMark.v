From HoTT Require Import Basics Types HSet.
From HoTT.Colimits Require Import Coeq GraphQuotient.
From HoTT.Homotopy Require Import Join.
Require ExplicitDiagonalSetup.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module ExplicitDiagonalMark.
Section Mark.
Context `{Univalence}(T:RotationTorsors.RotationTorsors.base)
 (i:RotationTorsors.RotationTorsors.axes T)(d:OctahedralOrbits.OctahedralOrbits.diagonals T).
Local Opaque HexagonMonodromy.HexagonMonodromy.sub HexagonMonodromy.HexagonMonodromy.b
 FlagNormal.FlagNormal.normal_sign FlagSharedNormal.FlagSharedNormal.normal_is_mixed.
(** The first polygon node is the shared normal of the marked flag. *)
Definition positive:ExplicitDiagonalSetup.ExplicitDiagonalSetup.positive_type T i d.
Proof.
 unfold ExplicitDiagonalSetup.ExplicitDiagonalSetup.positive_type.
 reflexivity.
Defined.
End Mark.
End ExplicitDiagonalMark.
