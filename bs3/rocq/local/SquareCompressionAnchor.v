From HoTT Require Import Basics Types.
From HoTT.Colimits Require Import Coeq.
From HoTT.Homotopy Require Import Join.
Require SquareFlagCompression.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module SquareCompressionAnchor.
Section Flag.
Context `{Univalence} (T:RotationTorsors.RotationTorsors.base)
 (i:RotationTorsors.RotationTorsors.axes T) (d:OctahedralOrbits.OctahedralOrbits.diagonals T).
Local Notation j := (FlagNormalChart.FlagNormalChart.axis_flag_equator T i d).
Local Notation side := (FlagNormalChart.FlagNormalChart.sides T i d).
Local Notation raw b := (coeq (inr (side (inl b)))).
Definition computes (b:Bool):
 SquareFlagCompression.SquareFlagCompression.inverse_subdivision T i d (raw b) @
 SquareFlagCompression.SquareFlagCompression.at_normal T i d b = eissect j (joinl b).
Proof.
 pose (sub:=SquareFlagCompression.SquareFlagCompression.sub T i).
 pose (rel:=SquareFlagCompression.SquareFlagCompression.relabel T i d).
 pose (sm:=FlagNormalChart.FlagNormalChart.subdivision_join Bool (RotationTorsors.RotationTorsors.signs T i)).
 pose (z:=sm^-1 (joinl b)).
 refine (whiskerR (ap_compose rel^-1 sm (eissect sub (rel z))) _ @ _).
 refine ((ap_pp sm (ap rel^-1 (eissect sub (rel z))) (eissect rel z))^ @ _).
 exact (concat_p1 _)^.
Defined.
End Flag.
End SquareCompressionAnchor.
