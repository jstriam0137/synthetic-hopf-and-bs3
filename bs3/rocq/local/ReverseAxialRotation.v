Require BinaryOctahedral OctahedralAction.
From HoTT Require Import Basics Types HSet.
From HoTT.Spaces.Finite Require Import Fin.
Require RotationTorsors.
Local Open Scope path_scope.
Module ReverseAxialRotation.
Module R:=RotationTorsors.RotationTorsors.
Module A:=OctahedralAction.OctahedralAction.
Local Existing Instance BinaryOctahedral.BinaryOctahedral.decidable_product.
Definition z:A.vertex:=(A.z_axis,true).
Definition reverse_turn:=R.quotient BinaryOctahedral.BinaryOctahedral.u.
Definition flip (g:R.rotation):=R.compose (R.compose (R.compose reverse_turn g) (R.inverse reverse_turn)) g.
Local Definition test (g:R.rotation):Bool:=
  if BinaryOctahedral.BinaryOctahedral.eqb (R.act g z) z then BinaryOctahedral.BinaryOctahedral.eqb (flip g) R.identity else true.
Local Definition table_ok:R.all_rot test=true.
Proof. reflexivity. Qed.
Definition reverses (g:R.rotation)(h:R.act g z=z):flip g=R.identity.
Proof. pose proof (R.all_rot_sound test table_ok g) as p. unfold test in p. unfold BinaryOctahedral.BinaryOctahedral.eqb at 1 in p.
 destruct (dec (R.act g z=z)) as [_|n];[exact (BinaryOctahedral.BinaryOctahedral.eqb_sound _ _ p)|contradiction (n h)]. Defined.
End ReverseAxialRotation.
