From HoTT Require Import Basics Types HSet.
From HoTT.Spaces.Finite Require Import Fin.
Require RotationTorsors BinaryOctahedral ReverseAxialRotation.
Local Open Scope path_scope.
Module PoleRotationPowers.
Module R:=RotationTorsors.RotationTorsors.
Local Notation z:=ReverseAxialRotation.ReverseAxialRotation.z.
Local Existing Instance BinaryOctahedral.BinaryOctahedral.decidable_product.
Definition fourth (g:R.rotation):=R.compose (R.compose g g) (R.compose g g).
Local Definition test (g:R.rotation):Bool:=
  if BinaryOctahedral.BinaryOctahedral.eqb (R.act (R.inverse g) z) z then
    andb (BinaryOctahedral.BinaryOctahedral.eqb (R.act g z) z) (BinaryOctahedral.BinaryOctahedral.eqb (fourth g) R.identity) else true.
Local Definition table_ok:R.all_rot test=true.
Proof. reflexivity. Qed.
Definition fixes_and_fourth (g:R.rotation)(h:R.act (R.inverse g) z=z):
  (R.act g z=z)*(fourth g=R.identity).
Proof. pose proof (R.all_rot_sound test table_ok g) as k. unfold test in k.
 unfold BinaryOctahedral.BinaryOctahedral.eqb at 1 in k. destruct (dec (R.act (R.inverse g) z=z)) as [_|n].
 - destruct (BinaryOctahedral.BinaryOctahedral.both_true _ _ k) as [p q]. exact (BinaryOctahedral.BinaryOctahedral.eqb_sound _ _ p,BinaryOctahedral.BinaryOctahedral.eqb_sound _ _ q).
 - contradiction (n h).
Defined.
End PoleRotationPowers.
