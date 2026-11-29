Require BinaryOctahedral OctahedralAction.
From HoTT Require Import Basics Types HSet.
From HoTT.Spaces.Finite Require Import Fin.
From HoTT.Algebra.Groups Require Import Group.
Require RotationTorsors OctahedralOrbits ReverseAxialRotation.
Local Open Scope path_scope.
Module TriangleRotationLifts.
Module R:=RotationTorsors.RotationTorsors.
Module M:=OctahedralOrbits.OctahedralOrbits.
Local Notation z:=ReverseAxialRotation.ReverseAxialRotation.z.
Local Existing Instance BinaryOctahedral.BinaryOctahedral.decidable_product.
Definition quarter:=R.quotient BinaryOctahedral.BinaryOctahedral.a.
Definition edge:=R.quotient BinaryOctahedral.BinaryOctahedral.u.
Definition third:=R.quotient BinaryOctahedral.BinaryOctahedral.c.
Local Definition options (g:R.rotation):Bool:=
 if BinaryOctahedral.BinaryOctahedral.eqb (R.act (R.inverse g) z) z then
 orb (BinaryOctahedral.BinaryOctahedral.eqb (R.compose g g) R.identity)
 (orb (BinaryOctahedral.BinaryOctahedral.eqb g quarter) (BinaryOctahedral.BinaryOctahedral.eqb g (R.inverse quarter))) else true.
Local Lemma table:R.all_rot options=true. Proof. reflexivity. Qed.
Local Definition either_eq (r s t:R.rotation)
 (h:orb (BinaryOctahedral.BinaryOctahedral.eqb r s) (BinaryOctahedral.BinaryOctahedral.eqb r t)=true):sum (r=s) (r=t).
Proof. unfold BinaryOctahedral.BinaryOctahedral.eqb in h. destruct (dec (r=s)) as [p|p].
 - exact (inl p).
 - destruct (dec (r=t)) as [q|q];[exact (inr q)|discriminate h].
Defined.
Definition quarter_options (g:R.rotation)(f:R.act (R.inverse g) z=z)(n:R.compose g g<>R.identity):
 sum (g=quarter) (g=R.inverse quarter).
Proof.
 pose proof (R.all_rot_sound options table g) as e. unfold options in e.
 unfold BinaryOctahedral.BinaryOctahedral.eqb at 1 in e. destruct (dec (R.act (R.inverse g) z=z)) as [p|p];[|contradiction (p f)].
 unfold BinaryOctahedral.BinaryOctahedral.eqb at 1 in e. destruct (dec (R.compose g g=R.identity)) as [b|b];[contradiction (n b)|].
 exact (either_eq _ _ _ e).
Defined.
Definition flag_options (g:R.rotation)
 (a:R.act_axis (R.inverse g) OctahedralAction.OctahedralAction.z_axis=OctahedralAction.OctahedralAction.z_axis)
 (d:M.act (R.inverse g) M.main_diagonal=M.main_diagonal):sum (g=R.identity) (g=edge).
Proof.
 pose proof (M.flag_stabilizer (R.inverse g)) as e. rewrite a,d in e.
 assert (v:orb (BinaryOctahedral.BinaryOctahedral.eqb (R.inverse g) R.identity) (BinaryOctahedral.BinaryOctahedral.eqb (R.inverse g) edge)=true).
 { exact e^. }
 destruct (either_eq _ _ _ v) as [p|p].
 - left. exact ((@grp_inv_inv R.rotation_group g)^ @ ap R.inverse p).
 - right. exact ((@grp_inv_inv R.rotation_group g)^ @ ap R.inverse p).
Defined.
Definition conjugator:=R.quotient (BinaryOctahedral.BinaryOctahedral.elt 1 0 2).
Definition conjugate_edge : R.compose (R.compose conjugator edge) (R.inverse conjugator)=R.compose quarter third := idpath.
Definition third_order : R.compose (R.compose third third) third=R.identity:=idpath.
End TriangleRotationLifts.
