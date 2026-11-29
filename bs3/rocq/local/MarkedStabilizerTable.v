Require BinaryOctahedral OctahedralAction RotationTorsors.
From HoTT Require Import Basics Types HSet.
From HoTT.Algebra.Groups Require Import Group Subgroup.
From HoTT.Spaces.Finite Require Import Fin.
Require OctahedralOrbits.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.
Module MarkedStabilizerTable.
Module M:=OctahedralOrbits.OctahedralOrbits.
Module R:=RotationTorsors.RotationTorsors.
Definition eqb_of_equal {A:Type}`{DecidablePaths A}{x y:A}(h:x=y):BinaryOctahedral.BinaryOctahedral.eqb x y=true.
Proof. destruct h. unfold BinaryOctahedral.BinaryOctahedral.eqb. destruct (dec (x=x)) as [_|n];[reflexivity|contradiction (n idpath)]. Defined.
Section Action.
Context {G:Group}{A:Type}(act:G->A->A)(unit:forall a,act mon_unit a=a)
 (mul:forall g h a,act(g*h) a=act g(act h a))(g:G)(v:A).
Definition unfix_inverse (h:act(inv g) v=v):act g v=v:=
 ap (act g) h^ @ (mul g (inv g) v)^ @ ap (fun y=>act y v) (grp_inv_r g) @ unit v.
Definition fix_inverse (h:act g v=v):act(inv g) v=v:=
 ap (act(inv g)) h^ @ (mul (inv g) g v)^ @ ap (fun y=>act y v) (grp_inv_l g) @ unit v.
End Action.
Local Notation axis:=OctahedralAction.OctahedralAction.z_axis.
Local Notation diag:=M.main_diagonal.
Definition axis_mem (h:BinaryOctahedral.BinaryOctahedral.form)(p:R.act_axis (R.inverse(R.quotient h)) axis=axis):BinaryOctahedral.BinaryOctahedral.q16 h:=
 M.axis_stabilizer h @ eqb_of_equal (@unfix_inverse R.rotation_group _ R.act_axis (fun _=>idpath) R.axis_product _ _ p).
Definition axis_fix (h:BinaryOctahedral.BinaryOctahedral.form)(p:BinaryOctahedral.BinaryOctahedral.q16 h):R.act_axis (R.inverse(R.quotient h)) axis=axis:=
 @fix_inverse R.rotation_group _ R.act_axis (fun _=>idpath) R.axis_product _ _
 (BinaryOctahedral.BinaryOctahedral.eqb_sound _ _ ((M.axis_stabilizer h)^ @ p)).
Definition diag_mem (h:BinaryOctahedral.BinaryOctahedral.form)(p:M.act (R.inverse(R.quotient h)) diag=diag):BinaryOctahedral.BinaryOctahedral.dic3 h:=
 M.diagonal_stabilizer h @ eqb_of_equal (@unfix_inverse R.rotation_group _ M.act M.unit_action M.product_action _ _ p).
Definition diag_fix (h:BinaryOctahedral.BinaryOctahedral.form)(p:BinaryOctahedral.BinaryOctahedral.dic3 h):M.act (R.inverse(R.quotient h)) diag=diag:=
 @fix_inverse R.rotation_group _ M.act M.unit_action M.product_action _ _
 (BinaryOctahedral.BinaryOctahedral.eqb_sound _ _ ((M.diagonal_stabilizer h)^ @ p)).
End MarkedStabilizerTable.
