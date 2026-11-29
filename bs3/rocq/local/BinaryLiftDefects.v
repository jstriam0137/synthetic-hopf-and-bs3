From HoTT Require Import Basics Types HSet.
From HoTT.Algebra.Groups Require Import Group.
Require BinaryOctahedral.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.
Module BinaryLiftDefects.
Section Defects.
Context {G:Group}(q:GroupHomomorphism G BinaryOctahedral.BinaryOctahedral.group)(a c:G)(qa:q a=BinaryOctahedral.BinaryOctahedral.a)(qc:q c=BinaryOctahedral.BinaryOctahedral.c).
Let z:=(a*a)*(a*a).
Let p:=a*c.
Definition ker_d:q ((c*c)*c)=mon_unit.
Proof. exact (grp_homo_op q (c*c) c @ ap011 BinaryOctahedral.BinaryOctahedral.multiply (grp_homo_op q c c @ ap011 BinaryOctahedral.BinaryOctahedral.multiply qc qc) qc). Defined.
Let a2:=grp_homo_op q a a @ ap011 BinaryOctahedral.BinaryOctahedral.multiply qa qa.
Let a4:=grp_homo_op q (a*a) (a*a) @ ap011 BinaryOctahedral.BinaryOctahedral.multiply a2 a2.
Let ac:=grp_homo_op q a c @ ap011 BinaryOctahedral.BinaryOctahedral.multiply qa qc.
Definition ker_e:q ((p*p)*inv z)=mon_unit.
Proof. exact (grp_homo_op q (p*p) (inv z) @ ap011 BinaryOctahedral.BinaryOctahedral.multiply
  (grp_homo_op q p p @ ap011 BinaryOctahedral.BinaryOctahedral.multiply ac ac) (grp_homo_inv q z @ ap BinaryOctahedral.BinaryOctahedral.inverse a4)). Defined.
Definition ker_f:q (z*z)=mon_unit:=grp_homo_op q z z @ ap011 BinaryOctahedral.BinaryOctahedral.multiply a4 a4.
End Defects.
End BinaryLiftDefects.
