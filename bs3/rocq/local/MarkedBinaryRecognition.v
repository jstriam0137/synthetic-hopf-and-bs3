Require BinaryOctahedral.
From HoTT Require Import Basics Types HSet Truncations HFiber.
From HoTT.Algebra.Groups Require Import Group.
Require BinaryCoverRecognition TriangleRotationLifts ReverseAxialRotation.
Local Open Scope path_scope.
Local Open Scope mc_mult_scope.

Module MarkedBinaryRecognition.
Module C:=BinaryCoverRecognition.BinaryCoverRecognition.
Module R:=C.R.
Module T:=C.T.
Local Notation pole:=ReverseAxialRotation.ReverseAxialRotation.z.
Section Recognition.
Context `{Funext}{G:Group}(q:GroupHomomorphism G R.rotation_group)
 (onto:forall g,merely(hfiber q g))
 (exponent:forall g,q g=mon_unit -> g*g=mon_unit)
 (only:forall k z,q k=mon_unit -> q z=mon_unit -> z<>mon_unit ->
     merely ((k=mon_unit)+(k=z))%type)
 (r b:G)(fixes:R.act (R.inverse (q r)) pole=pole)
 (qb:q b=T.edge)(ne2:b*b<>mon_unit).
Let z:=(r*r)*(r*r).
Context (kz:q z=mon_unit)(ne:z<>mon_unit).
Let zz:=exponent z kz.
Local Definition lifted_quarter:{a:G & prod (q a=T.quarter) ((a*a)*(a*a)=z)}.
Proof.
 assert (ns:R.compose (q r) (q r)<>R.identity).
 { intro e. exact (ne (exponent (r*r) (grp_homo_op q r r @ e))). }
 destruct (T.quarter_options (q r) fixes ns) as [p|p].
 - exact (r;(p,idpath)).
 - exists (inv r). split.
   + exact (grp_homo_inv q r @ ap R.inverse p @ @grp_inv_inv R.rotation_group T.quarter).
   + assert (iz:inv z=z).
     { exact ((grp_unit_r (inv z))^ @ ap (fun u=>inv z*u) zz^ @
         grp_assoc (inv z) z z @ ap (fun u=>u*z) (grp_inv_l z) @ grp_unit_l z). }
     refine (_ @ iz). unfold z. rewrite !grp_inv_op. reflexivity.
Defined.
Definition from_marked_lifts:merely {i:GroupIsomorphism BinaryOctahedral.BinaryOctahedral.group G & forall s,q (i s)=R.quotient s}.
Proof.
 destruct lifted_quarter as [a [qa a4]].
 assert (kb:q (b*b)=mon_unit) by exact (grp_homo_op q b b @ ap011 R.compose qb qb).
 pose proof (only (b*b) z kb kz ne) as opts. strip_truncations.
 destruct opts as [p|p]. { contradiction (ne2 p). }
 exact (C.recognition q onto z kz ne zz (fun k h=>only k z h kz ne) a b qa qb a4 p).
Defined.
End Recognition.
End MarkedBinaryRecognition.
