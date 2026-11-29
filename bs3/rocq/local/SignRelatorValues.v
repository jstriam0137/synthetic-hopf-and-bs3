From HoTT Require Import Basics Types.
From HoTT.Algebra.Groups Require Import Group.
Require TwoGeneratorWord.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.
Module SignRelatorValues.
Module W:=TwoGeneratorWord.TwoGeneratorWord.
Section Signs.
Context {G K:Group}(k:GroupHomomorphism K G)(u:G)(v:K)(square:u*u=k v).
Let e:=@mon_unit G _.
Local Definition cancel_fourth (x:G):x*inv (x*x)=inv x.
Proof.
 exact (ap (fun y=>x*y) (grp_inv_op x x) @ grp_inv_g_Vg x (inv x)).
Defined.
Definition binary:W.value u e W.binary=k(inv v).
Proof. change ((u*e)*(u*e)*inv ((u*u)*(u*u))=k(inv v)).
 rewrite (grp_unit_r u). exact (cancel_fourth (u*u) @ ap inv square @ (grp_homo_inv k v)^).
Defined.
Definition axial_e:W.value e u W.axial_conjugate=k mon_unit.
Proof. change (((u*e)*inv u)*e=k mon_unit). rewrite !grp_unit_r,grp_inv_r. exact (grp_homo_unit k)^. Defined.
Definition axial_d:W.value e u W.axial_fourth=k v.
Proof. change ((u*u)*inv ((e*e)*(e*e))=k v).
 rewrite !grp_unit_l,grp_inv_unit,grp_unit_r. exact square.
Defined.
Definition global_e:W.value u u W.axial_conjugate=k v.
Proof. change (((u*u)*inv u)*u=k v). exact (ap (fun x=>x*u) (grp_inv_gg_V u u) @ square). Defined.
Definition global_d:W.value u u W.axial_fourth=k(inv v):=
 cancel_fourth (u*u) @ ap inv square @ (grp_homo_inv k v)^.
End Signs.
End SignRelatorValues.
