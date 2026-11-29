Require BinaryOctahedral.
From HoTT Require Import Basics Types HSet Truncations HFiber.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Algebra.AbGroups Require Import AbelianGroup Z.
From HoTT.Spaces Require Import Int.
Require Import CentralCoefficients OctahedralObstruction.
Require BinaryTriangleDetection.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.
Module BinaryExtensionSplitting.
Module D:=BinaryTriangleDetection.BinaryTriangleDetection.
Section Lift.
Context {A:AbGroup}{E:Group}(k:GroupHomomorphism A E)(q:GroupHomomorphism E BinaryOctahedral.BinaryOctahedral.group)
 (central:forall u x,k u*x=x*k u)(projects:forall u,q(k u)=mon_unit)
 (a c:E)(qa:q a=BinaryOctahedral.BinaryOctahedral.a)(qc:q c=BinaryOctahedral.BinaryOctahedral.c).
Let z:=(a*a)*(a*a).
Let p:=a*c.
Context (d e f v:A)(hd:(c*c)*c=k d)(he:p*p=k e*z)(hf:z*z=k f)(half:v*v=e).
Local Definition za:z*a=a*z.
Proof. symmetry. apply grp_commutes_op; apply grp_commutes_op; reflexivity. Defined.
Local Definition zc:z*c=c*z.
Proof.
 pose (ez:=ap (fun g=>inv(k e)*g) he @ grp_inv_V_gg (k e) z).
 assert (pc:p*(inv(k e)*(p*p))=(inv(k e)*(p*p))*p).
 { apply grp_commutes_op.
   - apply grp_commutes_inv. exact (central e p)^.
   - apply grp_commutes_op; reflexivity. }
 pose (zp:=ap (fun x=>x*p) ez^ @ pc^ @ ap (fun x=>p*x) ez).
 pose (ac:=grp_inv_V_gg a c).
 exact (ap (fun x=>z*x) ac^ @ grp_commutes_op z (inv a) p (grp_commutes_inv z a za) zp @ ap (fun x=>x*z) ac).
Defined.
Let value:=correction_eval d e f v.
Let weight:=grp_homo_compose k value.
Let lift:=corrected_binary_hom weight (fun w=>central (value w)) a c z idpath
 (hd @ ap k (first_defect d e f v)^)
 (he @ ap (fun x=>k x*z) (second_defect d e f v)^)
 (hf @ ap k (third_defect d e f v)^) za zc
 (ap k (correction_half d e f v half) @ grp_homo_unit k).
Definition split_given_half : {s:GroupHomomorphism BinaryOctahedral.BinaryOctahedral.group E & forall g,q(s g)=g}.
Proof.
 exists lift.
 refine (D.homs_on_generators (grp_homo_compose q lift) (@grp_homo_id BinaryOctahedral.BinaryOctahedral.group) _ _).
 - refine (ap q (grp_unit_r _) @ grp_homo_op q _ a @ _).
   exact (ap (fun x=>x*q a) (projects _) @ grp_unit_l (q a) @ qa).
 - refine (ap q (grp_unit_r _) @ grp_homo_op q _ c @ _).
   exact (ap (fun x=>x*q c) (projects _) @ grp_unit_l (q c) @ qc).
Defined.
End Lift.
End BinaryExtensionSplitting.
