Require BinaryOctahedral.
From HoTT Require Import Basics Types HSet Pointed Truncations.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Algebra.AbGroups Require Import AbelianGroup.
From HoTT.Homotopy Require Import ClassifyingSpace EMSpace.
Require Import BasedDoubleAction WordResidue.
Require WordClassDetection ClassExtension.
Local Open Scope pointed_scope.
Local Open Scope path_scope.
Module ConcreteWordResidues.
Module D:=WordClassDetection.WordClassDetection.
Module S:=WordResidue.WordResidue.
Module R:=S.R.
Module C:=S.C.
Module J:=S.J.
Module E:=ClassExtension.ClassExtension.
Section Coefficients.
Context `{Univalence}(A:AbGroup).
Let Z:=K(A,3).
Let Y:=loops Z.
Definition ty:IsTrunc 2 Y:=@istrunc_paths _ 2 (istrunc_em (G:=A)(n:=3)) _ _.
Definition cy:IsConnected (Tr 1) Y:=@isconnected_paths _ 1 _ (isconnected_em (G:=A) 2) _ _.
Definition coeffs:AbGroup:=E.coefficient_group D.R.sign_group Y ty (fun _=>point Y).
Let K:=coeffs.
Definition single (v:K)(_ :Unit):K:=v.
Local Definition scalar_diff (d e:K)(_:Unit):(e^ @ d)=@sg_op K _ d (inv e):=eckmann_hilton _ _.
Definition double (v:K*K)(b:Bool):K:=if b then fst v else snd v.
Definition read_pair (d:Bool->K):K*K:=(d true,d false).
Local Definition recover (d:Bool->K)(i:Bool):double(read_pair d)i=d i.
Proof. destruct i; reflexivity. Defined.
Local Definition pair_diff (d e:K*K)(i:Bool):(double e i)^ @ double d i=
 double(@sg_op (grp_prod K K) _ d (@inv (grp_prod K K) _ e)) i.
Proof. destruct i; apply eckmann_hilton. Defined.
Definition cyclic:=S.residue D.R.sign_group false true D.sign_words D.sign_rel A cy K single (fun d=>d tt)
 (fun d i=>match i with tt=>idpath end) scalar_diff
 (fun z d w h=>D.sign_null Y ty z (single d) w (fun _=>h)).
Definition binary:=S.residue BinaryOctahedral.BinaryOctahedral.group BinaryOctahedral.BinaryOctahedral.a BinaryOctahedral.BinaryOctahedral.c D.binary_words D.binary_rel A cy K single (fun d=>d tt)
 (fun d i=>match i with tt=>idpath end) scalar_diff
 (fun z d w h=>D.binary_null Y ty z (single d) w (fun _=>h)).
Local Definition half_components (d:K*K)(p:R.even (A:=grp_prod K K) d)(i:Bool):D.half(double d i).
Proof. refine (Trunc_functor (-1) _ p). intros [[x y] h]. destruct i.
 - exact (x;ap fst h).
 - exact (y;ap snd h).
Defined.
Definition axial:=S.residue BinaryOctahedral.BinaryOctahedral.q16 D.P.axial D.P.edge_q D.axial_words D.axial_rel A cy (grp_prod K K)
 double read_pair recover pair_diff (fun z d w h=>D.axial_null Y ty z (double d) w (half_components d h)).
Definition null_even (d:grp_prod K K)(w:R.witness axial mon_unit d):R.even d.
Proof.
 destruct d as [d1 d2]. pose (h:=D.axial_even Y ty _ (double (d1,d2)) w idpath).
 pose proof(h true) as hx. pose proof(h false) as hy. strip_truncations.
 destruct hx as [x p],hy as [y q]. apply tr. exists (x,y). exact (path_prod' p q).
Defined.
End Coefficients.
End ConcreteWordResidues.
