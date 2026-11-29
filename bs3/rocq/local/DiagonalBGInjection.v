From HoTT Require Import Basics Types HSet Pointed Truncations.
From HoTT.Algebra.Groups Require Import Group Subgroup.
From HoTT.Algebra.AbGroups Require Import AbelianGroup.
From HoTT.Homotopy Require Import ClassifyingSpace EMSpace.
Require DiagonalClassDetection CohomologyClassGroup ChartClassifier RelatorCoordinates.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Module DiagonalBGInjection.
Local Notation cls:=CohomologyClassGroup.CohomologyClassGroup.group.
Local Notation pull:=CohomologyClassGroup.CohomologyClassGroup.pull.
Section Restriction.
Context `{Univalence}{Y X:Type}(i:Y->X)(b:Y)(Z:pType).
Definition kernel (detect:forall f:X->loops Z,(forall y,f(i b)=f(i y))->merely(forall x,f(i b)=f x))
 (c:cls X Z)(z:pull i Z c=mon_unit):c=mon_unit.
Proof.
 revert z. revert c. simple refine(Trunc_ind _ _). intros f h.
 pose proof((equiv_path_Tr (n:=-1) (f o i)(const(point(loops Z))))^-1 h) as p. strip_truncations.
 pose proof(detect f (fun y=>apD10 p b @ (apD10 p y)^)) as q. strip_truncations.
 apply (ap tr),path_forall. intro x. exact((q x)^ @ apD10 p b).
Defined.
Definition injection (detect:forall f:X->loops Z,(forall y,f(i b)=f(i y))->merely(forall x,f(i b)=f x))
 (a d:cls X Z)(h:pull i Z a=pull i Z d):a=d.
Proof.
 apply RelatorCoordinates.RelatorCoordinates.agree,kernel;[exact detect|].
 rewrite grp_homo_op,grp_homo_inv,h. apply grp_inv_r.
Defined.
End Restriction.
Definition diagonal `{Univalence}(A:AbGroup):=
 injection (ChartClassifier.ChartClassifier.bmap BinaryOctahedral.BinaryOctahedral.common_dic3) bbase K(A,3)
 (DiagonalClassDetection.DiagonalClassDetection.null_if_restricted (loops K(A,3))
 (@istrunc_paths _ 2 (istrunc_em (G:=A)(n:=3)) _ _)
 (@isconnected_paths _ 1 _ (isconnected_em (G:=A) 2) _ _)).
End DiagonalBGInjection.
