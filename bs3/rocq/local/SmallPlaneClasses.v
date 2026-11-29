From HoTT Require Import Basics Types HSet Pointed Truncations.
From HoTT.Universes Require Import TruncType.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Algebra.AbGroups Require Import AbelianGroup.
From HoTT.Homotopy Require Import ClassifyingSpace HomotopyGroup EMSpace.
Require Import ProjectivePlane.
Require SmallClassifierFactor PlaneUniversalClass CohomologyClassGroup.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Set Universe Minimization ToSet.
Module SmallPlaneClasses.
Local Opaque ChartClassifier.ChartClassifier.classify UniversalDoubleClass.UniversalDoubleClass.universal.
Definition from_factor `{Univalence}{X W:Type}{Z:Set}{p:X->W}
 (univ:forall f:X->Z,merely{h:W->Z & h o p==f})
 {Y:Type}(m:X->Y)(d:Y->W)(n:forall x,d(m x)=p x)(one:IsTrunc 1 Y)
 (L:pType@{Set})(e:L<~>X)(cl:IsConnected(Tr@{Set} 0)L){G:Group@{Set}}
 (g:GroupIsomorphism@{Set Set}(Pi1@{Set} L)G)
 (a:Trunc@{Set} 0 (L->Z)):
 merely (hfiber (Trunc_functor 0 (fun f:pClassifyingSpace@{Set Set} G->Z=>f o ChartClassifier.ChartClassifier.classify L cl g)) a).
Proof.
 strip_truncations. pose proof(univ (a o e^-1)) as f. strip_truncations. destruct f as [f h].
 destruct(SmallClassifierFactor.SmallClassifierFactor.factor L cl g one (m o e)) as [k b].
 apply tr. exists(tr(f o d o k)). apply(ap tr),path_forall. intro x.
 exact(ap f(ap d(b x) @ n(e x)) @ h(e x) @ ap a(eissect e x)).
Defined.
Definition generated `{Univalence}(A:AbGroup@{Set}):=
 from_factor (PlaneUniversalClass.PlaneUniversalClass.extends (loops K(A,3))
  (@isconnected_paths _ 1 _ (isconnected_em (G:=A) 2) (point K(A,3)) (point K(A,3)))
  (@istrunc_paths _ 2 (istrunc_em (G:=A)(n:=3)) (point K(A,3)) (point K(A,3))))
 (@pr1 _ plane_family) UniversalDoubleClass.UniversalDoubleClass.universal (fun _=>1)
 ltac:(unfold two_point_sets;exact _).
End SmallPlaneClasses.
