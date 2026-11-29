From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Homotopy Require Import ClassifyingSpace HomotopyGroup.
Require ChartClassifier CohomologyClassGroup.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Module PullbackClassifier.
Local Notation pull:=CohomologyClassGroup.CohomologyClassGroup.pull.
Local Notation bg:=ChartClassifier.ChartClassifier.bmap.
Local Notation c:=ChartClassifier.ChartClassifier.classify.
Local Notation pi:=ChartClassifier.ChartClassifier.pi.
Local Opaque ChartClassifier.ChartClassifier.classify.
Definition equiv `{Univalence}(X:pType)(cx:IsConnected(Tr 0)X){G:Group}(e:GroupIsomorphism(Pi1 X)G)
 (tx:IsTrunc 1(Tr 2 X))(Z:pType)(hz:IsTrunc 2(loops Z)):IsEquiv(pull (c X cx e) Z):=
 equiv_isequiv(ChartClassifier.ChartClassifier.components X cx e tx (loops Z) hz).
Definition natural `{Univalence}{X:pType}{Y:pType}(cx:IsConnected(Tr 0)X)(cy:IsConnected(Tr 0)Y)
 {G:Group}{K:Group}(ex:GroupIsomorphism(Pi1 X)G)(ey:GroupIsomorphism(Pi1 Y)K)(f:X->*Y)(g:GroupHomomorphism G K)
 (square:forall x,ey(pi f x)=g(ex x))(Z:pType)(a:CohomologyClassGroup.CohomologyClassGroup.group (ClassifyingSpace K) Z):
 pull f Z (pull (c Y cy ey) Z a)=pull (c X cx ex) Z (pull (bg g) Z a).
Proof.
 strip_truncations. apply(ap tr),path_forall. intro x. exact(ap a (ChartClassifier.ChartClassifier.natural cx cy ex ey f g square x)).
Defined.
End PullbackClassifier.
