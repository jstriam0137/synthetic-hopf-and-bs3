From HoTT Require Import Basics Types HSet Pointed Truncations.
From HoTT.Colimits Require Import Pushout.
From HoTT.Algebra.AbGroups Require Import AbelianGroup.
From HoTT.Homotopy Require Import EMSpace.
Require Import OrbitCohomology.
Require LowerOrbitTests SecondOrbitExactness SquareTopTests.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Module LowerTestAssembly.
Module K:=LowerOrbitTests.LowerOrbitTests.
Module C:=SecondOrbitExactness.SecondOrbitExactness.
Definition diagonal_extension {J V:Type}(v:J->V):=
 forall (Z:Type)(h:IsTrunc 2 Z)(f:J->Z),merely{g:V->Z & forall a,g(v a)=f a}.
Definition into_fourth `{Univalence}{J V:Type}{v:J->V}(d:diagonal_extension v):SquareTopTests.SquareTopTests.diagonal_second v.
Proof. intros A z f. exact(d _ (@istrunc_paths _ 2 (@istrunc_paths _ 3 (istrunc_em (G:=A)(n:=4)) z z) 1 1) f).
Defined.
Section Assembly.
Context `{Univalence}{J U V L T:Type}{u:J->U}{v:J->V}{r:Pushout u v->T}.
Definition from_third
 (third_null:forall (l:Pushout u v->L)(base:Pushout u v)(A:AbGroup),null_overlap_restrictions l r base K(A,3))
 (cj:IsConnected(Tr 0)J)(cu:IsConnected(Tr 0)U)(cv:IsConnected(Tr 0)V)(cl:IsConnected(Tr 0)L)(ct:IsConnected(Tr 0)T)
 (d:diagonal_extension v)(j:J)(l:Pushout u v->L)(base:Pushout u v)(group_data:K.group_coordinates u v j l r)
 (exactness:forall A:AbGroup,C.exact_at u v l r K(A,3)):
 prod(pushout_cohomology_test l r base 2)(pushout_cohomology_test l r base 3).
Proof.
 split.
 - intro A. exact(C.null_second u v l r base A (exactness A),
   CharacterPushout.CharacterPushout.second u v j l r cj cu cv cl ct (K.lifting u v j l r group_data) A).
 - intro A. split. 1: exact(third_null l base A).
   exact(C.third_difference u v l r A (exactness A) (d _ (@istrunc_succ 1 _ (@istrunc_paths _ 1 (@istrunc_paths _ 2 (istrunc_em (G:=A)(n:=3)) _ _) _ _)))).
Defined.
End Assembly.
End LowerTestAssembly.
