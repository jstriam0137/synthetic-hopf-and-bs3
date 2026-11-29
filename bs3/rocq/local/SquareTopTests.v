From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Colimits Require Import Pushout.
From HoTT.Algebra.AbGroups Require Import AbelianGroup.
From HoTT.Homotopy Require Import EMSpace.
Require Import OrbitCohomology OrbitDimension.
Require BoundaryCochains.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Set Universe Minimization ToSet.
Module SquareTopTests.
Definition diagonal_second {J D:Type}(v:J->D) :=
 forall (A:AbGroup)(z:K(A,4))(t:J->(@idpath _ z=idpath z)),
 merely {h:D->(@idpath _ z=idpath z) & forall j,h(v j)=t j}.
Section Tests.
Context `{Univalence}{C E T J D:Type}{v:J->D}{r:E->T}.
Definition fourth
 (des:forall (c:C)(Z:pType)(cx:IsConnected(Tr 2)(loops Z))(cl:IsConnected(Tr 1)(loops(loops Z))),
  (forall k:J->loops(loops Z),merely{h:D->loops(loops Z) & forall j,h(v j)=k j})->
  forall k:E->loops Z,merely{h:T->loops Z & k=h o r})
 (charts:merely C)(low:diagonal_second v){L:Type}(l:E->L)(A:AbGroup):loop_restrictions_surject l r K(A,4).
Proof.
 intros z k. pose(Z:=Build_pType K(A,4) z).
 pose(cx:=@isconnected_paths _ 2 _ (isconnected_em (G:=A) 3) z z).
 pose(cl:=@isconnected_paths _ 1 (loops Z) cx (point(loops Z))(point(loops Z))).
 strip_truncations. pose proof(des charts Z cx cl (low A z) k) as p. strip_truncations.
 destruct p as [h e]. apply tr. exists(fun _=>1),h. intro x. exact(apD10 e x @ (concat_1p _)^).
Defined.
End Tests.
Section Third.
Context `{Univalence}{C T U V:Type}{u:U->T}{v:V->T}.
Definition third
 (joint:forall (c:C)(X:pType)(cx:IsConnected(Tr 2)X)(cl:IsConnected(Tr 1)(loops X))(g:T->X),
 g o u=const(point X)->g o v=const(point X)->merely(g=const(point X)))
 (charts:merely C){J:Type}(a:J->U)(b:J->V)(sq:forall j,u(a j)=v(b j))
 {L:Type}(dL:dimension_at_most 2 L)(l:Pushout a b->L)(basepoint:Pushout a b)(A:AbGroup):
 null_overlap_restrictions l (Pushout_rec T u v sq) basepoint K(A,3).
Proof.
 intros f g cmp. pose(X:=K(A,3)). pose(cx:=isconnected_em (G:=A) 2).
 pose(cl:=@isconnected_paths _ 1 X cx (point X)(point X)).
 pose proof (BoundaryCochains.BoundaryCochains.dimension_null 2 L dL X cx f) as p.
 strip_truncations.
 assert(on:forall x,g(Pushout_rec T u v sq x)=point X).
 { intro x. exact((cmp x)^ @ (apD10 p(l x))^). }
 pose proof (joint charts X cx cl g (path_forall _ _ (fun x=>on(pushl x))) (path_forall _ _ (fun x=>on(pushr x)))) as k.
 strip_truncations. apply tr. split.
 - intro x. exact((apD10 p(l basepoint))^ @ apD10 p x).
 - intro y. exact(apD10 k(Pushout_rec T u v sq basepoint) @ (apD10 k y)^).
Defined.
End Third.
End SquareTopTests.
