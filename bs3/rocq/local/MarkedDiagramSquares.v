Require RotationTorsors.
From HoTT Require Import Basics Types HSet Pointed Truncations.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Homotopy Require Import HomotopyGroup.
From HoTT.Colimits Require Import Pushout.
Require Import WindingPushout BasedDoubleAction.
Require CharacterPushout OctahedralOrbits.
Local Open Scope pointed_scope.
Local Open Scope path_scope.
Module MarkedDiagramSquares.
Module P:=CharacterPushout.CharacterPushout.
Module M:=OctahedralOrbits.OctahedralOrbits.
Local Notation pm:=WindingPushout.group_action_on_paths.
Definition strict_pi {U T:Type}(f:U->T)(u:U)(g:Pi1 [U,u]):
 P.pi (@Build_pMap [U,u] [T,f u] f 1) g=pm f u g.
Proof. revert g. simple refine (Trunc_ind _ _). intro p. exact (ap tr (strict_loop_beta f u p)). Defined.
Definition based_pi {U T:Type}(f:U->T)(u:U)(l:f u=f u)(b:l=1)(g:Pi1[U,u]):
 P.pi (@Build_pMap [U,u] [T,f u] f l) g=pm f u g.
Proof. destruct b^. apply strict_pi. Defined.
Section Push.
Context {J U V T:Type}(u:J->U)(v:J->V)(j:J)(l:Pushout u v->T).
Definition on_left (g:Pi1[U,u j]):P.pi (P.lp u v j l)(P.pi (P.iu u v j) g)=pm (l o pushl) (u j) g :=
 (P.pi_comp (P.iu u v j)(P.lp u v j l) g)^ @ strict_pi (l o pushl) (u j) g.
End Push.
Section Recursor.
Context {J U V T:Type}(u:J->U)(v:J->V)(j:J)(f:U->T)(g:V->T)(p:forall z,f(u z)=g(v z)).
Let r:=@Pushout_rec _ _ _ u v T f g p.
Definition right_point (x:Pi1 [V,v j]):
 P.pi(P.rp u v j r)(P.pi(P.iv u v j)x)=P.pi(@Build_pMap [V,v j] [T,f(u j)] g (p j)^)x.
Proof.
 refine ((P.pi_comp (P.iv u v j)(P.rp u v j r) x)^ @ _).
 apply (ap (fun b:g(v j)=f(u j)=>P.pi (@Build_pMap [V,v j] [T,f(u j)] g b) x)).
 exact (concat_p1 _ @ ap_V r (pglue' u v j) @ ap inverse (Pushout_rec_beta_pglue T f g p j)).
Defined.
End Recursor.
Section Families.
Context {B:Type}(I D:B->Type).
Let J:={x:B & (I x*D x)%type}.
Let U:=sig I.
Let V:=sig D.
Let u:=fun j:J=>(j.1;fst j.2):U.
Let v:=fun j:J=>(j.1;snd j.2):V.
Context (j:J).
Definition right_family (g:Pi1[V,v j]):=
 right_point u v j (@pr1 B I)(@pr1 B D)(fun x=>idpath x.1) g @ strict_pi (@pr1 B D) (v j) g.
End Families.
Definition on_right `{Univalence}(Y:RotationTorsors.RotationTorsors.base->Type):=
 right_family (fun w:sig Y=>RotationTorsors.RotationTorsors.axes w.1)(fun w:sig Y=>M.diagonals w.1).
End MarkedDiagramSquares.
