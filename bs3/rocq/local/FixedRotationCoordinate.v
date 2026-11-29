From HoTT Require Import Basics Types HSet Pointed Truncations HFiber.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Homotopy Require Import HomotopyGroup.
Require Import TorsorCoordinates TorsorFundamentalGroup RotationCoverAction WindingPushout CoverStabilizer.
Local Open Scope pointed_scope.
Local Open Scope path_scope.
Section Fixed.
Context `{Univalence} (G:Group)(A:Type)`{IsHSet A}(act:G->A->A).
Local Notation B:=(group_torsors G).
Local Notation b:=(trivial_torsor G).
Local Notation F:=(torsor_coordinates G A act).
Context (Y:B->Type)(t:Y b)(v:F b).
Local Notation X:=(sig Y).
Local Notation E:=(fun w:X=>F w.1).
Local Notation w:=((b;t):X).
Local Notation m:=((w;v):sig E).
Local Notation pi_map:=WindingPushout.group_action_on_paths.
Local Notation q:=(grp_homo_compose (torsor_pi_read G) (pi_map (@pr1 B Y) w)).
Definition fixed_mark_action (x:Pi1 [sig E,m]):
 act (inv (q (pi_map (@pr1 X E) m x))) (eval_coordinates G v)=eval_coordinates G v.
Proof.
 revert x. simple refine (Trunc_ind _ _). intro p.
 pose (r:=ap (@pr1 X E) p).
 pose (s:=ap (@pr1 B Y) r).
 refine ((loop_coordinate G A act v s)^ @ _).
 apply (ap (eval_coordinates G)).
 exact ((transport_compose F (@pr1 B Y) r v)^ @
   (transport_compose E (@pr1 X E) p v)^ @ apD (@pr2 X E) p).
Defined.
Definition based_coordinate (p:w=w):eval_coordinates G (transport E p v)=
 act (inv(q(tr p))) (eval_coordinates G v):=
 ap (eval_coordinates G) (transport_compose F (@pr1 B Y) p v) @
 loop_coordinate G A act v (ap (@pr1 B Y) p).
End Fixed.
