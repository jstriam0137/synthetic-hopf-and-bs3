From HoTT Require Import Basics Types HSet Pointed Truncations.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Homotopy Require Import HomotopyGroup.
Require Import MarkedMonodromy CoverStabilizer TorsorCoordinates TorsorFundamentalGroup WindingPushout.
Local Open Scope pointed_scope.
Local Open Scope path_scope.
Section Marks.
Context `{Univalence}(R:Group)(V:Type)`{IsHSet V}(act:R->V->V)
 (Y:group_torsors R->Type)(t:Y(trivial_torsor R)).
Let x:=((trivial_torsor R;t):sig Y).
Let F:=fun w:sig Y=>torsor_coordinates R V act w.1.
Let q:=grp_homo_compose (torsor_pi_read R) (WindingPushout.group_action_on_paths (@pr1 _ Y) x).
Context (fs:forall x,IsHSet(F x))(u:F x)(v:V)(read:eval_coordinates R u=v)
 (inj:IsEquiv (@eval_coordinates R V act)).
Definition mark_at (g:Pi1 [sig Y,x]):(monodromy F fs x u g=u)<~>(act (inv(q g)) v=v).
Proof.
 refine (@mark_fixed _ R V _ act Y t u v read inj g oE _).
 apply equiv_path.
 apply (ap (fun z=>monodromy F z x u g=u)).
 apply path_ishprop.
Defined.
End Marks.
