From HoTT Require Import Basics Types HSet Pointed Truncations.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Homotopy Require Import HomotopyGroup.
Require Import TorsorCoordinates TorsorFundamentalGroup CoverStabilizer WindingPushout.
Local Open Scope pointed_scope.
Local Open Scope path_scope.
Section Coordinates.
Context `{Univalence} (G:Group) (A:Type) `{IsHSet A} (act:G->A->A).
Local Notation B:=(group_torsors G).
Local Notation b:=(trivial_torsor G).
Local Notation F:=(torsor_coordinates G A act).
Local Notation read:=(torsor_pi_read G).
Local Definition turn:G<~>(b=b):=(torsor_path_isom G b b)^-1 oE
  (regular_automorphisms G)^-1 oE Build_Equiv _ _ (@inv G _) _.
Definition loop_coordinate (v:F b)(p:b=b):
  eval_coordinates G (transport F p v) = act (inv (read (tr p))) (eval_coordinates G v).
Proof.
  revert p. equiv_intro turn r.
  refine (turn_on_coordinates G act r v @ _).
  apply (ap (fun k=>act k (eval_coordinates G v))).
  exact ((@grp_inv_inv G r)^ @ ap inv (turn_is_inverse G r)^).
Defined.
Context (Y:B->Type)(t:Y b).
Local Definition x:sig Y:=(b;t).
Local Definition q:=grp_homo_compose read (WindingPushout.group_action_on_paths (@pr1 B Y) x).
Definition cover_action (v:F b)(g:Pi1 [sig Y,x]):
  eval_coordinates G (monodromy (fun x:sig Y=>F x.1) (fun _=>_) x v g) =
    act (inv (q g)) (eval_coordinates G v).
Proof.
  revert g. simple refine (Trunc_ind _ _). intro p.
  exact (ap (eval_coordinates G) (transport_compose F (@pr1 B Y) p v)
    @ loop_coordinate v (ap pr1 p)).
Defined.
End Coordinates.
