From HoTT Require Import Basics Types HSet Pointed Truncations.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Homotopy Require Import HomotopyGroup.
Require Import CoverStabilizer TorsorCoordinates TorsorFundamentalGroup RotationCoverAction WindingPushout.
Local Open Scope mc_mult_scope.
Local Open Scope pointed_scope.
Local Open Scope path_scope.
Section Mark.
Context `{Univalence}(R:Group)(V:Type)`{IsHSet V}(act:R->V->V)
 (Y:group_torsors R->Type)(t:Y(trivial_torsor R)).
Local Notation X:=(sig Y).
Local Notation x:=((trivial_torsor R;t):X).
Let F:=fun w:X=>torsor_coordinates R V act w.1.
Let q:=grp_homo_compose (torsor_pi_read R) (WindingPushout.group_action_on_paths (@pr1 _ Y) x).
Context (u:F x)(v:V)(read:eval_coordinates R u=v)(inj:IsEquiv (@eval_coordinates R V act)).
Definition mark_read (g:Pi1 [X,x]):eval_coordinates R (monodromy F (fun _=>_) x u g)=act (inv(q g)) v:=
 @cover_action _ R V _ act Y t u g @ ap (act (inv(q g))) read.
Definition mark_fixed (g:Pi1 [X,x]):(monodromy F (fun _=>_) x u g=u) <~> (act (inv(q g)) v=v):=
 equiv_concat_lr (mark_read g)^ read oE @equiv_ap _ _ (@eval_coordinates R V act) inj _ _.
End Mark.
Section Pair.
Context `{Univalence}{X:Type}(F K:X->Type)(f:forall x,IsHSet(F x))(k:forall x,IsHSet(K x))
 (x:X)(u:F x)(v:K x).
Let both:=fun t:X=>(F t*K t)%type.
Local Existing Instances f k.
Let bp:forall t,IsHSet (both t):=fun t=>_.
Definition mark_pair (g:Pi1[X,x]):monodromy both bp x (u,v) g =
  (monodromy F f x u g,monodromy K k x v g).
Proof. revert g. simple refine (Trunc_ind _ _). intro l. apply transport_prod. Defined.
End Pair.
