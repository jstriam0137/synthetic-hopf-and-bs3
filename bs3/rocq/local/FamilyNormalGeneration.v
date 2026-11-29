From HoTT Require Import Basics Types HSet Pointed Truncations HFiber.
From HoTT.Homotopy Require Import HomotopyGroup.
From HoTT.Algebra.Groups Require Import Group.
Require Import TorsorCoordinates TorsorFundamentalGroup RotationNormalGeneration FixedRotationCoordinate WindingPushout.
Local Open Scope pointed_scope.
Local Open Scope path_scope.

(** The normal-generation argument is uniform in the family over the rotation
    torsors. In particular its connectivity proof can be supplied at the same
    universe instance as a concrete polar chart. *)
Section Normal.
Context `{Univalence} (R:Group)(V:Type) (act:R->V->V).
Local Notation B:=(group_torsors R).
Local Notation b:=(trivial_torsor R).
Local Notation F:=(torsor_coordinates R V act).
Context (Y:B->Type)(cy:forall x,IsConnected (Tr 0) (Y x))(t:Y b)(u:F b).
Let X:=sig Y.
Let w:X:=(b;t).
Let E:=fun x:X=>F x.1.
Let m:sig E:=(w;u).
Let proj:=@pr1 B Y.
Let q:=grp_homo_compose (torsor_pi_read R) (WindingPushout.group_action_on_paths proj w).
Local Definition onto (r:R):merely (hfiber q r).
Proof.
 pose (p:=(torsor_loops R)^-1 r).
 pose (c:=@isconnmap_ap_isconnmap _ (-1) _ _ proj (@conn_map_pr1 (Tr 0) _ _ cy) w w).
 refine (Trunc_functor (-1) _ (@center _ (c p))). intros [l e].
 exists (tr l). change (torsor_pi_read R (tr (ap proj l))=r).
 exact (ap (fun s=>torsor_pi_read R (tr s)) e @ TorsorFundamentalGroup.carried R p mon_unit @
   eisretr (torsor_loops R) r).
Defined.
Context (inj:IsEquiv (@eval_coordinates R V act))(r:R)
  (generates:forall (L:Group)(v:GroupHomomorphism R L),v r=mon_unit->forall b,v b=mon_unit)
  (fix_id:act (inv mon_unit) (eval_coordinates R u)=eval_coordinates R u)
  (fix_r:act (inv r) (eval_coordinates R u)=eval_coordinates R u).
Context {K:Group}(f:GroupHomomorphism (Pi1 [X,w]) K)
  (kill:forall p:m=m, f (tr (ap pr1 p))=mon_unit).
Local Definition fixed_kills (x:Pi1 [X,w])
 (fx:act (inv (q x)) (eval_coordinates R u)=eval_coordinates R u):f x=mon_unit.
Proof.
 revert x fx. simple refine (Trunc_ind _ _). intros p fixed.
 pose (h:=@equiv_inj _ _ (@eval_coordinates R V act) inj _ _
  (based_coordinate R V act Y t u p @ fixed)).
 pose (l:=path_sigma E m m p h).
 exact (ap (fun s=>f (tr s)) (@ap_pr1_path_sigma _ _ m m p h)^ @ kill l).
Defined.
Definition normal_generation_on_family (x:Pi1 [X,w]):f x=mon_unit.
Proof.
 refine (killing_lifts q onto f _ r generates _ x).
 - intros s e. apply fixed_kills. rewrite e. exact fix_id.
 - intros s e. apply fixed_kills. rewrite e. exact fix_r.
Defined.
End Normal.
