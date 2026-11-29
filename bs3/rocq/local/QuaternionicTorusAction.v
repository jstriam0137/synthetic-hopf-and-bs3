From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Homotopy Require Import HSpace Join.
From HoTT.Spaces Require Import Spheres.
Require HopfStage WindingClutch QuaternionicTorsor.
Local Open Scope pointed_scope.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module QuaternionicTorusAction.
Module T:=QuaternionicTorsor.QuaternionicTorsor.
Definition K:=pTr 2 (psphere@{Set} 2).
Definition phase (z:K):=point K=z.
Definition fiber (z:K):=Join (phase z) (phase z).

Section Action.
Context `{Univalence}.
Definition circle:psphere@{Set} 1 <~>* loops K.
Proof.
  snapply Build_pEquiv'.
  - exact WindingClutch.equator_coordinates.
  - exact (concat_pV _).
Defined.
Definition inverse_circle:psphere@{Set} 1 <~>* loops K:=loops_inv K o*E circle.
Context (theta:psphere@{Set} 1 <~>* loops K).
Local Definition frame := HopfStage.join_circles_sphere3^-1*.
Definition coordinate (x:psphere@{Set} 3):fiber (point K):=
  functor_join theta theta (frame x).
Definition left_action (a:psphere@{Set} 3) (z:K):fiber z->fiber z:=
  T.coherent theta z (frame a).
Definition action_at (a x:psphere@{Set} 3):
  left_action a (point K) (coordinate x)=
  coordinate (@hspace_op (psphere 3) HopfStage.sphere3_hspace a x).
Proof.
  refine (T.at_origin theta (frame a) (frame x) @ _).
  exact (ap (functor_join theta theta) (eisretr (pointed_equiv_equiv frame) _)^).
Defined.
End Action.
End QuaternionicTorusAction.
