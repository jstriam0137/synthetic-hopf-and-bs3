(** The conventional sphere parameterisation and the folded attaching map. *)
From HoTT Require Import Basics Types Pointed Homotopy.Wedge Homotopy.Join.Core
  Homotopy.Join.JoinSusp Spaces.Spheres Spaces.Nat.Core.
From WhiteheadCell Require Import WhiteheadFiber.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope nat_scope.
Local Open Scope pointed_scope.
Local Open Scope path_scope.

Definition whitehead_unit_join (A B : pType) :
  pjoin B A ->* pjoin (loops (psusp B)) (loops (psusp A)) :=
  Build_pMap (functor_join (loop_susp_unit B) (loop_susp_unit A))
    (ap joinl (point_eq (loop_susp_unit B))).

Definition whitehead_join_to_sphere (k : nat) :
  pjoin (psphere k.+1) (psphere k.+1) <~>* psphere (S (k+k.+2)).
Proof.
  refine (Build_pEquiv' (equiv_join_sphere k.+2 k.+2) _).
  reflexivity.
Defined.

Definition whitehead_sphere_join (k : nat) :
  psphere (S (k+k.+2)) <~>* pjoin (psphere k.+1) (psphere k.+1) :=
  (whitehead_join_to_sphere k)^-1*.

Definition whitehead_sphere_to_fiber (k : nat) :
  psphere (S (k+k.+2)) ->* pfiber (wedge_incl (psphere k.+2) (psphere k.+2)) :=
  pointed_join_wedge_fiber o* (whitehead_unit_join (psphere k.+1) (psphere k.+1)
    o* whitehead_sphere_join k).

Definition whitehead_attaching (k : nat) :
  psphere (S (k+k.+2)) ->* Wedge (psphere k.+2) (psphere k.+2) :=
  universal_whitehead o* (whitehead_unit_join (psphere k.+1) (psphere k.+1)
    o* whitehead_sphere_join k).

Definition whitehead_square (k : nat) :
  psphere (S (k+k.+2)) ->* psphere k.+2 :=
  wedge_rec (@pmap_idmap _) (@pmap_idmap _) o* whitehead_attaching k.

Definition whitehead_attaching_over (k : nat) :
  pfib (wedge_incl (psphere k.+2) (psphere k.+2)) o* whitehead_sphere_to_fiber k
    ==* whitehead_attaching k.
Proof.
  exact ((pmap_compose_assoc _ _ _)^* @* pmap_prewhisker _ join_wedge_fiber_projection).
Defined.

