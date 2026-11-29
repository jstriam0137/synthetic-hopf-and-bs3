(** Canonical critical homotopy classes of the actual maps, independent of a pointing. *)
From HoTT Require Import Basics Types Pointed Truncations Spaces.Spheres Spaces.Nat.Core
  Algebra.Groups.Group Homotopy.HomotopyGroup.
From HoTT.WildCat Require Import Core Equiv.
From SyntheticHopf Require Import Spheres.Hopf.
From HopfResearch Require Import SphereDegree SuspensionKernel.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope pointed_scope.
Local Open Scope path_scope.
Local Open Scope nat_scope.

Section Classes.
  Context `{Univalence} (r : nat) (Y : pType@{Set}) (c : IsConnected (Tr 1) Y)
    (p : psphere@{Set} (S r) -> Y).
  Local Notation X := (psphere@{Set} (S r)).
  Local Notation P := (pPi@{Set _} (S r)).
  Definition pointed_class (v : p (point X) = point Y) : P Y :=
    fmap P (Build_pMap p v) (sphere_generator r).
  Definition projection_class : P Y :=
    Trunc_rec pointed_class (@center _ (@isconnected_paths _ 0 Y c (p (point X)) (point Y))).
  Definition projection_class_computes (v : p (point X) = point Y) :
    projection_class = pointed_class v.
  Proof.
    exact (ap (Trunc_rec pointed_class)
      (@path_contr _ (@isconnected_paths _ 0 Y c (p (point X)) (point Y)) _ (tr v))).
  Defined.
End Classes.

Definition quaternionic_projection_class `{Univalence} :=
  projection_class 6 (psphere 4) (@isconnected_pred_add 0 1 _ (isconnected_sn 2)) quaternionic_projection.
Definition octonionic_projection_class `{Univalence} :=
  projection_class 14 (psphere 8) (@isconnected_pred_add 4 1 _ (isconnected_sn 6)) octonionic_projection.
Definition quaternionic_projection_suspension `{Univalence} :=
  critical_suspension 2 quaternionic_projection_class.
Definition octonionic_projection_suspension `{Univalence} :=
  critical_suspension 6 octonionic_projection_class.
