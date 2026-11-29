From HoTT Require Import Basics Types Pointed Truncations HFiber.
From HoTT.Colimits Require Import Pushout.
From HoTT.Homotopy Require Import Cofiber Suspension.
From HoTT.Spaces Require Import Spheres.
From HoTT.Spaces.Nat Require Import Core.
Require QuaternionicProjectiveSpace CayleyPlane.

Local Open Scope pointed_scope.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module QuaternionicCellQuotient.
Module Q:=QuaternionicProjectiveSpace.QuaternionicProjectiveSpace.

Section Cells.
  Context (B:pType).
  Definition quotient (n:nat):pType:=
    [Cofiber (Q.pointed_inclusion B n), cf_apex (Q.pointed_inclusion B n)].

  (** Collapsing the preceding projective stage suspends the total
      space of its tautological bundle. *)
  Definition suspended_total (n:nat):quotient n <~>* [Susp (Q.total B n),North].
  Proof.
    pose (projection:=@pr1 (Q.HP B n) (Q.principal B n)).
    refine (CayleyPlane.CayleyPlane.pointed_quotient projection o*E _).
    snapply Build_pEquiv'.
    - exact (equiv_pushout (equiv_idmap (Q.HP B n)) (Q.successor B n)
               (equiv_idmap Unit) (Q.successor_on_inclusion B n) (fun _=>1)).
    - reflexivity.
  Defined.

  Definition cell (quaternions:loops B <~>* psphere 3)(n:nat):
    quotient n <~>* psphere (4+n*4)%nat.
  Proof.
    refine (_ o*E suspended_total n).
    snapply Build_pEquiv'.
    - exact (equiv_pushout (Q.sphere_total B quaternions n)
               (equiv_idmap Unit) (equiv_idmap Unit) (fun _=>1) (fun _=>1)).
    - reflexivity.
  Defined.

  Context (quaternions:loops B <~>* psphere 3).

  Definition fiber_at_point (n:nat):
    hfiber (Q.classifier B n) (point B) <~> Sphere (3+n*4)%nat:=
    Q.sphere_total B quaternions n oE (Q.total_coordinates B n)^-1 oE
    (hfiber_fibration (point B) (Q.homogeneous_coordinates B n))^-1.

  Context `{Univalence} (connected:IsConnected (Tr 0) B).

  (** Fibers away from the basepoint inherit connectivity because the
      base is connected and connectivity is a proposition. *)
  Definition classifier_connected (n:nat):
    IsConnMap (Tr (2+n*4)%nat) (Q.classifier B n).
  Proof.
    intro b. pose proof (@merely_path_is0connected _ B connected (point B) b) as p.
    strip_truncations. destruct p.
    exact (@isconnected_equiv' (Tr (2+n*4)%nat) _ _ (fiber_at_point n)^-1%equiv
             (isconnected_sn (1+n*4)%nat)).
  Defined.

  Definition truncation_equiv (n:nat):
    Tr (2+n*4)%nat (Q.HP B n) <~> Tr (2+n*4)%nat B:=
    Build_Equiv _ _ (Trunc_functor (2+n*4)%nat (Q.classifier B n))
      (@O_inverts_conn_map (Tr (2+n*4)%nat) _ _ (Q.classifier B n) (classifier_connected n)).
End Cells.
End QuaternionicCellQuotient.
