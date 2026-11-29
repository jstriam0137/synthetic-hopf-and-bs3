From HoTT Require Import Basics Types.
Require Import HoTT.Classes.interfaces.abstract_algebra.
Require Import HoTT.Homotopy.CayleyDickson.
Require Import HoTT.Homotopy.HSpace.Core.
Require Import HoTT.Pointed.
Require Import HoTT.Truncations.Connectedness.

Local Open Scope pointed_scope.
Local Open Scope path_scope.
Local Open Scope mc_mult_scope.
Local Open Scope trunc_scope.

Definition transport_associative_hspace `{Univalence}
  {X Y : pType} (hy : IsHSpace Y) (e : X <~>* Y)
  (ha : @Associative Y (@hspace_op Y hy))
  : @Associative X
      (@hspace_op X (@ishspace_equiv_hspace X Y hy e)).
Proof.
  intros x y z.
  apply (equiv_inj e).
  cbn.
  rewrite 4 eisretr.
  exact (@associativity Y Y Y Y Y Y
    (@hspace_op Y hy) (@hspace_op Y hy)
    (@hspace_op Y hy) (@hspace_op Y hy)
    (@simple_associativity Y (@hspace_op Y hy) ha)
    (e x) (e y) (e z)).
Defined.

(**
  A connected associative H-space has an inverse operation, without any
  truncation assumption on its carrier.  The usual library notion of a
  [Group] is set-truncated, so the elementary group identities needed for
  the octonionic construction are proved directly here.
*)

Section ConnectedAssociativeHSpace.

  Context `{Univalence}.
  Context {X : pType} `{IsHSpace X} `{IsConnected 0 X}.
  Context `(!Associative (@hspace_op X _)).

  Definition connected_hspace_inverse (x : X) : X
    := (equiv_hspace_right_op x)^-1 (point X).

  Lemma connected_hspace_inverse_left (x : X)
    : connected_hspace_inverse x * x = mon_unit.
  Proof.
    exact (eisretr (equiv_hspace_right_op x) mon_unit).
  Defined.

  Lemma connected_hspace_inverse_right (x : X)
    : x * connected_hspace_inverse x = mon_unit.
  Proof.
    apply (equiv_inj (equiv_hspace_left_op (connected_hspace_inverse x))).
    cbn.
    exact (simple_associativity (connected_hspace_inverse x) x
      (connected_hspace_inverse x)
      @ ap (fun z => z * connected_hspace_inverse x)
          (connected_hspace_inverse_left x)
      @ left_identity (connected_hspace_inverse x)
      @ (right_identity (connected_hspace_inverse x))^).
  Defined.

  Lemma connected_hspace_inverse_involutive (x : X)
    : connected_hspace_inverse (connected_hspace_inverse x) = x.
  Proof.
    apply (equiv_inj
      (equiv_hspace_right_op (connected_hspace_inverse x))).
    cbn.
    exact (connected_hspace_inverse_left (connected_hspace_inverse x)
      @ (connected_hspace_inverse_right x)^).
  Defined.

  Lemma connected_hspace_inverse_unit
    : connected_hspace_inverse mon_unit = mon_unit.
  Proof.
    exact ((right_identity (connected_hspace_inverse mon_unit))^
      @ connected_hspace_inverse_left mon_unit).
  Defined.

  Lemma connected_hspace_inverse_distropp (x y : X)
    : connected_hspace_inverse (x * y)
      = connected_hspace_inverse y * connected_hspace_inverse x.
  Proof.
    apply (equiv_inj (equiv_hspace_right_op (x * y))).
    cbn.
    refine (connected_hspace_inverse_left (x * y) @ _^).
    refine ((simple_associativity (connected_hspace_inverse y)
      (connected_hspace_inverse x) (x * y))^ @ _).
    refine (ap (fun z => connected_hspace_inverse y * z)
      (simple_associativity (connected_hspace_inverse x) x y) @ _).
    refine (ap (fun z => connected_hspace_inverse y * (z * y))
      (connected_hspace_inverse_left x) @ _).
    refine (ap (fun z => connected_hspace_inverse y * z)
      (left_identity y) @ _).
    apply connected_hspace_inverse_left.
  Defined.

End ConnectedAssociativeHSpace.

(** A central element of order two in an H-space. *)
Record CentralInvolutionData (X : pType) `{IsHSpace X} := {
  central_involution_element : X;
  central_involution_square
    : central_involution_element * central_involution_element = mon_unit;
  central_involution_commutes
    : forall x : X,
      central_involution_element * x = x * central_involution_element
}.

Arguments central_involution_element {X _} _.
Arguments central_involution_square {X _} _.
Arguments central_involution_commutes {X _} _ _.

(**
  In a connected associative H-space, a central involution supplies the
  negation operation, while group inversion supplies conjugation.  Together
  they satisfy all seven Cayley--Dickson spheroid laws.
*)
Section CentralInvolutionSpheroid.

  Context `{Univalence}.
  Context {X : pType} `{IsHSpace X} `{IsConnected 0 X}.
  Context `(!Associative (@hspace_op X _)).
  Context (c : CentralInvolutionData X).

  Definition central_involution_negate : Negate X
    := fun x => x * central_involution_element c.

  Definition connected_hspace_conjugate : Conjugate X
    := connected_hspace_inverse.

  Lemma central_involution_negate_involutive
    : Involutive central_involution_negate.
  Proof.
    intro x.
    exact ((simple_associativity x
      (central_involution_element c) (central_involution_element c))^
      @ ap (fun z => x * z) (central_involution_square c)
      @ right_identity x).
  Defined.

  Lemma connected_hspace_conjugate_involutive
    : Involutive connected_hspace_conjugate.
  Proof.
    intro x.
    exact (connected_hspace_inverse_involutive Associative0 x).
  Defined.

  Lemma connected_hspace_conjugate_unit
    : @IsUnitPreserving X X mon_unit mon_unit
        connected_hspace_conjugate.
  Proof.
    exact connected_hspace_inverse_unit.
  Defined.

  Lemma connected_hspace_conjugate_left_inverse
    : @LeftInverse X X X hspace_op connected_hspace_conjugate mon_unit.
  Proof.
    exact connected_hspace_inverse_left.
  Defined.

  Lemma connected_hspace_conjugate_distropp
    : @DistrOpp X hspace_op connected_hspace_conjugate.
  Proof.
    intros x y.
    exact (connected_hspace_inverse_distropp Associative0 x y).
  Defined.

  Lemma connected_hspace_inverse_central_element
    : connected_hspace_inverse (central_involution_element c)
      = central_involution_element c.
  Proof.
    apply (equiv_inj
      (equiv_hspace_right_op (central_involution_element c))).
    cbn.
    exact (connected_hspace_inverse_left (central_involution_element c)
      @ (central_involution_square c)^).
  Defined.

  Lemma connected_hspace_conjugate_negate_swap
    : @SwapOp X central_involution_negate connected_hspace_conjugate.
  Proof.
    intro x.
    refine (connected_hspace_inverse_distropp Associative0 x
      (central_involution_element c) @ _).
    refine (ap (fun z => z * connected_hspace_inverse x)
      connected_hspace_inverse_central_element @ _).
    apply central_involution_commutes.
  Defined.

  Lemma central_involution_factorneg_right
    : @FactorNegRight X central_involution_negate hspace_op.
  Proof.
    intros x y.
    change (x * (y * central_involution_element c)
      = (x * y) * central_involution_element c).
    apply simple_associativity.
  Defined.

  Definition connected_associative_hspace_spheroid
    : CayleyDicksonSpheroid X.
  Proof.
    refine {| cds_hspace := _;
              cds_negate := central_involution_negate;
              cds_conjug := connected_hspace_conjugate;
              cds_negate_inv := central_involution_negate_involutive;
              cds_conjug_inv := connected_hspace_conjugate_involutive;
              cds_conjug_unit_pres := connected_hspace_conjugate_unit;
              cds_conjug_left_inv :=
                connected_hspace_conjugate_left_inverse;
              cds_conjug_distr := connected_hspace_conjugate_distropp;
              cds_swapop := connected_hspace_conjugate_negate_swap;
              cds_factorneg_r := central_involution_factorneg_right |}.
  Defined.

End CentralInvolutionSpheroid.
