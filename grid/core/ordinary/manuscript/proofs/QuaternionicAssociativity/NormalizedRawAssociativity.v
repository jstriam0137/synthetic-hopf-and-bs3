(** When the original multiplication is associative, the chosen normalization
    has the same associator up to the explicit division by the chosen point. *)
From HoTT Require Import Basics Types Pointed Homotopy.HSpace.Core
  Classes.interfaces.canonical_names Spaces.Spheres Homotopy.Suspension.
Require Import SyntheticHopf.Homotopy.SphericalNormalization.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Open Scope pointed_scope.

Section NormalizedRaw.
  Context (X : pType) (m : X -> X -> X).
  Local Notation e := (point X).
  Local Notation L := (m e).
  Local Notation R := (fun x => m x e).
  Context (left : IsEquiv L) (right : IsEquiv R) (assoc : Associative m).
  Local Existing Instance left.
  Local Existing Instance right.
  Local Definition divided x := R^-1 x.
  Local Definition sandwich x y := m (divided x) y.
  Local Notation op := (@hspace_op X (normalize_unit_translations X m)).

  Local Definition compare_first x : R^-1 (L x) = L (divided x).
  Proof.
    apply (equiv_inj (Build_Equiv _ _ R right)).
    exact (eisretr R (L x) @ ((assoc e (divided x) e)^ @ ap L (eisretr R x))^).
  Defined.

  Definition normalized_as_sandwich x y : op x y = sandwich x y.
  Proof.
    refine (ap L^-1 _ @ eissect L (sandwich x y)).
    exact (ap (fun z => m z y) (compare_first x) @ (assoc e (divided x) y)^).
  Defined.

  Local Definition sandwich_division x y :
    divided (sandwich x y) = m (divided x) (divided y).
  Proof.
    apply (equiv_inj (Build_Equiv _ _ R right)).
    exact (eisretr R (sandwich x y)
      @ ((assoc (divided x) (divided y) e)^ @ ap (m (divided x)) (eisretr R y))^).
  Defined.

  Local Definition sandwich_associativity : Associative sandwich.
  Proof.
    intros x y z. exact (assoc (divided x) (divided y) z
      @ ap (fun t => m t z) (sandwich_division x y)^).
  Defined.

  Definition raw_associator_normalizes : Associative op.
  Proof.
    intros x y z.
    exact (normalized_as_sandwich x (op y z) @ ap (sandwich x) (normalized_as_sandwich y z)
      @ sandwich_associativity x y z
      @ ap (fun t => sandwich t z) (normalized_as_sandwich x y)^
      @ (normalized_as_sandwich (op x y) z)^).
  Defined.
End NormalizedRaw.

Definition transport_associator {A B : Type} (e : A <~> B) (m : B -> B -> B)
  (assoc : Associative m) : Associative (fun x y => e^-1 (m (e x) (e y))).
Proof.
  intros x y z. apply (ap e^-1).
  exact (ap (m (e x)) (eisretr e _) @ assoc (e x) (e y) (e z)
    @ (ap (fun t => m t (e z)) (eisretr e _))^).
Defined.

Definition spherical_associator_from_raw (n : nat) (m : Sphere n -> Sphere n -> Sphere n)
  (left : forall x, IsEquiv (m x)) (right : forall y, IsEquiv (fun x => m x y))
  (assoc : Associative m) :
  Associative (@hspace_op (psphere n) (spherical_normalized_hspace n m left right)) :=
  transport_associator (pointed_equiv_equiv (north_to_south_equiv n))
    (@hspace_op [Sphere n, South] (normalized_hspace [Sphere n, South] m left right))
    (raw_associator_normalizes [Sphere n, South] m (left South) (right South) assoc).

Print Assumptions spherical_associator_from_raw.
