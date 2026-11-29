(** The adjoint triangle for the right unit translation identifies the
    two unit homotopies at the distinguished point. Pointed transport
    preserves this equality for the same normalized sphere operation. *)
From HoTT Require Import Basics Types Pointed Spaces.Spheres
  Homotopy.Suspension Homotopy.HSpace.Core Homotopy.HSpace.Coherent.
From SyntheticHopf Require Import Homotopy.SphericalNormalization.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Open Scope pointed_scope.

Section Normalization.
  Context (X : pType) (m : X -> X -> X)
    (left : forall x, IsEquiv (m x)) (right : forall y, IsEquiv (fun x => m x y)).
  Local Existing Instance left.
  Local Existing Instance right.
  Local Notation e := (point X).
  Local Notation L := (m e).
  Local Notation R := (fun x => m x e).

  Definition normalized_unit_coherence : @IsCoherent X (normalized_hspace X m left right).
  Proof.
    exact (ap (fun p => p @ eissect L e)
      (ap_compose' R L^-1 (eissect R e) @ ap (ap L^-1) (eisadj R e)^)).
  Defined.

  Definition coherent_normalized_hspace : IsCohHSpace X :=
    Build_IsCohHSpace X (normalized_hspace X m left right) normalized_unit_coherence.
End Normalization.

Definition spherical_normalized_coherent_hspace (n : nat) (m : Sphere n -> Sphere n -> Sphere n)
  (left : forall x, IsEquiv (m x)) (right : forall y, IsEquiv (fun x => m x y))
  : IsCohHSpace (psphere n) :=
  @iscohhspace_equiv_cohhspace (psphere n) [Sphere n, South]
    (coherent_normalized_hspace [Sphere n, South] m left right) (north_to_south_equiv n).

Definition spherical_normalized_coherence (n : nat) (m : Sphere n -> Sphere n -> Sphere n)
  (left : forall x, IsEquiv (m x)) (right : forall y, IsEquiv (fun x => m x y))
  : @IsCoherent (psphere n) (spherical_normalized_hspace n m left right) :=
  @iscoherent_cohhspace _ (spherical_normalized_coherent_hspace n m left right).

