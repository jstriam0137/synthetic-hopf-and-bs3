(** Removing dimensions absent from a region. Each step is the same
    contractible-field projection, with no grid-cell enumeration. *)
From HoTT Require Import Basics Types Spaces.Nat.Core.
From SyntheticHopf Require Import Cochains.GradedSections Carriers.OctonionCarrierCore
  Cochains.SectionRestriction Cochains.TerminalField.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Open Scope nat_scope.
Local Set Universe Minimization ToSet.

Section Height.
  Context `{Funext} {C : Type0} (pr le : C -> C -> Type0)
    (weak : forall p q, pr p q -> le p q) (rank : C -> nat)
    (ident : forall p, le p p) (U : C -> Type0) (X : Type0).
  Local Definition absent_above n (bound : forall p, U p -> rank p < n)
    k (above : n <= k) p (u : U p) (r : rank p = k) : Empty.
  Proof.
    apply (lt_irrefl k). refine (lt_lt_leq_trans _ above).
    exact (transport (fun a => a < n) r (bound p u)).
  Defined.

  Definition drop11
    (absent : forall p, U p -> rank p = 10 -> Empty)
    : cochain11 pr le weak rank U X <~> cochain10 pr le weak rank U X.
  Proof.
    refine (@Build_Equiv _ _ pr1 (@isequiv_pr1_contr _ _ _)). intro lower.
    refine (vacant_fields (fun p => rank p = 10) (certificate le U)
      (fun p r u => absent p (u p (ident p)) r) _).
  Defined.

  Definition drop12
    (absent : forall p, U p -> rank p = 11 -> Empty)
    : cochain12 pr le weak rank U X <~> cochain11 pr le weak rank U X.
  Proof.
    refine (@Build_Equiv _ _ pr1 (@isequiv_pr1_contr _ _ _)). intro lower.
    refine (vacant_fields (fun p => rank p = 11) (certificate le U)
      (fun p r u => absent p (u p (ident p)) r) _).
  Defined.

  Definition drop13
    (absent : forall p, U p -> rank p = 12 -> Empty)
    : cochain13 pr le weak rank U X <~> cochain12 pr le weak rank U X.
  Proof.
    refine (@Build_Equiv _ _ pr1 (@isequiv_pr1_contr _ _ _)). intro lower.
    refine (vacant_fields (fun p => rank p = 12) (certificate le U)
      (fun p r u => absent p (u p (ident p)) r) _).
  Defined.

  Definition drop14
    (absent : forall p, U p -> rank p = 13 -> Empty)
    : cochain14 pr le weak rank U X <~> cochain13 pr le weak rank U X.
  Proof.
    refine (@Build_Equiv _ _ pr1 (@isequiv_pr1_contr _ _ _)). intro lower.
    refine (vacant_fields (fun p => rank p = 13) (certificate le U)
      (fun p r u => absent p (u p (ident p)) r) _).
  Defined.

  Definition drop15
    (absent : forall p, U p -> rank p = 14 -> Empty)
    : cochain15 pr le weak rank U X <~> cochain14 pr le weak rank U X.
  Proof.
    refine (@Build_Equiv _ _ pr1 (@isequiv_pr1_contr _ _ _)). intro lower.
    refine (vacant_fields (fun p => rank p = 14) (certificate le U)
      (fun p r u => absent p (u p (ident p)) r) _).
  Defined.

  Definition drop16
    (absent : forall p, U p -> rank p = 15 -> Empty)
    : cochain16 pr le weak rank U X <~> cochain15 pr le weak rank U X.
  Proof.
    refine (@Build_Equiv _ _ pr1 (@isequiv_pr1_contr _ _ _)). intro lower.
    refine (vacant_fields (fun p => rank p = 15) (certificate le U)
      (fun p r u => absent p (u p (ident p)) r) _).
  Defined.

  Definition drop17
    (absent : forall p, U p -> rank p = 16 -> Empty)
    : cochain17 pr le weak rank U X <~> cochain16 pr le weak rank U X.
  Proof.
    refine (@Build_Equiv _ _ pr1 (@isequiv_pr1_contr _ _ _)). intro lower.
    refine (vacant_fields (fun p => rank p = 16) (certificate le U)
      (fun p r u => absent p (u p (ident p)) r) _).
  Defined.

  Definition truncate10 (bound : forall p, U p -> rank p < 10)
    : cochain17 pr le weak rank U X <~> cochain10 pr le weak rank U X.
  Proof.
    refine (drop11 (absent_above 10 bound 10 _) oE drop12 (absent_above 10 bound 11 _) oE drop13 (absent_above 10 bound 12 _) oE drop14 (absent_above 10 bound 13 _) oE drop15 (absent_above 10 bound 14 _) oE drop16 (absent_above 10 bound 15 _) oE drop17 (absent_above 10 bound 16 _)).
    all: repeat constructor.
  Defined.

  Definition truncate15 (bound : forall p, U p -> rank p < 15)
    : cochain17 pr le weak rank U X <~> cochain15 pr le weak rank U X.
  Proof.
    refine (drop16 (absent_above 15 bound 15 _) oE drop17 (absent_above 15 bound 16 _)).
    all: repeat constructor.
  Defined.
End Height.

