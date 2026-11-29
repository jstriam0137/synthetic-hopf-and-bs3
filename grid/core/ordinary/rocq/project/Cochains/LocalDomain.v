(** A carrier section, its boundary environment, and the specified path
    between them. Arbitrary boundary environments are not truncated. *)
From HoTT Require Import Basics Types.
From SyntheticHopf Require Import Foundations.NormalizedMaps.
Unset Allow StrictProp.
Local Open Scope path_scope.

Definition LocalDomain {S E : Type} (local : S -> E) :=
  {s : S & {e : E & e = local s}}.

Definition local_domain_projection {S E : Type} (local : S -> E)
  : IsEquiv (@pr1 S (fun s => {e : E & e = local s})).
Proof.
  apply isequiv_pr1_contr.
Defined.

Definition local_domain_unit {X S E : Type} (unit : X -> S) (constant : X -> E)
  (local : NormalizedMap unit constant) : X -> LocalDomain local.1 :=
  fun x => (unit x; constant x; local.2 x).

Definition local_domain_equiv {X S E : Type} (unit : X <~> S) (constant : X -> E)
  (local : NormalizedMap unit constant) : X <~> LocalDomain local.1.
Proof.
  refine (Build_Equiv _ _ (local_domain_unit unit constant local) _).
  exact (@cancelL_isequiv X (LocalDomain local.1) S pr1
    (local_domain_unit unit constant local) (local_domain_projection local.1) (equiv_isequiv unit)).
Defined.

Definition local_domain_boundary {X S E B : Type} (unit : X -> S)
  (constant : X -> E) (local : NormalizedMap unit constant) (out : X -> B)
  (read : NormalizedMap constant out) :
  NormalizedMap (local_domain_unit unit constant local) out :=
  (fun z => read.1 z.2.1; read.2).

