(** Repeating an ordinary cell at each witness of an inhabited image
    inclusion is an equivalence. Its boundary path is sent by ap along
    the preceding boundary equivalence. The coefficient is arbitrary. *)
From HoTT Require Import Basics Types.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope path_scope.
Definition repeat_over_contr `{Funext} {I A : Type} (inh : Contr I) : A <~> (I -> A).
Proof.
  snapply equiv_adjointify.
  - exact (fun a _ => a).
  - exact (fun f => f (@center _ inh)).
  - intro f. apply path_forall. intro i. exact (ap f (@path_contr _ inh _ i)).
  - intro a. reflexivity.
Defined.
Definition shadow_cell_equiv {X A B : Type} (e : A <~> B) (s : A) (constant : X -> A) :
  {x : X & s = constant x} <~> {x : X & e s = e (constant x)} :=
  equiv_functor_sigma_id (fun x => equiv_ap e s (constant x)).
Definition shadow_cell_fields `{Funext} {P : Type} (R U I : P -> Type)
  (A B : forall p, R p -> U p -> Type) (inh : forall p, U p -> Contr (I p))
  (cell : forall p r u, A p r u <~> B p r u) :
  (forall p r u, A p r u) <~> (forall p r u, I p -> B p r u) :=
  equiv_functor_forall_id (fun p => equiv_functor_forall_id (fun r =>
    equiv_functor_forall_id (fun u => repeat_over_contr (inh p u) oE cell p r u))).
