(** Exact composition comparisons for a polymorphic carrier reader.

    A carrier reader acts on full section types, including their matching
    histories.  Univalence makes its naturality under equivalences of
    coefficients automatic.  This suffices when the postcomposed map is
    one of the already established left or right translations.

    These statements do not assert associativity: they identify the two
    nested products with readings of two explicitly translated target
    sections.  Comparing those sections geometrically remains a separate
    obligation. *)

From HoTT Require Import Basics Types.
Unset Allow StrictProp.
Local Open Scope path_scope.

Section FullSections.
  Context (Source Target : Type -> Type).
  Context (reader : forall X, Target X -> Source X).

  Definition reader_transport_naturality {A B : Type} (p : A = B)
    (s : Target A)
    : transport Source p (reader A s)
      = reader B (transport Target p s).
  Proof.
    destruct p; reflexivity.
  Defined.

  Definition reader_equiv_transport_naturality `{Univalence}
    {A B : Type} (e : A <~> B) (s : Target A)
    : transport Source (path_universe_uncurried e) (reader A s)
      = reader B (transport Target (path_universe_uncurried e) s)
    := reader_transport_naturality (path_universe_uncurried e) s.
End FullSections.

Section RepresentedReader.
  Context `{Univalence} {U V : Type}.
  Context (reader : forall X : Type, (V -> X) -> (U -> X)).

  Definition reader_equiv_naturality {A B : Type}
    (e : A <~> B) (f : V -> A)
    : reader B (e o f) = e o reader A f.
  Proof.
    revert B e.
    apply equiv_induction.
    reflexivity.
  Defined.

  Definition reader_equiv_at_identity (e : V <~> V)
    : reader V e = e o reader V idmap
    := reader_equiv_naturality e idmap.
End RepresentedReader.

Section NestedProducts.
  Context `{Univalence} {Q : Type}.
  Context (reader : forall X : Type, (Q -> X) -> ((Q * Q) -> X)).
  Local Definition product (x y : Q) : Q := reader Q idmap (x, y).
  Context (left_translations : forall x, IsEquiv (product x)).
  Context (right_translations : forall y,
    IsEquiv (fun x => product x y)).

  Definition reader_right_nested (x y z : Q)
    : reader Q (fun u => product u z) (x, y)
      = product (product x y) z.
  Proof.
    exact (ap10 (reader_equiv_at_identity reader
      (Build_Equiv _ _ (fun u => product u z) (right_translations z))) (x, y)).
  Defined.

  Definition reader_left_nested (x y z : Q)
    : reader Q (product x) (y, z)
      = product x (product y z).
  Proof.
    exact (ap10 (reader_equiv_at_identity reader
      (Build_Equiv _ _ (product x) (left_translations x))) (y, z)).
  Defined.
End NestedProducts.

Print Assumptions reader_equiv_naturality.
Print Assumptions reader_right_nested.
Print Assumptions reader_left_nested.
