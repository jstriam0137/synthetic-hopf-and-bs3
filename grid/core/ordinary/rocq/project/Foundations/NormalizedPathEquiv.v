(** Equality of normalized maps is exactly a homotopy with its unit
    square.  The square is retained as data; it is not proof irrelevant. *)
From HoTT Require Import Basics Types.
From SyntheticHopf Require Import Foundations.NormalizedMaps.
Unset Allow StrictProp.
Local Open Scope path_scope.

Definition NormalizedHomotopy {X S B : Type} (unit : X -> S)
  (constant : X -> B) (f g : NormalizedMap unit constant) :=
  {h : f.1 == g.1 & forall x, f.2 x @ h (unit x) = g.2 x}.

Definition normalization_transport_equiv `{Funext} {X S B : Type}
  (unit : X -> S) (constant : X -> B) {f g : S -> B} (p : f = g)
  (k : forall x, constant x = f (unit x))
  (l : forall x, constant x = g (unit x))
  : (transport (fun h => forall x, constant x = h (unit x)) p k = l)
      <~> (forall x, k x @ apD10 p (unit x) = l x).
Proof.
  destruct p. cbn.
  refine (_ oE equiv_apD10 _ k l).
  apply equiv_functor_forall_id. intro x.
  exact (equiv_concat_l (concat_p1 (k x)) (l x)).
Defined.

Definition normalized_path_equiv `{Funext} {X S B : Type}
  (unit : X -> S) (constant : X -> B)
  (f g : NormalizedMap unit constant)
  : (f = g) <~> NormalizedHomotopy unit constant f g.
Proof.
  unfold NormalizedHomotopy.
  refine (_ oE (equiv_path_sigma _ f g)^-1).
  exact (equiv_functor_sigma' (equiv_apD10 (fun _ : S => B) f.1 g.1)
    (fun p => normalization_transport_equiv unit constant p f.2 g.2)).
Defined.

