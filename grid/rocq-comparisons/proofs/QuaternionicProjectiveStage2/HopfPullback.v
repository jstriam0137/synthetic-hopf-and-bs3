(** A specified associator trivializes the Hopf family after pullback to
    its total space.  The construction is untruncated.

    The action in each fibre is built by suspension induction.  Its
    meridian equation is precisely associativity.  No pentagon or
    additional coherence of the associator is assumed for this step. *)
From HoTT Require Import Basics Types Pointed Homotopy.Suspension
  Homotopy.HSpace.Core Homotopy.Hopf.
Unset Allow StrictProp.

Local Open Scope path_scope.
Local Open Scope pointed_scope.

(** A useful form of the transport equation for a right action. *)
Definition transport_right_action_path `{Funext}
  {B G : Type} (F : B -> Type) {b c : B} (p : b = c)
  (m : F b -> G -> F b) (n : F c -> G -> F c)
  (natural : forall u g,
    transport F p (m u g) = n (transport F p u) g)
  : transport (fun z => F z -> G -> F z) p m = n.
Proof.
  destruct p. simpl in *.
  funext u g. exact (natural u g).
Defined.

Section AssociativeHopfPullback.
  Context `{Univalence} (X : pType) (M : IsHSpace X).
  Local Existing Instance M.
  Local Notation mul := (@hspace_op X M).

  Context (left_translations : forall x, IsEquiv (mul x)).
  Context (right_translations : forall y, IsEquiv (fun x => mul x y)).
  Local Existing Instance left_translations.
  Local Existing Instance right_translations.

  Context (associator : forall x y z : X,
    mul x (mul y z) = mul (mul x y) z).

  Local Notation F := (hopf_construction X).

  Definition hopf_fibre_action (b : Susp X) : F b -> X -> F b.
  Proof.
    refine (Susp_ind (fun z => F z -> X -> F z) mul mul _ b).
    intro x. apply transport_right_action_path.
    intros u g.
    exact (transport_hopf_construction x (mul u g)
      @ associator x u g
      @ (ap (fun v => mul v g) (transport_hopf_construction x u))^).
  Defined.

  Definition hopf_fibre_action_north (u g : X)
    : hopf_fibre_action North u g = mul u g := idpath.

  Definition hopf_fibre_action_south (u g : X)
    : hopf_fibre_action South u g = mul u g := idpath.

  Definition isequiv_hopf_fibre_action_left
    (b : Susp X) (u : F b) : IsEquiv (hopf_fibre_action b u).
  Proof.
    revert u.
    refine (Susp_ind
      (fun z => forall v : F z, IsEquiv (hopf_fibre_action z v))
      left_translations left_translations _ b).
    intro x. apply path_ishprop.
  Defined.

  Definition isequiv_hopf_fibre_action_right
    (b : Susp X) (g : X)
    : IsEquiv (fun u : F b => hopf_fibre_action b u g).
  Proof.
    revert g.
    refine (Susp_ind
      (fun z => forall h : X,
        IsEquiv (fun v : F z => hopf_fibre_action z v h))
      right_translations right_translations _ b).
    intro x. apply path_ishprop.
  Defined.

  (** This is the actual pullback trivialization, depending on a point
      of the total space, not merely the statement that fibres are
      equivalent to X. *)
  Definition equiv_hopf_pullback_at (e : { b : Susp X & F b })
    : X <~> F e.1
    := Build_Equiv _ _ (hopf_fibre_action e.1 e.2)
       (isequiv_hopf_fibre_action_left e.1 e.2).

  Definition equiv_hopf_fibre_right (b : Susp X) (g : X)
    : F b <~> F b
    := Build_Equiv _ _ (fun u => hopf_fibre_action b u g)
       (isequiv_hopf_fibre_action_right b g).
End AssociativeHopfPullback.

Print Assumptions hopf_fibre_action.
Print Assumptions isequiv_hopf_fibre_action_left.
Print Assumptions isequiv_hopf_fibre_action_right.
Print Assumptions equiv_hopf_pullback_at.
