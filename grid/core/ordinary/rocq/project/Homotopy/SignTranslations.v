(** A multiplication identified on the four entries of a transported
    Boolean sign table has invertible translations at every point. *)
From HoTT Require Import Basics Types.
From SyntheticHopf Require Import Spheres.SignControl.
Unset Allow StrictProp.
Local Open Scope path_scope.

Section Translation.
  Context {A : Type} (e : Bool <~> A) (op : A -> A -> A)
    (corners : forall b c, op (e b) (e c) = e (sign_product b c)).
  Definition sign_chart_left : forall x, IsEquiv (op x).
  Proof.
    apply (equiv_ind e). intro b.
    apply (@cancelR_isequiv Bool A A e (op (e b)) (equiv_isequiv e)).
    apply (isequiv_homotopic (e oE sign_left_equiv b)).
    intro c. destruct b; [exact (corners true c)^ | exact (corners false c)^].
  Defined.
  Definition sign_chart_right : forall y, IsEquiv (fun x => op x y).
  Proof.
    apply (equiv_ind e). intro c.
    apply (@cancelR_isequiv Bool A A e (fun x => op x (e c)) (equiv_isequiv e)).
    apply (isequiv_homotopic (e oE sign_right_equiv c)).
    intro b. exact (corners b c)^.
  Defined.
End Translation.

