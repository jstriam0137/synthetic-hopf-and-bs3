From HoTT Require Import Basics Types HSet HFiber Pointed Truncations.
From HoTT.Algebra.Groups Require Import Group.

Local Open Scope path_scope.
Local Open Scope mc_mult_scope.

(** A universe of types with a labelled left operation. Its component at
    the regular action is the type of left torsors. Defining it in a
    universe gives associated families with all path coherences. *)
Section Torsors.
Context (G : Group).
Definition labelled_carrier := {X : Type & G -> X -> X}.
Definition regular_carrier : labelled_carrier := (group_type G; fun g x => g * x).
Definition group_torsors := {T : labelled_carrier & merely (regular_carrier = T)}.
Definition trivial_torsor : group_torsors := (regular_carrier; tr idpath).

Definition torsor_coordinates (A : Type) (act : G -> A -> A) (T : group_torsors) :=
  {f : T.1.1 -> A & forall g x, f (T.1.2 g x) = act g (f x)}.

Definition eval_coordinates {A : Type} {act : G -> A -> A}
  (f : torsor_coordinates A act trivial_torsor) : A := f.1 mon_unit.

Definition coordinate_equiv `{Funext} {A : Type} `{IsHSet A}
  (act : G -> A -> A)
  (unit : forall x, act mon_unit x = x)
  (mul : forall g h x, act (g*h) x = act g (act h x)) :
  torsor_coordinates A act trivial_torsor <~> A.
Proof.
  snapply equiv_adjointify.
  - exact eval_coordinates.
  - exact (fun x => (fun g => act g x; fun g h => mul g h x)).
  - exact unit.
  - intro f. apply path_sigma_hprop, path_forall. intro g.
    exact ((f.2 g mon_unit)^ @ ap f.1 (grp_unit_r g)).
Defined.

Definition map_coordinates {A B : Type} {actA : G -> A -> A} {actB : G -> B -> B}
  (q : A -> B) (eqv : forall g x, q (actA g x) = actB g (q x))
  (T : group_torsors) (f : torsor_coordinates A actA T) : torsor_coordinates B actB T :=
  (q o f.1; fun g x => ap q (f.2 g x) @ eqv g (f.1 x)).

Definition coordinate_fiber_equiv `{Funext} {A B : Type} `{IsHSet A, IsHSet B}
  (actA : G -> A -> A) (actB : G -> B -> B)
  (uA : forall x, actA mon_unit x = x) (uB : forall x, actB mon_unit x = x)
  (mA : forall g h x, actA (g*h) x = actA g (actA h x))
  (mB : forall g h x, actB (g*h) x = actB g (actB h x))
  (q : A -> B) (eqv : forall g x, q (actA g x) = actB g (q x))
  (i : torsor_coordinates B actB trivial_torsor) :
  hfiber (map_coordinates q eqv trivial_torsor) i <~> hfiber q (eval_coordinates i).
Proof.
  exact (equiv_functor_hfiber (h:=coordinate_equiv actA uA mA)
    (k:=coordinate_equiv actB uB mB) (f:=map_coordinates q eqv trivial_torsor)
    (g:=q) (fun _ => idpath) i).
Defined.

Definition labelled_isom (X Y : labelled_carrier) :=
  {e : X.1 <~> Y.1 & forall g x, e (X.2 g x) = Y.2 g (e x)}.

Definition path_labelled_isom `{Univalence} (X Y : labelled_carrier) :
  (X = Y) <~> labelled_isom X Y.
Proof.
  destruct X as [X a], Y as [Y b].
  refine (_ oE (equiv_path_sigma (fun T => G -> T -> T) (X;a) (Y;b))^-1).
  snapply (equiv_functor_sigma' (equiv_equiv_path X Y)).
  intro p. destruct p. exact (equiv_path_forall11 a b)^-1%equiv.
Defined.

Definition torsor_path_isom `{Univalence} (X Y : group_torsors) :
  (X = Y) <~> labelled_isom X.1 Y.1 :=
  path_labelled_isom X.1 Y.1 oE (equiv_path_sigma_hprop X Y)^-1.

Definition regular_automorphisms `{Funext} : labelled_isom regular_carrier regular_carrier <~> G.
Proof.
  snapply equiv_adjointify.
  - exact (fun u => u.1 mon_unit).
  - intro g. exists (Build_Equiv _ _ (fun x => x*g) _).
    intros a b. change ((a*b)*g = a*(b*g)). symmetry. apply grp_assoc.
  - exact grp_unit_l.
  - intro u. apply path_sigma_hprop, path_equiv, path_forall. intro g.
    exact ((u.2 g mon_unit)^ @ ap u.1 (grp_unit_r g)).
Defined.

Definition torsor_loops `{Univalence} : (trivial_torsor = trivial_torsor) <~> G :=
  regular_automorphisms oE torsor_path_isom trivial_torsor trivial_torsor.

Definition torsors_connected `{Funext} : IsConnected 0 group_torsors.
Proof.
  apply isconnected_from_elim. intros X hX f. exists (f trivial_torsor).
  intros [t ht]. strip_truncations. destruct ht. reflexivity.
Defined.

Definition torsors_one_type `{Univalence} : IsTrunc 1 group_torsors.
Proof.
  apply istrunc_S. intros X Y. refine (@istrunc_equiv_istrunc _ _ (torsor_path_isom X Y)^-1 _ _).
  destruct X as [X e], Y as [Y d]. strip_truncations. destruct e, d.
  exact (istrunc_equiv_istrunc _ regular_automorphisms^-1).
Defined.

(** Paths act contravariantly on equivariant functions on a left torsor.
    Right translation by [g inverse] therefore induces the given left
    action of [g] on the fiber. *)
Definition torsor_isom_refl `{Univalence} (T : group_torsors) (x : T.1.1) :
  (torsor_path_isom T T idpath).1 x = x := idpath.

Definition coordinate_transport `{Univalence} {A} {act : G -> A -> A}
  {T U : group_torsors} (p : T = U) (f : torsor_coordinates A act T) (x : T.1.1) :
  (transport (torsor_coordinates A act) p f).1 ((torsor_path_isom T U p).1 x) = f.1 x.
Proof. destruct p. reflexivity. Defined.

Definition torsor_turn `{Univalence} (g : G) : trivial_torsor = trivial_torsor :=
  (torsor_path_isom trivial_torsor trivial_torsor)^-1 (regular_automorphisms^-1 (g^)).

Definition turn_on_regular `{Univalence} (g x : G) :
  (torsor_path_isom trivial_torsor trivial_torsor (torsor_turn g)).1 x = x * g^.
Proof.
  exact (ap (fun t : labelled_isom regular_carrier regular_carrier => t.1 x)
    (eisretr (torsor_path_isom trivial_torsor trivial_torsor) (regular_automorphisms^-1 (g^)))).
Defined.

Definition turn_on_coordinates `{Univalence} {A} (act : G -> A -> A) (g : G)
  (f : torsor_coordinates A act trivial_torsor) :
  eval_coordinates (transport (torsor_coordinates A act) (torsor_turn g) f) =
  act g (eval_coordinates f).
Proof.
  pose (q := transport (torsor_coordinates A act) (torsor_turn g) f).
  refine (ap q.1 ((turn_on_regular g g @ grp_inv_r g)^) @ _).
  refine (coordinate_transport (torsor_turn g) f g @ _).
  exact (ap f.1 (grp_unit_r g)^ @ f.2 g mon_unit).
Defined.
End Torsors.
