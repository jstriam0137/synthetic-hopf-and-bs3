From HoTT Require Import Basics Types Pointed HFiber Truncations Colimits.Pushout.
From HoTT.Spaces Require Import Circle Spheres.
From HoTT.Homotopy Require Import Cofiber Suspension BlakersMassey.
Require Import ProjectivePlane PlaneCofiber QuaternionicCircleBundle FiniteOrbitDelooping.

Local Open Scope path_scope.
Local Open Scope pointed_scope.

(** A d-dimensional type admits a mere global section of any family
    with (d-1)-connected fibers. Mere existence makes this valid even
    for a single 0-cell, without a choice principle. *)
Fixpoint section_threshold (d : nat) : trunc_index :=
  match d with O => (-1)%trunc | S k => (section_threshold k).+1 end.
Definition dimension_at_most (d : nat) (A : Type) :=
  forall P : A -> Type, (forall x, IsConnected (Tr (section_threshold d)) (P x)) ->
    merely (forall x, P x).
Definition dimension_succ d A (h : dimension_at_most d A) : dimension_at_most (S d) A :=
  fun P c => h P (fun x => @isconnected_pred _ (P x) (c x)).
Definition dimension_equiv `{Univalence} d {A B} (e : A <~> B) :
  dimension_at_most d A -> dimension_at_most d B.
Proof. destruct (path_universe_uncurried e). exact idmap. Defined.

Definition dimension_unit : dimension_at_most 0 Unit.
Proof.
  intros P c. refine (Trunc_functor (-1) (fun v x => match x return P x with tt => v end) _).
  exact (@center _ (c tt)).
Defined.
Definition dimension_circle `{Univalence} : dimension_at_most 1 Circle.
Proof.
  intros P c. pose proof (@merely_isconnected (-1) (P base) (c base)) as a. strip_truncations.
  pose proof (@merely_path_is0connected _ (P base) (c base) (transport P loop a) a) as p.
  strip_truncations. exact (tr (Circle_ind P a p)).
Defined.
Definition dimension_pushout `{Univalence} (d : nat) {A B C} (f : A -> B) (g : A -> C)
  (da : dimension_at_most d A) (db : dimension_at_most (S d) B)
  (dc : dimension_at_most (S d) C) : dimension_at_most (S d) (Pushout f g).
Proof.
  intros P c.
  pose proof (db (P o pushl) (fun b => c (pushl b))) as l.
  pose proof (dc (P o pushr) (fun z => c (pushr z))) as r.
  strip_truncations.
  pose (Q := fun x : A => transport P (pglue x) (l (f x)) = r (g x)).
  pose proof (da Q (fun x => @isconnected_paths _ (section_threshold d) _ (c (pushr (g x))) _ _)) as e.
  strip_truncations. exact (tr (Pushout_ind P l r e)).
Defined.
Definition dimension_plane `{Univalence} : dimension_at_most 2 real_projective_plane.
Proof.
  refine (dimension_equiv 2 (pointed_equiv_equiv projective_plane_double_cofiber)^-1%equiv _).
  apply (dimension_pushout 1).
  - exact dimension_circle.
  - exact (dimension_succ 1 _ dimension_circle).
  - exact (dimension_succ 1 _ (dimension_succ 0 _ dimension_unit)).
Defined.

(** Connectedness of a space of sections drops by at most one over a
    circle. Only the two low levels needed for the winding bundles occur. *)
Definition circle_sections_connected0 `{Univalence} {C : Type} (d : dimension_at_most 1 C)
  (P : C -> Type) (c : forall x, IsConnected (Tr 1) (P x)) : IsConnected (Tr 0) (forall x, P x).
Proof.
  pose proof (d P (fun x => @isconnected_pred 0 _ (c x))) as inh.
  refine (@isconnected_isconnected_allpath _ (-1) _ inh _). intros f g.
  refine (contr_inhabited_hprop (merely (f = g)) _).
  apply (Trunc_functor (-1) (path_forall f g)).
  exact (d (fun x => f x = g x) (fun x => @isconnected_paths _ 0 _ (c x) _ _)).
Defined.
Definition circle_sections_connected1 `{Univalence} {C : Type} (d : dimension_at_most 1 C)
  (P : C -> Type) (c : forall x, IsConnected (Tr 2) (P x)) : IsConnected (Tr 1) (forall x, P x).
Proof.
  pose proof (d P (fun x => @isconnected_pred 0 _ (@isconnected_pred 1 _ (c x)))) as inh.
  refine (@isconnected_isconnected_allpath _ 0 _ inh _). intros f g.
  refine (@isconnected_equiv' (Tr 0) _ _ (equiv_path_forall f g) _).
  exact (circle_sections_connected0 d (fun x => f x = g x) (fun x => @isconnected_paths _ 1 _ (c x) _ _)).
Defined.
Definition dimension_winding `{Univalence} (n : nat) : dimension_at_most 3 (winding_circle_total n).
Proof.
  intros P c.
  refine (Trunc_functor (-1) (fun (s : forall b (u : plane_winding_bundle n b), P (b;u)) (z : winding_circle_total n) => s z.1 z.2) _).
  apply (dimension_plane (fun b => forall u : plane_winding_bundle n b, P (b;u))).
  intro b. refine (circle_sections_connected1 _ _ (fun u => c (b;u))).
  pose proof (winding_bundle_circle_fibers n b) as e. strip_truncations.
  exact (dimension_equiv 1 e^-1%equiv dimension_circle).
Defined.
Definition dimension_overlap `{Univalence} : dimension_at_most 4 winding_overlap :=
  dimension_pushout 3 (winding_circle_map 4) (winding_circle_map 3)
    (dimension_winding 1) (dimension_succ 3 _ (dimension_winding 4))
    (dimension_succ 3 _ (dimension_winding 3)).

Definition contract_from_dimension `{Univalence} (d : nat) (X : Type) (x : X)
  (h : dimension_at_most d X) (c : IsConnected (Tr (section_threshold d).+1) X) : Contr X.
Proof.
  pose proof (h (fun y => x=y) (fun y => @isconnected_paths _ (section_threshold d) X c x y)) as s.
  strip_truncations. exact (Build_Contr _ x s).
Defined.


(** Freudenthal converts a suspension contraction and simple
    connectedness to the finite connectivity needed below. *)
Definition freudenthal_contraction `{Univalence} (n : trunc_index) (X : Type)
  (c : IsConnected (Tr n.+1) X) (s : Contr (Susp X)) :
  IsConnected (Tr (n +2+ n)%trunc) X.
Proof.
  exact (@isconnected_conn_map_isconnected (Tr (n +2+ n)%trunc) _ _ (@merid X)
    (@freudenthal _ n X c) (@isconnected_contr _ _ (@contr_paths_contr _ s North South))).
Defined.
Definition five_connected_from_suspension `{Univalence} (X : Type)
  (c : IsConnected (Tr 1) X) (s : Contr (Susp X)) : IsConnected (Tr 5) X.
Proof.
  pose (c2 := freudenthal_contraction 0 X c s).
  pose (c4 := freudenthal_contraction 1 X c2 s).
  exact (@isconnected_pred 5 X (freudenthal_contraction 2 X (@isconnected_pred 3 X c4) s)).
Defined.
(** With a five-dimensional fifth vertex, testing the five-truncation
    suffices for the contraction of this specific pushout. *)
Definition winding_finite_contraction `{Univalence} {W : Type} (r : winding_overlap -> W)
  (dw : dimension_at_most 5 W) (c : IsConnected (Tr 5) (Pushout winding_overlap_projection r)) :
  Contr (Pushout winding_overlap_projection r).
Proof.
  refine (contract_from_dimension 5 _ (pushl (point real_projective_plane)) _ c).
  apply (dimension_pushout 4); [exact dimension_overlap| |exact dw].
  exact (dimension_succ 4 _ (dimension_succ 3 _ (dimension_succ 2 _ dimension_plane))).
Defined.

Definition winding_suspension_delooping `{Univalence} {W : Type}
  (r : winding_overlap -> W) (r4 : IsTruncMap 1 (r o pushl)) (r3 : IsTruncMap 1 (r o pushr))
  (dw : dimension_at_most 5 W)
  (sc : IsConnected (Tr 1) (Pushout winding_overlap_projection r))
  (s : Contr (Susp (Pushout winding_overlap_projection r))) :
  {B : pType & prod (IsConnected (Tr 0) B) (loops B <~>* psphere 3)} :=
  winding_diagram_delooping r r4 r3
    (winding_finite_contraction r dw (five_connected_from_suspension _ sc s)).
