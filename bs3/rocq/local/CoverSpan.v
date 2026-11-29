From HoTT Require Import Basics Types Pointed HFiber Truncations.
From HoTT.Colimits Require Import Pushout.
From HoTT.Spaces Require Import Spheres.
From HoTT.Modalities Require Import Descent.
Require Import ProjectivePlane.

Local Open Scope pointed_scope.
Local Open Scope path_scope.

(** A map with 1-truncated fibers identifies the 2-connected covers
    of its domain and codomain.  We retain the explicit forward map for
    the subsequent pushout calculation. *)
Definition cover2_family (X : Type) := hfiber (@tr 2 X).
Definition cover2_map {X Y : Type} (f : X -> Y) (b : Tr 2 X) :
  cover2_family X b -> cover2_family Y (Trunc_functor 2 f b) :=
  fun t => (f t.1; ap (Trunc_functor 2 f) t.2).

Definition cover2_equiv `{Univalence} {X Y : Type} (f : X -> Y)
  (t : IsTruncMap 1 f) (b : Tr 2 X)
  : cover2_family X b <~> cover2_family Y (Trunc_functor 2 f b).
Proof.
  refine (Build_Equiv _ _ (cover2_map f b) _).
  napply (OO_isequiv_mapino_isconnected (Tr 2) (Tr 1)).
  - apply O_lex_leq_Tr.
  - exact (isconnected_pred 1 _ (H:=conn_map_to_O (O:=Tr 2) X b)).
  - exact (conn_map_to_O (O:=Tr 2) Y _).
  - apply (cancelL_mapinO (Tr 1) _ pr1).
    + intro y. napply (istrunc_equiv_istrunc _ (hfiber_fibration y _)). exact _.
    + change (IsTruncMap 1 (f o @pr1 X (fun x => tr x = b))).
      refine (@istruncmap_compose 1 _ _ _ pr1 f t _).
      intro x. napply (istrunc_equiv_istrunc _ (hfiber_fibration x _)). exact _.
Defined.

Section CoverSpan.
  Context `{Univalence} {X Y Z : Type} (f : X -> Y) (g : X -> Z)
    (tf : IsTruncMap 1 f) (tg : IsTruncMap 1 g).

  Let F := Trunc_functor 2 f.
  Let G := Trunc_functor 2 g.

  Local Definition cover_span_data : poDescent F G.
  Proof.
    snapply Build_poDescent.
    - exact (cover2_family Y).
    - exact (cover2_family Z).
    - intro x. exact (cover2_equiv g tg x oE (cover2_equiv f tf x)^-1).
  Defined.

  Definition cover_span_family := fam_podescent cover_span_data.

  (** Gluing along the fiber equivalences reconstructs the original
      pushout upstairs.  In particular a purely geometric span can
      supply the total space of an untruncated sphere fibration. *)
  Definition cover_span_total : sig cover_span_family <~> Pushout f g.
  Proof.
    refine (_ oE equiv_pod_flatten cover_span_data).
    symmetry.
    pose (edge := equiv_functor_sigma_id (cover2_equiv f tf)
               oE equiv_fibration_replacement (@tr 2 X)).
    refine (equiv_pushout edge (equiv_fibration_replacement (@tr 2 Y))
            (equiv_fibration_replacement (@tr 2 Z)) _ _).
    - intro x. reflexivity.
    - intro x. apply (ap (fun z => (G (tr x);z))).
      refine ((ap (cover2_equiv g tg (tr x))
                 (eissect (cover2_equiv f tf (tr x)) (x;1)))^).
  Defined.
End CoverSpan.

(** Pointing the span at the projective plane gives the specified S³
    fiber before imposing any local or arithmetic hypotheses. *)
Definition plane_span_origin `{Univalence} {X Z : Type}
  (f : X -> real_projective_plane) (g : X -> Z)
  (tf : IsTruncMap 1 f) (tg : IsTruncMap 1 g) :
  [cover_span_family f g tf tg (pushl (tr (point real_projective_plane))),
    (point real_projective_plane;1)] <~>* psphere 3
  := projective_plane_connected_cover.

Section OrientedSpan.
  Context `{Univalence} {X Z : Type} (f : X -> real_projective_plane) (g : X -> Z)
    (tf : IsTruncMap 1 f) (tg : IsTruncMap 1 g).

  Let B : pType := [Pushout (Trunc_functor 2 f) (Trunc_functor 2 g),
                     pushl (tr (point real_projective_plane))].
  Let P := cover_span_family f g tf tg.

  Local Definition span_fibers_connected (b : B) : IsConnected (Tr 2) (P b).
  Proof.
    refine (Pushout_ind (fun b => IsConnected (Tr 2) (P b))
           (conn_map_to_O (O:=Tr 2) real_projective_plane)
           (conn_map_to_O (O:=Tr 2) Z) _ b).
    intro x. apply path_ishprop.
  Defined.

  Definition plane_span_base_connected
    (c : IsConnected (Tr 1) (Pushout f g)) : IsConnected (Tr 1) B.
  Proof.
    pose (ce := isconnected_equiv' (Tr 1) _ (cover_span_total f g tf tg)^-1 c).
    assert (proj : IsConnMap (Tr 1) (@pr1 B P)).
    { apply conn_map_pr1. intro b. exact (@isconnected_pred 1 _ (span_fibers_connected b)). }
    exact (@contr_equiv _ _ (Trunc_functor 1 (@pr1 B P))
            (O_inverts_conn_map (Tr 1) pr1) ce).
  Defined.

  Definition plane_span_orientation (c : IsConnected (Tr 1) (Pushout f g)) :
    forall b : B, Tr 0 (P b <~> Sphere 3).
  Proof.
    refine (@conn_point_elim _ 0 B (plane_span_base_connected c)
       (fun b => Tr 0 (P b <~> Sphere 3)) _ _).
    exact (tr (plane_span_origin f g tf tg : _ <~> _)).
  Defined.
End OrientedSpan.
