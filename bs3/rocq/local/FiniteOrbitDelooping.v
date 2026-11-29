From HoTT Require Import Basics Types Pointed HFiber Truncations Colimits.Pushout.
From HoTT.Spaces Require Import Spheres.
Require Import CoverSpan CoverCocone ProjectivePlane BundleConnectivity.
Require Import QuaternionicCircleBundle.

Local Open Scope pointed_scope.
Local Open Scope path_scope.
Local Opaque cover_cocone_base cover_cocone_equiv cover_span_family cover_span_total.

(** The five spaces in a finite orbit diagram have shape
    Y <- X -> Z, with compatible maps of this span to RP^2 and W.
    Forming two pushouts downstairs glues the 2-connected covers of all
    five spaces. Only the six original edges must be 1-truncated. *)
Section OrbitDiagram.
  Universe u v.
  Constraint u < v.
  Local Notation RP := real_projective_plane@{u Set Set Set Set Set Set Set Set Set Set}.
  Context `{Univalence} {X Y Z W : Type@{u}} (f : X -> Y) (g : X -> Z)
    (tf : IsTruncMap 1 f) (tg : IsTruncMap 1 g)
    (l : Pushout@{u u u u} f g -> RP) (r : Pushout f g -> W)
    (ly : IsTruncMap 1 (l o pushl)) (lz : IsTruncMap 1 (l o pushr))
    (ry : IsTruncMap 1 (r o pushl)) (rz : IsTruncMap 1 (r o pushr)).

  Local Notation cocone_base := cover_cocone_base@{u u u u u u u u u u v v}.
  Local Notation cocone_equiv := cover_cocone_equiv@{u u u u u u u u u u v v u u v u}.
  Let L := cocone_base f g tf tg l.
  Let R := cocone_base f g tf tg r.
  Let eL := cocone_equiv f g tf tg l ly lz.
  Let eR := cocone_equiv f g tf tg r ry rz.
  Let J := cover_span_total@{u u u u u u u v v} f g tf tg.

  Definition orbit_diagram_base : pType :=
    [Pushout@{u u u u} L R, pushl (tr (point RP))].

  Local Definition orbit_descent : poDescent L R.
  Proof.
    snapply Build_poDescent.
    - exact (cover2_family real_projective_plane).
    - exact (cover2_family W).
    - intro b. exact (equiv_compose' (eR b) (equiv_inverse (eL b))).
  Defined.

  Definition orbit_diagram_family : pFam orbit_diagram_base :=
    @Build_pFam orbit_diagram_base (fam_podescent orbit_descent) (point RP;1).

  Local Definition total_fiber_projection (T : Type) (z : sig (cover2_family T)) :
    (equiv_fibration_replacement (@tr 2 T))^-1 z = z.2.1.
  Proof. destruct z as [t [x p]]. destruct p. reflexivity. Defined.

  Definition orbit_diagram_total : sig orbit_diagram_family <~> Pushout l r.
  Proof.
    refine (_ oE equiv_pod_flatten orbit_descent).
    pose (edge := J oE equiv_functor_sigma_id (fun b => (eL b)^-1%equiv)).
    refine (equiv_pushout edge (equiv_fibration_replacement (@tr 2 _))^-1%equiv
             (equiv_fibration_replacement (@tr 2 _))^-1%equiv _ _).
    - intros [b t]. refine (total_fiber_projection _ _ @ _).
      refine ((ap pr1 (eisretr (eL b) t))^ @ _).
      exact (cover_cocone_total_beta f g tf tg l ly lz b ((eL b)^-1 t)).
    - intros [b t]. refine (total_fiber_projection _ _ @ _).
      exact (cover_cocone_total_beta f g tf tg r ry rz b ((eL b)^-1 t)).
  Defined.

  (** A contraction of the finite geometric pushout now suffices for an
      integral delooping. This criterion has no localization hypotheses. *)
  Definition orbit_diagram_delooping (contract_total : Contr (Pushout l r)) :
    {B : pType & prod (IsConnected (Tr 0) B) (loops B <~>* psphere 3)}.
  Proof.
    pose (ct := @contr_equiv' _ _ orbit_diagram_total^-1 contract_total).
    exists orbit_diagram_base. split.
    - assert (fc : forall b : orbit_diagram_base, IsConnected (Tr 2) (orbit_diagram_family b)).
      { refine (Pushout_ind (fun b => IsConnected (Tr 2) (orbit_diagram_family b))
           (conn_map_to_O (O:=Tr 2) real_projective_plane) (conn_map_to_O (O:=Tr 2) W) _).
        intro b. apply path_ishprop. }
      assert (cp : IsConnMap (Tr 0) (@pr1 _ orbit_diagram_family)).
      { apply conn_map_pr1. intro b. exact (@isconnected_pred 0 _ (@isconnected_pred 1 _ (fc b))). }
      exact (@contr_equiv _ _ (Trunc_functor 0 (@pr1 _ orbit_diagram_family))
               (O_inverts_conn_map (Tr 0) pr1) (@isconnected_contr (Tr 0) _ ct)).
    - exact (projective_plane_connected_cover o*E
             loops_of_contractible_bundle orbit_diagram_family ct).
  Defined.
End OrbitDiagram.

(** Three circle bundles over the real projective plane give four of the
    five vertices and four of the six edges of the diagram. The common
    projection is strict on the two winding maps. *)
Section WindingDiagram.
  Context `{Univalence}.
  Definition winding_overlap := Pushout (winding_circle_map 4) (winding_circle_map 3).
  Definition winding_overlap_projection : winding_overlap -> real_projective_plane :=
    @Pushout_rec _ _ _ (winding_circle_map 4) (winding_circle_map 3) _
      (winding_circle_projection 4) (winding_circle_projection 3) (fun _ => 1).

  Definition winding_diagram_delooping {W : Type} (r : winding_overlap -> W)
    (r4 : IsTruncMap 1 (r o pushl)) (r3 : IsTruncMap 1 (r o pushr))
    (c : Contr (Pushout winding_overlap_projection r)) :
    {B : pType & prod (IsConnected (Tr 0) B) (loops B <~>* psphere 3)} :=
    orbit_diagram_delooping (winding_circle_map 4) (winding_circle_map 3)
      (winding_circle_map_truncated 4) (winding_circle_map_truncated 3)
      winding_overlap_projection r (winding_projection_truncated 4)
      (winding_projection_truncated 3) r4 r3 c.
End WindingDiagram.
