From HoTT Require Import Basics Types Pointed Truncations HFiber.
From HoTT.Homotopy Require Import HSpace HSpaceS1 Hopf Join Suspension.
From HoTT.Spaces Require Import Circle Spheres.
From HoTT.Universes Require Import TruncType.
From HoTT.Modalities Require Import Modality Descent.

Local Open Scope pointed_scope.
Local Open Scope path_scope.

(** The component of the two-element set in the universe of sets is
    B(C2).  Join three copies of its tautological double cover fiberwise:
    this is the Borel construction of the antipodal action on S^2. *)
Definition two_point_sets := { X : HSet & merely (X = Build_HSet Bool) }.
Definition two_point_origin : two_point_sets := (Build_HSet Bool; tr 1).
Definition plane_family (X : two_point_sets) : Type := join_power X.1 3.

Local Definition sphere_to_plane_fiber : Sphere 2 <~> plane_family two_point_origin
  := (equiv_bool_pow_sphere 3)^-1.

Definition real_projective_plane : pType :=
  [sig plane_family, (two_point_origin; sphere_to_plane_fiber North)].
Definition antipodal_cover_classifier : real_projective_plane ->* [two_point_sets, two_point_origin]
  := Build_pMap pr1 1.

Definition projective_plane_double_cover :
  psphere 2 <~>* pfiber antipodal_cover_classifier.
Proof.
  snapply Build_pEquiv'.
  - exact (hfiber_fibration two_point_origin plane_family oE sphere_to_plane_fiber).
  - reflexivity.
Defined.

Local Definition complex_hopf `{Univalence} := hopf_construction (psphere 1).

Local Definition complex_total_sphere `{Univalence} :
  psigma complex_hopf <~>* psphere 3.
Proof.
  refine (_ o*E pequiv_hopf_total_join (psphere 1)).
  snapply Build_pEquiv'.
  - exact (equiv_join_sphere 2 2).
  - reflexivity.
Defined.

(** A map with 1-truncated fibers from a 2-connected type identifies the
    source with the 2-connected cover at the image of the base point. *)
Local Definition connected_cover_comparison `{Univalence} {E : pType} {B : Type}
  (f : E -> B) (c : IsConnected 2 E) (t : IsTruncMap 1 f) :
  E <~>* pfiber (@ptr 2 [B, f (point E)]).
Proof.
  pose (P := fun x : E => @tr 2 B (f x) = tr (f (point E))).
  pose (q := conn_point_elim 1 P 1).
  pose (lift := fun x : E => @exist B (fun b => @tr 2 B b = tr (f (point E))) (f x) (q x)).
  snapply Build_pEquiv'.
  - refine (Build_Equiv _ _ lift _).
    napply (OO_isequiv_mapino_isconnected (Tr 2) (Tr 1)).
    + apply O_lex_leq_Tr.
    + exact (isconnected_pred 1 E).
    + exact (conn_map_to_O (O:=Tr 2) B (tr (f (point E)))).
    + intro z.
      napply (istrunc_equiv_istrunc _ (hfiber_hfiber_compose_map lift pr1 z)).
      snapply istrunc_sigma.
      * exact (t z.1).
      * intro w. napply @istrunc_succ.
        napply @istrunc_paths.
        napply (istrunc_equiv_istrunc _ (hfiber_fibration _ _)).
        exact _.
  - apply (ap (fun p => (f (point E); p))).
    exact (@conn_point_elim_comp _ 1 E c P _ 1).
Defined.

(** The classifying map's fiber inclusion has set-valued fibers. *)
Local Definition fiber_inclusion_fiber {B} (P : B -> Type) (a b : B) (v : P b) :
  hfiber (@exist B P a) (b; v) <~> (a = b).
Proof.
  refine (_ oE equiv_functor_sigma_id (fun u => (equiv_path_sigma P (a;u) (b;v))^-1)).
  refine (_ oE equiv_sigma_symm (fun u (p : a = b) => p # u = v)).
  snapply equiv_sigma_contr.
  intro p. revert v. destruct p. intro v. apply contr_basedpaths'.
Defined.

Definition projective_plane_connected_cover `{Univalence} :
  pfiber (@ptr 2 real_projective_plane) <~>* psphere 3.
Proof.
  refine (complex_total_sphere o*E _^-1*).
  pose (i := @exist _ plane_family two_point_origin).
  pose (f := i o sphere_to_plane_fiber o @pr1 _ complex_hopf).
  snapply (@connected_cover_comparison _ (psigma complex_hopf) real_projective_plane f).
  - exact (isconnected_equiv' 2 (Sphere 3) complex_total_sphere^-1 (isconnected_sn 1)).
  - unfold f.
    napply (istruncmap_compose 1 (@pr1 _ complex_hopf) (i o sphere_to_plane_fiber)).
    + napply (istruncmap_compose 1 sphere_to_plane_fiber i).
      * intros [b v].
        napply (istrunc_equiv_istrunc _ (fiber_inclusion_fiber plane_family _ b v)^-1).
        assert (IsTrunc 1 two_point_sets) by (unfold two_point_sets; exact _).
        exact _.
      * intro v. apply istrunc_contr.
    + intro b.
      napply (istrunc_equiv_istrunc _ (hfiber_fibration b complex_hopf)).
      refine (conn_point_elim (-1) (fun b => IsTrunc 1 (complex_hopf b)) _ b).
      napply (istrunc_equiv_istrunc _ equiv_S1_Circle^-1).
      exact _.
Defined.
