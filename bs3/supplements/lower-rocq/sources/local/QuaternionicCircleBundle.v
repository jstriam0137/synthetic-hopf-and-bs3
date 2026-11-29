From HoTT Require Import Basics Types Pointed Truncations HFiber.
From HoTT.Homotopy Require Import HSpace Join Suspension.
From HoTT.Spaces Require Import Circle Spheres.
From HoTT.Modalities Require Import Modality.
Require Import ProjectivePlane PlaneMonodromy.

Local Open Scope path_scope.
Local Open Scope pointed_scope.

(** The coefficient space is the 2-truncation of the 2-sphere. The
   suspension of the fourfold winding map gives our class in degree two. *)
Fixpoint winding_word (n : nat) : base = base :=
  match n with O => 1 | S m => winding_word m @ loop end.

Definition circle_winding (n : nat) := Circle_rec Circle base (winding_word n).
Definition circle_winding_generator n : ap (circle_winding n) loop = winding_word n
  := Circle_rec_beta_loop _ _ _.

Definition wind_four := circle_winding 4.
Definition wind_four_generator : ap wind_four loop = (loop @ loop) @ (loop @ loop).
Proof.
  refine (circle_winding_generator 4 @ _). cbn. hott_simpl.
Defined.

Local Definition suspended_winding n : Sphere 2 -> Sphere 2 :=
  functor_susp (Circle_to_S1 o circle_winding n o S1_to_Circle).

(** In winding number one use the identity representative, so that
    postcomposition gives maps from that bundle to every winding number. *)
Local Definition coefficient_endomorphism (n : nat) :
  Tr 2 (Sphere 2) -> Tr 2 (Sphere 2) :=
  match n with
  | 1%nat => idmap
  | _ => Trunc_functor 2 (suspended_winding n)
  end.

Definition plane_winding_class (n : nat) : Sphere 2 -> Tr 2 (Sphere 2) :=
  coefficient_endomorphism n o tr.

Local Definition wind_one_identity : circle_winding 1 == idmap.
Proof.
  snapply Circle_ind. 1: reflexivity.
  transport_paths FlFr. apply equiv_p1_1q.
  rewrite circle_winding_generator, ap_idmap. apply concat_1p.
Defined.

Definition winding_class_is_suspension (n : nat) :
  plane_winding_class n == tr o suspended_winding n.
Proof.
  intros x. destruct n as [|[|n]]; try reflexivity.
  apply ap. symmetry. refine (functor2_susp _ x @ functor_susp_idmap x).
  intro y. exact (ap Circle_to_S1 (wind_one_identity (S1_to_Circle y))
                  @ eissect equiv_S1_Circle y).
Defined.

Definition plane_degree_four := plane_winding_class 4.

Local Definition label_join {A B : Type} (e : A -> B) :
  join_power A 3 -> join_power B 3 :=
  functor_join e (functor_join e (functor_join e idmap)).

Local Definition read_label (y : real_projective_plane) (e : y.1.1 <~> Bool) : Sphere 2
  := equiv_bool_pow_sphere 3 (label_join e y.2).

(** The two labelings of the double cover determine a pair of points.
    Their common cones form a path space without choosing an ordering. *)
Definition plane_winding_bundle (n : nat) (y : real_projective_plane) :=
  {a : Tr 2 (Sphere 2) & forall e : y.1.1 <~> Bool, a = plane_winding_class n (read_label y e)}.
Definition plane_degree_four_bundle := plane_winding_bundle 4.

Local Definition cone_pair {Y : Type} (u v : Y) :
  {a : Y & ((a = u) * (a = v))%type} <~> (u = v).
Proof.
  refine (equiv_adjointify (fun w => (fst w.2)^ @ snd w.2)
                           (fun p => (u; (1,p))) _ _).
  - intro p. apply concat_1p.
  - intros [a [p q]]. destruct p. cbn. rewrite concat_1p. reflexivity.
Defined.

Definition winding_bundle_at_labels `{Funext} (n : nat) (y : real_projective_plane)
  (l : Bool <~> (y.1.1 <~> Bool)) :
  plane_winding_bundle n y <~>
  (plane_winding_class n (read_label y (l false)) = plane_winding_class n (read_label y (l true))).
Proof.
  refine (cone_pair _ _ oE equiv_functor_sigma_id (fun a => equiv_bool_forall_prod
    (fun b => a = plane_winding_class n (read_label y (l b))) oE _)).
  exact (equiv_functor_forall_pb (P:=fun e => a = plane_winding_class n (read_label y e)) l).
Defined.

(** Pulling back to the sphere fixes the labeling. The other labeling is
    the simultaneous antipodal interchange of the three two-point factors. *)
Definition winding_bundle_pullback `{Funext} (n : nat) (z : plane_family two_point_origin) :
  plane_winding_bundle n (two_point_origin; z) <~>
  (plane_winding_class n (equiv_bool_pow_sphere 3 (label_join negb z)) =
   plane_winding_class n (equiv_bool_pow_sphere 3 (label_join idmap z))).
Proof.
  exact (winding_bundle_at_labels n (two_point_origin; z) equiv_bool_aut_bool).
Defined.

Local Definition label_join_identity (A : Type) :
  @label_join A A idmap == idmap.
Proof.
  intro z.
  refine (functor2_join (fun _ => 1) _ z @ functor_join_idmap z).
  intro w. exact (functor2_join (fun _ => 1) functor_join_idmap w @ functor_join_idmap w).
Defined.

Definition sphere2_antipodal (x : Sphere 2) : Sphere 2 :=
  equiv_bool_pow_sphere 3 (label_join negb ((equiv_bool_pow_sphere 3)^-1 x)).

Definition winding_bundle_pullback_on_sphere `{Funext} (n : nat) (x : Sphere 2) :
  plane_winding_bundle n (two_point_origin; (equiv_bool_pow_sphere 3)^-1 x) <~>
    (plane_winding_class n x = plane_winding_class n (sphere2_antipodal x)).
Proof.
  pose (z := (equiv_bool_pow_sphere 3)^-1 x).
  pose (q := ap (equiv_bool_pow_sphere 3) (label_join_identity Bool z)
             @ eisretr (equiv_bool_pow_sphere 3) x).
  refine (_ oE winding_bundle_pullback n z).
  refine (_ oE equiv_path_inverse _ _).
  exact (equiv_concat_l (ap (plane_winding_class n) q)^ _).
Defined.

Local Definition coefficient_paths_are_circles `{Univalence} (u v : Sphere 2) :
  merely ((@tr 2 _ u = tr v) <~> Circle).
Proof.
  pose proof (merely_path_is0connected (Sphere 2) North u) as p.
  pose proof (merely_path_is0connected (Sphere 2) North v) as q.
  strip_truncations. destruct p, q. apply tr.
  pose (r := @PlaneMonodromy.circle_unit2 _ (psphere 1) (tr 1)).
  exact (equiv_S1_Circle oE (Build_Equiv _ _ _ r)^-1).
Defined.

Definition winding_bundle_circle_fibers `{Univalence} (n : nat) (y : real_projective_plane) :
  merely (plane_winding_bundle n y <~> Circle).
Proof.
  destruct y as [X z].
  assert (q : merely (two_point_origin = X)).
  { refine (Trunc_functor (-1) _ X.2). intro p. apply path_sigma_hprop. exact p^. }
  strip_truncations. destruct q.
  refine (Trunc_functor (-1) (fun e => e oE winding_bundle_pullback n z) _).
  destruct n as [|[|n]]; apply coefficient_paths_are_circles.
Defined.

Local Definition winding_fibers_truncated `{Univalence} n y : IsTrunc 1 (plane_winding_bundle n y).
Proof.
  pose proof (winding_bundle_circle_fibers n y) as e. strip_truncations.
  exact (istrunc_equiv_istrunc _ e^-1).
Defined.

Local Definition base_path :
  plane_winding_class 1 (equiv_bool_pow_sphere 3 (label_join negb (point real_projective_plane).2)) =
  plane_winding_class 1 (equiv_bool_pow_sphere 3 (label_join idmap (point real_projective_plane).2)).
Proof.
  apply (ap (plane_winding_class 1 o equiv_bool_pow_sphere 3)).
  change (@joinl Bool (join_power Bool 2) false = joinl true).
  exact (jglue false (joinl true) @ (jglue true (joinl true))^).
Defined.

Local Definition cone_origin `{Funext} : plane_winding_bundle 1 (point real_projective_plane) :=
  (winding_bundle_pullback 1 _)^-1 base_path.

(** Postcomposition acts on both sides of the cone and preserves its base
    point over the projective plane. *)
Definition winding_bundle_map n y (c : plane_winding_bundle 1 y) : plane_winding_bundle n y :=
  (coefficient_endomorphism n c.1; fun e => ap (coefficient_endomorphism n) (c.2 e)).

Local Definition winding_map_one `{Funext} y (c : plane_winding_bundle 1 y) :
  winding_bundle_map 1 y c = c.
Proof.
  destruct c as [a p]. apply (ap (exist _ a)). apply path_forall. intro e. apply ap_idmap.
Defined.

Definition winding_circle_total `{Funext} (n : nat) : pType :=
  [sig (plane_winding_bundle n), (point real_projective_plane; winding_bundle_map n _ cone_origin)].

Definition winding_circle_projection `{Funext} n : winding_circle_total n ->* real_projective_plane :=
  Build_pMap pr1 1.

Definition winding_projection_truncated `{Univalence} n : IsTruncMap 1 (winding_circle_projection n).
Proof.
  intro y. napply (istrunc_equiv_istrunc _ (hfiber_fibration y (plane_winding_bundle n))).
  apply winding_fibers_truncated.
Defined.

Definition winding_circle_map `{Funext} (n : nat) : winding_circle_total 1 ->* winding_circle_total n.
Proof.
  refine (Build_pMap (functor_sigma idmap (winding_bundle_map n)) _).
  exact (ap (fun p => (point real_projective_plane; winding_bundle_map n _ p))
           (winding_map_one _ cone_origin)).
Defined.

Definition winding_circle_map_over_plane `{Funext} n (x : winding_circle_total 1) :
  winding_circle_projection n (winding_circle_map n x) = winding_circle_projection 1 x := 1.

Definition winding_circle_map_truncated `{Univalence} n : IsTruncMap 1 (winding_circle_map n).
Proof.
  intros [y c].
  napply (istrunc_equiv_istrunc _ (hfiber_functor_sigma_idmap _ _ (winding_bundle_map n) y c)^-1).
  snapply istrunc_sigma.
  - apply winding_fibers_truncated.
  - intro d. napply @istrunc_succ. napply @istrunc_paths. apply winding_fibers_truncated.
Defined.

Definition winding_circle_connected_cover `{Univalence} n :
  pfiber (@ptr 2 (winding_circle_total n)) <~>* psphere 3.
Proof.
  refine (projective_plane_connected_cover o*E _).
  pose (E := pfiber (@ptr 2 (winding_circle_total n))).
  pose (g := winding_circle_projection n o @pr1 _ (fun x : winding_circle_total n =>
    @tr 2 _ x = tr (point (winding_circle_total n)))).
  snapply (@ProjectivePlane.connected_cover_comparison _ E real_projective_plane g).
  - exact (conn_map_to_O (O:=Tr 2) (winding_circle_total n) (tr (point (winding_circle_total n)))).
  - napply (istruncmap_compose 1 _ _).
    + exact (winding_projection_truncated n).
    + intro x. napply (istrunc_equiv_istrunc _ (hfiber_fibration x _)).
      exact _.
Defined.

Definition degree_four_bundle_pullback_on_sphere `{Funext} := winding_bundle_pullback_on_sphere 4.
Definition degree_four_circle_connected_cover `{Univalence} := winding_circle_connected_cover 4.
Definition degree_four_circle_total `{Funext} := winding_circle_total 4.
Definition degree_four_circle_projection `{Funext} := winding_circle_projection 4.
Definition plane_degree_four_circle_fibers `{Univalence} := winding_bundle_circle_fibers 4.
Definition degree_four_projection_truncated `{Univalence} := winding_projection_truncated 4.

(** The two maps out of the winding-one total space. *)
Definition winding_one_to_three `{Funext} := winding_circle_map 3.
Definition winding_one_to_four `{Funext} := winding_circle_map 4.
