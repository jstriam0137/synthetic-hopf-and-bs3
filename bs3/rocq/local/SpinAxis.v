From HoTT Require Import Basics Types Pointed HFiber Truncations.
From HoTT.Homotopy Require Import Cover Suspension Join.
From HoTT.Universes Require Import TruncType.
From HoTT.Spaces Require Import Spheres Circle.
Require Import ProjectivePlane HopfSpinLift PlaneMonodromy QuaternionicCircleBundle.

Local Open Scope pointed_scope.
Local Open Scope path_scope.

(** Intrinsic circle of tangent directions between antipodal points. Its
    definition uses the 2-truncation of the moving sphere itself. *)
Definition axis_direction {V : Type} (a : V -> V) (x : V) :=
  @tr 2 V x = tr (a x).
Definition axis_frames {V : Type} (a : V -> V) := sig (axis_direction a).

Local Definition eval_sphere_component `{Univalence} (V : Type)
  (model : merely (Sphere 2 = V :> Type)) (x : V) (T : Type) (t2 : IsTrunc 2 T)
  (c : IsConnected (Tr 1) T) (d : Tr 0 (V -> T)) :
  IsEquiv (fun f : comp (V -> T) d => f.1 x).
Proof.
  strip_truncations. destruct model.
  pose proof (merely_path_is0connected (Sphere 2) North x) as q.
  strip_truncations. destruct q.
  exact (equiv_isequiv (spin_component_eval T t2 c (tr d))).
Defined.

Local Definition norm_path_at_zero {Y : Type} {y : Y} {u v : y=y}
  (s : 1 = u) : (u @ v = 1) <~> (u = v).
Proof.
  destruct s. exact (equiv_path_inverse _ _ oE equiv_concat_l (concat_1p v)^ _).
Defined.

Section OneSphere.
  Context `{Univalence} (V : Type) (a : V -> V) (d : Tr 0 (V -> spin_coeff))
    (charts : merely {e : V <~> Sphere 2 & d = tr (tr o e)})
    (d0 : Trunc_functor 0 (spin_norm a) d = tr (fun _ => point HopfSpinLift.spin_loops)).

  Local Definition has_model : merely (Sphere 2 = V :> Type) :=
    Trunc_functor (-1) (fun c => (path_universe_uncurried c.1)^) charts.

  Local Definition degree_equiv (f : spin_classes V d) : Tr 2 V <~> spin_coeff.
  Proof.
    refine (Build_Equiv _ _ (@Trunc_rec 2 V spin_coeff (istrunc_truncation _ _) f.1) _).
    destruct f as [f h]. cbn. strip_truncations. destruct charts as [e q].
    pose proof ((equiv_path_Tr (n:=-1) f (tr o e))^-1 (h @ q)) as w.
    strip_truncations. destruct w^.
    change (IsEquiv (Trunc_functor 2 e)). exact _.
  Defined.

  Local Definition anchor_eval (x : V) : spin_classes V d <~> spin_coeff :=
    Build_Equiv _ _ _ (eval_sphere_component V has_model x spin_coeff _ spin_coeff_connected d).

  Local Definition norm_at_anchor (x : V) (f : spin_classes V d)
    (px : f.1 x = point spin_coeff) :
    (spin_norm a f.1 = fun _ => point HopfSpinLift.spin_loops) <~> axis_direction a x.
  Proof.
    pose (dZ := tr (fun _ : V => point HopfSpinLift.spin_loops) : Tr 0 _).
    pose (u := @exist _ (fun n : V -> HopfSpinLift.spin_loops => tr n = dZ)
      (spin_norm a f.1) (ap (Trunc_functor 0 (spin_norm a)) f.2 @ d0)).
    pose (z := @exist _ (fun n : V -> HopfSpinLift.spin_loops => tr n = dZ)
      (fun _ => point HopfSpinLift.spin_loops) 1).
    pose (E := Build_Equiv _ _ _
      (eval_sphere_component V has_model x HopfSpinLift.spin_loops _ spin_loops_connected dZ)).
    refine (_ oE equiv_ap' E u z oE equiv_path_sigma_hprop u z).
    refine (_ oE norm_path_at_zero (ap spin_coeff_loops px @ point_eq spin_coeff_loops)^).
    exact (equiv_ap' (pointed_equiv_equiv spin_coeff_loops oE degree_equiv f)
      (tr x) (tr (a x)))^-1%equiv.
  Defined.

  Local Definition reorder_frames :
    {s : spin_lifts V a d & hfiber s.1.1 (point spin_coeff)}
    <~> {x : V & {f : hfiber (anchor_eval x) (point spin_coeff)
                         & spin_norm a f.1.1 = fun _ => point HopfSpinLift.spin_loops}}.
  Proof.
    snapply equiv_adjointify.
    - intros [[f det] [x p]]. exact (x; ((f;p);det)).
    - intros [x [[f p] det]]. exact ((f;det); (x;p)).
    - intros [x [[f p] det]]. reflexivity.
    - intros [[f det] [x p]]. reflexivity.
  Defined.

  Definition spin_fiber_axis_frames :
    {s : spin_lifts V a d & hfiber s.1.1 (point spin_coeff)} <~> axis_frames a.
  Proof.
    refine (_ oE reorder_frames). apply equiv_functor_sigma_id. intro x.
    refine (_ oE equiv_functor_sigma_id (fun f => norm_at_anchor x f.1 f.2)).
    exact (@equiv_contr_sigma (hfiber (anchor_eval x) (point spin_coeff))
      (fun _ => axis_direction a x) _).
  Defined.
End OneSphere.

Definition spin_total_axis_frames `{Univalence} {B : Type} (A : B -> Type)
  (a : forall b, A b -> A b) (d : forall b, Tr 0 (A b -> spin_coeff))
  (charts : forall b, merely {e : A b <~> Sphere 2 & d b = tr (tr o e)})
  (d0 : forall b, Trunc_functor 0 (spin_norm (a b)) (d b) = tr (fun _ => point HopfSpinLift.spin_loops)) :
  spin_hopf_total A a d <~> {b : B & axis_frames (a b)}.
Proof.
  refine (equiv_functor_sigma_id (fun b => spin_fiber_axis_frames (A b) (a b) (d b) (charts b) (d0 b)) oE _).
  exact (equiv_sigma_assoc (fun b => spin_lifts (A b) (a b) (d b)) (spin_hopf_family A a d))^-1%equiv.
Defined.

(** This base map is the specified double cover of RP². The intrinsic
    tangent-circle model is the pullback of the winding-one family
    along this map. *)
Definition axis_sphere_to_plane (x : Sphere 2) : real_projective_plane :=
  (two_point_origin; ProjectivePlane.sphere_to_plane_fiber x).

Definition axis_winding_pullback `{Funext} (n : nat) :=
  {x : Sphere 2 & plane_winding_bundle n (axis_sphere_to_plane x)}.

Definition axis_frames_winding_one `{Funext} :
  axis_frames sphere2_antipodal <~> axis_winding_pullback 1 :=
  equiv_functor_sigma_id (fun x => (winding_bundle_pullback_on_sphere 1 x)^-1%equiv).

Definition axis_pullback_to_winding `{Funext} (n : nat) :
  axis_winding_pullback n -> winding_circle_total n :=
  functor_sigma axis_sphere_to_plane (fun _ => idmap).

Definition axis_pullback_winding_map `{Funext} (n : nat) :
  axis_winding_pullback 1 -> axis_winding_pullback n :=
  functor_sigma idmap (fun x => winding_bundle_map n (axis_sphere_to_plane x)).

Definition axis_winding_square `{Funext} (n : nat) (x : axis_winding_pullback 1) :
  axis_pullback_to_winding n (axis_pullback_winding_map n x) =
  winding_circle_map n (axis_pullback_to_winding 1 x) := 1.

Definition axis_sphere_to_plane_truncated `{Univalence} : IsTruncMap 0 axis_sphere_to_plane.
Proof.
  napply (istruncmap_compose 0 ProjectivePlane.sphere_to_plane_fiber
    (@exist two_point_sets plane_family two_point_origin)).
  - intros [y w].
    napply (istrunc_equiv_istrunc _ (ProjectivePlane.fiber_inclusion_fiber _ _ y w)^-1).
    assert (IsTrunc 1 two_point_sets) by (unfold two_point_sets; exact _). exact _.
  - intro x. apply istrunc_contr.
Defined.

Definition axis_pullback_projection_truncated `{Univalence} (n : nat) :
  IsTruncMap 0 (axis_pullback_to_winding n).
Proof.
  refine (@istruncmap_functor_sigma 0 _ _ _ _ _ _ axis_sphere_to_plane_truncated _).
  intros x y. apply istrunc_contr.
Defined.

Definition axis_frames_to_winding `{Funext} (n : nat) :
  axis_frames sphere2_antipodal -> winding_circle_total n :=
  winding_circle_map n o axis_pullback_to_winding 1 o axis_frames_winding_one.

Definition axis_frames_to_winding_truncated `{Univalence} (n : nat) :
  IsTruncMap 1 (axis_frames_to_winding n).
Proof.
  napply (istruncmap_compose 1 axis_frames_winding_one _).
  - napply (istruncmap_compose 1 (axis_pullback_to_winding 1) _).
    + exact (winding_circle_map_truncated n).
    + intro w. exact (@istrunc_succ 0 _ (axis_pullback_projection_truncated 1 w)).
  - intro t. apply istrunc_contr.
Defined.

(** Restricting a moving axis along a map of stabilizer bases gives
    a map on frame totals with the same truncation bound. *)
Definition axis_restriction {B D : Type} (i : D -> B) (A : B -> Type)
  (a : forall b, A b -> A b) :
  {z : D & axis_frames (a (i z))} -> {b : B & axis_frames (a b)} :=
  functor_sigma i (fun _ => idmap).

Definition axis_restriction_truncated (k : trunc_index) {B D : Type} (i : D -> B)
  (ik : IsTruncMap k i) (A : B -> Type) (a : forall b, A b -> A b) :
  IsTruncMap k (axis_restriction i A a).
Proof.
  refine (@istruncmap_functor_sigma k _ _ _ _ _ _ ik _).
  intros x y. destruct k; [exact _| apply istrunc_contr].
Defined.

(** The antipode used by the winding bundles agrees up to homotopy
    with reflection of the suspension. First collapse the terminal
    empty join factor, then cancel the simultaneous equatorial flip. *)
Local Definition reduced_equator_flip :
  functor_join negb (functor_join negb (idmap : Empty -> Empty)) == idmap.
Proof.
  pose (u := equiv_join_empty_right Bool).
  pose (e := equiv_functor_join (equiv_idmap : Bool <~> Bool) u).
  assert (k : u o functor_join negb (idmap : Empty -> Empty) == negb o u).
  { snapply Join_ind_FlFr. 1: reflexivity. 1: intros []. intros z []. }
  intro x. apply (equiv_inj e).
  refine ((functor_join_compose negb (functor_join negb idmap) idmap u x)^ @ _).
  refine (functor2_join (fun _ => 1) k x @ _).
  refine (functor_join_compose idmap u negb negb x @ _).
  apply PlaneMonodromy.square_half_turn.
Defined.

Local Definition join_reflection (A : Type) :
  join_to_susp A o functor_join negb idmap == susp_neg A o join_to_susp A.
Proof.
  snapply Join_ind_FFlFFr.
  - intros [|]; reflexivity.
  - intro x. exact (merid x)^.
  - intros b x. rewrite functor_join_beta_jglue. unfold join_to_susp.
    rewrite !Join_rec_beta_jglue. destruct b; cbn beta iota.
    + unfold susp_neg. rewrite Susp_rec_beta_merid. reflexivity.
    + exact (concat_pV _).
Defined.

Definition winding_antipode_reflection : sphere2_antipodal == susp_neg (Sphere 1).
Proof.
  intro x. pose (v := (equiv_bool_pow_sphere 3)^-1 x).
  pose (c := equiv_bool_pow_sphere 2).
  refine (ap (equiv_bool_pow_sphere 3) (functor2_join (fun _ => 1) reduced_equator_flip v) @ _).
  refine (ap (functor_susp c) (join_reflection _ v) @ _).
  refine ((susp_neg_natural c (join_to_susp _ v))^ @ _).
  exact (ap (susp_neg (Sphere 1)) (eisretr (equiv_bool_pow_sphere 3) x)).
Defined.

Definition winding_antipodal_spin_lift `{Univalence} :
  spin_lifts (Sphere 2) sphere2_antipodal (tr (@tr 2 (Sphere 2))).
Proof.
  exists spin_reflection_lift.1. apply path_forall. intro x.
  refine (_ @ ap10 spin_reflection_lift.2 x).
  exact (ap (fun v => spin_coeff_loops (tr x) @ spin_coeff_loops (tr v))
    (winding_antipode_reflection x)).
Defined.

Definition winding_spin_axis `{Univalence} :
  {s : spin_lifts (Sphere 2) sphere2_antipodal (tr (@tr 2 (Sphere 2)))
      & hfiber s.1.1 (point spin_coeff)} <~> axis_frames sphere2_antipodal :=
  spin_fiber_axis_frames _ sphere2_antipodal (tr (@tr 2 (Sphere 2)))
    (tr (equiv_idmap; idpath)) (ap tr winding_antipodal_spin_lift.2).

Definition winding_spin_comparison `{Univalence} (n : nat) :=
  axis_frames_to_winding n o winding_spin_axis.

Definition winding_spin_comparison_truncated `{Univalence} (n : nat) :
  IsTruncMap 1 (winding_spin_comparison n).
Proof.
  napply (istruncmap_compose 1 winding_spin_axis (axis_frames_to_winding n)).
  - apply axis_frames_to_winding_truncated.
  - intro t. apply istrunc_contr.
Defined.

(** At a pole of the suspended axis the direction circle is the
    equator itself. The equivalence uses no choice of origin on the
    equator. Swapping the poles reverses its meridian. *)
Definition axis_meridian (C : Type) (c : C) :
  @tr 2 (Susp C) North = tr South := ap tr (merid c).

Definition axis_equator_at_pole `{Univalence} (C : Type)
  (hc : merely (Sphere 1 = C :> Type)) :
  C <~> (@tr 2 (Susp C) North = tr South).
Proof.
  refine (Build_Equiv _ _ (axis_meridian C) _).
  strip_truncations. destruct hc.
  pose (v := axis_meridian (Sphere 1) (point (psphere 1))).
  apply (@cancelL_isequiv _ _ _ (equiv_concat_r v^ _) _ _).
  refine (@isequiv_homotopic _ _ (PlaneMonodromy.suspension_unit2 (psphere 1)) _
    (PlaneMonodromy.circle_unit2 (psphere 1) (tr idpath)) _).
  intro c. refine (concat_1p _ @ concat_p1 _ @ _).
  refine (ap_pp tr (merid c) (merid (point (psphere 1)))^ @ _).
  exact (1 @@ ap_V tr (merid (point (psphere 1)))).
Defined.

Definition axis_meridian_pole_preserving {C D : Type} (h : C -> D) (c : C) :
  ap (Trunc_functor 2 (functor_susp h)) (axis_meridian C c) = axis_meridian D (h c).
Proof.
  refine ((ap_compose tr (Trunc_functor 2 (functor_susp h)) (merid c))^ @ _).
  refine (ap_compose (functor_susp h) tr (merid c) @ _).
  exact (ap (ap tr) (functor_susp_beta_merid h c)).
Defined.

Definition axis_meridian_pole_swapping {C D : Type} (h : C -> D) (c : C) :
  ap (Trunc_functor 2 (susp_neg D o functor_susp h)) (axis_meridian C c)
    = (axis_meridian D (h c))^.
Proof.
  refine ((ap_compose tr (Trunc_functor 2 (susp_neg D o functor_susp h)) (merid c))^ @ _).
  refine (ap_compose (susp_neg D o functor_susp h) tr (merid c) @ _).
  rewrite (ap_compose (functor_susp h) (susp_neg D)), functor_susp_beta_merid.
  unfold susp_neg. rewrite Susp_rec_beta_merid. apply ap_V.
Defined.
