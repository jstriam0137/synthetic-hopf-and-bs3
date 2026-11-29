From HoTT Require Import Basics Types Truncations Pointed.
From HoTT.Homotopy Require Import Join Suspension.
From HoTT.Universes Require Import TruncType BAut.
From HoTT.Spaces Require Import Circle Spheres BAut.Bool.
Require Import ProjectivePlane PlaneCofiber SpinAxis UniversalAxis.
Local Set Universe Minimization ToSet.
Local Open Scope path_scope.
Local Open Scope pointed_scope.

(** In a plane with two marked pairs of rays in alternating order, its
    equator is the join of the two pairs. The quarter turn through the
    incidence edges is natural for simultaneous reversal of all rays. *)
Section QuarterTurn.
  Context `{Univalence} (T : two_point_sets).
  Local Notation V := (trunctype_type T.1).
  Local Notation E := (Join V V).
  Local Notation n := (polar_swap T).
  Definition flag_quarter_turn : E <~> E :=
    equiv_functor_join n equiv_idmap oE equiv_join_sym V V.
  Definition flag_plane_reverse : E <~> E := equiv_functor_join n n.

  Local Definition cases_sign (t u : V) : merely ((t=u) + (t = n u)).
  Proof.
    pose (f := inhab_baut_bool_from_bool true (polar_signs T) u).
    apply tr. generalize (eisretr f t).
    change (f (f^-1 t) = t -> (t = u) + (t = n u))%type.
    destruct (f^-1 t); intro p; [left | right]; exact p^.
  Defined.
  Local Definition square_turn (t u : V) :
    jglue t u @ (jglue (n u) u)^ = jglue t t @ (jglue (n u) t)^.
  Proof.
    assert (e : IsTrunc 1 E).
    { pose proof (UniversalAxis.polar_square_circle T) as p. strip_truncations.
      exact (transport (fun A => IsTrunc 1 A) p (istrunc_equiv_istrunc _ equiv_S1_Circle^-1)). }
    pose proof (cases_sign t u) as q. strip_truncations.
    destruct q as [p|p]; destruct p; [reflexivity|].
    exact (concat_pV _ @ (concat_pV _)^).
  Defined.
  Definition flag_rotate_paths : idmap == flag_quarter_turn.
  Proof.
    snapply Join_ind_FlFr.
    - intro t. exact (jglue t t).
    - intro u. exact (jglue (n u) u)^.
    - intros t u. rewrite ap_idmap.
      change (jglue t u @ (jglue (n u) u)^ = jglue t t @
        ap (functor_join n idmap o join_sym V V) (jglue t u)).
      rewrite (ap_compose (join_sym V V) (functor_join n idmap)), join_sym_beta_jglue, ap_V, functor_join_beta_jglue.
      exact (square_turn t u).
  Defined.

  Definition flag_quarter_commutes (x : E) :
    flag_quarter_turn (flag_plane_reverse x) = flag_plane_reverse (flag_quarter_turn x) :=
    (flag_rotate_paths (flag_plane_reverse x))^ @ ap flag_plane_reverse (flag_rotate_paths x).
  Definition flag_quarter_commutes_left (t : V) : flag_quarter_commutes (joinl t) = 1.
  Proof.
    change ((jglue (n t) (n t))^ @ ap (functor_join n n) (jglue t t) = 1).
    rewrite functor_join_beta_jglue. apply concat_Vp.
  Defined.
  Definition flag_quarter_commutes_right (t : V) : flag_quarter_commutes (joinr t) = 1.
  Proof.
    change (((jglue (n (n t)) (n t))^)^ @ ap (functor_join n n) (jglue (n t) t)^ = 1).
    rewrite ap_V, functor_join_beta_jglue, inv_V. apply concat_pV.
  Defined.

  Definition flag_normal_sphere := Join Bool E.
  Definition flag_normal_turn : flag_normal_sphere <~> flag_normal_sphere :=
    equiv_functor_join equiv_idmap flag_quarter_turn.
  Definition flag_normal_isotopy : idmap == flag_normal_turn :=
    fun x => (functor_join_idmap x)^ @ functor2_join (fun b : Bool => 1) flag_rotate_paths x.
  Definition flag_normal_pole_arc (t : V) :
    flag_normal_isotopy (joinr (joinl t)) = ap joinr (jglue t t).
  Proof. change (1 @ ap (@joinr Bool E) (jglue t t) = ap (@joinr Bool E) (jglue t t)). apply concat_1p. Defined.
End QuarterTurn.

(** A sphere chart only has to commute with the antipode after applying
    the 2-truncation to define its frame projection. Comparing such
    commutation paths is a set-valued problem. Over a simply connected
    sphere a proof at one anchor gives the comparison everywhere. *)
Definition truncated_antipode {V W : Type} (a : V -> V) (b : W -> W) (f : V -> W) :=
  forall x, @tr 2 _ (f (a x)) = tr (b (f x)).
Definition chart_frame {V W : Type} {a : V -> V} {b : W -> W} (f : V -> W)
  (c : truncated_antipode a b f) : axis_frames a -> axis_frames b :=
  fun z => (f z.1; ap (Trunc_functor 2 f) z.2 @ c z.1).
Definition chart_frame_equiv `{Funext} {V W : Type} {a : V -> V} {b : W -> W}
  (f : V <~> W) (c : truncated_antipode a b f) : axis_frames a <~> axis_frames b :=
  equiv_functor_sigma' f (fun x => equiv_concat_r (c x) _ oE
    equiv_ap' (Trunc_functor_equiv 2 f) (tr x) (tr (a x))).

Definition chart_frame_compare `{Univalence} {V W : Type} {a : V -> V} {b : W -> W}
    (x0 : V) (conn : IsConnected (Tr 1) V) (f g : V -> W)
    (c : truncated_antipode a b f) (d : truncated_antipode a b g)
    (h : f=g)
    (at_anchor : transport (truncated_antipode a b) h c x0 = d x0) :
    chart_frame f c == chart_frame g d.
Proof.
  destruct h. cbn in at_anchor.
  pose (k := @conn_point_elim _ 0 [V,x0] conn (fun x => c x = d x) _ at_anchor).
  destruct (path_forall c d k). reflexivity.
Defined.

Definition polar_compare_charts `{Univalence} {V : Type} (a : V -> V) (x0 : V)
  (conn : IsConnected (Tr 1) V) (p : polar_base) (f g : V -> polar_sphere p)
  (c : truncated_antipode a (polar_antipode p) f) (d : truncated_antipode a (polar_antipode p) g)
  (h : f=g) (anchor : transport (truncated_antipode a (polar_antipode p)) h c x0=d x0)
  (z : axis_frames a) :
  polar_frame_plane (p;chart_frame f c z) = polar_frame_plane (p;chart_frame g d z).
Proof.
  exact (ap (fun w => polar_frame_plane (p;w)) (chart_frame_compare x0 conn f g c d h anchor z)).
Defined.

(** A loop based at any point of a path space extends to a loop at
    every point. This lets us prescribe the value of a free homotopy
    between circle maps at one anchor. *)
Local Definition spread_loop {X : Type} {i j : X} (h : i=j) (u : h=h) :
  forall k : i=j, k=k.
Proof.
  destruct h. intro k. exact ((concat_p1 k)^ @ ap (concat k) u @ concat_p1 k).
Defined.
Local Definition spread_loop_at {X : Type} {i j : X} (h : i=j) (u : h=h) :
  spread_loop h u h = u.
Proof. destruct h. cbn. rewrite concat_1p, concat_p1. apply whiskerL_1p_1. Defined.

Local Definition rectify_circle_maps `{Univalence} {X : Type} {i j : X}
  {V : pType} (conn : IsConnected (Tr 0) V) (hs : IsTrunc 1 (i=j)) (f g : V -> (i=j))
  (anchor : f (point V) = g (point V)) (free : merely (f == g)) : f == g.
Proof.
  pose (P := @Build_pFam V (fun x => f x=g x) anchor).
  assert (only : IsHProp (pForall V P)).
  { exact (@istrunc_pforall _ (-1) (-1) V conn P (fun _ => @istrunc_paths _ 0 hs _ _)). }
  assert (anchored : pForall V P).
  { strip_truncations.
    pose (w := anchor @ (free (point V))^).
    refine (@Build_pForall V P (fun y => spread_loop (f (point V)) w (f y) @ free y) _).
    rewrite spread_loop_at. unfold w. apply concat_pV_p. }
  exact anchored.
Defined.

Local Definition square_antipode_free `{Univalence} (Z : BAut Bool) :
  merely (functor_join negb (negb_baut_bool Z) == idmap).
Proof. baut_reduce. rewrite negb_baut_bool_bool_negb. exact (tr PlaneMonodromy.square_half_turn). Defined.

Section CommonPolarChart.
  Universe i.
  Context `{Univalence} (T : two_point_sets@{i Set Set Set}).
  Local Notation V := (trunctype_type T.1).
  Local Notation n := (polar_swap T).
  Local Notation E := (Join Bool V).
  Local Definition anchor := @joinl Bool V true.
  Definition normal_coeff_origin : polar_base := (T;point (polar_coeff T)).
  Definition normal_circle_chart : E <~> polar_circle normal_coeff_origin :=
    pointed_equiv_equiv (polar_radius T) oE equiv_join_susp V.
  Local Definition normal_circle_anchor :
    normal_circle_chart (functor_join negb n anchor) = polar_halfturn T @ normal_circle_chart anchor.
  Proof.
    exact ((concat_p1 (polar_halfturn T))^ @ ap (concat (polar_halfturn T)) (point_eq (polar_radius T))^).
  Defined.
  Definition normal_circle_antipode (y : E) : normal_circle_chart (functor_join negb n y) =
    polar_halfturn T @ normal_circle_chart y.
  Proof.
    refine (@rectify_circle_maps _ _ _ _ [E,anchor] _
      (@istrunc_paths _ 1 (istrunc_truncation 2 _) _ _)
      (normal_circle_chart o functor_join negb n) (concat (polar_halfturn T) o normal_circle_chart)
      normal_circle_anchor _ y).
    - pose proof (PlaneMonodromy.is_circle_at T) as p. strip_truncations.
      napply (isconnected_equiv' 0 (Susp V) (equiv_join_susp V)^-1).
      change (IsConnected (Tr 0) (PlaneMonodromy.circle_at T)). rewrite p. exact _.
    - pose proof (square_antipode_free (polar_signs T)) as q.
      pose proof (merely_inhab_baut_bool (polar_signs T)) as t. strip_truncations.
      pose (k := (ap (polar_radius T) (merid t))^ @ point_eq (polar_radius T)).
      apply tr. intro z. exact (ap normal_circle_chart (q z) @
        (ap (fun w => w @ normal_circle_chart z) k @ concat_1p _)^).
  Defined.
  Definition common_normal_antipode : flag_normal_sphere T -> flag_normal_sphere T :=
    functor_join negb (flag_plane_reverse T).
  Definition common_corner_chart : flag_normal_sphere T <~> polar_sphere normal_coeff_origin :=
    equiv_functor_join equiv_idmap normal_circle_chart oE equiv_trijoin_twist Bool V V.
  Definition common_corner_at_pole (t : V) : common_corner_chart (joinr (joinl t)) = joinl t := 1.
  Definition common_corner_antipode :
    common_corner_chart o common_normal_antipode == polar_antipode normal_coeff_origin o common_corner_chart.
  Proof.
    intro z.
    refine (ap (functor_join idmap normal_circle_chart) (trijoin_twist_nat negb n n z) @ _).
    refine ((functor_join_compose _ _ _ _ _)^ @ _).
    refine (functor2_join (fun _ => 1) normal_circle_antipode _ @ _).
    exact (functor_join_compose (idmap : V -> V) normal_circle_chart n (concat (polar_halfturn T)) _).
  Defined.
  Definition common_transverse_chart : flag_normal_sphere T <~> polar_sphere normal_coeff_origin :=
    common_corner_chart oE (flag_normal_turn T)^-1.
  Definition common_transverse_at_pole (t : V) : common_transverse_chart (joinr (joinr t)) = joinl t :=
    ap common_corner_chart (eissect (flag_normal_turn T) (joinr (joinl t))).
  Definition common_chart_isotopy : common_corner_chart == common_transverse_chart :=
    fun z => ap common_corner_chart
      (flag_normal_isotopy T ((flag_normal_turn T)^-1 z) @ eisretr (flag_normal_turn T) z)^.
  Local Definition chart_path : equiv_fun common_corner_chart = equiv_fun common_transverse_chart :=
    path_forall _ _ common_chart_isotopy.
  Local Definition corner_cocycle : truncated_antipode common_normal_antipode
    (polar_antipode normal_coeff_origin) common_corner_chart :=
    fun z => ap tr (common_corner_antipode z).
  Local Definition transverse_cocycle : truncated_antipode common_normal_antipode
    (polar_antipode normal_coeff_origin) common_transverse_chart :=
    transport (truncated_antipode common_normal_antipode (polar_antipode normal_coeff_origin))
      chart_path corner_cocycle.

  Definition common_corner_projection (w : axis_frames common_normal_antipode) : real_projective_plane :=
    polar_frame_plane (@exist polar_base (fun b => axis_frames (polar_antipode b)) normal_coeff_origin (chart_frame common_corner_chart corner_cocycle w)).
  Definition common_transverse_projection (w : axis_frames common_normal_antipode) : real_projective_plane :=
    polar_frame_plane (@exist polar_base (fun b => axis_frames (polar_antipode b)) normal_coeff_origin (chart_frame common_transverse_chart transverse_cocycle w)).
  Definition common_flag_projection_isotopy : common_corner_projection == common_transverse_projection.
  Proof.
    intro z.
    assert (c : IsConnected (Tr 1) (flag_normal_sphere T)).
    { pose (e := equiv_join_susp (Join V V)).
      napply (isconnected_equiv' (Tr 1) _ e^-1).
      pose proof (UniversalAxis.polar_square_circle T) as p. strip_truncations.
      change (IsConnected (Tr 1) (Susp (UniversalAxis.polar_square T))). rewrite <- p. exact _. }
    refine (polar_compare_charts common_normal_antipode (joinl true) c normal_coeff_origin
      common_corner_chart common_transverse_chart _ _ chart_path _ z). reflexivity.
  Defined.
End CommonPolarChart.

(** A marked equatorial point on each side identifies the two polar
    classes in a given sign torsor. The remaining comparison is between
    sphere charts into a single target and one anchor calculation. *)
Definition polar_marked_base_path (T : two_point_sets) (k l : polar_coeff T)
  (u : polar_circle (T;k)) (v : polar_circle (T;l)) :
  @exist two_point_sets polar_coeff T k = (T;l) :=
  ap (fun x => @exist two_point_sets polar_coeff T x) (u^ @ v).

Definition polar_chart_at `{Univalence} {V : Set} (a : V -> V) (p : polar_base) :=
  {f : V -> polar_sphere p & truncated_antipode a (polar_antipode p) f}.
Definition polar_chart_read `{Univalence} {V : Set} {a : V -> V} {p : polar_base}
  (f : polar_chart_at a p) (w : axis_frames a) : real_projective_plane :=
  polar_frame_plane (p;chart_frame f.1 f.2 w).

Definition polar_compare_marked_classes `{Univalence} {V : Set} {a : V -> V}
  (x0 : V) (conn : IsConnected (Tr 1) V) {p q : polar_base} (j : p=q)
  (f : polar_chart_at a p) (g : polar_chart_at a q)
  (h : (transport (polar_chart_at a) j f).1 = g.1)
  (anchor : transport (truncated_antipode a (polar_antipode q)) h
    (transport (polar_chart_at a) j f).2 x0 = g.2 x0) :
  forall z : axis_frames a, polar_chart_read f z = polar_chart_read g z.
Proof.
  destruct j. exact (polar_compare_charts a x0 conn p f.1 g.1 f.2 g.2 h anchor).
Defined.












