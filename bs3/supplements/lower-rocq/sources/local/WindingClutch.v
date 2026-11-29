From HoTT Require Import Basics Types Pointed Truncations HFiber.
From HoTT.Homotopy Require Import HSpace HSpaceS1 Hopf Join Suspension.
From HoTT.Spaces Require Import Circle Spheres Nat.Core.
Require Import ProjectivePlane PlaneMonodromy QuaternionicCircleBundle.

Local Open Scope path_scope.
Local Open Scope pointed_scope.

(** In the triple join the two inner sign changes combine to a circle
    rotation homotopic to the identity. The outer change reverses poles. *)
Local Definition empty_flip :
  equiv_join_empty_right Bool o functor_join negb idmap ==
  negb o equiv_join_empty_right Bool.
Proof. snapply Join_ind_FlFr; [reflexivity | intros [] | intros b []]. Defined.

Local Definition inner_half_turn :
  functor_join negb (functor_join negb (idmap : Empty -> Empty)) == idmap.
Proof.
  pose (e := equiv_functor_join (equiv_idmap Bool) (equiv_join_empty_right Bool)).
  intro z. apply (equiv_inj e).
  refine ((functor_join_compose negb _ idmap _ z)^ @ _).
  refine (functor2_join (fun _ => 1) empty_flip z @ _).
  refine (functor_join_compose idmap _ negb negb z @ _).
  exact (PlaneMonodromy.square_half_turn (e z)).
Defined.

Local Definition join_flip_neg (X : Type) :
  join_to_susp X o functor_join negb idmap == susp_neg X o join_to_susp X.
Proof.
  snapply Join_ind_FFlFFr.
  - intros []; reflexivity.
  - intro x. exact (merid x)^.
  - intros [] x; rewrite functor_join_beta_jglue;
      unfold join_to_susp; rewrite !Join_rec_beta_jglue; cbn beta iota.
    + unfold susp_neg. rewrite Susp_rec_beta_merid. hott_simpl.
    + hott_simpl.
Defined.

Definition sphere2_antipodal_pole_reversal :
  sphere2_antipodal == susp_neg (Sphere 1).
Proof.
  intro x. pose (z := (equiv_bool_pow_sphere 3)^-1 x).
  pose (e := equiv_bool_pow_sphere 2).
  refine (ap (equiv_bool_pow_sphere 3)
    (functor2_join (fun _ => 1) inner_half_turn z) @ _).
  refine (ap (functor_susp e) (join_flip_neg _ z) @ _).
  refine ((susp_neg_natural e (join_to_susp _ z))^ @ _).
  exact (ap (susp_neg (Sphere 1)) (eisretr (equiv_bool_pow_sphere 3) x)).
Defined.

Local Definition K := Tr 2 (Sphere 2).
Local Definition kN : K := tr North.
Local Definition kS : K := tr South.
Local Definition pole_path (y : Sphere 1) : kN = kS := ap tr (merid y).
Local Definition p0 := pole_path North.
Local Definition equator_loop (y : Sphere 1) : kN = kN := pole_path y @ p0^.
Local Definition wind_sphere (n : nat) := Circle_to_S1 o circle_winding n o S1_to_Circle.
Local Definition cls (n : nat) : Sphere 2 -> K := tr o functor_susp (wind_sphere n).
Local Definition model (n : nat) (x : Sphere 2) := cls n (susp_neg _ x) = cls n x.

Definition winding_clutch_model `{Funext} (n : nat) (x : Sphere 2) :
  plane_winding_bundle n (two_point_origin; (equiv_bool_pow_sphere 3)^-1 x) <~> model n x.
Proof.
  refine (_ oE equiv_path_inverse _ _ oE winding_bundle_pullback_on_sphere n x).
  apply equiv_concat_lr.
  - exact (ap (cls n) (sphere2_antipodal_pole_reversal x)^ @ (winding_class_is_suspension n _)^).
  - apply winding_class_is_suspension.
Defined.

Local Definition cls_meridian (n : nat) (y : Sphere 1) :
  ap (cls n) (merid y) = pole_path (wind_sphere n y).
Proof.
  exact (ap_compose _ tr _ @ ap (ap tr) (functor_susp_beta_merid (wind_sphere n) y)).
Defined.
Local Definition cls_reversed_meridian (n : nat) (y : Sphere 1) :
  ap (fun a => cls n (susp_neg _ a)) (merid y) = (pole_path (wind_sphere n y))^.
Proof.
  refine (ap_compose (susp_neg _) (cls n) _ @ _).
  unfold susp_neg. rewrite Susp_rec_beta_merid, ap_V, cls_meridian. reflexivity.
Defined.

(** The chart at the south pole sends q to q p0^{-1}. At the north
    pole the identity of the chart is represented by p0^{-1}. *)
Definition winding_clutch_value (n : nat) (y : Sphere 1) : kN = kN :=
  transport (model n) (merid y) p0^ @ p0^.
Definition winding_clutch_square (n : nat) (y : Sphere 1) :
  winding_clutch_value n y = equator_loop (wind_sphere n y) @ equator_loop (wind_sphere n y).
Proof.
  unfold winding_clutch_value, model. rewrite transport_paths_FlFr.
  rewrite cls_reversed_meridian, cls_meridian, inv_V. unfold equator_loop.
  apply concat_pp_p.
Defined.

Local Definition equator_coordinates `{Univalence} : Sphere 1 <~> (kN = kN).
Proof.
  refine (Build_Equiv _ _ equator_loop _).
  refine (@isequiv_homotopic _ _ (PlaneMonodromy.suspension_unit2 (psphere 1)) _ _ _).
  - apply PlaneMonodromy.circle_unit2. exact (tr idpath).
  - intro y. change (1 @ (ap tr (merid y @ (merid North)^) @ 1) = equator_loop y).
    rewrite concat_1p, concat_p1, ap_pp, ap_V. reflexivity.
Defined.

Local Definition diagonal_ap {X Y : Type} (op : X -> X -> Y) {x y : X} (p : x = y) :
  ap (fun z => op z z) p = ap (fun z => op z x) p @ ap (op y) p.
Proof. destruct p. reflexivity. Defined.

Local Definition ap_loop_square {X : Type} (x : X) (p : idpath x = idpath x) :
  ap (fun q : x=x => q @ q) p = p @ p.
Proof.
  refine (diagonal_ap (fun a b : x=x => a @ b) p @ _).
  apply concat2.
  - refine (_ @ ap_idmap p). apply equiv_p1_1q.
    exact (concat_Ap (@concat_p1 _ x x) p).
  - refine (_ @ ap_idmap p). apply equiv_p1_1q.
    exact (concat_Ap (@concat_1p _ x x) p).
Defined.

(** A pointed circle map into a loop space sends twice the generator
    to the pointwise square. This statement does not require truncation. *)
Local Definition circle_twice {X : Type} (x : X) (F : Circle -> (x=x))
  (at_base : F base = 1) :
  (fun z => F z @ F z) == F o circle_winding 2.
Proof.
  pose (q := at_base^ @ ap F loop @ at_base).
  pose (G := Circle_rec (x=x) 1 q).
  assert (h : F == G).
  { snapply Circle_ind.
    - exact at_base.
    - transport_paths FlFr. unfold G. rewrite Circle_rec_beta_loop. unfold q.
      hott_simpl. }
  assert (s : (fun z => G z @ G z) == G o circle_winding 2).
  { snapply Circle_ind.
    - reflexivity.
    - transport_paths FlFr. apply equiv_p1_1q.
      rewrite (ap_compose' G (fun p : x=x => p @ p)).
      rewrite (ap_compose (circle_winding 2) G).
      rewrite circle_winding_generator. cbn [winding_word].
      rewrite (concat_1p loop), (ap_pp G loop loop). exact (ap_loop_square x (ap G loop)). }
  intro z. exact ((h z @@ h z) @ s z @ (h _)^).
Defined.

Local Definition winding_word_add (m n : nat) :
  winding_word (m+n)%nat = winding_word m @ winding_word n.
Proof.
  induction n as [|n IH].
  - rewrite nat_add_zero_r. symmetry. apply concat_p1.
  - rewrite nat_add_succ_r. cbn [winding_word]. rewrite IH. apply concat_pp_p.
Defined.
Local Definition circle_winding_twice (n : nat) :
  circle_winding 2 o circle_winding n == circle_winding (n+n)%nat.
Proof.
  snapply Circle_ind.
  - reflexivity.
  - transport_paths FlFr. apply equiv_p1_1q.
    rewrite ap_compose, !circle_winding_generator.
    induction n as [|n IH].
    + reflexivity.
    + cbn [winding_word]. rewrite ap_pp, IH, circle_winding_generator.
      rewrite nat_add_succ_r. cbn [winding_word].
      rewrite concat_1p. apply concat_p_pp.
Defined.

Definition winding_clutch_degree `{Univalence} (n : nat) (z : Circle) :
  winding_clutch_value n (Circle_to_S1 z) =
  equator_coordinates (Circle_to_S1 (circle_winding (n+n)%nat z)).
Proof.
  refine (winding_clutch_square n _ @ _).
  unfold wind_sphere.
  pose (h := ap (fun b => equator_loop (Circle_to_S1 (circle_winding n b)))
    (eisretr equiv_S1_Circle z)).
  refine ((h @@ h) @ _).
  refine (circle_twice kN (equator_loop o Circle_to_S1) (concat_pV p0) _ @ _).
  exact (ap (equator_loop o Circle_to_S1) (circle_winding_twice n z)).
Defined.

Local Definition loop_commute `{Univalence} (a b : kN = kN) : a @ b = b @ a.
Proof.
  pose (conn := isconnected_equiv' 0 (Sphere 1) equator_coordinates (isconnected_sn (-1))).
  refine (@wedge_incl_elim _ (-1) (-1) (kN=kN) 1 conn (kN=kN) 1 conn
    (fun a b => a @ b = b @ a) _
    (fun q => concat_1p q @ (concat_p1 q)^) (fun q => concat_p1 q @ (concat_1p q)^)
    idpath a b).
Defined.

Local Definition square_moves_left {X : Type} {x y : X} (p m d : x=y) (q : y=x)
  (comm : forall a b : x=x, a @ b = b @ a)
  (square : (m @ p^) @ (m @ p^) = d @ p^) :
  (p @ q) @ d = (m @ q) @ m.
Proof.
  destruct p. rewrite !concat_p1 in square. rewrite concat_1p, <- square.
  rewrite concat_p_pp, (comm q m). reflexivity.
Defined.

Local Definition equiv_along_path `{Funext} {T : Type} (A B : T -> Type) {x y : T}
  (p : x=y) (f : A x <~> B x) (g : A y <~> B y)
  (natural : forall a, transport B p (f a) = g (transport A p a)) :
  transport (fun t => A t <~> B t) p f = g.
Proof. destruct p. apply path_equiv, path_forall. exact natural. Defined.

(** A classification in K = Tr_2 S^2. The path fibration based at the
    north pole pulls back along the suspension of winding 2n. *)
Definition winding_circle_classification `{Univalence} (n : nat) (x : Sphere 2) :
  plane_winding_bundle n (two_point_origin; (equiv_bool_pow_sphere 3)^-1 x) <~>
  (kN = cls (n+n)%nat x).
Proof.
  refine (_ oE winding_clutch_model n x). revert x.
  refine (Susp_ind (fun z => model n z <~> (kN = cls (n+n)%nat z))
    (equiv_concat_l p0 _) (equiv_idmap _) _).
  intro a. refine (equiv_along_path (model n) (fun z => kN = cls (n+n)%nat z)
    (merid a) (equiv_concat_l p0 _) (equiv_idmap _) _). intro q.
  unfold model. rewrite transport_paths_Fr, transport_paths_FlFr.
  rewrite cls_reversed_meridian, !cls_meridian, inv_V.
  apply (square_moves_left p0 _ _ q loop_commute).
  change (equator_loop (wind_sphere n a) @ equator_loop (wind_sphere n a) =
    equator_loop (wind_sphere (n+n)%nat a)).
  refine (circle_twice kN (equator_loop o Circle_to_S1) (concat_pV p0) _ @ _).
  exact (ap (equator_loop o Circle_to_S1) (circle_winding_twice n (S1_to_Circle a))).
Defined.

(** The based path fibration over Tr_2 S^2 recovers the library's complex
    Hopf family after pullback to S^2: the Hopf total space is S^3,
    and its fibers are 1-types. *)
Local Definition hopf_classifies_paths `{Univalence} (x : Sphere 2) :
  ProjectivePlane.complex_hopf x <~> (kN = tr x).
Proof.
  pose (P := ProjectivePlane.complex_hopf).
  pose (f := @pr1 _ P).
  assert (c : IsConnected (Tr 2) (psigma P)).
  { exact (isconnected_equiv' 2 (Sphere 3) ProjectivePlane.complex_total_sphere^-1 (isconnected_sn 1)). }
  assert (t : IsTruncMap 1 f).
  { intro b. napply (istrunc_equiv_istrunc _ (hfiber_fibration b P)).
    refine (conn_point_elim (-1) (fun y => IsTrunc 1 (P y)) _ b).
    exact (istrunc_equiv_istrunc _ equiv_S1_Circle^-1). }
  pose (e := @ProjectivePlane.connected_cover_comparison _ (psigma P) _ f c t).
  pose (g := fun (b : Sphere 2) (v : P b) => ((e (b;v)).2 : tr b = kN)).
  refine (equiv_path_inverse _ _ oE Build_Equiv _ _ (g x) _).
  refine (@isequiv_from_functor_sigma _ P (fun b => tr b = kN) g _ x).
  exact (equiv_isequiv (pointed_equiv_equiv e)).
Defined.

Definition winding_clutch_hopf_pullback `{Univalence} (n : nat) (x : Sphere 2) :
  plane_winding_bundle n (two_point_origin; (equiv_bool_pow_sphere 3)^-1 x) <~>
  hopf_construction (psphere 1)
    (functor_susp (Circle_to_S1 o circle_winding (n+n)%nat o S1_to_Circle) x) :=
  (hopf_classifies_paths _)^-1%equiv oE winding_circle_classification n x.

Print Assumptions winding_clutch_hopf_pullback.




