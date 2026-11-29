From HoTT Require Import Basics Types Pointed Truncations HFiber.
From HoTT.Spaces Require Import Circle Spheres BAut.Bool.
From HoTT.Universes Require Import BAut TruncType.
From HoTT.Homotopy Require Import Join Suspension.
From HoTT.WildCat Require Import Core Equiv Universe.
From HoTT.Colimits Require Import Pushout.
Require Import ProjectivePlane PlaneCofiber PlaneMonodromy SpinAxis CyclicFrameSwitch.

Local Open Scope path_scope.
Local Open Scope pointed_scope.

Definition polar_signs (T : two_point_sets) : BAut Bool :=
(trunctype_type T.1; Trunc_functor (-1) (ap (@trunctype_type 0)) T.2).
Definition polar_swap `{Univalence} (T : two_point_sets) : T.1 <~> T.1 :=
  negb_baut_bool (polar_signs T).
Definition polar_origin := PlaneMonodromy.circle_at.
Definition polar_coeff (T : two_point_sets) := pTr 2 (psusp (polar_origin T)).
Definition polar_base := {T : two_point_sets & polar_coeff T}.
Definition polar_circle (b : polar_base) := point (polar_coeff b.1) = b.2.
Definition polar_sphere (b : polar_base) := Join b.1.1 (polar_circle b).
Definition polar_radius `{Univalence} (T:two_point_sets) :
  polar_origin T <~>* loops (polar_coeff T) :=
  Build_pEquiv _ (PlaneMonodromy.circle_unit2 (polar_origin T) (PlaneMonodromy.is_circle_at T)).
Definition polar_halfturn `{Univalence} (T : two_point_sets) := polar_radius T South.
Definition polar_antipode `{Univalence} (b : polar_base) : polar_sphere b -> polar_sphere b :=
  functor_join (polar_swap b.1) (concat (polar_halfturn b.1)).
Definition polar_frame_total `{Univalence} := {b : polar_base & axis_frames (polar_antipode b)}.

Definition polar_base_truncated `{Univalence} : IsTrunc 2 polar_base.
Proof. unfold polar_base, two_point_sets, polar_coeff. exact _. Defined.

Definition polar_forget_truncated `{Univalence} (D : Type) (d : IsTrunc 1 D)
  (u : D -> polar_base) : IsTruncMap 1 u.
Proof. intro b. unfold hfiber. pose proof polar_base_truncated. exact _.
Defined.

Local Definition polar_square (T : two_point_sets) := Join T.1 T.1.

Local Definition polar_square_circle `{Univalence} (T : two_point_sets) :
  merely (Sphere 1 = polar_square T :> Type).
Proof.
  destruct T as [V h]. unfold polar_square. cbn. strip_truncations. destruct h^.
  apply tr, path_universe_uncurried. exact (PlaneCofiber.to_square oE equiv_S1_Circle).
Defined.

Local Definition exchange_axis (T : two_point_sets) : Join T.1 (Susp T.1) <~> Susp (polar_square T) :=
  equiv_join_susp _ oE equiv_trijoin_twist _ _ _ oE
  equiv_functor_join equiv_idmap (equiv_join_susp _)^-1%equiv.

Local Definition poles_direction `{Univalence} (T : two_point_sets) :
  (@tr 2 (Join T.1 (Susp T.1)) (joinr North) = tr (joinr South)) <~> polar_square T.
Proof.
  refine ((axis_equator_at_pole _ (polar_square_circle T))^-1 oE _).
  exact (equiv_ap' (Trunc_functor_equiv 2 (exchange_axis T)) (tr (joinr North)) (tr (joinr South))).
Defined.

Local Definition direction_at_mark `{Univalence} (T : two_point_sets) :
  axis_direction (polar_antipode (T;point (polar_coeff T))) (joinr 1) <~> polar_square T.
Proof.
  pose (e := equiv_functor_join (equiv_idmap : T.1 <~> T.1)
    (pointed_equiv_equiv (polar_radius T))).
  refine (poles_direction T oE
    (equiv_ap' (Trunc_functor_equiv 2 e) (tr (joinr North)) (tr (joinr South)))^-1 oE _).
  apply equiv_concat_lr.
  - exact (ap (fun q => @tr 2 _ (@joinr T.1 _ q)) (point_eq (polar_radius T))).
  - exact (ap (fun q => @tr 2 _ (@joinr T.1 _ q)) (concat_p1 (polar_halfturn T))).
Defined.

Local Definition polar_coeff_connected `{Univalence} (T : two_point_sets) : IsConnected (Tr 0) (polar_coeff T).
Proof.
  pose proof (PlaneMonodromy.is_circle_at T) as h. strip_truncations.
  unfold polar_coeff, polar_origin. rewrite h. cbn. exact _.
Defined.

Definition polar_circle_model `{Univalence} (b : polar_base) :
  merely (Sphere 1 = polar_circle b :> Type).
Proof.
  destruct b as [T k]. pose proof (@merely_path_is0connected _ _ (polar_coeff_connected T)
    (point (polar_coeff T)) k) as q. strip_truncations. destruct q.
  pose proof (PlaneMonodromy.is_circle_at T) as h. strip_truncations. apply tr.
  exact ((ap (@pointed_type) h)^ @ path_universe_uncurried (pointed_equiv_equiv (polar_radius T))).
Defined.

Local Definition swap_at_origin `{Univalence} : polar_swap two_point_origin = equiv_negb.
Proof.
  unfold polar_swap,polar_signs.
  refine (_ @ negb_baut_bool_bool_negb).
exact (ap (fun p => (negb_baut_bool (Bool;p) : Bool <~> Bool)) (path_ishprop _ _)).
Defined.

Local Definition polar_left_fiber `{Univalence} (k : polar_coeff two_point_origin) :
  axis_direction (polar_antipode (two_point_origin;k)) (joinl true)
  <~> polar_circle (two_point_origin;k).
Proof.
  pose (b := @exist two_point_sets polar_coeff two_point_origin k).
  refine ((axis_equator_at_pole _ (polar_circle_model b))^-1 oE _).
  pose (e := Trunc_functor_equiv 2 (equiv_join_susp (polar_circle b))).
  refine (equiv_ap' e (tr (joinl true)) (tr (joinl false)) oE _).
  apply equiv_concat_r.
  exact (ap (fun a => @tr 2 (polar_sphere b) (joinl a))
    (ap (fun g : Bool <~> Bool => g true) swap_at_origin)).
Defined.

Section CellDecomposition.
  Context `{Univalence}.
  Local Definition Q (b : polar_base) := axis_direction (polar_antipode b).
  Local Definition left_cell (b : polar_base) := {v : b.1.1 & Q b (joinl v)}.
  Local Definition right_cell (b : polar_base) := {y : polar_circle b & Q b (joinr y)}.
  Local Definition edge_cell (b : polar_base) :=
    {vy : prod b.1.1 (polar_circle b) & Q b (joinl (fst vy))}.
  Local Definition leave (b : polar_base) (e : edge_cell b) : left_cell b := (fst e.1;e.2).
  Local Definition cross (b : polar_base) (e : edge_cell b) : right_cell b :=
    (snd e.1; transport (Q b) (jglue (fst e.1) (snd e.1)) e.2).
  Local Definition flatten (b : polar_base) : axis_frames (polar_antipode b) <~>
    Pushout (leave b) (cross b).
  Proof.
    pose (D := podescent_fam (f:=@fst b.1.1 (polar_circle b))
      (g:=@snd b.1.1 (polar_circle b)) (Q b)).
    assert (h : fam_podescent D == Q b).
    { snapply Join_ind_FlFr. 1,2: reflexivity.
      intros v y. apply equiv_p1_1q.
      refine (@Pushout_rec_beta_pglue _ _ _ (@fst b.1.1 (polar_circle b))
        (@snd b.1.1 (polar_circle b)) Type (pod_faml D) (pod_famr D)
        (fun w => path_universe_uncurried (pod_e D w)) (v,y) @ _).
      exact (CyclicFrameSwitch.path_family_transport (Q b) (jglue v y)). }
    exact (equiv_pod_flatten D oE equiv_functor_sigma_id (fun z => equiv_path _ _ (h z)^)).
  Defined.

  Local Definition raw_left := sig left_cell.
  Local Definition raw_right := sig right_cell.
  Local Definition raw_edges := sig edge_cell.
  Local Definition raw_left_contr : Contr raw_left.
  Proof.
    pose (D := fun t : {T : two_point_sets & trunctype_type T.1} =>
      {k : polar_coeff t.1 & Q (t.1;k) (joinl t.2)}).
    assert (e : sig D <~> raw_left).
    { snapply equiv_adjointify.
      - intros [[T v] [k q]]. exact ((T;k);(v;q)).
      - intros [[T k] [v q]]. exact ((T;v);(k;q)).
      - intros [[T k] [v q]]. reflexivity.
      - intros [[T v] [k q]]. reflexivity. }
pose (p := e oE (@equiv_contr_sigma _ D PlaneCofiber.marked_contr)^-1).
assert (c : Contr {k : polar_coeff two_point_origin & polar_circle (two_point_origin;k)}) by exact (@contr_basedpaths (polar_coeff two_point_origin) (point (polar_coeff two_point_origin))).
    exact (contr_equiv' _ (p oE (equiv_functor_sigma_id polar_left_fiber)^-1)).
  Defined.

  Local Definition gather (T : two_point_sets) := {k : polar_coeff T & right_cell (T;k)}.
  Local Definition marked_gather (T : two_point_sets) : gather T <~> polar_square T.
  Proof.
    pose (R := fun w : {k : polar_coeff T & point (polar_coeff T) = k} =>
      Q (T;w.1) (joinr w.2)).
    exact (direction_at_mark T oE equiv_contr_sigma R oE
      equiv_sigma_assoc (fun k => point (polar_coeff T) = k) R).
  Defined.
  Local Definition gather_right : raw_right <~> {T : two_point_sets & gather T} :=
    (equiv_sigma_assoc polar_coeff right_cell)^-1.
  Local Definition read_right : raw_right <~> {T : two_point_sets & polar_square T} :=
    equiv_functor_sigma_id marked_gather oE gather_right.

  Local Definition label_right (w : raw_right) := trunctype_type w.1.1.1.
  Local Definition cross_and_mark : raw_edges <~> {w : raw_right & label_right w}.
  Proof.
    snapply equiv_adjointify.
    - intros [b [[v y] q]]. exact ((b;(y;transport (Q b) (jglue v y) q));v).
    - intros [[b [y q]] v]. exact (b;((v,y); transport (Q b) (jglue v y)^ q)).
    - intros [[b [y q]] v].
      exact (ap (fun q' => @exist raw_right label_right (b;(y;q')) v)
        (transport_pV (Q b) (jglue v y) q)).
    - intros [b [[v y] q]].
      exact (ap (fun q' => @exist polar_base edge_cell b ((v,y);q')) (transport_Vp (Q b) (jglue v y) q)).
  Defined.

  Local Definition L (w : {T : two_point_sets & polar_square T}) := trunctype_type w.1.1.
  Local Definition read_edge : raw_edges <~> sig L :=
    (equiv_functor_sigma' read_right (fun _ => equiv_idmap) : sig label_right <~> sig L) oE cross_and_mark.
  Local Definition mark_square : polar_square two_point_origin <~> sig L.
  Proof.
    pose (D := fun t : {T : two_point_sets & trunctype_type T.1} => polar_square t.1).
    refine (_ oE (@equiv_contr_sigma _ D PlaneCofiber.marked_contr)^-1).
    snapply equiv_adjointify.
    - intros [[T v] s]. exact ((T;s);v).
    - intros [[T s] v]. exact ((T;v);s).
    - intros [[T s] v]. reflexivity.
    - intros [[T v] s]. reflexivity.
  Defined.

  Definition polar_frame_plane : polar_frame_total <~> real_projective_plane.
  Proof.
    refine (PlaneCofiber.plane_as_cone^-1 oE _).
    refine (_ oE equiv_sigma_pushout edge_cell left_cell right_cell leave cross
      oE equiv_functor_sigma_id flatten).
    refine (_ oE pushout_sym).
    symmetry.
    refine (equiv_pushout (read_edge^-1 oE mark_square) read_right^-1
      (@equiv_contr_unit _ raw_left_contr)^-1 _ _).
    - intro z. apply (equiv_inj read_right).
      refine (eisretr read_right _ @ _).
      exact (ap pr1 (eisretr read_edge (mark_square z)))^.
    - intro z. apply (@path_contr _ raw_left_contr).
  Defined.
End CellDecomposition.

Definition polar_restricted_frame_map `{Univalence} (D : Type) (f : D -> polar_base) :
  {d : D & axis_frames (polar_antipode (f d))} -> real_projective_plane :=
  polar_frame_plane o axis_restriction f polar_sphere polar_antipode.

Definition polar_restricted_frame_map_truncated `{Univalence} (D : Type) (d : IsTrunc 1 D)
  (f : D -> polar_base) : IsTruncMap 1 (polar_restricted_frame_map D f).
Proof.
  napply (istruncmap_compose 1 (axis_restriction f polar_sphere polar_antipode) polar_frame_plane).
  - intro z. apply istrunc_contr.
  - exact (axis_restriction_truncated 1 f (polar_forget_truncated D d f) polar_sphere polar_antipode).
Defined.

(** A moving circle with two signed semicircles through each point has
    a canonical class in the polar base. Pointed maps between the
    suspended coefficient 2-types form a set, so the class forgets the
    equatorial point at which the semicircle chart was constructed. *)
Section Semicircles.
  Context `{Univalence} (T : two_point_sets) (C : Type)
    (m : merely (Sphere 1 = C :> Type)) (a : C -> C)
    (chart : forall y : C, C <~> Susp T.1)
    (at_north : forall y, chart y y = North)
    (at_south : forall y, chart y (a y) = South).

  Local Definition cap := [Tr 2 (Susp C), @tr 2 (Susp C) North].
  Local Definition signs_at (y : C) : cap <~>* polar_coeff T :=
    Build_pEquiv' (Trunc_functor_equiv 2 (emap Susp (chart y))) 1.
  Local Definition set_signs : IsHSet (cap <~>* polar_coeff T).
  Proof.
    assert (c : IsConnected (Tr 1) cap).
    { unfold cap. strip_truncations. destruct m. exact _. }
    pose proof (@istrunc_pmap _ 0 0 cap (polar_coeff T) c (istrunc_truncation 2 _)) as s.
exact (istrunc_equiv_istrunc _ (issig_pequiv cap (polar_coeff T))).
  Defined.

  Local Definition circle_connected : IsConnected (Tr 0) C.
  Proof. strip_truncations. destruct m. exact _. Defined.
  Local Definition signs_from_class : Tr 0 C -> (cap <~>* polar_coeff T) :=
    @Trunc_rec 0 C _ set_signs signs_at.
Local Definition common_signs := signs_from_class (@center (Tr 0 C) circle_connected).
  Local Definition common_at (y : C) : common_signs = signs_at y :=
    ap signs_from_class (@contr _ circle_connected (tr y)).

  Definition polar_semicircle_class : polar_base := (T;common_signs (tr South)).
  Local Definition read_meridian (E : cap <~>* polar_coeff T) (y : C) :
    point (polar_coeff T) = E (tr South) :=
    (point_eq E)^ @ ap E (axis_meridian C y).
  Definition polar_semicircle_chart : C <~> polar_circle polar_semicircle_class :=
    equiv_concat_l (point_eq common_signs)^ _ oE
    equiv_ap' (pointed_equiv_equiv common_signs) (tr North) (tr South) oE axis_equator_at_pole C m.

  Local Definition chart_meridian (v y : C) : read_meridian (signs_at v) y =
    axis_meridian (Susp T.1) (chart v y).
  Proof. exact (concat_1p _ @ axis_meridian_pole_preserving (chart v) y). Defined.

  Local Definition halfturn_crosses :
    polar_halfturn T @ axis_meridian (Susp T.1) North = axis_meridian (Susp T.1) South.
  Proof.
unfold polar_halfturn, polar_radius, axis_meridian, PlaneMonodromy.suspension_unit2. cbn.
rewrite concat_1p, concat_p1, ap_pp, ap_V. apply concat_pV_p.
  Defined.

  Definition polar_semicircle_antipode (y : C) :
    polar_halfturn T @ polar_semicircle_chart y = polar_semicircle_chart (a y).
  Proof.
    change (polar_halfturn T @ read_meridian common_signs y = read_meridian common_signs (a y)).
    rewrite (common_at y), !chart_meridian, at_north, at_south.
    exact halfturn_crosses.
  Defined.

  Definition polar_semicircle_sphere :
    Join T.1 C <~> polar_sphere polar_semicircle_class :=
    equiv_functor_join equiv_idmap polar_semicircle_chart.
  Definition polar_semicircle_sphere_antipode :
    polar_semicircle_sphere o functor_join (polar_swap T) a ==
    polar_antipode polar_semicircle_class o polar_semicircle_sphere.
  Proof.
    intro z. refine ((functor_join_compose _ _ _ _ z)^ @ _).
    refine (functor2_join (fun _ => 1) (fun y => (polar_semicircle_antipode y)^) z @ _).
    exact (functor_join_compose (idmap : T.1 -> T.1) polar_semicircle_chart (polar_swap T) (concat (polar_halfturn T)) z).
  Defined.
End Semicircles.

