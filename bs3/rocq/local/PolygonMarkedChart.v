From HoTT Require Import Basics Types Truncations Pointed.
From HoTT.Homotopy Require Import Join Suspension.
From HoTT.WildCat Require Import Core Equiv Universe.
From HoTT.Spaces Require Import Circle Spheres.
Require Import ProjectivePlane UniversalAxis SpinAxis PolygonSemicircles.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Set Universe Minimization ToSet.

Section AngularCoordinates.
Context `{Univalence} (T:two_point_sets) (C:Type)
  (m:merely (Sphere 1=C :> Type)) (a:C->C) (f:forall y:C,C<~>Susp T.1)
  (north:forall y,f y y=North) (south:forall y,f y (a y)=South).
Local Notation e := (polar_semicircle_chart T C m a f north south).
Local Notation b := (polar_semicircle_class T C m a f north south).
Local Notation origin := (@exist two_point_sets polar_coeff T (point (polar_coeff T))).
Local Definition radius_value (z:Susp T.1) :
  axis_meridian _ z @ (axis_meridian _ North)^ = polar_radius T z.
Proof.
  unfold polar_radius,PlaneMonodromy.suspension_unit2. cbn.
  rewrite concat_1p,concat_p1,ap_pp,ap_V. reflexivity.
Defined.
Definition marked_angular_coordinate (v y:C) : e y @ (e v)^ = polar_radius T (f v y).
Proof.
  change (UniversalAxis.read_meridian T C (UniversalAxis.common_signs T C m a f north south) y @
    (UniversalAxis.read_meridian T C (UniversalAxis.common_signs T C m a f north south) v)^ = polar_radius T (f v y)).
  rewrite (UniversalAxis.common_at T C m a f north south v), !UniversalAxis.chart_meridian, north.
  apply radius_value.
Defined.
End AngularCoordinates.

Definition based_polar_path (T:two_point_sets) (k:polar_coeff T)
  (v:polar_circle (T;k)) : (T;k) = (T;point (polar_coeff T)) :> polar_base :=
  ap (fun t=>@exist two_point_sets polar_coeff T t) v^.
Definition based_polar_sphere `{Univalence} (T:two_point_sets) (k:polar_coeff T)
  (v:polar_circle (T;k)) (z:polar_sphere (T;k)) :
  transport polar_sphere (based_polar_path T k v) z =
    functor_join idmap (fun p=>p@v^) z.
Proof.
  unfold polar_circle in v. cbn in v. destruct v.
  exact ((functor_join_idmap z)^ @ functor2_join (fun _=>1) (fun p=>(concat_p1 p)^) z).
Defined.

(** For a signed polygon the chart recentered at a marked equator point
    is the join of its poles and the inverse of the actual signed-walk
    suspension chart, followed by the universal circle equivalence. *)
Section Polygon.
Context `{Univalence} (T:two_point_sets) (C:Type)
  (m:merely (Sphere 1=C :> Type)) (a:C->C) (arc:T.1->forall x,x=a x).
Context (tour:merely {y:C & {s:Bool<~>T.1 & IsEquiv (polygon_tour T C a arc y s)}}).
Local Notation b := (polygon_polar_class T C m a arc tour).
Local Notation e := (polygon_polar_equator T C m a arc tour).
Definition signed_normalization (v:C) (z:Join T.1 C) :
  transport polar_sphere (based_polar_path T b.2 (e v)) (functor_join idmap e z) =
  functor_join idmap (polar_radius T o PolygonSemicircles.polygon_chart T C m a arc tour v) z.
Proof.
  refine (based_polar_sphere T b.2 (e v) _ @ (functor_join_compose _ _ _ _ z)^ @ _).
  exact (functor2_join (fun _=>1)
    (marked_angular_coordinate T C m a (PolygonSemicircles.polygon_chart T C m a arc tour)
      (PolygonSemicircles.polygon_north T C m a arc tour)
      (PolygonSemicircles.polygon_south T C m a arc tour) v) z).
Defined.
End Polygon.

Section LabeledModel.
Context `{Univalence} (T:two_point_sets) (C:Type)
  (m:merely (Sphere 1=C :> Type)) (a:C->C) (arc:T.1->forall x,x=a x)
  (tour:merely {y:C & {s:Bool<~>T.1 & IsEquiv (polygon_tour T C a arc y s)}})
  (j:Join Bool T.1 <~> C) (perm:T.1 <~> T.1).
Local Notation v := (j (joinl true)).
Local Notation suspension_perm := (emap Susp perm : Susp T.1 <~> Susp T.1).
Context (south:a v=j (joinl false))
  (halves:forall t:T.1, arc t v @ south = ap j (zigzag true false (perm t))).
Local Definition fold_agrees :
  polygon_semicircle_fold T C a arc v == j o susp_to_join T.1 o functor_susp perm.
Proof.
  snapply Susp_ind_FlFr.
  - reflexivity.
  - exact south.
  - intro t. rewrite concat_1p. unfold polygon_semicircle_fold.
    rewrite Susp_rec_beta_merid, (ap_compose (functor_susp perm) (j o susp_to_join T.1)),
      functor_susp_beta_merid, (ap_compose (susp_to_join T.1) j).
    unfold susp_to_join. rewrite Susp_rec_beta_merid. apply halves.
Defined.
Local Definition inverse_fold (y:C) :
  PolygonSemicircles.polygon_chart T C m a arc tour v y = suspension_perm^-1 (equiv_join_susp T.1 (j^-1 y)).
Proof.
  pose (g := j oE (equiv_join_susp T.1)^-1 oE suspension_perm).
  pose (f := Build_Equiv _ _ _ (polygon_semicircles T C m a arc tour v)).
  assert (p : f = g) by (apply path_equiv, path_forall; exact fold_agrees).
  exact (ap (fun e:Susp T.1 <~> C => e^-1 y) p).
Defined.
Local Notation b := (polygon_polar_class T C m a arc tour).
Local Notation e := (polygon_polar_equator T C m a arc tour).
Definition signed_join_normalization (z:Join T.1 C) :
  transport polar_sphere (based_polar_path T b.2 (e v)) (functor_join idmap e z) =
  functor_join idmap (polar_radius T o suspension_perm^-1 o equiv_join_susp T.1 o j^-1) z :=
  signed_normalization T C m a arc tour v z @
  functor2_join (fun _=>1) (fun y=>ap (polar_radius T) (inverse_fold y)) z.
End LabeledModel.
