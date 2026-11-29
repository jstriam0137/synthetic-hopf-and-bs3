(** The recovery argument of SevenSphereClutching, using only the ordinary
    dependency closure.  The last section uses the completed four-case factory. *)
From HoTT Require Import Basics Types Pointed HFiber Truncations
  Homotopy.Suspension Homotopy.BlakersMassey Homotopy.HSpace.Core Spaces.Spheres.
Require Import SyntheticHopf.Homotopy.SphereProbes SyntheticHopf.Homotopy.SphericalNormalization SyntheticHopf.Algebra.FiniteAlgebra SyntheticHopf.Spheres.Hopf.
Require Import ChartChange.ChartTransport.
Unset Allow StrictProp.
Local Open Scope pointed_scope.
Local Open Scope path_scope.
Local Open Scope trunc_scope.

Section SphereRecovery.
  Context `{Univalence}.
  Local Definition sphere_map_equiv (u : Sphere 7 -> Sphere 7)
    (h : IsConnMap 7 u) : IsEquiv u.
  Proof.
    pose (post := fun f : Sphere 7 -> Sphere 7 => u o f).
    pose (conn := connected_sphere_post 7 u h).
    pose proof (@merely_isconnected (-1) _ (conn idmap)) as lift.
    strip_truncations. destruct lift as [r right].
    assert (equal : post (r o u) = post idmap) by exact (ap (fun t => t o u) right).
    set (a := ((r o u); equal) : hfiber post (post idmap)).
    set (b := (idmap; idpath) : hfiber post (post idmap)).
    pose proof (@center _ (@isconnected_paths _ (-1) _ (conn (post idmap)) a b)) as lef.
    strip_truncations. exact (isequiv_adjointify u r (ap10 right) (ap10 (ap pr1 lef))).
  Defined.

  Context (P : Sphere 8 -> Type) (north : Sphere 7 <~> P North)
    (total : {z : Sphere 8 & P z} <~> Sphere 15).
  Local Notation seven := (psphere 7).
  Local Notation eta := (loop_susp_unit seven).
  Definition chart_fiber := [P North, north (point seven)].
  Definition reference_chart : FiberChart chart_fiber :=
    (seven; @Build_pEquiv' seven chart_fiber north idpath).
  Definition loop_action (i : seven) : chart_fiber <~> chart_fiber := equiv_transport P (eta i).
  Definition manuscript_raw (e : Sphere 7 <~> P North) (x y : Sphere 7) :=
    e^-1 (transport P (eta x) (e y)).
  Definition manuscript_orbit_equiv (e : Sphere 7 <~> P North) :
    IsEquiv (fun x => manuscript_raw e x (point seven)).
  Proof.
    pose (b := e (point seven)).
    pose (d := fun p : North = North => transport P p b).
    assert (ev : IsConnMap 8 d).
    { intro y. pose (T := @isconnected_pred_add 3 9 _ (isconnected_sn 13)).
      pose (E := isconnected_equiv' (Tr 9) _ total^-1%equiv T).
      exact (isconnected_equiv' (Tr 8) _
        (equiv_path_sigma P (North;b) (North;y))^-1%equiv
        (@isconnected_paths _ 8 _ E _ _)). }
    apply sphere_map_equiv. apply (isconnmap_pred' 8).
    pose (suspends := @isconnmap_pred_add 2 8 _ _ eta
      (@conn_map_loop_susp_unit _ 5 seven (isconnected_sn 5))).
    exact (@conn_map_compose (Tr 8) _ _ _ (d o eta) e^-1
      (@conn_map_compose (Tr 8) _ _ _ eta d suspends ev) _).
  Defined.
  Definition manuscript_left (e : Sphere 7 <~> P North) :
    IsEquiv (manuscript_raw e (point seven)) :=
    equiv_isequiv (e^-1%equiv oE loop_action (point seven) oE e).
  Definition manuscript_recovered (e : Sphere 7 <~> P North) : IsHSpace seven :=
    @normalize_unit_translations seven (manuscript_raw e) (manuscript_left e)
      (manuscript_orbit_equiv e).

  Definition loop_orbit_equiv : IsEquiv (fun i => loop_action i (point chart_fiber)).
  Proof.
    refine (isequiv_homotopic (north oE Build_Equiv _ _ _ (manuscript_orbit_equiv north)) _).
    intro i. apply eisretr.
  Defined.
  Definition recovered_at := chart_recovered seven chart_fiber loop_action loop_orbit_equiv.

  Definition normalize_witnesses (m : seven -> seven -> seven)
    (l l' : IsEquiv (m (point seven)))
    (r r' : IsEquiv (fun x => m x (point seven))) :
    orbit_hspace seven seven m l r = @normalize_unit_translations seven m l' r'.
  Proof.
    destruct (path_ishprop l l'), (path_ishprop r r'). reflexivity.
  Defined.
  Definition chart_agrees (e : seven <~>* chart_fiber) :
    recovered_at (seven;e) = manuscript_recovered (pointed_equiv_equiv e).
  Proof. apply normalize_witnesses. Defined.

  Definition spherical_model (e : seven <~>* chart_fiber) : HSpaceModel :=
    (seven; manuscript_recovered (pointed_equiv_equiv e)).
  Definition recovered_chart_comparison (e f : seven <~>* chart_fiber) :
    spherical_model e = spherical_model f :=
    adjusted_comparison (chart_agrees e) (chart_agrees f)
      (compare_models chart_fiber recovered_at (seven;e) (seven;f)).
  Definition recovered_chart_over (e : seven <~>* chart_fiber) (a : seven <~>* seven) :
    model_map (recovered_chart_comparison (e o*E a) e) = a :=
    adjusted_map (chart_agrees (e o*E a)) (chart_agrees e) (compare_models chart_fiber recovered_at (seven; e o*E a) (seven; e)) @ compare_models_over chart_fiber recovered_at (seven;e) a.
  Definition recovered_chart_compose (e f g : seven <~>* chart_fiber) :
    recovered_chart_comparison e f @ recovered_chart_comparison f g = recovered_chart_comparison e g :=
    adjusted_compose (chart_agrees e) (chart_agrees f) (chart_agrees g) (compare_models chart_fiber recovered_at (seven;e) (seven;f)) (compare_models chart_fiber recovered_at (seven;f) (seven;g)) @ ap (adjusted_comparison (chart_agrees e) (chart_agrees g))
       (compare_models_compose chart_fiber recovered_at (seven;e) (seven;f) (seven;g)).
End SphereRecovery.

Section ClosedProjection.
  Context `{Univalence}.
  Local Notation p := octonionic_projection.
  Local Notation fam := (hfiber p).
  Local Notation nchart := (equiv_hopf_fiber_north OctonionAlgebra)^-1%equiv.
  Local Notation tot := (equiv_fibration_replacement p)^-1%equiv.
  Definition octonionic_fiber_coordinates := chart_fiber fam nchart.
  Definition octonionic_north_coordinates : psphere 7 <~>* octonionic_fiber_coordinates :=
    (reference_chart fam nchart).2.
  Definition octonionic_chart_comparison := recovered_chart_comparison fam nchart tot.
  Definition octonionic_chart_over := recovered_chart_over fam nchart tot.
  Definition octonionic_chart_compose := recovered_chart_compose fam nchart tot.
End ClosedProjection.
