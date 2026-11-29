(** Explicit unit-preserving multiplicative map for a chosen pointed change of
    coordinates.  Composition is checked as equality of full structured paths. *)
From HoTT Require Import Basics Types Pointed HFiber Homotopy.HSpace.Core Spaces.Spheres Homotopy.Suspension.
Require Import SyntheticHopf.Algebra.FiniteAlgebra SyntheticHopf.Spheres.Hopf.
Require Import ChartChange.ChartTransport ChartChange.SphericalChartRecovery.
Unset Allow StrictProp.
Local Open Scope pointed_scope.
Local Open Scope path_scope.

Record PreservesUnits (U V : HSpaceModel) (a : U.1 <~>* V.1) := {
  chart_product : forall x y, a (@hspace_op _ U.2 x y) = @hspace_op _ V.2 (a x) (a y);
  chart_left_law : forall x, chart_product (point U.1) x
    @ ap (fun z => @hspace_op _ V.2 z (a x)) (point_eq a)
    @ @hspace_left_identity _ V.2 (a x) = ap a (@hspace_left_identity _ U.2 x);
  chart_right_law : forall x, chart_product x (point U.1)
    @ ap (@hspace_op _ V.2 (a x)) (point_eq a)
    @ @hspace_right_identity _ V.2 (a x) = ap a (@hspace_right_identity _ U.2 x)
}.
Definition path_preserves_units {U V : HSpaceModel} (p : U = V) :
  PreservesUnits U V (model_map p) :=
  Build_PreservesUnits U V _ (model_product p) (model_left_unit p) (model_right_unit p).
Definition model_map_compose `{Funext} {U V W : HSpaceModel} (p : U = V) (q : V = W) :
  model_map (p @ q) = model_map q o*E model_map p.
Proof. destruct p, q. apply path_pequiv. symmetry. apply pmap_precompose_idmap. Defined.

Section Recovered.
  Context `{Univalence} (P : Sphere 8 -> Type) (north : Sphere 7 <~> P North)
    (total : {z : Sphere 8 & P z} <~> Sphere 15).
  Local Notation D := (chart_fiber P north).
  Local Notation model := (spherical_model P north total).
  Local Notation change := (recovered_chart_comparison P north total).
  Local Notation over := (recovered_chart_over P north total).
  Definition changed_units (e : psphere 7 <~>* D) (a : psphere 7 <~>* psphere 7) :
    PreservesUnits (model (e o*E a)) (model e) a :=
    transport (PreservesUnits _ _) (over e a) (path_preserves_units (change (e o*E a) e)).
  Definition successive_chart_changes (e : psphere 7 <~>* D) (a b : psphere 7 <~>* psphere 7) :
    change ((e o*E a) o*E b) (e o*E a) @ change (e o*E a) e = change ((e o*E a) o*E b) e :=
    recovered_chart_compose P north total _ _ _.
  Definition successive_chart_map (e : psphere 7 <~>* D) (a b : psphere 7 <~>* psphere 7) :
    model_map (change ((e o*E a) o*E b) e) = a o*E b.
  Proof.
    rewrite <- (successive_chart_changes e a b).
    rewrite model_map_compose, (over (e o*E a) b), (over e a).
    reflexivity.
  Defined.
End Recovered.

Section ActualHopf.
  Context `{Univalence}.
  Local Notation p := octonionic_projection.
  Local Notation north := (equiv_hopf_fiber_north OctonionAlgebra)^-1%equiv.
  Local Notation total := (equiv_fibration_replacement p)^-1%equiv.
  Definition octonionic_chart_units := changed_units (hfiber p) north total octonionic_north_coordinates.
  Definition octonionic_successive_charts :=
    successive_chart_changes (hfiber p) north total octonionic_north_coordinates.
  Definition octonionic_successive_map :=
    successive_chart_map (hfiber p) north total octonionic_north_coordinates.
End ActualHopf.
Check octonionic_chart_units.
Check octonionic_successive_charts.
Check octonionic_successive_map.
Print Assumptions octonionic_chart_units.
Print Assumptions octonionic_successive_charts.
Print Assumptions octonionic_successive_map.

