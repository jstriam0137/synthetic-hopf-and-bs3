(** The optional manuscript statement at the actual octonionic projection. *)
From HoTT Require Import Basics Types Pointed HFiber Homotopy.Suspension Homotopy.HSpace.Core Spaces.Spheres.
Require Import SyntheticHopf.Algebra.FiniteAlgebra SyntheticHopf.Spheres.Hopf.
Require Import ChartChange.ChartTransport ChartChange.SphericalChartRecovery ChartChange.ChartChangeClient ChartChange.ManuscriptChartFormula ChartChange.CoherentChartFormula.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Open Scope pointed_scope.

Definition BothUnitSquares {s t : HSpaceModel} (d : product_arrow s t) :=
  ((forall x, d.2 (point s.1) x @ ap (fun z => @hspace_op _ t.2 z (d.1 x)) (point_eq d.1)
    @ @hspace_left_identity _ t.2 (d.1 x) = ap d.1 (@hspace_left_identity _ s.2 x)) *
   (forall x, d.2 x (point s.1) @ ap (@hspace_op _ t.2 (d.1 x)) (point_eq d.1)
    @ @hspace_right_identity _ t.2 (d.1 x) = ap d.1 (@hspace_right_identity _ s.2 x)))%type.
Definition exact_formula_units `{Univalence} (I : pType) {s t : RawModel I} (a : RawArrow I s t) :
  BothUnitSquares (exact_formula I a) :=
  transport (@BothUnitSquares _ _) (formula_readback I a)
    ((model_left_unit (formula_path I a)), (model_right_unit (formula_path I a))).

Definition three_chart_statement (I : pType) {s t u v : RawModel I}
  (p : s = t) (q : t = u) (r : u = v) : Type :=
  ap_pp (model_normalize I) (p @ q) r
     @ whiskerR (ap_pp (model_normalize I) p q) (ap (model_normalize I) r)
     @ concat_pp_p (ap (model_normalize I) p) (ap (model_normalize I) q) (ap (model_normalize I) r)
  = ap (ap (model_normalize I)) (concat_pp_p p q r)
     @ ap_pp (model_normalize I) p (q @ r)
     @ whiskerL (ap (model_normalize I) p) (ap_pp (model_normalize I) q r).
Definition typed_three_chart_paths (I : pType) {s t u v : RawModel I}
  (p : s = t) (q : t = u) (r : u = v) : three_chart_statement I p q r :=
  three_chart_paths I p q r.

Section Chart.
  Context `{Univalence} (P : Sphere 8 -> Type) (total : {b : Sphere 8 & P b} <~> Sphere 15).
  Local Notation S := (psphere 7).
  Definition sphere_raw_model (e : Sphere 7 <~> P North) : RawModel S :=
    (S; (manuscript_raw P e; (manuscript_left P e e, manuscript_orbit_equiv P total e))).
  Definition change_raw (e : Sphere 7 <~> P North) (a : S <~>* S) :
    RawArrow S (sphere_raw_model (e oE pointed_equiv_equiv a)) (sphere_raw_model e) :=
    (a; fun i y => eisretr a _).
  Definition change_raw_units (e : Sphere 7 <~> P North) (a : S <~>* S) :
    BothUnitSquares (exact_formula S (change_raw e a)) := exact_formula_units S (change_raw e a).
  Definition chart_normalization_is_original (e : Sphere 7 <~> P North) :
    (model_normalize S (sphere_raw_model e)).2 = manuscript_recovered P e total e := idpath.
  Definition chart_formula_composes (e : Sphere 7 <~> P North) (a b : S <~>* S)
    := formula_path_compose S (change_raw (e oE pointed_equiv_equiv a) b) (change_raw e a).
  Definition successive_raw_map (e : Sphere 7 <~> P North) (a b : S <~>* S) :
    (raw_compose S (change_raw (e oE pointed_equiv_equiv a) b) (change_raw e a)).1 = a o*E b := idpath.
  Definition successive_raw_square_type (e : Sphere 7 <~> P North) : Type :=
    forall (a b : S <~>* S) (i y : S),
    (raw_compose S (change_raw (e oE pointed_equiv_equiv a) b) (change_raw e a)).2 i y =
      eisretr (pointed_equiv_equiv a oE pointed_equiv_equiv b) _.
  Definition successive_raw_square (e : Sphere 7 <~> P North) : successive_raw_square_type e :=
    fun a b i y => idpath.
  Definition change_class (e : Sphere 7 <~> P North) (a : S <~>* S)
    : sphere_raw_model (e oE pointed_equiv_equiv a) = sphere_raw_model e :=
    raw_path S _ _ (change_raw e a).
  Definition chart_triple_type (e : Sphere 7 <~> P North) : Type :=
    forall a b c : S <~>* S, three_chart_statement S
      (change_class ((e oE pointed_equiv_equiv a) oE pointed_equiv_equiv b) c)
      (change_class (e oE pointed_equiv_equiv a) b) (change_class e a).
  Definition chart_triple_proof (e : Sphere 7 <~> P North) : chart_triple_type e :=
    fun a b c => typed_three_chart_paths S
      (change_class ((e oE pointed_equiv_equiv a) oE pointed_equiv_equiv b) c)
      (change_class (e oE pointed_equiv_equiv a) b) (change_class e a).
End Chart.

Section Endpoint.
  Context `{Univalence}.
  Local Notation p := octonionic_projection.
  Local Notation P := (hfiber p).
  Local Notation e := (equiv_hopf_fiber_north OctonionAlgebra)^-1%equiv.
  Local Notation tot := (equiv_fibration_replacement p)^-1%equiv.
  Definition octonionic_exact_unit_squares := change_raw_units P tot e.
  Definition octonionic_exact_composition := chart_formula_composes P tot e.
  Definition octonionic_composite_raw_square : successive_raw_square_type P tot e := successive_raw_square P tot e.
End Endpoint.
Check octonionic_exact_unit_squares.
Check octonionic_exact_composition.
Check octonionic_composite_raw_square.
Print Assumptions octonionic_exact_unit_squares.
Print Assumptions octonionic_exact_composition.
Print Assumptions octonionic_composite_raw_square.

Section ThreeActualChanges.
  Context `{Univalence}.
  Local Notation S := (psphere 7).
  Local Notation p := octonionic_projection.
  Local Notation P := (hfiber p).
  Local Notation e := (equiv_hopf_fiber_north OctonionAlgebra)^-1%equiv.
  Local Notation tot := (equiv_fibration_replacement p)^-1%equiv.
  Definition octonionic_three_charts : chart_triple_type P tot e := chart_triple_proof P tot e.
End ThreeActualChanges.
Check octonionic_three_charts.
Print Assumptions octonionic_three_charts.
