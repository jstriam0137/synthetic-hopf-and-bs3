(** Signed table readback for the fixed shared arithmetic operation.
    The two certificates are those of the actual signed-vertex theorem. *)
From HoTT Require Import Basics Types Spaces.Spheres.
From SyntheticHopf Require Import Cochains.ArithmeticSignedVertex Carriers.CollageCoordinates Cochains.PositiveCoordinates
  Carriers.CollageValue15 Geometry.ActiveGrid Algebra.FiniteAlgebra Geometry.SmallActiveCharts
  Carriers.CarrierVertex Cochains.RealCornerEvaluation Cochains.RealTargetVertex Cochains.RealChartCoordinates
  Homotopy.SignTranslations Spheres.SignControl Carriers.OctonionCarrierCore Cochains.SectionRestriction Cochains.GradedSections.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Unset Universe Polymorphism.
Local Open Scope path_scope.
Section Sampling.
  Context `{Funext}.
  Local Notation X := (Sphere@{Set} 0).
  Local Notation bnd := (algebra_dimension_bound RealAlgebra).
  Local Notation op := (finite_collage_value RealAlgebra).
  Local Notation pchart := (active_product_chart@{Set Set Set Set Set unit_chart_facets Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set unit_chart_facets Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set unit_chart_facets Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set unit_chart_facets Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} 0 bnd X).
  Local Notation tchart := (active_target_chart@{Set Set Set Set Set Set Set Set Set Set unit_chart_facets Set Set Set Set unit_chart_facets Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} 0 bnd X).
  Local Notation section := (finite_collage_forward RealAlgebra X (tchart idmap)).
  Local Notation observe := (arithmetic_signed_vertex@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set unit_chart_facets}).
  Local Notation p_beta := (real_product_chart_vertex@{unit_chart_facets Set Set Set}).
  Local Notation t_beta := (real_target_chart_vertex@{unit_chart_facets Set Set}).
  Local Opaque arithmetic_collage_value arithmetic_collage_forward active_product_chart active_target_chart
    carrier_vertex15 carrier_vertex17 cochain15 cochain17.
  Definition real_table_section
    (readback : pchart op = section) (b c : Bool) :
    op (real_chart_pole b, real_chart_pole c) = real_chart_pole (sign_product b c).
  Proof.
    pose (sample := observe b c (tchart idmap)).
    lazymatch type of sample with
    | @paths _ (carrier_vertex15 ?pr ?le ?w ?rk ?U ?A ?p ?r ?u _) (carrier_vertex17 _ _ _ _ _ _ _ ?d ?v _) =>
      exact ((p_beta bnd X b c r u op)^ @ ap (carrier_vertex15 pr le w rk U A p r u) readback
        @ sample @ t_beta bnd X (sign_product b c) d v idmap)
    end.
  Defined.
End Sampling.
