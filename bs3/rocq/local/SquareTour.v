From HoTT Require Import Basics Types HSet Truncations Colimits.Coeq.
From HoTT.Homotopy Require Import Join.
From HoTT.Spaces Require Import Circle Finite.
Require Import TorsorInduction CertifiedPolygonTours EquatorPolygon PolygonSemicircles PolygonWalkWeight.
Require SquareSemicircles FlagNormalChart PlaneCofiber PolygonTourSigns.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module SquareTour.
Module W := PolygonTurns.PolygonTurns.
Local Opaque AxisPolygonOrientation.AxisPolygonOrientation.positive AxisPolygonOrientation.AxisPolygonOrientation.negative.
Local Opaque outgoing_from_marks.
Local Existing Instance AxisCharts.RotatingChart.are_axes.
Local Existing Instance AxisCharts.RotatingChart.are_signs.
Local Existing Instance AxisCharts.RotatingChart.axes_decidable.
Local Existing Instance BinaryOctahedral.BinaryOctahedral.decidable_product.
Section Marked.
Context `{Univalence} (T:W.R.base) (i:W.R.axes T).
Local Notation C := (square_corners (W.R.signs T) i).
Local Notation E := (square_sides (W.R.signs T) i).
Local Notation P := (W.R.signs T i).
Local Notation v := (AxisPolygonOrientation.AxisPolygonOrientation.corner_of T i).
Local Notation bit := (AxisPolygonOrientation.AxisPolygonOrientation.flag_bit T i).
Local Notation pos := (AxisPolygonOrientation.AxisPolygonOrientation.positive T i).
Local Notation neg := (AxisPolygonOrientation.AxisPolygonOrientation.negative T i).
Local Notation out s := (AxisPolygonOrientation.AxisPolygonOrientation.square_outgoing T i s).
Local Notation chart s := (AxisPolygonOrientation.AxisPolygonOrientation.square_directed T i s).
Local Notation G := (SquareSemicircles.SquareSemicircles.graph T i).
Local Notation flip := (SquareSemicircles.SquareSemicircles.reversal T i).
Local Notation arc s := (SquareSemicircles.SquareSemicircles.signed_walk T i s).
Local Definition half_at (s:P) (x:C + E) : arc s (coeq x) =
  polygon_corrected_half v fst (out s) (outgoing_corner v fst (bit s) (pos s) (neg s))
    (outgoing_side v fst (bit s) (pos s) (neg s)) 4 x _ (SquareSemicircles.SquareSemicircles.half T i s x).
Proof.
  refine (polygon_signed_walk_at _ 4 (chart s) flip (SquareSemicircles.SquareSemicircles.opposite T i s) (coeq x) @ _).
  exact (ap (concat _) (SquareSemicircles.SquareSemicircles.opposite_node T i s x)).
Defined.
Local Definition circle (t:T.1.1) : Circle <~> G.
Proof.
  pose (d:=(evaluate_at (G:=W.R.rotation_group) W.M.act W.M.unit_action W.M.product_action T t)^-1 W.M.main_diagonal).
  pose (labels:=AxisPolygonOrientation.AxisPolygonOrientation.sign_chart T t i).
  exact ((axis_equator_subdivision (W.R.signs T) i)^-1 oE FlagNormalChart.FlagNormalChart.axis_flag_equator T i d
    oE equiv_functor_join (equiv_idmap Bool) labels^-1 oE PlaneCofiber.to_square).
Defined.
Definition square_tour :
  merely {y:G & {lab:Bool <~> P & IsEquiv (Circle_rec G y (arc (lab true) y @ (arc (lab false) y)^))}}.
Proof.
  simple refine (Trunc_rec _ (torsor_inhabited T)). intro t.
  pose (two:=AxisPolygonOrientation.AxisPolygonOrientation.sign_chart T t i). pose (s:=two^-1 true). pose (q:=AxisPolygonPeriod.AxisPolygonPeriod.negate_sign T i s).
  pose (labs:=labelled_pair (tr two) s q (PolygonTourSigns.PolygonTourSigns.square_pole_apart T i s)).
  pose (cG:=@tr (-1) _ (path_universe_uncurried (circle t))).
  simple refine (Trunc_rec _ (merely_polygon_corner v fst (out s) cG)). intro x.
  apply tr. exists (coeq (inl x)), labs.
  change (IsEquiv (Circle_rec G (coeq (inl x)) (arc s (coeq (inl x)) @ (arc q (coeq (inl x)))^))).
  rewrite !half_at.
  pose (dv:=CertifiedPolygonTours.decide_by_injection (W.signed_chart T t o AxisPolygonPeriod.AxisPolygonPeriod.vertex T i)
       (fun a b h => AxisPolygonPeriod.AxisPolygonPeriod.vertex_injective T i (equiv_inj (W.signed_chart T t) h)) _).
  pose (ev:=PolygonTourSigns.PolygonTourSigns.square_no_return T i s x).
  pose (proof:=marked_tour_certificate v fst bit pos neg s q (PolygonTourSigns.PolygonTourSigns.square_opposite_bit T i s)
    1 x dv (fst ev,tt) (PolygonTourSigns.PolygonTourSigns.square_no_return T i q x) cG _ (SquareSemicircles.SquareSemicircles.half T i s (inl x))
    (SquareSemicircles.SquareSemicircles.half T i q (inl x)) _ 1).
  refine (transport (fun z => IsEquiv (Circle_rec G (coeq (inl x)) z)) _ proof).
  exact (ap011 concat (concat_p1 _) (ap inverse (concat_p1 _))).
Defined.
End Marked.
End SquareTour.
