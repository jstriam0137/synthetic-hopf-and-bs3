From HoTT Require Import Basics Types HSet Truncations Colimits.Coeq.
From HoTT.Spaces Require Import Circle Finite.
Require Import TorsorInduction CertifiedPolygonTours EquatorPolygon PolygonSemicircles PolygonWalkWeight.
Require HexagonSemicircles HexagonCircle PolygonTourSigns.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module HexagonTour.
Module W := PolygonTurns.PolygonTurns.
Local Opaque DiagonalPolygonOrientation.DiagonalPolygonOrientation.positive DiagonalPolygonOrientation.DiagonalPolygonOrientation.negative.
Local Opaque outgoing_from_marks.
Local Existing Instance W.D.finite_axes.
Local Existing Instance W.D.finite_poles.
Section Marked.
Context `{Univalence} (T:W.R.base) (d:W.M.diagonals T).
Local Notation P := (W.D.poles T d).
Local Notation C := (hex_corners (W.D.others_exist T) (W.R.signs T) (W.D.side_at T d)).
Local Notation E := (hex_sides (W.D.axes_inhabited T) (W.R.signs T) (W.D.side_at T d)).
Local Notation v := (DiagonalPolygonOrientation.DiagonalPolygonOrientation.corner_of T d).
Local Notation e := (DiagonalPolygonOrientation.DiagonalPolygonOrientation.side_of_flag T d).
Local Notation bit := (DiagonalPolygonOrientation.DiagonalPolygonOrientation.flag_bit T d).
Local Notation pos := (DiagonalPolygonOrientation.DiagonalPolygonOrientation.positive T d).
Local Notation neg := (DiagonalPolygonOrientation.DiagonalPolygonOrientation.negative T d).
Local Notation out s := (DiagonalPolygonOrientation.DiagonalPolygonOrientation.hex_outgoing T d s).
Local Notation chart s := (DiagonalPolygonOrientation.DiagonalPolygonOrientation.hex_directed T d s).
Local Notation G := (HexagonSemicircles.HexagonSemicircles.graph T d).
Local Notation flip := (HexagonSemicircles.HexagonSemicircles.reversal T d).
Local Notation arc s := (HexagonSemicircles.HexagonSemicircles.signed_walk T d s).
Local Definition half_at (s:P) (x:C + E) : arc s (coeq x) =
  polygon_corrected_half v e (out s) (outgoing_corner v e (bit s) (pos s) (neg s))
    (outgoing_side v e (bit s) (pos s) (neg s)) 6 x _ (HexagonSemicircles.HexagonSemicircles.half T d s x).
Proof.
  refine (polygon_signed_walk_at _ 6 (chart s) flip (HexagonSemicircles.HexagonSemicircles.opposite T d s) (coeq x) @ _).
  exact (ap (concat _) (HexagonSemicircles.HexagonSemicircles.opposite_node T d s x)).
Defined.
Definition hexagon_tour :
  merely {y:G & {lab:Bool <~> P & IsEquiv (Circle_rec G y (arc (lab true) y @ (arc (lab false) y)^))}}.
Proof.
  simple refine (Trunc_rec _ (torsor_inhabited T)). intro t.
  pose (i := (W.axis_chart T t)^-1 W.OA.x_axis).
  pose (s := W.D.side_at T d i ((AxisPolygonOrientation.AxisPolygonOrientation.sign_chart T t i)^-1 true)).
  pose (q:=PolygonTourSigns.PolygonTourSigns.hex_opposite T d s). pose (two:=DiagonalPolygonOrientation.DiagonalPolygonOrientation.center_bit T d s s).
  pose (labs:=labelled_pair (tr two) s q (PolygonTourSigns.PolygonTourSigns.hex_pole_apart T d s)).
  pose (cG:=@tr (-1) _ (path_universe_uncurried (HexagonCircle.HexagonCircle.based_hexagon_circle T d s t))).
  simple refine (Trunc_rec _ (merely_polygon_corner v e (out s) cG)). intro x.
  apply tr. exists (coeq (inl x)), labs.
  change (IsEquiv (Circle_rec G (coeq (inl x)) (arc s (coeq (inl x)) @ (arc q (coeq (inl x)))^))).
  rewrite !half_at.
  pose (dv:=CertifiedPolygonTours.decide_by_injection (DiagonalPolygonPeriod.DiagonalPolygonPeriod.corner_key T d s)
       (@DiagonalPolygonPeriod.DiagonalPolygonPeriod.corner_injective _ T d s)
       (@BinaryOctahedral.BinaryOctahedral.decidable_product _ _
         (@decidablepaths_finite _ _ (W.D.finite_axes T)) (DiagonalPolygonOrientation.DiagonalPolygonOrientation.dec_side T d))).
  pose (ev:=PolygonTourSigns.PolygonTourSigns.hex_no_return T d s x).
  pose (proof:=marked_tour_certificate v e bit pos neg s q (PolygonTourSigns.PolygonTourSigns.hex_opposite_bit T d s)
    2 x dv (fst ev,(fst (snd ev),tt)) (PolygonTourSigns.PolygonTourSigns.hex_no_return T d q x) cG _ (HexagonSemicircles.HexagonSemicircles.half T d s (inl x))
    (HexagonSemicircles.HexagonSemicircles.half T d q (inl x)) _ 1).
  refine (transport (fun z => IsEquiv (Circle_rec G (coeq (inl x)) z)) _ proof).
  exact (ap011 concat (concat_p1 _) (ap inverse (concat_p1 _))).
Defined.
End Marked.
End HexagonTour.
