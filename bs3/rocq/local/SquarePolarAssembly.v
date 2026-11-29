From HoTT Require Import Basics Types HSet Truncations Colimits.Coeq.
From HoTT.Spaces Require Import Circle.
From HoTT.Universes Require Import BAut.
Require Import SignedFlags SignedAntipode ChartMonodromy AxisCharts EquatorSignChange
  PolygonSemicircles PolygonPolarChart PolygonTourTransport PolarAssembly.
Require PolarCharts EquivariantCaps SquareSemicircles.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module SquarePolarAssembly.
Module PC := PolarCharts.PolarCharts.
Module E := EquivariantCaps.EquivariantCaps.
Module S := SquareSemicircles.SquareSemicircles.
Module W := PC.W.
Module R := PC.R.
Section Axis.
Context `{Univalence} (T:R.base)(i:R.axes T).
Local Notation I := (R.axes T).
Local Instance set_axes : IsHSet I := RotatingChart.are_axes T.
Local Instance decide : DecidablePaths I := RotatingChart.axes_decidable T.
Local Definition Z : BAut@{Set _} Bool := S.labels T i.
Local Definition equator : Set := RotatingChart.equator T i.
Local Definition sub : S.graph T i <~> equator := EquatorSignChange.sub i (S.labels T).
Local Definition a : equator -> equator := coordinate_equator_flip i (R.signs T) (W.sign_chart T).
Local Definition rev := S.reversal T i.
Local Definition walk := S.signed_walk T i.
Local Definition subdivision (x:S.graph T i) : sub (rev x)=a(sub x) :=
  (square_subdivision_reversal i (R.signs T) (W.sign_chart T) x)^.
Definition signed_arc := subdivided_walk Z sub rev a subdivision walk.
Definition certificate := merely {x:S.graph T i & {b:Bool<~>Z &
  IsEquiv (Circle_rec (S.graph T i) x (walk (b true) x @ (walk (b false) x)^))}}.
Definition coordinate_polar_chart (tour:certificate) : polar_chart (W.sphere T) (W.reflection T).
Proof.
  pose (h:=W.sign_chart T).
  refine (signed_tour_chart Z equator (W.sphere T) a (W.reflection T)
    (E.axis_equivalence i (PC.three T) (R.signs T) h)
    (E.axis_equivalence_antipode i (PC.three T) (R.signs T) h) signed_arc _).
  exact (transfer_tour Z sub rev a subdivision walk tour).
Defined.
End Axis.
End SquarePolarAssembly.
