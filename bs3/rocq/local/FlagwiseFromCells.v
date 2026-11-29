From HoTT Require Import Basics Types.
Require OctahedralCellComparison FlagwiseComparisonDomain.
Local Set Universe Minimization ToSet.
Local Open Scope path_scope.

Module FlagwiseFromCells.
Section Flags.
Polymorphic Universe carrier_level certificate_level.
Polymorphic Constraint Set < carrier_level, carrier_level < certificate_level.
Context `{Univalence}.

Let compare_at:=@OctahedralCellComparison.OctahedralCellComparison.compare@{
  carrier_level certificate_level Set Set Set} H.
Local Ltac domain f:=let t:=type of f in lazymatch t with forall _:?P,_=>exact P end.
Let torsors:=ltac:(domain compare_at).
Let axes (T:torsors):=ltac:(domain (compare_at T)).
Let diagonals (T:torsors)(i:axes T):=ltac:(domain (compare_at T i)).

Definition diagonal_marks:=forall (T:torsors)(i:axes T)(d:diagonals T i),
 @OctahedralCellComparison.OctahedralCellComparison.diagonal_rays@{
   carrier_level certificate_level} H T i d.
Definition physical_cells:=forall (T:torsors)(i:axes T)(d:diagonals T i),
 @OctahedralCellComparison.OctahedralCellComparison.mixed@{
   carrier_level certificate_level Set Set Set} H T i d.

Local Opaque PolarAssembly.chart_to_plane PolygonPolarChart.signed_tour_chart
  OrientedDiagonalChart.OrientedDiagonalChart.switch ChartMonodromy.polar_projection_commutes.

(** The projection identity at each flag uses the marked diagonal rays
    and the comparison of the two drawings on the physical sphere. *)
Definition agreement (marks:diagonal_marks)(cells:physical_cells):
 @FlagwiseComparisonDomain.FlagwiseComparisonDomain.comparison@{carrier_level} H.
Proof.
 intros T i d w. exact (compare_at T i d (marks T i d) (cells T i d) w).
Defined.
End Flags.
End FlagwiseFromCells.
