From HoTT Require Import Basics Types.
From HoTT.Homotopy Require Import Join.
Require DiagonalUniverseInstances.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module DiagonalChartMarks.
Section Flag.
Polymorphic Universe reading_level.
Polymorphic Constraint Set < reading_level.
Context `{Univalence}.
Let family:=@DiagonalUniverseInstances.DiagonalUniverseInstances.chart@{reading_level} H.
Local Ltac input f:=let t:=type of f in lazymatch t with forall _:?X,_=>exact X end.
Context (T:ltac:(input family)).
Context (i:ltac:(input (family T))).
Context (d:ltac:(input (family T i))).
Let chart:=family T i d.
Let physical:=@DiagonalUniverseInstances.DiagonalUniverseInstances.physical@{reading_level} H T i d.
Let near:=@DiagonalUniverseInstances.DiagonalUniverseInstances.near@{reading_level} H T i d.
Let far:=@DiagonalUniverseInstances.DiagonalUniverseInstances.far@{reading_level} H T i d.
Local Opaque HexagonFlagNormalization.HexagonFlagNormalization.diagonal_flag_equator
 RotationTorsors.RotationTorsors.axes RotationTorsors.RotationTorsors.signs
 OctahedralOrbits.OctahedralOrbits.diagonals HexagonMonodromy.HexagonMonodromy.q
 CapEquator.CapEquator.equator_equiv
 SquareTriangleSectors.SquareTriangleSectors.normal_vertex
 HexagonSourceAtChart.HexagonSourceAtChart.north HexagonSourceAtChart.HexagonSourceAtChart.south
 CapComparisonVertex.CapComparisonVertex.on_polygon.
Let alignment:forall b:Bool,ltac:(let t:=type of (chart b) in exact t):=physical.
(* Expand the two cap presentations together, keeping their common geometric maps opaque. *)
Local Strategy expand [ExplicitDiagonalFamily.ExplicitDiagonalFamily.cap
 ExplicitDiagonalFamily.ExplicitDiagonalFamily.beta ExplicitDiagonalAnchor.ExplicitDiagonalAnchor.node
 HexagonMonodromy.HexagonMonodromy.L BAut.BAut_pr1 SignedExplicitDisks.SignedExplicitDisks.chart
 CapExplicitFlags.CapExplicitFlags.colored CapExplicitFlags.CapExplicitFlags.chart
 MarkedAntipode.MarkedAntipode.draw ColoredCaps.ColoredCaps.flag_point equiv_functor_join].
Local Opaque CapCellChart.CapCellChart.attach_chart CapExplicitFlags.CapExplicitFlags.reindex
 ColoredCaps.ColoredCaps.sorted_eq.
Local Ltac identify_reading bit formula :=
 let t:=type of formula in
 lazymatch t with ?l = ?r =>
   refine ((_:chart bit=l) @ (formula @ (_:r=alignment bit))); reflexivity
 end.
Let north_at_chart:chart true=alignment true.
Proof. identify_reading true near. Defined.
Let south_at_chart:chart false=alignment false.
Proof. identify_reading false far. Defined.
Definition both (b:Bool):chart b=physical b.
Proof. destruct b; [exact north_at_chart|exact south_at_chart]. Defined.
End Flag.
End DiagonalChartMarks.
