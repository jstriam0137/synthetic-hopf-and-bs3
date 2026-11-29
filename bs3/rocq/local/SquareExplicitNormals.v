From HoTT Require Import Basics Types HSet Truncations.
From HoTT.Colimits Require Import GraphQuotient.
From HoTT.Homotopy Require Import Join.
Require Import SignedFlags AxisCharts EquatorPolygon.
Require ExplicitSquareAnchor SquareCommonSource ExplicitVertexCoordinates.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module SquareExplicitNormals.
Module V:=ExplicitVertexCoordinates.ExplicitVertexCoordinates.
Local Notation Fcap:=ExplicitSquareFamily.ExplicitSquareFamily.cap.
Local Notation labels:=SquareSemicircles.SquareSemicircles.labels.
Local Notation j0:=FlagNormalChart.FlagNormalChart.axis_flag_equator.
Section Flag.
Context `{Univalence}(T:RotationTorsors.RotationTorsors.base)(i:RotationTorsors.RotationTorsors.axes T)
 (d:OctahedralOrbits.OctahedralOrbits.diagonals T).
Local Notation I:=(RotationTorsors.RotationTorsors.axes T).
Local Notation L:=(RotationTorsors.RotationTorsors.signs T).
Local Notation code b:=(FlagNormalChart.FlagNormalChart.nodes T i d (inr(inl b))).
Local Notation normal:=(SquareTriangleSectors.SquareTriangleSectors.normal_vertex T i d).
Local Notation j:=(j0 T i d).
Let v (b:Bool):=ExplicitSquareAnchor.ExplicitSquareAnchor.node T i (labels T) (code b).
Let located (b:Bool):(v b).1=normal b:=SquareCommonSource.SquareCommonSource.encoding T i (code b).
Let angle (b:Bool):gq(v b)=j(joinl b):=1.
Let chart:=Fcap T i (labels T).
Local Ltac specialize_chart f:=
 let raw:=eval cbv beta iota zeta delta [chart Fcap] in chart in
 lazymatch raw with @equiv_compose' _ _ _ _ (@CapExplicitFlags.CapExplicitFlags.colored ?u ?s ?hs ?P ?hv ?lab ?ed ?face _) =>
 exact (f u I s (L i) hs L hv lab ed face j v normal located angle) end.
Definition marked:=ltac:(specialize_chart constr:(@V.marked)).
Definition cell:=ltac:(specialize_chart constr:(@V.cell)).
Definition cell_coordinates:=ltac:(specialize_chart constr:(@V.cell_coordinates)).
Definition ray:=ltac:(specialize_chart constr:(@V.physical_ray)).
Definition on_marks:=ltac:(specialize_chart constr:(@V.on_marks)).
End Flag.
End SquareExplicitNormals.
