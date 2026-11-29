From HoTT Require Import Basics Types HSet Truncations.
From HoTT.Universes Require Import BAut.
Require Import FlagCells AxisCharts SignedFlags SignedAntipode ChartMonodromy.
Require SmallHexagonAnchor SquareCommonSource NormalizedPhysicalMove MarkedAntipode CommonNormalVertices.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module HexagonSourceAtChart.
Module A:=SmallHexagonAnchor.SmallHexagonAnchor.
Module O:=A.O.
Module S:=SquareCommonSource.SquareCommonSource.
Module N:=NormalizedPhysicalMove.NormalizedPhysicalMove.
Module V:=CommonNormalVertices.CommonNormalVertices.
Module J:=FlagHexagonJoin.FlagHexagonJoin.
Section Flag.
Context `{Univalence}(T:O.R.base)(i:O.R.axes T)(d:O.M.diagonals T).
Let I:Set:=O.R.axes T.
Let geom:=A.computation T d.
Local Ltac parts k:=let alg:=eval cbv beta iota zeta delta [geom A.computation] in geom in
 lazymatch alg with @A.P.commutes ?u ?D ?I ?U ?S ?E ?f ?b ?q ?uq ?sq ?hc ?Z ?v ?a ?beta=>
 k D U b q uq hc Z v end.
Let D:=ltac:(parts ltac:(fun D U b q uq hc Z v=>exact D)).
Let U:=ltac:(parts ltac:(fun D U b q uq hc Z v=>exact U)).
Let b:=ltac:(parts ltac:(fun D U b q uq hc Z v=>exact b)).
Let q:=ltac:(parts ltac:(fun D U b q uq hc Z v=>exact q)).
Let uq:=ltac:(parts ltac:(fun D U b q uq hc Z v=>exact uq)).
Let hc:=ltac:(parts ltac:(fun D U b q uq hc Z v=>exact hc)).
Let Z:=ltac:(parts ltac:(fun D U b q uq hc Z v=>exact Z)).
Let sphere_point:=ltac:(parts ltac:(fun D U b q uq hc Z v=>exact v)).
Let underlying (t:D)(w:Z t):=ltac:(let h:=eval cbv beta zeta delta [sphere_point] in (sphere_point t w) in
 lazymatch h with ColoredCaps.ColoredCaps.flag_point _ ?x=>exact x end).
Local Opaque O.R.rotation_group O.R.axes O.R.signs A.K.q.
Let z:Z b.
Proof. refine (inl ((i;FlagNormal.FlagNormal.normal_sign T i d);_)).
 exact (FlagSharedNormal.FlagSharedNormal.normal_is_mixed T i d).
Defined.
Let z':=transport Z q z.
Let normal:=SquareTriangleSectors.SquareTriangleSectors.normal_vertex T i d.
Definition encoding (w:Z b):underlying b w=V.diagonal_vertex T d w.
Proof. destruct w as [[e h]|[f h]]; reflexivity. Defined.
Definition north:underlying b z=normal true:=encoding z @ V.diagonal_positive T i d.
Definition south:underlying b z'=normal false:=encoding z' @ V.diagonal_negative T i d.
Let L:I->Set:=O.R.signs T.
Let draw:=MarkedAntipode.MarkedAntipode.draw@{Set Set} L.
Let source:=fun s:I->Set=>signed_axis_sphere@{Set Set Set Set Set} I s.
Let rev:=transport source (sign_reversal_path I L hc).
Let step:=ltac:(let t:=type of (geom z) in lazymatch t with @ap _ _ _ _ _ ?m @ _ = _=>exact m end).
Let sv:=@PolarCharts.PolarCharts.vertex_set _ I (OctahedralOrbits.OctahedralOrbits.axes_set T) L (fun j=>trunc_el_baut(U b j)).
Definition between:
 (ap rev (ap draw north)^ @ step) @ ap draw south=S.physical_arc T i d:=
 N.between U b q uq hc Z underlying z north south sv (S.finite_arc T i d).
End Flag.
End HexagonSourceAtChart.
