From HoTT Require Import Basics Types HSet Pointed Truncations.
From HoTT.Universes Require Import BAut.
Require Import FlagCells AxisCharts SignedFlags SignedAntipode ChartMonodromy EquatorPolygon EquatorSignChange.
Require CommonNormalVertices SharedSourceArc MarkedAntipode NormalizedPhysicalMove SquareSubdivisionAnchor PolarCharts.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module SquareCommonSource.
Local Notation R:=RotationTorsors.RotationTorsors.base.
Local Notation axes:=RotationTorsors.RotationTorsors.axes.
Local Notation signs:=RotationTorsors.RotationTorsors.signs.
Local Notation diags:=OctahedralOrbits.OctahedralOrbits.diagonals.
Local Notation z0:=FlagNormalChart.FlagNormalChart.sides.
Local Notation norm:=SquareTriangleSectors.SquareTriangleSectors.normal_vertex.
Local Notation dr:=MarkedAntipode.MarkedAntipode.draw@{Set Set}.
Section Flag.
Context `{Univalence}(T:R)(i:axes T)(d:diags T).
Local Existing Instance RotatingChart.are_axes.
Local Existing Instance RotatingChart.axes_decidable.
Let I:Set:=axes T.
Let L:I->Set:=signs T.
Let h:=OctahedralFrames.OctahedralFrames.sign_chart T.
Let D:=I->BAut@{Set _} Bool.
Let U:D->I->BAut@{Set _} Bool:=idmap.
Let b:D:=fun j=>two_signs (L j) (h j).
Let q:=ChartMonodromy.coordinate_loop b.
Let uq:=fun j=>apD10_path_forall b b (fun j=>switch_path(b j)) j.
Let Z:D->Set:=fun t=>EquatorSignChange.V i t.
Let under (t:D)(w:Z t):=(@EquatorPolygon.square_nodes _ I (RotatingChart.are_axes T) (RotatingChart.axes_decidable T)
 (fun j=>(t j).1) (fun j=>trunc_el_baut (t j)) i w).1.
Let z:Z b:=inr(z0 T i d(inl true)).
Let z':=transport Z q z.
Let P:=signed_axis_presentation I L.
Let read:=CommonNormalVertices.CommonNormalVertices.square_vertex T i.
Definition encoding (w:Z b):under b w=read w.
Proof. destruct w as [[j s]|f];reflexivity. Defined.
Definition north:under b z=norm T i d true:=encoding z @ CommonNormalVertices.CommonNormalVertices.square_positive T i d.
Definition south:under b z'=norm T i d false:=encoding z' @ CommonNormalVertices.CommonNormalVertices.square_negative T i d.
Definition finite_arc:=NormalizedPhysicalMove.NormalizedPhysicalMove.reindex U b q uq h Z under z north south.
Let sign_path:@paths (I->Set) L L:=sign_reversal_path I L h.
Let sphere0:=fun t:I->Set=>signed_axis_sphere@{Set Set Set Set Set} I t.
Let rev:=transport sphere0 sign_path.
Definition physical_arc:rev (dr L (norm T i d true))=dr L (norm T i d false):=
 NormalizedPhysicalMove.NormalizedPhysicalMove.common U b h finite_arc.
Let vertset:IsHSet(flag_vertex P):=PolarCharts.PolarCharts.vertex_set L
 (fun j=>trunc_el_baut(b j)).
Let step:rev (dr L (under b z))=dr L (under b z'):=ltac:(
 let a:=constr:(SquareSubdivisionAnchor.SquareSubdivisionAnchor.computation i (PolarCharts.PolarCharts.three T) L h z) in
 let t:=type of a in lazymatch t with @ap _ _ _ _ _ ?m @ _ = _=>exact m end).
Definition between:
 (ap rev (ap (dr L) north)^ @ step) @ ap (dr L) south=physical_arc:=
 NormalizedPhysicalMove.NormalizedPhysicalMove.between U b q uq h Z under z north south vertset finite_arc.
End Flag.
End SquareCommonSource.
