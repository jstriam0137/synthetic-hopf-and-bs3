From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Coeq.
From HoTT.Spaces.Finite Require Import Finite.
From HoTT.Homotopy Require Import Join.
Require Import FlagCells SignedFlags AxisCharts DiagonalCharts.
Require HexagonFlagVertices HexagonTriangleSectors ThreeRayRim.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module DiagonalEquatorTags.
Section Flag.
Context `{Univalence} (T:RotationTorsors.RotationTorsors.base)(i:RotationTorsors.RotationTorsors.axes T)
 (d:OctahedralOrbits.OctahedralOrbits.diagonals T).
Local Notation L := (RotationTorsors.RotationTorsors.signs T).
Local Notation P := (signed_axis_presentation (RotationTorsors.RotationTorsors.axes T) L).
Local Notation D := (DiagonalCharts.RotatingDiagonal.poles T d).
Local Existing Instance DiagonalCharts.RotatingDiagonal.finite_axes.
Local Existing Instance DiagonalCharts.RotatingDiagonal.finite_poles.
Local Notation inh := (DiagonalCharts.RotatingDiagonal.axes_inhabited T).
Local Notation other := (DiagonalCharts.RotatingDiagonal.others_exist T).
Local Notation side := (DiagonalCharts.RotatingDiagonal.side_at T d).
Local Notation bit := (SquareTriangleSectors.SquareTriangleSectors.normal_bit T i d).
Local Notation ax := (axis_color L i).
Local Notation dg := (diagonal_color inh other L side).
Local Notation first := (CapFlagCarriers.CapFlagCarriers.axial_first i inh other L side bit).
Local Notation second := (CapFlagCarriers.CapFlagCarriers.diagonal_first i inh other L side bit).
Local Notation j := (HexagonFlagNormalization.HexagonFlagNormalization.flagged_equator T i d).
Local Notation hs := (HexagonTriangleSectors.HexagonTriangleSectors.hsign T d).
Local Notation ad := (HexagonCompression.HexagonCompression.axis_dec T).
Local Notation ident := (fun x=>HexagonCompression.HexagonCompression.corner_dec T d x (FlagHexagonJoin.FlagHexagonJoin.shared_corner T i d)).
Local Notation arc := (HexagonCompression.HexagonCompression.dart T i d).
Local Notation cmp := (HexagonCompressionPaths.HexagonCompressionPaths.inverse_subdivision T i d).
Context (hv:IsHSet(flag_vertex P)).
Local Notation code := (HexagonSharedCode.HexagonSharedCode.labels T i d hs ad ident arc j^-1 cmp hv).
Local Definition priority (v:ColoredCaps.ColoredCaps.zero dg):first v.1=second v.1.
Proof. unfold CapFlagCarriers.CapFlagCarriers.axial_first,CapFlagCarriers.CapFlagCarriers.diagonal_first.
 rewrite v.2. destruct (ax v.1) as [s|[]];reflexivity. Defined.
Definition tags (v:ColoredCaps.ColoredCaps.zero dg):first v.1=ThreeRayRim.ThreeRayRim.label (@inl (L i) D) (code v).1:=
 priority v @ (HexagonFlagVertices.HexagonFlagVertices.actual T i d hs ad ident arc j^-1 cmp hv v)^.
End Flag.
End DiagonalEquatorTags.
