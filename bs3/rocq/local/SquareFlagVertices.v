From HoTT Require Import Basics Types Truncations.
From HoTT.Homotopy Require Import Join.
From HoTT.Spaces.Finite Require Import Finite.
Require Import FlagCells SignedFlags Hemisphere AxisCharts DiagonalCharts EquatorPolygon.
Require SquareSharedCode SquareTriangleSectors CapFlagCarriers.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module SquareFlagVertices.
Local Notation Rb := FlagNormalChart.FlagNormalChart.R.base.
Local Notation axes := FlagNormalChart.FlagNormalChart.R.axes.
Local Notation signs := FlagNormalChart.FlagNormalChart.R.signs.
Local Notation diags := FlagNormalChart.FlagNormalChart.M.diagonals.
Local Existing Instance DiagonalCharts.RotatingDiagonal.finite_axes.
Local Existing Instance DiagonalCharts.RotatingDiagonal.finite_poles.
Section Flag.
Context `{Univalence}(T:Rb)(i:axes T)(d:diags T).
Local Notation L := (signs T).
Local Notation P := (signed_axis_presentation (axes T) L).
Local Notation V := (L i).
Local Notation D := (DiagonalCharts.RotatingDiagonal.poles T d).
Local Notation label := (axis_color L i).
Local Notation observer := (DiagonalCharts.RotatingDiagonal.side_at T d).
Local Notation inh := (DiagonalCharts.RotatingDiagonal.axes_inhabited T).
Local Notation other := (DiagonalCharts.RotatingDiagonal.others_exist T).
Local Notation diagonal := (diagonal_color inh other L observer).
Local Notation poles := (DiagonalCharts.RotatingDiagonal.orientation_at_vertex T d i).
Local Notation bit := (SquareTriangleSectors.SquareTriangleSectors.normal_bit T i d).
Local Notation physical := (CapFlagCarriers.CapFlagCarriers.axial_first i inh other L observer bit).
Local Notation vertices := (SquareCapSectors.SquareCapSectors.square_vertices T i).
Local Notation nodes := (FlagNormalChart.FlagNormalChart.nodes T i d).
Local Notation indx := (vertices oE nodes).
Local Notation ax x := ((indx x).2).
Local Notation sidedata := (FlagNormalChart.FlagNormalChart.sides T i d).
Definition angular (z:Bool+V):Bool+(V+D) :=
 match z with inl n=>inl n | inr v=>inr(inr(poles v)) end.
Context (hv:IsHSet(flag_vertex P)).
Local Notation tags := (SquareSharedCode.SquareSharedCode.labels T i d hv).
Local Definition same_dec {I:Type}(L:I->Type)(j:I)(a b:DecidablePaths I)(x:flag_vertex(signed_axis_presentation I L)):
 @axis_color I a L j x=@axis_color I b L j x := ap (fun h=>@axis_color I h L j x) (path_ishprop a b).
Definition actual (v:_):angular (tags v).1=physical v.1.
Proof.
 pattern v. apply (equiv_ind indx). intro x.
 refine (ap angular (SquareSharedCode.SquareSharedCode.on_labels T i d hv x) @ _).
 unfold CapFlagCarriers.CapFlagCarriers.axial_first.
 assert (mx:label (indx x).1=inr tt) by exact (same_dec L i _ _ _ @ ax x). rewrite mx.
 destruct x as [[n s]|[n|s]].
 - assert (p:diagonal (indx (inl (n,s))).1=inl(poles s)).
   { exact (ap inl (FlagSquareColors.FlagSquareColors.corner_color T i d n s)). }
   rewrite p. reflexivity.
 - assert (p:diagonal (indx (inr(inl n))).1=inr tt) by exact (FlagSquareColors.FlagSquareColors.mixed_side T i d n).
   rewrite p. exact (ap inl (SquareTriangleSectors.SquareTriangleSectors.read_normal T i d n)^).
 - assert (p:diagonal (indx (inr(inr s))).1=inl(poles s)) by exact (FlagSquareColors.FlagSquareColors.constant_side T i d s).
   rewrite p. reflexivity.
Defined.
End Flag.
End SquareFlagVertices.
