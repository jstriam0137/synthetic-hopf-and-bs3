From HoTT Require Import Basics Types Truncations HSet.
From HoTT.Spaces.Finite Require Import Finite.
Require Import AxisCharts DiagonalCharts SignedFlags FlagCells.
Require NormalGraphPaths FlagSquareColors SquareTriangleSectors.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module FlagNormalGraphBeta.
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
Local Notation nvertex := (SquareTriangleSectors.SquareTriangleSectors.normal_vertex T i d).
Local Notation bit := (SquareTriangleSectors.SquareTriangleSectors.normal_bit T i d).
Local Notation inh := (DiagonalCharts.RotatingDiagonal.axes_inhabited T).
Local Notation other := (DiagonalCharts.RotatingDiagonal.others_exist T).
Local Notation side := (DiagonalCharts.RotatingDiagonal.side_at T d).
Local Notation col := (OctahedralCarriers.OctahedralCarriers.vertex i inh other L side bit).
Definition normal_color (b p:Bool):col (nvertex b) p=inl b.
Proof.
 assert (ax:axis_color L i (nvertex b)=inr tt).
 { change (AxisCharts.edge_label L i i (FlagNormalChart.FlagNormalChart.sides T i d (inl b))=inr tt). unfold AxisCharts.edge_label.
   destruct (dec (i=i)) as [e|no]; [reflexivity|contradiction (no 1)]. }
 assert (dg:diagonal_color inh other L side (nvertex b)=inr tt) by exact (FlagSquareColors.FlagSquareColors.mixed_side T i d b).
 destruct p; cbn [OctahedralCarriers.OctahedralCarriers.vertex]; 
 unfold CapFlagCarriers.CapFlagCarriers.axial_first, CapFlagCarriers.CapFlagCarriers.diagonal_first;
 rewrite ax,dg; exact (ap inl (SquareTriangleSectors.SquareTriangleSectors.read_normal T i d b)).
Defined.
Local Definition inhabited (j:axes T):merely(L j).
Proof. pose proof (OctahedralFrames.OctahedralFrames.sign_chart T j) as chart. strip_truncations. exact (tr (chart^-1 true)). Defined.
Local Definition hset:IsHSet (L i).
Proof. pose proof (OctahedralFrames.OctahedralFrames.sign_chart T i) as chart. strip_truncations.
 exact (istrunc_equiv_istrunc Bool chart^-1). Defined.
Definition vertex_beta (b:Bool) :=
 NormalGraphPaths.NormalGraphPaths.at_normal i inh other L inhabited hset side bit (nvertex b) b
    (normal_color b true) (normal_color b false).
End Flag.
End FlagNormalGraphBeta.
