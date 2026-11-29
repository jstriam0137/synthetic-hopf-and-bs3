From HoTT Require Import Basics Types Truncations HSet.
From HoTT.Colimits Require Import Coeq.
From HoTT.Spaces.Finite Require Import Finite.
Require Import FlagCells SignedFlags AxisCharts DiagonalCharts.
Require SignedAngularMeridians PhysicalCommonFaceRadii SortedChamberLabels OctahedralCellCharts HexagonSpokeGraph DiagonalEquatorTags.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CoherentHexagonRim.
Section Flag.
Context `{Univalence}(T:RotationTorsors.RotationTorsors.base)(i:RotationTorsors.RotationTorsors.axes T)
 (d:OctahedralOrbits.OctahedralOrbits.diagonals T).
Local Notation L:=(RotationTorsors.RotationTorsors.signs T).
Local Notation P:=(signed_axis_presentation (RotationTorsors.RotationTorsors.axes T) L).
Local Existing Instance DiagonalCharts.RotatingDiagonal.finite_axes.
Local Existing Instance DiagonalCharts.RotatingDiagonal.finite_poles.
Local Notation inh:=(DiagonalCharts.RotatingDiagonal.axes_inhabited T).
Local Notation other:=(DiagonalCharts.RotatingDiagonal.others_exist T).
Local Notation side:=(DiagonalCharts.RotatingDiagonal.side_at T d).
Local Notation bit:=(SquareTriangleSectors.SquareTriangleSectors.normal_bit T i d).
Local Notation I:=(RotationTorsors.RotationTorsors.axes T).
Local Notation D:=(DiagonalCharts.RotatingDiagonal.poles T d).
Local Notation hi:=(DiagonalCharts.RotatingDiagonal.finite_axes T).
Local Notation hd:=(DiagonalCharts.RotatingDiagonal.finite_poles T d).
Definition allowed:=@SortedChamberLabels.SortedChamberLabels.diagonal _ I D hi hd i inh other L side bit.
Local Notation ok:=allowed.
Context (hv:IsHSet(flag_vertex P)).
Local Notation norm:=(HexagonSpokeGraph.HexagonSpokeGraph.normalize T i d hv).
Local Ltac shape use_group term:=
 let h:=eval cbv beta zeta iota delta [HexagonSpokeGraph.HexagonSpokeGraph.normalize FlagSpokeGraph.FlagSpokeGraph.normalize] in norm in
 lazymatch h with ?pref ?l ?r ?read ?c ?adj ?one ?hit=>
 lazymatch l with @ColoredCaps.ColoredCaps.vl _ _ ?lab =>
 lazymatch r with @ColoredCaps.ColoredCaps.vr _ _ _ ?edge =>
 lazymatch read with context[@CapEquator.CapEquator.equator_equiv _ _ _ _ ?hs _ _ _]=>
 idtac "using the set witness of the cap read"; lazymatch use_group with true=>
 exact (term H _ _ _ L _ hs (PhysicalCommonFaceRadii.PhysicalCommonFaceRadii.one T i d) hv
 (OctahedralCellCharts.OctahedralCellCharts.rank_graph T) lab edge (diagonal_triangle inh other L side)
 _ (PhysicalFlagDrawing.PhysicalFlagDrawing.incident T i d) ok (fun v=>(c v).1)
 adj (DiagonalEquatorTags.DiagonalEquatorTags.tags T i d hv) read norm)
 | false=> exact (term H _ _ _ L _ hs (PhysicalCommonFaceRadii.PhysicalCommonFaceRadii.one T i d)
 lab edge (diagonal_triangle inh other L side) _ (PhysicalFlagDrawing.PhysicalFlagDrawing.incident T i d) ok
 (fun v=>(c v).1) adj (DiagonalEquatorTags.DiagonalEquatorTags.tags T i d hv) read norm) end end end end end.
Definition h:=ltac:(shape constr:(false) uconstr:(@SignedAngularMeridians.SignedAngularMeridians.diagonal_h)).
Definition m:=ltac:(shape constr:(true) uconstr:(@SignedAngularMeridians.SignedAngularMeridians.diagonal_m)).
Definition node:=ltac:(shape constr:(false) uconstr:(@SignedAngularMeridians.SignedAngularMeridians.diagonal_node)).
End Flag.
End CoherentHexagonRim.
