From HoTT Require Import Basics Types Truncations HSet.
From HoTT.Colimits Require Import Coeq.
From HoTT.Spaces.Finite Require Import Finite.
Require Import FlagCells SignedFlags AxisCharts DiagonalCharts.
Require SignedAngularMeridians PhysicalCommonFaceRadii SortedChamberLabels OctahedralCellCharts SquareSpokeGraph.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module SquareRimMeridians.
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
Local Notation A:=(L i).
Local Notation D:=(DiagonalCharts.RotatingDiagonal.poles T d).
Local Notation hi:=(DiagonalCharts.RotatingDiagonal.finite_axes T).
Local Notation hd:=(DiagonalCharts.RotatingDiagonal.finite_poles T d).
Local Notation color:=(@CapFlagCarriers.CapFlagCarriers.axial_first _ I D hi hd i inh other L side bit).
Local Definition family (dec:DecidablePaths I):=forall (s:A)(x:
 ColoredCaps.ColoredCaps.zero (@axis_color I dec L i)+ColoredCaps.ColoredCaps.disk (@axis_color I dec L i) s),
 ThreeRayPolarRadius.ThreeRayPolarRadius.allowed (inl s) (color(ColoredCaps.ColoredCaps.erase (@axis_color I dec L i) s x)).
Definition allowed:family (RotatingChart.axes_decidable T):=
 transport family (path_ishprop _ _) (@SortedChamberLabels.SortedChamberLabels.axial _ I D hi hd i inh other L side bit).
Local Notation ok:=allowed.
Context (hv:IsHSet(flag_vertex P)).
Local Notation norm:=(SquareSpokeGraph.SquareSpokeGraph.normalize T i d hv).
Local Ltac shape use_group term:=
 let h:=eval cbv beta zeta iota delta [SquareSpokeGraph.SquareSpokeGraph.normalize FlagSpokeGraph.FlagSpokeGraph.normalize] in norm in
 lazymatch h with ?pref ?l ?r ?read ?c ?adj ?one ?hit=>
 lazymatch l with @ColoredCaps.ColoredCaps.vl _ _ ?lab =>
 lazymatch r with @ColoredCaps.ColoredCaps.vr _ _ _ ?edge =>
 let code:=eval cbv beta iota zeta delta [SquareSharedCode.SquareSharedCode.labels] in
   (SquareSharedCode.SquareSharedCode.labels T i d hv) in
 lazymatch code with @CapSectorCode.CapSectorCode.labels _ _ _ _ _ ?hs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _=>
 lazymatch use_group with true=>
 exact (term H _ _ _ _ L hs _ (DiagonalCharts.RotatingDiagonal.orientation_at_vertex T d i) (PhysicalCommonFaceRadii.PhysicalCommonFaceRadii.one T i d) hv
 (OctahedralCellCharts.OctahedralCellCharts.rank_graph T) lab edge (@axis_triangle I (RotatingChart.axes_decidable T) L i)
 _ (PhysicalFlagDrawing.PhysicalFlagDrawing.incident T i d) ok (fun v=>(c v).1)
 adj (fun v=>(SquareFlagVertices.SquareFlagVertices.actual T i d hv v)^) read norm)
 | false=> exact (term H _ _ _ _ L hs _ (DiagonalCharts.RotatingDiagonal.orientation_at_vertex T d i) (PhysicalCommonFaceRadii.PhysicalCommonFaceRadii.one T i d)
 lab edge (@axis_triangle I (RotatingChart.axes_decidable T) L i) _ (PhysicalFlagDrawing.PhysicalFlagDrawing.incident T i d) ok
 (fun v=>(c v).1) adj (fun v=>(SquareFlagVertices.SquareFlagVertices.actual T i d hv v)^) read norm) end end end end end.
Definition h:=ltac:(shape constr:(false) uconstr:(@SignedAngularMeridians.SignedAngularMeridians.axial_h)).
Definition m:=ltac:(shape constr:(true) uconstr:(@SignedAngularMeridians.SignedAngularMeridians.axial_m)).
Definition node:=ltac:(shape constr:(false) uconstr:(@SignedAngularMeridians.SignedAngularMeridians.axial_node)).
End Flag.
End SquareRimMeridians.
