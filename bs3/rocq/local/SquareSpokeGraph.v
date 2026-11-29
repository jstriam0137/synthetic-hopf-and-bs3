From HoTT Require Import Basics Types Truncations HSet.
From HoTT.Spaces.Finite Require Import Finite.
Require Import FlagCells SignedFlags Hemisphere AxisCharts DiagonalCharts.
Require SquareFlagVertices FlagNormalGraphBeta FlagSpokeGraph.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module SquareSpokeGraph.
Section Flag.
Context `{Univalence}(T:RotationTorsors.RotationTorsors.base)(i:RotationTorsors.RotationTorsors.axes T)
 (d:OctahedralOrbits.OctahedralOrbits.diagonals T).
Local Notation L := (RotationTorsors.RotationTorsors.signs T).
Local Notation V := (L i).
Local Notation P := (signed_axis_presentation (RotationTorsors.RotationTorsors.axes T) L).
Local Existing Instance DiagonalCharts.RotatingDiagonal.finite_axes.
Local Existing Instance DiagonalCharts.RotatingDiagonal.finite_poles.
Local Notation inh := (DiagonalCharts.RotatingDiagonal.axes_inhabited T).
Local Notation other := (DiagonalCharts.RotatingDiagonal.others_exist T).
Local Notation side := (DiagonalCharts.RotatingDiagonal.side_at T d).
Local Notation pole := (DiagonalCharts.RotatingDiagonal.orientation_at_vertex T d i).
Local Notation bit := (SquareTriangleSectors.SquareTriangleSectors.normal_bit T i d).
Local Notation n := (SquareTriangleSectors.SquareTriangleSectors.face_bit T i d).
Local Notation xi := (CapFlagCarriers.CapFlagCarriers.which_i i L).
Local Notation xd := (CapFlagCarriers.CapFlagCarriers.which_d L side).
Local Notation limit := (fun t=>pole^-1(xd t)).
Context (hv:IsHSet(flag_vertex P)).
Local Notation code := (SquareSharedCode.SquareSharedCode.labels T i d hv).
Local Notation rank := (CapFlagCarriers.CapFlagCarriers.rank_vertex L).
Local Notation angular := (SquareFlagVertices.SquareFlagVertices.angular T i d).
Local Notation bounded := FlagSpokeGraph.FlagSpokeGraph.bounded.
Local Notation bound := FlagIncidenceSupports.FlagIncidenceSupports.bound.
Local Definition change (t:flag_triangle P)(z:Bool+V):
 bound (n t) (xi t) (xd t) (angular z) -> bounded (n t) (limit t) z.
Proof. destruct z as [k|s]; [exact idmap|]. intro h. exact ((eissect pole s)^ @ ap pole^-1 h). Defined.
Definition values (t:flag_triangle P)(k:CapFlagCarriers.CapFlagCarriers.rank)(z:_)(h:z.1=rank t k):
 bounded (n t) (limit t) (code z).1.
Proof.
 apply change. refine (transport (bound (n t) (xi t) (xd t)) _ (fst
     (CapFlagCarriers.CapFlagCarriers.triangle_labels i inh other L side bit t k))).
 exact (ap (CapFlagCarriers.CapFlagCarriers.axial_first i inh other L side bit) h^
   @ (SquareFlagVertices.SquareFlagVertices.actual T i d hv z)^).
Defined.
Definition normalize := ltac:(
 let w:=eval cbv beta zeta iota delta [SquareSharedCode.SquareSharedCode.labels] in code in
 let ty:=type of code in lazymatch ty with
 | @SharedAngularCode.SharedAngularCode.code ?V0 ?E0 _ ?l ?r ?read =>
 let sign:=constr:(FlagNormalGraphBeta.FlagNormalGraphBeta.inhabited T) in
 let cover:=constr:(OctahedralCarriers.OctahedralCarriers.in_triangle inh other L sign) in
 let hs:=constr:(FlagNormalGraphBeta.FlagNormalGraphBeta.hset T i) in
 let group:=constr:(FlagSpokeGraph.FlagSpokeGraph.groupoid (OctahedralFrames.OctahedralFrames.sign_chart T i)) in
 exact (FlagSpokeGraph.FlagSpokeGraph.normalize L hs l r (@pr1 _ _) (@pr1 _ _) (fun _=>1) (fun _=>1) cover
   read code n limit (fun t=>SquareCapSectors.SquareCapSectors.raw T i d (n t) hv)
   (fun t=>SquareSharedCode.SquareSharedCode.complete T i d hv (n t)) values
   (SquareTriangleSectors.SquareTriangleSectors.allows T i d hv) group)
 end).
End Flag.
End SquareSpokeGraph.
