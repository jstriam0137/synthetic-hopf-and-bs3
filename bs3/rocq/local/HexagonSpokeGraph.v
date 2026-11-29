From HoTT Require Import Basics Types Truncations HSet.
From HoTT.Spaces.Finite Require Import Finite.
Require Import FlagCells SignedFlags Hemisphere AxisCharts DiagonalCharts.
Require HexagonFlagVertices HexagonTriangleSectors FlagNormalGraphBeta FlagSpokeGraph.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module HexagonSpokeGraph.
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
Local Notation limit := xi.
Local Notation j := (HexagonFlagNormalization.HexagonFlagNormalization.flagged_equator T i d).
Local Notation hs := (HexagonTriangleSectors.HexagonTriangleSectors.hsign T d).
Local Notation ad := (HexagonCompression.HexagonCompression.axis_dec T).
Local Notation identify := (fun x=>HexagonCompression.HexagonCompression.corner_dec T d x (FlagHexagonJoin.FlagHexagonJoin.shared_corner T i d)).
Local Notation arc := (HexagonCompression.HexagonCompression.dart T i d).
Local Notation compare := (HexagonCompressionPaths.HexagonCompressionPaths.inverse_subdivision T i d).
Local Opaque HexagonFlagNormalization.HexagonFlagNormalization.flagged_equator HexagonCompression.HexagonCompression.corner_dec HexagonCompression.HexagonCompression.axis_dec.
Context (hv:IsHSet(flag_vertex P)).
Local Notation code := (HexagonSharedCode.HexagonSharedCode.labels T i d hs ad identify arc j^-1 compare hv).
Local Notation rank := (CapFlagCarriers.CapFlagCarriers.rank_vertex L).
Local Notation angular := (HexagonFlagVertices.HexagonFlagVertices.angular T i d).
Local Notation bounded := FlagSpokeGraph.FlagSpokeGraph.bounded.
Local Notation bound := FlagIncidenceSupports.FlagIncidenceSupports.bound.
Local Definition change (t:flag_triangle P)(z:Bool+V):
 bound (n t) (xi t) (xd t) (angular z) -> bounded (n t) (limit t) z.
Proof. destruct z;exact idmap. Defined.
Definition values (t:flag_triangle P)(k:CapFlagCarriers.CapFlagCarriers.rank)(z:_)(h:z.1=rank t k):
 bounded (n t) (limit t) (code z).1.
Proof.
 apply change. refine (transport (bound (n t) (xi t) (xd t)) _ (snd
     (CapFlagCarriers.CapFlagCarriers.triangle_labels i inh other L side bit t k))).
 exact (ap (CapFlagCarriers.CapFlagCarriers.diagonal_first i inh other L side bit) h^
   @ (HexagonFlagVertices.HexagonFlagVertices.actual T i d hs ad identify arc j^-1 compare hv z)^).
Defined.
Definition normalize := ltac:(
 let ty:=type of code in lazymatch ty with
 | @SharedAngularCode.SharedAngularCode.code ?V0 ?E0 _ ?l ?r ?read =>
 let sign:=constr:(FlagNormalGraphBeta.FlagNormalGraphBeta.inhabited T) in
 let cover:=constr:(OctahedralCarriers.OctahedralCarriers.in_triangle inh other L sign) in
 let hslot:=constr:(FlagNormalGraphBeta.FlagNormalGraphBeta.hset T i) in
 let group:=constr:(FlagSpokeGraph.FlagSpokeGraph.groupoid (OctahedralFrames.OctahedralFrames.sign_chart T i)) in
 exact (FlagSpokeGraph.FlagSpokeGraph.normalize L hslot l r (@pr1 _ _) (@pr1 _ _) (fun _=>1) (fun _=>1) cover
   read code n limit (fun t=>HexagonCapSectors.HexagonCapSectors.raw T i d hs ad identify arc j^-1 compare hv t)
   (fun t=>HexagonSharedCode.HexagonSharedCode.complete T i d hs ad identify arc j^-1 compare hv t) values
   (HexagonCapSectors.HexagonCapSectors.allows T i d hs ad identify arc j^-1 compare hv) group)
 end).
End Flag.
End HexagonSpokeGraph.
