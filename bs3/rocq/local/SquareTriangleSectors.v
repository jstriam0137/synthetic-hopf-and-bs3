From HoTT Require Import Basics Types Truncations HSet.
From HoTT.Spaces.Finite Require Import Finite.
Require Import FlagCells SignedFlags EquatorPolygon AxisCharts.
Require SquareCapSectors FlagSquareColors CapFlagCarriers ColoredSectorFaces.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module SquareTriangleSectors.
Local Notation RR := FlagNormalChart.FlagNormalChart.R.base.
Local Notation axes := FlagNormalChart.FlagNormalChart.R.axes.
Local Notation signs := FlagNormalChart.FlagNormalChart.R.signs.
Local Notation diags := FlagNormalChart.FlagNormalChart.M.diagonals.
Local Notation middle := CapFlagCarriers.CapFlagCarriers.middle.
Local Notation rank := CapFlagCarriers.CapFlagCarriers.rank_vertex.
Section Flag.
Context `{Univalence}(T:RR)(i:axes T)(d:diags T).
Local Notation L := (signs T).
Local Notation P := (signed_axis_presentation (axes T) L).
Local Notation sides := (FlagNormalChart.FlagNormalChart.sides T i d).
Local Definition eq_axis := @decidablepaths_finite _ _ (DiagonalCharts.RotatingDiagonal.finite_axes T).
Local Definition read (w:Bool+L i):Bool := match w with inl n=>n | inr _=>false end.
Definition normal_vertex (b:Bool):flag_vertex P := inr (inl (i;sides (inl b))).
Definition normal_bit (v:flag_vertex P) : Bool.
Proof.
 destruct v as [corner|[[k w]|face]]; [exact false| |exact false].
 destruct (@dec_paths _ eq_axis k i) as [p|no]; [|exact false].
 exact (read (sides^-1 (transport (fun k=>square_sides L k) p w))).
Defined.
Definition read_normal (b:Bool):normal_bit (normal_vertex b)=b.
Proof.
 unfold normal_vertex,normal_bit. destruct (@dec_paths _ eq_axis i i) as [p|n]; [|contradiction (n 1)].
 rewrite (@path_ishprop _ (@istrunc_paths _ (-1) (OctahedralOrbits.OctahedralOrbits.axes_set T) i i) p 1).
 exact (ap read (eissect sides (inl b))).
Defined.
Definition face_bit (t:flag_triangle P) := normal_bit (rank L t middle).
Definition avoids_opposite (t:flag_triangle P)(r:CapFlagCarriers.CapFlagCarriers.rank):
 rank L t r <> normal_vertex (negb (face_bit t)).
Proof.
 destruct r as [| |]; intro h; try discriminate h.
 assert (a:face_bit t=negb (face_bit t)) by exact (ap normal_bit h @ read_normal (negb (face_bit t))).
 destruct (face_bit t);discriminate a.
Defined.
Definition allows (hv:IsHSet (flag_vertex P))(t:flag_triangle P)(r:CapFlagCarriers.CapFlagCarriers.rank)
 (z:_)(h:z.1=rank L t r):
 AngularSector.AngularSector.member (SquareCapSectors.SquareCapSectors.raw T i d (face_bit t) hv) z.
Proof.
 apply SquareCapSectors.SquareCapSectors.normal_by_geometry. intro p.
 exact (avoids_opposite t r (h^ @ p)).
Defined.
Definition closed_face (hv:IsHSet(flag_vertex P))(t:flag_triangle P) := ltac:(
 let c:=constr:(SquareCapSectors.SquareCapSectors.raw T i d (face_bit t) hv) in
 let ty:=type of c in lazymatch ty with
 | @AngularSector.AngularSector.sector _ _ ?Y (@ColoredCaps.ColoredCaps.vl _ _ ?lab)
    (@ColoredCaps.ColoredCaps.vr _ _ _ ?es) ?curve ?n =>
   let dc:=lazymatch lab with @AxisCharts.axis_color _ ?a _ _ => a end in
   let faces:=constr:(@AxisCharts.axis_triangle _ dc L i) in
   let s:=constr:(ColoredCaps.ColoredCaps.flab P lab es faces t) in
   let f:=constr:(@exist _ (fun v=>ColoredCaps.ColoredCaps.flab P lab es faces v=s) t 1) in
   exact (ColoredSectorFaces.ColoredSectorFaces.agreement P lab es faces s f curve n c
     (allows hv t CapFlagCarriers.CapFlagCarriers.corner) (allows hv t middle)
     (allows hv t CapFlagCarriers.CapFlagCarriers.face))
 end).
End Flag.
End SquareTriangleSectors.
