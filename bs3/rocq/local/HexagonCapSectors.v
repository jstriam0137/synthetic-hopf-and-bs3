From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Coeq.
From HoTT.Homotopy Require Import Join.
Require Import SignedFlags FlagCells DiagonalCharts EquatorPolygon.
Require HexagonSectorCriterion CapPolygonSectors SectorMap.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module HexagonCapSectors.
Local Notation Rb := FlagNormalChart.FlagNormalChart.R.base.
Local Notation axes := FlagNormalChart.FlagNormalChart.R.axes.
Local Notation signs := FlagNormalChart.FlagNormalChart.R.signs.
Local Notation diags := FlagNormalChart.FlagNormalChart.M.diagonals.
Local Notation sector := AngularSector.AngularSector.sector.
Section Flag.
Context `{Univalence}(T:Rb)(i:axes T)(d:diags T).
Local Notation L := (signs T).
Local Notation V := (L i).
Local Notation P := (signed_axis_presentation (axes T) L).
Local Existing Instance DiagonalCharts.RotatingDiagonal.finite_axes.
Local Existing Instance DiagonalCharts.RotatingDiagonal.finite_poles.
Context (hs:forall j,IsHSet(L j)).
Local Notation inh := (DiagonalCharts.RotatingDiagonal.axes_inhabited T).
Local Notation other := (DiagonalCharts.RotatingDiagonal.others_exist T).
Local Notation side := (DiagonalCharts.RotatingDiagonal.side_at T d).
Local Notation C := (hex_corners other L side).
Local Notation F := (hex_sides inh L side).
Local Notation D := (hex_flags inh other L side).
Local Notation src := (hex_source inh other L side).
Local Notation dst := (hex_target inh other L side).
Local Notation sub := (@diagonal_equator_subdivision _ _ _ _ _ inh other L hs side).
Local Notation polygon := (DiagonalCharts.RotatingDiagonal.equatorial_polygon T d).
Local Notation pos := (FlagSquareColors.FlagSquareColors.positive_corner T i d).
Context (ad:DecidablePaths (axes T))(ident:forall z:C,Decidable(z=pos)).
Local Notation color := (HexagonSectorCriterion.HexagonSectorCriterion.corner T i d ad ident).
Local Definition left (e:D):C := ((snd e.1;fun j=>fst e.1 j.1);fst e.2).
Local Definition right (e:D):F := (fst e.1;snd e.2).
Local Definition face_sign (z:F):V := z.1 i.
Context (inc:forall e,IncidenceFans.IncidenceFans.incident (color (left e)) (face_sign (right e))).
Local Notation draw := (IncidenceFans.IncidenceFans.compress left right color face_sign inc).
Context (read:polygon->Join Bool V)(agree:read o sub == draw).
Local Notation n t := (SquareTriangleSectors.SquareTriangleSectors.face_bit T i d t).
Local Definition half (t:flag_triangle P):sector src dst (read o sub) (joinl (n t)).
Proof.
 refine (SectorMap.along src dst (fun x=>(agree x)^) _).
 simple refine (AngularSector.AngularSector.Build_sector _ _ _ _ _ draw _
   (fun x=>IncidenceFans.IncidenceFans.member (n t) (IncidenceFans.IncidenceFans.color color face_sign x)) _
   (AngularCapLift.AngularCapLift.hexagon_ray left right color face_sign inc (n t))
   (AngularCapLift.AngularCapLift.hexagon_dart left right color face_sign inc (n t))).
 intro z. apply IncidenceFans.IncidenceFans.member_prop.
Defined.
Context (hv:IsHSet(flag_vertex P)).
Definition raw (t:flag_triangle P) := ltac:(
 let e:=eval cbv beta iota zeta delta [diagonal_equator_subdivision] in sub in
 lazymatch e with context[@equiv_functor_coeq' _ _ ?l ?r _ _ _ _ ?es ?ns ?sp ?sq] =>
 lazymatch e with context[@filtered_polygon ?F ?I ?S ?B ?hi ?hs ?hl ?lab] =>
 lazymatch lab with @diagonal_color ?fe ?I ?S ?fi ?fs ?ih ?oh ?L ?side =>
 exact (@CapPolygonSectors.CapPolygonSectors.from_polygon _ I S B hi hs hl hv lab
   (@diagonal_edge fe I S fi fs ih oh L side) _ _ _ l r es ns sp sq read (joinl(n t)) (half t))
 end end end).
Local Definition nodes := ltac:(
 let e:=eval cbv beta iota zeta delta [diagonal_equator_subdivision] in sub in
 lazymatch e with context[@equiv_functor_coeq' _ _ _ _ _ _ _ _ _ ?ns _ _] =>exact ns end).
Definition allows (t:flag_triangle P)(k:CapFlagCarriers.CapFlagCarriers.rank)(z:_)
 (p:z.1=CapFlagCarriers.CapFlagCarriers.rank_vertex L t k) : AngularSector.AngularSector.member (raw t) z.
Proof.
 revert p. pattern z. apply (equiv_ind nodes). intros u h.
 exists (@exist _ (fun x=>nodes x=nodes u) u 1).
 destruct u as [x|y]. 2:exact tt.
 exact (HexagonSectorCriterion.HexagonSectorCriterion.allows T i d ad ident t k x h).
Defined.
Definition closed_face (t:flag_triangle P) := ltac:(
 let c:=constr:(raw t) in let ty:=type of c in lazymatch ty with
 | @AngularSector.AngularSector.sector _ _ ?Y (@ColoredCaps.ColoredCaps.vl _ _ ?lab)
   (@ColoredCaps.ColoredCaps.vr _ _ _ ?es) ?curve ?n =>
 lazymatch lab with @diagonal_color ?fe ?I ?S ?fi ?fs ?ih ?oh ?L ?side =>
 let faces:=constr:(@diagonal_triangle fe I S fi fs ih oh L side) in
 let s:=constr:(ColoredCaps.ColoredCaps.flab P lab es faces t) in
 let f:=constr:(@exist _ (fun v=>ColoredCaps.ColoredCaps.flab P lab es faces v=s) t 1) in
 exact (ColoredSectorFaces.ColoredSectorFaces.agreement P lab es faces s f curve n c
  (allows t CapFlagCarriers.CapFlagCarriers.corner) (allows t CapFlagCarriers.CapFlagCarriers.middle)
  (allows t CapFlagCarriers.CapFlagCarriers.face)) end end).
End Flag.
End HexagonCapSectors.
