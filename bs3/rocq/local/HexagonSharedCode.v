From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Coeq.
From HoTT.Homotopy Require Import Join.
Require Import SignedFlags FlagCells DiagonalCharts EquatorPolygon.
Require HexagonCapSectors CapSectorCode SectorMap.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module HexagonSharedCode.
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
Local Notation code := SharedAngularCode.SharedAngularCode.code.
Local Notation valid := SharedAngularCode.SharedAngularCode.valid.
Local Notation tag := (IncidenceFans.IncidenceFans.color color face_sign).
Local Definition model : code src dst draw := fun z=>(tag z;1).
Local Definition data := SharedAngularCode.SharedAngularCode.along src dst draw (read o sub) (fun x=>(agree x)^) model.
Local Notation half t := (HexagonCapSectors.HexagonCapSectors.half T i d hs ad ident inc read agree t).
Local Definition mesh_ok (t:flag_triangle P):valid src dst (read o sub) data (n t) (half t).
Proof.
 unfold data,HexagonCapSectors.HexagonCapSectors.half. apply SharedAngularCode.SharedAngularCode.along_valid.
 intros z w. exists w. apply concat_p1.
Defined.
Context (hv:IsHSet(flag_vertex P)).
Local Notation raw t := (HexagonCapSectors.HexagonCapSectors.raw T i d hs ad ident inc read agree hv t).
Local Notation ns := (HexagonCapSectors.HexagonCapSectors.nodes T d).
Definition labels := ltac:(
 let e:=eval cbv beta iota zeta delta [diagonal_equator_subdivision] in sub in
 lazymatch e with context[@equiv_functor_coeq' _ _ ?l ?r _ _ _ _ ?es ?ns ?sp ?sq] =>
 lazymatch e with context[@filtered_polygon ?F ?I ?S ?B ?hi ?hset ?hl ?lab] =>
 lazymatch lab with @diagonal_color ?fe ?I ?S ?fi ?fs ?ih ?oh ?L ?side =>
 exact (@CapSectorCode.CapSectorCode.labels _ I S B hi hset hl hv lab
  (@diagonal_edge fe I S fi fs ih oh L side) _ _ V l r es ns sp sq read data) end end end).
Definition complete (t:flag_triangle P) : valid _ _ _ labels (n t) (raw t).
Proof. unfold labels,HexagonCapSectors.HexagonCapSectors.raw. apply CapSectorCode.CapSectorCode.covers,mesh_ok. Defined.
Definition on_labels (x:C+F):(labels (ns x)).1=tag x := ap (fun z=>(data z).1) (eissect ns x).
End Flag.
End HexagonSharedCode.
