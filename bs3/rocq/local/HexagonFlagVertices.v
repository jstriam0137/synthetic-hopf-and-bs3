From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Coeq.
From HoTT.Homotopy Require Import Join.
From HoTT.Spaces.Finite Require Import Finite.
Require Import SignedFlags FlagCells DiagonalCharts EquatorPolygon.
Require HexagonSharedCode CapFlagCarriers.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module HexagonFlagVertices.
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
Local Notation bit := (SquareTriangleSectors.SquareTriangleSectors.normal_bit T i d).
Local Notation physical := (CapFlagCarriers.CapFlagCarriers.diagonal_first i inh other L side bit).
Local Notation ns := (HexagonCapSectors.HexagonCapSectors.nodes T d).
Definition angular (z:Bool+V):Bool+(V+DiagonalCharts.RotatingDiagonal.poles T d) :=
 match z with inl k=>inl k | inr s=>inr(inl s) end.
Context (hv:IsHSet(flag_vertex P)).
Local Notation labels := (HexagonSharedCode.HexagonSharedCode.labels T i d hs ad ident inc read agree hv).
Definition actual (z:_):angular (labels z).1=physical z.1.
Proof.
 pattern z. apply (equiv_ind ns). intro x.
 refine (ap angular (HexagonSharedCode.HexagonSharedCode.on_labels T i d hs ad ident inc read agree hv x) @ _).
 unfold CapFlagCarriers.CapFlagCarriers.diagonal_first.
 rewrite (ns x).2. destruct x as [u|f]. 2:reflexivity.
 pose (dy:=@decidablepaths_finite _ _ (DiagonalCharts.RotatingDiagonal.finite_axes T)).
 change (angular (color u)= match @AxisCharts.edge_label _ dy L i u.1.1 u.1.2 with
  | inl s=>inr(inl s) | inr _=>inl(bit (inr(inl u.1))) end).
 unfold HexagonSectorCriterion.HexagonSectorCriterion.corner,AxisCharts.edge_label.
 destruct (@dec_paths _ ad u.1.1 i) as [p|p]; destruct (@dec_paths _ dy i u.1.1) as [q|q].
 - exact (ap inl (HexagonSectorCriterion.HexagonSectorCriterion.on_normal T i d ident u p)^).
 - contradiction (q p^).
 - contradiction (p q^).
 - apply (@ap (i<>u.1.1) (Bool+(V+DiagonalCharts.RotatingDiagonal.poles T d))%type
    (fun h=>inr(inl(u.1.2 (i;h))))),path_ishprop.
Defined.
End Flag.
End HexagonFlagVertices.
