From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Coeq.
From HoTT.Homotopy Require Import Join.
Require Import FlagCells SignedFlags Hemisphere EquatorPolygon AxisCharts.
Require FlagNormalChart SquareFlagCompression CapPolygonSectors AngularCapLift IncidenceFans.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module SquareCapSectors.
Local Notation RR := FlagNormalChart.FlagNormalChart.R.base.
Local Notation axes := FlagNormalChart.FlagNormalChart.R.axes.
Local Notation signs := FlagNormalChart.FlagNormalChart.R.signs.
Local Notation diags := FlagNormalChart.FlagNormalChart.M.diagonals.
Local Notation sector := AngularSector.AngularSector.sector.
Section Flag.
Context `{Univalence}(T:RR)(i:axes T)(d:diags T)(b:Bool).
Local Notation V := (signs T i).
Local Notation L := (signs T).
Local Notation P := (signed_axis_presentation (axes T) L).
Local Notation F := (FlagNormalChart.FlagNormalChart.f Bool V).
Local Notation G := (FlagNormalChart.FlagNormalChart.g Bool V).
Local Notation small := (FlagNormalChart.FlagNormalChart.subdivision_join Bool V).
Local Notation j := (FlagNormalChart.FlagNormalChart.axis_flag_equator T i d).
Local Notation sub := (SquareFlagCompression.SquareFlagCompression.sub T i).
Local Notation node := (FlagNormalChart.FlagNormalChart.nodes T i d).
Local Notation dart := (FlagNormalChart.FlagNormalChart.edges T i d).
Local Notation p := (FlagNormalChart.FlagNormalChart.source_square T i d).
Local Notation q := (FlagNormalChart.FlagNormalChart.target_square T i d).
Local Notation m := (AngularCapLift.AngularCapLift.square_member (V:=V) b).
Local Notation l := (square_source L i).
Local Notation r := (square_target L i).
Local Definition start : sector F G small (joinl b).
Proof.
 refine (AngularSector.AngularSector.Build_sector _ _ _ _ _ _ _ m _ (AngularCapLift.AngularCapLift.square_ray b)
     (AngularCapLift.AngularCapLift.square_dart b)).
 intro x. apply IncidenceFans.IncidenceFans.member_prop.
Defined.
Local Opaque FlagNormalChart.FlagNormalChart.axis_flag_equator FlagNormalChart.FlagNormalChart.subdivision_join
 FlagNormalChart.FlagNormalChart.nodes FlagNormalChart.FlagNormalChart.edges.
Definition polygon : sector l r (j^-1 o sub) (joinl b).
Proof.
 refine (AngularSector.AngularSector.push F G l r dart node p q small
   (j^-1 o sub) _ (joinl b) start).
 intro x. exact (SquareFlagCompression.SquareFlagCompression.inverse_subdivision T i d _ @
                  SquareFlagCompression.SquareFlagCompression.on_labels T i d x).
Defined.

Context (hv:IsHSet(flag_vertex P)).
Definition raw := ltac:(
 let e := eval cbv beta zeta iota delta [SquareFlagCompression.SquareFlagCompression.sub axis_equator_subdivision] in sub in
 lazymatch e with context[@equiv_functor_coeq' _ _ ?l ?r _ _ _ _ ?es ?ns ?sp ?sq] =>
 lazymatch e with context[@filtered_polygon ?F ?I ?S ?B ?hi ?hs ?hl ?lab] =>
 exact (@CapPolygonSectors.CapPolygonSectors.from_polygon _ I S B hi hs hl hv lab
   (@AxisCharts.axis_edge _ I _ L i) _ _ _ l r es ns sp sq j^-1 (joinl b) polygon)
 end end).
Local Definition square_vertices := ltac:(
 let e := eval cbv beta zeta iota delta [SquareFlagCompression.SquareFlagCompression.sub axis_equator_subdivision] in sub in
 lazymatch e with context[@equiv_functor_coeq' _ _ _ _ _ _ _ _ _ ?ns _ _] => exact ns end).
Local Notation raw_node := (square_vertices oE node).
Local Notation bad := (inr (inl (negb b)):((Bool*V)+(Bool+V))%type).
Definition normal_criterion (x:_)(avoids:x<>(raw_node bad)) :
  AngularSector.AngularSector.member raw x.
Proof.
  revert avoids. pattern x. apply (equiv_ind raw_node). intros u h.
  exists (@exist _ (fun y=>square_vertices y=raw_node u) (node u) 1).
  exists (@exist _ (fun y=>node y=node u) u 1).
  destruct u as [[v w]|[v|w]]; try exact tt.
  change (b=v). destruct b,v; try reflexivity; contradiction (h 1).
Defined.
Definition excluded_geometry : (raw_node bad).1 =
  inr (inl (i;FlagNormalChart.FlagNormalChart.sides T i d (inl (negb b)))) :> flag_vertex P := 1.
Definition normal_by_geometry (x:_)(avoids:x.1<>(raw_node bad).1) :
 AngularSector.AngularSector.member raw x := normal_criterion x (fun p=>avoids (ap pr1 p)).
End Flag.
End SquareCapSectors.
