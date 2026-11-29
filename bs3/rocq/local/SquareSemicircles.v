From HoTT Require Import Basics Types HSet Truncations Colimits.Coeq.
From HoTT.Universes Require Import BAut.
Require Import ChartMonodromy EquatorSignChange EquatorPermutations EquatorPolygon
  PolygonFamily PolygonAdvance PolygonSemicircles.
Require AxisPolygonPeriod AxisPolygonOrientation AxisCharts.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module SquareSemicircles.
Module A := AxisPolygonOrientation.AxisPolygonOrientation.
Module N := AxisPolygonPeriod.AxisPolygonPeriod.
Module R := A.R.
Module W := EquatorPermutations.W.
Section Square.
Context `{Univalence} (T:R.base)(i:R.axes T).
Local Notation I := (R.axes T).
Local Instance axes_set : IsHSet I := AxisCharts.RotatingChart.are_axes T.
Local Instance axes_decidable : DecidablePaths I := AxisCharts.RotatingChart.axes_decidable T.
Local Definition L (z:I->BAut Bool)(j:I) : Type := z j.
Local Definition corners (z:I->BAut Bool) := square_corners (L z) i.
Local Definition sides (z:I->BAut Bool) := square_sides (L z) i.
Local Definition flags (z:I->BAut Bool) := square_flags (L z) i.
Local Definition v (z:I->BAut Bool)(d:flags z) : corners z := (snd d;fst d (snd d)).
Local Definition e (z:I->BAut Bool) : flags z->sides z := fst.
Local Definition labels (j:I) := two_signs (R.signs T j) (W.sign_chart T j).
Local Definition q := ChartMonodromy.coordinate_loop labels.
Local Instance sign_set (j:I) : IsHSet (R.signs T j) := trunc_el_baut (labels j).
Definition graph := polygon_incidence_graph (v labels) (e labels).
Definition reversal : graph->graph := family_relabel corners sides flags v e labels q.
Local Definition unique (a b:flags labels) : v labels a=v labels b -> e labels a=e labels b -> a=b.
Proof. intros u w. apply path_prod; [exact w|exact (ap pr1 u)]. Defined.

Context (s:R.signs T i).
Local Notation outgoing := (A.square_outgoing T i s).
Local Notation c := (outgoing_corner (v labels) (e labels) (A.flag_bit T i s) (A.positive T i s) (A.negative T i s)).
Local Notation m := (outgoing_side (v labels) (e labels) (A.flag_bit T i s) (A.positive T i s) (A.negative T i s)).
Local Notation n := (polygon_next (v labels) (e labels) outgoing).
Local Definition half (x:corners labels + sides labels) :
  iterate n 4 x = transport (fun z=> (corners z + sides z)%type) q x :=
  (same_iteration _ _ (N.node_is_incidence T i s) 4 x)^ @ N.square_node_half T i s x
    @ (EquatorPermutations.square_node_transport T i x)^.
Definition opposite := family_opposite corners sides flags v e labels q unique outgoing c m 4 half.
Definition opposite_node (x:corners labels + sides labels) :
  opposite (coeq x)=ap coeq (half x).
Proof. exact (family_opposite_node corners sides flags v e labels q unique outgoing c m 4 half x
 @ concat_1p _). Defined.
Definition signed_walk (x:graph) : x=reversal x :=
  polygon_signed_walk n 4 (A.square_directed T i s) reversal opposite x.
End Square.
End SquareSemicircles.
