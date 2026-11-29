From HoTT Require Import Basics Types Truncations HSet.
From HoTT.Colimits Require Import Coeq GraphQuotient.
From HoTT.Universes Require Import BAut.
From HoTT.Homotopy Require Import Join.
Require Import Hemisphere SignedFlags AxisCharts ChartMonodromy.
Require EquatorSignChange EquatorPolygon SubdivisionNodeTransport EquivariantCaps CapEquatorBeta PolarCapAnchor.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module SquareSubdivisionAnchor.
Module C:=EquivariantCaps.EquivariantCaps.
Module B:=CapEquatorBeta.CapEquatorBeta.
Module P:=PolarCapAnchor.PolarCapAnchor.
Section Coordinate.
Context `{Univalence}{I:Set}`{IsHSet I,DecidablePaths I}(i:I)(three:merely(SignedFlags.Axis<~>I)).
Let D:=I->BAut@{Set _} Bool.
Let U:=fun z:D=>z.
Let S:=fun z:D=>z i.
Let L:D->I->Set:=fun z j=>(z j).1.
Let X:D->Set:=fun z=>signed_axis_sphere I (L z).
Let E:D->Set:=fun z=>axis_equator (L z) i.
Let Z:D->Set:=fun z=>EquatorSignChange.V i z.
Let inc (z:D):= @EquatorPolygon.square_nodes _ I IsHSet0 H0 (L z) (fun j=>trunc_el_baut (z j)) i.
Let v:forall z,Z z->X z:=fun z w=>ColoredCaps.ColoredCaps.flag_point (signed_axis_presentation I (L z)) (inc z w).1.
Let a (z:D)(w:Z z):E z:=EquatorSignChange.sub i z (coeq w).
Let f:forall z,X z<~>Join (S z) (E z):=fun z=>@C.chart H I IsHSet0 H0 i three z.
Local Definition beta (z:D)(w:Z z):f z (v z w)=joinr (a z w):=
 B.coordinate_equator_beta (L z) i _ (fun j=>C.signs_model (z j)) (inc z w).
Context (l:I->Set)(h:forall j,merely(l j<~>Bool)).
Let d:=fun j=>two_signs (l j) (h j).
Let q:=ChartMonodromy.coordinate_loop d.
Let uq:=fun j=>apD10_path_forall d d (fun j=>switch_path(d j)) j.
Definition computation:=P.commutes U S E (fun z=>f z) d q uq (uq i) h Z v a beta.
Definition angular (z:Z d):EquatorSignChange.square_subdivision_reversal i l h (coeq z) =
 P.angular E d q Z a z:=SubdivisionNodeTransport.SubdivisionNodeTransport.at_vertex
 (EquatorSignChange.source i) (EquatorSignChange.target i) (EquatorSignChange.sub i) q z.
End Coordinate.
End SquareSubdivisionAnchor.
