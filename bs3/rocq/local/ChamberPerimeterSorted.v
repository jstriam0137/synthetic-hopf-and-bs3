From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Coeq.
From HoTT.Spaces Require Import Circle.
From HoTT.Homotopy Require Import Join.
Require Import FlagCells SignedFlags Hemisphere.
Require SortedTableRadii ChamberPerimeterReads.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module ChamberPerimeterSorted.
Local Notation lab3:=ThreeRaySegments.ThreeRaySegments.labels.
Local Notation near:=ThreeRaySegments.ThreeRaySegments.adjacent.
Local Notation allowed:=ThreeRayPolarRadius.ThreeRayPolarRadius.allowed.
Local Notation tour:=FlagTrianglePerimeter.FlagTrianglePerimeter.tour.
Local Notation low:=FlagTrianglePerimeter.FlagTrianglePerimeter.low.
Local Notation left:=FlagTrianglePerimeter.FlagTrianglePerimeter.src.
Local Notation right:=FlagTrianglePerimeter.FlagTrianglePerimeter.tgt.
Section Chart.
Context `{Funext}{I S:Type}(L:I->Type){hS:IsHSet S}.
Local Notation P:=(signed_axis_presentation I L).
Context (lab:flag_vertex P->cap_label S)(ed:forall e,compatible(lab(flag_src P e))(lab(flag_tgt P e)))
 (fa:forall t,meets_cap(lab(flag_src P(flag_first P t)))(lab(flag_tgt P(flag_first P t)))(lab(flag_tgt P(flag_last P t)))).
Local Notation K:=(ColoredCaps.ColoredCaps.sorted P lab ed fa).
Local Notation X:=(ColoredCaps.ColoredCaps.disk lab).
Local Notation elab:=(ColoredCaps.ColoredCaps.elab P lab).
Local Notation Z:=(ColoredCaps.ColoredCaps.disk elab).
Local Notation l:=(ColoredCaps.ColoredCaps.vl P lab).
Local Notation r:=(ColoredCaps.ColoredCaps.vr P lab ed).
Local Notation a:=(ColoredCaps.ColoredCaps.al P lab).
Local Notation b:=(ColoredCaps.ColoredCaps.ar P lab ed).
Local Notation faces:=(ColoredCaps.ColoredCaps.pole_faces P lab ed fa).
Local Notation e0:=(ColoredCaps.ColoredCaps.ta P lab ed fa).
Local Notation e1:=(ColoredCaps.ColoredCaps.tb P lab ed fa).
Local Notation e2:=(ColoredCaps.ColoredCaps.tc P lab ed fa).
Local Notation p01:=(ColoredCaps.ColoredCaps.p01 P lab ed fa).
Local Notation p12:=(ColoredCaps.ColoredCaps.p12 P lab ed fa).
Local Notation p23:=(ColoredCaps.ColoredCaps.p23 P lab ed fa).
Local Notation bd:=(CapGluing.CapGluing.cap_boundary l r X Z a b faces e0 e1 e2 p01 p12 p23).
Local Notation Icap:=(CapGluing.CapGluing.include_cap_graph l r X Z a b).
Local Notation forget:=(SortedFlagGraph.SortedFlagGraph.forget L lab ed fa).
Context (s:S)(k:faces s).
Local Notation u:=(CapGluing.CapGluing.start l (a s)).
Local Notation v:=(CapGluing.CapGluing.finish r (b s)).
Local Notation table:=(SortedTableRadii.SortedTableRadii.table L lab ed fa s).
Local Notation geom:=(SortedTableRadii.SortedTableRadii.view L lab ed fa s).
Definition model:=ChamberPerimeterReads.ChamberPerimeterReads.viewed (flag_src P)(flag_tgt P) u v table geom
 (e0 s k)(e1 s k)(e2 s k)(p01 s k)(p12 s k)(p23 s k).
Definition path (z:Circle):model.2.1(tour z)=forget(Icap s(bd s(k,z))):=
 ChamberPerimeterReads.ChamberPerimeterReads.traces (flag_src P)(flag_tgt P) u v table geom
 (e0 s k)(e1 s k)(e2 s k)(p01 s k)(p12 s k)(p23 s k) z.
Definition path_base:path Circle.base=1:=1.
Definition initial:model.2.2.1 low=1:=1.
Section Labels.
Context {N A D:Type}{hA:IsHSet A}{hD:IsHSet D}(color:flag_vertex P->lab3 N A D)
 (adj:forall e,near(color(flag_src P e))(color(flag_tgt P e)))
 (pole:S->A+D)(ok:forall t z,allowed (pole t) (color(ColoredCaps.ColoredCaps.erase lab t z))).
Local Notation root:=(SortedPhysicalRadii.SortedPhysicalRadii.allowed L lab color pole ok s).
Local Notation physical:=(ThreeRayFlagMap.ThreeRayFlagMap.graph L color adj).
Definition accepted:=ChamberPerimeterReads.ChamberPerimeterReads.accepted (flag_src P)(flag_tgt P) color
 u v table geom (pole s) root (e0 s k)(e1 s k)(e2 s k)(p01 s k)(p12 s k)(p23 s k).
Definition reads (z:Circle):ap physical (path z) @ SortedPhysicalRadii.SortedPhysicalRadii.radial
 L lab ed fa color adj pole ok s (bd s(k,z))=
 ChamberEdgeTables.ChamberEdgeTables.radius (flag_src P)(flag_tgt P) color adj
 left right model (pole s) accepted (tour z).
Proof.
 refine (whiskerL _ (apD10 (SortedTableRadii.SortedTableRadii.section L lab ed fa color adj s (pole s) root)
 (bd s(k,z))) @ _).
 exact (ChamberPerimeterReads.ChamberPerimeterReads.values (flag_src P)(flag_tgt P) color adj u v table geom
  (pole s) root (e0 s k)(e1 s k)(e2 s k)(p01 s k)(p12 s k)(p23 s k) z).
Defined.
End Labels.
End Chart.
End ChamberPerimeterSorted.
