From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Coeq Pushout.
From HoTT.Spaces Require Import Circle.
From HoTT.Homotopy Require Import Join.
Require Import FlagCells SignedFlags.
Require ColoredCaps PhysicalNormalGauge GluedPolarDrawings.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module LabeledDrawingNormal.
Local Notation label:=ThreeRayRim.ThreeRayRim.label.
Local Notation see:=IncidenceFans.IncidenceFans.ray.
Local Notation ray:=ThreeRaySegments.ThreeRaySegments.ray.
Local Notation include:=ThreeRayRim.ThreeRayRim.include.
Local Notation node:=ThreeRayRim.ThreeRayRim.node.
Local Notation space:=ThreeRaySegments.ThreeRaySegments.space.
Section Flag.
Context {I V A D:Type}(L:I->Type){hA:IsHSet A}{hD:IsHSet D}.
Local Notation P:=(signed_axis_presentation I L).
Context (color:flag_vertex P->ThreeRaySegments.ThreeRaySegments.labels Bool A D)
 (adj:forall k,ThreeRaySegments.ThreeRaySegments.adjacent (color(flag_src P k)) (color(flag_tgt P k))).
Let graph:=ThreeRayFlagMap.ThreeRayFlagMap.graph L color adj.
Context (center:flag_triangle P->space Bool A D)(radius:forall t z,graph(FlagCells.boundary_loop P(t,z))=center t).
Let draw:=GluedPolarDrawings.GluedPolarDrawings.filling (FlagCells.boundary_loop P) graph center radius.
Local Notation point:=(ColoredCaps.ColoredCaps.flag_point P).
Context (side:V->A+D).
Definition normal {x y:flag_vertex P}(loc:x=y)(k:Bool+V)(b:Bool)
 (hit:color x=label side k)(at_mark:k=inl b)(physical:color y=inl b):
 (ap ray hit @ node side k) @ ap (include side) (ap see at_mark)
   =ap draw (ap point loc) @ ap ray physical.
Proof.
 destruct loc. refine (RimNormalMark.RimNormalMark.labeled_normal side b k hit at_mark physical _ @ _).
 exact (concat_1p _)^.
Defined.
End Flag.
End LabeledDrawingNormal.
