From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Coeq Pushout.
From HoTT.Spaces Require Import Circle.
From HoTT.Homotopy Require Import Join.
Require Import FlagCells SignedFlags.
Require CommonFaceRadii ThreeRayFlagMap GluedPolarDrawings.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module PolarChamberDrawings.
Import ThreeRaySegments.ThreeRaySegments.
Local Notation rank:=CapFlagCarriers.CapFlagCarriers.rank_vertex.
Local Notation chamber:=CommonFaceRadii.CommonFaceRadii.in_chamber.
Local Notation comparison:=CommonFaceRadii.CommonFaceRadii.shared_boundary.
Section Flag.
Context `{Funext}{I N A D:Type}(L:I->Type){hA:IsHSet A}{hD:IsHSet D}.
Local Notation P:=(signed_axis_presentation I L).
Context (c:flag_vertex P->labels N A D)(e:forall k,adjacent(c(flag_src P k))(c(flag_tgt P k)))
 (n:flag_triangle P->N)(a:flag_triangle P->A)(d:flag_triangle P->D)
 (bounds:forall t k,bound (n t) (a t) (d t) (c(rank L t k))).
Local Notation graph:=(ThreeRayFlagMap.ThreeRayFlagMap.graph L c e).
Local Notation bd:=(FlagCells.boundary_loop P).
Let witness t k:=chamber _ _ _ _ (bounds t k).
Local Ltac section_at t cont:=
 let data:=constr:(comparison (flag_src P) (flag_tgt P) c e (a t) (d t)
   (flag_first P t) (flag_last P t) (flag_long P t) (flag_01 P t) (flag_12 P t) (flag_23 P t)
   (witness t CapFlagCarriers.CapFlagCarriers.corner) (witness t CapFlagCarriers.CapFlagCarriers.middle)
   (witness t CapFlagCarriers.CapFlagCarriers.face)) in
 cont data.
Definition axial (t:flag_triangle P)(z:Circle):graph(bd (t,z))=joinr(joinl(a t)):=ltac:(
 section_at t ltac:(fun h=>lazymatch type of h with forall _ _,?ax _ @ _=_=>exact (ax z) end)).
Definition diagonal (t:flag_triangle P)(z:Circle):graph(bd (t,z))=joinr(joinr(d t)):=ltac:(
 section_at t ltac:(fun h=>lazymatch type of h with forall _ _,_ = ?di _=>exact (di z) end)).
Let move t:=ap (@joinr N (Join A D)) (jglue (a t) (d t)).
Definition shared (one:IsTrunc 1 (Join A D))(t:flag_triangle P)(z:Circle):
 axial t z @ move t=diagonal t z:=ltac:(section_at t ltac:(fun h=>exact (h one z))).
Definition axial_drawing:=GluedPolarDrawings.GluedPolarDrawings.filling bd graph _ axial.
Definition diagonal_drawing:=GluedPolarDrawings.GluedPolarDrawings.filling bd graph _ diagonal.
Definition same (one:IsTrunc 1 (Join A D)):axial_drawing==diagonal_drawing:=
 GluedPolarDrawings.GluedPolarDrawings.homotopy bd graph _ _ axial diagonal move (shared one).
End Flag.
End PolarChamberDrawings.
