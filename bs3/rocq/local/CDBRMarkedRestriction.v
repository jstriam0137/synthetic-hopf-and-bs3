From HoTT Require Import Basics Types Pointed Cubical.PathSquare.
From HoTT.Homotopy Require Import Suspension.
From HoTT.Spaces Require Import Spheres.
From Octonionic Require Import BRDiamondNaturality.
Require CDBRLongitudeHemisphere.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDBRMarkedRestriction.
Import CDBRLongitudeHemisphere.CDBRLongitudeHemisphere.
Local Notation I:=chamber_interval@{Set}.
Local Opaque CDBRLongitudeHemisphere.CDBRLongitudeHemisphere.mark_v
  CDBRLongitudeHemisphere.CDBRLongitudeHemisphere.mark_h upper lower_mark diagonal_mark diagonal_north diagonal_south
  lower_south picture north_cap south_cap angle.
Section Restriction.
Context `{Univalence}.
Variable k:Sphere@{Set} 0.
Definition native_view:
  (fun i:I=>marked (chamber_inclusion k i);(marked_north,marked_south))=actual_panel k.
Proof.
  cbv beta iota zeta delta [actual_panel normalize genuine_chart marked marked_north marked_south].
  reflexivity.
Defined.
Definition marked_disk_restriction:
  (fun i:I=>marked (chamber_inclusion k i);(marked_north,marked_south))=
    panel k (hemisphere_chart k):=native_view @ actual_panel_disk k.
End Restriction.
End CDBRMarkedRestriction.
