(** A direct ternary sphere map.  Identification with the two nested
    binary products remains an explicit, unproved comparison problem. *)
From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Spheres.
From SyntheticHopf Require Import Geometry.GridBoxes Geometry.ActiveGrid
  Geometry.SmallActiveCharts Cochains.RegionCovers Carriers.CollageValue15.
From QuaternionicProjectiveStage2 Require Import TripleGridChart
  AssociatorTernaryCarrier TernaryReaderGeometry.
Unset Allow StrictProp.
Local Open Scope nat_scope.
Local Open Scope type_scope.
Local Set Universe Minimization ToSet.
Local Unset Universe Polymorphism.
Section TernaryReader.
  Context `{Funext}.
  Definition ternary_carrier_forward (X : Type0) :=
    collage_value15 ternary_reader_geometry X (face_reflexive 12)
      ternary_reader_inside
      (fun p => ternary_output_solid X (ternary_first p) (ternary_middle p) (ternary_last p))
      (region_member ternary_reader_source) (active_target_region 3)
      ternary_reader_image.

  Definition quaternionic_ternary_reader (X : Type0) (f : Sphere 3 -> X)
    : Sphere 3 * (Sphere 3 * Sphere 3) -> X
    := (sphere3_triple_grid_chart15 127 X)^-1
       (ternary_carrier_forward X (small_active_target_chart 3 (_ : 3 <= 7) X f)).

  Definition direct_quaternionic_ternary_product (x y z : Sphere 3) : Sphere 3
    := quaternionic_ternary_reader (Sphere 3) idmap (x,(y,z)).
End TernaryReader.

Print Assumptions direct_quaternionic_ternary_product.
