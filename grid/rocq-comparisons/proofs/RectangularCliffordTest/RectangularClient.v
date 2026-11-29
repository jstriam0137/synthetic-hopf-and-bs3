(** An independent client of the two closed rectangular sphere families.

    The target is stated directly with an actual total type and an actual
    projection to Sphere@{Set} 2.  No rectangular action, associator, nullhomotopy,
    or unproved comparison is accepted as an input.  Only the existing
    HoTT univalence parameter is implicit in the two inhabitants below.

    The use of [merely] concerns local sphericality of arbitrary fibres;
    it does not truncate the total space or the projection. *)
From HoTT Require Import Basics Types HFiber Truncations Spaces.Spheres
  Homotopy.Suspension.
From RectangularCliffordTest Require Import CircleModule.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Unset Universe Polymorphism.
Local Open Scope path_scope.

Definition RequestedRectangularSphereFamily (d : nat) : Type
  := { E : Type & { p : E -> Sphere@{Set} 2 &
       (hfiber p North <~> Sphere@{Set} d) *
       (forall b : Sphere@{Set} 2, merely (hfiber p b <~> Sphere@{Set} d)) }}.

Section ClosedClients.
  Context `{Univalence}.

  Definition checked_clifford_244_family : RequestedRectangularSphereFamily 3
    := (clifford_244_total;
       (clifford_244_projection;
       (equiv_clifford_244_north_fiber, merely_clifford_244_fibers))).

  Definition checked_clifford_266_family : RequestedRectangularSphereFamily 5
    := (clifford_266_total;
       (clifford_266_projection;
       (equiv_clifford_266_north_fiber, merely_clifford_266_fibers))).

  Definition checked_clifford_244_north_endpoint
    : clifford_244_family North = Sphere@{Set} 3 := idpath.
  Definition checked_clifford_244_south_endpoint
    : clifford_244_family South = Sphere@{Set} 3 := idpath.
  Definition checked_clifford_266_north_endpoint
    : clifford_266_family North = Sphere@{Set} 5 := idpath.
  Definition checked_clifford_266_south_endpoint
    : clifford_266_family South = Sphere@{Set} 5 := idpath.
End ClosedClients.

Check @checked_clifford_244_family.
Check @checked_clifford_266_family.
Print Assumptions checked_clifford_244_family.
Print Assumptions checked_clifford_266_family.
