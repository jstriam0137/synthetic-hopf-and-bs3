(** Closed low-cost synthetic analogues of the scalar Cl_1 actions.

    A circle acts diagonally on two or three circle join factors.  The
    fibres are literally Sphere@{Set} 3 and Sphere@{Set} 5 after transport across the
    standard checked join/sphere equivalences, and the base is Sphere@{Set} 2.

    These use the library circle multiplication.  This file does not
    identify that multiplication with the archive's finite-carrier map,
    nor classify the total spaces or assert nontriviality of either family. *)
From HoTT Require Import Basics Types Pointed Truncations HFiber Spaces.Spheres
  Homotopy.HSpace.Core Homotopy.HSpaceS1 Homotopy.Join.Core
  Homotopy.Join.JoinSusp Homotopy.Suspension.
From RectangularCliffordTest Require Import GenericClutching.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Unset Universe Polymorphism.
Local Open Scope path_scope.
Local Open Scope pointed_scope.

Section CircleModules.
  Context `{Univalence}.
  Local Instance circle_module_connected : IsConnected 0 (psphere@{Set} 1)
    := isconnected_sn (-1).

  Definition circle_module_translation (a : Sphere@{Set} 1)
    : Sphere@{Set} 1 <~> Sphere@{Set} 1
    := Build_Equiv _ _ (sgop_s1 a) (isequiv_hspace_left_op a).

  Definition circle_module_two : Type0 := Join (Sphere@{Set} 1) (Sphere@{Set} 1).
  Definition circle_module_three : Type0 := Join (Sphere@{Set} 1) circle_module_two.

  Definition circle_module_two_chart : circle_module_two <~> Sphere@{Set} 3
    := equiv_join_sphere 2 2.

  Definition circle_module_three_chart : circle_module_three <~> Sphere@{Set} 5
    := equiv_join_sphere 2 4
      oE equiv_functor_join (equiv_idmap (Sphere@{Set} 1)) circle_module_two_chart.

  Definition circle_module_two_rotation (a : Sphere@{Set} 1)
    : circle_module_two <~> circle_module_two
    := equiv_functor_join (circle_module_translation a)
      (circle_module_translation a).

  Definition circle_module_three_rotation (a : Sphere@{Set} 1)
    : circle_module_three <~> circle_module_three
    := equiv_functor_join (circle_module_translation a)
      (circle_module_two_rotation a).

  Definition circle_module_two_unit (x : circle_module_two)
    : circle_module_two_rotation (point (psphere@{Set} 1)) x = x
    := functor_join_idmap x.

  Definition circle_module_three_unit (x : circle_module_three)
    : circle_module_three_rotation (point (psphere@{Set} 1)) x = x
    := functor2_join (fun a => idpath a) circle_module_two_unit x
      @ functor_join_idmap x.

  Definition circle_module_two_composition (a b : Sphere@{Set} 1) (x : circle_module_two)
    : circle_module_two_rotation a (circle_module_two_rotation b x)
      = circle_module_two_rotation (sgop_s1 a b) x
    := (functor_join_compose (circle_module_translation b) (circle_module_translation b)
          (circle_module_translation a) (circle_module_translation a) x)^
      @ functor2_join (associative_sgop_s1 a b) (associative_sgop_s1 a b) x.

  Definition circle_module_three_composition (a b : Sphere@{Set} 1) (x : circle_module_three)
    : circle_module_three_rotation a (circle_module_three_rotation b x)
      = circle_module_three_rotation (sgop_s1 a b) x
    := (functor_join_compose (circle_module_translation b) (circle_module_two_rotation b)
          (circle_module_translation a) (circle_module_two_rotation a) x)^
      @ functor2_join (associative_sgop_s1 a b) (circle_module_two_composition a b) x.

  Definition clifford_244_clutch (a : Sphere@{Set} 1) : Sphere@{Set} 3 <~> Sphere@{Set} 3
    := circle_module_two_chart oE circle_module_two_rotation a
      oE circle_module_two_chart^-1%equiv.

  Definition clifford_266_clutch (a : Sphere@{Set} 1) : Sphere@{Set} 5 <~> Sphere@{Set} 5
    := circle_module_three_chart oE circle_module_three_rotation a
      oE circle_module_three_chart^-1%equiv.

  Definition clifford_244_family : Sphere@{Set} 2 -> Type
    := clutching_family clifford_244_clutch.

  Definition clifford_266_family : Sphere@{Set} 2 -> Type
    := clutching_family clifford_266_clutch.

  Definition clifford_244_total : Type := sig clifford_244_family.
  Definition clifford_266_total : Type := sig clifford_266_family.
  Definition clifford_244_projection : clifford_244_total -> Sphere@{Set} 2 := pr1.
  Definition clifford_266_projection : clifford_266_total -> Sphere@{Set} 2 := pr1.

  Definition clifford_244_transport (a : Sphere@{Set} 1) (x : Sphere@{Set} 3)
    : transport clifford_244_family (merid a) x = clifford_244_clutch a x
    := clutching_transport clifford_244_clutch a x.

  Definition clifford_266_transport (a : Sphere@{Set} 1) (x : Sphere@{Set} 5)
    : transport clifford_266_family (merid a) x = clifford_266_clutch a x
    := clutching_transport clifford_266_clutch a x.

  Definition equiv_clifford_244_fiber (b : Sphere@{Set} 2)
    : hfiber clifford_244_projection b <~> clifford_244_family b
    := equiv_clutching_fiber clifford_244_clutch b.

  Definition equiv_clifford_266_fiber (b : Sphere@{Set} 2)
    : hfiber clifford_266_projection b <~> clifford_266_family b
    := equiv_clutching_fiber clifford_266_clutch b.

  Definition equiv_clifford_244_north_fiber
    : hfiber clifford_244_projection North <~> Sphere@{Set} 3
    := equiv_clutching_north_fiber clifford_244_clutch.

  Definition equiv_clifford_266_north_fiber
    : hfiber clifford_266_projection North <~> Sphere@{Set} 5
    := equiv_clutching_north_fiber clifford_266_clutch.

  Definition merely_clifford_244_fibers (b : Sphere@{Set} 2)
    : merely (hfiber clifford_244_projection b <~> Sphere@{Set} 3)
    := merely_clutching_fiber clifford_244_clutch b.

  Definition merely_clifford_266_fibers (b : Sphere@{Set} 2)
    : merely (hfiber clifford_266_projection b <~> Sphere@{Set} 5)
    := merely_clutching_fiber clifford_266_clutch b.

  Definition equiv_clifford_244_total_pushout
    : clifford_244_total <~> clutching_action_pushout clifford_244_clutch
    := equiv_clutching_total_action_pushout clifford_244_clutch.

  Definition equiv_clifford_266_total_pushout
    : clifford_266_total <~> clutching_action_pushout clifford_266_clutch
    := equiv_clutching_total_action_pushout clifford_266_clutch.
End CircleModules.

Check @clifford_244_family.
Check @clifford_266_family.
Print Assumptions clifford_244_transport.
Print Assumptions merely_clifford_244_fibers.
Print Assumptions merely_clifford_266_fibers.
