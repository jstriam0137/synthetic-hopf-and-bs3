(** The diagonal circle action on S¹ * S¹ extends, up to homotopy,
    along the first join inclusion by quaternionic right translation. *)
From HoTT Require Import Basics Types Pointed Spaces.Spheres Homotopy.Join.Core
  Homotopy.HSpace.Core Homotopy.HSpaceS1 Homotopy.Suspension.
From HopfHistory.Quaternionic Require Import QuaternionicImaginaroid.
From RectangularCliffordTest Require Import GenericClutching CircleModule.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Unset Universe Polymorphism.
Local Open Scope path_scope.
Local Open Scope pointed_scope.

Section TwoBlocks.
  Context `{Univalence}.
  Local Notation J := (pjoin (psphere@{Set} 1) (psphere@{Set} 1)).
  Local Notation q := (@hspace_op J quaternionic_join_product).

  Definition circle_diagonal_right_translation (a : Sphere@{Set} 1) (x : J)
    : circle_module_two_rotation a x = q x (joinl a)
    := functor2_join (fun t => commutative_sgop_s1 a t) (fun t => idpath (sgop_s1 a t)) x.

  Definition circle_diagonal_contracts (a : Sphere@{Set} 1) (x : J)
    : circle_module_two_rotation a x = x
    := circle_diagonal_right_translation a x
       @ ap (q x) (jglue a North @ (jglue North North)^)
       @ @hspace_right_identity J quaternionic_join_product x.

  Definition clifford_244_clutch_null (a : Sphere@{Set} 1)
    : clifford_244_clutch a = equiv_idmap (Sphere@{Set} 3).
  Proof.
    apply path_equiv, path_forall. intro x.
    exact (ap circle_module_two_chart (circle_diagonal_contracts a (circle_module_two_chart^-1 x))
           @ eisretr circle_module_two_chart x).
  Defined.

  Definition clifford_244_fiber_chart (b : Sphere@{Set} 2)
    : clifford_244_family b <~> Sphere@{Set} 3
    := equiv_null_clutching_family clifford_244_clutch _ clifford_244_clutch_null b.

  Definition clifford_244_product : clifford_244_total <~> (Sphere@{Set} 2 * Sphere@{Set} 3)
    := equiv_null_clutching_total clifford_244_clutch _ clifford_244_clutch_null.

  Definition clifford_244_product_over_base (z : clifford_244_total)
    : fst (clifford_244_product z) = clifford_244_projection z := idpath.
End TwoBlocks.
