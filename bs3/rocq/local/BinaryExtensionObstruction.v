Require BinaryOctahedral.
From HoTT Require Import Basics Types HSet.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Algebra.AbGroups Require Import AbelianGroup.
Require BinaryExtensionSplitting BinaryLiftDefects BalancedTriangleResidue.

Local Open Scope mc_mult_scope.
Local Open Scope path_scope.

Module BinaryExtensionObstruction.
Module S := BinaryExtensionSplitting.BinaryExtensionSplitting.
Module D := BinaryLiftDefects.BinaryLiftDefects.

Section Obstruction.
  Context {A : AbGroup} {G : Group}
    (k : GroupHomomorphism A G) (q : GroupHomomorphism G BinaryOctahedral.BinaryOctahedral.group)
    (ker : forall x, q x = mon_unit -> {t : A & k t = x})
    (a c : G) (qa : q a = BinaryOctahedral.BinaryOctahedral.a) (qc : q c = BinaryOctahedral.BinaryOctahedral.c).

  Let z := (a*a)*(a*a).
  Let p := a*c.
  Let defect := ker _ (D.ker_e q a c qa qc).
  Definition obstruction : A := defect.1.

  Context (cen : forall t x, k t*x = x*k t) (projects : forall t, q (k t) = mon_unit).

  (** The kernel coordinate is fixed by the original lifts. Multiplying its
      defining identity by the fourth power of a removes the denominator. *)
  Definition half_power (v : A) (half : v*v = obstruction)
    : p*p = k (v*v)*z :=
    (grp_inv_gV_g (p*p) z)^
    @ ap (fun t => t*z) (defect.2^ @ ap k half^).

  Definition split (v : A) (half : v*v = obstruction)
    : {s : GroupHomomorphism BinaryOctahedral.BinaryOctahedral.group G & forall g, q (s g) = g} :=
    BalancedTriangleResidue.BalancedTriangleResidue.split_triangle
      k cen q projects ker a c qa qc v (half_power v half).
End Obstruction.
End BinaryExtensionObstruction.
