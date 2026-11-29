(** Exact endpoint identities for the two comparison cylinders.
    The initial endpoints are the direct ternary product (up to a
    positive scalar); the terminal endpoints are the corresponding
    outside binary products (again up to positive scalars).

    These polynomial identities do not by themselves identify composed
    carrier readers or construct the needed homotopies of sections. *)
From HoTT Require Import Basics Types Spaces.Int Spaces.Nat.Core
  Classes.interfaces.canonical_names Classes.theory.rings.
From SyntheticHopf Require Import Algebra.CoordinateScalars Algebra.OctonionNorm Geometry.Cells.
Require Import QuaternionicProjectiveStage2.AssociatorDirectionalBounds.
Require Import QuaternionicProjectiveStage2.AssociatorDirectionalChart.
Require Import QuaternionicProjectiveStage2.AssociatorCylinderBounds.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope path_scope.
Local Open Scope nat_scope.

Local Notation R := integer_ring.
Local Notation H4 := (quaternion R).
Local Notation qm := (qproduct R).
Local Notation qs := (qscale R).

Lemma quaternion_cylinder_initial N (x y u : H4) :
  quaternion_cylinder_inner N N 0 x y u = qs (int_of_nat N) (qm x y).
Proof.
  apply quaternion_ext;
  cbv beta iota zeta delta [quaternion_cylinder_inner qadd qscale re qi qj qk];
  lazymatch goal with |- @plus _ _ ?a (@mult _ _ _ ?b) = _ =>
    change ((a + 0*b)%int = a)
  end;
  rewrite int_mul_0_l, int_add_0_r; reflexivity.
Qed.

Lemma quaternion_cylinder_terminal N (x y u : H4) :
  quaternion_cylinder_inner N 0 N x y u = qs (int_of_nat N) (qs (int_of_nat N) u).
Proof.
  apply quaternion_ext;
  cbv beta iota zeta delta [quaternion_cylinder_inner qadd qscale re qi qj qk];
  lazymatch goal with |- @plus _ _ (@mult _ _ _ ?a) ?b = _ =>
    change ((0*a + b)%int = b)
  end;
  rewrite int_mul_0_l, int_add_0_l; reflexivity.
Qed.

Definition quaternion_natural_scale_sign N (positive : 0 < N) b (x : H4) i :
  has_sign b (quaternion_coordinate (qs (int_of_nat N) x) i) =
  has_sign b (quaternion_coordinate x i).
Proof.
  destruct N as [|N].
  - exact (Empty_rec (not_lt_zero_r _ positive)).
  - exact (quaternion_scale_preserves_sign N b x i).
Defined.

Lemma quaternion_left_initial_sign N (positive : 0 < N) b (x y u z : H4) i :
  has_sign b (quaternion_coordinate (qm (quaternion_cylinder_inner N N 0 x y u) z) i) =
  has_sign b (quaternion_coordinate (qm (qm x y) z) i).
Proof.
  rewrite quaternion_cylinder_initial, qproduct_scale_l.
  exact (quaternion_natural_scale_sign N positive b _ i).
Qed.

Lemma quaternion_right_initial_sign N (positive : 0 < N) b (x y u z : H4) i :
  has_sign b (quaternion_coordinate (qm x (quaternion_cylinder_inner N N 0 y z u)) i) =
  has_sign b (quaternion_coordinate (qm (qm x y) z) i).
Proof.
  rewrite quaternion_cylinder_initial, qproduct_scale_r, qproduct_assoc.
  exact (quaternion_natural_scale_sign N positive b _ i).
Qed.

Lemma quaternion_left_terminal_sign N (positive : 0 < N) b (x y u z : H4) i :
  has_sign b (quaternion_coordinate (qm (quaternion_cylinder_inner N 0 N x y u) z) i) =
  has_sign b (quaternion_coordinate (qm u z) i).
Proof.
  rewrite quaternion_cylinder_terminal, !qproduct_scale_l.
  rewrite (quaternion_natural_scale_sign N positive b _ i).
  exact (quaternion_natural_scale_sign N positive b _ i).
Qed.

Lemma quaternion_right_terminal_sign N (positive : 0 < N) b (x y u z : H4) i :
  has_sign b (quaternion_coordinate (qm x (quaternion_cylinder_inner N 0 N y z u)) i) =
  has_sign b (quaternion_coordinate (qm x u) i).
Proof.
  rewrite quaternion_cylinder_terminal, !qproduct_scale_r.
  rewrite (quaternion_natural_scale_sign N positive b _ i).
  exact (quaternion_natural_scale_sign N positive b _ i).
Qed.

Print Assumptions quaternion_left_initial_sign.
Print Assumptions quaternion_right_initial_sign.
Print Assumptions quaternion_left_terminal_sign.
Print Assumptions quaternion_right_terminal_sign.
