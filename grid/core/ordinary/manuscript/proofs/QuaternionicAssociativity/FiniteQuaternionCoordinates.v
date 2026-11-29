(** The eight-coordinate polynomial used by the actual carrier has
    equal bracketings on all quaternion-supported integer triples. *)
From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Int Classes.theory.rings.
Require Import SyntheticHopf.Algebra.CoordinateScalars SyntheticHopf.Algebra.OctonionNorm SyntheticHopf.Geometry.Cells SyntheticHopf.Geometry.GridBoxes SyntheticHopf.Geometry.GridCharts SyntheticHopf.Geometry.GridBlocks SyntheticHopf.Geometry.PinnedRectangles SyntheticHopf.Geometry.PinnedCharts SyntheticHopf.Geometry.ActiveGrid SyntheticHopf.Geometry.ActiveSigns SyntheticHopf.Algebra.FiniteAlgebra.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope path_scope.
Local Open Scope mc_scope.
Local Notation R := integer_ring.
Local Notation H := (quaternion R).
Local Notation O8 := (octonion R).
Local Notation op := (oct_product R).
Local Notation qm := (qproduct R).

Definition quaternion_embedding (a : H) : O8 := (a, quat R 0 0 0 0).

Definition quaternion_embedding_product (a b : H)
  : op (quaternion_embedding a) (quaternion_embedding b) = quaternion_embedding (qm a b).
Proof.
  destruct a as [a0 a1 a2 a3], b as [b0 b1 b2 b3].
  cbv beta iota zeta delta [quaternion_embedding oct_product qproduct qadd qneg qstar re qi qj qk].
  repeat first [rewrite mult_0_l | rewrite mult_0_r | rewrite plus_0_l
               | rewrite plus_0_r | rewrite negate_0].
  reflexivity.
Qed.

Definition quaternion_support_embedding (a : O8) (s : supported_coordinates QuaternionAlgebra a)
  : quaternion_embedding (fst a) = a.
Proof.
  destruct a as [a [b0 b1 b2 b3]].
  zero_axis s R4. zero_axis s R5. zero_axis s R6. zero_axis s R7.
  reflexivity.
Defined.

Definition supported_quaternion_associator (a b c : O8)
  (sa : supported_coordinates QuaternionAlgebra a)
  (sb : supported_coordinates QuaternionAlgebra b)
  (sc : supported_coordinates QuaternionAlgebra c) :
  op a (op b c) = op (op a b) c.
Proof.
  rewrite <- (quaternion_support_embedding a sa), <- (quaternion_support_embedding b sb),
    <- (quaternion_support_embedding c sc).
  repeat rewrite quaternion_embedding_product.
  exact (ap quaternion_embedding (qproduct_assoc R _ _ _)).
Qed.

Definition supported_quaternion_sign_agreement
  (a b c : O8) (sa : supported_coordinates QuaternionAlgebra a)
  (sb : supported_coordinates QuaternionAlgebra b) (sc : supported_coordinates QuaternionAlgebra c)
  (i : Axis) (sign : Bool) :
  has_sign sign (coord (op a (op b c)) i) = has_sign sign (coord (op (op a b) c) i) :=
  ap (fun v => has_sign sign (coord v i)) (supported_quaternion_associator a b c sa sb sc).

Print Assumptions supported_quaternion_sign_agreement.

Local Open Scope nat_scope.
Local Notation quaternion_box := (pattern_box 127 8 (active_input_pattern 3)).

Definition quaternion_mesh_vertex_support (p : grid_cell 8)
  (hp : in_box 8 p quaternion_box) v (hv : mesh_vertex p v) :
  supported_coordinates QuaternionAlgebra (vertex_oct v).
Proof.
  intros i fixed. rewrite vertex_coord.
  assert (bound : axis_index i < 8) by (destruct i; exact _).
  pose proof (lookup_pattern_bounds 127 8 _ _ hp _ bound) as outer.
  change (in_bounds (grid_lookup 8 (0,false) p (axis_index i))
    (pattern_bounds 127 (algebra_axis QuaternionAlgebra i))) in outer.
  rewrite fixed in outer. destruct outer as [lo hi].
  destruct (hv i) as [vlo vhi].
  rewrite (component_lookup (0,false) p i) in vlo, vhi.
  rewrite (leq_antisym (leq_trans vhi hi) (leq_trans lo vlo)).
  exact (int_add_neg_r _).
Defined.

Definition ternary_cell_sign (t : O8 -> O8 -> O8 -> O8)
  (p q r : grid_cell 8) (i : Axis) (b : Bool) :=
  forall v w u, mesh_vertex p v -> mesh_vertex q w -> mesh_vertex r u ->
    has_sign b (coord (t (vertex_oct v) (vertex_oct w) (vertex_oct u)) i).

Definition ternary_quaternion_cell_sign (p q r : grid_cell 8)
  (hp : in_box 8 p quaternion_box) (hq : in_box 8 q quaternion_box)
  (hr : in_box 8 r quaternion_box) i b :
  ternary_cell_sign (fun x y z => op x (op y z)) p q r i b <->
  ternary_cell_sign (fun x y z => op (op x y) z) p q r i b.
Proof.
  split; intros h v w u hv hw hu; specialize (h v w u hv hw hu);
  pose proof (supported_quaternion_associator _ _ _
    (quaternion_mesh_vertex_support p hp v hv)
    (quaternion_mesh_vertex_support q hq w hw)
    (quaternion_mesh_vertex_support r hr u hu)) as e.
  - rewrite <- e. exact h.
  - rewrite e. exact h.
Defined.

Print Assumptions ternary_quaternion_cell_sign.
