(** The same projective circle fibration from the oriented line and from doubling. *)
From HoTT Require Import Basics Types Pointed.
From HoTT.Homotopy Require Import HSpace HSpaceS1 Hopf Suspension.
From HoTT.Spaces Require Import Spheres Int.
Require HopfStage.
From Lower Require Import LowerProjective LowerComparison.
Require LowerCD.LowerCayleyDickson LowerCD.CircleComparison.

Local Open Scope pointed_scope.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CD := LowerCD.LowerCayleyDickson.
Module C := LowerCD.CircleComparison.

Section Comparison.
  Context {ua : Univalence}.

  Definition doubled_signed_line : CD.circle_family = H.line :=
    C.doubled_circle_hopf_family_agrees.

  Definition forward_value (x : Sphere 1) : Sphere 1 :=
    transport CD.circle_family (merid x) North.
  Definition backward_value (x : Sphere 1) : Sphere 1 :=
    transport CD.circle_family (merid x)^ North.
  Local Definition rotation (x y : Sphere 1) :
    transport CD.circle_family (merid x) y = sgop_s1 x y :=
    @transport_hopf_construction _ (psphere 1) CD.doubled_circle _ x y
      @ C.circle_operation_homotopy CD.doubled_circle x y.
  Definition forward_identity (x : Sphere 1) : forward_value x = x :=
    rotation x North @ rightidentity_s1 x.
  Definition backward_conjugate (x : Sphere 1) : backward_value x = HopfStage.complex_conj x.
  Proof.
    apply (equiv_inj (equiv_transport CD.circle_family (merid x))).
    refine (transport_pV CD.circle_family (merid x) North @ _).
    symmetry. refine (rotation x _ @ _).
    exact (commutative_sgop_s1 x _ @ HopfStage.complex_left_inverse x).
  Defined.
  Definition doubled_forward_loop :=
    (forward_identity North)^ @ ap forward_value H.generator @ forward_identity North.
  Definition doubled_backward_loop :=
    (backward_conjugate North)^ @ ap backward_value H.generator @ backward_conjugate North.
  Local Definition rebase_homotopy {X Y : Type} {f g : X -> Y}
    (h : f == g) {a b : X} (p : a = b) :
    (h a)^ @ ap f p @ h b = ap g p.
  Proof. destruct p. exact (whiskerR (concat_p1 _) _ @ concat_Vp _). Defined.
  Definition doubled_forward_degree : H.winding doubled_forward_loop = 1%int.
  Proof.
    refine (ap H.winding (_ @ H.forward_generator^) @ H.north_to_south_degree).
    exact (rebase_homotopy forward_identity H.generator @ ap_idmap H.generator).
  Defined.
  Definition doubled_backward_degree : H.winding doubled_backward_loop = (-1)%int.
  Proof.
    refine (ap H.winding (_ @ H.backward_generator^) @ H.south_to_north_degree).
    exact (rebase_homotopy backward_conjugate H.generator @ HopfStage.conjugate_generator).
  Defined.

  Definition doubled_stage_fiber (x : CP 1) :
    CD.circle_family (complex_line x) <~> P.principal BS1 1 x :=
    signed_stage_fiber x oE equiv_path _ _
      (ap (fun f : pFam (psphere 2) => f (complex_line x)) doubled_signed_line).

  Definition doubled_stage_square (x : Sphere 3) :
    CD.circle_projection (comparison_on_S3 x) = complex_projection x.
  Proof.
    refine (ap (fun f : psphere 3 ->* psphere 2 => f (comparison_on_S3 x))
      C.doubled_circle_projection_agrees @ _).
    exact (signed_projection_square x).
  Defined.
End Comparison.

Check @doubled_signed_line.
Check @doubled_stage_fiber.
Check @doubled_stage_square.
Check @doubled_forward_degree.
Check @doubled_backward_degree.
Print Assumptions doubled_forward_degree.
Print Assumptions doubled_backward_degree.
Print Assumptions doubled_stage_fiber.
Print Assumptions doubled_stage_square.

