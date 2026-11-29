From HoTT Require Import Basics Types.
Require Import HoTT.Classes.interfaces.canonical_names.
Require Import HoTT.Cubical.PathSquare.
Require Import HoTT.Homotopy.CayleyDickson.
Require Import HoTT.Homotopy.HSpace.Core.
Require Import HoTT.Homotopy.HSpaceS1.
Require Import HoTT.Homotopy.Suspension.
Require Import HoTT.Homotopy.Join.Core.
Require Import HoTT.Homotopy.Join.JoinSusp.
Require Import HoTT.Pointed.
Require Import HoTT.Pointed.pEquiv HoTT.Pointed.pSusp.
Require Import HoTT.Spaces.Spheres.
Require Import OctonionicHopf.ComplexStage.

Local Open Scope pointed_scope.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.

(**
  The checked quaternionic output of the first Cayley--Dickson stage.

  The multiplication is the library's generic [cd_op], instantiated with the
  imaginaroid on [Sphere 0] proved in [ComplexStage].  Its carrier is visibly
  the join [Sphere 1 * Sphere 1], and the standard join-of-spheres theorem
  identifies that pointed type with [Sphere 3].
*)

Section QuaternionStage.

  Context `{Univalence}.

  Local Instance complex_associative : Associative sgop_s1
    := associative_sgop_s1.

  Local Instance complex_commutative : Commutative sgop_s1
    := commutative_sgop_s1.

  Definition quaternion_carrier : pType
    := pjoin (psusp (Sphere 0)) (psusp (Sphere 0)).

  Definition quaternion_op : SgOp quaternion_carrier
    := @cd_op (Sphere 0) imaginaroid_sphere0 associative_sgop_s1.

  Definition quaternion_hspace : IsHSpace quaternion_carrier
    := @hspace_cdi_susp_assoc (Sphere 0)
         imaginaroid_sphere0 associative_sgop_s1.

  Definition quaternion_equiv_sphere3
    : quaternion_carrier <~>* psphere 3
    := Build_pEquiv' (equiv_join_sphere 2 2) 1.

  Definition quaternion_mul
    : quaternion_carrier -> quaternion_carrier -> quaternion_carrier
    := @sg_op quaternion_carrier quaternion_op.

  Definition complex_conj : Sphere 1 -> Sphere 1
    := conjugate_susp (Sphere 0) negate_sphere0.

  Definition complex_neg : Sphere 1 -> Sphere 1
    := negate_susp (Sphere 0) negate_sphere0.

  Lemma complex_assoc (a b c : Sphere 1)
    : sgop_s1 a (sgop_s1 b c) = sgop_s1 (sgop_s1 a b) c.
  Proof.
    exact (simple_associativity a b c).
  Defined.

  Lemma complex_comm (a b : Sphere 1)
    : sgop_s1 a b = sgop_s1 b a.
  Proof.
    exact (commutativity a b).
  Defined.

  Lemma complex_conj_mul (a b : Sphere 1)
    : complex_conj (sgop_s1 a b)
      = sgop_s1 (complex_conj b) (complex_conj a).
  Proof.
    exact (distropp a b).
  Defined.

  Lemma complex_conj_involutive (a : Sphere 1)
    : complex_conj (complex_conj a) = a.
  Proof.
    exact (complex_double_conjugate a)^.
  Defined.

  Lemma complex_mul_neg (a b : Sphere 1)
    : sgop_s1 a (complex_neg b) = complex_neg (sgop_s1 a b).
  Proof.
    unfold complex_neg.
    rewrite 2 complex_negate_as_mul_south.
    apply complex_assoc.
  Defined.

  Lemma complex_cyclic (a b c : Sphere 1)
    : sgop_s1 a (sgop_s1 b c) = sgop_s1 b (sgop_s1 c a).
  Proof.
    refine ((complex_assoc a b c) @ _).
    refine ((ap (fun t => sgop_s1 t c) (complex_comm a b)) @ _).
    refine (((complex_assoc b a c)^) @ _).
    exact (ap (sgop_s1 b) (complex_comm a c)).
  Defined.

  Lemma complex_conj_south
    : complex_conj (@South (Sphere 0)) = South.
  Proof.
    reflexivity.
  Defined.

  Lemma complex_conj_neg (a : Sphere 1)
    : complex_conj (complex_neg a) = complex_neg (complex_conj a).
  Proof.
    unfold complex_neg.
    rewrite 2 complex_negate_as_mul_south.
    rewrite complex_conj_mul, complex_conj_south.
    apply complex_comm.
  Defined.

  Lemma complex_signed_reorder (a b c : Sphere 1)
    : sgop_s1 (sgop_s1 (complex_neg c) b) a
      = sgop_s1 (sgop_s1 a (complex_neg b)) c.
  Proof.
    refine ((ap (fun t => sgop_s1 t a)
      (complex_comm (complex_neg c) b)) @ _).
    refine ((ap (fun t => sgop_s1 t a) (complex_mul_neg b c)) @ _).
    refine ((complex_comm (complex_neg (sgop_s1 b c)) a) @ _).
    refine ((complex_mul_neg a (sgop_s1 b c)) @ _).
    refine ((ap complex_neg
      ((complex_cyclic a b c) @ (complex_cyclic b c a))) @ _).
    refine (((ap (fun t => sgop_s1 t c) (complex_mul_neg a b)
      @ complex_comm (complex_neg (sgop_s1 a b)) c
      @ complex_mul_neg c (sgop_s1 a b))^) ).
  Defined.

  Lemma complex_assoc_conj (a b c : Sphere 1)
    : sgop_s1 (complex_conj a) (sgop_s1 (complex_conj b) c)
      = sgop_s1 (complex_conj (sgop_s1 a b)) c.
  Proof.
    rewrite complex_conj_mul.
    rewrite complex_assoc.
    exact (ap (fun t => sgop_s1 t c)
      (complex_comm (complex_conj a) (complex_conj b))).
  Defined.

  Lemma complex_path_LRL (a b c : Sphere 1)
    : sgop_s1 (complex_conj a) (sgop_s1 c b)
      = sgop_s1 c (sgop_s1 (complex_conj a) b).
  Proof.
    rewrite 2 complex_assoc.
    exact (ap (fun t => sgop_s1 t b)
      (complex_comm (complex_conj a) c)).
  Defined.

  Lemma complex_path_LRR (a b c : Sphere 1)
    : sgop_s1 a (sgop_s1 (complex_neg c) (complex_conj b))
      = sgop_s1 (complex_neg c)
          (complex_conj (sgop_s1 (complex_conj a) b)).
  Proof.
    rewrite complex_conj_mul, complex_conj_involutive.
    apply complex_cyclic.
  Defined.

  Lemma complex_path_RLL (a b c : Sphere 1)
    : sgop_s1 (sgop_s1 b c) a = sgop_s1 c (sgop_s1 b a).
  Proof.
    rewrite complex_assoc.
    exact (ap (fun t => sgop_s1 t a) (complex_comm b c)).
  Defined.

  Lemma complex_path_RLR (a b c : Sphere 1)
    : sgop_s1 (complex_neg (sgop_s1 (complex_conj b) c))
        (complex_conj a)
      = sgop_s1 (complex_neg c) (complex_conj (sgop_s1 b a)).
  Proof.
    rewrite complex_conj_mul.
    rewrite <- complex_mul_neg.
    refine (((complex_assoc (complex_conj b) (complex_neg c)
      (complex_conj a))^) @ _).
    apply complex_cyclic.
  Defined.

  Lemma complex_path_RRL (a b c : Sphere 1)
    : sgop_s1 (complex_neg (sgop_s1 c b)) (complex_conj a)
      = sgop_s1 (sgop_s1 (complex_neg b) (complex_conj a)) c.
  Proof.
    rewrite <- complex_mul_neg.
    refine (((complex_assoc c (complex_neg b) (complex_conj a))^) @ _).
    refine ((complex_cyclic c (complex_neg b) (complex_conj a)) @ _).
    apply complex_assoc.
  Defined.

  Lemma complex_path_RRR (a b c : Sphere 1)
    : sgop_s1 (sgop_s1 (complex_neg c) (complex_conj b)) a
      = sgop_s1
          (complex_conj (sgop_s1 (complex_neg b) (complex_conj a))) c.
  Proof.
    rewrite complex_conj_mul, complex_conj_involutive, complex_conj_neg.
    apply complex_signed_reorder.
  Defined.

  Lemma quaternion_mul_LL (a b : Sphere 1)
    : quaternion_mul (joinl a) (joinl b) = joinl (sgop_s1 a b).
  Proof.
    unfold quaternion_mul, quaternion_op, cd_op.
    reflexivity.
  Defined.

  Lemma quaternion_mul_LR (a b : Sphere 1)
    : quaternion_mul (joinl a) (joinr b)
      = joinr (sgop_s1 (complex_conj a) b).
  Proof.
    unfold quaternion_mul, quaternion_op, cd_op, complex_conj.
    reflexivity.
  Defined.

  Lemma quaternion_mul_RL (a b : Sphere 1)
    : quaternion_mul (joinr a) (joinl b) = joinr (sgop_s1 b a).
  Proof.
    unfold quaternion_mul, quaternion_op, cd_op.
    reflexivity.
  Defined.

  Lemma quaternion_mul_RR (a b : Sphere 1)
    : quaternion_mul (joinr a) (joinr b)
      = joinl (sgop_s1 (complex_neg b) (complex_conj a)).
  Proof.
    unfold quaternion_mul, quaternion_op, cd_op,
      complex_neg, complex_conj.
    reflexivity.
  Defined.

  Lemma quaternion_assoc_LLL (a b c : Sphere 1)
    : quaternion_mul (joinl a)
        (quaternion_mul (joinl b) (joinl c))
      = quaternion_mul
          (quaternion_mul (joinl a) (joinl b)) (joinl c).
  Proof.
    change (@joinl (Sphere 1) (Sphere 1)
      (sgop_s1 a (sgop_s1 b c))
      = @joinl (Sphere 1) (Sphere 1) (sgop_s1 (sgop_s1 a b) c)).
    exact (ap (fun x : Sphere 1 =>
      @joinl (Sphere 1) (Sphere 1) x) (complex_assoc a b c)).
  Defined.

  Lemma quaternion_assoc_LLR (a b c : Sphere 1)
    : quaternion_mul (joinl a)
        (quaternion_mul (joinl b) (joinr c))
      = quaternion_mul
          (quaternion_mul (joinl a) (joinl b)) (joinr c).
  Proof.
    change (@joinr (Sphere 1) (Sphere 1)
      (sgop_s1 (complex_conj a) (sgop_s1 (complex_conj b) c))
      = @joinr (Sphere 1) (Sphere 1)
          (sgop_s1 (complex_conj (sgop_s1 a b)) c)).
    exact (ap (fun x : Sphere 1 =>
      @joinr (Sphere 1) (Sphere 1) x) (complex_assoc_conj a b c)).
  Defined.

  Lemma quaternion_assoc_LRL (a b c : Sphere 1)
    : quaternion_mul (joinl a)
        (quaternion_mul (joinr b) (joinl c))
      = quaternion_mul
          (quaternion_mul (joinl a) (joinr b)) (joinl c).
  Proof.
    change (@joinr (Sphere 1) (Sphere 1)
      (sgop_s1 (complex_conj a) (sgop_s1 c b))
      = @joinr (Sphere 1) (Sphere 1)
          (sgop_s1 c (sgop_s1 (complex_conj a) b))).
    exact (ap (fun x : Sphere 1 =>
      @joinr (Sphere 1) (Sphere 1) x) (complex_path_LRL a b c)).
  Defined.

  Lemma quaternion_assoc_RLL (a b c : Sphere 1)
    : quaternion_mul (joinr a)
        (quaternion_mul (joinl b) (joinl c))
      = quaternion_mul
          (quaternion_mul (joinr a) (joinl b)) (joinl c).
  Proof.
    change (@joinr (Sphere 1) (Sphere 1) (sgop_s1 (sgop_s1 b c) a)
      = @joinr (Sphere 1) (Sphere 1) (sgop_s1 c (sgop_s1 b a))).
    exact (ap (fun x : Sphere 1 =>
      @joinr (Sphere 1) (Sphere 1) x) (complex_path_RLL a b c)).
  Defined.

  Lemma quaternion_assoc_LRR (a b c : Sphere 1)
    : quaternion_mul (joinl a)
        (quaternion_mul (joinr b) (joinr c))
      = quaternion_mul
          (quaternion_mul (joinl a) (joinr b)) (joinr c).
  Proof.
    change (@joinl (Sphere 1) (Sphere 1)
      (sgop_s1 a (sgop_s1 (complex_neg c) (complex_conj b)))
      = @joinl (Sphere 1) (Sphere 1)
          (sgop_s1 (complex_neg c)
            (complex_conj (sgop_s1 (complex_conj a) b)))).
    exact (ap (fun x : Sphere 1 =>
      @joinl (Sphere 1) (Sphere 1) x) (complex_path_LRR a b c)).
  Defined.

  Lemma quaternion_assoc_RLR (a b c : Sphere 1)
    : quaternion_mul (joinr a)
        (quaternion_mul (joinl b) (joinr c))
      = quaternion_mul
          (quaternion_mul (joinr a) (joinl b)) (joinr c).
  Proof.
    change (@joinl (Sphere 1) (Sphere 1)
      (sgop_s1 (complex_neg (sgop_s1 (complex_conj b) c))
        (complex_conj a))
      = @joinl (Sphere 1) (Sphere 1)
          (sgop_s1 (complex_neg c) (complex_conj (sgop_s1 b a)))).
    exact (ap (fun x : Sphere 1 =>
      @joinl (Sphere 1) (Sphere 1) x) (complex_path_RLR a b c)).
  Defined.

  Lemma quaternion_assoc_RRL (a b c : Sphere 1)
    : quaternion_mul (joinr a)
        (quaternion_mul (joinr b) (joinl c))
      = quaternion_mul
          (quaternion_mul (joinr a) (joinr b)) (joinl c).
  Proof.
    change (@joinl (Sphere 1) (Sphere 1)
      (sgop_s1 (complex_neg (sgop_s1 c b)) (complex_conj a))
      = @joinl (Sphere 1) (Sphere 1)
          (sgop_s1 (sgop_s1 (complex_neg b) (complex_conj a)) c)).
    exact (ap (fun x : Sphere 1 =>
      @joinl (Sphere 1) (Sphere 1) x) (complex_path_RRL a b c)).
  Defined.

  Lemma quaternion_assoc_RRR (a b c : Sphere 1)
    : quaternion_mul (joinr a)
        (quaternion_mul (joinr b) (joinr c))
      = quaternion_mul
          (quaternion_mul (joinr a) (joinr b)) (joinr c).
  Proof.
    change (@joinr (Sphere 1) (Sphere 1)
      (sgop_s1 (sgop_s1 (complex_neg c) (complex_conj b)) a)
      = @joinr (Sphere 1) (Sphere 1)
          (sgop_s1
            (complex_conj (sgop_s1 (complex_neg b) (complex_conj a))) c)).
    exact (ap (fun x : Sphere 1 =>
      @joinr (Sphere 1) (Sphere 1) x) (complex_path_RRR a b c)).
  Defined.

  Lemma ap_quaternion_mul_L_glue (a c d : Sphere 1)
    : ap (quaternion_mul (joinl a)) (jglue c d)
      = jglue (sgop_s1 a c) (sgop_s1 (complex_conj a) d).
  Proof.
    unfold quaternion_mul, quaternion_op, cd_op, complex_conj.
    change (ap
      (Join_rec
        (fun x : Sphere 1 => joinl (sgop_s1 a x))
        (fun y : Sphere 1 =>
          joinr (sgop_s1
            (conjugate_susp (Sphere 0) negate_sphere0 a) y))
        (fun x y => jglue (sgop_s1 a x)
          (sgop_s1
            (conjugate_susp (Sphere 0) negate_sphere0 a) y)))
      (jglue c d)
      = jglue (sgop_s1 a c)
          (sgop_s1
            (conjugate_susp (Sphere 0) negate_sphere0 a) d)).
    exact (Join_rec_beta_jglue
      (fun x : Sphere 1 => joinl (sgop_s1 a x))
      (fun y : Sphere 1 =>
        joinr (sgop_s1
          (conjugate_susp (Sphere 0) negate_sphere0 a) y))
      (fun x y => jglue (sgop_s1 a x)
        (sgop_s1
          (conjugate_susp (Sphere 0) negate_sphere0 a) y)) c d).
  Defined.

  Lemma ap_quaternion_mul_R_glue (a c d : Sphere 1)
    : ap (quaternion_mul (joinr a)) (jglue c d)
      = (jglue (sgop_s1 (complex_neg d) (complex_conj a))
          (sgop_s1 c a))^.
  Proof.
    unfold quaternion_mul, quaternion_op, cd_op,
      complex_neg, complex_conj.
    change (ap
      (Join_rec
        (fun x : Sphere 1 => joinr (sgop_s1 x a))
        (fun y : Sphere 1 =>
          joinl (sgop_s1
            (negate_susp (Sphere 0) negate_sphere0 y)
            (conjugate_susp (Sphere 0) negate_sphere0 a)))
        (fun x y => (jglue
          (sgop_s1 (negate_susp (Sphere 0) negate_sphere0 y)
            (conjugate_susp (Sphere 0) negate_sphere0 a))
          (sgop_s1 x a))^))
      (jglue c d)
      = (jglue
          (sgop_s1 (negate_susp (Sphere 0) negate_sphere0 d)
            (conjugate_susp (Sphere 0) negate_sphere0 a))
          (sgop_s1 c a))^).
    exact (Join_rec_beta_jglue
      (fun x : Sphere 1 => joinr (sgop_s1 x a))
      (fun y : Sphere 1 =>
        joinl (sgop_s1
          (negate_susp (Sphere 0) negate_sphere0 y)
          (conjugate_susp (Sphere 0) negate_sphere0 a)))
      (fun x y => (jglue
        (sgop_s1 (negate_susp (Sphere 0) negate_sphere0 y)
          (conjugate_susp (Sphere 0) negate_sphere0 a))
        (sgop_s1 x a))^) c d).
  Defined.

  Lemma ap_quaternion_mul_glue_L (a b c : Sphere 1)
    : ap (fun x => quaternion_mul x (joinl c)) (jglue a b)
      = jglue (sgop_s1 a c) (sgop_s1 c b).
  Proof.
    unfold quaternion_mul, quaternion_op, cd_op.
    change (ap
      (Join_rec
        (fun x : Sphere 1 => joinl (sgop_s1 x c))
        (fun y : Sphere 1 => joinr (sgop_s1 c y))
        (fun x y => jglue (sgop_s1 x c) (sgop_s1 c y)))
      (jglue a b) = jglue (sgop_s1 a c) (sgop_s1 c b)).
    exact (Join_rec_beta_jglue
      (fun x : Sphere 1 => joinl (sgop_s1 x c))
      (fun y : Sphere 1 => joinr (sgop_s1 c y))
      (fun x y => jglue (sgop_s1 x c) (sgop_s1 c y)) a b).
  Defined.

  Lemma ap_quaternion_mul_glue_R (a b d : Sphere 1)
    : ap (fun x => quaternion_mul x (joinr d)) (jglue a b)
      = (jglue
          (sgop_s1 (complex_neg d) (complex_conj b))
          (sgop_s1 (complex_conj a) d))^.
  Proof.
    unfold quaternion_mul, quaternion_op, cd_op,
      complex_neg, complex_conj.
    change (ap
      (Join_rec
        (fun x : Sphere 1 => joinr
          (sgop_s1 (conjugate_susp (Sphere 0) negate_sphere0 x) d))
        (fun y : Sphere 1 => joinl
          (sgop_s1 (negate_susp (Sphere 0) negate_sphere0 d)
            (conjugate_susp (Sphere 0) negate_sphere0 y)))
        (fun x y => (jglue
          (sgop_s1 (negate_susp (Sphere 0) negate_sphere0 d)
            (conjugate_susp (Sphere 0) negate_sphere0 y))
          (sgop_s1 (conjugate_susp (Sphere 0) negate_sphere0 x) d))^))
      (jglue a b)
      = (jglue
          (sgop_s1 (negate_susp (Sphere 0) negate_sphere0 d)
            (conjugate_susp (Sphere 0) negate_sphere0 b))
          (sgop_s1 (conjugate_susp (Sphere 0) negate_sphere0 a) d))^).
    exact (Join_rec_beta_jglue
      (fun x : Sphere 1 => joinr
        (sgop_s1 (conjugate_susp (Sphere 0) negate_sphere0 x) d))
      (fun y : Sphere 1 => joinl
        (sgop_s1 (negate_susp (Sphere 0) negate_sphere0 d)
          (conjugate_susp (Sphere 0) negate_sphere0 y)))
      (fun x y => (jglue
        (sgop_s1 (negate_susp (Sphere 0) negate_sphere0 d)
          (conjugate_susp (Sphere 0) negate_sphere0 y))
        (sgop_s1 (conjugate_susp (Sphere 0) negate_sphere0 x) d))^) a b).
  Defined.

  Lemma ap_quaternion_mul_LL_glue (a b c d : Sphere 1)
    : ap (quaternion_mul (quaternion_mul (joinl a) (joinl b)))
        (jglue c d)
      = jglue (sgop_s1 (sgop_s1 a b) c)
          (sgop_s1 (complex_conj (sgop_s1 a b)) d).
  Proof.
    change (ap (quaternion_mul (joinl (sgop_s1 a b))) (jglue c d)
      = jglue (sgop_s1 (sgop_s1 a b) c)
          (sgop_s1 (complex_conj (sgop_s1 a b)) d)).
    apply ap_quaternion_mul_L_glue.
  Defined.

  Lemma ap_quaternion_mul_LR_glue (a b c d : Sphere 1)
    : ap (quaternion_mul (quaternion_mul (joinl a) (joinr b)))
        (jglue c d)
      = (jglue
          (sgop_s1 (complex_neg d)
            (complex_conj (sgop_s1 (complex_conj a) b)))
          (sgop_s1 c (sgop_s1 (complex_conj a) b)))^.
  Proof.
    change (ap (quaternion_mul
      (joinr (sgop_s1 (complex_conj a) b))) (jglue c d)
      = (jglue
          (sgop_s1 (complex_neg d)
            (complex_conj (sgop_s1 (complex_conj a) b)))
          (sgop_s1 c (sgop_s1 (complex_conj a) b)))^).
    apply ap_quaternion_mul_R_glue.
  Defined.

  Lemma ap_quaternion_mul_RL_glue (a b c d : Sphere 1)
    : ap (quaternion_mul (quaternion_mul (joinr a) (joinl b)))
        (jglue c d)
      = (jglue
          (sgop_s1 (complex_neg d) (complex_conj (sgop_s1 b a)))
          (sgop_s1 c (sgop_s1 b a)))^.
  Proof.
    change (ap (quaternion_mul (joinr (sgop_s1 b a)))
      (jglue c d)
      = (jglue
          (sgop_s1 (complex_neg d) (complex_conj (sgop_s1 b a)))
          (sgop_s1 c (sgop_s1 b a)))^).
    apply ap_quaternion_mul_R_glue.
  Defined.

  Lemma ap_quaternion_mul_RR_glue (a b c d : Sphere 1)
    : ap (quaternion_mul (quaternion_mul (joinr a) (joinr b)))
        (jglue c d)
      = jglue
          (sgop_s1 (sgop_s1 (complex_neg b) (complex_conj a)) c)
          (sgop_s1
            (complex_conj (sgop_s1 (complex_neg b) (complex_conj a))) d).
  Proof.
    change (ap (quaternion_mul
      (joinl (sgop_s1 (complex_neg b) (complex_conj a))))
      (jglue c d)
      = jglue
          (sgop_s1 (sgop_s1 (complex_neg b) (complex_conj a)) c)
          (sgop_s1
            (complex_conj (sgop_s1 (complex_neg b) (complex_conj a))) d)).
    apply ap_quaternion_mul_L_glue.
  Defined.

  Lemma quaternion_assoc_LL (a b : Sphere 1)
    : forall z : quaternion_carrier,
        quaternion_mul (joinl a) (quaternion_mul (joinl b) z)
        = quaternion_mul (quaternion_mul (joinl a) (joinl b)) z.
  Proof.
    srapply Join_ind_FlFr.
    1: apply quaternion_assoc_LLL.
    1: apply quaternion_assoc_LLR.
    intros c d.
    rewrite ap_compose.
    rewrite 2 ap_quaternion_mul_L_glue.
    rewrite ap_quaternion_mul_LL_glue.
    unfold quaternion_assoc_LLL, quaternion_assoc_LLR.
    exact ((join_natsq (complex_assoc a b c)
      (complex_assoc_conj a b d))^).
  Defined.

  Lemma quaternion_assoc_LR (a b : Sphere 1)
    : forall z : quaternion_carrier,
        quaternion_mul (joinl a) (quaternion_mul (joinr b) z)
        = quaternion_mul (quaternion_mul (joinl a) (joinr b)) z.
  Proof.
    srapply Join_ind_FlFr.
    1: apply quaternion_assoc_LRL.
    1: apply quaternion_assoc_LRR.
    intros c d.
    rewrite ap_compose.
    rewrite ap_quaternion_mul_R_glue.
    rewrite ap_V.
    rewrite ap_quaternion_mul_L_glue.
    rewrite ap_quaternion_mul_LR_glue.
    unfold quaternion_assoc_LRL, quaternion_assoc_LRR.
    exact (sq_path^-1 (sq_rot_l
      (join_natsq_v (complex_path_LRR a b d)
        (complex_path_LRL a b c)))).
  Defined.

  Lemma quaternion_assoc_RL (a b : Sphere 1)
    : forall z : quaternion_carrier,
        quaternion_mul (joinr a) (quaternion_mul (joinl b) z)
        = quaternion_mul (quaternion_mul (joinr a) (joinl b)) z.
  Proof.
    srapply Join_ind_FlFr.
    1: apply quaternion_assoc_RLL.
    1: apply quaternion_assoc_RLR.
    intros c d.
    rewrite ap_compose.
    rewrite ap_quaternion_mul_L_glue.
    rewrite ap_quaternion_mul_R_glue.
    rewrite ap_quaternion_mul_RL_glue.
    unfold quaternion_assoc_RLL, quaternion_assoc_RLR.
    exact (sq_path^-1 (sq_rot_l
      (join_natsq_v (complex_path_RLR a b d)
        (complex_path_RLL a b c)))).
  Defined.

  Lemma quaternion_assoc_RR (a b : Sphere 1)
    : forall z : quaternion_carrier,
        quaternion_mul (joinr a) (quaternion_mul (joinr b) z)
        = quaternion_mul (quaternion_mul (joinr a) (joinr b)) z.
  Proof.
    srapply Join_ind_FlFr.
    1: apply quaternion_assoc_RRL.
    1: apply quaternion_assoc_RRR.
    intros c d.
    rewrite ap_compose.
    rewrite ap_quaternion_mul_R_glue.
    rewrite ap_V.
    rewrite ap_quaternion_mul_R_glue.
    rewrite inv_V.
    rewrite ap_quaternion_mul_RR_glue.
    unfold quaternion_assoc_RRL, quaternion_assoc_RRR.
    exact ((join_natsq (complex_path_RRL a b c)
      (complex_path_RRR a b d))^).
  Defined.

  (** Associativity is the extra input required for the octonionic stage. *)
  Definition quaternion_associativity_type : Type
    := @Associative quaternion_carrier quaternion_op.

End QuaternionStage.
