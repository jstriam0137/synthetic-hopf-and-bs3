(** Action of a right-circle quaternion on each side of the join. *)
From HoTT Require Import Basics Types Pointed Homotopy.Suspension Homotopy.Join.Core
  Homotopy.HSpace.Core Homotopy.HSpaceS1 Homotopy.CayleyDickson Spaces.Spheres.
From Octonionic Require Import QuaternionicImaginaroid QuaternionicVertices BRImaginaryWords.
Local Open Scope path_scope.

Section Actions.
  Context `{Univalence}.
  Local Notation C := (psphere 1).
  Local Notation J := (pjoin C C).
  Local Notation m := sgop_s1.
  Local Notation j := (conjugate_susp (Sphere 0) (susp_neg Empty)).
  Local Notation n := (negate_susp (Sphere 0) (susp_neg Empty)).
  Local Notation mul := (@hspace_op J quaternionic_join_product).
  Definition phase_times_left (a:C) : C<~>C := @equiv_hspace_left_op C hspace_s1 a _.
  Definition phase_times_right (a:C) : C<~>C := @equiv_hspace_right_op C hspace_s1 a _.
  Definition phase_conjugates : C<~>C :=
    Build_Equiv _ _ j (isequiv_adjointify j j
      (@involutive_conjugate_susp _ _ (susp_neg_inv Empty))
      (@involutive_conjugate_susp _ _ (susp_neg_inv Empty))).
  Definition phase_negates : C<~>C :=
    Build_Equiv _ _ n (isequiv_adjointify n n
      (@involutive_negate_susp _ _ (susp_neg_inv Empty))
      (@involutive_negate_susp _ _ (susp_neg_inv Empty))).
  Definition column_l_equiv (v:C) := phase_times_left (n v) oE phase_conjugates.
  Definition column_r_equiv (v:C) := phase_times_right v oE phase_conjugates.
  Definition row_l_equiv (v:C) := phase_times_right (j v) oE phase_negates.
  Definition row_r_equiv (v:C) := phase_times_right v.
  Definition first_phase_equiv (a c:C) := phase_times_left a oE phase_times_left c oE phase_negates.
  Definition second_phase_equiv (b c:C) := phase_times_left c oE phase_times_right b.

  Local Definition swapped_glue (f g:C->C) (a b:C) :
    ap (functor_join f g o join_sym C C) (jglue a b)=(jglue (f b) (g a))^ :=
    ap_compose (join_sym C C) (functor_join f g) (jglue a b)
    @ ap (ap (functor_join f g)) (join_sym_beta_jglue a b)
    @ ap_V _ (jglue b a) @ ap inverse (functor_join_beta_jglue f g b a).
  Local Definition compare_glue {Y:Type} {x y:Y} {p q r:x=y} (h:p=r) (k:q=r)
    : p @ 1 = 1 @ q := concat_p1 p @ h @ k^ @ (concat_1p q)^.
  Definition br_mul_imaginary_right (v:C) (x:J) :
    mul x (joinr v)=functor_join (column_l v) (column_r v) (join_sym C C x).
  Proof.
    revert x. refine (Join_ind_FlFr (fun t=>mul t (joinr v))
      (functor_join _ _ o join_sym C C) (fun _=>1) (fun _=>1) _).
    intros a b. refine (compare_glue _ (swapped_glue (column_l v) (column_r v) a b)).
    exact (QuaternionicVertices.br_glue_R v a b).
  Defined.
  Definition br_mul_imaginary_left (v:C) (x:J) :
    mul (joinr v) x=functor_join (row_l v) (row_r v) (join_sym C C x).
  Proof.
    revert x. refine (Join_ind_FlFr (mul (joinr v))
      (functor_join _ _ o join_sym C C) (fun _=>1) (fun _=>1) _).
    intros a b. refine (compare_glue _ (swapped_glue (row_l v) (row_r v) a b)).
    exact (QuaternionicVertices.br_R_glue v a b).
  Defined.
End Actions.
