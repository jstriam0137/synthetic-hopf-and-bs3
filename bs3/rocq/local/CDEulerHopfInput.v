From HoTT Require Import Basics Types Pointed Homotopy.Join Homotopy.Suspension
  Homotopy.HSpace Homotopy.HSpaceS1 Spaces.Spheres.
Require Import ProjectivePlane.
Require CDEulerCoordinates CDProjectiveHopfWeyl CDProjectiveRotations.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module CDEulerHopfInput.
Local Notation C:=(Sphere@{Set} 1).
Local Notation Q:=(Join@{Set Set Set} Bool Bool).
Local Notation Y:=(Join@{Set Set Set} Bool Q).
Local Notation J:=(Join@{Set Set Set} C C).
Definition read:Y->Sphere 2:=functor_susp CDEulerCoordinates.CDEulerCoordinates.read o join_to_susp Q.
Definition arc (u:Q):@joinl Bool Q true=joinl false:=zigzag true false u.
Definition longitude (s:C):Q:=susp_to_join Bool (functor_susp S0_to_Bool s).
Definition longitude_read (s:C):CDEulerCoordinates.CDEulerCoordinates.read (longitude s)=s.
Proof.
  refine (ap (functor_susp Bool_to_S0) (eisretr (equiv_join_susp Bool) _) @ _).
  refine ((functor_susp_compose S0_to_Bool Bool_to_S0 s)^ @ _).
  exact (functor2_susp (eissect equiv_S0_Bool) s @ functor_susp_idmap s).
Defined.
Definition arc_read (u:Q):ap read (arc u)=merid (CDEulerCoordinates.CDEulerCoordinates.read u).
Proof. unfold arc,zigzag. rewrite ap_pp,ap_V,!CDEulerCoordinates.CDEulerCoordinates.read2_edge. apply concat_p1. Defined.
Section Input.
Context `{Univalence}.
Definition ratio:=CDProjectiveHopfWeyl.CDProjectiveHopfWeyl.angle C C sgop_s1 (fun u:C=>isequiv_hspace_right_op u).
Definition input:J->Y:=Join_rec (fun _=>joinl true) (fun _=>joinl false)
  (fun c d=>arc (longitude (ratio c d))).
Definition input_edge (c d:C):ap input (jglue c d)=arc (longitude (ratio c d)):=
  Join_rec_beta_jglue _ _ _ c d.
Definition input_read (x:J):read (input x)=CDProjectiveHopfWeyl.CDProjectiveHopfWeyl.picture C C sgop_s1 (fun u:C=>isequiv_hspace_right_op u) x.
Proof.
  revert x. snapply Join_ind_FFlFr; try reflexivity. intros c d. apply equiv_p1_1q.
  refine (ap (ap read) (input_edge c d) @ arc_read _ @ ap merid (longitude_read _) @ _).
  symmetry. exact (Join_rec_beta_jglue (fun _:C=>North) (fun _:C=>South)
    (fun u v=>merid (ratio u v)) c d).
Defined.
Definition action (a x:J):=read (CDProjectiveRotations.CDProjectiveRotations.euler two_point_origin a (input x)).
End Input.
End CDEulerHopfInput.
