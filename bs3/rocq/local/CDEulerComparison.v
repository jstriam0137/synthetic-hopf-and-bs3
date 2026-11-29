From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Homotopy Require Import Join Suspension HSpace HSpaceS1.
From HoTT.Spaces Require Import Spheres.
Require Import ProjectivePlane.
Require HopfStage CDProjectiveCover CDProjectiveRotations CDProjectiveHopfWeyl CDEulerCoordinates CDEulerOrbit CDEulerHopfInput.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Set Universe Minimization ToSet.

Module CDEulerComparison.
Local Definition natural {A B U V:Type@{Set}}(r:A->U)(s:B->V)(f:A->B)(g:U->V)
  (h:forall x,s (f x)=g (r x)) (z:Join@{Set Set Set} Bool A) :
  functor_susp@{Set Set} s (join_to_susp@{Set Set Set} B (functor_join idmap f z))
   =functor_susp@{Set Set} g (functor_susp@{Set Set} r (join_to_susp A z)).
Proof.
  revert z. snapply Join_ind_FlFr; [intros [];reflexivity|reflexivity|].
  intros [] a; apply equiv_p1_1q;
    rewrite (ap_compose (functor_join idmap f) (functor_susp s o join_to_susp B)),
      (ap_compose (join_to_susp B) (functor_susp s)), functor_join_beta_jglue,
      (ap_compose (join_to_susp A) (functor_susp g o functor_susp r)),
      (ap_compose (functor_susp r) (functor_susp g));
    unfold join_to_susp; rewrite !Join_rec_beta_jglue; [|reflexivity].
  rewrite !functor_susp_beta_merid. exact (ap merid (h a)).
Defined.
Section Comparison.
Context `{Univalence}.
Universe u. Constraint Set < u.
Local Notation RP:=real_projective_plane@{u Set Set Set Set Set Set Set Set Set Set}.
Local Notation C:=(psphere@{Set} 1).
Local Notation J:=(pjoin C C).
Local Notation Q:=(Join@{Set Set Set} Bool Bool).
Local Notation Y:=(Join@{Set Set Set} Bool Q).
Local Notation cover:=(CDProjectiveCover.CDProjectiveCover.double_cover:psphere@{Set} 2->*RP).
Local Notation basis:=HopfStage.join_circles_sphere3.
Local Notation jp:=(@hspace_op J HopfStage.join_circle_hspace).
Local Notation sp:=(@hspace_op (psphere@{Set} 3) HopfStage.sphere3_hspace).
Local Notation eta:=CDProjectiveHopfWeyl.CDProjectiveHopfWeyl.S.eta.
Let small (v:join_power@{Set} Bool 1):Bool_to_S0 (equiv_join_powers Bool 0 v)=equiv_bool_pow_sphere 1 v.
Proof. revert v. snapply Join_ind_FlFr; [intros [];reflexivity|intros []|intros x []]. Defined.
Let inner (v:join_power@{Set} Bool 2) :
  CDEulerCoordinates.CDEulerCoordinates.read (equiv_join_powers Bool 1 v)=equiv_bool_pow_sphere 2 v.
Proof.
  refine (natural (equiv_bool_pow_sphere 1) Bool_to_S0 (equiv_join_powers Bool 0) idmap small v @ _).
  exact (functor_susp_idmap _).
Defined.
Let rd:Y->psphere@{Set} 2:=functor_susp CDEulerCoordinates.CDEulerCoordinates.read o join_to_susp Q.
Let read_power (v:join_power@{Set} Bool 3):rd (equiv_join_powers Bool 2 v)=equiv_bool_pow_sphere 3 v.
Proof.
  refine (natural (equiv_bool_pow_sphere 2) CDEulerCoordinates.CDEulerCoordinates.read (equiv_join_powers Bool 1) idmap inner v @ _).
  exact (functor_susp_idmap _).
Defined.
Let chart:psphere@{Set} 2 <~> Y:=equiv_join_powers Bool 2 oE (equiv_bool_pow_sphere 3)^-1%equiv.
Let read_chart (s:psphere@{Set} 2):rd (chart s)=s :=
  read_power _ @ eisretr (equiv_bool_pow_sphere 3) s.
Let chart_read (y:Y):chart (rd y)=y.
Proof.
  pose (v:=(equiv_join_powers Bool 2)^-1 y).
  refine (ap chart (ap rd (eisretr (equiv_join_powers Bool 2) y)^ @ read_power v) @ _).
  exact (ap (equiv_join_powers Bool 2) (eissect (equiv_bool_pow_sphere 3) v) @
    eisretr (equiv_join_powers Bool 2) y).
Defined.
Let enc (y:Y):RP:=(two_point_origin;(equiv_join_powers Bool 2)^-1 y).
Let enc_read (y:Y):enc y=cover (rd y).
Proof.
  apply (ap (@exist _ plane_family two_point_origin)).
  apply (equiv_inj (equiv_bool_pow_sphere 3)).
  exact ((read_power _)^ @ ap rd (eisretr (equiv_join_powers Bool 2) y) @
    (eisretr (equiv_bool_pow_sphere 3) _)^).
Defined.
Let sphere_read (a:J)(s:psphere@{Set} 2) :
  CDProjectiveRotations.CDProjectiveRotations.projective_euler (basis a) (cover s)=cover (rd (CDProjectiveRotations.CDProjectiveRotations.euler two_point_origin a (chart s))).
Proof.
  refine (ap (fun j:J=>enc (CDProjectiveRotations.CDProjectiveRotations.euler two_point_origin j (chart s)))
    (eissect (pointed_equiv_equiv basis) a) @ enc_read _).
Defined.
Let ra (u:C):IsEquiv (fun c=>sgop_s1 c u):=isequiv_hspace_right_op u.
Let draw:=CDProjectiveHopfWeyl.CDProjectiveHopfWeyl.picture C C sgop_s1 ra.
Let eta_read (x:J):eta (basis x)=draw x:=
  ap CDProjectiveHopfWeyl.CDProjectiveHopfWeyl.actual (eissect (pointed_equiv_equiv basis) x) @ CDProjectiveHopfWeyl.CDProjectiveHopfWeyl.actual_draw x.
Local Opaque CDProjectiveRotations.CDProjectiveRotations.projective_euler CDProjectiveRotations.CDProjectiveRotations.euler CDProjectiveCover.CDProjectiveCover.double_cover CDProjectiveHopfWeyl.CDProjectiveHopfWeyl.S.eta HopfStage.join_circles_sphere3.
Let north_left (a:J):RP:=ltac:(let t:=type of (sphere_read a North) in
  lazymatch t with ?l = _ => exact l end).
Local Definition north_from_chart (a:J)
  (cal:rd (CDProjectiveRotations.CDProjectiveRotations.euler two_point_origin a (joinl true))=draw a):north_left a=cover (eta (basis a)).
Proof.
  refine (sphere_read a North @ ap cover (_ @ (eta_read a)^)).
  refine (ap (fun z:Y=>rd (CDProjectiveRotations.CDProjectiveRotations.euler two_point_origin a z)) (chart_read (joinl true)) @ _).
  exact cal.
Defined.
Let read_product (a x:J) : eta (sp (basis a) (basis x))=draw (jp a x).
Proof.
  refine (ap (eta o basis) (ap011 jp (eissect (pointed_equiv_equiv basis) a)
    (eissect (pointed_equiv_equiv basis) x)) @ eta_read _).
Defined.
Local Opaque CDProjectiveRotations.CDProjectiveRotations.projective_euler CDProjectiveRotations.CDProjectiveRotations.euler CDProjectiveCover.CDProjectiveCover.double_cover HopfStage.join_circles_sphere3 CDProjectiveHopfWeyl.CDProjectiveHopfWeyl.S.eta
  HopfStage.sphere3_hspace HopfStage.join_circle_hspace.
Local Definition from_chart (x a:J)(F:psphere@{Set} 2->psphere@{Set} 2)
  (l:forall z,rd (CDProjectiveRotations.CDProjectiveRotations.euler two_point_origin a z)=F (rd z))
  (r:draw (jp a x)=F (draw x)) := sphere_read a (eta (basis x)) @ ap cover
    (l (chart (eta (basis x))) @ ap F (read_chart (eta (basis x)) @ eta_read x) @
     r^ @ (read_product a x)^).
Let left (x a:J):RP:=ltac:(let t:=type of (from_chart x a) in
  lazymatch t with forall _ _ _, ?lhs = _ => exact lhs end).
Let right (x a:J):RP:=ltac:(let t:=type of (from_chart x a) in
  lazymatch t with forall _ _ _, _ = ?rhs => exact rhs end).
Definition real_pole (c:C)(x:J):left x (joinl c)=right x (joinl c) :=
  from_chart x _ _ (CDEulerCoordinates.CDEulerCoordinates.euler_real c) (CDEulerCoordinates.CDEulerCoordinates.cd_real c x).
Definition imaginary_pole (b:C)(x:J):left x (joinr b)=right x (joinr b) :=
  from_chart x _ (functor_susp (sgop_s1 (HopfStage.complex_conj
      (sgop_s1 (HopfStage.complex_conj b) (HopfStage.complex_conj b)))) o
      (susp_neg C o functor_susp HopfStage.complex_conj))
    (CDEulerCoordinates.CDEulerCoordinates.euler_imaginary b) (CDEulerCoordinates.CDEulerCoordinates.cd_imaginary b x).
Definition mixed := forall (a b:C)(x:J),
  ap (left x) (jglue a b) @ imaginary_pole b x=real_pole a x @ ap (right x) (jglue a b).
Definition projected_product_join (h:mixed)(a x:J):left x a=right x a :=
  Join_ind_FlFr (left x) (right x) (fun c=>real_pole c x) (fun c=>imaginary_pole c x)
    (fun u v=>h u v x) a.
Local Definition read_input (a x:J)(z:Y)(pz:rd z=draw x)
  (cmp:rd (CDProjectiveRotations.CDProjectiveRotations.euler two_point_origin a z)=draw (jp a x)):left x a=right x a.
Proof.
  refine (sphere_read a (eta (basis x)) @ ap cover (_ @ cmp @ (read_product a x)^)).
  exact (ap (fun w:Y=>rd (CDProjectiveRotations.CDProjectiveRotations.euler two_point_origin a w))
    (ap chart (eta_read x @ pz^) @ chart_read z)).
Defined.
End Comparison.
Section SphereCoordinates.
Context `{Univalence}.
Local Notation C:=(psphere@{Set} 1).
Local Notation A:=(psphere@{Set} 3).
Local Notation basis:=HopfStage.join_circles_sphere3.
Local Notation mu:=(@hspace_op A HopfStage.sphere3_hspace).
Local Notation q:=(CDProjectiveCover.CDProjectiveCover.double_cover o CDProjectiveHopfWeyl.CDProjectiveHopfWeyl.S.eta).
Definition euler_north (a:A):CDProjectiveRotations.CDProjectiveRotations.projective_euler a (CDProjectiveCover.CDProjectiveCover.double_cover North)=q a.
Proof.
  revert a. equiv_intro (pointed_equiv_equiv basis) v.
  exact (north_from_chart v (CDEulerOrbit.CDEulerOrbit.north_orbit v)).
Defined.
Definition projected_product (h:mixed)(a x:A):
  CDProjectiveRotations.CDProjectiveRotations.projective_euler a (q x)=q (mu a x).
Proof.
  revert x. equiv_intro (pointed_equiv_equiv basis) v.
  revert a. equiv_intro (pointed_equiv_equiv basis) w.
  exact (projected_product_join h w v).
Defined.
Definition projected_input
  (h:forall a x,CDEulerHopfInput.CDEulerHopfInput.action a x=
    CDProjectiveHopfWeyl.CDProjectiveHopfWeyl.picture C C sgop_s1 (fun u:C=>isequiv_hspace_right_op u)
      (@hspace_op (pjoin C C) HopfStage.join_circle_hspace a x)) (a x:A):
    CDProjectiveRotations.CDProjectiveRotations.projective_euler a (q x)=q (mu a x).
Proof.
  revert x. equiv_intro (pointed_equiv_equiv basis) v.
  revert a. equiv_intro (pointed_equiv_equiv basis) w.
  exact (read_input w v (CDEulerHopfInput.CDEulerHopfInput.input v) (CDEulerHopfInput.CDEulerHopfInput.input_read v) (h w v)).
Defined.
End SphereCoordinates.
End CDEulerComparison.
