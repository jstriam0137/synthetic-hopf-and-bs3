From HoTT Require Import Basics Types Pointed.
From HoTT.Homotopy Require Import Join Suspension HSpace HSpaceS1.
From HoTT.Spaces Require Import Spheres.
Require Import ProjectivePlane.
Require HopfStage CDProjectiveRotations CDProjectiveHopfWeyl CDEulerCoordinates CDTransverseHemisphere.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Set Universe Minimization ToSet.

Module CDEulerOrbit.
Local Notation C:=(psphere@{Set} 1).
Local Notation Q:=(Join@{Set Set Set} Bool Bool).
Local Notation O2:=two_point_origin@{Set Set Set _}.
Local Notation m:=sgop_s1.
Local Notation bar:=HopfStage.complex_conj.
Section Orbit.
Context `{Univalence}.
Local Notation U:=PlaneCofiber.U.
Definition weighted_edge (t:two_point_sets)(a b:C)(i:U t):
  ap (fun u=>CDProjectiveRotations.CDProjectiveRotations.euler t u (joinl i)) (jglue a b)=
  ap (functor_join idmap (CDProjectiveRotations.CDProjectiveRotations.rotate t (m a (bar b)))) (CDProjectiveRotations.CDProjectiveRotations.Xsweep t (joinl i))^.
Proof.
  unfold CDProjectiveRotations.CDProjectiveRotations.euler. rewrite Join_rec_beta_jglue.
  unfold CDProjectiveRotations.CDProjectiveRotations.edge.
  let rhs:=lazymatch goal with |- _ = ?rhs => constr:(rhs) end in
  let ty:=type of (CDProjectiveRotations.CDProjectiveRotations.Xsweep t (joinl i)) in lazymatch ty with ?xx = _ =>
  change ((ap (fun _:C=>joinl i) (CDProjectiveRotations.CDProjectiveRotations.phase_sum a (bar b))^ @ (1 @ 1)) @
    (ap (functor_join idmap (CDProjectiveRotations.CDProjectiveRotations.rotate t (m a (bar b)))) ((CDProjectiveRotations.CDProjectiveRotations.Xsweep t (joinl i))^ @ 1) @
     ((1 @ 1)^ @ ap (fun _:C=>xx) (CDProjectiveRotations.CDProjectiveRotations.phase_difference a (bar b)))) = rhs) end.
  rewrite !ap_const. repeat rewrite concat_1p. repeat rewrite concat_p1. reflexivity.
Defined.
End Orbit.

Section Readout.
Context `{Univalence}.
Let Y:=Join@{Set Set Set} Bool Q.
Let rd:Y->psphere@{Set} 2:=functor_susp CDEulerCoordinates.CDEulerCoordinates.read o join_to_susp Q.
Let Z (c:C):Y->Y:=functor_join idmap (CDProjectiveRotations.CDProjectiveRotations.rotate O2 c).
Let F (c:C):psphere@{Set} 2->psphere@{Set} 2:=functor_susp (m (bar c)).
Local Definition axis_naturality (f:Q->Q)(g:C->C)(hg:forall x,CDEulerCoordinates.CDEulerCoordinates.read (f x)=g (CDEulerCoordinates.CDEulerCoordinates.read x))
  {i:Bool}(v:@joinl Bool Q true=joinl i)(p:i=false):
  ap rd (ap (functor_join idmap f) v) @ ap (fun j=>rd (joinl j)) p =
    ap (functor_susp g) (ap rd v @ ap (fun j=>rd (joinl j)) p).
Proof.
  destruct p^. rewrite (path_ishprop p 1). rewrite !concat_p1.
  refine ((ap_compose (functor_join idmap f) rd v)^ @ _ @ ap_compose rd (functor_susp g) v).
  pose (h:=CDEulerCoordinates.CDEulerCoordinates.read2_nat f g hg).
  exact ((concat_p1 _)^ @ concat_Ap h v @ concat_1p _).
Defined.
Let ra (u:C):IsEquiv (fun c=>m c u):=isequiv_hspace_right_op u.
Let ratio:=CDProjectiveHopfWeyl.CDProjectiveHopfWeyl.angle C C m ra.
Local Definition ratio_phase (a b:C):bar (m a (bar b))=ratio a b.
Proof.
  pose (t:=Build_Equiv C C (fun c=>m c a) (ra a)). apply (equiv_inj t).
  refine (_ @ (eisretr t b)^).
  change (m (bar (m a (bar b))) a=b).
  refine (ap (fun c=>m c a) (HopfStage.complex_conj_distr a (bar b)) @ _).
  refine (ap (fun s=>m (m s (bar a)) a) (CDProjectiveRotations.CDProjectiveRotations.bar_involution b) @ _).
  refine ((associative_sgop_s1 b (bar a) a)^ @ _).
  exact (ap (m b) (HopfStage.complex_left_inverse a) @ rightidentity_s1 _).
Defined.
Let draw:=CDProjectiveHopfWeyl.CDProjectiveHopfWeyl.picture C C m ra.
Local Notation J:=(Join@{Set Set Set} C C).
Let step:=ltac:(let w:=constr:(fun a b:C=>weighted_edge O2 a b true) in
  let t:=type of w in lazymatch t with forall a b, @ap _ ?T _ _ _ _ = _ =>
    unify T Y end; exact w).
Let action:J->Y:=ltac:(let t:=type of (step North North) in
  lazymatch t with (@ap _ _ ?f _ _ _ = _) => exact f end).
Let orbit (a:J):=rd (action a).
Let hn (a:C):orbit (joinl a)=draw (joinl a):=1.
Let hs (b:C):orbit (joinr b)=draw (joinr b):=
  ap (fun i:Bool=>rd (joinl i)) (ap10 CDProjectiveRotations.CDProjectiveRotations.origin_flip true).
Local Opaque CDProjectiveRotations.CDProjectiveRotations.edge CDProjectiveRotations.CDProjectiveRotations.square_sweep CDProjectiveRotations.CDProjectiveRotations.rotate CDProjectiveRotations.CDProjectiveRotations.Xsweep.
Definition north_orbit (a:J):orbit a=draw a.
Proof.
  refine (Join_ind_FlFr orbit draw hn hs _ a).
  intros u v. rename a into x,u into a,v into b. unfold hn,hs.
  rewrite concat_1p. unfold draw,CDProjectiveHopfWeyl.CDProjectiveHopfWeyl.picture. rewrite Join_rec_beta_jglue.
    unfold orbit.
    rewrite (ap_compose action rd).
    let face:=lazymatch goal with |- _ @ ?s = _ => constr:(s) end in
    refine (whiskerR (ap (ap rd) (step a b)) face @ _).
    lazymatch goal with |- ap _ (ap (functor_join _ ?f) ?v) @ ap _ ?p = _ =>
      refine (axis_naturality f _ (CDEulerCoordinates.CDEulerCoordinates.rotation_coordinate (m a (bar b))) v p @ _) end.
    refine (ap (ap (F (m a (bar b)))) CDTransverseHemisphere.CDTransverseHemisphere.selected_forward @ _).
    unfold F. rewrite functor_susp_beta_merid.
    exact (ap merid (rightidentity_s1 _ @ ratio_phase a b)).
Defined.
End Readout.
End CDEulerOrbit.
