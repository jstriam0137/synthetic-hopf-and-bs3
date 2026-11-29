From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Homotopy Require Import Join.
Require Import ProjectivePlane UniversalAxis.
Require FlagAngleTransport OrientedDiagonalChart OrientedCapComparison AngleAtPoles
 NormalizedGeometricRay TwoMarkedCharts NormalizeMarkedChart CalibratedChartAgreement.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module NormalizedMarkedRays.
Module A:=FlagAngleTransport.FlagAngleTransport.
Module D:=OrientedDiagonalChart.OrientedDiagonalChart.
Module C:=OrientedCapComparison.OrientedCapComparison.
Module E:=AngleAtPoles.AngleAtPoles.
Module R:=NormalizedGeometricRay.NormalizedGeometricRay.
Module N:=NormalizeMarkedChart.NormalizeMarkedChart.
Module I:=N.I.
Module M:=TwoMarkedCharts.TwoMarkedCharts.
Module K:=CalibratedChartAgreement.CalibratedChartAgreement.
Local Definition close {A B:Type}(f:A->B){v t w:A}{u:B}
 (h:u=f v)(q:v=t)(e:t=w)(n:u=f t)(ep:f t=f w)
 (r:h @ ap f q = n)(s:ap f e = ep):h @ ap f (q @ e) = n @ ep.
Proof. rewrite ap_pp,<-concat_pp_p,r,s. reflexivity. Defined.

Section Labels.
Universe i.
Context `{Univalence}.
Local Notation labels:=two_point_sets@{i Set Set Set}.
Definition Y (T:labels):Set:=polar_sphere(A.based T).
Definition dst (T:labels)(b:Bool):Y T:=N.dst (T;I.normalized T) b.
Definition angular (T:labels):Join T.1 (Join Bool T.1)<~>Y T:=
 equiv_functor_join (equiv_idmap:T.1<~>T.1) (A.canonical T).
Definition endpoint (T:labels)(b:Bool):R.normal_angle T b=dst T b.
Proof. destruct b.
 - exact (ap joinr (E.endpoint T (polar_swap T) true)).
 - exact (ap joinr (E.endpoint T (polar_swap T) false)).
Defined.
Definition equatorial_path (T:labels){v w:polar_circle(A.based T)}(t:v=w):
 ap (D.switch_poles(A.based T)) (ap joinr t)=ap joinr t.
Proof. destruct t. reflexivity. Defined.
Definition switched_endpoint (T:labels)(b:Bool):
 ap (D.switch_poles(A.based T)) (endpoint T b)=endpoint T b.
Proof. destruct b; apply equatorial_path. Defined.
Definition adjust {T U:labels}(p:T=U)(z:Y T):
 transport Y p z=transport polar_sphere (ap A.based p) z.
Proof. destruct p. reflexivity. Defined.

Definition at_endpoint {T U:labels}(p:T=U)(bit:Bool){z:Y T}{w:Y U}
 (n:z=R.normal_angle T bit)(d:w=R.normal_angle U bit)
 (h:transport polar_sphere (ap A.based p) z=D.switch_poles(A.based U) w)
 (ray:h @ ap (D.switch_poles(A.based U)) d=
   ap (transport polar_sphere (ap A.based p)) n @ R.label_ray p bit):
 (adjust p z @ h) @ ap (D.switch_poles(A.based U)) (d @ endpoint U bit)=
 ap (transport Y p) (n @ endpoint T bit) @ apD (fun S=>dst S bit) p.
Proof.
 destruct p. cbn [adjust R.label_ray ap apD transport] in ray |- *.
 change (h @ ap (D.switch_poles(A.based T)) d=ap idmap n @ 1) in ray.
 rewrite ap_idmap,concat_p1 in ray.
 change ((1 @ h) @ ap (D.switch_poles(A.based T)) (d @ endpoint T bit)=
    ap idmap (n @ endpoint T bit) @ 1).
 refine (ap (fun k=>k @ _) (concat_1p h) @ _).
 refine (close (D.switch_poles(A.based T)) h d (endpoint T bit) n (endpoint T bit) ray (switched_endpoint T bit) @ _).
 exact ((concat_p1 _ @ ap_idmap _)^).
Defined.

Context {X:Set}(src:Bool->X).
Definition marked (T:labels)(f:X<~>Join T.1(Join Bool T.1))
 (n:forall b,f(src b)=joinr(joinl b)):M.maps Y src dst:=
 (T;(angular T oE f;fun b=>ap (angular T) (n b) @ endpoint T b)).
Definition switched (m:M.maps Y src dst):M.maps Y src dst:=
 (m.1;(D.switch_poles(A.based m.1) oE m.2.1; fun b=>ap (D.switch_poles(A.based m.1)) (m.2.2 b))).
Context {T U:labels}(p:T=U)(f:X<~>Join T.1(Join Bool T.1))(g:X<~>Join U.1(Join Bool U.1)).
Context (h:C.axial_geometry p f==C.diagonal_geometry (U:=U) g)
 (n:forall b,f(src b)=joinr(joinl b))(d:forall b,g(src b)=joinr(joinl b))
 (at_ray:forall b,h(src b)=R.axial_ray p b (n b) @ (R.diagonal_ray b (d b))^).
Definition matching:marked T f n=switched (marked U g d).
Proof.
 refine (M.matches Y src dst p (angular T oE f) (D.switch_poles(A.based U) oE (angular U oE g))
   (fun b=>ap (angular T) (n b) @ endpoint T b)
   (fun b=>ap (D.switch_poles(A.based U)) (ap (angular U) (d b) @ endpoint U b))
   (fun x=>adjust p _ @ C.compare_geometry p f g h x) _).
 intro b. refine (at_endpoint p b (ap (angular T) (n b)) (ap (angular U) (d b)) _ _).
 exact (R.compare p f g h (src b) b (n b) (d b) (at_ray b) @
   ap (concat _) (R.label_ray_computes p b)).
Defined.
Definition middle:
 N.in_normalized src (marked T f n)=K.switch src (N.in_normalized src (marked U g d)):=
 ap (N.in_normalized src) matching.
End Labels.
End NormalizedMarkedRays.
