From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Homotopy Require Import Join.
Require Import ProjectivePlane UniversalAxis AngularAnchor AngularMarkPaths EndpointMarkBeta
 ProjectedPolarMarks PolarEndpointMarks RecenteredRay PolygonMarkedChart.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module MarkedEndpointTransport.
Module M:=AngularMarkPaths.AngularMarkPaths.
Module P:=ProjectedPolarMarks.ProjectedPolarMarks.
Module I:=PolarEndpointMarks.PolarEndpointMarks.
Module R:=RecenteredRay.RecenteredRay.
Module B:=EndpointMarkBeta.EndpointMarkBeta.
Section Transport.
Context `{Univalence}(T:two_point_sets).
Let A:=polar_coeff T.
Let b:=point A.
Let h:=polar_halfturn T.
Let base:A->polar_base:=fun k=>@exist two_point_sets polar_coeff T k.
Let E:=fun k:A=>M.endpoints (concat h:(b=k)->(b=k)).
Let Y:=fun m:I.marks T=>polar_sphere(base m.1).
Let sec:forall m:I.marks T,Bool->Y m:=fun m bit=>joinr(P.read T bit m.1 m.2).
Definition adjust {k l:A}{m:E k}{v:E l}(p:k=l)(q:transport E p m=v)(x:Y(k;m)):
 transport Y (path_sigma' E p q) x=transport polar_sphere (ap base p) x.
Proof. destruct p,q. reflexivity. Defined.
Definition compute {k l:A}{m:E k}{v:E l}(p:k=l)(q:transport E p m=v)(bit:Bool)
 (u:P.read T bit k m @ p=P.read T bit l v)
 (square:P.moving (P.read T bit) p m @ ap (P.read T bit l) q =
    P.following (P.read T bit k m) p @ u):
 apD (fun w=>sec w bit) (path_sigma' E p q) =
 adjust p q (sec (k;m) bit) @ (R.trace T p (P.read T bit k m) @ ap joinr u).
Proof.
 destruct p,q. cbn [apD adjust P.moving R.trace ap] in *. 
 refine ((concat_1p _)^ @ _). apply (ap (concat 1)).
 refine (ap (ap joinr) square @ ap_pp joinr _ _) || idtac.
Defined.
Context (k:A)(n s:b=k)(t:h@n=s)(an as_:b=b)(v:h@an=as_)
 (u:n@n^=an)(w:s@n^=as_)(square:AngularAnchor.AngularAnchor.recenter_cross h n s t @ w=ap (concat h) u @ v).
Let path:=M.chosen T k n s t an as_ v u w square.
Let m:E k:=(n;(s;t)).
Let lift:=M.slide T n^ n s t @ M.both (concat h) _ _ _ _ _ _ u w square.
Let fmark:=P.final_mark T k n s t an as_ v u w.
Definition reading (bit:Bool):
 apD (fun z=>sec z bit) path = adjust n^ lift (sec (k;m) bit) @
 (based_polar_sphere T k n (sec (k;m) bit) @ ap joinr (fmark bit)).
Proof.
 refine (compute n^ lift bit (fmark bit) _ @ _).
 - unfold lift. rewrite ap_pp, concat_p_pp, P.slide.
   destruct bit; cbn [P.on_translated]; rewrite concat_p1; apply (ap (concat _)).
   all: first [exact (fst (B.both_beta _ _ _ _ _ _ _ _ _ square))|exact (snd (B.both_beta _ _ _ _ _ _ _ _ _ square))].
 - apply ap. apply (ap (fun a=>a @ _)). symmetry. apply R.recentered.
Defined.
End Transport.
End MarkedEndpointTransport.
