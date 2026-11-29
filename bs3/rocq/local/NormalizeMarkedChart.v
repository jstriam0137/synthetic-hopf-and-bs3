From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Homotopy Require Import Join.
Require Import ProjectivePlane UniversalAxis AngularAnchor AngularMarkPaths ProjectedPolarMarks
 PolarEndpointMarks MarkedEndpointTransport PolygonMarkedChart TwoMarkedCharts.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module NormalizeMarkedChart.
Module A:=AngularMarkPaths.AngularMarkPaths.
Module E:=MarkedEndpointTransport.MarkedEndpointTransport.
Module P:=ProjectedPolarMarks.ProjectedPolarMarks.
Module I:=PolarEndpointMarks.PolarEndpointMarks.
Module M:=TwoMarkedCharts.TwoMarkedCharts.
Definition change_transport {Y W:Type}(f g:Y->W)(adjust:f==g){x z:Y}{a t:W}
 (p:x=z)(h:g x=a)(ng:a=t)(ang:g z=t)(beta:h @ ng=ap g p @ ang):
 (adjust x @ h) @ ng=ap f p @ (adjust z @ ang).
Proof.
 rewrite concat_pp_p, beta, (concat_p_pp (adjust x)), <- (concat_Ap adjust p). apply concat_pp_p.
Defined.
Section GlobalMarks.
Context `{Univalence}{X:Type}(src:Bool->X).
Definition Y (i:I.index):=polar_sphere(I.base i).
Definition dst (i:I.index)(bit:Bool):Y i:=joinr(P.read i.1 bit i.2.1 i.2.2).
Definition global:=M.maps Y src dst.
Definition in_one (T:two_point_sets)
 (x:M.maps (fun m:I.marks T=>Y(T;m)) src (fun m=>dst(T;m))):global:=((T;x.1);x.2).
Definition in_normalized
 (x:M.maps (fun T:two_point_sets=>Y(T;I.normalized T)) src (fun T=>dst(T;I.normalized T))):global:=
 ((x.1;I.normalized x.1);x.2).
Context (T:two_point_sets).
Let F:=fun m:I.marks T=>Y(T;m).
Let target:=fun m:I.marks T=>dst(T;m).
Let D:=polar_coeff T.
Let b:=point D.
Context (k:D)(n s:b=k)(t:polar_halfturn T@n=s)(an as_:b=b)(v:polar_halfturn T@an=as_)
 (u:n@n^=an)(w:s@n^=as_)(square:AngularAnchor.AngularAnchor.recenter_cross (polar_halfturn T) n s t @ w=ap (concat (polar_halfturn T)) u @ v).
Let l:I.marks T:=(k;(n;(s;t))).
Let l':I.marks T:=(b;(an;(as_;v))).
Let q:=A.chosen T k n s t an as_ v u w square.
Let qq:=A.slide T n^ n s t @ A.both _ _ _ _ _ _ _ u w square.
Let base:=based_polar_path T k n.
Let fmark:=P.final_mark T k n s t an as_ v u w.
Context (f:X<~>F l)(g:X<~>F l')(nf:forall z,f(src z)=target l z)(ng:forall z,g(src z)=target l' z)
 (h:forall x,transport polar_sphere base (f x)=g x).
Context (beta:forall bit,h(src bit) @ ng bit=ap (transport polar_sphere base) (nf bit) @
 (based_polar_sphere T k n (target l bit) @ ap joinr (fmark bit))).
Definition normalized:in_one T (l;(f;nf))=in_one T (l';(g;ng)).
Proof.
 apply ap. refine (M.matches F src target q f g nf ng (fun x=>E.adjust T n^ qq (f x) @ h x) _).
 intro bit. rewrite (E.reading T k n s t an as_ v u w square bit).
 apply change_transport. apply beta.
Defined.
End GlobalMarks.
End NormalizeMarkedChart.
