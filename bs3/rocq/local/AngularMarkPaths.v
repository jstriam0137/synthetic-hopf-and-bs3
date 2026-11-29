From HoTT Require Import Basics Types Pointed Truncations.
Require Import ProjectivePlane UniversalAxis AngularAnchor PolarEndpointMarks.
Local Open Scope path_scope.
Module AngularMarkPaths.
Module M:=PolarEndpointMarks.PolarEndpointMarks.
Definition endpoints {A:Type}(op:A->A):={n:A & {s:A & op n=s}}.
Definition both {A:Type}(op:A->A)(n s n' s':A)(u:op n = s)(v:op n' = s')(p:n = n')(q:s = s')
 (square:u@q=ap op p@v):(n;(s;u))=(n';(s';v)):>endpoints op.
Proof.
 destruct p,q. change (u @ 1=1 @ v) in square.
exact (ap (fun t:op n=s=>(n;(s;t)):endpoints op) ((concat_p1 u)^ @ square @ concat_1p v)).
Defined.
Definition unique_square {A:Type}(a b c:A)(h:a=b)(n:b=c)(s:a=c)(t:h@n=s):
 t @ (concat_p1 s)^ =
 ap (concat h) (concat_p1 n)^ @
 (concat_p_pp h n (idpath c) @ ap (fun z=>z@1) t).
Proof. destruct t,n,h. reflexivity. Defined.
Section Polar.
Context `{Univalence}(T:two_point_sets).
Let A:=polar_coeff T.
Let b:=point A.
Let op:=polar_halfturn T.
Let E:=fun k:A=>endpoints (concat op : (b=k)->(b=k)).
Definition translated {k l:A}(p:k=l)(n s:b=k)(t:op@n=s): E l:=
 (n@p;(s@p;concat_p_pp op n p @ ap (fun z=>z@p) t)).
Definition slide {k l:A}(p:k=l)(n s:b=k)(t:op@n=s):
 transport E p (n;(s;t))=translated p n s t.
Proof.
 destruct p. apply (both (concat op) n s (n@1) (s@1) t _ (concat_p1 n)^ (concat_p1 s)^).
 apply unique_square.
Defined.
Definition chosen (k:A)(n s:b=k)(t:op@n=s)(an as_:b=b)(v:op@an=as_)
 (u:n@n^=an)(w:s@n^=as_)(square:AngularAnchor.AngularAnchor.recenter_cross op n s t @ w=ap (concat op) u @ v):
 (k;(n;(s;t)))=(b;(an;(as_;v))):>M.marks T.
Proof.
 refine (path_sigma' E n^ (slide n^ n s t @ _)).
 exact (both (concat op) _ _ _ _ _ _ u w square).
Defined.
End Polar.
End AngularMarkPaths.
