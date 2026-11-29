From HoTT Require Import Basics Types.
Require GeometryRayAlgebra.
Local Open Scope path_scope.
Module MarkedCoordinateMaps.
Definition maps {X Y:Type}(src:Bool->X)(dst:Bool->Y):=
 {f:X->Y & forall b,f(src b)=dst b}.
Definition compare {X Y:Type}{src:Bool->X}{dst:Bool->Y}(f g:maps src dst):=
 {h:f.1==g.1 & forall b,h(src b) @ g.2 b=f.2 b}.
Definition from_path {X Y:Type}{src:Bool->X}{dst:Bool->Y}{f g:maps src dst}(p:f=g):compare f g.
Proof. destruct p. exists (fun _=>1). intro b. apply concat_1p. Defined.
Definition to_path `{Funext}{X Y:Type}{src:Bool->X}{dst:Bool->Y}{f g:maps src dst}(p:compare f g):f=g.
Proof.
 destruct f as [f n], g as [g m], p as [h w]. cbn in h,w.
 refine (path_sigma' _ (path_forall f g h) _).
 apply path_forall. intro b.
 assert (transported:forall (g':X->Y)(q:f=g'),
   transport (fun k=>forall b,k(src b)=dst b) q n b=(ap10 q (src b))^ @ n b).
 { intros g' []. exact (concat_1p _)^. }
 refine (transported g _ @ _). rewrite ap10_path_forall, <- (w b). apply concat_V_pp.
Defined.
Definition post {X Y Z:Type}{src:Bool->X}{dst:Bool->Y}(k:Y->Z)(m:maps src dst):
 maps src (k o dst):=(k o m.1;fun b=>ap k (m.2 b)).
Definition pull {X Y Z:Type}{src:Bool->X}(dst:Bool->Y)(e:Y<~>Z)(m:maps src (e o dst)):
 maps src dst:=(e^-1 o m.1;fun b=>GeometryRayAlgebra.GeometryRayAlgebra.back e (dst b) (m.2 b)).
Definition post_pull `{Funext}{X Y Z:Type}{src:Bool->X}{dst:Bool->Y}(e:Y<~>Z)
 (m:maps src (e o dst)):post e (pull dst e m)=m.
Proof.
 apply to_path. exists (fun x=>eisretr e (m.1 x)). intro b.
 exact (GeometryRayAlgebra.GeometryRayAlgebra.forward e (dst b) (m.2 b))^.
Defined.
Definition pull_post `{Funext}{X Y Z:Type}{src:Bool->X}{dst:Bool->Y}(e:Y<~>Z)
 (m:maps src dst):pull dst e (post e m)=m.
Proof.
 apply to_path. exists (fun x=>eissect e (m.1 x)). intro b.
 refine (_ : eissect e (m.1 (src b)) @ m.2 b =
    ap e^-1 (ap e (m.2 b)) @ eissect e (dst b)).
 generalize (dst b) (m.2 b). intros z []. exact (concat_p1 _ @ (concat_1p _)^).
Defined.
Definition postcompose `{Funext}{X Y Z U:Type}{src:Bool->X}{dst:Bool->Y}
 (k:Y->Z)(l:Z->U)(m:maps src dst):post l (post k m)=post (l o k) m.
Proof. apply to_path. exists (fun _=>1). intro b.
 exact (concat_1p _ @ ap_compose k l (m.2 b)).
Defined.
Definition identity `{Funext}{X Y:Type}{src:Bool->X}{dst:Bool->Y}(m:maps src dst):
 post idmap m=m.
Proof. apply to_path. exists (fun _=>1). intro b. exact (concat_1p _ @ (ap_idmap _)^). Defined.
Definition relabel `{Funext}{X Y Z:Type}{src:Bool->X}{dst:Bool->Y}(u v:Y->Z)
  (w:u==v)(fixes:forall b,u(dst b)=v(dst b))(at_mark:forall b,w(dst b)=fixes b)
  (m:maps src dst):
 {h:(u o m.1)==(v o m.1) & forall b,h(src b) @ ap v (m.2 b)=ap u (m.2 b) @ fixes b}.
Proof.
 exists (fun x=>w (m.1 x)). intro b.
 exact ((concat_Ap w (m.2 b))^ @ whiskerL _ (at_mark b)).
Defined.
End MarkedCoordinateMaps.
