From HoTT Require Import Basics Types Pointed Truncations.
Require Import ProjectivePlane UniversalAxis PolarAssembly SpinAxis.
Require FlagFrameIsotopy InverseFoldAtPole.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module TwoMarkedCharts.
Section Marks.
Context {I X:Type}(Y:I->Type)(at_source:Bool->X)(at_target:forall i,Bool->Y i).
Definition maps:={i:I & {f:X<~>Y i & forall b,f(at_source b)=at_target i b}}.
Context `{Funext}.
Definition matches {i j:I}(p:i=j)(f:X<~>Y i)(g:X<~>Y j)
 (n:forall b,f(at_source b)=at_target i b)(m:forall b,g(at_source b)=at_target j b)
 (h:forall x,transport Y p (f x)=g x)
 (beta:forall b,h(at_source b) @ m b=ap (transport Y p) (n b) @ apD (fun k=>at_target k b) p):
 (i;(f;n))=(j;(g;m)):>maps.
Proof.
 destruct p. refine (ap (fun z=>@exist I _ i z) _).
 pose (q:=path_equiv (path_forall f g h):f=g). refine (path_sigma' _ q _).
 apply path_forall. intro b.
 assert (t:transport (fun e:X<~>Y i=>forall b,e(at_source b)=at_target i b) q n b =
  (ap (fun e:X<~>Y i=>e(at_source b)) q)^ @ n b).
 { generalize q. intros p. destruct p. exact (concat_1p _)^. }
 refine (t @ _). 
 pose proof (InverseFoldAtPole.InverseFoldAtPole.coordinate f g h (at_source b)) as hq.
 change (ap (fun e:X<~>Y i=>e(at_source b)) q=h(at_source b)) in hq. rewrite hq.
 pose proof (beta b) as a. cbn [apD transport] in a.
 change (h (at_source b) @ m b=ap idmap (n b) @ 1) in a. rewrite ap_idmap,concat_p1 in a.
 rewrite <- a. apply concat_V_pp.
Defined.
End Marks.
Section Charts.
Universe u.
Context `{Univalence}{I:Type}(base:I->polar_base@{u Set Set Set}){X:Set}(r:X->X)
 (src:Bool->X)(move:r(src true)=src false)(conn:IsConnected(Tr 1) X).
Let Y:=fun i=>polar_sphere(base i).
Context (dst:forall i,Bool->Y i)(step:forall i,polar_antipode(base i)(dst i true)=dst i false).
Let R:=maps Y src dst.
Definition law (a:R)(c:a.2.1 o r==polar_antipode(base a.1) o a.2.1):=
 ap a.2.1 move @ a.2.2 false = c (src true) @ ap (polar_antipode(base a.1)) (a.2.2 true) @ step a.1.
Definition compare (a d:R)(same:a=d)(c:a.2.1 o r==polar_antipode(base a.1) o a.2.1)
 (e:d.2.1 o r==polar_antipode(base d.1) o d.2.1)(lc:law a c)(le:law d e)(v:axis_frames r):
 chart_to_plane ((base a.1;(a.2.1;c)):polar_chart X r) v=
 chart_to_plane ((base d.1;(d.2.1;e)):polar_chart X r) v.
Proof.
 destruct same.
 refine (FlagFrameIsotopy.polar_compare_charts r (src true) conn (base a.1) a.2.1 a.2.1
  (fun z=>ap tr(c z)) (fun z=>ap tr(e z)) 1 _ v).
 cbn [transport]. apply ap. 
 exact (cancelR _ _ _ (cancelR _ _ _ (lc^ @ le))).
Defined.
End Charts.
End TwoMarkedCharts.
