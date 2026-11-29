Require CDEulerCoordinates.
From HoTT Require Import Basics Types Cubical.PathSquare Homotopy.Join Homotopy.Suspension Spaces.Spheres.
Require CDExteriorCancellation CDEulerExterior CDJoinedCorrection CDNormalizerCentralRectangle
  CDEulerHopfInput CDEulerWeightedRows.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module CDNormalizerExteriorReading.

Local Definition identity {X Y:Type}(f:X->Y){u v:X}(p:u=v){p':f u=f v}(a:ap f p=p'):
  sq_GGGG 1 1 a a (sq_ap f (sq_path (equiv_p1_1q (idpath p))^))=sq_1G (idpath p').
Proof. destruct a,p. reflexivity. Defined.
Section Read.
Context {X Y K L:Type}(f:X->Y){n s:X}(arc:K->n=s)(coord:K->L)
    (mer:L->f n=f s)(beta:forall k,ap f (arc k)=mer (coord k)).
Definition read_strip {u:n = n}{v:s=s}(un:u=1)(vs:v=1)
    {a b:n=s}{k k':K}(l:a=arc k)(r:b=arc k')(angle:k=k')
    (z:PathSquare u v a b)
    (raw:z=sq_path (CDEulerExterior.CDEulerExterior.flagged un vs (l @ ap arc angle @ r^))^):
  sq_GGGG (ap (ap f) un) (ap (ap f) vs)
    (ap (ap f) l @ beta k) (ap (ap f) r @ beta k') (sq_ap f z)=
    sq_1G (ap mer (ap coord angle)).
Proof.
  rewrite raw. clear raw z. revert u un. refine (paths_ind_r _ _ _).
  revert v vs. refine (paths_ind_r _ _ _).
  revert a l. refine (paths_ind_r _ _ _).
  revert b r. refine (paths_ind_r _ _ _).
  destruct angle. cbn [ap inverse].
  rewrite (concat_1p (beta k)).
  rewrite CDEulerExterior.CDEulerExterior.flagged_11.
  exact (identity f (arc k) (beta k)).
Defined.
End Read.
Local Definition rebase_two {X:Type}{n s:X}{u:n = n}{v:s=s}{a b aa bb aaa bbb:n=s}
  (un:u=1)(vs:v=1)(l:a=aa)(r:b=bb)(l':aa=aaa)(r':bb=bbb)(z:PathSquare u v a b):
  sq_GGGG un vs (l@l') (r@r') z=
  sq_GGGG un vs l' r' (sq_GGGG 1 1 l r z).
Proof. destruct l,r,l',r'. reflexivity. Defined.
Definition post_cylinder {X T V:Type}(j:T->V){f g:X->T}(h:f==g){x y:X}(e:x=y):
  sq_GGGG 1 1 (ap_compose f j e) (ap_compose g j e)
    (CDExteriorCancellation.CDExteriorCancellation.cylinder (fun z=>ap j (h z)) e)=sq_ap j (CDExteriorCancellation.CDExteriorCancellation.cylinder h e).
Proof. destruct e. exact (CDNormalizerCentralRectangle.CDNormalizerCentralRectangle.frozen j (h x)). Defined.
Section Cylinder.
Context {X Y K L:Type}(f:X->Y){n s:X}(arc:K->n=s)(coord:K->L)
    (mer:L->f n=f s)(beta:forall k,ap f (arc k)=mer (coord k)).
Definition projected_strip {u:n = n}{v:s=s}(un:u=1)(vs:v=1)
    {a b:n=s}{k k':K}(l:a=arc k)(r:b=arc k')(angle:k=k')
    (z:PathSquare u v a b)
    (raw:z=sq_path (CDEulerExterior.CDEulerExterior.flagged un vs (l @ ap arc angle @ r^))^)
    {lo hi:f n=f s}(ll:lo=ap f a)(rr:hi=ap f b)
    (cyl:PathSquare (ap f u) (ap f v) lo hi)
    (read:sq_GGGG 1 1 ll rr cyl=sq_ap f z):
  sq_GGGG (ap (ap f) un) (ap (ap f) vs)
    (ll @ (ap (ap f) l @ beta k)) (rr @ (ap (ap f) r @ beta k')) cyl=
    sq_1G (ap mer (ap coord angle)).
Proof.
  refine (rebase_two _ _ _ _ _ _ cyl @ ap (sq_GGGG _ _ _ _) read @ _).
  exact (read_strip f arc coord mer beta un vs l r angle z raw).
Defined.
End Cylinder.
Local Notation Q:=(Join@{Set Set Set} Bool Bool).
Local Notation Y:=(Join@{Set Set Set} Bool Q).
Local Notation T:=(Sphere@{Set} 1).
Definition reverse_arc (q:Q):zigzag false true q=(CDEulerHopfInput.CDEulerHopfInput.arc q)^.
Proof. unfold CDEulerHopfInput.CDEulerHopfInput.arc,zigzag. rewrite inv_pp,inv_V. reflexivity. Defined.
Definition minus_arc q:ap CDEulerHopfInput.CDEulerHopfInput.read (zigzag false true q)=(merid (CDEulerCoordinates.CDEulerCoordinates.read q))^:=
  ap (ap CDEulerHopfInput.CDEulerHopfInput.read) (reverse_arc q) @ ap_V CDEulerHopfInput.CDEulerHopfInput.read (CDEulerHopfInput.CDEulerHopfInput.arc q) @ ap inverse (CDEulerHopfInput.CDEulerHopfInput.arc_read q).
Definition positive:=@read_strip Y (Susp T) Q T CDEulerHopfInput.CDEulerHopfInput.read (joinl true) (joinl false)
    CDEulerHopfInput.CDEulerHopfInput.arc CDEulerCoordinates.CDEulerCoordinates.read merid CDEulerHopfInput.CDEulerHopfInput.arc_read.
Definition negative:=@read_strip Y (Susp T) Q T CDEulerHopfInput.CDEulerHopfInput.read (joinl false) (joinl true)
    (zigzag false true) CDEulerCoordinates.CDEulerCoordinates.read (fun c:T=>(merid c)^) minus_arc.
Definition positive_cylinder:=@projected_strip Y (Susp T) Q T CDEulerHopfInput.CDEulerHopfInput.read (joinl true) (joinl false)
    CDEulerHopfInput.CDEulerHopfInput.arc CDEulerCoordinates.CDEulerCoordinates.read merid CDEulerHopfInput.CDEulerHopfInput.arc_read.
Definition negative_cylinder:=@projected_strip Y (Susp T) Q T CDEulerHopfInput.CDEulerHopfInput.read (joinl false) (joinl true)
    (zigzag false true) CDEulerCoordinates.CDEulerCoordinates.read (fun c:T=>(merid c)^) minus_arc.
Local Definition move_pair {X:Type}{x y z:X}{l l':x=y}{r r' r'':y=z}{p:x=z}
  (a:p=l@r)(b:l=l')(c:r=r')(d:r'=r''):
  (a @ whiskerL l c) @ (b @@ d) = a @ (b @@ (c@d)).
Proof. revert p a. refine (paths_ind_r _ _ _). destruct b,c,d,l,r. reflexivity. Defined.
Local Definition edge_law (f:Q->Q)(q:Q):
  CDJoinedCorrection.CDJoinedCorrection.normalized_beta (idmap:Bool->Bool) f true false q =
    ap_pp _ _ _ @ (functor_join_beta_jglue idmap f true q @@
      (ap_V _ _ @ ap inverse (functor_join_beta_jglue idmap f false q))) :=
  move_pair _ _ _ _.
Local Definition rewr {X:Type}{a b c:X}(w:b=c)(e:a=b):
  internal_paths_rew_r (fun z=>z=c) w e=e@w.
Proof. destruct e. exact (concat_1p _)^. Defined.
Definition real_row (f:Q->Q)(q:Q): CDEulerWeightedRows.CDEulerWeightedRows.read_arc f q=
  ap_compose (functor_join idmap f) CDEulerHopfInput.CDEulerHopfInput.read (CDEulerHopfInput.CDEulerHopfInput.arc q) @
  (ap (ap CDEulerHopfInput.CDEulerHopfInput.read) (CDJoinedCorrection.CDJoinedCorrection.normalized_beta idmap f true false q) @ CDEulerHopfInput.CDEulerHopfInput.arc_read (f q)).
Proof.
  rewrite edge_law. unfold CDEulerWeightedRows.CDEulerWeightedRows.read_arc.
  apply rewr.
Defined.
End CDNormalizerExteriorReading.
