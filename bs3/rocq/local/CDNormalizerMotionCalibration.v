Require CDNormalizerCarrierColumns CDNormalizerConeCoordinates.
(** Compare the spherical reading of the signed outer action with the
    geometric column after changing the literal Boolean sign map. *)
From HoTT Require Import Basics Types Cubical.PathSquare Homotopy.Join Homotopy.Join.TriJoin.
Require CDNormalizerCarrierLongitude CDNormalizerProjectivePoles CDEulerUniformSquare.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDNormalizerMotionCalibration.
Local Notation Q:=(Join@{Set Set Set} Bool Bool).
Local Notation Y:=(Join@{Set Set Set} Bool Q).
Local Notation F g:=(functor_join g (functor_join g (idmap:Bool->Bool))) (only parsing).
Definition info (f:Bool->Bool):={h:functor_join f f==idmap & forall i:Bool,h(joinl i)=zigzag (f i) i i}.
Local Definition move_mark (f:Bool->Bool)(s:f=negb)(i:Bool):
  ap (fun g:Bool->Bool=>F g (joinl i)) s^ @ zigzag (f i) i (@joinl Bool Bool i)=
  zigzag (negb i) i (joinl i).
Proof. destruct s. apply concat_1p. Defined.
Section Motion.
Context `{Funext}(f:Bool->Bool)(s:f=negb)(t:info f).
Let S:=CDNormalizerProjectiveSweep.CDNormalizerProjectiveSweep.sweep Bool f t.1 Bool.
Let move (y:Y):=ap (fun g:Bool->Bool=>F g y) s^ @ S y.
Local Definition pole (i:Bool):move (joinl i)=zigzag (negb i) i (@joinl Bool Bool i):=
  whiskerL _ (CDNormalizerProjectivePoles.CDNormalizerProjectivePoles.left Bool f t.1 Bool i i (t.2 i)) @ move_mark f s i.
Local Definition north:(move (joinl true))^=CDEulerUniformSquare.CDEulerUniformSquare.arc (@joinl Bool Bool true).
Proof. rewrite pole. unfold CDEulerUniformSquare.CDEulerUniformSquare.arc,zigzag. rewrite inv_pp,inv_V. reflexivity. Defined.
Local Definition south:(move (joinl false))^=(CDEulerUniformSquare.CDEulerUniformSquare.arc (@joinl Bool Bool false))^:=ap inverse (pole false).
Definition profile:CDNormalizerConeCoordinates.CDNormalizerConeCoordinates.native_type:=fun q=>
  sq_GGGG north south (ap_idmap (CDEulerUniformSquare.CDEulerUniformSquare.arc q)) (CDEulerUniformSquare.CDEulerUniformSquare.arc_flip (functor_join negb idmap) q)
    (sq_path (concat_Ap (fun y=>(move y)^) (CDEulerUniformSquare.CDEulerUniformSquare.arc q))^).
End Motion.
Local Definition tail {T V:Type}(j:T->V){x y z:T}(p:x=z)(q:y=z)
  {a:j x=j z}{b:j y=j z}(u:ap j p=a)(v:ap j q=b):ap j (p@q^)=a@b^.
Proof. rewrite ap_pp,ap_V. exact (u @@ ap inverse v). Defined.
Local Definition normal_tail {T V:Type}(j:T->V){x y z:T}(p:x=z)(q:y=z)
  {a:j x=j z}{b:j y=j z}(u:ap j p=a)(v:ap j q=b):
  tail j p q u v = CDNormalizerColumnLongitude.CDNormalizerColumnLongitude.J.pair_path j p q @ ap011 (fun s t=>s@t^) u v.
Proof. destruct u,v,p,q. reflexivity. Defined.
Local Definition inverse_mark {T:Type}{x y z:T}(p:x=z)(q:y=z){r:x=y}(d:r=p@q^):r^=q@p^.
Proof. rewrite d,inv_pp,inv_V. reflexivity. Defined.
Local Definition inverse_normal {T:Type}{x y z:T}(p:x=z)(q:y=z){r:x=y}(d:r=p@q^):
  inverse_mark p q d=ap inverse d @ (CDNormalizerCarrierLongitude.CDNormalizerCarrierLongitude.reverse_pair p q)^.
Proof. revert r d. refine (paths_ind_r _ _ _). destruct p,q. reflexivity. Defined.
Local Definition unit_nat {T:Type}{x y:T}{p q:x=y}(a:p=q):
  whiskerL 1 a @ concat_1p q=concat_1p p @ a.
Proof. destruct a,p. reflexivity. Defined.
Local Definition identity_pair {T:Type}{x y z:T}(p:x=z)(q:y=z):
  ap_idmap (p@q^)=CDNormalizerColumnLongitude.CDNormalizerColumnLongitude.J.pair_path idmap p q @ ap011 (fun s t=>s@t^) (ap_idmap p) (ap_idmap q).
Proof. destruct p,q. reflexivity. Defined.
Local Definition opposite {T V:Type}(j:T->V){x y z:T}(p:x=z)(q:y=z)
  {a:j x=j z}{b:j y=j z}(u:ap j p=a)(v:ap j q=b):ap j (p@q^)=(b@a^)^.
Proof. rewrite ap_pp,ap_V,u,v,inv_pp,inv_V. reflexivity. Defined.
Local Definition opposite_normal {T V:Type}(j:T->V){x y z:T}(p:x=z)(q:y=z)
  {a:j x=j z}{b:j y=j z}(u:ap j p=a)(v:ap j q=b):
  opposite j p q u v=(CDNormalizerColumnLongitude.CDNormalizerColumnLongitude.J.pair_path j p q @ ap011 (fun s t=>s@t^) u v) @ CDNormalizerCarrierLongitude.CDNormalizerCarrierLongitude.reverse_pair b a.
Proof. destruct u,v,p,q. reflexivity. Defined.
Local Definition change {T V:Type}{f g:T->V}{h j:f==g}(e:forall x,h x=j x)
  {x y:T}(p:x=y):
  sq_GGGG (e x) (e y) 1 1 (sq_path (concat_Ap h p)^)=sq_path (concat_Ap j p)^.
Proof. destruct p. cbn [concat_Ap ap]. generalize (e x). generalize (j x).
  intros a []. reflexivity. Defined.
Local Definition layers {T:Type}{a b c d:T}{l l' l'':a=b}{r r' r'':c=d}
  {p p':a=c}{q q' q'':b=d}(i:l=l')(j:r=r')(n:l'=l'')(s:r'=r'')(k:p=p')(m:q=q')(e:q'=q'')
  (z:PathSquare l r p q)(z':PathSquare l' r' p q)(w:sq_GGGG i j 1 1 z=z'):
  sq_GGGG (i@n) (j@s) k (m@e) z=sq_GGGG n s 1 e (sq_GGGG 1 1 k m z').
Proof. destruct i,j,n,s,k,m,e. exact w. Defined.
Section Literal.
Context `{Funext}(t:info negb).
Let plane:=CDNormalizerProjectiveSweep.CDNormalizerProjectiveSweep.S.P.plane Bool Bool Bool.
Let S:=CDNormalizerProjectiveSweep.CDNormalizerProjectiveSweep.sweep Bool negb t.1 Bool.
Let dec (y:Y):((1 @ S y)^)=(S y)^:=ap inverse (concat_1p (S y)).
Local Definition literal_left (i:Bool):
  CDNormalizerProjectivePoles.CDNormalizerProjectivePoles.left Bool negb t.1 Bool i i (t.2 i)=CDNormalizerCarrierLongitude.CDNormalizerCarrierLongitude.via t.1 t.2 i.
Proof.
  let a:=constr:(jglue (negb i) i) in let b:=constr:(jglue i i) in
  let u:=constr:(CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.plane_beta Bool Bool (negb i) i) in let v:=constr:(CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.plane_beta Bool Bool i i) in
  change ((1 @ ap (ap plane) (t.2 i)) @ tail plane a b u v =
    (ap (ap plane) (t.2 i) @ CDNormalizerColumnLongitude.CDNormalizerColumnLongitude.J.pair_path plane a b) @ ap011 (fun s r=>s@r^) u v).
  rewrite concat_1p,normal_tail. apply concat_p_pp.
Defined.
Local Definition pole_value (i:Bool):pole negb 1 t i=concat_1p (S (joinl i)) @ CDNormalizerCarrierLongitude.CDNormalizerCarrierLongitude.via t.1 t.2 i:=
  unit_nat (CDNormalizerProjectivePoles.CDNormalizerProjectivePoles.left Bool negb t.1 Bool i i (t.2 i)) @ whiskerL _ (literal_left i).
Local Definition north_value:north negb 1 t=dec (joinl true) @ CDNormalizerCarrierLongitude.CDNormalizerCarrierLongitude.north t.1 t.2.
Proof.
  refine (inverse_normal (jglue false (@joinl Bool Bool true)) (jglue true (joinl true)) (pole negb 1 t true) @ _).
  rewrite pole_value,ap_pp. apply concat_pp_p.
Defined.
Local Definition south_value:south negb 1 t=dec (joinl false) @ CDNormalizerCarrierLongitude.CDNormalizerCarrierLongitude.south t.1 t.2.
Proof. unfold south. rewrite pole_value. apply ap_pp. Defined.
Let mir:=functor_join negb (idmap:Bool->Bool).
Local Definition flip_value (q:Q):CDEulerUniformSquare.CDEulerUniformSquare.arc_flip mir q=
 (CDNormalizerColumnLongitude.CDNormalizerColumnLongitude.J.pair_path (functor_join negb mir) _ _ @ ap011 (fun s t=>s@t^)
   (functor_join_beta_jglue negb mir true q) (functor_join_beta_jglue negb mir false q))
 @ CDNormalizerCarrierLongitude.CDNormalizerCarrierLongitude.swapped (mir q):=opposite_normal _ _ _ _ _.
Local Opaque CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.columns CDNormalizerProjectiveSweep.CDNormalizerProjectiveSweep.disk CDNormalizerProjectiveSweep.CDNormalizerProjectiveSweep.disk_equator.
Definition literal (q:Q):profile negb 1 t q=CDNormalizerCarrierLongitude.CDNormalizerCarrierLongitude.raw t.1 t.2 q.
Proof.
  unfold profile,CDNormalizerCarrierLongitude.CDNormalizerCarrierLongitude.raw. rewrite north_value,south_value,flip_value.
  rewrite (identity_pair (jglue true q) (jglue false q)).
  refine (layers _ _ _ _ _ _ _ _ _ (change dec (CDEulerUniformSquare.CDEulerUniformSquare.arc q)) @ _).
  apply (ap (sq_GGGG _ _ _ _)).
  lazymatch goal with |- _ = ?rev (?read (?columns q) true false) =>
    pose proof (CDNormalizerColumnLongitude.CDNormalizerColumnLongitude.backward negb mir
      (fun i=>ap plane (t.1 (joinl i))) columns true false q) as beta end.
  cbv beta zeta delta [S plane mir CDNormalizerProjectiveSweep.CDNormalizerProjectiveSweep.sweep
    CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.actual CDNormalizerProjectiveSweep.CDNormalizerProjectiveSweep.columns
    CDNormalizerColumnLongitude.CDNormalizerColumnLongitude.motion CDNormalizerOuterCylinder.CDNormalizerOuterCylinder.sweep
    CDEulerUniformSquare.CDEulerUniformSquare.arc] in beta |- *.
  exact beta.
Defined.
End Literal.
Definition signed `{Funext} (f:Bool->Bool)(s:f=negb)(t:info f)(q:Q):
  profile f s t q=CDNormalizerCarrierLongitude.CDNormalizerCarrierLongitude.raw (transport info s t).1 (transport info s t).2 q.
Proof. revert f s t q. refine (paths_ind_r _ _ _). exact literal. Defined.
End CDNormalizerMotionCalibration.
