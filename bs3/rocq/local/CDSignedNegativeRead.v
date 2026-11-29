Require CDEulerCoordinates CDExteriorCancellation CDProjectiveRotations.
From HoTT Require Import Basics Types Pointed Homotopy.Join Homotopy.Suspension Spaces.Spheres.
Require CDEulerEdgeCylinder CDSignedNegativeExterior CDEulerHopfInput CDNormalizerReadBack.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDSignedNegativeRead.
Import CDEulerEdgeCylinder.CDEulerEdgeCylinder.
Local Definition distribute {A B X T:Type}(r:X->T)(f:B->X)(u:A->B)(v:A->X){a b:A}
  (p:a=b)(h:f (u a)=v a):
  ap r ((ap f (ap u p))^ @ h @ ap v p)=
    (ap (r o f) (ap u p))^ @ (ap r h @ ap (r o v) p).
Proof.
  rewrite !ap_pp,ap_V,!(ap_compose f r),!(ap_compose v r),concat_pp_p. reflexivity.
Defined.
Section Read.
Context `{Univalence}.
Local Notation C:=(Sphere@{Set} 1).
Local Notation Y:=(Join@{Set Set Set} Bool (Join@{Set Set Set} Bool Bool)).
Definition after (a b:C)(z:Y):=ltac:(let t:=type of (central_pasting a b (idpath z)) in
  lazymatch t with _ = PathSquare.sq_concat_v _ (PathSquare.sq_concat_v _ (CDExteriorCancellation.CDExteriorCancellation.cylinder ?h _))=>exact (h z) end).
Local Opaque CDEulerCoordinates.CDEulerCoordinates.read functor_susp join_to_susp CDProjectiveRotations.CDProjectiveRotations.rotate CDProjectiveRotations.CDProjectiveRotations.Xsweep CDProjectiveRotations.CDProjectiveRotations.rotate_mul CDProjectiveRotations.CDProjectiveRotations.mirror_rotate
  CDProjectiveRotations.CDProjectiveRotations.phase_sum CDProjectiveRotations.CDProjectiveRotations.phase_difference.
Definition post_chart (a b:C):=ltac:(
  let t:=type of (after a b) in let t':=eval cbv beta zeta in t in
  let pack:=constr:(CDSignedNegativeExterior.CDSignedNegativeExterior.normalized_post a b) in let ty:=type of pack in
  lazymatch t' with forall z,functor_susp _ (join_to_susp _ (functor_join _ ?r
     (functor_join _ _ (functor_join _ ?u z)))) = _ (functor_join _ ?w _) =>
    lazymatch ty with CDSignedNegativeExterior.CDSignedNegativeExterior.chart _ ?u' ?r' ?w' _ _ =>
      unify u' u;unify r' r;unify w' w;exact pack end end).
Let motion (a b:C):=ltac:(let t:=type of (post_chart a b) in
  lazymatch t with CDSignedNegativeExterior.CDSignedNegativeExterior.chart _ _ _ _ _ ?h=>exact h end).
Definition post_read (a b:C)(z:Y):ap CDEulerHopfInput.CDEulerHopfInput.read (motion a b z)=after a b z.
Proof.
  let w:=eval cbv beta zeta delta [motion CDSignedNegativeExterior.CDSignedNegativeExterior.signed] in (motion a b z) in
  lazymatch w with (ap ?f (ap ?u ?p))^ @ ?h @ ap ?v ?p =>
    exact (distribute CDEulerHopfInput.CDEulerHopfInput.read f u v p h) end.
Defined.
Local Definition change_caps {T:Type}{x y u v:T}
  {p p' p'':x=y}{q q' q'':u=v}{r r':x=u}{s s':y=v}
  (dp:p'=p)(dq:q'=q)(cp:p=p'')(cq:q=q'')(cl:r=r')(cr:s=s')
  (k:PathSquare.PathSquare p' q' r s):
  PathSquare.sq_GGGG (dp@cp) (dq@cq) cl cr k=
  PathSquare.sq_GGGG cp cq cl cr (PathSquare.sq_GGGG dp dq 1 1 k).
Proof. destruct dp,dq,cp,cq,cl,cr. reflexivity. Defined.
Local Notation Q:=(Join@{Set Set Set} Bool Bool).
Local Definition change {A B:Type}{f g:A->B}{h k:f==g}(w:forall z,k z=h z)
  {x y:A}(e:x=y):PathSquare.sq_GGGG (w x) (w y) 1 1 (CDExteriorCancellation.CDExteriorCancellation.cylinder k e)=CDExteriorCancellation.CDExteriorCancellation.cylinder h e.
Proof.
  destruct e. unfold CDExteriorCancellation.CDExteriorCancellation.cylinder. cbn [concat_Ap]. generalize (w x). generalize (h x).
  intros v p. destruct p. reflexivity.
Defined.
Local Definition transfer {A B:Type}{f g:A->B}{h k:f==g}(w:forall z,k z=h z)
  {x y:A}(e:x=y){p:f x=g x}{q:f y=g y}{r:f x=f y}{s:g x=g y}
  {cp:h x=p}{cq:h y=q}{cl:ap f e=r}{cr:ap g e=s}{t:PathSquare.PathSquare p q r s}
  (d:PathSquare.sq_GGGG cp cq cl cr (CDExteriorCancellation.CDExteriorCancellation.cylinder h e)=t):
  PathSquare.sq_GGGG (w x@cp) (w y@cq) cl cr (CDExteriorCancellation.CDExteriorCancellation.cylinder k e)=t:=
  change_caps (w x) (w y) cp cq cl cr (CDExteriorCancellation.CDExteriorCancellation.cylinder k e) @
  ap (PathSquare.sq_GGGG cp cq cl cr) (change w e) @ d.
Local Opaque CDEulerHopfInput.CDEulerHopfInput.read CDSignedNegativeExterior.CDSignedNegativeExterior.signed CDSignedNegativeExterior.CDSignedNegativeExterior.raw.
Definition after_actual (a b:C)(q:Q):=transfer (fun z:Y=>(post_read a b z)^) (CDEulerHopfInput.CDEulerHopfInput.arc q)
  (CDNormalizerReadBack.CDNormalizerReadBack.after a b q).
End Read.
End CDSignedNegativeRead.
