From HoTT Require Import Basics Types Pointed Homotopy.Join.Core Homotopy.HSpaceS1 Spaces.Spheres.
Require Import ProjectivePlane.
Require CDJoinedCorrection CDEulerExterior CDEulerExteriorCalculus CDNegativeExterior CDProjectiveRotations.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDSignedNegativeExterior.
Module J:=CDJoinedCorrection.CDJoinedCorrection.
Module K:=CDEulerExteriorCalculus.CDEulerExteriorCalculus.
Module E:=CDEulerExterior.CDEulerExterior.
Module N:=CDNegativeExterior.CDNegativeExterior.
Module R:=CDProjectiveRotations.CDProjectiveRotations.
Section Change.
Context {A B:Type}(mirror:(A->A)->B->B)(u r t:B->B).
Local Notation Z a:=(functor_join (idmap:A->A) a).
Let X (l:A->A):=functor_join l (mirror l).
Definition src (l:A->A):=Z r o (X l o Z u).
Definition dst (l:A->A):=Z t o X l.
Definition source_angle (l:A->A)(q:B):=r (mirror l (u q)).
Definition target_angle (l:A->A)(q:B):=t (mirror l q).
Definition source_mark (l:A->A)(i j:A)(q:B):=
  K.chain (X l o Z u) (Z r) (zigzag i j q)
    (J.composite_beta idmap u l (mirror l) i j q)
    (J.normalized_beta idmap r (l i) (l j) (mirror l (u q))).
Definition target_mark (l:A->A)(i j:A)(q:B):=
  K.chain (X l) (Z t) (zigzag i j q) (J.normalized_beta l (mirror l) i j q)
    (J.normalized_beta idmap t (l i) (l j) (mirror l q)).
Definition chart (l:A->A)(h:src l==dst l):=
  { cap:forall i:A,h (joinl i)=1 &
  { angle:forall q:B,source_angle l q=target_angle l q &
    forall (i j:A)(q:B),concat_Ap h (zigzag i j q)=
      E.flagged (cap i) (cap j)
       (source_mark l i j q @ ap (zigzag (l i) (l j)) (angle q) @ (target_mark l i j q)^) }}.
Definition signed {l l':A->A}(p:l=l')(h:src l==dst l)(z:Join A B):src l' z=dst l' z:=
  (ap (Z r) (ap (fun f=>X f (Z u z)) p))^ @ h z @ ap (fun f=>Z t (X f z)) p.
Definition change `{Funext} {l l':A->A}(p:l=l')(h:src l==dst l)(v:chart l h):chart l' (signed p h).
Proof.
  destruct p. refine (transport (chart l) (path_forall _ _ _) v). intro z.
  exact ((concat_1p _)^ @ (concat_p1 _)^).
Defined.
End Change.
Section Raw.
Context {I A B:Type}(mirror:(A->A)->B->B)(l:A->A)(u w r:B->B)(F:I->B->B){t t':I}
  (s:t=t')(xz:mirror l o u==w o mirror l)(zm:F t==r o w).
Local Notation Z a:=(functor_join (idmap:A->A) a).
Let v:=mirror l. Let X:=functor_join l v.
Let hx (z:Join A B):=(functor_join_compose idmap u l v z)^ @ functor2_join (fun a:A=>idpath (l a)) xz z @
  functor_join_compose l v idmap w z.
Let hz (z:Join A B):=functor2_join (fun a:A=>idpath a) zm z @ functor_join_compose idmap w idmap r z.
Definition raw (z:Join A B):=ap (Z r) (hx z) @ ((hz (X z))^ @ ap (fun i=>Z (F i) (X z)) s).
Definition raw_chart:chart mirror u r (F t') l raw.
Proof.
  exists (fun a=>idpath (idpath (@joinl A B (l a))) @@ (idpath (idpath (@joinl A B (l a))) @@
    ap_const s (@joinl A B (l a)))).
  exists (fun q=>ap r (xz q) @ ((zm (v q))^ @ ap (fun i=>F i (v q)) s)).
  intros i j q. exact (N.negative l u v w r F s xz zm i j q).
Defined.
Definition signed_chart `{Funext} {l':A->A}(p:l=l'):
  chart mirror u r (F t') l' (signed mirror u r (F t') p raw) :=
  change mirror u r (F t') p raw raw_chart.
End Raw.
Section Actual.
Context `{Univalence}.
Local Notation C:=(Sphere@{Set} 1).
Local Notation O:=two_point_origin@{Set Set Set _}.
Local Notation mul:=sgop_s1.
Local Notation bar:=HopfStage.complex_conj.
Local Opaque R.rotate R.rotate_mul R.mirror_rotate R.phase_difference.
Definition normalized_post (a b:C):=ltac:(
  let p:=constr:(mul a b) in let s:=constr:(mul a (bar b)) in
  let k:=constr:(R.mirror_rotate O s) in let v:=type of k in let ty:=eval cbv beta zeta in v in
  let m:=constr:(R.rotate_mul O p (bar s)) in let mt:=type of m in let mz:=eval cbv beta zeta in mt in
  lazymatch ty with forall z,functor_join ?l ?id (?u z) = ?w (functor_join ?l ?id z) =>
  lazymatch mz with forall z,?F _ z = ?r (_ z) =>
    exact (signed_chart (fun f:Bool->Bool=>functor_join f id) l u w r F (R.phase_difference a b)
      k m R.origin_flip) end end).
End Actual.
End CDSignedNegativeExterior.
