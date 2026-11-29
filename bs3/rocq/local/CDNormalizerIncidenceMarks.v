(** Project a change of incidence charts to its two zigzag markings.
    Evaluation of the functional boundary paths retains their chosen
    pointwise two-cells. *)
From HoTT Require Import Basics Types Cubical.PathSquare.
Require CDCarrierDoubleRead.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDNormalizerIncidenceMarks.
Import CDCarrierDoubleRead.CDCarrierDoubleRead.
Section Pair.
Context {A T V:Type}(f:T->V){x:A->T}{y:T}(p:forall i,x i=y)
  {p':forall i,f(x i)=f y}.
Let marks:=forall i,ap f (p i)=p' i.
Definition pair_change (i j:A){m n:marks}(u:m i = n i)(v:m j = n j):
  pair f (m i) (m j)=pair f (n i) (n j):=
  ap (fun t=>CDJoinedCorrection.CDJoinedCorrection.pair_path f (p i) (p j) @ t)
    (ap011 (fun g h=>ap011 (fun l r=>l@r^) g h) u v).
End Pair.
Section Square.
Context `{Funext}{A T V:Type}(s:shape A T)(f:T->V)(d:col s)(a b:A)
  (l:forall i,f(s0 s i)=f(s1 s i))(p:forall i,f(s0 s i)=f(sy s))(q:forall i,f(s1 s i)=f(sz s))
  (h:forall i,ap f (sl s i)=l i).
Let pc:=forall i,ap f (sp s i)=p i.
Let qc:=forall i,ap f (sq s i)=q i.
Let c (j:pc)(k:qc):=Build_chart s f l p q h j k.
Let target_shape:=Build_shape (f o s0 s) (f o s1 s) (f(sy s)) (f(sz s)) l p q.
Let images (j:pc)(k:qc):observation target_shape a b:=push (c j k) a b (observe s a b d).
Let edges (u:ap f (sq s a @ (sq s b)^)=q a @ (q b)^)
  (v:ap f (sp s a @ (sp s b)^)=p a @ (p b)^):observation target_shape a b:=
  sq_GGGG (vmark f (h a)) (vmark f (h b)) u v (sq_ap f (observe s a b d)).
Definition change {j j':pc}{k k':qc}(x:j=j')(y:k=k'):
  ap011 images x y = ap011 edges
    (pair_change f (sq s) a b (m:=k)(n:=k') (apD10 y a) (apD10 y b))
    (pair_change f (sp s) a b (m:=j)(n:=j') (apD10 x a) (apD10 x b)).
Proof. destruct x,y. reflexivity. Defined.
Definition from_pointwise {j j':pc}{k k':qc}(x:forall i,j i=j' i)(y:forall i,k i=k' i):
  ap011 images (path_forall _ _ x) (path_forall _ _ y)=ap011 edges
    (pair_change f (sq s) a b (m:=k)(n:=k') (y a) (y b)) (pair_change f (sp s) a b (m:=j)(n:=j') (x a) (x b)).
Proof.
  refine (change (path_forall _ _ x) (path_forall _ _ y) @ _).
  rewrite !apD10_path_forall. reflexivity.
Defined.
End Square.
End CDNormalizerIncidenceMarks.
