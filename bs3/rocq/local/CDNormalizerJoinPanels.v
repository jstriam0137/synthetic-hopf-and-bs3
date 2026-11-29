(** Glue sections over all the closed cones Join A Unit in Join A B.
    Their left boundary is marked; the right vertex belongs to one cone. *)
From HoTT Require Import Basics Types Homotopy.Join.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDNormalizerJoinPanels.
Definition section_square {T:Type}{P:T->Type}(u v:forall x,P x)
  {x y:T}(p:x=y)(l:u x=v x)(r:u y=v y)
  (s:apD u p @ r=ap (transport P p) l @ apD v p):
  transport (fun z=>u z=v z) p l=r.
Proof. destruct p. cbn in *. exact ((ap_idmap l)^ @ (concat_p1 _)^ @ s^ @ concat_1p _). Defined.
Section Beta.
Context {T V:Type}(e:T->V)(P:V->Type){x y:T}(p:x=y)(q:e x=e y)(b:ap e p=q).
Definition read_edge {x0:P(e x)}{y0:P(e y)}{x1:P(e x)}
  (l:x0=x1)(u:transport (P o e) p x1=y0):transport P q x0=y0:=
  transport2 P b^ x0 @ (transport_compose P e p x0)^ @ ap (transport (P o e) p) l @ u.
Definition edge_eta (u:forall z,P z)(v:forall z,P(e z))(l:u(e x)=v x)
  (r:u(e y)=v y)(s:apD u q=read_edge l (apD v p @ r^)):
  apD (fun t=>u(e t)) p @ r=ap (transport (P o e) p) l @ apD v p.
Proof.
  unfold read_edge in s. destruct b,p. cbn [ap transport2 transport_compose apD transport concat inverse] in *.
  destruct l. cbn in *.
  exact (concat_1p r @ (inv_V r)^ @ (ap inverse (s @ concat_1p _ @ concat_1p _))^).
Defined.
End Beta.
Section Cones.
Context {A B:Type}(P:Join A B->Type)(l:forall a,P(joinl a)).
Let i (b:B):Join A Unit->Join A B:=functor_join idmap (fun _:Unit=>b).
Definition panel (b:B):=
  {d:forall x,P(i b x) & forall a,d (joinl a)=l a}.
Context (d:forall b,panel b).
Let output (b:B):= (d b).1 (joinr tt).
Let edge (a:A)(b:B):transport P (jglue a b) (l a)=output b:=
  read_edge (i b) P (jglue a tt) (jglue a b)
    (functor_join_beta_jglue idmap (fun _:Unit=>b) a tt) ((d b).2 a)^ (apD (d b).1 (jglue a tt) @ 1^).
Definition sew:=Join_ind P l output edge.
Definition restricts (b:B):forall x,sew (i b x)=(d b).1 x.
Proof.
  snapply Join_ind.
  - intro a. exact ((d b).2 a)^.
  - intros []. exact 1.
  - intros a []. apply (@section_square (Join A Unit) (P o i b)
      (fun x=>sew (i b x)) (d b).1 _ _ (jglue a tt) ((d b).2 a)^ 1).
    exact (edge_eta (i b) P (jglue a tt) (jglue a b)
      (functor_join_beta_jglue idmap (fun _:Unit=>b) a tt)
      sew (d b).1 ((d b).2 a)^ 1 (Join_ind_beta_jglue P l output edge a b)).
Defined.
Definition at_left (b:B)(a:A):restricts b (joinl a)=((d b).2 a)^:=1.
Definition at_right (b:B):restricts b (joinr tt)=1:=1.
End Cones.
End CDNormalizerJoinPanels.
