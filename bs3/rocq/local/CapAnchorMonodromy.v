From HoTT Require Import Basics Types Truncations.
From HoTT.Homotopy Require Import Join.
Require Import ChartMonodromy.
Local Open Scope path_scope.
Module CapAnchorMonodromy.
Definition moving {D:Type}{A B:D->Type}(f:forall d,A d->B d)
 {u v:D}(p:u=v)(z:A u):transport B p (f u z)=f v (transport A p z).
Proof. destruct p. reflexivity. Defined.
Section Equator.
Context {D:Type}(X V E N:D->Type)(f:forall t,X t->Join (V t) (E t))
 (node:forall t,N t->X t)(angle:forall t,N t->E t)
 (read:forall t n,f t (node t n)=joinr (angle t n)).
Definition at_node {s t:D}(p:s=t)(n:N s):
 ap (f t) (moving node p n) @ read t (transport N p n) =
 join_transport_map X V E f p (node s n) @
 ap (functor_join (transport V p) (transport E p)) (read s n) @
 ap joinr (moving angle p n).
Proof.
 destruct p. unfold join_transport_map. cbn [transport moving ap].
 generalize (read s n). generalize (f s (node s n)).
 refine (paths_ind_r _ _ _). reflexivity.
Defined.
Definition adjusted {s t:D}(p:s=t)(n:N s){x:X t}
 (start:x=transport X p (node s n))(k:V s->V t)
 (relabel:transport V p == k):
 ap (f t) (start @ moving node p n) @ read t (transport N p n) =
 ((ap (f t) start @ join_transport_map X V E f p (node s n)) @
  functor2_join relabel (fun y:E s=>idpath (transport E p y)) (f s (node s n))) @
 ap (functor_join k (transport E p)) (read s n) @ ap joinr (moving angle p n).
Proof.
 revert x start. refine (paths_ind_r _ _ _). cbn [ap].
 rewrite !concat_1p, (at_node p n).
 pose (z:=read s n).
 pose (u:=functor2_join relabel (fun y:E s=>idpath (transport E p y))).
 pose proof (concat_Ap u z) as sq.
 change (ap (functor_join (transport V p) (transport E p)) z @ 1 =
    u _ @ ap (functor_join k (transport E p)) z) in sq.
 rewrite concat_p1 in sq. fold z u. rewrite !concat_pp_p. rewrite sq. hott_simpl.
Defined.
End Equator.
End CapAnchorMonodromy.
