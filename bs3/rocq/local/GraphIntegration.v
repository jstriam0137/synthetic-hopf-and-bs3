From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Colimits Require Import Coeq.
Require GraphCochains.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Module GraphIntegration.
Module G:=GraphCochains.GraphCochains.
Section Paths.
Context {X Z:Type}(Q:X->Type)(h:forall x,Q x->Z).
Definition horizontal {x y:X}(p:x=y)(u:Q x):h x u=h y (transport Q p u).
Proof. destruct p. reflexivity. Defined.
Local Definition evaluate_path {x y:X}(p:x=y)(a:Q x->Z)(u:Q x):
 transport (fun e=>Q e->Z) p a (transport Q p u)=a u.
Proof. destruct p. reflexivity. Defined.
Local Definition by_path {x y:X}(p:x=y)(a:Q x->Z)(b:Q y->Z)
 (w:transport (fun e=>Q e->Z) p a=b)(u:Q x):a u=b(transport Q p u):=
 (evaluate_path p a u)^ @ apD10 w (transport Q p u).
Local Definition rule {x y:X}(p:x=y)(u:Q x):horizontal p u=by_path p (h x) (h y) (apD h p) u.
Proof. destruct p;reflexivity. Defined.
Definition derivative (z:Z){x y:X}(a:forall u,h x u=z)(b:forall u,h y u=z)(p:x=y)(u:Q x):z=z :=
 (a u)^ @ horizontal p u @ b (transport Q p u).
Definition product (z:Z){x y w:X}(a:forall u,h x u=z)(b:forall u,h y u=z)(c:forall u,h w u=z)
 (p:x=y)(q:y=w)(u:Q x):derivative z a c (p@q) u = derivative z a b p u @ derivative z b c q (transport Q p u).
Proof. destruct p,q. unfold derivative,horizontal;cbn. hott_simpl.
Defined.
Definition inverse_path (z:Z){x y:X}(a:forall u,h x u=z)(b:forall u,h y u=z)(p:x=y)(v:Q y):
 derivative z b a p^ v=(derivative z a b p (transport Q p^ v))^.
Proof. destruct p. unfold derivative,horizontal;cbn. rewrite inv_pp;hott_simpl. Defined.
Definition trace (z:Z){Y:Type}(f:Y->X)(m:forall t,Q(f t)){s t:Y}(p:s=t)
 (a:forall u,h(f s)u=z)(b:forall u,h(f t)u=z):
 (a(m s))^ @ ap (fun i=>h(f i)(m i)) p @ b(m t) = derivative z a b (ap f p) (m s).
Proof. destruct p. reflexivity. Defined.
End Paths.
Section Graph.
Context `{Univalence}{I:Type}(E V:I->Type)(s t:forall i,E i->V i)
 (Q:forall i,Coeq (s i)(t i)->Type)(Z:pType)
 (k:G.edges E V s t Q Z)(i:I).
Local Notation P:=(Q i).
Local Notation C:=(@coeq _ _ (s i) (t i)).
Local Definition h (x:Coeq(s i)(t i))(u:P x):=G.realize E V s t Q Z k (i;(x;u)).
Definition step {v w:V i}(p:C v=C w)(u:P(C v)):=derivative P h (point Z) (x:=C v) (y:=C w) (fun _=>1) (fun _=>1) p u.
Local Definition const_rule {x y:Coeq (s i)(t i)}(p:x=y)(w:P y->loops Z)(b:P x):
 by_path P p (fun _=>point Z) (fun _=>point Z)
 (G.const_family P p (point Z) @ path_forall _ _ w) b=w (transport P p b).
Proof. destruct p. change (1 @ apD10 (1 @ path_forall (fun _:P x=>point Z) (fun _=>point Z) w) b=w b).
 rewrite !concat_1p. exact (apD10_path_forall (fun _:P x=>point Z) (fun _=>point Z) w b). Defined.
Definition step_edge (e:E i)(u:P(C(s i e))):step (cglue e) u=k i e (transport P (cglue e) u).
Proof.
 unfold step,derivative. rewrite concat_1p,concat_p1,rule.
 unfold h. change (by_path P (cglue e) _ _ (apD (Coeq_ind (G.R E V s t Q Z i)
    (G.zero E V s t Q Z i) (G.terms E V s t Q Z k i)) (cglue e)) u = k i e (transport P (cglue e) u)).
 rewrite Coeq_ind_beta_cglue. apply const_rule.
Defined.
Definition step_node {v w:V i}(p:v=w)(u:P(C v)):step (ap C p) u=1.
Proof. destruct p. reflexivity. Defined.
Definition step_product {x y z:V i}(p:C x=C y)(q:C y=C z)(b:P(C x)):
 step (p@q) b=step p b @ step q (transport P p b) := product P h _ _ _ _ p q b.
Definition step_inverse {x y:V i}(p:C x=C y)(b:P(C y)):step p^ b=(step p (transport P p^ b))^ :=
 inverse_path P h _ _ _ p b.
End Graph.
End GraphIntegration.
