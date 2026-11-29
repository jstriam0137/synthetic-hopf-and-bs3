From HoTT Require Import Basics Types.
Require ConeBoundaryRestriction.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module MeridianConeRules.
Local Notation outer:=ConeBoundaryRestriction.ConeBoundaryRestriction.edge_path.
Section Algebra.
Context {X Y:Type}(f:X->Y){target:Y}.
Local Notation P:=(fun z=>f z=target).
Definition rule {x y:X}(p:x=y)(a:f x=target)(b:f y=target)(h:ap f p @ b=a):
 transport P p a=b:=@transport_paths_Fl _ _ f _ _ _ _ _ @ moveR_Vp _ _ _ h^.
Definition label_edge {x y:X}(p:x=y){g:f x=f y}(beta:ap f p=g):ap f p @ 1=1 @ g:=
 concat_p1 _ @ beta @ (concat_1p _)^.
Definition node_fix {x:X}(a:f x=target):a=1 @ a:=(concat_1p a)^.
Definition adjust {x y:X}(p:x=y){a:f x=target}{b:f y=target}{u:f x=target}{v:f y=target}
 (ha:a=u)(hb:b=v)(s:transport P p u=v):transport P p a=b:=
 ap (transport P p) ha @ s @ hb^.
End Algebra.
Section Compatibility.
Context {X Y:Type}(f:X->Y){target:Y}.
Local Notation P:=(fun z=>f z=target).
Local Notation norm:=(rule f).
Local Notation fixnode:=(node_fix f).
Local Notation adj:=(adjust f).
Local Notation label:=(label_edge f).
Definition canonical {x y:X}(p:x=y){g:f x=f y}(beta:ap f p=g)
 (a:f x=target)(b:f y=target)(w:g @ b=a):
 norm p a b (whiskerR beta b @ w)=adj p (fixnode a) (fixnode b)
   (outer f p 1 1 g a b (label p beta) w).
Proof.
 destruct beta,p. destruct w. destruct b. reflexivity.
Defined.
Definition trivial {x:X}(a:f x=target):
 (idpath a)=norm (idpath x) a a (concat_1p a).
Proof. destruct a. reflexivity. Defined.

Definition stationary {x:X}(a:f x=target):
 (idpath a)=adj 1 (fixnode a) (fixnode a)
 (outer f (idpath x) 1 1 1 a a (label 1 1) (concat_1p a)).
Proof. destruct a. reflexivity. Defined.
Definition backwards {x y:X}(p:x=y){g:f x=f y}(beta:ap f p=g):
 ap f p^=g^ :=ap_V f p @ ap inverse beta.
Definition reverse {x y z:Y}(g:x=y)(b:y=z)(a:x=z)(w:g @ b=a):g^ @ a=b:=
 moveR_Vp _ _ _ w^.
Definition path_rev {U:Type}(B:U->Type){x y:U}(p:x=y){a:B x}{b:B y}
 (h:transport B p a=b):transport B p^ b=a.
Proof. destruct p. exact h^. Defined.
Definition apD_rev (s:forall z,P z){x y:X}(p:x=y):
 apD s p^=path_rev P p (apD s p).
Proof. destruct p. reflexivity. Defined.
Definition rev_cube {x y:X}(p:x=y){g:f x=f y}(beta:ap f p=g)
 (a:f x=target)(b:f y=target)(w:g @ b=a):
 path_rev P p (norm p a b (whiskerR beta _ @ w))
 = norm p^ b a (whiskerR (backwards p beta) _ @ reverse g b a w).
Proof. destruct beta,p,w. destruct b. reflexivity. Defined.
Definition inverse_rule (sec:forall z,P z){x y:X}(p:x=y){g:f x=f y}(beta:ap f p=g)
 (w:g @ sec y=sec x)
 (h:apD sec p=norm p (sec x) (sec y) (whiskerR beta _ @ w)):
 apD sec p^=norm p^ (sec y) (sec x)
   (whiskerR (backwards p beta) _ @ reverse g (sec y) (sec x) w)
 := apD_rev sec p @ ap (path_rev P p) h @ rev_cube p beta _ _ w.

End Compatibility.
Definition inverse_unit {Y:Type}{x y:Y}(p:x=y):
 reverse p 1 p (concat_p1 p)=concat_Vp p.
Proof. destruct p. reflexivity. Defined.
Definition sub_adjust {S B}(g:S->B)(P:B->Type){x y:S}(p:x=y)(q:g x=g y)(k:ap g p=q)
 {a a0:P(g x)}{b b0:P(g y)}(u:a=a0)(v:b=b0)(h:transport P q a0=b0):
 transport_compose_path_ap P g k a @ (ap (transport P q) u @ h @ v^)
 = ap (transport (P o g) p) u @ (transport_compose_path_ap P g k a0 @ h) @ v^.
Proof. destruct u,v. cbn [ap inverse]. rewrite !concat_1p,!concat_p1. reflexivity. Defined.
Definition cancels {Y}{a b c d:Y}(p:a=b)(t:b=c)(r:d=c):
 ((p @ t @ r^)^ @ p) @ t = r.
Proof. destruct p,t,r. reflexivity. Defined.
Definition homotopy_edge {X}{P:X->Type}(f g:forall z,P z){x y:X}(p:x=y)
 (s:f x=g x)(t:f y=g y)(u:apD f p=ap (transport P p) s @ apD g p @ t^):
 transport (fun w=>f w=g w) p s=t.
Proof. refine (@transport_paths_FlFr_D _ _ f g _ _ _ _ @ _). rewrite u. apply cancels. Defined.

End MeridianConeRules.
