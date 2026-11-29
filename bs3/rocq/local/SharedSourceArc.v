From HoTT Require Import Basics Types Truncations.
Require CapAnchorMonodromy.
Local Open Scope path_scope.
Module SharedSourceArc.
Module N:=CapAnchorMonodromy.CapAnchorMonodromy.
Section Common.
Context {I:Type}(V X:I->Type)(draw:forall i,V i->X i){k l:I}(q:k=l)(sv:IsHSet(V l)).
Definition path (x:V k)(y:V l)(s:transport V q x=y):transport X q (draw k x)=draw l y:=
 N.moving draw q x @ ap (draw l) s.
Definition same {u x:V k}{w y:V l}(e:u=x)(f:w=y)
 (s:transport V q u=w)(t:transport V q x=y):
 (ap (transport X q) (ap (draw k) e)^ @ path u w s) @ ap (draw l) f=path x y t.
Proof. destruct e,f. cbn [ap inverse]. rewrite concat_1p,concat_p1.
 exact (ap (path u w) (@path_ishprop _ (@istrunc_paths _ (-1) sv _ _) s t)).
Defined.
End Common.
Section Points.
Context {X Y:Type}(r:X->X)(b:Y->Y)(f:X->Y)(c:f o r==b o f).
Context {u v x y:X}(s:r u=v)(t:r x=y)(ex:u=x)(ey:v=y)
 (equal:(ap r ex^ @ s) @ ey=t)
 {north south:Y}(pn:f u=north)(ps:f v=south)(ang:b north=south)
 (input:ap f s @ ps=c u @ ap b pn @ ang).
Definition at_common:ap f t @ (ap f ey^ @ ps) =
 c x @ ap b (ap f ex^ @ pn) @ ang.
Proof. destruct equal,ex,ey. cbn [ap inverse]. rewrite !concat_1p, concat_p1. exact input. Defined.
End Points.
End SharedSourceArc.
