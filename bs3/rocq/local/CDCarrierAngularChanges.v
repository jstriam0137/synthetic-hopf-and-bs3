From HoTT Require Import Basics Types Cubical.PathSquare.
Require CDCarrierDoubleRead.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDCarrierAngularChanges.
Import CDCarrierDoubleRead.CDCarrierDoubleRead.
Definition change_three {A B C T:Type}(F:A->B->C->T){a a'}{b b'}{c c'}
 (ha:a=a')(hb:b=b')(hc:c=c'):F a b c=F a' b' c'.
Proof. rewrite ha. exact (ap011 (F a') hb hc). Defined.
Definition four {A B C D T:Type}(f:A->B->C->D->T){a a' b b' c c' d d'}
 (ha:a=a')(hb:b=b')(hc:c=c')(hd:d=d'):f a b c d=f a' b' c' d'.
Proof. destruct ha,hb,hc,hd. reflexivity. Defined.
Section Marks.
Context {A T V:Type} (s:shape A T)(f:T->V)
 (l:forall i,f(s0 s i)=f(s1 s i))(p:forall i,f(s0 s i)=f(sy s))(q:forall i,f(s1 s i)=f(sz s)).
Let L:=forall i,ap f (sl s i)=l i.
Let P:=forall i,ap f (sp s i)=p i.
Let Q:=forall i,ap f (sq s i)=q i.
Let chart0 (i:L)(j:P)(k:Q):=Build_chart s f l p q i j k.
Context {i i':L}{j j':P}{k k':Q}(a b:A)(w:observation s a b).
Let Y:=target (chart0 i j k).
Let read0 (x:L)(y:P)(z:Q):observation Y a b:=push (chart0 x y z) a b w.
Definition components (hi:i=i')(hj:j=j')(hk:k=k'):
 change_three read0 hi hj hk =
 four (fun n s l r=>sq_GGGG n s l r (sq_ap f w))
 (ap (vmark f) (apD10 hi a)) (ap (vmark f) (apD10 hi b))
 (ap011 (pair f) (apD10 hk a) (apD10 hk b))
 (ap011 (pair f) (apD10 hj a) (apD10 hj b)).
Proof. destruct hi,hj,hk. reflexivity. Defined.
Definition pointwise `{Funext}(hi:forall x,i x=i' x)(hj:forall x,j x=j' x)(hk:forall x,k x=k' x):
 change_three read0 (path_forall i i' hi) (path_forall j j' hj) (path_forall k k' hk)=
 four (fun n s l r=>sq_GGGG n s l r (sq_ap f w))
 (ap (vmark f) (hi a)) (ap (vmark f) (hi b))
 (ap011 (pair f) (hk a) (hk b)) (ap011 (pair f) (hj a) (hj b)).
Proof. refine (components _ _ _ @ _). rewrite !apD10_path_forall. reflexivity. Defined.
End Marks.
End CDCarrierAngularChanges.
