From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Coeq.
From HoTT.Homotopy Require Import Join.
Require GraphConeCoordinates.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module ConeRelabel.
Local Notation wire:=OuterConeContraction.OuterConeContraction.wire.
Local Notation ray:=OuterConeContraction.OuterConeContraction.ray.
Local Notation segment:=OuterConeContraction.OuterConeContraction.segment.
Local Notation chart:=OuterConeContraction.OuterConeContraction.chart.
Local Notation permits:=OuterConeContraction.OuterConeContraction.permits.
Local Notation section:=OuterConeContraction.OuterConeContraction.section.
Definition rewire {N Q:Type}{x y x' y':N+Q}(p:x=x')(q:y=y'):wire x y->wire x' y'.
Proof. destruct p,q. exact idmap. Defined.
Definition move {N Q:Type}(q:Q){x y:N+Q}(p:x=y):chart q x->chart q y:=transport (chart q) p.
Definition based `{Funext}{V:Type}{B:V->Type}(f:forall v,B v)
 (P:forall g:forall v,B v,(f==g)->Type)(d:P f (fun _=>1)):forall g h,P g h.
Proof.
 intros g h. exact (transport (fun z:{g:forall v,B v & f==g}=>P z.1 z.2)
 (@path_contr _ (contr_basedhomotopy f) (f;fun _=>1) (g;h)) d).
Defined.
Section Graph.
Context `{Funext}{N Q V E S:Type}(one:IsTrunc 1 Q)(l r:E->V)
 (f:Coeq l r->Join N Q)(t:V->N+Q)(w:forall e,wire(t(l e))(t(r e)))
 (n:forall v,f(coeq v)=ray(t v))
 (e:forall j,ap f (cglue j) @ n(r j) = n(l j) @ segment _ _ (w j))
 (q:S->Q)(weights:forall s v,chart (q s) (t v))
 (laws:forall s j,permits (q s) _ _ (w j) (weights s (l j)) (weights s (r j))).
Let cone s:=(q s;(weights s;laws s)):OuterConeContraction.OuterConeContraction.cones l r t w.
Context (t':V->N+Q)(p:forall v,t v=t' v)(w':forall j,wire(t'(l j))(t'(r j)))
 (hw:forall j,rewire (p(l j))(p(r j))(w j)=w' j)
 (weights':forall s v,chart (q s) (t' v))
 (hp:forall s v,move (q s) (p v) (weights s v)=weights' s v)
 (laws':forall s j,permits (q s) _ _ (w' j) (weights' s (l j)) (weights' s (r j))).
Definition changed : {n':forall v,f(coeq v)=ray(t' v) &
 {e':forall j,ap f (cglue j) @ n'(r j) = n'(l j) @ segment _ _ (w' j) &
 ((forall v,n' v = n v @ ap ray (p v)) *
 (forall s z, section l r t w f n e (cone s) z =
 section l r t' w' f n' e' (q s;(weights' s;laws' s)) z))%type}}.
Proof.
 revert t' p w' hw weights' hp laws'.
 refine (based t _ _). intros w' hw weights' hp laws'.
 change (w==w') in hw. destruct (path_forall _ _ hw)^.
 assert (ww:weights=weights') by exact (path_forall _ _ (fun s=>path_forall _ _ (hp s))).
 destruct ww^. exists n,e. split.
 - intro v. symmetry. apply concat_p1.
 - intros s z. apply (ap (fun a=>(section l r t _ f n e (q s;(weights' s;a)) z : f z = joinr(q s)))).
   apply path_forall. intro j. apply (@path_ishprop _ (OuterConeContraction.OuterConeContraction.law_prop one _ _ _ _ _ _)).
Defined.
End Graph.
End ConeRelabel.
