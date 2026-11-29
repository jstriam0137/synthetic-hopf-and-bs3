From HoTT Require Import Basics Types.
From HoTT.Colimits Require Import Coeq.
From HoTT.Homotopy Require Import Join.
Require ConeBoundaryRestriction.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module ConeShiftedEdges.
Import OuterConeContraction.OuterConeContraction.
Local Notation ep := ConeBoundaryRestriction.ConeBoundaryRestriction.edge_path.
Section Graph.
Context `{Funext}{N Q V E:Type}(l r:E->V)(tag:V->N+Q)
 (arc:forall e,wire (tag(l e))(tag(r e)))
 (f:Coeq l r->Join N Q)(node:forall v,f(coeq v)=ray(tag v))
 (dart:forall e,ap f (cglue e) @ node(r e)=node(l e) @ segment _ _ (arc e))
 (c:cones l r tag arc).
Local Notation whole := (section l r tag arc f node dart c).
Section Edge.
Context (e:E).
Definition shift {F:V->V->Type}(d:F(l e)(r e)){x y:V}(p:x=l e)(q:y=r e):F x y.
Proof.
 revert x p. refine (paths_ind_r (l e) _ _). revert y q. refine (paths_ind_r (r e) _ _). exact d.
Defined.
Definition path {x y:V}(p:x=l e)(q:y=r e):@coeq E V l r x=coeq y:=
 @shift (fun x y=>@coeq E V l r x=coeq y) (cglue e) x y p q.
Definition path_beta {x y:V}(p:x=l e)(q:y=r e):
 path p q=ap coeq p @ cglue e @ ap coeq q^.
Proof. revert x p. refine (paths_ind_r (l e) _ _). revert y q. refine (paths_ind_r (r e) _ _).
 exact ((concat_1p _ @@ 1 @ concat_p1 _)^). Defined.
Definition value {x y:V}(p:x=l e)(q:y=r e):wire (tag x)(tag y):=
 @shift (fun x y=>wire (tag x)(tag y)) (arc e) x y p q.
Definition diagram {x y:V}(p:x=l e)(q:y=r e):
 ap f (path p q) @ node y = node x @ segment _ _ (value p q).
Proof. revert x p. refine (paths_ind_r (l e) _ _). revert y q. refine (paths_ind_r (r e) _ _). exact (dart e). Defined.
Definition law {x y:V}(p:x=l e)(q:y=r e):permits c.1 _ _ (value p q) (c.2.1 x) (c.2.1 y).
Proof. revert x p. refine (paths_ind_r (l e) _ _). revert y q. refine (paths_ind_r (r e) _ _). exact (c.2.2 e). Defined.
Definition beta {x y:V}(p:x=l e)(q:y=r e):apD whole (path p q)=
 ep f (path p q) (node x) (node y) _ (radius c.1 _ (c.2.1 x)) (radius c.1 _ (c.2.1 y))
 (diagram p q) (walk c.1 _ _ (value p q) _ _ (law p q)).
Proof.
 revert x p. refine (paths_ind_r (l e) _ _). revert y q. refine (paths_ind_r (r e) _ _).
 exact (ConeBoundaryRestriction.ConeBoundaryRestriction.section_beta l r tag arc f node dart c e).
Defined.
End Edge.
Section Restriction.
Context {V' E':Type}(l' r':E'->V')(v:V'->V)(j:E'->E)
 (s:v o l'==l o j)(t:v o r'==r o j).
Local Notation k := (functor_coeq j v s t).
Local Notation wire' i := (value (j i) (s i) (t i)).
Definition restricted_cone : cones l' r' (tag o v) (fun i=>wire' i):=
 (c.1;((fun x=>c.2.1 (v x));fun i=>law (j i) (s i) (t i))).
Definition route (i:E'):ap k (cglue i)=path (j i) (s i) (t i):=
 functor_coeq_beta_cglue j v s t i @ (path_beta (j i) (s i) (t i))^.
Definition read_edge (i:E'):ap (f o k) (cglue i) @ node (v(r' i))
 =node (v(l' i)) @ segment _ _ (wire' i):=
 ConeBoundaryRestriction.ConeBoundaryRestriction.whisker_edge k f _ _ (route i) _ _ _ (diagram (j i) (s i) (t i)).
Definition pulled := section l' r' (tag o v) (fun i=>wire' i) (f o k) (node o v) read_edge restricted_cone.
Definition agrees : whole o k = pulled.
Proof.
 refine (Coeq_ind_eta (whole o k) @ _).
 apply (ap (fun d=>Coeq_ind _ (fun x=>whole (k(coeq x))) d)),path_forall. intro i.
 refine (ConeBoundaryRestriction.ConeBoundaryRestriction.apD_over k _ whole _ _ (route i) @ _).
 refine (whiskerL _ (beta (j i) (s i) (t i)) @ _).
 exact (ConeBoundaryRestriction.ConeBoundaryRestriction.pull_step k f _ _ (route i) _ _ _ _ _ (diagram (j i) (s i) (t i)) _).
Defined.
End Restriction.
End Graph.
End ConeShiftedEdges.
