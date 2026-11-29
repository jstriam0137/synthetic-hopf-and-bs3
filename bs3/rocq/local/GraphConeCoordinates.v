From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Coeq.
From HoTT.Homotopy Require Import Join.
Require OuterConeContraction.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module GraphConeCoordinates.
(** A point of [data] specifies a drawing together with both its vertex
    and edge equations. Their total type is a fiber of the graph's
    universal property. *)
Section Graph.
Context `{Funext}{E V Y:Type}(l r:E->V).
Definition arcs (k:V->Y):=forall e,k(l e)=k(r e).
Definition data (k:V->Y)(w:arcs k):=
 {f:Coeq l r->Y & {n:forall v,f(coeq v)=k v &
    forall e,ap f (cglue e) @ n(r e) = n(l e) @ w e}}.
Local Definition fiber_at (f:Coeq l r->Y)(k:V->Y)(w:arcs k):
 (Coeq_unrec l r f=(k;w)) <~>
 {n:forall v,f(coeq v)=k v & forall e,ap f (cglue e) @ n(r e) = n(l e) @ w e}.
Proof.
 refine (_ oE (equiv_path_sigma _ (Coeq_unrec l r f) (k;w))^-1).
 simple refine (equiv_functor_sigma' (equiv_apD10 (fun _:V=>Y) (f o coeq) k) _).
 intro p. destruct p. cbn [transport apD10]. 
 refine (equiv_functor_forall_id _ oE equiv_apD10 _ _ _).
 intro e. exact (equiv_concat_lr (concat_p1 (ap f (cglue e))) (concat_1p (w e))^).
Defined.
Local Definition coordinates (k:V->Y)(w:arcs k):
 hfiber (@Coeq_unrec E V l r Y) (k;w) <~> data k w:=
 equiv_functor_sigma_id (fun f=>fiber_at f k w).
Definition unique (k:V->Y)(w:arcs k):Contr(data k w).
Proof.
 refine (contr_equiv' _ (coordinates k w) (Contr0:=_)).
 change (Contr (hfiber ((equiv_Coeq_rec l r Y)^-1) (k;w))).
 apply contr_map_isequiv. exact _.
Defined.
Definition comparison {k:V->Y}{w:arcs k}(f g:data k w)(z:Coeq l r):f.1 z=g.1 z:=
 ap10 (ap pr1 (@path_contr _ (unique k w) f g)) z.
Local Definition at_node_path {k:V->Y}{w:arcs k}{f g:data k w}(p:f=g)(v:V):
 ap10 (ap pr1 p) (coeq v) @ g.2.1 v=f.2.1 v.
Proof. destruct p. apply concat_1p. Defined.
Definition at_node {k:V->Y}{w:arcs k}(f g:data k w)(v:V):
 comparison f g (coeq v) @ g.2.1 v=f.2.1 v:=at_node_path (@path_contr _ (unique k w) f g) v.
End Graph.
Section Cones.
Context `{Funext}{E V N Q:Type}(l r:E->V)(t:V->N+Q)
 (e:forall i,OuterConeContraction.OuterConeContraction.wire(t(l i))(t(r i))).
Local Notation k:=(OuterConeContraction.OuterConeContraction.ray o t).
Local Notation w:=(fun i=>OuterConeContraction.OuterConeContraction.segment _ _ (e i)).
Local Notation D:=(data l r k w).
Context (c:OuterConeContraction.OuterConeContraction.cones l r t e).
Definition radial (f:D):=OuterConeContraction.OuterConeContraction.section l r t e f.1 f.2.1 f.2.2 c.
Local Definition at_path {f g:D}(p:f=g)(z:Coeq l r):ap10 (ap pr1 p) z @ radial g z=radial f z.
Proof. destruct p. apply concat_1p. Defined.
(** The same homotopy of drawings compares every admissible cone. *)
Definition change (f g:D)(z:Coeq l r):comparison l r f g z @ radial g z=radial f z:=
 at_path (@path_contr _ (unique l r k w) f g) z.
End Cones.
End GraphConeCoordinates.
