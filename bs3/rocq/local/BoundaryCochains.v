From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Colimits Require Import Pushout.
Require Import OrbitDimension.
Local Open Scope path_scope.
Local Open Scope pointed_scope.

Module BoundaryCochains.
Local Definition path_of_transport `{Univalence} {X}(Q:X->Type){a b:X}(p:a=b):
 path_universe_uncurried (equiv_transport Q p)=ap Q p.
Proof. destruct p. apply path_universe_1. Defined.

Section FamilyPushout.
Context `{Univalence} {I:Type} {E V D:I->Type}
 (f:forall t,E t->V t)(g:forall t,E t->D t)
 (Q:forall t,Pushout (f t) (g t)->Type).
Definition vertices:= {t:I & {v:V t & Q t (pushl v)}}.
Definition disks:= {t:I & {d:D t & Q t (pushr d)}}.
Definition boundary:= {t:I & {e:E t & Q t (pushl (f t e))}}.
Definition torus_boundary:= {t:I & {e:E t & Q t (pushr (g t e))}}.
Definition source (u:boundary):vertices := (u.1;(f u.1 u.2.1;u.2.2)).
Definition target (u:boundary):disks := (u.1;(g u.1 u.2.1; transport (Q u.1) (pglue u.2.1) u.2.2)).
Definition change_side:boundary<~>torus_boundary :=
 equiv_functor_sigma_id (fun t=>equiv_functor_sigma_id (fun e=>equiv_transport (Q t) (pglue e))).
Local Definition recover (t:I):fam_podescent (podescent_fam (Q t))=Q t.
Proof.
 refine (_ @ path_forall _ _ (pushout_rec_unrec (f t) (g t) Type (Q t))).
 apply (ap (fun h=>Pushout_rec Type (Q t o pushl) (Q t o pushr) h)).
 apply path_forall. intro e. exact (path_of_transport (Q t) (pglue' (f t) (g t) e)).
Defined.
Definition total_chart:{t:I & sig (Q t)} <~> Pushout source target.
Proof.
 refine (equiv_sigma_pushout (fun t=>{e:E t & Q t (pushl (f t e))})
 (fun t=>{v:V t & Q t (pushl v)}) (fun t=>{d:D t & Q t (pushr d)})
 (fun t=>functor_sigma (f t) (fun _=>idmap))
 (fun t=>functor_sigma (g t) (fun e=>transport (Q t) (pglue e))) oE _).
 refine (equiv_functor_sigma_id (fun t=>equiv_pod_flatten (podescent_fam (Q t)) oE _)).
 exact (equiv_path _ _ (ap sig (recover t)^)).
Defined.
End FamilyPushout.

Section Normal.
Context `{Univalence} {E V D:Type}(f:E->V)(g:E->D)(Z:pType).
Definition cocycle (k:E->loops Z):Pushout f g->Z :=
 Pushout_rec Z (fun _=>point Z) (fun _=>point Z) k.
Definition normalize (lc:forall u:V->Z,merely ((fun _=>point Z)=u))
 (rc:forall u:D->Z,merely ((fun _=>point Z)=u)) (h:Pushout f g->Z):
 merely {k:E->loops Z & cocycle k=h}.
Proof.
 revert h. equiv_intro (equiv_Pushout_rec f g Z) d. destruct d as [[l r] k].
 pose proof (lc l) as pl. pose proof (rc r) as pr. strip_truncations.
 destruct pl,pr. exact (tr (k;1)).
Defined.
Definition gauge (k h:E->loops Z) :=
 {u:V->loops Z & {v:D->loops Z & forall e, k e @ v (g e) = u (f e) @ h e}}.
Definition gauge_path (k h:E->loops Z):gauge k h -> cocycle k=cocycle h.
Proof.
 intros [u [v c]]. apply path_forall. refine (Pushout_ind (fun x=>cocycle k x=cocycle h x) u v _).
 intro e. rewrite transport_paths_FlFr,concat_pp_p. apply moveR_Vp.
 unfold cocycle. rewrite (Pushout_rec_beta_pglue (f:=f) (g:=g) Z (fun _:V=>point Z) (fun _:D=>point Z) k e), (Pushout_rec_beta_pglue (f:=f) (g:=g) Z (fun _:V=>point Z) (fun _:D=>point Z) h e). symmetry. apply c.
Defined.
Definition path_gauge (k h:E->loops Z)(p:cocycle k=cocycle h):gauge k h.
Proof.
 pose (H':=apD10 p). exists (H' o pushl),(H' o pushr). intro e.
 pose proof (concat_Ap H' (pglue e)) as q. unfold cocycle in q.
 rewrite (Pushout_rec_beta_pglue (f:=f) (g:=g) Z (fun _:V=>point Z) (fun _:D=>point Z) k e), (Pushout_rec_beta_pglue (f:=f) (g:=g) Z (fun _:V=>point Z) (fun _:D=>point Z) h e) in q. exact q.
Defined.
End Normal.

Definition dimension_null `{Univalence} d X (dim:dimension_at_most d X)(Z:pType)
 (con:IsConnected (Tr (section_threshold d).+1) Z)(k:X->Z):merely ((fun _:X=>point Z)=k) :=
 Trunc_functor (-1) (fun h=>path_forall _ _ h)
   (dim (fun x=>point Z=k x) (fun x=>@isconnected_paths _ (section_threshold d) Z con _ _)).
End BoundaryCochains.
