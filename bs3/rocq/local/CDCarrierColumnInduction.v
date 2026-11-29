From HoTT Require Import Basics Types Cubical.PathSquare.
Require CDNormalizerColumnLongitude.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDCarrierColumnInduction.
Module R:=CDNormalizerColumnLongitude.CDNormalizerColumnLongitude.
Module S:=R.S.
Module C:=S.C.
Definition elim_left `{Funext} {A:Type}{P:A->Type}(g:forall a,P a)
 (F:forall f:(forall a,P a), (f==g)->Type)(k:F g (fun _=>1)):
 forall f h,F f h.
Proof.
 intros f. srapply (equiv_ind (equiv_path_forall f g)^-1).
 revert f. refine (paths_ind_r _ _ _). exact k.
Defined.
Definition elim_right `{Funext} {A:Type}{P:A->Type}(f:forall a,P a)
 (F:forall g:(forall a,P a), (f==g)->Type)(k:F f (fun _=>1)):
 forall g h,F g h.
Proof.
 intros g. srapply (equiv_ind (equiv_path_forall f g)^-1).
 intros []. exact k.
Defined.
Definition universal_column `{Funext} (A V:Type)(y:V)
 (P:forall (x0 x1:A->V)(z:V)(l:forall a,x0 a=x1 a)(p:forall a,x0 a=y)(q:forall a,x1 a=z),
  C.column l p q->Type)
 (c0:P (fun _=>y) (fun _=>y) y (fun _=>1) (fun _=>1) (fun _=>1) (1;fun _=>1)):
 forall x0 x1 z l p q d,P x0 x1 z l p q d.
Proof.
 intros x0 x1 z l p q [r cell]. destruct r.
 revert x0 p x1 q l cell.
 refine (elim_left (fun _:A=>y) _ _).
 refine (elim_left (fun _:A=>y) _ _).
 intros l. srapply (equiv_ind (equiv_functor_forall_id (fun a=>equiv_concat_r (concat_p1 (l a))^ (idpath y)))).
 revert l. refine (elim_right (fun _:A=>1) _ _). exact c0.
Defined.
End CDCarrierColumnInduction.
