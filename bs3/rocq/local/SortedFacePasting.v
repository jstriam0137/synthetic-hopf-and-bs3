From HoTT Require Import Basics Types.
From HoTT.Spaces Require Import Circle.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module SortedFacePasting.
Section Face.
Context {K C G Y:Type}(index:K->C)(f:G->Y)(boundary:C->Circle->G)(dest:C->Y)
 (sector:forall t z,f(boundary t z)=dest t)
 (number:K->C)(labels:forall k,index k=number k)
 (center:K->Y)(on_center:forall k,dest(number k)=center k).
Definition faces (k:K):dest(index k)=center k:=ap dest (labels k) @ on_center k.
Definition slide (k:K)(z:Circle):sector (index k) z @ ap dest (labels k)
 =ap f (ap (fun t=>boundary t z) (labels k)) @ sector (number k) z.
Proof.
 destruct (labels k). exact (concat_p1 _ @ (concat_1p _)^).
Defined.
Context (src dst mid:K->Circle->G)(left:forall k z,src k z=boundary(index k)z)
 (right:forall k z,src k z=mid k z)(step:forall k z,mid k z=dst k z)
 (raw:forall k z,f(dst k z)=center k).
Definition get_path (k:K)(z:Circle):dst k z=boundary(number k)z:=
 (right k z @ step k z)^ @ (left k z @ ap (fun t=>boundary t z) (labels k)).
Local Definition cancel {W:Type}{a b c d:W}(p:a=b)(q:b=c)(r:a=d): (p@q) @ ((p@q)^ @ r)=r.
Proof. destruct p,q,r. reflexivity. Defined.
Definition reduce (k:K)(z:Circle)(p:dst k z=boundary(number k)z)(same:p=get_path k z)
 (hit:ap f p @ (sector(number k)z @ on_center k)=raw k z):
 (ap f (left k z) @ sector (index k) z) @ faces k
 =ap f (right k z) @ (ap f (step k z) @ raw k z).
Proof.
 rewrite same in hit. unfold faces. rewrite hit^.
 pose (g:=ap (fun t=>boundary t z) (labels k)).
 refine (concat_pp_p _ _ _ @ whiskerL _ (concat_p_pp _ _ _ @
  whiskerR (slide k z) _ @ concat_pp_p _ _ _) @ _).
 refine (concat_p_pp _ _ _ @ whiskerR (ap_pp f (left k z) g)^ _ @ _).
 assert (chain:ap f (left k z @ g)=ap f (right k z) @ (ap f (step k z) @ ap f (get_path k z))).
 { refine (ap (ap f) (cancel (right k z) (step k z) (left k z @ g))^ @ ap_pp f _ _ @
   whiskerR (ap_pp f _ _) _ @ concat_pp_p _ _ _). }
 refine (whiskerR chain _ @ concat_pp_p _ _ _ @ whiskerL _ (concat_pp_p _ _ _)).
Defined.
Definition from_corner (one:IsTrunc 1 G)(k:K)(p:forall z,dst k z=boundary(number k)z)
 (start:p Circle.base=get_path k Circle.base)
 (hit:forall z,ap f (p z) @ (sector(number k)z @ on_center k)=raw k z):
 forall z,(ap f (left k z) @ sector (index k) z) @ faces k
 =ap f (right k z) @ (ap f (step k z) @ raw k z).
Proof.
 assert (same:forall z,p z=get_path k z).
 { snapply Circle_ind;[exact start|apply path_ishprop]. }
 intro z. exact (reduce k z (p z) (same z) (hit z)).
Defined.
End Face.
End SortedFacePasting.
