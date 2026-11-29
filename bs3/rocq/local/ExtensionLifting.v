From HoTT Require Import Basics Types HSet HFiber Truncations.
From HoTT.Algebra.Groups Require Import Group.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.

(** Lift through a morphism of extensions when its kernel map is onto. *)
Section Extension.
Context {X Y G H V W:Group}(q:GroupHomomorphism X G)(r:GroupHomomorphism Y H)
 (p:GroupHomomorphism X Y)(j:GroupHomomorphism G H)
 (over:forall x,r(p x)=j(q x))
 (k:GroupHomomorphism V X)(l:GroupHomomorphism W Y)(on_kernel:GroupHomomorphism V W)
 (natural:forall v,p(k v)=l(on_kernel v))(vertical:forall v,q(k v)=mon_unit)
 (onto:forall g,merely(hfiber q g))(kernel:forall y,r y=mon_unit->{w:W & l w=y})
 (covers:forall w,merely(hfiber on_kernel w)).
Definition compatible_extension_lift (g:G)(y:Y)(same:r y=j g):
 merely {x:X & prod (q x=g) (p x=y)}.
Proof.
 pose proof (onto g) as h. strip_truncations. destruct h as [x t].
 pose (px:=over x @ ap j t).
 pose (u:=y*inv(p x)).
 assert (ru:r u=mon_unit) by exact (grp_homo_op r y (inv(p x)) @
  ap011 (.*.) same (grp_homo_inv r _ @ ap inv px) @ grp_inv_r (j g)).
 destruct (kernel u ru) as [w hw]. pose proof (covers w) as v. strip_truncations. destruct v as [v hv].
 apply tr. exists (k v*x). split.
 - exact (grp_homo_op q _ _ @ ap011 (.*.) (vertical v) t @ grp_unit_l g).
 - exact (grp_homo_op p _ _ @ ap (fun h=>h*p x) (natural v @ ap l hv @ hw) @ grp_inv_gV_g y (p x)).
Defined.
End Extension.
