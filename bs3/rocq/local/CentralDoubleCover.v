From HoTT Require Import Basics Types HSet Truncations.
From HoTT.Algebra.Groups Require Import Group.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.

Section Extension.
Context {G R:Group} (q:GroupHomomorphism G R)(z:G)
  (zker:q z=mon_unit)(nontrivial:z<>mon_unit)(order2:z*z=mon_unit)
  (kernel:forall k,q k=mon_unit -> merely ((k=mon_unit)+(k=z))%type).

Definition central_commutes (x:G):x*z=z*x.
Proof.
  pose (v:=(x*z)*inv x).
  assert (vker:q v=mon_unit).
  { unfold v. rewrite !grp_homo_op,grp_homo_inv,zker,grp_unit_r. apply grp_inv_r. }
  assert (vnot:v<>mon_unit).
  { intro h. pose (e:=(grp_inv_gV_g (x*z) x)^ @ ap (fun y=>y*x) h @ grp_unit_l x).
    apply nontrivial. exact ((@grp_cancelL1 G z x)^-1 e). }
  pose proof (kernel v vker) as alt. strip_truncations. destruct alt as [f|e].
  - contradiction (vnot f).
  - exact ((grp_inv_gV_g (x*z) x)^ @ ap (fun y=>y*x) e).
Defined.

Definition compare_lifts (x y:G)(equal:q x=q y):merely (sum (x=y) (x=z*y)).
Proof.
  assert (k:q (x*inv y)=mon_unit) by (rewrite grp_homo_op,grp_homo_inv,equal; apply grp_inv_r).
  refine (Trunc_functor (-1) _ (kernel _ k)). intros [v|v].
  - left. exact ((grp_inv_gV_g x y)^ @ ap (fun t=>t*y) v @ grp_unit_l y).
  - right. exact ((grp_inv_gV_g x y)^ @ ap (fun t=>t*y) v).
Defined.

Definition twisted_square (y:G):(z*y)*(z*y)=y*y.
Proof.
  refine ((grp_assoc (z*y) z y) @ _).
  refine (ap (fun t=>t*y) ((grp_assoc z y z)^ @ ap (fun t=>z*t) (central_commutes y)
    @ grp_assoc z z y @ ap (fun t=>t*y) order2 @ grp_unit_l y)).
Defined.
Definition square_independent (x y:G)(same:q x=q y):x*x=y*y.
Proof. pose proof (compare_lifts x y same) as e. strip_truncations. destruct e as [p|p].
 - exact (ap (fun t=>t*t) p).
 - exact (ap (fun t=>t*t) p @ twisted_square y).
Defined.
Definition cube_lift (x:G)(third:(q x*q x)*q x=mon_unit):
  merely {c:G & prod (q c=q x) ((c*c)*c=mon_unit)}.
Proof.
  assert (k:q ((x*x)*x)=mon_unit) by (rewrite !grp_homo_op;exact third).
  pose proof (kernel _ k) as sel. strip_truncations. destruct sel as [e|e].
  - exact (tr (x;(idpath,e))).
  - apply tr. exists (z*x). split.
    + exact (grp_homo_op q z x @ ap (fun v=>v*q x) zker @ grp_unit_l (q x)).
    + refine (ap (fun t=>t*(z*x)) (twisted_square x) @ grp_assoc (x*x) z x @ _).
      exact (ap (fun t=>t*x) (central_commutes (x*x)) @ (grp_assoc z (x*x) x)^
        @ ap (fun t=>z*t) e @ order2).
Defined.
End Extension.
