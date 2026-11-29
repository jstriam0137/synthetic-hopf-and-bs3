From HoTT Require Import Basics Types Pointed Truncations.
Require Import AngularMarkPaths.
Local Open Scope path_scope.
Module EndpointMarkBeta.
Module M:=AngularMarkPaths.AngularMarkPaths.
Section Pairs.
Context {A:Type}(op:A->A).
Let E:=M.endpoints op.
Let fstmark:E->A:=fun z=>z.1.
Let sndmark:E->A:=fun z=>z.2.1.
Definition both_beta (n s n' s':A)(u:op n = s)(v:op n' = s')(p:n = n')(q:s = s')
 (square:u@q=ap op p@v):
 prod (ap fstmark (M.both op n s n' s' u v p q square)=p)
 (ap sndmark (M.both op n s n' s' u v p q square)=q).
Proof.
 destruct p,q. unfold M.both; cbn [internal_paths_rew].
split; lazymatch goal with |- ap _ (ap _ ?t) = _ =>
 generalize t; clear square; intro h; destruct h; reflexivity end.
Defined.
End Pairs.
End EndpointMarkBeta.
