(** The equivariant outer sweep assembled from marked, contractible
    closed cones. *)
From HoTT Require Import Basics Types Homotopy.Join Homotopy.Join.TriJoin.
Require CDTransverseConeInclusion CDNormalizerCarrierColumns.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDNormalizerProjectiveSweep.
Module S:=CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.
Module C:=S.C.
Module G:=CDTransverseConeInclusion.CDTransverseConeInclusion.
Local Definition simplify_rim {V:Type}{x y:V}{a b c d e f:x=y}
  (h:a=b)(j:b=c)(k:c=d)(t:d=e)(s:f=e):
  (concat_p1 b)^ @ ((whiskerR h^ 1 @ equiv_p1_1q (h @ (j @ ((k @ t) @ s^)))) @
    (concat_1p f @ s)) = (j @ k) @ t.
Proof. destruct h,j,k,t,s. destruct f. reflexivity. Defined.
Section Motion.
Context `{Funext}(A:Type@{Set})(f:A->A)(h:functor_join f f==idmap)(B:Type@{Set}).
Local Notation Q:=(Join@{Set Set Set} A Unit).
Let idx (k:B):Q->Join A B:=functor_join idmap (fun _:Unit=>k).
Let m:=functor_join f (idmap:Unit->Unit).
Let n:=functor_join f (idmap:B->B).
Let wr:=G.R.write A A Unit.
Let e:=S.read_map A B.
Let g (k:B):=G.compare A A B Unit (fun _:Unit=>k).
Let eq (k:B)(q:Q):=g k (joinr q).
Definition rim (k:B)(a:A)(q:Q):
  ap (e k) (S.local_edge A a q) @ eq k q = jglue a (idx k q):=
  (whiskerR (ap_compose wr (e k) (jglue a q))^ _ @ concat_Ap (g k) (jglue a q)) @
  (concat_1p _ @ functor_join_beta_jglue idmap (idx k) a q).
Definition boundary (k:B)(a b:A):
  (concat_p1 _)^ @ rim k a (joinl b)=S.expected A B k a b.
Proof.
  unfold rim,S.expected. rewrite (G.equator A A B Unit (fun _:Unit=>k) a b).
  apply simplify_rim.
Defined.
Let both (q0 q1:Join A B):=C.column (fun a=>ap (S.P.plane A A B) (h (joinl a)))
  (fun a=>jglue (f a) q0) (fun a=>jglue a q1).
Definition before (k:B)(q:Q):both (idx k (m q)) (idx k q):=
  C.moved (e k) (eq k (m q)) (eq k q) (S.left_mark A f h B k)
    (fun a=>rim k (f a) (m q)) (fun a=>rim k a q) (S.drawing A f h q).
Let last (k:B)(q:Q):idx k (m q) = n(idx k q):=
  (functor_join_compose f (idmap:Unit->Unit) idmap (fun _:Unit=>k) q)^ @
    functor_join_compose idmap (fun _:Unit=>k) f idmap q.
Definition disk (k:B)(q:Q):S.real A f h B (idx k q):=
  transport (fun v=>both v (idx k q)) (last k q) (before k q).
Definition disk_equator (k:B)(b:A):disk k (joinl b)=S.shared A f h B b.
Proof.
  refine (_ @ S.equatorial_image A f h B k b).
  lazymatch goal with |- _ = ?z=>change (before k (joinl b)=z) end. unfold before.
  lazymatch goal with |- @C.moved ?A0 ?T ?V ?F ?x0 ?x1 ?y ?z ?l ?p ?q _ _ _ _ ?l0 ?p0 ?q0 ?hh ?jj ?kk ?dd = _ =>
    refine (@C.at_vertex A0 T V F x0 x1 y z l p q H l0 p0 q0 hh jj kk dd @ _) end.
  exact (ap011 (fun hp hq=>C.mapped (e k) (S.left_mark A f h B k) hp hq (S.drawing A f h (joinl b)))
    (path_forall _ _ (fun a=>boundary k (f a) (f b)))
    (path_forall _ _ (fun a=>boundary k a b))).
Defined.
Definition columns:=S.columns A f h B disk disk_equator.
Definition restricts (k:B)(q:Q):columns (idx k q)=disk k q:=
  S.restricts A f h B disk disk_equator k q.
Definition sweep:=S.actual A f h B disk disk_equator.
Definition pole (a:A):sweep (joinl a)=ap (S.P.plane A A B) (h(joinl a)):=1.
End Motion.
End CDNormalizerProjectiveSweep.

