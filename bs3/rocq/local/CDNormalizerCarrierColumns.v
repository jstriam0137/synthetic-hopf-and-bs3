(** Draw the signed outer incidence columns inside a single closed cone.
    On its equator the chosen column is the image of the original circle
    motion. *)
From HoTT Require Import Basics Types Homotopy.Join Homotopy.Join.TriJoin.
Require CDTransverseConeChart CDNormalizerOuterColumns.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDNormalizerCarrierColumns.
Module C:=CDNormalizerOuterColumns.CDNormalizerOuterColumns.
Module T:=CDTransverseConeChart.CDTransverseConeChart.
Module P:=T.X.
Local Definition undo {S W:Type}(g:S->W){a b:S}{c d:W}(v:a=b)(u:c=g b)(h:c=d):
  (u @ ap g v^) @ ((ap g v @ u^) @ h)=h.
Proof. destruct v. revert c u h. refine (paths_ind_r _ _ _). intro h. destruct h. reflexivity. Defined.
Section Draw.
Context `{Funext}(A:Type@{Set})(f:A->A).
Let Q:=Join@{Set Set Set} A A.
Let Y:=TriJoin A A Unit.
Let L:=Join@{Set Set Set} Q Unit.
Let left:=(@joinl Q Unit).
Let write:=T.write A A Unit.
Let u:=functor_join f f.
Context (h:u==idmap).
Definition eq_column (j:A):C.column (fun a=>h (joinl a))
  (fun a=>jglue (f a) (f j)) (fun a=>jglue a j) :=
  (h (joinr j);fun a=>((functor_join_beta_jglue f f a j)^ @@ 1) @
    concat_Ap h (jglue a j) @ (1 @@ ap_idmap (jglue a j))).
Let Q0:=Join@{Set Set Set} A Unit.
Let m:=functor_join f (idmap:Unit->Unit).
Definition local_edge (a:A)(q:Q0):left(joinl a)=write(joinr q):=
  ap write (jglue a q).
Definition raw (q:Q0):=C.column (fun a=>ap left (h (joinl a)))
  (fun a=>local_edge (f a) (m q)) (fun a=>local_edge a q).
Definition local_beta (a b:A):local_edge a (joinl b)=ap left (jglue a b):=
  trijoin_rec_beta_join12 (T.data A A Unit) a b.
Definition equatorial (b:A):raw (joinl b):=
  C.mapped left (fun _=>1) (fun a=>(local_beta (f a) (f b))^)
    (fun a=>(local_beta a b)^) (eq_column b).
Local Instance cone:Contr L:=contr_equiv (Join Unit Q) (equiv_join_sym Unit Q).
Local Instance each (q:Q0):Contr (raw q).
Proof. unfold raw,C.column. exact _. Defined.
Definition drawing:forall q:Q0,raw q.
Proof.
  snapply Join_ind; [exact equatorial|exact (fun _=>center _)|intros;apply path_contr].
Defined.
Definition drawing_equator (b:A):drawing (joinl b)=equatorial b:=1.
Section Read.
Context (B:Type@{Set}).
Let Z:=TriJoin A A B.
Let plane:=P.plane A A B.
Let n:=functor_join f (idmap:B->B).
Definition real (q:Join A B):=C.column (fun a=>ap plane (h (joinl a)))
  (fun a=>jglue (f a) (n q)) (fun a=>jglue a q).
Definition plane_beta (a b:A):ap plane (jglue a b)=join12 a b:=
  Join_rec_beta_jglue join1 join2 join12 a b.
Definition shared (b:A):real (joinl b):=
  C.mapped plane (fun _=>1) (fun a=>plane_beta (f a) (f b)) (fun a=>plane_beta a b) (eq_column b).
Definition read_map (k:B):L->Z:=T.L.chart A A B Unit (fun _:Unit=>k) idmap.
Definition left_mark (k:B)(a:A):ap (read_map k) (ap left (h(joinl a)))=ap plane (h (joinl a)):=
  (ap_compose left (read_map k) (h(joinl a)))^.
Definition expected (k:B)(a b:A):
  ap (read_map k) (local_edge a (joinl b))=join12 a b:=
  ap (ap (read_map k)) (local_beta a b) @ (ap_compose left (read_map k) (jglue a b))^ @ plane_beta a b.
Definition equatorial_image (k:B)(b:A):
  C.mapped (read_map k) (left_mark k) (fun a=>expected k (f a) (f b))
    (fun a=>expected k a b) (drawing (joinl b))=shared b.
Proof.
  rewrite drawing_equator.
  unfold equatorial,shared. refine (C.compose left (read_map k) _ _ _ _ _ _ (eq_column b) @ _).
  assert (hl:(fun a=>C.chain left (read_map k) (idpath (ap left (h (joinl a)))) (left_mark k a))=(fun _=>1)).
  { apply path_forall. intro a. unfold C.chain,left_mark. cbn [ap]. hott_simpl. }
  rewrite hl. apply (ap011 (fun hp hq=>C.mapped plane (fun _=>1) hp hq (eq_column b))).
  all:apply path_forall;intro a; apply undo.
Defined.
Section Glue.
Let idx (k:B):Q0->Join A B:=functor_join idmap (fun _:Unit=>k).
Context (d:forall k,forall q:Q0,real (idx k q))
  (e:forall k b,d k (joinl b)=shared b).
Definition columns:=C.J.sew real shared (fun k=>(d k;e k)).
Definition restricts (k:B)(q:Q0):columns (idx k q)=d k q:=
  C.J.restricts real shared (fun k=>(d k;e k)) k q.
Definition actual:functor_join f n==idmap:=
  Join_ind_FlFr (functor_join f n) idmap (fun a=>ap plane (h (joinl a)))
    (fun q=>(columns q).1) (fun a q=>(functor_join_beta_jglue f n a q @@ 1) @ (columns q).2 a
      @ (1 @@ (ap_idmap (jglue a q))^)).
Definition actual_left (a:A):actual (joinl a)=ap plane (h (joinl a)):=1.
End Glue.
End Read.
End Draw.
End CDNormalizerCarrierColumns.
