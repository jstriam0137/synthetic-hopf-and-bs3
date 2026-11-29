(** The cone presentation of a triple join. *)
From HoTT Require Import Basics Types Homotopy.Join Homotopy.Join.TriJoin.
Require CDTransverseConeLaw CDJoinedCorrection.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDTransverseConeChart.
Module L:=CDTransverseConeLaw.CDTransverseConeLaw.
Module X:=L.X.
Module E:=L.E.
Local Definition face_map {I T V:Type}(j:I->T)(m:T->V){k:T}(s:forall x,j x=k)
  (t:forall x,m (j x)=m k)(w:forall x,ap m (s x)=t x){x y:I}(p:x=y):
  ap_triangle m (E.face j s p) @ w x=
     (((ap_compose j m p)^ @@ w y) @ E.face (m o j) t p).
Proof.
  destruct p. unfold E.face. cbn [concat_Ap ap_compose ap_const ap].
  generalize (w x). generalize (t x). generalize (s x). generalize (j x).
  refine (paths_ind_r _ _ _). intros t0 []. reflexivity.
Defined.
Local Definition group_marks {V:Type}{a b c:V}{p p' p'':a=b}{q q':b=c}{r:a=c}
  (u:p=p')(v:q=q')(w:p'=p'')(d:p''@q'=r):
  (u @@ v) @ (whiskerR w q' @ d)=((u@w) @@ v) @ d.
Proof. destruct u,v,w,q,p,d. reflexivity. Defined.
Section Equivalence.
Context (A B C:Type@{Set}).
Local Notation Q:=(Join@{Set Set Set} A B).
Local Notation Z:=(Join@{Set Set Set} Q C).
Let read:=L.chart A B C C idmap idmap.
Let plane:=X.plane A B C.
Let core:=(@joinl Q C).
Let spoke (k:C)(q:Q):core q=joinr k:=jglue q k.
Definition data:TriJoinRecData A B C Z.
Proof.
  exact (Build_TriJoinRecData (fun a=>core (joinl a)) (fun b=>core (joinr b)) joinr
    (fun a b=>ap core (jglue a b)) (fun a k=>spoke k (joinl a))
    (fun b k=>spoke k (joinr b)) (fun a b k=>E.face core (spoke k) (jglue a b))).
Defined.
Definition write:=trijoin_rec data.
Let leg (a:A)(b:B):ap (write o plane) (jglue a b)=ap core (jglue a b):=
  (ap_compose plane write _ @ ap (ap write) (Join_rec_beta_jglue join1 join2 join12 a b))
  @ trijoin_rec_beta_join12 data a b.
Let base (q:Q):write (plane q)=core q:=
  Join_ind_FlFr (write o plane) core (fun _=>1) (fun _=>1)
    (fun a b=>equiv_p1_1q (leg a b)) q.
Let rim (a:A)(b:B):L.square plane write core base (jglue a b)=
  equiv_p1_1q (ap (ap write) (Join_rec_beta_jglue join1 join2 join12 a b) @
    trijoin_rec_beta_join12 data a b).
Proof.
  unfold L.square. rewrite (CDJoinedCorrection.CDJoinedCorrection.beta_pair (write o plane) core
    (fun _=>1) (fun _=>1) (fun i j=>equiv_p1_1q (leg i j)) a b).
  apply L.strip_comp.
Defined.
Local Definition cone (k:C)(q:Q):ap write (X.cone A B C k q)=base q @ spoke k q.
Proof.
  pose (l:=fun a:A=>trijoin_rec_beta_join13 data a k @ (concat_1p _)^).
  pose (r:=fun b:B=>trijoin_rec_beta_join23 data b k @ (concat_1p _)^).
  revert q. simple refine (Join_ind _ l r _). intros a b.
  apply (L.over plane write core (X.cone A B C k) (spoke k) base (jglue a b) (l a) (r b)).
  rewrite (E.cone_beta A B C a b k),rim.
  exact (L.fill write (Join_rec_beta_jglue join1 join2 join12 a b) (join123 a b k)
    (trijoin_rec_beta_join12 data a b) (trijoin_rec_beta_join23 data b k)
    (trijoin_rec_beta_join13 data a k) (j123 data a b k) (trijoin_rec_beta_join123 data a b k)).
Defined.
Definition read_write (x:Z):write (read x)=x.
Proof.
  revert x. snapply Join_ind_FFlFr.
  - exact base.
  - exact (fun _=>1).
  - intros z k. rewrite concat_p1,ap_idmap. unfold read,L.chart.
    rewrite Join_rec_beta_jglue. apply cone.
Defined.
Let area (k:C)(q:Q):ap read (spoke k q)=X.cone A B C k q:=
  Join_rec_beta_jglue _ _ _ q k.
Let out:=trijoinrecdata_fun read data.
Let origin:=trijoinrecdata_trijoin A B C.
Local Definition cells:TriJoinRecPath' (unbundle_trijoinrecdata out) (unbundle_trijoinrecdata origin).
Proof.
  snapply Build_TriJoinRecPath'; intros.
  - exact ((ap_compose core read (jglue a b))^ @ Join_rec_beta_jglue join1 join2 join12 a b).
  - exact (area c (joinl a)).
  - exact (area c (joinr b)).
  - unfold prism'. refine (face_map core read (spoke c) (X.cone A B C c) (area c) (jglue a b) @ _).
    rewrite (E.cone_beta A B C a b c). apply group_marks.
Defined.
Local Definition identity_cells:TriJoinRecPath' (unbundle_trijoinrecdata (trijoin_rec_inv
    (idmap:TriJoin A B C->TriJoin A B C))) (unbundle_trijoinrecdata origin).
Proof. snapply Build_TriJoinRecPath'; intros; try apply ap_idmap. apply E.flat. Defined.
Definition write_read (y:TriJoin A B C):read (write y)=y:=
  (trijoin_rec_nat A B C read data y)^ @
  moveR_trijoin_rec (bundle_trijoinrecpath (E.chain cells (E.back identity_cells))) y.
Definition equivalence:Z<~>TriJoin A B C:=
  Build_Equiv _ _ read (isequiv_adjointify read write write_read read_write).
End Equivalence.
End CDTransverseConeChart.
