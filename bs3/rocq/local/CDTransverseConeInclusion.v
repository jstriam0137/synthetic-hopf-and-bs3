(** Compare the map from the cone coordinates with the nested join
    inclusion, fixing all three kinds of vertices. *)
From HoTT Require Import Basics Types Homotopy.Join Homotopy.Join.TriJoin.
Require CDTransverseConeChart.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDTransverseConeInclusion.
Module R:=CDTransverseConeChart.CDTransverseConeChart.
Module L:=R.L.
Module X:=R.X.
Module E:=R.E.
Local Definition compose_triangle {T U V}(f:T->U)(g:U->V){a b c:T}
  {p:a=b}{q:b=c}{r:a=c}(v:p@q=r):
  prism' (ap_triangle (g o f) v) (ap_triangle g (ap_triangle f v))
    (ap_compose f g p) (ap_compose f g r) (ap_compose f g q).
Proof. destruct p,q,v. reflexivity. Defined.
Local Definition map_prism {T U}(f:T->U){a b c:T}{p p':a=b}{q q':b=c}{r r':a=c}
  {v:p@q=r}{w:p'@q'=r'}(i:p=p')(j:q=q')(k:r=r')(z:prism' v w i k j):
  prism' (ap_triangle f v) (ap_triangle f w) (ap (ap f) i) (ap (ap f) k) (ap (ap f) j).
Proof.
  destruct i,j,k. unfold prism' in *. cbn [ap concat2] in *.
  rewrite concat_1p,concat_p1 in z. destruct z. exact (concat_p1_1p _).
Defined.
Section Maps.
Context (A B C D:Type@{Set})(k:D->C).
Local Notation Q:=(Join@{Set Set Set} A B).
Let data:=R.data A B D.
Let w:=R.write A B D.
Let e:=L.chart A B C D k idmap.
Let incl:=functor_join (idmap:A->A) (functor_join (idmap:B->B) k).
Let d0:=trijoin_rec_inv (e o w).
Let d1:=trijoinrecdata_fun e (trijoin_rec_inv w).
Let d2:=trijoinrecdata_fun e data.
Let d3:=trijoinrecdata_tricomp (trijoinrecdata_trijoin A B C) idmap idmap k.
Let core:=(@joinl Q D).
Let spoke (c:D)(q:Q):core q=joinr c:=jglue q c.
Let area (c:D)(q:Q):ap e (spoke c q)=X.cone A B C (k c) q:=
  Join_rec_beta_jglue _ _ _ q c.
Local Notation ub:=unbundle_trijoinrecdata.
Let first:TriJoinRecPath' (ub d0) (ub d1).
Proof.
  snapply Build_TriJoinRecPath'; intros.
  - exact (ap_compose w e (join12 a b)).
  - exact (ap_compose w e (join13 a c)).
  - exact (ap_compose w e (join23 b c)).
  - exact (compose_triangle w e (join123 a b c)).
Defined.
Let second:TriJoinRecPath' (ub d1) (ub d2).
Proof.
  snapply Build_TriJoinRecPath'; intros.
  - exact (ap (ap e) (trijoin_rec_beta_join12 data a b)).
  - exact (ap (ap e) (trijoin_rec_beta_join13 data a c)).
  - exact (ap (ap e) (trijoin_rec_beta_join23 data b c)).
  - exact (map_prism e _ _ _ (h123' (trijoin_rec_beta' data) a b c)).
Defined.
Let third:TriJoinRecPath' (ub d2) (ub d3).
Proof.
  snapply Build_TriJoinRecPath'; intros.
  - exact ((ap_compose core e (jglue a b))^ @ Join_rec_beta_jglue join1 join2 join12 a b).
  - exact (area c (joinl a)).
  - exact (area c (joinr b)).
  - unfold prism'. refine (R.face_map core e (spoke c) (X.cone A B C (k c)) (area c) (jglue a b) @ _).
    rewrite (E.cone_beta A B C a b (k c)). apply R.group_marks.
Defined.
Let last:TriJoinRecPath' (ub (trijoin_rec_inv incl)) (ub d3).
Proof.
  snapply Build_TriJoinRecPath'; intros.
  - exact (functor_join_beta_jglue idmap (functor_join idmap k) a (joinl b)).
  - exact (functor_join_beta_jglue idmap (functor_join idmap k) a (joinr c)).
  - exact ((ap_compose (@joinr A (Join B D)) incl (jglue b c))^ @
      (ap_compose (functor_join idmap k) (@joinr A (Join B C)) (jglue b c) @
       ap (ap (@joinr A (Join B C))) (functor_join_beta_jglue idmap k b c))).
  - exact (TriJoin.ap_triangle_functor_join idmap (functor_join idmap k) a (jglue b c) _
      (functor_join_beta_jglue idmap k b c)).
Defined.
Let datum:=bundle_trijoinrecpath (E.chain first (E.chain second (E.chain third (E.back last)))).
Definition compare (x:TriJoin A B D):e (w x)=incl x:=
  @isinj_trijoin_rec_inv A B D _ (e o w) incl datum x.
Definition vertex1 (a:A):compare (join1 a)=1:=1.
Definition vertex2 (b:B):compare (join2 b)=1:=1.
Definition vertex3 (d:D):compare (join3 d)=1:=1.
Definition equator (a:A)(b:B):concat_Ap compare (join12 a b)=equiv_p1_1q
  (ap_compose w e (join12 a b) @ (ap (ap e) (trijoin_rec_beta_join12 data a b) @
    (((ap_compose core e (jglue a b))^ @ Join_rec_beta_jglue join1 join2 join12 a b)
      @ (functor_join_beta_jglue idmap (functor_join idmap k) a (joinl b))^))):=
  @E.beta12 A B D _ (e o w) incl datum a b.
End Maps.
End CDTransverseConeInclusion.
