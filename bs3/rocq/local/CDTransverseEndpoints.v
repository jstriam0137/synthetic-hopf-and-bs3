From HoTT Require Import Basics Types Pointed Homotopy.Join Homotopy.Join.TriJoin.
Require CDTransverseExtension CDJoinedCorrection.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
(** Compute the endpoint of the coned equatorial homotopy.  In the
    recursion data the only prism not fixed by the vertices is the cone
    triangle; its face follows from the dependent beta rule for [Join]. *)
Module CDTransverseEndpoints.
Module X:=CDTransverseExtension.CDTransverseExtension.

Local Definition over {D V:Type}(f:D->V){u v:D}{k:V}(p:u=v){a:f u=k}{b:f v=k}
 (c:ap f p @ b=a):transport (fun z=>f z=k) p a=b.
Proof. transport_paths Fl. exact c^. Defined.
Local Definition face {D V:Type}(f:D->V){k:V}(t:forall u,f u=k){u v:D}(p:u=v):
 ap f p @ t v=t u:=concat_Ap t p @ (whiskerL _ (ap_const p k) @ concat_p1 _).
Local Definition read {D V:Type}(f:D->V){k:V}(t:forall u,f u=k){u v:D}(p:u=v)
 (q:ap f p @ t v=t u)(e:apD t p=over f p q):face f t p=q.
Proof.
 destruct p. cbv beta iota zeta delta [face concat_Ap ap_const apD] in *.
 unfold over in e. cbn [ap transport transport_paths_Fl] in q,e |- *. revert q e. generalize (t u). generalize (f u).
 intros y b. destruct b. cbn. intros q e. cbn in e. revert e. hott_simpl. intro e.
 exact (ap inverse e @ inv_V q).
Defined.
Local Definition triangle_rew {T:Type}{x y z:T}{p r:x=y}{b:y=z}{a:x=z}
  (e:p=r)(k:r@b=a):internal_paths_rew_r (fun v=>a=v@b) k^ e=(whiskerR e b @ k)^.
Proof. destruct e,k,b,p. reflexivity. Defined.
Local Definition prism_face {D T:Type}{x y:D}(m:D->T){k:T}(c:forall z,m z=k)
  {p s:x=y}{l n:m x=m y}(v:l=ap m p)(h:p=s)(w:ap m s = n)(r:n @ c y=c x)
  (law:face m c s=whiskerR w (c y) @ r):
  (whiskerR v (c y) @ face m c p) @ 1=((v @ ap (ap m) h @ w) @@ 1) @ r.
Proof. revert l v. refine (paths_ind_r _ _ _). destruct h,w.
  rewrite law. cbn. hott_simpl.
Defined.
Local Definition chain_face {P:Type}{x y z:P}{p1 p2 p3:x=y}{q1 q2 q3:y=z}{s1 s2 s3:x=z}
  {a:p1@q1=s1}{b:p2@q2=s2}{c:p3@q3=s3}
  (i:p1=p2)(j:q1=q2)(k:s1=s2)(i':p2=p3)(j':q2=q3)(k':s2=s3)
  (u:prism' a b i k j)(v:prism' b c i' k' j'):prism' a c (i@i') (k@k') (j@j').
Proof. destruct i,j,k,i',j',k'. unfold prism' in *.
  cbn beta iota zeta delta [concat concat2] in *. rewrite !concat_p1,!concat_1p in *. exact (u@v).
Defined.
Local Definition reverse_face {P:Type}{x y z:P}{p1 p2:x=y}{q1 q2:y=z}{s1 s2:x=z}
  {a:p1@q1=s1}{b:p2@q2=s2}(i:p1=p2)(j:q1=q2)(k:s1=s2)
  (u:prism' a b i k j):prism' b a i^ k^ j^.
Proof. destruct i,j,k. unfold prism' in *. cbn beta iota zeta delta [concat2 inverse] in *.
  rewrite !concat_p1,!concat_1p in *. exact u^.
Defined.

Section Combine.
Context {A B C P:Type}{p:A->P}{q:B->P}{r:C->P}.
Local Notation record:=(TriJoinRecData' p q r).
Local Definition chain {d e t:record}(v:TriJoinRecPath' d e)(w:TriJoinRecPath' e t):TriJoinRecPath' d t.
Proof.
  srapply Build_TriJoinRecPath'.
  - intros a b. exact (h12' v a b @ h12' w a b).
  - intros a c. exact (h13' v a c @ h13' w a c).
  - intros b c. exact (h23' v b c @ h23' w b c).
  - intros a b c. exact (chain_face _ _ _ _ _ _ (h123' v a b c) (h123' w a b c)).
Defined.
Local Definition back {d e:record}(v:TriJoinRecPath' d e):TriJoinRecPath' e d.
Proof.
  srapply Build_TriJoinRecPath'.
  - intros a b. exact (h12' v a b)^.
  - intros a c. exact (h13' v a c)^.
  - intros b c. exact (h23' v b c)^.
  - intros a b c. exact (reverse_face _ _ _ (h123' v a b c)).
Defined.
End Combine.

Local Definition beta12 {A B C P:Type}{fl fr:TriJoin A B C ->P}
 (m:TriJoinRecPath (trijoin_rec_inv fl) (trijoin_rec_inv fr)) (a:A)(b:B):
 concat_Ap (isinj_trijoin_rec_inv m) (join12 a b)=h12 m a b.
Proof.
  apply CDJoinedCorrection.CDJoinedCorrection.read_pair.
  unfold isinj_trijoin_rec_inv,trijoin_ind,join12.
  lazymatch goal with |- apD (Join_ind ?P0 ?l ?r ?k) (jglue ?x ?y) = _ =>
    refine (Join_ind_beta_jglue P0 l r k x y @ _) end. reflexivity.
Defined.

Section Endpoint.
Context (A B C:Type)(f:A->A)(g:B->B).
Let Q:=Join A B.
Let plane:=X.plane A B C.
Let u:=functor_join f g.
Definition cone_beta (a:A)(b:B)(k:C):
 face plane (X.cone A B C k) (jglue a b)=
 whiskerR (Join_rec_beta_jglue join1 join2 join12 a b) _ @ join123 a b k.
Proof.
 apply read. unfold X.cone. cbn beta iota zeta. lazymatch goal with |- apD (fun z=>Join_ind ?P ?l ?r ?h z) (jglue ?x ?y) = _ =>
 refine (Join_ind_beta_jglue P l r h x y @ _) end.
unfold over. apply whiskerL. apply ap,triangle_rew.
Defined.
Definition mark12 (a:A)(b:B):ap (plane o u) (jglue a b)=join12 (f a) (g b) :=
  ap_compose u plane (jglue a b) @ ap (ap plane) (functor_join_beta_jglue f g a b) @
  Join_rec_beta_jglue join1 join2 join12 (f a) (g b).
Let target:=trijoinrecdata_tricomp (trijoinrecdata_trijoin A B C) f g idmap.
Definition rec_marks:TriJoinRecPath' (unbundle_trijoinrecdata (X.datum A B C u)) (unbundle_trijoinrecdata target).
Proof.
 snapply Build_TriJoinRecPath'; intros; cbn beta iota zeta.
 - apply mark12.
 - reflexivity.
 - reflexivity.
 - unfold prism'. exact (prism_face plane (X.cone A B C c) (ap_compose u plane (jglue a b))
     (functor_join_beta_jglue f g a b) (Join_rec_beta_jglue join1 join2 join12 (f a) (g b))
     (join123 (f a) (g b) c) (cone_beta (f a) (g b) c)).
Defined.
Let F:=functor_join f (functor_join g (idmap:C->C)).
Definition nested:TriJoinRecPath' (unbundle_trijoinrecdata (trijoin_rec_inv F)) (unbundle_trijoinrecdata target).
Proof.
 snapply Build_TriJoinRecPath'; intros; cbn.
 - exact (functor_join_beta_jglue f _ a (joinl b)).
 - exact (functor_join_beta_jglue f _ a (joinr c)).
 - unfold join23. refine ((ap_compose joinr _ _)^ @ _).
   refine (ap_compose _ joinr (jglue b c) @ _). apply ap,functor_join_beta_jglue.
 - unfold prism'. exact (TriJoin.ap_triangle_functor_join f (functor_join g idmap) a (jglue b c) _ (functor_join_beta_jglue g idmap b c)).
Defined.
Let calibrated:=chain (trijoin_rec_beta' (X.datum A B C u)) (chain rec_marks (back nested)).
Definition endpoint (y:TriJoin A B C):X.extend A B C u y=F y:=
 @isinj_trijoin_rec_inv A B C _ (X.extend A B C u) F (bundle_trijoinrecpath calibrated) y.
Definition stationary (k:C):endpoint (join3 k)=1:=1.
Definition left_vertex (a:A):endpoint (join1 a)=1:=1.
Definition right_vertex (b:B):endpoint (join2 b)=1:=1.
(** The actual endpoint cylinder on the first two coordinate axes. *)
Definition equator_beta (a:A)(b:B):
 concat_Ap endpoint (join12 a b)=equiv_p1_1q
   (trijoin_rec_beta_join12 (X.datum A B C u) a b @
   (mark12 a b @ (functor_join_beta_jglue f (functor_join g idmap) a (joinl b))^)).
Proof.
 exact (@beta12 A B C _ (X.extend A B C u) F (bundle_trijoinrecpath calibrated) a b).
Defined.
End Endpoint.

Section Identity.
Context (A B C:Type).
Let Q:=Join A B.
Let plane:=X.plane A B C.
Let Y:=TriJoin A B C.
Let d:=X.datum A B C idmap.
Let target:=trijoinrecdata_trijoin A B C.
Definition unit_mark (a:A)(b:B):ap (plane o idmap) (jglue a b)=join12 a b:=
  ap_compose idmap plane (jglue a b) @ ap (ap plane) (ap_idmap (jglue a b)) @
   Join_rec_beta_jglue join1 join2 join12 a b.
Let from_extension:TriJoinRecPath' (unbundle_trijoinrecdata d) (unbundle_trijoinrecdata target).
Proof.
 snapply Build_TriJoinRecPath'; intros.
 - apply unit_mark.
 - reflexivity.
 - reflexivity.
 - unfold prism'. exact (prism_face plane (X.cone A B C c) (ap_compose idmap plane (jglue a b))
     (ap_idmap (jglue a b)) (Join_rec_beta_jglue join1 join2 join12 a b)
     (join123 a b c) (cone_beta A B C a b c)).
Defined.
Local Definition flat {W:Type}{i j k:W}{l:i=j}{r:j=k}{m:i=k}(t:l@r=m):
  prism' (ap_triangle idmap t) t (ap_idmap l) (ap_idmap m) (ap_idmap r).
Proof. destruct l,r,t. reflexivity. Defined.
Let from_identity:TriJoinRecPath' (unbundle_trijoinrecdata (trijoin_rec_inv (idmap:Y->Y)))
  (unbundle_trijoinrecdata target).
Proof.
 snapply Build_TriJoinRecPath'; intros.
 - apply ap_idmap.
 - apply ap_idmap.
 - apply ap_idmap.
 - apply flat.
Defined.
Let calibrated:=chain (trijoin_rec_beta' d) (chain from_extension (back from_identity)).
Definition unit_endpoint (y:Y):X.extend A B C idmap y=y:=
 @isinj_trijoin_rec_inv A B C Y (X.extend A B C idmap) idmap (bundle_trijoinrecpath calibrated) y.
Definition unit_axis (k:C):unit_endpoint (join3 k)=1:=1.
Definition unit_equator_beta (a:A)(b:B):
 concat_Ap unit_endpoint (join12 a b)=equiv_p1_1q
   (trijoin_rec_beta_join12 d a b @ (unit_mark a b @ (ap_idmap (join12 a b))^)).
Proof. exact (@beta12 A B C Y (X.extend A B C idmap) idmap (bundle_trijoinrecpath calibrated) a b). Defined.
End Identity.
End CDTransverseEndpoints.
