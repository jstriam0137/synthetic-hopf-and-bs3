(** Compute the restriction of the extended motion to the entire cone
    from the equatorial join to a specified third-axis point. *)
From HoTT Require Import Basics Types Homotopy.Join Homotopy.Join.TriJoin.
Require CDTransverseEndpoints CDTransverseSignedFrame.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDTransverseConeLaw.
Module E:=CDTransverseEndpoints.CDTransverseEndpoints.
Module X:=E.X.
Local Definition left_unit {T:Type}{x y:T}{u v:x=y}(r:u=v):
  whiskerL 1 r=concat_1p u @ r @ (concat_1p v)^.
Proof. destruct r,u. reflexivity. Defined.
Section Boundary.
Context {D T V:Type}(j:D->T)(m:T->V)(g:D->V){k:T}
  (a:forall x,j x=k)(b:forall x,g x=m k)(h:forall x,m(j x)=g x).
Let P (x:D):=ap m (a x)=h x @ b x.
Local Definition square {x y:D}(p:x=y):ap m (ap j p) @ h y=h x @ ap g p:=
  whiskerR (ap_compose j m p)^ _ @ concat_Ap h p.
Definition over {x y:D}(p:x=y)(l:P x)(r:P y)
  (c:ap_triangle m (E.face j a p) @ l =
      whiskerL _ r @ concat_p_pp _ _ _ @ whiskerR (square p) _ @
      concat_pp_p _ _ _ @ whiskerL _ (E.face g b p)):
  transport P p l=r.
Proof.
  destruct p. cbn [transport]. unfold P in *. unfold square,E.face in c.
  cbn [concat_Ap ap_compose ap_const ap] in c.
  revert l r c. generalize (h x), (b x). generalize (g x).
  intros z h0 b0. destruct h0. revert b0. generalize (a x). generalize (j x).
  refine (paths_ind_r _ _ _). intros b0 l r. cbn in l,r |- *.
  assert (eqb:1=b0) by exact (l @ concat_1p b0). revert l r. destruct eqb.
  cbn. intros l r. hott_simpl. intro e.
  exact (e @ left_unit r @ concat_p1 _ @ concat_1p r).
Defined.
End Boundary.
Local Definition compose_face {D T V:Type}(j:D->T)(v:T->V){k:V}(a:forall t,v t=k)
  {x y:D}(p:x=y):
  E.face (v o j) (fun i=>a (j i)) p =
    whiskerR (ap_compose j v p) _ @ E.face v a (ap j p).
Proof. destruct p. exact (concat_1p _)^. Defined.
Local Definition strip_comp {T:Type}{u v:T}{l m n k:u=v}(a:l=m)(b:m = n)(c:n=k):
  whiskerR a^ 1 @ equiv_p1_1q ((a @ b) @ c)=equiv_p1_1q (b @ c).
Proof. destruct a,b,c,l. reflexivity. Defined.
Local Definition fill {T V:Type}(m:T->V){x y z:T}{s t:x=y}{l:y=z}{n:x=z}
  (d:s=t)(triangle:t@l = n){r:m x=m y}{j:m y=m z}{k:m x=m z}
  (e:ap m t=r)(b:ap m l=j)(a:ap m n=k)(v:r@j=k)
  (law:ap_triangle m triangle=(e@@b) @ v @ a^):
  ap_triangle m (whiskerR d l @ triangle) @ (a @ (concat_1p k)^)=
    whiskerL _ (b @ (concat_1p j)^) @ concat_p_pp _ _ _ @
    whiskerR (equiv_p1_1q (ap (ap m) d @ e)) _ @ concat_pp_p _ _ _ @ whiskerL 1 v.
Proof.
  destruct d,e,b,a. destruct s,l,triangle. cbn in law |- *.
  assert (v1:v=1) by exact ((concat_1p v)^ @ (concat_p1 _)^ @ law^).
  destruct v1^. reflexivity.
Defined.
Section Extension.
Context (A B C:Type@{Set})(f:Join@{Set Set Set} A B->Join@{Set Set Set} A B)(k:C).
Let plane:=X.plane A B C.
Let cone:=X.cone A B C k.
Let m:=X.extend A B C f.
Let h:=X.equator A B C f.
Let target:=plane o f.
Let tcone (z:Join A B):target z=X.axis A B C k:=cone (f z).
Let d:=X.datum A B C f.
Let l (a:A):ap m (cone (joinl a))=h (joinl a) @ tcone (joinl a):=
  trijoin_rec_beta_join13 d a k @ (concat_1p _)^.
Let r (b:B):ap m (cone (joinr b))=h (joinr b) @ tcone (joinr b):=
  trijoin_rec_beta_join23 d b k @ (concat_1p _)^.
Local Definition edge (a:A)(b:B):
  square plane m target h (jglue a b)=equiv_p1_1q
    (ap (ap m) (Join_rec_beta_jglue join1 join2 join12 a b) @ trijoin_rec_beta_join12 d a b).
Proof.
  unfold square,h. rewrite (CDTransverseSignedFrame.CDTransverseSignedFrame.extension_edge A B C f a b).
  apply strip_comp.
Defined.
Definition cone_law (z:Join A B):ap m (cone z)=h z @ tcone z.
Proof.
  revert z. simple refine (Join_ind _ l r _).
  intros a b. apply (over plane m target cone tcone h (jglue a b) (l a) (r b)).
  rewrite (E.cone_beta A B C a b k),edge.
  unfold target,tcone. rewrite (compose_face f plane cone (jglue a b)).
  exact (fill m (Join_rec_beta_jglue join1 join2 join12 a b) (join123 a b k)
    (trijoin_rec_beta_join12 d a b) (trijoin_rec_beta_join23 d b k)
    (trijoin_rec_beta_join13 d a k) (j123 d a b k) (trijoin_rec_beta_join123 d a b k)).
Defined.
End Extension.

Section Chart.
Context (A B C D:Type@{Set})(k:D->C).
Local Notation Q:=(Join@{Set Set Set} A B).
Local Notation L:=(Join@{Set Set Set} Q D).
Let plane:=X.plane A B C.
Let tip:=X.axis A B C.
Definition chart (f:Q->Q):L->TriJoin A B C:=
  Join_rec (plane o f) (tip o k) (fun z t=>X.cone A B C (k t) (f z)).
Definition carries (f:Q->Q)(x:L):X.extend A B C f (chart idmap x)=chart f x.
Proof.
  revert x. snapply Join_ind_FFlFr.
  - exact (X.equator A B C f).
  - exact (fun _=>1).
  - intros z t. refine (concat_p1 _ @ _). unfold chart.
    rewrite !Join_rec_beta_jglue. apply cone_law.
Defined.
Definition motion {f g:Q->Q}(p:f=g)(x:L):
  X.sweep A B C p (chart idmap x) @ carries g x=
    carries f x @ ap (fun v=>chart v x) p.
Proof. destruct p. apply concat_1p_p1. Defined.
Definition base (f:Q->Q)(z:Q):carries f (joinl z)=X.equator A B C f z:=1.
Definition vertex (f:Q->Q)(t:D):carries f (joinr t)=1:=1.
Definition factor (f:Q->Q)(x:L):chart f x=chart idmap (functor_join f idmap x).
Proof.
  revert x. snapply Join_ind_FlFFr; try reflexivity. intros z t.
  apply equiv_p1_1q. rewrite functor_join_beta_jglue. unfold chart.
  rewrite !Join_rec_beta_jglue. reflexivity.
Defined.
Let include_cone:=chart idmap.
Let cmp (f:Q->Q)(x:L):X.extend A B C f (include_cone x)=include_cone (functor_join f idmap x):=
  carries f x @ factor f x.
Let along {f g:Q->Q}(p:f=g)(x:L):
  X.sweep A B C p (include_cone x) @ cmp g x=
  cmp f x @ ap include_cone (ap (fun l:Q->Q=>functor_join l idmap x) p).
Proof. destruct p. exact (concat_1p_p1 _). Defined.
Section Signed.
Context (f:A->A)(g:B->B).
Let u:=functor_join f g.
Let incoming (x:L):=
  (E.endpoint A B C f g (include_cone x))^ @ cmp u x.
Let outgoing (x:L):=
  (cmp idmap x)^ @ E.unit_endpoint A B C (include_cone x).
(** The signed motion on this whole cone is read from a path in the
    cone itself, with both specified changes of endpoint coordinates. *)
Definition signed_motion (p:u=idmap)(x:L):
  CDTransverseSignedSweep.CDTransverseSignedSweep.halfturn A B C f g p (include_cone x)=
  incoming x @ (ap include_cone (ap (fun v:Q->Q=>functor_join v idmap x) p) @ outgoing x):=
  CDTransverseSignedSweep.CDTransverseSignedSweep.move (along p x).
End Signed.
End Chart.
End CDTransverseConeLaw.
